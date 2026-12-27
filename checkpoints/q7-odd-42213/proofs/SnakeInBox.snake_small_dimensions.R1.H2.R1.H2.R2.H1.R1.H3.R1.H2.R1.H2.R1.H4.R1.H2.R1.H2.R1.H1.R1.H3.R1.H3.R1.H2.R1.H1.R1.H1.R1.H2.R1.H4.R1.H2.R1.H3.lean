import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2534202 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369580261406) (lf 286725) (lf 286725)) (lf 1925295) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 96216999387271) (lf 15772057652) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497320592) (lf 14094467220) (lf 17114816699)) (node (node (lf 120407194837147) (lf 15772467302) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 140202833862815) (lf 3490079)) (node (lf 1859747) (lf 141300197728433) (lf 16175145191) (lf 3342703))) (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 6375989319) (lf 1007735)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 11363716799950764785684) (lf 14832853147) (lf 1153060609606910140)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 141302345490641) (lf 3375413)) (node (lf 56628003282983) (lf 1859779) (lf 1941739) (lf 3187075))) (node (node (node (lf 1122439) (lf 15436374118) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 62128917192721) (lf 1728691)) (node (node (lf 1286293) (lf 15033983072) (lf 1286293) (lf 1286293)) (lf 1396180759832092710) (lf 15101305037) (lf 141304359002353)) (node (lf 53328528793617) (lf 96111964126363120197550110) (lf 15637979301) (lf 3506497)) (node (lf 8486322024707362447522) (lf 113812943986823) (lf 16980484269) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 132506252353681) (lf 17114783959)) (node (node (lf 12282224787) (lf 131954818023496) (lf 12282224787) (lf 12282224787)) (lf 33539064504349) (lf 69825364451415) (lf 3227907)) (node (lf 15100813469) (lf 7084410014100092207262) (lf 131407143297191) (lf 3318163)) (node (lf 128104984289417) (lf 8560226109437932765320) (lf 140203907735727) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 14027432133) (lf 141303419314353)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 6376054855) (lf 14020088513050675347548)) (node (node (lf 981886983818403986) (lf 16107044971) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557073053) (lf 140202699579551) (lf 3309861)) (node (lf 10773096719422698307588) (lf 1153027620231151792) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 10000343173) (lf 12885426211) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 14966989007) (lf 811059)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 14698569883) (lf 2089087)) (node (lf 52229017165851) (lf 35738356211743) (lf 123709890896033) (lf 3359031)) (node (lf 56628540203047) (lf 13490495621) (lf 1941613) (lf 3416479))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 114912858284177) (lf 8389566517)) (node (node (lf 10537312389) (lf 1925315) (lf 10537312389) (lf 10537312389)) (lf 4228358203) (lf 139103322218653) (lf 141304358904001)) (node (lf 53330676293661) (lf 140200686117051) (lf 127558517031076) (lf 3162443)) (node (lf 26940786663461) (lf 127008023109831) (lf 62129856897071) (lf 9664225296))) (node (node (node (lf 13490004101) (lf 131952670539816) (lf 13490004101) (lf 13490004101)) (lf 106114751766697) (lf 1728595) (lf 16577650871)) (node (node (lf 14429905055) (lf 126458199326806) (lf 14429905055) (lf 14429905055)) (lf 68723839311925) (lf 52232641437727) (lf 3350935)) (node (lf 15100813457) (lf 11806208975238779502624) (lf 9076843046387410583718) (lf 3490145)) (node (lf 1044928033423917192) (lf 12175328519692063703106) (lf 131407143362735) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 7674566190327676371080) (lf 117659958689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 6510272585) (lf 14020088509751603462204)) (node (node (lf 51129505521685) (lf 17046683755) (lf 51129505521685) (lf 51129505521685)) (lf 139100905971885) (lf 9371950412022486253726) (lf 3457321)) (node (lf 12148088997) (lf 1153027620096835744) (lf 15638012073) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 13893165199) (lf 2023651)) (node (node (lf 29139004465157) (lf 131954281152576) (lf 29139004465157) (lf 29139004465157)) (lf 99517749035156) (lf 68725718605853) (lf 14093884496544365527102)) (node (lf 14966579343) (lf 69823350956063) (lf 1153045214564941984) (lf 3506487)) (node (lf 127005338443943) (lf 13758931077) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 123709085556937) (lf 974903)) (node (node (lf 1499283) (lf 16913031292) (lf 1499283) (lf 1499283)) (lf 12685107379) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 10805829777) (lf 106115691307167) (lf 61029942616103) (lf 3342667)) (node (lf 10920940892388331929636) (lf 8486430125394151096454) (lf 69826438291503) (lf 123154966773776))) (node (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833297) (lf 1728659) (lf 8389615707)) (node (node (lf 1220745) (lf 138552827412566) (lf 1220745) (lf 1220745)) (lf 33538661785629) (lf 105785658228184424664121374) (lf 3514795)) (node (lf 1335331) (lf 1441187619047604256) (lf 7584161895) (lf 3359079)) (node (lf 385059) (lf 1925325) (lf 9372022478413690945710) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 15906480269) (lf 974965)) (node (node (lf 7674638256168252833928) (lf 15772074038) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 6376104027) (lf 141304224653501)) (node (node (lf 103914654638229) (lf 139654889193596) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401697964) (lf 6510321697) (lf 3244331)) (node (lf 12148056197) (lf 811075) (lf 893035) (lf 3449251))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 1712209) (lf 2056403)) (node (node (lf 10537312403) (lf 13423370312) (lf 10537312403) (lf 10537312403)) (lf 1396149973036711974) (lf 15101305051) (lf 9445881521099733975230)) (node (lf 18144022470673) (lf 34638307647519) (lf 13060772241828601151522) (lf 3350935)) (node (lf 127005875364007) (lf 56630687948871) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 9731907719) (lf 105564391079976) (lf 9731907719) (lf 9731907719)) (lf 62126769446953) (lf 123709085556881) (lf 7986798679)) (node (node (lf 1761439) (lf 123158724870216) (lf 1761439) (lf 1761439)) (lf 12550824091) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 123705863954577) (lf 140200551866527) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 97318121824421) (lf 114912455614661) (lf 140203907735783) (lf 139647641436176))) (node (node (node (lf 918828892453732493) (lf 117659824472116) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607889) (lf 14832787605) (lf 17114833147)) (node (node (lf 32437673631771) (lf 15772418144) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 123710025162959) (lf 3326217)) (node (lf 811043) (lf 106115691323553) (lf 7047274537) (lf 3342701)) (node (lf 1532077) (lf 1794243) (lf 62129856913457) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 98966650126366) (lf 155655) (lf 155655)) (lf 1532067) (lf 7315529805) (lf 141303419363565)) (node (node (lf 113809185431687) (lf 131953475846196) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 120960373522580) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138605) (lf 140202699612375) (lf 3522847)) (node (lf 1351717) (lf 141300197728417) (lf 15638257865) (lf 3375473))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 7449731143) (lf 974899)) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (lf 11363716796102272647188) (lf 14967070931) (lf 1153060609606779068)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 123710025113761) (lf 3391797)) (node (lf 30239321546759) (lf 13758963909) (lf 1958123) (lf 3219847))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 1126035161941164210)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 12819292339) (lf 16980386013) (lf 141304359002337)) (node (lf 53330676293663) (lf 96114251527134608856825886) (lf 15906414757) (lf 3522881)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 9298240007368015970476) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 123156577386536) (lf 9731907717) (lf 9731907717)) (lf 106114751783057) (lf 8265082710607389065360) (lf 17114783927)) (node (node (lf 14429905043) (lf 138551887888456) (lf 14429905043) (lf 14429905043)) (lf 68723570860085) (lf 52232909938719) (lf 3252619)) (node (lf 123705863938193) (lf 9371806279240076607646) (lf 9076870068535266394310) (lf 3375457)) (node (lf 792726454291169416) (lf 1044945627757707400) (lf 132507191861423) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 14832771277) (lf 132506789224625)) (node (node (lf 113811198828687) (lf 12214362166) (lf 113811198828687) (lf 113811198828687)) (lf 3959873587) (lf 12618104422856248672326) (lf 14020088513050675347516)) (node (node (lf 981886983952621714) (lf 16108052592) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 140202699514015) (lf 3227943)) (node (lf 99517413531813) (lf 1153027620231151776) (lf 128108608430249) (lf 3539313))) (node (node (node (lf 11074084997) (lf 12886237248) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 16040730831) (lf 679987)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 16846119067) (lf 14093884496544902529118)) (node (lf 10551960982613844549658) (lf 69823350956087) (lf 141302345474209) (lf 3408183)) (node (lf 56628540137479) (lf 13490495621) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 1368199) (lf 16107462768) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 132506252353743) (lf 1040503)) (node (node (lf 12147990677) (lf 16107044931) (lf 12147990677) (lf 12147990677)) (lf 8254906427) (lf 16980353229) (lf 141304358772929)) (node (lf 53330676293649) (lf 106115691372719) (lf 129757540286628) (lf 3195211)) (node (lf 22542605918217) (lf 127007486173319) (lf 69826572574799) (lf 13087408144))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 5839151123) (lf 206716105818216)) (node (node (lf 14429905031) (lf 14362173526) (lf 14429905031) (lf 14429905031)) (lf 35738221912093) (lf 69825364418591) (lf 3391749)) (node (lf 15101075617) (lf 1441187619047702576) (lf 9076870068535266164902) (lf 3514795)) (node (lf 1044931881915957384) (lf 1695949) (lf 140203773255855) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 794711) (lf 141304224768221)) (node (node (lf 51131384602653) (lf 17047576702) (lf 51131384602653) (lf 51131384602653)) (lf 139100905971869) (lf 1843297) (lf 3522857)) (node (lf 11342749829) (lf 1597507) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 16040845519) (lf 2023635)) (node (node (lf 1243008891726479364) (lf 138551351017536) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 846776247694688404) (lf 68725987057693) (lf 14093884494345342271550)) (node (lf 14966841503) (lf 34638576148511) (lf 9445746397716005126304) (lf 3522871)) (node (lf 100616656707719) (lf 1613957) (lf 16980517101) (lf 3408255))) (node (node (node (lf 40134925950983) (lf 17046986878) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605713) (lf 132505178579145) (lf 8523800679)) (node (node (lf 1761427) (lf 17046683715) (lf 1761427) (lf 1761427)) (lf 12685107355) (lf 1826911) (lf 141303419248833)) (node (lf 12953329823) (lf 140200686117039) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 10920940888539839889416) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 15771762704))) (node (node (node (lf 13490266249) (lf 12080144436) (lf 13490266249) (lf 13490266249)) (lf 106114751733905) (lf 14698602707) (lf 8389615675)) (node (node (lf 10805747849) (lf 139652339056726) (lf 10805747849) (lf 10805747849)) (lf 68723570810925) (lf 123710025195735) (lf 3547567)) (node (lf 303139) (lf 1441187618913386528) (lf 62129454243913) (lf 3424615)) (node (lf 10994736881380318609442) (lf 1695939) (lf 1974385) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 139648580960286) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 1695823) (lf 1007733)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14967087323) (lf 141304224522429)) (node (lf 121508719763613) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3260715)) (node (lf 6641602578041397330052) (lf 1614019) (lf 909419) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 62128917192781) (lf 2056371)) (node (node (lf 12147925139) (lf 14362001475) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578662) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 35736342749213) (lf 69823216672815) (lf 1892579) (lf 3375425)) (node (lf 127005338427527) (lf 98531217785703672605851654) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 11274838056) (lf 110510650499207) (lf 110510650499207)) (lf 62125695639569) (lf 132506252353737) (lf 7986798647)) (node (node (lf 1499271) (lf 126457259802696) (lf 1499271) (lf 1499271)) (lf 9224227824150620029082) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 123708011454623) (lf 140200551833775) (lf 135805726957799) (lf 3539287)) (node (lf 97318121824393) (lf 128106595147913) (lf 132507192058063) (lf 86871887822876))) (node (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 14832672917) (lf 16980599003)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187741) (lf 140202833862871) (lf 3490067)) (node (lf 1351843) (lf 141300197744817) (lf 7584161865) (lf 3211631)) (node (lf 1925293) (lf 1925339) (lf 13577312605488510992464) (lf 139648446742556))))) (node (node (node (node (node (lf 286727) (lf 100066161770526) (lf 286727) (lf 286727)) (lf 1925307) (lf 5436448781) (lf 132507192107217)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 14765555860) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 140202699612319) (lf 3178789)) (node (lf 29140078370853) (lf 141300197630113) (lf 15638257833) (lf 3441009))) (node (node (node (lf 78582687194285503361908741) (lf 12214255651) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218125) (lf 7449862223) (lf 1007715)) (node (node (lf 1466515) (lf 109964048269376) (lf 1466515) (lf 1466515)) (lf 93091568025196665124454420) (lf 16846151899) (lf 1139548160517701820)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 141302345490593) (lf 3424565)) (node (lf 56628540153895) (lf 13758963909) (lf 1925347) (lf 3375485))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 123709085573321) (lf 1024117)) (node (node (lf 1220741) (lf 15436636262) (lf 1220741) (lf 1220741)) (lf 1107989974220161190) (lf 15101304989) (lf 141304359002305)) (node (lf 35736342732817) (lf 106115691405495) (lf 129757943185604) (lf 3547567)) (node (lf 8486322024707295297670) (lf 118210990497927) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 126455112319016) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607919) (lf 8855378520966094717072) (lf 16577781975)) (node (node (lf 12282224775) (lf 139651399532616) (lf 12282224775) (lf 12282224775)) (lf 35738221977645) (lf 69825364451359) (lf 3293443)) (node (lf 123708011454621) (lf 1581121) (lf 9076870068535266394278) (lf 3440993)) (node (lf 1044931881915957412) (lf 1044949476249747592) (lf 140203773452495) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 109961766567966) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 927837191354310790) (lf 13087719478) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 14967038151) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 8265145767599913156766) (lf 3375401)) (node (lf 11611218085) (lf 9445602264933595480224) (lf 16175145161) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 14966972615) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 103366241173668) (lf 9224371956933029675162) (lf 14093884496544902529086)) (node (lf 10551960982613844549646) (lf 35738356146207) (lf 1153045214564942032) (lf 3424567)) (node (lf 88858040197222780681601030) (lf 1679557) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 1630343) (lf 16912449571) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 123709085573265) (lf 974951)) (node (node (lf 12147925125) (lf 16107724912) (lf 12147925125) (lf 12147925125)) (lf 94905178124558541550665754) (lf 14832738461) (lf 141304224686305)) (node (lf 10805829789) (lf 106115691372703) (lf 129757942939812) (lf 3244363)) (node (lf 57727112241189) (lf 127008023044231) (lf 69826572574767) (lf 109960827043856))) (node (node (node (lf 11342585993) (lf 139649252048936) (lf 11342585993) (lf 11342585993)) (lf 106114751766673) (lf 1761491) (lf 2056315)) (node (node (lf 963870386419810438) (lf 15772336214) (lf 963870386419810438) (lf 963870386419810438)) (lf 68723839311917) (lf 69825364353055) (lf 3416479)) (node (lf 123708011454609) (lf 1441187619047702560) (lf 9076870067985174806694) (lf 3539297)) (node (lf 1044931881915941000) (lf 1679555) (lf 8855513644349823500462) (lf 109961632350236)))) (node (node (node (node (lf 1597575) (lf 15771877406) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 15906611405) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 712777) (lf 139105067180253)) (node (node (lf 88521223397525) (lf 138554572243056) (lf 88521223397525) (lf 88521223397525)) (lf 139100905906333) (lf 53332690051105) (lf 3162411)) (node (lf 12148121765) (lf 581699) (lf 1080992019110232232) (lf 3408249))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 14966972559) (lf 2023603)) (node (node (lf 12147925139) (lf 139650862661696) (lf 12147925139) (lf 12147925139)) (lf 103366241058964) (lf 68725718491165) (lf 9445881521099734106334)) (node (lf 8191210140627843104910) (lf 69823216705591) (lf 1153045214564843680) (lf 3522875)) (node (lf 127005875314855) (lf 1630279) (lf 16175177933) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 114912724066449) (lf 8523800663)) (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 16845873339) (lf 69825498701915) (lf 1157564759124345056)) (node (lf 15100813471) (lf 140200686117023) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 10920940892388331929608) (lf 1646665) (lf 110621361578709332567638062) (lf 131951059927056))) (node (node (node (lf 7379454313395251101828) (lf 13087703092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607913) (lf 14698569875) (lf 8523833435)) (node (node (lf 10738630792) (lf 126458870415456) (lf 10738630792) (lf 10738630792)) (lf 68723570810909) (lf 140202833862875) (lf 3383707)) (node (lf 319523) (lf 106115691421873) (lf 62129454243881) (lf 3178861)) (node (lf 1433773) (lf 1794255) (lf 62129856946225) (lf 15771861020)))) (node (node (node (node (lf 1089541) (lf 11274616867) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 5436465223) (lf 958563)) (node (node (lf 10109185075051814354963) (lf 138550679928886) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 11363464594523139899412) (lf 14832853203) (lf 139104127525053)) (node (lf 121506572181645) (lf 9298010295745849426076) (lf 141302345490653) (lf 3309867)) (node (lf 1368103) (lf 1630403) (lf 876643) (lf 3506553))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 62128917192777) (lf 1859795)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 1396180759832092722) (lf 16980353243) (lf 9445881518900173848766)) (node (lf 53328528793629) (lf 69823216672799) (lf 15906709701) (lf 3408193)) (node (lf 127005875298439) (lf 118211393167559) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 11342520455) (lf 11342520455)) (lf 62126769446929) (lf 123709085524113) (lf 7986667575)) (node (node (lf 1761415) (lf 13422649416) (lf 1761415) (lf 1761415)) (lf 1548349) (lf 69825498701903) (lf 3162371)) (node (lf 10805813393) (lf 140200551833759) (lf 131407277777095) (lf 3178845)) (node (lf 128104984289447) (lf 1044949476249747652) (lf 132507192058031) (lf 10469269532))) (node (node (node (lf 25840603766799) (lf 126455917625396) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320616) (lf 14765670596) (lf 16980598971)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 140202833862863) (lf 3178773)) (node (lf 1368227) (lf 141300197744801) (lf 7584161833) (lf 3244399)) (node (lf 1433763) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563719991326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 7315628109) (lf 132507057660081)) (node (node (lf 113810124972175) (lf 139650057355316) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 1761367) (lf 2072701)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472885) (lf 140202699579599) (lf 3227941)) (node (lf 29139809902597) (lf 869299194305052832) (lf 132506789404873) (lf 3457393))) (node (node (node (lf 9463472261) (lf 12215148598) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 14027448519) (lf 1007667)) (node (node (lf 1728659) (lf 117660629778496) (lf 1728659) (lf 1728659)) (lf 11363716799950764670996) (lf 14967070875) (lf 1153060608667254972)) (node (lf 1302559) (lf 35738356211759) (lf 141302345474257) (lf 3522869)) (node (lf 56627600613383) (lf 1646789) (lf 2056427) (lf 3391869))) (node (node (node (lf 1171591) (lf 1925283) (lf 1171591) (lf 1171591)) (lf 62125695688745) (lf 132505178595529) (lf 958517)) (node (node (lf 1482901) (lf 1925187) (lf 1482901) (lf 1482901)) (lf 1531963) (lf 139103322218701) (lf 141304358904033)) (node (lf 53328528777233) (lf 106115691405471) (lf 129757943185572) (lf 3342663)) (node (lf 1384489) (lf 127007083520135) (lf 69826572574823) (lf 105562780467216))) (node (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 132503030849681) (lf 8855446076609906966672) (lf 16577781943)) (node (node (lf 14429708423) (lf 123159664394326) (lf 14429708423) (lf 14429708423)) (lf 35738221977629) (lf 69825364418639) (lf 3326211)) (node (lf 12953329809) (lf 35738356162593) (lf 8781695141208057757862) (lf 3473761)) (node (lf 8560081976655523119240) (lf 1044949476249731208) (lf 140203773452463) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 117658348077086) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 14832738501) (lf 9445818464107210014896)) (node (node (lf 6493974569610265067656) (lf 109963377180726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 1108007568553951430) (lf 14020088513050138345532)) (node (node (lf 33537051025429) (lf 16913358972) (lf 33537051025429) (lf 33537051025429)) (lf 103915996946589) (lf 9371954918371161129118) (lf 3424553)) (node (lf 99517145063557) (lf 1153027620231053472) (lf 16175145129) (lf 3391859))) (node (node (node (lf 10000375941) (lf 1335363) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 16040714439) (lf 2056439)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 103366241173652) (lf 1810525) (lf 14093884496544902398014)) (node (lf 12819112095) (lf 69823350956079) (lf 1013431976714698912) (lf 3473719)) (node (lf 96218610196615) (lf 13758931077) (lf 13429734148749316948012) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 132505178595473) (lf 974935)) (node (node (lf 1302675) (lf 16912449603) (lf 1302675) (lf 1302675)) (lf 12819341499) (lf 16980353181) (lf 141304224686273)) (node (lf 123705863954589) (lf 140200686117047) (lf 1892455) (lf 3293515)) (node (lf 26940786663433) (lf 7896134315035445444742) (lf 69826438291535) (lf 117657408552976))) (node (node (node (lf 13490069641) (lf 100067638165556) (lf 13490069641) (lf 13490069641)) (lf 132504104607917) (lf 1794259) (lf 8523849851)) (node (node (lf 1319061) (lf 131955757547606) (lf 1319061) (lf 1319061)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 1908841) (lf 3228003)) (node (lf 385069) (lf 1794253) (lf 9372026984762365821102) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 14832738445) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 12214689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 794697) (lf 141304224653533)) (node (node (lf 121508719730843) (lf 139654083887216) (lf 121508719730843) (lf 121508719730843)) (lf 7084401006900703232156) (lf 6510338129) (lf 3195179)) (node (lf 11611185285) (lf 680003) (lf 1925227) (lf 3424633))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 1220755) (lf 13422362691) (lf 1220755) (lf 1220755)) (lf 1499191) (lf 12839366271999406604316) (lf 9445881521099734106302)) (node (lf 1318945) (lf 69823216705567) (lf 1153045214430625952) (lf 3277119)) (node (lf 127004935774343) (lf 56630687899719) (lf 16175177901) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 100066832859176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416572945) (lf 132506252353741) (lf 8523800631)) (node (node (lf 1499295) (lf 117661166649416) (lf 1499295) (lf 1499295)) (lf 12819325083) (lf 53332690034719) (lf 1157564759124345024)) (node (lf 106113677910161) (lf 140200551866551) (lf 108203214755541699262988326) (lf 3424599)) (node (lf 10920940892388331913224) (lf 4899528713) (lf 110621361574202983892762670) (lf 138548129792016))) (node (node (node (lf 918828891648401540) (lf 109963242962996) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 14832787653) (lf 8523833403)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 123710025195679) (lf 3178761)) (node (lf 417827) (lf 141300197744829) (lf 7047274569) (lf 3309933)) (node (lf 1417379) (lf 1925327) (lf 62129856913489) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 7449747535) (lf 958515)) (node (node (lf 1220755) (lf 139650191573046) (lf 1220755) (lf 1220755)) (lf 11363716799950764785700) (lf 16846135515) (lf 1153060609606910172)) (node (lf 6936696433977169445004) (lf 1564735) (lf 123710025212065) (lf 3326251)) (node (lf 30239724216359) (lf 1728707) (lf 1007723) (lf 3539321))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 62127843385361) (lf 1859763)) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (lf 1396180759362289702) (lf 14832853149) (lf 9408965512754617893054)) (node (lf 35736342749201) (lf 69823216607263) (lf 15906709669) (lf 3440961)) (node (lf 6715398561535624495238) (lf 127007486189767) (lf 16980484301) (lf 9663963152))) (node (node (node (lf 13490004103) (lf 109962437656616) (lf 13490004103) (lf 13490004103)) (lf 106114751783081) (lf 132505178546321) (lf 17114783975)) (node (node (lf 1761463) (lf 15772221512) (lf 1761463) (lf 1761463)) (lf 68723839311931) (lf 69825498701855) (lf 3187075)) (node (lf 12953329821) (lf 140200551768223) (lf 131407277777063) (lf 3211615)) (node (lf 128104984289445) (lf 936859236700815496) (lf 140203907735759) (lf 10940022812))) (node (node (node (lf 43432789811215) (lf 12080472116) (lf 43432789811215) (lf 43432789811215)) (lf 8855234388183685070992) (lf 14765670548) (lf 17114816731)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 123710025097375) (lf 3293461)) (node (lf 1466531) (lf 106115557105825) (lf 7047028777) (lf 3285391)) (node (lf 1532079) (lf 5436448837) (lf 13577312605488242360368) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246e09d832906d9 0x247644884931125 0xcf448fc66f0d5d 0xd4c10349218cae) (w 0x1b2c29b43498692 0x249620980769247 0x123a493c305055d 0x1d52494c6610a0e)) (q (w 0x18a415f47558f62 0x1ec4394492b8aae 0x24be26f8920925b 0xaea498c7a90f4d) (w 0x6240f9833b033e 0x1b7c37187050e32 0x195c00386dd0dc2 0x24d62e386ac9267))) (q (q (w 0xff403d80830125 0x18cc31c86b48107 0x24de2d9869e8127 0x28408149398cf6) (w 0xb4c0854115822a 0xaf249dc121024a 0x24fe357893d8c4e 0x1bbc37887b50e62)) (q (w 0xff2377c7570eb2 0x11fa378c4ff09ee 0x250634f87578c72 0x1a7a4a1c2850579) (w 0x1ec43d749458cf2 0x1abc4a4c7a5128f 0x19bc32a84eb0d1a 0x33c06a801a9297)))) (q (q (q (w 0x253e1d48480929b 0xd441034951819a 0x1ec43c94347868e 0x1b1435143518f5e) (w 0x31c23f49538cf2 0x255e3d4873c92ab 0x20424acc7a30e95 0x1a8a4adc16b02a6)) (q (w 0x1e34316495d8cf2 0x1b2c298478d8dea 0x1c963cc872492bf 0x1c824b0c5710bfd) (w 0x259615d8963925a 0x22924b3c3a707c5 0x15124b4c8590b22 0x16442a2496b8b66))) (q (q (w 0x25be1e1856892db 0x1c8a3b4c76b0ed1 0xe8c23e497192ae 0x25d633c86a092e7) (w 0x1cea4bbc32b0d5d 0x1b0c4ae49798f62 0x25ee496873a92bb 0x1f8a0c5c18b040d)) (q (w 0x18d4157497d818e 0x2606134820692ff 0x14da4c1c3a30909 0xa14151498588b6) (w 0xa9c30f829c930f 0xa9e0638854853b 0x1e0a4c4c0c710ed 0x16cc353498b8f62))))) (q (q (q (q (w 0x263e0638886931b 0x1d3a4c8c0c71105 0x7cc1f4871d0ec2 0x2ec14982ae9327) (w 0x265e18386a2932b 0x26660a98355071d 0x1c7e0f986e90e3d 0x1e524b2c965130d)) (q (w 0x11fa4cdc7230f52 0x19444b2499d88da 0x19f41034965850a 0x25f6060897c933f) (w 0x81a4d0c4cf08fd 0x1ea439149a38426 0xd5e1ab8206934b 0xdc44bcc9790f5d))) (q (q (w 0x26a64b88372934f 0x26ae43d816b10e1 0x26b6473816b114d 0x26be0b0815f1151) (w 0x26c60b0814d1021 0x26ce0bd817d03d1 0x1cfc4dac7990f2d 0xdc44dcc66b136f)) (q (w 0x1dc63d887709377 0x14b24dec67b0959 0x1c740f949bf898e 0x2706261895c8e3b) (w 0x270e0aa85010a69 0x7aa3d7c98b0f5d 0x17c24c5c58b036e 0x103c1fe49c5885e)))) (q (q (q (w 0x14d429b842d0936 0x272613a838e938f 0x202e3ff880b0035 0x272e06c80dd01a6) (w 0x20e445e894d101d 0x34400d494d9396 0x9d40f549cd81b6 0x273444f49cf8b26)) (q (w 0xefc46b49cd91aa 0x1c943d549d18792 0x274e3cc87aa8e4b 0x260a4eac4b30d19) (w 0xe9c24049d7899a 0x276e09b837293b3 0xae24eec3b30901 0x277e194891b12f6))) (q (q (w 0x1a324f0c92d0f49 0x1cec3d2836d0a32 0x195c15d87290f62 0x151228cc66f0656) (w 0x11f24f1c409081a 0xcac15d49e5875a 0x255e4ab87a693cf 0x2f407a49e986da)) (q (w 0x1c3c3cc873e817b 0x122c379875a93d7 0x192428c475b8e66 0xe9c2a4451985d2) (w 0x1a0e341864293db 0x27be34686f30f59 0x27c61f489590ef5 0xcc41b849f38ba6)))))) (q (q (q (q (q (w 0x19e435a49f58286 0x1ed43cc872c93ef 0x27e635782bb0e5b 0x1c38c87910dc1) (w 0x152410f85c293f7 0xc4410349fd8a8a 0x1c3e3cc870e93ff 0x1a32180c30113fd)) (q (w 0xac24ffc6ed0f4e 0x1ca415f418b8316 0xa1414f46f58dea 0x280e14782b09403) (w 0x279a502c5a90a89 0x16fc2a249e78cae 0x282614282ba940f 0x6442a34a0b8cae))) (q (q (w 0x1b9e37486e6941b 0x1a22374c76b0eb1 0xcac50547598cde 0x27e619589f89417) (w 0x1a32507c67b0c85 0x60c1514a118cde 0x28561a2838a9427 0x1a3250bc7a50d19)) (q (w 0x25c41b64a1993d2 0xff250dc2a112e3 0x185430784270b7a 0x8643064a1d873a) (w 0x19744a14a1f8c2a 0x288e34082069443 0x19241b989570d15 0x16b43454a2585d2)))) (q (q (q (w 0x28a62fa868a944f 0x1b8637186e1000d 0x1b8e11c82330711 0x16ba231c4630c19) (w 0xfa43a486df0eea 0x1c4e37987129457 0x81a399c6f30e65 0x1bcc3934a2d8362)) (q (w 0x1c9e4fd81f28de7 0x7ca4fdc5a90d11 0xc7c35f47198e32 0x1d341f44a2f8576) (w 0x28c617c82068e9b 0xbfe18782ff040d 0x169c31d82d50315 0x1e1e3c487868317))) (q (q (w 0x19fc28281010959 0x28d610d82ae9467 0x1f32054c0a90531 0x151a51bc43d0882) (w 0x189c3574a398b82 0x1b7c36e80069477 0x1b7e3c487108dbb 0x288a388c34f0d6d)) (q (w 0xca416047898b4e 0x19e435b4a238cba 0xb0431182b8947b 0xb0614282be8573) (w 0x28fe05684af08fd 0x1d0a520c3b30a91 0x189c34649ef93de 0x1c8c3d382a11487))))) (q (q (q (q (w 0xecc24246ed8dda 0x1e9e1d383e68e47 0x1afa522c3a708f9 0x195c4fc4a4786b2) (w 0x1ca43d8870c93f3 0x1ec603680968e53 0xa7a524c3291411 0xbcc345497192e2)) (q (w 0x25643af4a4b8b5a 0xb4c18c495987d2 0x291e3408a46949b 0xdca527c07301e9) (w 0xbd43f34a5184ae 0x4d4067810894a7 0x28c61818a3094ab 0xac252bc21b0635))) (q (q (w 0x9dc3d84a598332 0x296e4b182a08f63 0x29762a484110a8d 0x1aba52fc46d0901) (w 0x183a530c4eb0662 0x28c2531c615081a 0x29961c7838b04c6 0x1aaa09ac08b0269)) (q (w 0x116c3094a678b8e 0x3e407d899294d3 0x1aac3d785fe81f3 0x1ebe27c848e81f7) (w 0x29ae23984f3091d 0x29b61c882130569 0x19a41a784fb0d71 0xc1c4878a3094df)))) (q (q (q (w 0xbec184820694e3 0x29ce28086b885f7 0x264a53ac42f0bdd 0x159253bc5cf0ba2) (w 0x1e643c24a798a76 0x3d401582b094f7 0x13ac4904a7d8186 0x29fe132838e9243)) (q (w 0xe3c1c8834b05f5 0x81c17d8a149503 0x2856540826f04ca 0x131c540c4510a6d) (w 0x2a1626985349507 0x200a07dc66f01f5 0x1bc643a88810de2 0xe2c1c8826f068d))) (q (q (w 0x2a262258534950f 0x2a2e22584f90a69 0x5f411980db0385 0x1a405e4a8d858a) (w 0x1f603e80f8951f 0xd3c35b855f0589 0xabc1678a5681f3 0x9bc1034a578562)) (q (w 0xe2c1c883450696 0x274e4e987969523 0x1b4c3074a938d1a 0x2a5e1a28206952b) (w 0xb1207fc0ff05b5 0x29ba16dc663069e 0x15e446d4a6f8d96 0x16a42a54a998afe))))))) (q (q (q (q (q (q (w 0x2a762d986a09537 0x15a24d1c2351345 0xa444d14a9f808a 0x2a861c882af056a) (w 0x15a2551c0c70901 0x18fc1584aa58cbe 0x2a9e332856c8c7f 0x2a8a554c237071d)) (q (w 0x8dc35b4aab88da 0x2abe2068536955b 0xe2a373c6e7000d 0x28c2558c2dd063e) (w 0xd2c5184ab384ca 0x298255ac391071e 0x17640e14ab78caa 0x198c35b82c50bc2))) (q (q (w 0x2aee198894a9573 0xc6a1abc35b06ad 0x15bc1f34abd83fe 0x2b0611d82c4957f) (w 0x171c1b789790d65 0x25e61e383e486df 0x1e5a51aca350561 0x24076479794f6)) (q (w 0x1ba42454a7b8016 0xcc41b746e98f6e 0x171c2fe436f89d6 0x96412b87d48f6f) (w 0x2b0e0618a588fab 0x1d0a562c52b01e9 0x1e2435b47438e8a 0x116c2c383e4958f)))) (q (q (q (w 0x56c1a3838e9593 0x1dce3cc87729597 0x81a3ccc4c308fd 0xc72566c30b05fa) (w 0x28f2567c1f503fe 0x1ada568cacd046e 0x14ec2b14ad38c76 0x2b5e016848095ab)) (q (w 0x2b663e3825b1161 0x1a7a381c7450e05 0x19bc3564adb8a7a 0x2b261e38ac895bb) (w 0x1f92530c66f14c1 0x1e2256fc89d05de 0x2b8635e86b90bc2 0x2b8e47182ef0fd9))) (q (q (w 0x250432085430561 0x31c2618955090a 0x298419889a695cb 0x121426089fc934f) (w 0x238448183a70a76 0x15bc2bf857d0af2 0x15fc2be88e095cf 0x2ad45598a9095d3)) (q (w 0xc0c13783909567 0x1a7c31b854a956b 0x18ec2d086a095d7 0xc1c1c582af1542) (w 0x1aec31786bc9543 0xa3c14980ec8c5f 0x1af6275891e8d77 0x702492c0331249))))) (q (q (q (q (w 0x5fc14c41c182fa 0x1a162d386848533 0xf4a2f8c5a30be1 0x168c2f643d3873a) (w 0xf461ce83d08bdb 0x6fa1e7c39d079d 0x5f40e241bf82fa 0x70e0be81c2838b)) (q (w 0x170a2f7c5a30bdd 0x5ec0cd45c38b42 0x27162d189c48337 0x268a054c2d90151) (w 0x168c53a49a382f6 0x2fe05f892694eb 0x16ba2d8c5990b61 0x5d40d645af8b32))) (q (q (w 0xeee1ca83ba835b 0x175a2eac59b0ba9 0x166c2e945d78b36 0x14e62ce85388ba7) (w 0x261a0c4c1730311 0x1844c5459d8c8e 0x261e42989cc924f 0x1aba4c5c6531269)) (q (w 0x195c4bb49cd8c96 0x2596323896492ef 0x1af2530c65514c1 0x195c37746bd8caa) (w 0x271e1cd89c68ddf 0xdba50ec1fb1439 0xe04568436f8cb2 0x3e633180f895a3)))) (q (q (q (w 0x29da4d3c655134d 0x540414a778b36 0x24ce0b989328107 0x92003c6e5000d) (w 0x1bec04e40258dd6 0x1b9638a81f2813b 0x7ca375c71703e5 0x1cd416641f38e36)) (q (w 0x1bee3a483e8859b 0xfa238ac74b07d1 0x1d441f447178e9e 0x14e63b7853887d3) (w 0x92316c78f0c59 0x1ea431640258f52 0x1c063b587008c5b 0xb3204ec76b0139))) (q (q (w 0x1e8437242cd8e8a 0x1bee3d086fa8dcb 0x1c52375c7a30dd5 0x1e4438347158f46) (w 0x1c2e3c8870a8e0f 0x7ca29cc7910a71 0x1d8437f41f38efe 0x1e3b080068dff)) (q (w 0x1be238bc7610e2d 0x232400d46f98e72 0xfce1f9801a8e37 0x6a1cfc39f0035) (w 0x20b400d439b8736 0xe4e1c9801a8e6b 0x6a1cec39d0035 0xfb400d43a18742)))))) (q (q (q (q (q (w 0xfe61fc801a87db 0x6a39cc85d0035 0x228c00d47459172 0x1d2e468801a8e93) (w 0x6a3a7c8d50035 0x22f400d4751919a 0x1dae446801a8ec3 0x6a3b7c8c50035)) (q (w 0x21d400d477f9182 0x1e463e5801a8f1f 0xff200dc7eb0035 0x20c41fe40198032) (w 0x3e00783fc8f43 0x1e8200ac01507f9 0x211c38d43fd908e 0x2a60bf80a88e37))) (q (q (w 0xe4a39ac1710e69 0x6041d04393905e 0x14e60bc85388743 0x1d1239cc81f0e71) (w 0x20ac3a44745906a 0x1d2e427874a8e93 0x1d423a7c8530e9d 0x20e43b047519096)) (q (w 0x1dae413876a8ec3 0x1dfa3b7c8410edd 0x208c3c7477f907a 0x1e463e087908f1f) (w 0x2b4200dc7df0035 0x2404147a186ea 0x54007839e8107 0x11c404985df0f47)))) (q (q (q (w 0x18f454d86908f53 0x1f062428481095e 0xda23e5c9b906e5 0xda61948a2112f6) (w 0x16e43d484fd0f45 0x2504238846f0b42 0x26ea2dcc4c308fe 0x17c56447a38662)) (q (w 0xb9c17487f88f53 0xa2414387268fd7 0xa7415081870513 0x116c2c687a6904f) (w 0x20b61d583e68f4f 0xe6a418c58d08b6 0xaf242ec0db01a2 0x1cc3d348758652))) (q (q (w 0x228e3338568911b 0x1ccc15e48b9836a 0xcf449087b9117b 0xc6a460c64f050a) (w 0xac42a382910b6e 0x163c0c8863f056a 0x16d422b860c918b 0x13d427e80149193)) (q (w 0x234611186a2919b 0xaba46ac33d1441 0x18ec3408a350636 0x19ac4cd82a0946b) (w 0x26dc1b6499b850a 0x2b2617387ca9537 0xcc454dca9b0cd5 0x2dc062873895a3))))) (q (q (q (q (w 0x116c2c983e495db 0x16242ec860e95df 0x13a4271871695e3 0x220c2e3887c89c7) (w 0xcc4194889e95e7 0x26ee12e89ba95eb 0xf8a4dcc9b91235 0x34406d885d073a)) (q (w 0x2be60c782b095ef 0x2bee17482ef0fc5 0xe6a57ec44b0a59 0x12144aa8aff88e2) (w 0x4ac03e812c9603 0xda203ec12d00fe 0x296c510407f85ce 0x1ce2096c329050a))) (q (q (w 0x1e3a1b4c0db01a2 0x180252dc0db01a2 0x6c43c44b038f2e 0x2bc435b85650b6e) (w 0x163c29d865f0bb2 0x2c1e0da8564960b 0x1e84584c353071d 0x26a414f47a1959a)) (q (w 0x98c1368a969353 0xe3a54bc3910716 0x2b341318b0b8696 0x1e841c54a97952e) (w 0x1a8c10c899e8f43 0x69c39342198d4e 0x19e435c47278342 0x60c0ce81d0933f)))) (q (q (q (w 0x9b41318206961b 0x3fe14880fe84db 0x2c3e2cc859b0bf9 0x2c460ba817303a1) (w 0x1dde38b87770b61 0x1ea589c28d0579 0x137c3594b158826 0x3341c94b17867a)) (q (w 0xf041ef4b198176 0x133c065847e9637 0x2c7e1de8928963b 0x1d22590c4cb12e5) (w 0x2c8e00780150032 0x1d3a592c1a3057d 0x2c9e489800f002a 0x1aba594c5c70aa5))) (q (q (w 0x166c2fd4b2b866e 0x251c49f4b2d8b32 0x1d8e3b687630e66 0x16642cf868b1219) (w 0xd0c0f98736927f 0x2b423f42c98592 0x2cbe2cf86888687 0x123a598c6730d19)) (q (w 0x8ac3564b338cca 0x1b144ba4b358452 0x19941e1848e966f 0x2cee14782ae9673) (w 0x267a59ec6c113ed 0x18a42ab4b3f86ba 0x8a611482ba9683 0x2cc2597c599165d)))))))) (q (q (q (q (q (q (q (w 0x176430a4b3185be 0xacc31d86a29687 0x167c2cd86aa968b 0x2d262ec862e968f) (w 0x161c5a5c3c30ac5 0x11b42414b4d8bb2 0x2d462d4869e969f 0xe6a5a9c32506d9)) (q (w 0xc8c1b64b558072 0x8c0e94b5785be 0xc1c4278a7096b3 0x2d560bd8b5494e3) (w 0xdc2591c8af1645 0x19dc3564b5b865a 0x120420784d096bb 0x2d8600c839c96bf))) (q (q (w 0x1ada5b1c7810ba5 0xb7c5a94b658692 0x17740dc856496a7 0x3c00a876096cf) (w 0xf7a5b4c8ed0032 0x1d0c1b64b6b8746 0x1acc31086b096db 0xaf431389768d63)) (q (w 0x2b1a359c92d128e 0x1b2413782650692 0xe360ab838c958f 0x2b1c2c385d914c5) (w 0x2ce25b7c6c90bb2 0x27a45084b3988da 0x19f435049e98656 0xc042dd86a096e3)))) (q (q (q (w 0x545aa4b73840e 0x12cc1778a1896eb 0x137426a874c9433 0x244c00c8b2689ab) (w 0x2c9e32b86ac8e9b 0x2dde1378265040d 0x2de60bf817b0559 0x2d8226ac4d50d55)) (q (w 0x1d425b0c3bd078a 0x2dee4858019002a 0x2df639d892d0579 0xe72359c6570d65) (w 0x195c3b14b7f8176 0x5fc50783fc8ec7 0x1aca507c3a1073a 0x8ec0df46b38656))) (q (q (w 0xf925c0c5690ac6 0xf7202dc05b08be 0x120222fc3e5005a 0x127c3424b838176) (w 0x2e1e33786aa970b 0x1afa5c4c47b0565 0x9245ad4b8b86c2 0xc9c0d482ba8493)) (q (w 0x6ac15f4b5b8cb6 0x107c20e8552971b 0x25c0138094883f 0x2e46281848e971f) (w 0x1a2a5a6c6611699 0x10bc1e84b9385d2 0x3c1ce455d8aba 0x120426084b9013e))))) (q (q (q (q (w 0xf3a5cac04d08fa 0x1236026842d091a 0x25404b802700f5 0x2e5e2228534804f) (w 0x11c0464b9989fe 0x47403d408d886a 0x25c10b802f082e 0x10b41e9402f8122)) (q (w 0x1a406180f4823b 0xd241818a6c842f 0x1b4455044178d96 0x29b63318a3c886b) (w 0x2a862d986cd0d3d 0x1e825cdc4c30909 0x2c2a3d0c34f0cc6 0x2a4417e8acd16ee))) (q (q (w 0x2e7e2db8348973b 0x2b1e32f85d9158d 0x2a7a5d0c2d30211 0x16d430b40438086) (w 0x2e8e0158a40953f 0x247c33789ff0f65 0x1e825d2c4b305ea 0x15840e14ba78d8a)) (q (w 0x28f22b0c04f0476 0x1b3c5ce4ba98d8a 0x2eb603180f49757 0x18025d7c0450e71) (w 0x17c1cf4bb18882 0x2ed62e386b09767 0x2ede55a83490715 0x2ee642f857710c9)))) (q (q (q (w 0xad25ddc04101e9 0xb401c80f50706 0x2efe31f8548977b 0x2f062db81950a8d) (w 0x120a5e1c57b10d1 0x19043528bc58a86 0x151a5e3c2af0c76 0x195448f4bc98a76)) (q (w 0x2b0611f8ac09797 0xb6a5e6c3a70909 0x2f3e0dc85e715a6 0x1aaa5e8c04b0385) (w 0x194c53345cb8b96 0x2f4e236847c94cf 0x185a5eac4c30d4d 0x5b454b4bd788b6))) (q (q (w 0x2f6622d8534952f 0x2f6e0ba81770575 0x190a5eec92d0f25 0xdc23f4bdf8a76) (w 0x2f8e1c98be188fa 0x2d5205ec0670179 0x2f9615a82af0526 0x4063f481011011)) (q (w 0x2f9e27586ef0915 0x11fc050c0a10725 0x12842548be997c2 0x28a651486ac97d7) (w 0xe5453084eb0dd1 0x18ba374c65d072e 0x3140504bed8bc2 0x2fbe22d852c8143)))))) (q (q (q (q (q (w 0x3245f8c3a90909 0x4fc0a2810097e7 0x2fde24988ba97eb 0x158a5fcc1990565) (w 0x2fee32f85e5077e 0xe4c08482d917f1 0x2fe60c882b485b3 0x2ff632f85d90d69)) (q (w 0xa14174878d142d 0x276250bc399072e 0x22dc0508bff88da 0x22fc24988bb092e) (w 0x2fa62368be89803 0x412601c4390a5d 0x2d2a602c16102aa 0xe545f34b4b8cca))) (q (q (w 0x260c45b4be7872e 0x2ac23f4c07892a 0x302624a88b68157 0x12141d480a30725) (w 0x2fa445d8c090142 0x7660ec856497d3 0x177c605c4fd0c5d 0x41c00c82d7181b)) (q (w 0x3c1c94107820a 0x303e22582d78032 0x41a608c8c70816 0x1b1c4e184c1098a) (w 0x2e8416c4107918e 0x19bc50b88730146 0x130c26288cf0c8a 0x41c4698651095e)))) (q (q (q (w 0x2fac6008be91822 0x3d2083c88b1142 0x18f42a582d98056 0xecc0fc84810b86) (w 0x2fac1c98c050212 0x2e8624a88ba942f 0x130426280a3142d 0x41c6008be90986)) (q (w 0x54c08241078142 0x1a445b4a1782be 0x285c1c980f5092a 0x2fac08380a10146) (w 0x301624b88be9803 0x36445b8105098a 0x300445d80f500d2 0x2840518393142e))) (q (q (w 0x2e02050cbeb020e 0x28e33283c30a76 0x19bc31687950cd5 0x285e10f819a820f) (w 0x1a8a5f5c3a70f81 0x2845f44c01861a 0x2fa622b8c0e8143 0x177c607c50b0c5d)) (q (w 0x304e26786a49823 0x170433c830b0d41 0x305e29d89ec982b 0x19e43c6865711a5) (w 0x30661cc83970cda 0x103e23f840f0901 0x2625afcb5f08fd 0x2df41b6409984ee))))) (q (q (q (q (w 0x306e12b837096fb 0x25da5f4c8c717d1 0x19743ad49778cde 0x202445d83291442) (w 0xe5c1ca850109f6 0x12bc2974c1d89a6 0x13042424c1f8872 0x308e026848e9843)) (q (w 0x52380c7010e61 0x134c29647318852 0xe9c2a24c258872 0xa1432482a0984f) (w 0x60c05687c09853 0xa82615c29f0542 0x1740f54c2d815a 0x190434d82ae985f))) (q (q (w 0x30c60638aa3090a 0x422619c2e70541 0x2682255c67d0956 0x30de2368c358182) (w 0x28261cc2f50541 0x128423f4c3b81ba 0x30ec5fb4c3d8952 0xc5c25489549877)) (q (w 0x1a7c16982230212 0xd9426184ab0d46 0x31061e383e2987f 0xcac5f380d51011) (w 0x30fc3618be791a6 0x222c32880a10022 0x14c261fcc3b117e 0x42408184a702b6)))) (q (q (q (w 0x228436886a305a6 0x30ec45f84c3187e 0x42605080110956 0xf1c29d81b71549) (w 0x14c420887308957 0x2282398c69f0a6e 0x1cc436886c317ce 0x30f423f8b9b0c72)) (q (w 0x28446381610182 0x424264888b0ca2 0x1a8a084cc3b117e 0x1c0415e44c98c72) (w 0x2abc353412b8256 0x262c30d866a8e03 0x14c2398c6510656 0x22ea552c6d102d6))) (q (q (w 0x426050810901ba 0x14bc36b845b1811 0x1ba440481550a62 0x129c46783650d52) (w 0xbbc08046e98942 0x9741b883730652 0x117446587c917ea 0x129c298852f0d8e)) (q (w 0x25ec43a41018942 0x20243f484a79236 0x27623e4c15502c2 0x1cf44d282a1015a) (w 0xa1417487c90202 0x125445b895510e6 0x191432886e911a6 0x22ec25084a9119e))))))) (q (q (q (q (q (q (w 0x354082410181ba 0x2f32254c0110182 0x35408286e9898a 0x42408080110952) (w 0x222c0508c3b117e 0x41606e8ba08203 0x11fa254c2850541 0x22da3e4c0c1098a)) (q (w 0x4060508101020a 0x40c18f82d30715 0x1b2c00880d5057a 0x24b43c6866f11a6) (w 0xa1417a82a10e42 0x31c06088730fd2 0x19441cc8397015a 0x5ac07a816b0c8a))) (q (q (w 0x228408288b700be 0x22fc08488cf0202 0x28644580a11876 0x2912080c2750c2d) (w 0x545f4410388da 0x4262368954820b 0x11fa557c0c71799 0x5416b4ba188e2)) (q (w 0x79411c838e85af 0x2dc62d98b7097cf 0x102c22588c70209 0xb5e46382d6820b) (w 0xe4a5f4c7930cd5 0x2aac06983b301ba 0xe7a5fac4951176 0x2c644ec847100d2)))) (q (q (q (w 0x1e9c1d383dd008a 0x2c662c6845b105e 0x22da61dc0691061 0x2c6a58ccbf51632) (w 0x13041d382d7088a 0x30f602f8aaf0972 0x152c61fc2250b85 0x11c41cf81990076)) (q (w 0x31c2618aa30c7a 0x20bc55784c1074e 0x276258ccb19187a 0x311605a8c4388e2) (w 0x30f458c80690726 0x30f627f852e9633 0x22da623c6d1132d 0xdaa58ccb1917ea))) (q (q (w 0x19fc2564bf58656 0x10ac3174c4989ea 0x308c1ce4c4b8852 0x22ec330892901a6) (w 0xecc1d388b7092a 0x234c3e084fd08ee 0x18b414f866f0306 0x1e7c3ca86f31262)) (q (w 0x20bc4cd866b015a 0x191c1428399072e 0xbd426084b905ae 0x130c46784c50fd2) (w 0xefc1ee44778ca2 0x22dc46183a7189b 0x11dc2b7857b0ae2 0x313e26084b905ae))))) (q (q (q (q (w 0x230c2bc888d10b5 0xe9c1ee4c51877e 0x12e416b8c5118a7 0x2cca628c56f0982) (w 0x22ec1e4846d09f2 0x22dc2bb84951186 0x130425c82d718a2 0xe641cb81069667)) (q (w 0x20244dc88a0820f 0x13f429a89c302d6 0x2ccc08388d30d8e 0x1fa417a8c4f1196) (w 0x131426088cf05ae 0xa1432884c30972 0x15ec23b41078c8e 0x41422288cb116e))) (q (q (w 0x41c20584b905ae 0x3740698be2820b 0x22dc24a88bb08da 0xb9c2534107888a) (w 0x1fa4450880908ef 0x19440b0816b02aa 0x41c2978873050a 0x2352083c873020a)) (q (w 0x234c45d875b8eb6 0x13fc27e84f91012 0xe5c1ca810709a6 0x1d6a083c8730ca2) (w 0x1d6e3288397072a 0x31405b80d50725 0x41427b82d7180e 0x222c58c810710e6)))) (q (q (q (w 0x1b2c0b58a809197 0x307427a88a105ae 0x232c404875b11a6 0x21cc0828495116e) (w 0x134c4458b19020e 0xb7460c86a48eb7 0x1944335899b0f26 0xb5a465c647050a)) (q (w 0x22ec23684f313ca 0x41c43981050eb6 0x1a7a3adc88b1632 0x1024206847d0c72) (w 0xb5c23789bc9387 0xbd406087e8937b 0x1e3405687210542 0x11bc256866d08fe))) (q (q (w 0x2cce3238399072e 0x114402f8abf1335 0xe7c3f488b705ea 0x22ec06280c1092a) (w 0x12142368471015a 0x2ccc16b83ad13ca 0x414083875b105e 0x2c6443982850c8e)) (q (w 0x2796050888b0ca2 0x18f4465856f0a89 0x16fc242847d015a 0x233c4de8105075a) (w 0x284083875b13ca 0x222c58c8873020a 0x4160b585348143 0x14ba083c2ed144d)))))) (q (q (q (q (q (w 0xcac15e475b829e 0x17fa4dec2851197 0x308a4f2c25d087e 0x2dc1c94a2788e6) (w 0x12e42378be108fe 0x2cce1098a389633 0xa7a5f1c2590bfd 0x111c30a4c1985d2)) (q (w 0x111c2c68c52983b 0x178c3074c4f877a 0x315619e894c98a3 0xf7a62bcbff1175) (w 0x3741f94c598852 0x22ec62b80c5016e 0xb5c24b8493116e 0x22fc41784bd0996))) (q (q (w 0x15bc1f14c578142 0xbd402f83c51336 0x11ec43983930fd2 0x31c06280b70182) (w 0x19144458651015a 0x125c45b8c57119e 0x28445f84931176 0x22dc45d846d13b2)) (q (w 0x28445f84970926 0x222e06289dc8fd3 0x3012467c3d1091d 0x1fa40814c058142) (w 0x22fc5fb8c05116e 0x1fa606f80a18142 0x1512602c63d0a89 0x285e31e8549142e)))) (q (q (q (w 0xf9a62bc45b07cd 0x125445f88b7088a 0x2b45094c5b8926 0x22fc3f48bf69427) (w 0xe4c31e8ba297ef 0x3c402080d10902 0x1fa445d8c5b0142 0x310e05b8c429747)) (q (w 0xb5c06284c1180d 0x310c06d8b190726 0x2fdc24a88b71746 0xb5e3f488bb0142) (w 0x22fc469852b0d69 0x124c26984eb0b8a 0x1d543b8848b0aa6 0x21cc323866b0f26))) (q (q (w 0x18cc31c864114b2 0x1a44ec848501ea 0x35c1c98809018a 0xe5c1ca8c4301b6) (w 0x193c2b780a10732 0x160c46187e91176 0x1fa445d8c0905ae 0xe4e366898c85af)) (q (w 0x19e42d986c10d3d 0x2026261847c872b 0x130c461c6c31289 0x2c6606382b091a7) (w 0x125445b83a705ad 0xac216bc7e91176 0x1ad23f4c191016a 0x8740cd4ba389f6))))) (q (q (q (q (w 0x2fde0c88a02843b 0x3fa032c06507bd 0xa4415640ff86b2 0x97c4c042ad8322) (w 0x10bc02283d29303 0x158a603c3dd07ce 0x19941e74c098cbe 0x264a62dc5650ace)) (q (w 0x66a62ec3350676 0x151410d8c5f8072 0x318e18987e698c3 0xaf245cc53b1171) (w 0x5230cc61f0c32 0x240a632c44508a2 0x29b2633c5770af6 0xb3c1034a6d86ae))) (q (q (w 0x31a6351869f0446 0x2dee485800f16f5 0x2e42144c2890541 0x27525c8c66108e6) (w 0x31ae33789d585ea 0x25ca45cc5851171 0x2c940c449738982 0x1c7438c80070e0e)) (q (w 0xa7c107869098db 0x31be49889a505e6 0x306220ec41d0775 0x3066324817302ee) (w 0x1cd2638c15501e9 0xa3c06d80d11586 0x19641db855698e7 0x1cd263ac17902ea)))) (q (q (q (w 0x33457c4c7780be 0xbbc09d8a9a98f3 0x1b7c3cd866a98f7 0x2d4061873498fb) (w 0x12041d3883298ff 0x320e09d836c9903 0x29e2642c45b0c21 0x12bc4fd4a798372)) (q (w 0x321e621873493f7 0x1184644c169012d 0x323600787349917 0x2c42647c8cd0032) (w 0x20fa648c57d04b2 0x15fc2bc88330146 0x277a051c56f103a 0x2f943fe87dd05ba))) (q (q (w 0x3d41f380d902c2 0x5dc0ba807308b6 0x324e63f8c73104a 0xac264ac4c30211) (w 0x1a641564c978c82 0x28e42a381b1040e 0x1cc29d819103d2 0x15ec2b88833107e)) (q (w 0x1a6642181710ade 0x20cc0c8858513d9 0x1cc441f84950a76 0x1ee4648881d0d32) (w 0x24b439986df0f26 0x20a442889e70e5e 0x1b3436886c31092 0x20dc0bb817515ca))))))))) (q (q (q (q (q (q (q (q (w 0x1a666398825192a 0x3c00a80190e69 0x32660a9838a95cb 0x20dc41983a71555) (w 0x326e41d8493092e 0x197c51e46998d32 0x1be402b4c9d8bb2 0x2c442ea82570f02)) (q (w 0x15542ab83b903a6 0x40ba857918ea 0x7c40bc8173000a 0x1e4c3b8879f0e26) (w 0x37406987348003 0x5dc0ba89e6800b 0xee60638bf883e3 0x1bd22abcb111039))) (q (q (w 0x1ab22eac17702ea 0x5464646f98e5a 0x31d60b5838e9623 0x1ff43ee82ef13bd) (w 0x20cc527815502c2 0x21340bb8175092a 0x31c63988250d32 0x321a4efc4931076)) (q (w 0x20cc41f87a91876 0x19ac24a857915ce 0x213432286511086 0x31c63988250d32) (w 0x277c40e84931076 0x1b1c5a4883e95cf 0x1ff442480010a02 0x288c6488851063e)))) (q (q (q (w 0x1ccc38981f117b6 0x277c40e8ae70f3e 0x31cc412865102ea 0x27e2000c4931076) (w 0x134c27d88510cde 0x1a64426817702ea 0x441b8c73104a 0x19ac2ea879283e3)) (q (w 0x1a6442686450ca2 0x324a4efcc73104a 0x27e6000883701ba 0x21244fc85771065) (w 0x15bc2bc8571103a 0x277e41f8c9b13be 0x27e600080d9106d 0x31fc5c08af90e69))) (q (q (w 0x37406986410c7a 0x20dc4ef8665091e 0x15bc64d81f10002 0x2f6c49687930cd6) (w 0x19444fc87fd0652 0x209434c884d0c8a 0x13144aa41f198e6 0x21244628ae788da)) (q (w 0x20cc63f80a30af6 0x19ac0f883c3079a 0xca45ed892d0f26 0x277c64d89f90ffa) (w 0x19441b28001106e 0x21343228c73104a 0x19c39a40018d32 0x31c52740a381a6))))) (q (q (q (q (w 0x125441941f182d6 0x159c2138c5a8d33 0x27e617c82ac93bf 0x2f6e55583b30009) (w 0x5ac07a821718ed 0x20cc41d8c45018e 0x2f6c41b84950926 0x29fa000c0011052)) (q (w 0x2edc55a8a310692 0xa9417a87dc94ff 0x5cc0bb80ad0182 0x320400088210c92) (w 0xd3c4e442a5934a 0x159421783ce976f 0x11a424a82a497b7 0x441086490c5a))) (q (q (w 0x20820bcc17702f2 0x1cd2316c0011832 0x2e7c5784c19802a 0x177c60e4b9f960a) (w 0x16d40c98c18983b 0x18f4421861713da 0x15bc60e847108de 0x30642298b109833)) (q (w 0x210c13a86c9183a 0x2c46238846f0ade 0x1cd40db83c70ad1 0x15c441f89ed0326) (w 0x18f42388b111092 0xa8a588c56f0c66 0x20a458889d9015a 0x19240b981770c5a)))) (q (q (q (w 0x19bc42880011042 0x16dc3648b649623 0x17641d3853b0a8a 0x15f441f88490cbe) (w 0x207431688290af2 0x19b442181711622 0x2c462b7866f10a2 0x20a456386c9173d)) (q (w 0x18b441f881d1092 0x5c42bb857f0af6 0x214458888331086 0x293c2ab4b118cde) (w 0x12541c388330482 0x57c15f8825069e 0x20a4337885102ea 0xb7415180ad0c5a))) (q (q (w 0x1c4c39982f50fba 0x5cc14f866b0f3e 0x4410864902ee 0x5e60bc89a51622) (w 0x19aa2abc19303d9 0x124c41d4b118afa 0x16dc0cd8c3b16cb 0x14ec1d389ed0a8a)) (q (w 0x440e8579107e 0x301a446c88d0ade 0x223441d4b9f874e 0x192433586990926) (w 0x5e43ca80011042 0x151420683e6911b 0xe9c29d807313fa 0x15c440e8833107e)))))) (q (q (q (q (q (w 0x19ac588856f0af6 0x208432486871086 0x5e43ca8c198002 0xe3a0bcc88d1092) (w 0xe9c5cd488d82ce 0x124c24a883b1066 0x13fc27b8ae498e7 0x130c29b85311386)) (q (w 0x5d415f4c779086 0x31cc4264c7f82ee 0x13243cc4c7382f2 0x2b463944c98986) (w 0x31fc39589a50b3a 0x31ce000882102e6 0x2a9463fc4290a6d 0x1044414801502d6))) (q (q (w 0x1cd43ee880905ce 0x30405b86390cf6 0x13245ea86a3018a 0x4410884305ba) (w 0x11bc52244118986 0x270c21484650a22 0x35c29b87a1173a 0x5c40b58a97154a)) (q (w 0xdb23d0c4c31086 0x210c6474b9d8662 0x267c21985bf09ea 0x2514111835714da) (w 0x210c0b8866312ba 0x55463b41718986 0x14dc22e87be98ef 0x1ff45ce8137027e)))) (q (q (q (w 0x214424a883318ee 0x1cf43d0882902e2 0x130c208829f134a 0x5cc0bb84931076) (w 0x191c0bc884d090e 0x31cc41280011042 0x31405b873482e3 0x32423d0ca4f01b6)) (q (w 0x2084323857d18fa 0x1e8434c4c778002 0xb9c12e89a88d33 0x5840b487dd0f7e) (w 0x31dc40e8699026e 0x1b4436688291092 0x5e4426817302ee 0x209400088210c8e))) (q (q (w 0x5c65b2817118e6 0x29e20bcc66715a9 0x193c0b846998cce 0x1e860b3839082e3) (w 0x2b923dfc06701e9 0x1a41f148439086 0x14572c3ab14f3 0x160b888370786)) (q (w 0x37c4128651057d 0x5c441b817702ea 0x1046208829e96cb 0x162bf80051065) (w 0x1f72639c0d90ff9 0x26942084c77986e 0x4410864702e6 0x11b44a7441182ee))))) (q (q (q (q (w 0x104441d84971066 0xa8c0568171106e 0x20840bb8647134a 0x1cd439581730002) (w 0x20dc06e80d316ca 0x131c380441182e2 0x5c406f88368e03 0x1e7c3998b648e6b)) (q (w 0x14d2640c66b129f 0x32360b48c8788c2 0x2132647c46d0f31 0x3044ec44118822) (w 0x2d92649c46d1923 0x18b464dc721125a 0x12bc0814c9f8822 0x20dc23682a49943))) (q (q (w 0x1cac5b242a582e2 0xa962088497054a 0x328e26084b91085 0x14dc27984571085) (w 0x5c441b8a8b0a62 0x5c441b8a8b1946 0x20ec0b582a51076 0xa9664f8829054a)) (q (w 0x2122421c4150b85 0xa9620882a51832 0x20dc32880df1049 0x253c152441182e2) (w 0x18b442642a58822 0x37405148499052 0x28e0b8883701ea 0x2b44b2833d18e5)))) (q (q (q (w 0x5cc0ba816b0146 0x1cd44128171106e 0x16724a7c0011042 0x1cd441281731936) (w 0x20da4b2c0011042 0x175260cc17117fe 0x175639a88250c96 0x43c26f833d0255)) (q (w 0x57c0a987dd0ffa 0x1c8414f80a3026e 0x20ec4b280ad0baa 0x5dc39a8825129e) (w 0x4410864702e6 0x31dc42640a38c96 0x269414f862d05ce 0x5cc0bb8b650e56))) (q (q (w 0x20843238171106e 0x28e05188290002 0xa9436186cb1091 0x4ae37a8720821f) (w 0x5cc15180ad1831 0x441081770c8e 0x125c41941719936 0x43a0b8c83b02e2)) (q (w 0x209432881710256 0x5d405188510e6a 0x1441f40a382ee 0x28c40e856f0af2) (w 0x191c2088c80800b 0x600280011042 0x232002c3990a71 0x106461f408d8262))))))) (q (q (q (q (q (q (w 0x43e3628c148147 0x270a095c6c11939 0x12f449c41718816 0x5d632b8b1682e7) (w 0x1fa0bbc65d10e9 0x19e451a407f8276 0x92609f82488547 0x16e2152c64918d5)) (q (w 0x19444cd44118d8e 0x16e60638b008a73 0x28622eac5990eed 0x197c5b7462d8292) (w 0x1cd601b8bbc8deb 0x2f9a3bbc6c914fd 0x199c5e747dd84be 0x1cc62b887308ffb))) (q (q (w 0x2b2240ec6d1152d 0x192c56848218c8e 0x20a632889b8904b 0x15aa3d1c64b0f45) (w 0x1fa22b3c5670c62 0x191c29c456b8526 0x1bd61f886f48a73 0x2e921adc35b0ff9)) (q (w 0x18e45e247e98c92 0x1ff635186a7168a 0x20ce0658313099e 0x2ee241bc01916e9) (w 0x1b0c4fb483b9532 0x16ec1388616907f 0x21263318b3e84e3 0x1d3a426c3b70aa5)))) (q (q (q (w 0x13c2428c0dd01a6 0x2dfa278c7150ebe 0xafa3afc47f019a 0x30c5d64939851a) (w 0x25960b580f4929f 0x152c01d858f0145 0x18fc18383b31482 0x31c033818f056a)) (q (w 0xe6c26884829337 0x23ca4dcc3ed07f2 0x206a26dc4df09b6 0x136626d880f09b2) (w 0x136e32786511121 0x260410381af03c5 0x2d7c4dc83fb00ba 0xac40bf86410526))) (q (q (w 0xc1c17c83050322 0x266c06383b90606 0xee624b88d6835f 0x1ef63de81470fb5) (w 0x1ef409e81410f75 0x266e24983b88f7b 0x1e4228cc2850a31 0x1f4c00a800f0032)) (q (w 0x270e63f85309373 0x4d250cc35514e5 0xd44335413586be 0x19941e18a6a946b) (w 0x1961d4806494d7 0x29ce33a84e10d55 0x264a377caf50ddd 0x29fe00084e109ce))))) (q (q (q (q (w 0x1eb454bc74306d5 0x3a564c10704aa 0x2122568c459089a 0x170434f4b018d86) (w 0x2cfe31e8482962f 0x209a53bc00114ed 0x439348278002 0x1b7600086dc8e4f)) (q (w 0x1b82373c0010dcd 0x400346e18002 0x1c76000871c800f 0x1c7a03ec00100f9) (w 0x438c471f8002 0x1b9600086e48e33 0x7ca375c0010dd5 0x44c941f38002))) (q (q (w 0xb2600082c89327 0xa225a2c00118b9 0x463642898002 0x2d9624d850c8003) (w 0x184251dc6231475 0x1fca5b7c5930b66 0x50c50d4b75986e 0x137c357861b1476)) (q (w 0x137c3594a1b8662 0x2e964ce891c96ff 0x2eb648e8bff111d 0x26cc1f383a915ed) (w 0x37c4cd4bb980e6 0x9dc0b74bb99772 0x226c61b8a4f16de 0x17dc5dc891d111e)))) (q (q (q (w 0x125c2e285130872 0x2fc457b416f8ade 0x266a2fbc0731366 0x12bc5d285f7133a) (w 0x15bc289816f0a36 0x227406f88f082df 0x19ac2498b7f02de 0x247c358812706ca)) (q (w 0x2b426f86af0c36 0x1da439f89b50e76 0xcc450d836d0e82 0x126c287416f8286) (w 0x1d0606f88568bef 0x24762498b7f10c2 0x2dbe46b8c1711d1 0x2eb42b7849701be))) (q (q (w 0x7345048513092e 0x60c33584930af2 0x137c357861b123a 0x1cec49680ad0662) (w 0x269414f873f136a 0x50c0b7836d0e7a 0x137c357861b1476 0x1c720b7ca1b0662)) (q (w 0x1b843be41cd800e 0x3141ce46af8ba6 0x6d42c285648efb 0x192c0b7491d8a76) (w 0x286e5b687b882df 0x50e0a1833102de 0x1c220b7c6dd0ded 0x6b237bc189000e)))))) (q (q (q (q (q (w 0x1dfa0d6c7190e16 0x23e400c800f002a 0xcec37c8a088e17 0xf7a0d4c1a90ba2) (w 0x2f8401486f98816 0x241a5b6c3a3081e 0x14da5bfc64b0c9a 0x88c0924ba582d6)) (q (w 0x5f45164bad844a 0x1bec3ae84b6945b 0xa8401186f6896f 0x7fc18b46f7853e) (w 0xf342b441ff83ea 0x174a3aec665036e 0xd5c35f4bb98456 0x2f161128078977b))) (q (q (w 0x2f3e1d480c50909 0xea4242802907bd 0x2fc6066848297cf 0x3056485827510cd) (w 0x16842d1845b0c19 0x16842d386a0982f 0x30fe13a890a9833 0x309a48ec6671239)) (q (w 0x31762d285a10b06 0x1e7a635c49711bd 0x1944636c66b117a 0x37c44c8647050a) (w 0x1c2c18f849316d2 0x31ce1fd83f107ee 0x24c434682f50fe9 0x14c43d984af098a)))) (q (q (q (w 0x2054288866f0d7a 0xfdc1a7834d1226 0x31de476831f07f6 0x31b263fc045079d) (w 0x326e44c8c81850a 0xc7c243864f18ee 0x29414c4c778c8e 0x11b432182c3040a)) (q (w 0x169c63b8b690cca 0x16941fd83f707e2 0x243c1bc8c730536 0xa661bd83751832) (w 0x237c62f857b187d 0x15bc62e85470a8a 0x16942d081fb0532 0x199c58342998536))) (q (q (w 0x1af635e88148587 0x2a8a583c5810ac9 0xabc5f28c3f8c82 0x762639c0c71776) (w 0x7662d285a303be 0x31de2b2804f0ac5 0x237a64ec5a50b46 0xde46394c9f98ba)) (q (w 0xa644408ca386ea 0xbd406087f48533 0x26941508c19121e 0xa140d282bb0e56) (w 0x2eec05686470c9a 0x329406d8898994b 0x36c64d4ca5863e 0x219c13a890b0ae2))))) (q (q (q (q (w 0xdec1bc831f194a 0xa64480864d06ea 0xdee65188810c8e 0x15c4323864d1901) (w 0x34444c4c9b9202 0xc7c13a890b1936 0x1c6c65188810532 0x27c07a4c9b86f6)) (q (w 0x1b7c0ea8051194b 0x22640d28a090e5e 0x326c433857901a2 0x904326837b0e36) (w 0xa644808379063e 0x7521bdcca31102 0x1ca60d28a090e52 0x90402881e110ce))) (q (q (w 0x1ca264dc65b0ade 0x36c38d47298cb6 0x125446f4ca781a2 0x31407a80691953) (w 0xde41bd80df11da 0x32b606280f49957 0xdec1bc8caf80ce 0x326e64d8cac9963)) (q (w 0x60c07a80370a99 0x15e439481d100a2 0xaf439786df1936 0x196c6588867034a) (w 0xdec6558899050a 0xde418f85a10482 0x328c44082991202 0xde60d28a088533)))) (q (q (q (w 0xfc42d1827908c5 0x30521bdc5a107ee 0x24d2231c5710af2 0x168461347298cde) (w 0x24d646f872f8b4a 0x31c0698bbb16a9 0xdec24a8b6902d6 0xfc41fd83f711be)) (q (w 0x16842d285470a8a 0x15142a38c5f0e5e 0xdee2d285a103f6 0xfdc1f884970e15) (w 0xc1c3504c1587f6 0x1914323890f1102 0x19aa613c5a10b4e 0x326e3378a939526))) (q (q (w 0xb7427d890f1226 0xe2c29a84af0986 0x12545b4816b174a 0x163446f8c15184e) (w 0xfdc14c837b0c16 0x118c32683f107f6 0x151c6398c5e86f7 0x18241c083850a8a)) (q (w 0x16942d081fb06f6 0x328e63e81d686f7 0x32ae65280dd0e35 0x153c658c3a70b29) (w 0x32ce0c185470a96 0x15d42d285a103a2 0x329a65ac8671216 0x226402880f5018a)))))))) (q (q (q (q (q (q (q (w 0x75a65bc867034a 0x90465a8cb71966 0x242c2ba85a50b42 0x32ce1c2886706f6) (w 0x19ac3238c731101 0x1b7c3cd8cb58c9a 0xdec48585751966 0x32ce1c2838110ce)) (q (w 0x2a12467c46d119d 0x2a162ff86ab0872 0x16842a38cb10a95 0x31f40e84cb18b4a) (w 0x1adc3318899034a 0x19342ba85a30b4e 0x10ec37084d498fb 0x17fc0d380af0c4e))) (q (q (w 0x1e1c0e8829d053e 0x1e6c38986f3128e 0x1c2c335879f0f26 0x22040cd84c3003a) (w 0xc1c34f82dd0fea 0x169c0fd8c19061a 0x165c1fd83f707e2 0x219c2ba88c70b42)) (q (w 0x171c0c18c270c9a 0x1aac28b85fe8877 0x1e4c3cd89470f0e 0x19bc2e3864d0aea) (w 0x145e21c853489ab 0x1e6c4a387871509 0x309c0b6866b0f26 0x2a16487866f1216)))) (q (q (q (w 0x2a1438584d50cd5 0x244c2e3843b121e 0x309c658818318fa 0xfdc1f882410c9a) (w 0x9fc2a7829907f6 0x242c2ba820103f6 0xdee659886706f6 0x1a7a21dc5ad1325)) (q (w 0x13562d385a10986 0x32aa542c0b70e35 0xae263ec0f5018a 0x205444c81a5067a) (w 0x752658c0d901be 0x2f441624cb3834a 0x243c5388c1897a3 0x3144b24a718402))) (q (q (w 0x32a265bc0691833 0x16443974cb98b22 0x125465ec8df1977 0x168c35b866111da) (w 0x20b46554cbf8b4e 0x125c46f859100e6 0x20b424988ec905b 0xfdc65f86cb0e16)) (q (w 0x1b2c23383f107f6 0xfdc1398cbf070a 0xa641bd827507e2 0x32ae6578ca6905b) (w 0x258422084c311f1 0x1a7c335879b0f0e 0x16842d38241184e 0xfec1fb82731372))))) (q (q (q (q (w 0x243c2e3865307e2 0xdec13a890b08c6 0x32d2613c82d1226 0x11044b08785136a) (w 0xe041c286d10e16 0x26e41208463184e 0xfc41fd83f704e6 0x242c41689130b8e)) (q (w 0x309e487837b04ea 0xdea0f8c1f1035d 0x41447c4caf9976 0x10fc07d84d3092e) (w 0x118c65788df08ca 0xfdc13989b90482 0x171c32983f107f6 0xdec13a890b184e))) (q (q (w 0x2da207dc82d1226 0x16b440a8a7f01b2 0xcf419a833b0b56 0x1e1c53386ad0f6e) (w 0x19ac3c9879b128e 0x165c1208cab1132 0xfc41fd83f7118e 0x309c33785c70ca6)) (q (w 0x244c1bd82751216 0x3ee07d8385105a 0x3ec2b785731269 0x309c32282751216) (w 0x197c35b40fb86f6 0x243c60987f486f7 0x151c62f8544870b 0x118e056853887e3)))) (q (q (q (w 0xf3a2b9c65f1751 0x2b0c653482d81b6 0x2d4061871a9373 0x1df6652877c9753) (w 0xf3c42383db01ea 0x31741e743db87ee 0x9fc3698c169827 0xe74652807300de)) (q (w 0x211c0fd83db196e 0x5ac1fb83cf0402 0xf6c24988f887b7 0x182c4ef43db91da) (w 0x18c29a81bf04fe 0x125c1ce88f900ce 0x3d424680df01a6 0x168c0fd838106fe))) (q (q (w 0x237c2d28201108e 0x3ec48083db0786 0x9fc3048c5a891b 0x19c03180df037e) (w 0x168c0fd80f50716 0xa642d283f70402 0x305213fc0fb1202 0x34c1ce429982d6)) (q (w 0xa64423848d04fe 0x24041ed83c311be 0x2dc1ce427f81f6 0xa6413f8c7d0052) (w 0xf6c1e188df108e 0x23b213fc0fb1202 0x9fc1e683c71952 0x327a13fc0fb1202)))))) (q (q (q (q (q (w 0xf6e4808299892a 0x12c0df448d81f6 0x158c0ee80df184f 0x123447686650ada) (w 0x24042d282010b46 0x9f207dc27f01f6 0x8040fd85870b16 0x160413e427f81f6)) (q (w 0x123607d820103f6 0x1624140816918f9 0x23b447c848d03c2 0x9fc46f8495092e) (w 0x9fe07d820103f6 0x31f446f81691829 0x1df4527448d8786 0xf3c24988f902d2))) (q (q (w 0xfdc423848d11da 0x5544d38814891b 0x243c4898ca5026e 0xea436686c7073a) (w 0xf3c47c8c57182e 0xfdc42384870926 0x1df607d88af0482 0x23b40698a410739)) (q (w 0x76424682810efa 0x80442381fb03b6 0x158c64e856501f6 0x7662d285a304fe) (w 0x23b41e7806f0ef9 0x9ec13e81bf01be 0x159464e856303b2 0x8042d181fb04fe)))) (q (q (q (w 0x76607d85a507ee 0x764332829911d9 0x16942d08a0c83b3 0x16942d182c284ff) (w 0x251c51d82ba8533 0xb0e3cf87930e66 0x2f82246c46d1011 0x2a123bec4c308da)) (q (w 0x2d6c4c94847818a 0x19d42018211083e 0x17fc5ae86270c4a 0x15c42e3898b0f6e) (w 0x193412088c70b2e 0x1dc449681d91202 0x3ec457832b128e 0xb9c17483848423))) (q (q (w 0xe162d085a705ba 0x1afa33ac07107cd 0x1afa506c9130a12 0x2a162d185a709f6) (w 0xca41958a0d1029 0x28362d185a7063e 0x28345fa86611225 0x283607d88af0482)) (q (w 0x2d6e24a807311bd 0x305e47684951269 0x283462dc0df1131 0x3ec457824106d6) (w 0x31762bb8934941b 0x19ac3cf87431419 0x2404326838518ba 0x9fc440864703b2))))) (q (q (q (q (w 0x283660b80fb115e 0x168c2d386611745 0x305e01a871a9747 0x194c0d28b4113cd) (w 0x1e4c3b8879f0e66 0x37c44c8cb307ae 0x90446f849511da 0x1914335879f0e26)) (q (w 0x118430686cd121e 0x9f42d185a104f6 0x15e447c820103f6 0x764480865310ce) (w 0x1cbc07d88af141a 0xf5c3978c6a87af 0x1184363860c87af 0x244c60a85a10b46))) (q (q (w 0x283413d827d07ae 0xf5e07d820103f6 0x24d202bc16f00ad 0x163446f416f87ae) (w 0x7ec0e3827d092e 0xf5e0b780fb0402 0x5bc1eb859110cd 0xbbc3fa43d798d6)) (q (w 0x1c6c0638bba8e5f 0x24d60b4856b129e 0x2054506c5010d7d 0xecc2a54b41863e) (w 0xa0c33182c4982b 0x2b429c82a11132 0xdac09b831f01ea 0x24d444082e90f96)))) (q (q (q (w 0x19ac3cf87430de6 0x243c32681e10c8a 0x1824361828104fa 0x22bc120820103f6) (w 0x15bc0ec890101f6 0x24d61eb88f902de 0x2e8c4768cb902dd 0x31761eb88f9126a)) (q (w 0x140444c83291029 0xc7c35b862f0cc6 0x32a262fc5a30b4e 0x317413e8c6b8b1a) (w 0x5bc07d820103f6 0x23e449a8ba311da 0x69416143d787ae 0x9dc29a886709a6))) (q (q (w 0x242c3e986090c16 0x84409b813f11f2 0x1e1c5fa837113ea 0x1e7c3c9879b0e86) (w 0x2404329816f0482 0xf5c489832b03b2 0x219a108c0fb115e 0x1cc40d2890b0b1e)) (q (w 0x1cec496894713ce 0x2c743fa813b06e2 0x191c487888108da 0x844335861f0c8a) (w 0x194c0b7856f0482 0x244c19581d91202 0x84607d88af07ae 0x316c10880d91029))))))) (q (q (q (q (q (q (w 0x7ec65c827c8423 0x844476816f0402 0x1ccc15c43d781f6 0x69419586098f3e) (w 0x5bc63583d68c17 0xf4a108c21111da 0x237c22e83e50096 0x121c249849511f2)) (q (w 0x77414081d907ee 0x3ec0fd827d03b6 0x7120edc2110402 0x764100804b01be) (w 0x76e0ed88ed0422 0x9ec0ed858d00b5 0x70c02780fb03f6 0x16e10881d90402))) (q (q (w 0x237c24a80eb11d9 0x8040e181c100b6 0x5ba02dc21103b2 0x16e108805b03ba) (w 0x80454280df06c1 0x3ee06c8661040a 0x1e020b7c3a707bd 0x19bc34541c18e3e)) (q (w 0x76606382ae8387 0x159444c819d1415 0x76e2d285a30532 0xa720eec27f10cd) (w 0x7242aa42118306 0xa064f581d684ff 0x168c2d386630e21 0xf5e0c1854a8533)))) (q (q (q (w 0xa7a388c0350335 0x1b943ba4935850e 0xc961928b5c93d7 0x1b824fac45d0a5d) (w 0xdaa505c7190346 0xd745064a8584b2 0xd7633185a30b4e 0x299a506c04d079d)) (q (w 0x1b2c14c4b1d8cde 0x192c51a891e8533 0x28d458e4b5d8c8a 0xbb412a836a98b7) (w 0x31ae200860098bb 0x16ac34484010bf5 0x1e6c3c387951262 0x31f61a6838e8803))) (q (q (w 0x125446f84c3155d 0x1f4c0a2836c993b 0x32ae06f88ec993f 0x1b445384c9d993a) (w 0x130c3524a71921e 0x16842d3836b05ba 0x1c6c1418af8995f 0x33c06a82bd1752)) (q (w 0x1ccc657825910ce 0x29c4457890f0e86 0x1ee439883da995f 0x18645f443db8f3e) (w 0x32bc40a84eb0d66 0xcac32583db0e66 0x22bc4878c9d1132 0x1b3426a43db94e2))))) (q (q (q (q (w 0x243c1ed890b14e3 0xf6c64a88ec87b7 0x35c40a43db921e 0x19ac3c9894714c2) (w 0x192c1ed864517d3 0x1a2264eccab115e 0xb7c53f85ab18d6 0x1d0c463859706d6)) (q (w 0x41c3cd87870f3e 0x1ab42e687951262 0x19ac3c989470cde 0x14c2635c64b0c8a) (w 0x31ac2fa8689095e 0x1a1c35485f30dae 0x1ab445787951262 0x19ac3c989470cde))) (q (q (w 0x1a26269864b0c8a 0x67c0d1801d0d5d 0xaf415c871b051a 0x231c30580cf01aa) (w 0x1ab4212879f0e66 0x20540aa86890cde 0x1e4c4a389771242 0xcac32586450cd6)) (q (w 0xf6c4578c9d1132 0x19c0c781e28d13 0x35415c871b033a 0x20543448867019e) (w 0x1e7c399805b1242 0x22bc64e88990656 0x19143358793128e 0x23b20c7c3db0c96)))) (q (q (q (w 0x2b22344c18f01b2 0x1e0438c85d305da 0x32c40d186e70dc2 0x19bc32288c70b2e) (w 0x192c15e828d0516 0x7419582b9045e 0x7606e80d30e36 0x1c6c00e87bf10cd)) (q (w 0x1ccc06e80d31752 0x1ab44bb84250f3e 0x22bc64e88990656 0x19ac3c989470cde) (w 0x23b432583db0c8a 0x1cbc5ce401d831e 0x205400e813702c2 0x1e7c3a188af0d12))) (q (q (w 0x192c1ed86450cd6 0xc7c1a686bc803b 0x8be14789b8831f 0x16b45a28a7f0b95) (w 0x1a2c3fa84b10b56 0xb74182890b0d1a 0xcec1c783870da6 0x231c2cb831f066a)) (q (w 0x19bc322864b00b6 0xa0c52c45cb82d6 0x33c06a82bd0e36 0x248440a85cb018e) (w 0x8bc44c879f0e66 0x24c43c98947003a 0x192c322866b0f2a 0x1cd455543db87b6)))))) (q (q (q (q (q (w 0x3741b1871b071e 0xf6c47680d301b2 0x80400e816b045e 0x76354805b040a) (w 0x3d21edca71121d 0x172e0628485005a 0x23e44878ca70986 0x1f4c12e87a28d13)) (q (w 0x4dc0aa8169102a 0x1abe00e88810c8e 0x19ac3cf87331195 0x226235ec64b0c8e) (w 0x242c3578689137a 0x19ac3cf873307b6 0x744408647115e 0x118a1edc64b11f2))) (q (q (w 0xb4242468985ba 0x192c3238be88d5f 0x741ed8881115e 0x12da397ccab11f2) (w 0xdb421284990222 0xcac4bb85390d5a 0x2844203872f1132 0xf6c33782e90d16)) (q (w 0x1e4c3a18931128e 0x22bc335879f0f2a 0x191c32588c70b2e 0xf6e47c801d1102) (w 0x1c8a397c6d109a9 0x12bc65380c98192 0xe1c16e831d0d1a 0x16c10281fb031e)))) (q (q (q (w 0x1e54498866f02d6 0x243c3358793128e 0x7444086470e5e 0x32a20c7ccab0c96) (w 0x2b42578485074e 0x24c4337868d0a72 0x192c323866b0f2a 0x74440872f121e)) (q (w 0x1c6a39ac18f1132 0x49407e803301aa 0x131406084850246 0xb7417a87f501fb) (w 0x5ac46088150e6a 0x74440872f121e 0x2052397c18f1132 0x192c06c82bd067a))) (q (q (w 0x2264142872f11da 0x19ac3cf8733031e 0x74440864707b6 0x1c6a00ec64b11f2) (w 0x63e02e80670ad6 0x246a1edc6c309a9 0x20543fa84d585de 0x304a397c15502c2)) (q (w 0xfdc2d1856d009a 0x2d0415c43f78b4a 0xfdc48081a51446 0xfde24385a30b4e) (w 0x1fd415f82ef1485 0x240425784c5034a 0xfdc319865f08fe 0x31c1008867184e))))) (q (q (q (w 0x1e54498879f0e66 0xf6c48786450cd6 0x8bc44c864f115e 0xfde47c801d1226) (w 0x1cbc1fb818f01e9 0x1e7c3a1822f1132 0x243c322866b018e 0x7448988f907b6)) (q (w 0x32a20c7c8af0c9e 0x31c5dd80ed188a 0x5ac14c86cb1332 0x244c47c805b031e) (w 0x4920c7c487003a 0xc7c510422f8066 0x1b1c230861287ef 0x96412b890b0fa6))) (q (w 0x1cd602d85a10b46 0x30409180ab0215 0x4ec35f87f50a3a 0xdcc18f8c5f026e) (w 0x168c2d3873506d6 0xba440a83fb040a 0x191c335879f0e86 0xab8c9e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776136663042996694436503304038080326025220),(2,26643054691),(3,1823994134176776196),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,129201139941472),(18,126033025614159698469126149),(19,515044718053547161499015979150),(23,66800826099900788803485832),(33,9076843046387410083975),(43,21763099804354644795244548),(45,1925297),(50,936859236700397701),(62,389300641935232441916208542080817074249745),(63,26296534901074886576562205),(65,38884340957047103400135936313234882695),(70,14966702223),(73,1153061708313116883),(76,72845455238512378637287560),(78,15827675737901775355923),(80,1491011),(81,138554573168781),(84,100067639189659),(85,2843679889712341037849789386103301315431407657),(94,92919471251589),(95,106115020243101),(100,14765236357),(124,633902378359536635932738773170),(125,1148547112696996032),(126,8670983127924479352989),(127,77078245219249011094184093),(128,77380144848956864553558185),(129,14765711561),(130,1153045214564843713),(131,114852565098911132782436397),(132,14765711541),(135,140204712665261),(138,837758051981418645),(142,1035950524204638342),(149,1148557009375518910),(150,287228385649131817761157406740),(154,77077212287142677800280218),(161,4685909879624235917343),(183,114362699792520),(184,140754468610253),(185,140754468872411),(186,14093884489946423025695),(187,11437373174605322534943),(188,1071984270166769847),(196,1315075283132653572),(197,75867068865325044331724948),(199,1058445425214488663),(205,810742502202318980),(212,38387896309799845997486127),(214,262460819745340580137078677510),(215,123158255804585),(223,819750800968704134),(224,1652879341253935148),(225,14020097521899197530172),(226,1035927981531652230),(230,262463237744553761983627837444),(236,12617949362),(237,6288156114664298470552994692210741),(238,129208187002920),(248,110513872085161),(249,1806001728584532012),(255,864795044384989340),(264,1387199398966370324),(267,110513066606725),(268,633901773306272447823716139170),(270,810740302977540228),(276,93696104699460627078701094),(279,66498188942734347585355909),(292,1441187618040832017),(310,8633945523490613641361),(312,77380587593332631719485585),(319,7261394825205866787612267022458917),(320,11843278096073809494024),(324,419247152002633912475140212974032112369668),(332,1148547112696815799),(334,1387141674136010772),(337,9408969986663605567636),(338,14020097521897922011165),(339,92368976379944),(342,103366643851433),(348,170428463505446),(352,1396180759362314278),(353,113945944503149959179591718),(356,311992928795602618697247981598),(358,130870721258093759498174490),(363,67),(364,90720447922309),(365,1148524020133937318),(381,8633945525139679756445),(383,8633927506343123763357),(384,9335106447525834768546),(402,14093884494345342033979),(417,14765670421),(419,8633945526239057166495),(420,9408893426020367302818),(424,3137913),(427,9408893424920318804130),(429,9445881510650816422063),(430,1148547112696733855),(436,100616589312040),(439,2576145825245690521095919175467039),(444,93696104915640006664953897),(445,9445881521099197178046),(450,129196978839605),(454,77378373754336014173986961),(457,1139543211977179324),(458,140204713058524),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(476,117661166739542),(477,12027736546106405347334),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(491,129757540286501),(493,140204713009377),(500,15053020595190753755202),(502,923326993851793540),(504,8707908162161353261224),(505,932334193106534532),(507,1396220893684228149),(508,986377388634980484),(510,119860593524899),(512,933444573054567718107344601165),(519,14094540948),(520,9408979020803848028308),(523,5172593872878760172897590335242388),(526,12027736547755672788998),(527,108203214755541699263078479),(538,76472859994752709356159124),(541,20771479616327491572077834781940203566),(559,1044949476249747589),(561,671093523109830709),(571,35665710003088262814752797),(582,139103322169540),(595,35665710025607360463233053),(596,11363716799950899027988),(597,9408884439712504553607),(603,262472305979671133941301526556),(612,1153060607928795284),(618,11806479192865353490461),(620,1144031963700273247),(621,14362787959),(625,122407650373614628820762655),(632,2555846082366163931527589801771038),(651,1153045214564450385),(652,38388006895667805359087654),(668,468407350286786580),(683,1044931881915711621),(686,1076488417469587590),(688,131404995559591),(691,1071984270166769830),(693,12148088979),(697,9408979019154983493822),(718,1387138925356941332),(727,1639371844329504812),(728,1639378441399271468),(732,990891434696556676),(737,1135039063399170220),(741,14765260933),(745,13503521126143398363182),(746,37480722203628425615786028),(747,13503584176538181550126),(758,1080995317645164718),(759,1144046262788145326),(760,1144045712428351662),(763,9371954918371362455710),(772,207262103035942),(773,13909417045358889328681),(780,170432154550327),(790,37783433390982034291671069),(791,1153061708313116862),(799,124806717800596),(826,8560226109437798326417),(833,9076816018191502762162),(834,1144052860663316666),(836,851262250169065525),(844,1071984270166646959),(855,120956212289669),(856,1720444884026638398),(857,1860056471401144375),(861,963869838073380998),(862,4685941404821291966514),(878,1751936540138848260),(879,3481897),(880,1787965337157812228),(881,1153027620096827559),(882,1751958533056086060),(883,1842008532686258180),(884,123708548292756),(885,1769972931565568044),(886,126035128903311657187844116),(887,849303640454503249197754933279),(888,8302039248048467902494),(889,3547445),(890,77077913371520365246292130),(891,51177630760659505729110241412768743430),(892,8154384229017440518280),(893,14352044320389790793794),(895,3318037),(896,9445872500153832145056),(897,3547423),(899,3252517),(901,1008926177124515936),(903,3449129),(904,810742502202318997),(905,3547433),(906,14499618272979467206722),(907,14942340130748496445506),(908,1783483730447679532),(909,129202415255684),(910,1819512527466643500),(911,1842030525603495980),(913,14765162629),(914,3121461),(915,2150190453584585897409895756611588),(916,115457101809206640602046526),(918,3137847),(919,96722736552283412699291703),(920,115466288296759797763022903),(921,3547447),(924,756685010740740136),(928,118208774717480),(929,3547457),(930,900800198816596040),(932,864771401797632064),(933,1134987379439861884),(934,1144034165945630846),(935,1143994578694602878),(936,1080944183911415920),(938,3383639),(939,16846127252),(940,14020097521899197530204),(941,8302034753246813479069),(942,8560329705974398263431),(943,8117513257767505510534),(944,963850593599782998),(945,1589840493758890039),(948,3514721),(949,819735405523927094),(951,1035908187637710950),(952,3383655),(953,3449191),(955,77077913385024565716205728),(958,139103322169477),(959,1008886589873487968),(963,3481969),(964,1148555905367113890),(966,124826092412252981700476978),(967,810728206269186100),(968,657604719426961424),(971,3088753),(972,139103322128532),(976,1153027620096835729),(979,132506252288136),(980,1085494518890438791),(983,9076811512392852299974),(984,8892267485169968095374),(987,111225861386506744800010288),(990,711654512695975969),(991,92919471177861),(992,114855184725738376880095292),(996,15101214877),(997,35667591791666760671166496),(1002,1080943079768596521),(1006,77379812613877415105822880),(1012,314474553264218049226603929629),(1013,1134992872366907445),(1022,9445872497403912167572),(1028,139103322128580),(1029,711649014467035166),(1038,76473192180267822683013265),(1040,35667148894162008299274269),(1042,38387674885799676314124319),(1043,419247152002633912475140212974033521770502),(1044,35062685984358542472372253),(1046,963883583378350263),(1048,1085491218744410245),(1049,140754468380829),(1051,8634058124478226407589),(1053,126457260343401),(1055,9408979023553500029150),(1057,1135039063399309484),(1059,15771803782),(1060,9445881522747390484639),(1062,886400735498763035597200875593),(1064,139652406214782),(1070,108314177585284),(1082,11437512786193771020319),(1093,1720453),(1094,1153027620231053457),(1105,8560329705973257527462),(1116,127006882062505),(1118,1950123513998663730),(1120,4686035992508094652447),(1121,1148557009039925468),(1122,76171218831155811610493076),(1124,9445818464106941522125),(1126,9408893443614701092999),(1127,74357424408490929240473734),(1128,9445872513899875238061),(1129,140204713017569),(1130,11437553330685045284895),(1165,11806208974138932191261),(1166,130857387352233),(1167,14093884498194169839678),(1168,14093884498192089145375),(1169,9408852908468268966048),(1170,108313439240333),(1171,1040442026653720711),(1172,1148536116574019782),(1173,886458764233252442975060287526),(1174,3383607),(1175,14093884498192760234015),(1176,3416445),(1177,3456788386828252150479121184780894575161032708),(1178,11363716799951167463460),(1179,1153060609606951132),(1180,1396180759362191379),(1181,544759509646406076895413289100),(1182,1396183512369315895),(1183,1711506404651393084),(1184,1153060608667254932),(1185,1396180759832092725),(1186,1153061709319864540),(1187,3383679),(1188,3137917),(1189,314474553190408551085338230815),(1190,8859074590),(1191,99516540919941),(1192,115462211281029),(1193,1148557007965921468),(1194,14765670581),(1195,3121473),(1196,12950091770787864870978),(1197,106113677393950),(1198,1148557008301686972),(1199,9408852909568585900192),(1200,13577312605488175251504),(1201,2548021),(1202,123708011348104),(1203,127556839325832),(1204,1049444271125954600),(1205,1139543212446990532),(1206,1062973770363863209),(1207,74357498236005668642955430),(1208,287221736446443471758726299680),(1209,123709152665801),(1210,1153061709319864508),(1211,14093884498192558989367),(1212,8560329696077853819015),(1213,2629943),(1214,9999646748),(1215,135802303979668),(1216,8633945523490613698722),(1217,120960038019220),(1218,9445818456959310438560),(1219,139646836129846),(1220,109961162588212),(1221,14093884496544566927422),(1222,1153060609002799292),(1223,139647976980532),(1224,131951395471412),(1225,262470492037476332793191841836),(1226,12617949331),(1227,9445872513898734166197),(1229,14362935393),(1230,14765711508),(1231,9445881522749001416894),(1232,139102315061396),(1233,1053947328648847525),(1234,3416373),(1235,38388006850631808615448607),(1236,287221736372624968617094840352),(1237,810736450055700532),(1238,963858837386477632),(1239,88521222914112),(1240,88521222914078),(1241,127554691555464),(1242,3449209),(1243,3088705),(1245,292188912289551139880153907217),(1246,11437553347728146620469),(1247,9445872500154973159629),(1248,140204712927420),(1249,1153045214430617760),(1250,1144045712428294318),(1251,77379886544987041975279776),(1252,9445818439365110866080),(1253,14429487134),(1254,1720444884831944766),(1255,8892235973167320187016),(1256,1040445326731427912),(1257,3121529),(1258,114852565098911131708596253),(1259,112713432014996),(1260,14094508180),(1261,1441240395807162416),(1262,14094073989),(1263,589329584920792349826102902918),(1264,3121463),(1265,127558517137613),(1266,111225344864159680946511889),(1267,11437553318590417354790),(1268,314474553190408538990576066592),(1269,1643872141999194156),(1270,127558517072036),(1271,11843372712352948125756),(1272,13540387581146570522690),(1273,2271904730338006202848682145497134),(1274,8302034753246343725201),(1275,9445881522749001547998),(1276,106115422920873),(1277,14020592970635370512500),(1278,76171182126846889913057476),(1279,15385147574505182036028),(1280,11363716799950899028004),(1281,100617461989524),(1282,127558517031021),(1283,1139538264241840324),(1284,11437512784544503603238),(1285,17613609726801645310645872814238875652),(1286,117661570236615),(1287,5132058759699407531524040141357188),(1288,14020097521899197399100),(1289,11363937525265001259058),(1290,633898146528692003996467200157),(1291,8560239617486827618436),(1292,77380661420849020926435487),(1293,1724914395572043808),(1294,633898146676441616215547707565),(1295,9445818464106941382829),(1296,1396163717401862197),(1297,11437373174605322436639),(1298,37783433354935644281241632),(1299,1108007568822427783),(1300,520014597561169297226174272228399463759921),(1301,277331515939624790701357154348),(1302,8634116660276118233255),(1303,51512757470158798613227110356648083494),(1304,8633945525140149616802),(1305,9408830389920510238877),(1306,210564396515432),(1307,900799097895395409),(1308,1139538264241578148),(1309,1720444882952634419),(1310,9445881522749001547966),(1311,14093623317),(1312,127558516768901),(1314,14765670601),(1315,9408947493956987871391),(1316,93696104744499372399837215),(1317,114852565098911132782338093),(1318,9298023808193998979227),(1319,110512261300372),(1320,11806208974137992675345),(1321,7084252354570109820981),(1322,549711270910478344857154977934),(1323,76169411045732989051043988),(1324,99517748904069),(1325,100617394618420),(1326,127558517104804),(1327,14430011540),(1328,14093884498192089227295),(1329,9445818464106941358256),(1330,633896029395861152452834492561),(1331,14093884496544566927454),(1332,77380144857966263972470960),(1333,1040455223679312073),(1334,633902378470239620021729198242),(1335,9408965501208202059959),(1337,14093884494345342246999),(1338,1144046262788087982),(1339,314470321470415540720478142508),(1340,1044945627757707397),(1341,117659959279749),(1342,99517749002373),(1343,2576128491667288936085707345477676),(1344,9445746396615486808224),(1345,9445872500153832251552),(1346,11806425149670295044137),(1347,633898146528692006745246269599),(1348,9445818456959444705440),(1349,9445818456958974943392),(1350,74357424264358147099336872),(1351,110511657296005),(1352,633898146528692006746655572128),(1353,37783433399999681524367420),(1354,72846562344937564031951024),(1355,1950094376940568624),(1356,126457259827241),(1357,35667591791666760805482528),(1358,1153060609606951100),(1359,9445818460806795862192),(1360,1139548160853287132),(1361,14094467253),(1362,1139534415682830529),(1363,8781690634858913120422),(1364,9445809432165856174240),(1365,14430011573),(1366,77380661420849018577494191),(1367,14765596853),(1368,1153027618216861757),(1369,633898146528692003997742284960),(1370,9445818439364506919072),(1371,14093884496542821785631),(1372,42540468498609103542788855944636022918),(1373,314474553190408551085539557407),(1374,9298023808193663434908),(1375,936859236566106217),(1376,1108016912255041711),(1377,12148162693),(1378,1157548814124613768),(1379,77077913385045457242562722),(1381,633896030576466281221019943071),(1382,9335106449725394895010),(1383,1135011022027219100),(1384,8634089656273022886021),(1385,9445881518900173586611),(1386,1108016365787996358),(1387,115458654150789),(1388,8855301925678172479529),(1389,9445872513899606802629),(1390,14093884498194169970750),(1391,9297978754048064987190),(1392,633902378211998707192077582498),(1393,9298059818841827450941),(1394,127556839325829),(1395,123709488013469),(1396,131954817966121),(1397,9445872506202152796324),(1398,92368977051688),(1399,8892344063958369771656),(1400,77380661380311127124476073),(1401,8855473082259450224692),(1402,1144014365272825887),(1403,8560194574342520111236),(1404,815249400431542405),(1405,810733703222796349),(1406,9445818456959444811983),(1407,950367834143244420),(1408,9408979012007553851551),(1409,13909353997715502661680),(1410,633902378027486212865582768290),(1411,9076883582632683389094),(1412,9445881489758954578080),(1413,9445602261084499468448),(1414,10921224683490514436137),(1415,1657386792460812336),(1416,1693418338862899241),(1417,1396180759832092691),(1418,887303695062114436),(1419,1153060609606779053),(1420,12148162724),(1421,7674777890300112208007),(1422,14093884498193834369118),(1423,1148536116574019785),(1424,139102315454665),(1425,981897982156210240),(1426,11437512780695877263367),(1427,14093884496544365264951),(1428,886403455877045606638934573126),(1429,115457101795695840444506143),(1430,1657386792460812368),(1431,1711436585663029340),(1432,14020088509750529499195),(1433,1139538264241610925),(1434,14093884496544902029359),(1435,1148557009039663292),(1436,127008492937417),(1437,103366375415956),(1438,9408979023553701462238),(1439,124809335308436),(1441,77380661380308928101482672),(1442,2576128490155799620174094440783916),(1443,1720444884563615838),(1444,9445881516150925017278),(1445,8781695141208057897161),(1446,9408924972110828986569),(1447,120960709066900),(1448,1153060609606778989),(1449,11806488233050628382752),(1450,108312969494662),(1451,11806479192865621934111),(1452,89464347758918367367462917),(1453,129203958784087),(1454,572025879132880958),(1455,9298167939327006572692),(1456,579421832775745762476176982148),(1457,15053047628335000698926),(1458,8265145769249180598430),(1459,74357830281905344559374511),(1460,981902380337037398),(1461,936861435925414024),(1462,945868635180155013),(1463,8560253110688288522312),(1464,1153060609002537147),(1465,5192923331761462141452026243301538),(1466,1139537163991171100),(1467,8892384591956164354210),(1468,12617949347),(1469,1080983771162443888),(1470,35665710034617308832743456),(1471,17047535735),(1472,609136625549358428175966994566),(1473,115461875736723),(1474,1144052860663341242),(1475,14093884498194169970782),(1476,8154348193072454975652),(1477,42374213577183544972308164667814297758),(1478,11437512807084491948039),(1479,7674638256168252850309),(1480,140202431144134),(1481,114852565098911132446892085),(1482,70730462428158160820273314),(1483,9445746397715132653728),(1484,9445746389468392456351),(1485,139103322013844),(1486,11806488200064943783967),(1487,8818588628804915822793),(1488,14765162643),(1489,1153061708111814871),(1490,1153045214430625985),(1491,77078356106882334879662240),(1493,76473450475217251263070368),(1494,8744747577974843482260),(1495,7342560826347343609896),(1496,111225344855152483302244369),(1497,7785431311700773118084),(1498,14093884491596093440062),(1499,77380661380287484403196064),(1500,13503521126143398363185),(1501,10738630791),(1502,5172633493308538258687149508755618),(1503,1044942877837525140),(1504,1085495068713197741),(1505,1080956276592681000),(1506,1067465272343003277),(1507,9335043396581295693972),(1508,129757943226532),(1509,14093884498192559169598),(1510,14765596820),(1511,14765596805),(1512,74357424264358147099312296),(1513,14765711556),(1514,1153060608667295932),(1515,77380144848956865694474416),(1516,9445818456959444656288),(1517,4990047236500344315685013342699654),(1518,3088695),(1519,1126035162276708530),(1520,14765670533),(1521,111225344864159681416273961),(1522,887312492832915590),(1523,990906280721301637),(1525,114855369193179113975611452),(1526,9445881516150320775343),(1527,9445818456959444811977),(1528,990907379897245829),(1529,120959769223301),(1530,11806488200064943972400),(1531,100617462030484),(1532,103366241099924),(1533,9408884439714182586569),(1534,9445881521099398504670),(1535,14430052500),(1536,9445872513898734166173),(1537,1013431976714305617),(1538,129757943062724),(1539,72241878047169870420320452),(1540,9408911461862038323398),(1541,9445881514501254799550),(1542,9445881516150522241214),(1543,9445881514500046700703),(1544,9445881516149314142367),(1546,129757540024453),(1547,1058436632141774982),(1548,123708011249797),(1549,11806208975237504303121),(1550,77380661380308926490812592),(1551,1013431972687224913),(1552,123708817047700),(1553,1108007568553951367),(1554,1153045214429700177),(1556,11363757332347545362452),(1557,940927524376686025993053708338),(1558,11363865449525263376434),(1559,1044931881915957383),(1560,141304224317621),(1561,93091568047714663261249556),(1562,16980263069),(1563,16980304029),(1564,93091900318791571029073940),(1565,132506252288133),(1566,8302025739450421870751),(1567,13154820275),(1568,8560329692229227577479),(1569,1646739),(1570,13490364563),(1571,9335178524913699397813),(1572,9408852908469007302810),(1573,1153061706366836926),(1574,8560329696078257004740),(1575,132505581248713),(1576,77380144848956864486310063),(1577,127557309112518),(1578,594544975573147703),(1579,8892375602350102446216),(1580,8228180212511533465736),(1581,314474553264303628067703414878),(1582,11806479219254303899693),(1583,9445881512851986194495),(1584,71335183664430754255143077),(1585,9334917296341484306460),(1586,8634089656273023344775),(1587,131956831232073),(1588,633901773896631326170330546338),(1590,4353954076130995003442),(1591,126035128903311656718057517),(1592,123705729646728),(1593,12617949344),(1594,1153045212618539184),(1595,9076870068535266394247),(1596,99517749076101),(1597,309520677413136735485586300957),(1598,9445602261084499345567),(1599,963883583378350217),(1600,4353954076130995003445),(1601,11806208975238779363357),(1602,72846562344937564032016560),(1603,9445818456959444320401),(1604,8301971678658546483336),(1605,8892344050210917433480),(1606,1153054010859307153),(1607,139103322169492),(1608,14094508189),(1609,14430052509),(1610,139103322169525),(1611,116010624778388),(1612,1153027620231151775),(1613,38388006990271438369030204),(1615,96722736187439062096248861),(1616,14430052445),(1617,35667591791657413547163656),(1618,10738622600),(1619,15772082308),(1620,15772221527),(1622,10738532485),(1625,89464348038150891925479432),(1627,123708548587653),(1630,15771967560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2534202,get4 s2534202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2534202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f60b080bd194d 0x329c0468b8f0fa5 0x1494290890b04ba 0xc7c62f86bf0d8e) (w 0x1fd409d836d06e6 0x1d0c0558867017a 0xc64174866b0f3e 0xd7440a83db121e)) (q (w 0x168c2d381fb0cc6 0x193c02d82050402 0x23644088af0c8e 0x31bc1058c1f0c01) (w 0x191c64040ab841e 0xc841938000817b 0x231c2cb80ab017a 0x1cbc3cd87870f2a))) (q (q (w 0x1bcc14f80230e86 0x205428082e90a72 0x19ac3cf873302ee 0x193c32383db121e) (w 0x317c64f40ab850a 0x242c363861308c2 0x3f43fa80af0156 0x1ccc3978177102a)) (q (w 0x19ac29c879f0e86 0xf6c487831905d2 0x22bc0468899050a 0x168410285a303f6) (w 0x7448988f900b6 0x63c44086470c9e 0x24040d282be811b 0x168c2d383f706f6)))) (q (q (q (w 0x226414286cb0c9e 0x29a446f40ab8532 0x1e4c58884951216 0x16842d180ab125a) (w 0x1b2c323864f00b6 0x2b45ad89648157 0xfdc39589a50542 0x219c1c8838f05ba)) (q (w 0x1b2c44c82850156 0x191c046816b0532 0x23e402d818f1102 0x3ea046c01d1226) (w 0x2344768ba30d96 0x7647c801d1226 0x2362b7857f03b9 0x16c2d085a31909))) (q (q (w 0x2ae00e856f11f2 0x2ac485857d03b9 0x742b7808d11be 0x242c64288de811b) (w 0x168c2be857f017b 0x15bc47c805b0b42 0x15dc05e40fb803a 0x16c2d085a30ae2)) (q (w 0x2f600e856f11f2 0x3ec433857b1979 0x2ac65440fd803a 0x7b2055c0fd1216) (w 0x293c4938ca5182e 0x742b7805b00e6 0x23e40b580bd1202 0x242a07ec0fb10ce))))) (q (q (q (q (w 0x3f446f857b152a 0x23e402d85a10b46 0x2e7207ec01d0ade 0x20543e98385027e) (w 0x242c30880d908c2 0x237c496857b0e76 0x23b43328b4b03b6 0x16942d085a30156)) (q (w 0x2f448088f900b6 0x742b780fb10ce 0x3f4457808d1102 0x237c2bd890a80b7) (w 0x23b45d18b4b0d8e 0x240402d89130156 0x23e400e856f017a 0x208200ec5a50b46))) (q (q (w 0x18942aa405b84ae 0x2ae2e38a67011b 0x1c6205ec2dd17f1 0x8c42aa40fb8642) (w 0x124c00e40fd845a 0x63e0e4829e8247 0x1ccc379836b1412 0xea446f41db8e86)) (q (w 0x11b44238481092e 0x7406e80d30e36 0x306a00ec12311da 0x140458041238296) (w 0x7ee1838c6283bb 0x1802100c5fb1211 0x116c1ee420584ba 0x17c3a542998b0e)))) (q (q (q (w 0xd7612c8b0e8633 0x2d621c2c1bd0ad1 0x91438c401f803e 0x614172829c848b) (w 0xfde33b8b2a87b7 0xfee22d858d07b9 0x147614281851265 0x3022290c5c10a95)) (q (w 0x14962c085d90a76 0x741a7882b06ad 0x91612782448b2f 0x16862d9858d0a99) (w 0x914113805703a5 0x15e16b86e10e32 0x7420e9c2e31269 0x15e16b872700ae))) (q (q (w 0x23ea113c69d0a95 0x2baa122c6c30d82 0x16cc4c682dd0422 0x168e0aa87da8423) (w 0x169636686cf1151 0x23fa10ec0310439 0x5f416245a78da2 0x1b0c454461182fe)) (q (w 0x169c45a46e18d8a 0xbc414e45a78dc2 0xa1c3c646e1830a 0x1c9e2ec837a8e37) (w 0x197c29d85d9160d 0x198c1a786b88e5f 0x1e060d285588e6b 0x75a04ec0f70139)))))) (q (q (q (q (q (w 0x36c3a540f7841e 0xa3c52c80d103af 0x15123d1c885113a 0x16042a247d38c6e) (w 0x5ac20b838a8feb 0x17040cd4815803a 0x219e12c8600908f 0xd223fac53b0fe9)) (q (w 0x741034349803a 0x20e00e8082840f 0xd1a440c01d138d 0x7417f4347803a) (w 0x226600e89fc85ff 0xbea457c01d1461 0x7454342fb803a 0x232e00e8ab2918f))) (q (q (w 0xd5a46fc01d1345 0x745484357803a 0x23e600e8aca91db 0xc02480c01d1599) (w 0x745324301803a 0x3e00e800e9217 0x9b210cc01d0431 0x7400a426d803a)) (q (w 0x6600e8018802b 0x2dca466c01d1199 0x7420b490f803a 0x244e00e8b76882f) (w 0x1dda493c01d1729 0x745634777803a 0x24d600e8baa9267 0x28524ccc01d174d)))) (q (q (q (w 0x745b049a3803a 0x207600e881c9373 0x29b24e3c01d18d1 0x744c049fd803a) (w 0x285600e8c649303 0x20da518c01d15a1 0x745de4837803a 0x7600e8a2c9487)) (q (w 0x232a516c0cf0e95 0x3c3c748cb8da6 0x299659d889294b3 0x1c72002c0050f19) (w 0xb6c3b5478d864e 0x264c19984f094d3 0x643b544f1968a 0x643a54a6d801e))) (q (q (w 0x1144222874c94e3 0x6400a876e950f 0x162c1ee4a91801e 0x2ace13a8c7c952b) (w 0x2b1e36586c911f5 0x315a564c16d190d 0x2efa565c0730b26 0x2962566c1910b1e)) (q (w 0xd22568c019002a 0x2c061c5839104d2 0x29a2583c05d0389 0x5fc006801302fa) (w 0x165c5704a69802e 0xbf44c045978cc6 0x3c00c873895c3 0xd244c0838e961f))))) (q (q (q (q (w 0x1b14580830b05fa 0x2d060c681ec9657 0xe441c583451301 0x24044c08b0a968b) (w 0x2fb2585cb4505fa 0x189c14f4b4586be 0x3c00a8a709697 0x2d6617787e094e3)) (q (w 0x2bba5a5cb4b0d19 0x118404c4aef80e6 0xd7c317409982d2 0x26c42d187f086bf) (w 0x26c603680f48b47 0x986130826b040d 0x6224ccca691331 0x5843f347058e0a))) (q (q (w 0x16441f14b5b82d6 0x2dce21786b496c3 0x3c00c80150035 0x2e3e10d86a696ef) (w 0x2e56282850b0e15 0x2e8e22d85930c29 0x2d820ebc1d71139 0x164c2334b6180e6)) (q (w 0x24da5d3c3e307be 0x91633c88fb048a 0x1eee0b081690f75 0x29b2587c015161d) (w 0xd141034a6d802a 0x2eae04f878e9753 0x9d42c98c071745 0x16444c081ec977b)))) (q (q (q (w 0xd1a4fcc19113f2 0x2efe64c839104d2 0xc2c17e898111f1 0x2ea25dfc6d1177e) (w 0x3943bf4ba98696 0x173435640e181c2 0x13dc27f8ad081cb 0x2efe0aa8bbe97d3)) (q (w 0xdaa5f6c20f053d 0x268a5dcc6ad1772 0x2cd41b549a38da6 0x163c2d987d2980f) (w 0x2f6c2b447d3926e 0x302653a856497b7 0x304e2a680a30075 0x159260bc18d1471))) (q (q (w 0x1e2407f45dd8bba 0x118429b40ff840e 0x16cc2c78546983f 0x317e067876a984f) (w 0x318e033805d0e95 0x1e3a21dc5ab0875 0xc344384c65819e 0x197c41f4c698fc6)) (q (w 0x131c568483f8bca 0xcbc60344c78976 0x28b606a8a2c980f 0xf8c1f3842707a5) (w 0x12262448a6698d7 0x317a63ec5e5079d 0x33c3a74c5f81aa 0x8b41644c8581aa))))))) (q (q (q (q (q (q (w 0x27ac2d742c9857e 0x2bbc4408aca93d7 0x10bc63f4c8788b6 0x327622b85369933) (w 0x5da64fc4530c2d 0x36c3a24ca7850a 0xbec1c84ca981a2 0x5f40f24cab82be)) (q (w 0x6ac0e64caf82f6 0x52c12e83708357 0x12ae2c884aa839b 0x2ed23c6c3210f19) (w 0x3543a44cb18662 0x309c4254cb5819e 0x61c28e4c2782f6 0x86611a82188a3b))) (q (q (w 0x267a65cc10f0691 0x267e33c86b70866 0x2f4265dc2dd0539 0x209a371c2c50dc6) (w 0x19644264cbd8dc2 0x32fe0ad8800909b 0x1852660c21b0335 0x2ccc5d44cc38bb6)) (q (w 0x1a62599c38b0722 0xc2c4808ba91552 0x1522554c53b1666 0x1522423c545108e) (w 0x15a2599c3ab0332 0x111c30b4cc58096 0x19ec48983a5106e 0x217a41bc5470a8a)))) (q (q (q (w 0x26040f54cc795d2 0x18dc41b4cc99366 0x20de2d98a9d16e2 0x2a76436857d122d) (w 0x32e448085e70ae5 0x20d403989b28ae7 0x220c2be88549367 0x21942be89029997)) (q (w 0x7600e8cc8999b 0x251c0554cc980e6 0x8dc34c4ccf8ee2 0x30266048568846f) (w 0x23ec46c858d106d 0x3c00a8744906f 0xe945034cd18032 0x330e2238cc2940f))) (q (q (w 0x2f22669c5bb040d 0x17b451e4bc98b02 0x21265ca8848947b 0x2e5634f863707e1) (w 0x175266ac32f104d 0x267c51e4cd78806 0x33661678316947b 0x28e62e08b8f1471)) (q (w 0x1a625c7c21b0a95 0x61414f45e78bce 0x2a5e18f8a9699b7 0x251c4d28a3b0541) (w 0x33761b5873b0e7a 0x15a2029c05303a9 0xcc58a4cdf8796 0x106620c8bc4962b))))) (q (q (q (q (w 0x317a5e2c28f1585 0x142c09a4c5f81ae 0x195632a8a72826b 0x24e250cc6cb1431) (w 0x192c5c349398cba 0x1d66322875894e7 0xd72589c65d1625 0x5a44fa435d8afa)) (q (w 0x266036809893eb 0x309a4dec6571379 0x191c2544c278302 0x2d9e3338b668953) (w 0x1eda588c6451621 0x15e465947b78ae2 0x1ca632987289967 0xde2521c6631485))) (q (q (w 0x196c3c043798cb6 0x292e3248a4a8f03 0x3fa04ec46b0139 0x5944d140ff85fe) (w 0x268e3648bb688d7 0x2e4a4ccc2b71331 0x162c6644b938c92 0x7760ee8848976f)) (q (w 0x6a2424c64918dd 0x195c16141a98cae 0x205636588148587 0x333a21dc5990875) (w 0x194c0554c6f8ca6 0x1bbe15b86ee8157 0x203ec13900f9 0x133c5e340018cba)))) (q (q (q (w 0x32e18980cb056a 0x742189c6a90ddd 0xd6448746ef8e1e 0x1c3e0aa8b9886b3) (w 0x334a487c4270ac5 0x2e6635186a70cfa 0x28325e3c4eb1961 0x22e648e88b9085e)) (q (w 0x7424b5c58d12d5 0x7042eb4cb18aea 0x4ac11c872e8383 0x22e04581be8baf) (w 0x13d4466801914b1 0x23d2664c4fd14b3 0x21a2667c8630af2 0x23ea669c5710af2))) (q (q (w 0x331a670c8630afa 0x30f25e1cae91786 0x31845e44c3d888a 0xf1c1ce4c618a76) (w 0x220c2b8887c998f 0x319606a8c6499c7 0x236a672c4f516f5 0x1a7a673c8e10ae2)) (q (w 0xd45cd4ce98cf6 0x160c1d389ed108e 0x31841c94ceb8a76 0x14ba676c5810b66) (w 0x132c5874cef889a 0x11c44d04cf1897a 0xd3c4cf49a18172 0x254e2b9895299e7)))))) (q (q (q (q (q (w 0x290467ac0350909 0x23444a24cf78766 0x33ac3f648d18cf2 0x14ec2c189ec99f3) (w 0x16fc1d6854a99f7 0x83c105860099fb 0xe2c10c839099ff 0x14ec0c98a408433)) (q (w 0x340e52288769a03 0xb8617082f10e39 0xf9a178c2870541 0xdca682c3a708ba) (w 0x341e172829d0416 0x15b2684c47108f9 0x641cd4d0b8856 0xecc1d683fd002a))) (q (q (w 0x343e1d388d89a1b 0x3432000c1850001 0xa140004d1188de 0x281a000c2b70142) (w 0xb4c18b4d138c7a 0x1b7437e80b29a2b 0x67c50446dd85ae 0x10e443346fd8676)) (q (w 0x345e34f85370b52 0x33561ed8cd519b9 0xce01980d71275 0x337612c825d0f85) (w 0x208466e87d510d1 0x1a66ec13702d2 0x3143bf4d19815e 0xb9c2544d1b816e)))) (q (q (q (w 0x23a68ec76b0036 0x1b4410c40818102 0x8664e18d0c811f 0xaf268fc7331379) (w 0xa14592851d066a 0xe7c1cd88088a3b 0x3c00c8d2187fa 0x115c692c0151a47)) (q (w 0x130c29b89c302e6 0x1c7c5b14d278d9a 0x2bc058800696c7 0x11bc23f42e185c2) (w 0x33ce3318cf29a53 0x2762695c05f1635 0x16cc1d3858d180a 0x12f4237847c980b))) (q (q (w 0x34be05b87509a5b 0x273a698c9b3103d 0x9d41c449cf80e6 0x31862c08c609a67) (w 0x2e242a54d358b66 0x7d40fc83629713 0x16ec10a86129a6f 0x7e41b045bb8852)) (q (w 0x133c600436183ea 0x1f4c33d8d0c9803 0x125446c47d3926e 0x34ee31c847c9a73) (w 0x16cc5ca858d1a71 0x111c69c4d3d8616 0x132c38585e30c26 0x125441b45e3897a))))) (q (q (q (q (w 0x244c2f18d3c906f 0x16cc41e82fd1202 0x178e2f9883d106e 0x84624180ad0421) (w 0x34f62a587110905 0x198c4fe85bb13ed 0x90403f45bb8bbe 0x312c60886131022)) (q (w 0x13d45fe407f8bbe 0x350624a88e49a7f 0x20f42f98307106d 0x2d162858b44906f) (w 0x95c309844f0fa1 0x24045cc4d438482 0x35161aa8c109733 0x351e25e84cb0e15))) (q (q (w 0x305c1308c51040d 0x163c2d986370cfa 0x19f61a98c0a84c3 0x309c49b82610fa5) (w 0x343c69642618986 0x25142df870b092a 0x346a613c8ff1a8e 0x23641d389d91a56)) (q (w 0x267c6258633092a 0x23fc41e8cb9184e 0x5ac4914c279152 0x13d44668d2298a3) (w 0x234c2df84c3154a 0x255461a8d14919b 0x130c4ae846f1892 0xfe402c80809893)))) (q (q (q (w 0x119405b826d0103 0x11fc58a82fd1202 0x300458b8a4517c2 0x19ec2378d2d0d46) (w 0x14dc0b8884b16f6 0x270a58ac4c302d6 0x17ac33e4b1782d6 0x30062618b168cfb)) (q (w 0x312c049895519b1 0x270c29681610856 0xf2c2b64d0f89fa 0x6ee2f481bb0797) (w 0x14b2633cc6719cd 0x20742324ce788a2 0x11fc16e8c2c9a2b 0x2b6c6964c2d8d46))) (q (q (w 0xff41cf4adb8cf6 0x33640ff8a3c9a47 0x130c4ae88d10232 0x112c27f85349a57) (w 0x352e0b589349a93 0x34e241fc4fd107d 0x99c0134d398926 0x21c0134d4d83ea)) (q (w 0x30445a283589a9f 0x161c66143598cf2 0x2541108026968b 0x2bac1558482812b) (w 0x124c41b85e28557 0x20a430f84a68bc7 0xd642eb8811199e 0x224c16e864f0602)))))))) (q (q (q (q (q (q (q (w 0xde21acc83d0b76 0x333c335831f17ba 0x34d4323807f11ea 0x16ec449835910f6) (w 0x25d42678d470fe2 0x16cc2f9864f048a 0x178c4548863107a 0xe9c69c407f8926)) (q (w 0x1e7c3798211048b 0x191c69a8ccf0cd6 0x18e4249864f0536 0x9141554211926e) (w 0x24dc31c821110f6 0x34e2108c4930b66 0x10ac30b82458b1a 0x1fc441082411a86))) (q (q (w 0x35c40842ab8c9e 0x224c155813b06b3 0x23d4667866b0c16 0x193c43d8d350c8e) (w 0x1fc445488630b66 0x34e40638c048557 0x183422388d88b77 0xaaa2ebc56f0afe)) (q (w 0x8442678d470b76 0x124c03f88ff0bc6 0x1564314818e80ff 0x163446c83b7109a) (w 0x176c21588f50c2e 0x350c37987710b8a 0x1f2c3cf87930482 0x63e323864f0cd6)))) (q (q (q (w 0x218c66785db0bad 0x81c12282708423 0x204422780871a9a 0x4dc0a2813b0fa2) (w 0x20f42d982e7031e 0x384449418f8fe2 0x16ec43d40e18656 0x132c6a38211031e)) (q (w 0x1fc5b8898d099e 0x124c43185e31152 0x224013407f8b66 0x69449c86dc831f) (w 0x7c3278285164a 0x31a200fc1a50a72 0x85413e41fb83f6 0x91603783de8423))) (q (q (w 0x2ed453382cb0681 0x9f6131888c84e3 0x762155c66d16a1 0x34ec35142cb987e) (w 0xede0d28c6e8683 0x22accb791045 0xd7a2ddc0af0162 0x1cda1afc3010bd6)) (q (w 0x186444941f383e6 0x17ac4cf89fd063e 0x2abc5518d470c66 0xc441808d39074e) (w 0x1cec323892d10f6 0x20f432783730f96 0xc9c00045d785ba 0x1ccc379836b053e))))) (q (q (q (q (w 0x2bc058879f0e86 0xa1429c82c70cd6 0x193c43d83170c8e 0x4341b282dd11ee) (w 0x178e5578d38862f 0x20440ee8893062e 0x23ec12c85d70276 0x1fc6708c2710c6)) (q (w 0x23fc4a285bf11a2 0x7c44941dd8926 0x17141bd89fd11ea 0x1e1c1b585fd063e) (w 0x1e6c3a187330e26 0x21ec323866b0f3e 0x16a40ee87f11066 0x20f4327894511a2))) (q (q (w 0x96433c82dd19c2 0x1fc47d88ff184e 0x312a00fc49310c6 0x19ac04a879f152e) (w 0x21ec0ff86470422 0x9641b282dd19c2 0x142c1af886311f6 0x4ec3e88811010e)) (q (w 0x132c6a387f1028a 0x175c09b801f099e 0x193c47f8c2704b2 0x23ec6708863107a) (w 0x1eda00fc07f0926 0x1e4c4a38a670556 0x34f20eec79b0f0e 0x18dc31c8595074e)))) (q (q (q (w 0x1edc2d4869f172a 0x66c67d42118a9e 0x9f2155cd39179e 0x9f62758bb5063e) (w 0x20441a38157071d 0x90412d87d104fa 0xaac47a821102af 0x1e4c4a3879b0f0e)) (q (w 0x21ec323864f0cd6 0xc2c41e8901060e 0x1fc67088fb003e 0x1b9a13ec49310c6) (w 0x74405780b1034e 0xfa42ea81850dc2 0x1edc32a85ff0806 0x1e7c37987130b8e))) (q (q (w 0x1e6c3c38793128e 0x2c632786470cd6 0xfc418bc5831a71 0x55c058435f8a76) (w 0x1a7420d835f11ea 0x1e4c4a3827d1a8e 0x1fc443d86470cd6 0xc3418583071202)) (q (w 0x23dc45f864f0d0e 0x23ec6708863107a 0x55e00f807f0926 0x1a1c0ee84e70161) (w 0x9f632786470cd6 0x14ec15583171471 0x22fc43d827d11ea 0x22a4431825911ee)))))) (q (q (q (q (q (w 0x338447d801f02ae 0x9f62f1849300fe 0x1e1c155821111e9 0x21ec323866b0f36) (w 0x9f43f88833062a 0x96400f8ce10c9e 0x1fc47d81571152 0x33ea13ec49310c6)) (q (w 0x23d41af8d390436 0x22fc343887b0162 0x22a412c8ce111ee 0x1fc434e886311f6) (w 0x9f42678d470836 0x1fc249801f02ae 0x224c19883588617 0x262a18acbf506d6))) (q (q (w 0x6642c188f501c2 0x204431e82270a8a 0x186c1d38ab71546 0x251c4da866b1a72) (w 0xc2c18a873b0e7e 0x22a412c827d0d3a 0x193c16e801f02ae 0x124c47d8ce110c6)) (q (w 0x303c408401f80fe 0xdac09d85c5063e 0x96417388210bfa 0x1e6c3a18787184e) (w 0x193c323866b0f3e 0x1fc47d8ce110c6 0x1fc46a389750b52 0x23fc33c86a3099e)))) (q (q (q (w 0xf8a070c493003e 0x6643bf805f0782 0x2a8c32082b30a7e 0x34e41d38c43018e) (w 0x351c4ba80e110f6 0x7c47f86790d46 0xe3440840e18926 0x96c275831f0fa2)) (q (w 0x84453386ad0482 0x19b415588f50b8e 0x193c35386a30b82 0x1fc24988fb10c6) (w 0x211a0abc0e1003e 0xe9c2c183bf14f2 0x1f42113c53b1a72 0x2c4120825b0f42))) (q (q (w 0x351c20d822711ea 0x1e6c4a3878702ae 0xa6c323866b0f26 0x23dc45f864f0d0e) (w 0x124c47d8ce110c6 0x9f6070801f00fe 0x2a8a185c0c70ff9 0x18ec32086a10a86)) (q (w 0x21ec06381d9056a 0x124c454801f04fa 0x251c3c3815683b3 0x191c33587930f36) (w 0x1fc4267883310f6 0x338432788a903b2 0x351a0abc07f0926 0x1edc47a82ab044e))))) (q (q (q (q (w 0x96407085a90b82 0xa6c43188fb02ae 0x191c335879b0f0e 0x1fc2498ce10c9e) (w 0x89c05888f483b3 0x7643538d470836 0x23dc45f86870536 0x964070801f19c2)) (q (w 0x218c03f88fb02ae 0x160c62642278926 0x10e447a8d39074e 0x9f612c88670f6e) (w 0xaae4da86190cd5 0x9f43c587850e66 0x9f62d4864f0656 0x9f418ac0c714c9))) (q (q (w 0x31c4ec8d3884fb 0x351c13e86a10c72 0x3384113887b0616 0x23ec0ab80e1003e) (w 0x1fe249886300fe 0x20cc35381d910f5 0x124c03f87f1099e 0x2d1c488401f803e)) (q (w 0x3861ae890880ff 0x55e175824d06e5 0x31bc5da822d04e1 0x2f3c42341d9928e) (w 0x1212113c3a7155e 0x112458742718182 0x133c138427d88aa 0xbae47287fb074e)))) (q (q (q (w 0x20846838243104d 0x2b401e864705ce 0x2abc24287511106 0x310c1d382d7179e) (w 0x273c41a42439212 0x44429c430b82fa 0x31469741138226 0x4063678100862f)) (q (w 0xe9c039859107cd 0x16642cd820086b3 0xd760608bcc8403 0xf8a1afc59113d9) (w 0x1cc62183a7198e 0x15ec472438d9a02 0x226c2bd888e87e3 0x33ec0bd838c88ab))) (q (q (w 0x546898b20871b 0x34b41f1842707a6 0x142e1d3807306b2 0x319a1f8c3f1122d) (w 0xe7a29fc56f0a16 0x15dc47245d5801e 0x15dc43b45d7920e 0x2b465d45e390fa)) (q (w 0x17f631b8b3f0d4a 0x21da30cc4951149 0x125444746a1892a 0xa740568c048d4f) (w 0x17f426787f105ce 0x16342d085450306 0x1bcc2d98d39074e 0x21ec323866b0f3e))))))) (q (q (q (q (q (q (w 0x124c00f85a50c9e 0x34e41d38c308b43 0x124c00f8ccf0b42 0x16cc07789408b43) (w 0x168436684c31a4e 0x16965c78d3c8b43 0x23322feccbf10b1 0x16a467446dd9802)) (q (w 0x5c43c385fb19a2 0x19ac29b879b0872 0x171c323816b162e 0x125447288e110ee) (w 0x1b742618bc30c9e 0x19dc12881f28e6f 0x299c0ee81d90342 0x7663c9894718de))) (q (q (w 0x16fc6878c491645 0x130c469895d11a2 0x1cde39b861883e7 0x1cdc3c2c49511b5) (w 0x186239bcd390b42 0x1cde69c87370da2 0x130c623863912a9 0x1cde30c87371a72)) (q (w 0x257468b82dd13b5 0x335a3c5c2590cf2 0x2f8c32a84e70412 0x171c0ee82110f6e) (w 0x251c3c3878b11ca 0x1e7c3c9879b0e86 0x21dc12c86470cd6 0xb5c24a885f11c2)))) (q (q (q (w 0x130c5e1864f0d0e 0x84639b8d390b42 0x4dc0aa836f1019 0x343468789c311ca) (w 0x2e6c23782dd0622 0x130c06389550992 0x217c470825906ca 0x34e42d08211092a)) (q (w 0x18f440442118e6e 0x31450b43118a8a 0x13dc686831086df 0x10e40aa852f09fe) (w 0x1edc5f1880d0b52 0x1e6c4a38787178e 0x171c12c84c30f26 0x251c24485528623))) (q (q (w 0x187430d85c70ee2 0xdcc09b8bba8913 0x1edc2d486a505ba 0x1d14244873b0f06) (w 0x2e6c31c84710766 0x191c43b898912aa 0x130c32783110cd6 0x217c47088e504b2)) (q (w 0x2f0c10886c3092a 0x1cdc69c85a10b2a 0x1341ef42118f0a 0xc461cf8a1500be) (w 0xe9c5228c431a5a 0x218c261881f179e 0x299a264c2110926 0x17fc273841f0c4a))))) (q (q (q (q (w 0x1e4c4a387710162 0x191c335879b0f0e 0x20a058c5c70c9e 0x16fc2e085fb0872) (w 0x32f416e86a50b52 0x90412d82470fa2 0x22fc34385c70162 0x1bcc01e87f111ee)) (q (w 0x19ac3cd87870f3e 0x3f2041c64f0c8e 0xdac65e80fd8c52 0x169c12c82e70542) (w 0x1d0c37987710106 0x191c335879f0f26 0x18e43f8803d00be 0x9c43bf887b015a))) (q (q (w 0x2f3c5578bcd148a 0x124c47b88bf0c9e 0x20e1d38d2d1886 0x11241ef8431012d) (w 0x96c3e8806f02ce 0xb2c43d80b10482 0x22fc34388a90b4e 0x3d2218c49311ee)) (q (w 0x21c0378449005e 0x4ec0a288110fa2 0xbe43d8821026e 0x10a4215861f145d) (w 0x24b43cd83df0cd6 0x1c3436f805f0782 0x60c0cc81d10efe 0x18cc320863d1712)))) (q (q (q (w 0xbc18a8aa3034a 0x10c41b282590db2 0x1a5c34d86930fe2 0x310c04184cf1a8e) (w 0x334c108864f074e 0x168447d801f0992 0x11bc519402f8926 0x77461285fe8107)) (q (w 0x7762e3879b0f0e 0x1161f3804507b9 0x22c43688c011629 0x7ce36e81f2862b) (w 0x10c645a8b170e99 0xa84314827f03b9 0x1e4c3798771053a 0x171c323866b0f3e))) (q (q (w 0x19ac244878284ff 0x77632781dd0f6e 0x15c20283ff0049 0x19dc04e841f1326) (w 0x7240e786270c4a 0x2ac53381d9034e 0x14b4269807f076e 0x1e1c32a85fb0872)) (q (w 0x1e6c3898771128e 0x1e7c3ca87930f3a 0x9442e382d70c9e 0xf7a012c1dd048e) (w 0x1dcc2a983b501e6 0x14dc2698a670f6a 0x1e0c2fd84390a5a 0x19ac30d861d0912)))))) (q (q (q (q (q (w 0x171c13f81fb004a 0x16a42df81f30862 0x193c1a0869f05ba 0xe9c6968cd307aa) (w 0x2f340568a450c72 0x1f1a012c3150986 0x90412d80491912 0x17c50a80b107be)) (q (w 0x9c43a488710fce 0x169c4568bcf155e 0xb5c18a80250da2 0x34b466984930d0e) (w 0x130c5228471074e 0x270c66e87f6804b 0x1264c88b7b04e2 0x34ac33587971a2d))) (q (q (w 0xd94261829b0c8e 0x2abc6878ad080af 0x18cc6968bcd00ae 0xe9c1a0822306ca) (w 0x291431c869f0b7e 0x337429b40578986 0x15c543898f05d6 0x193c024825903ba)) (q (w 0x34b45e68cd307aa 0x16842648025074e 0x18e434f85bf0b52 0xbc2618211148a) (w 0x33541b38a3a8093 0x251c26982430542 0x1e4c29787430de6 0x28541738cdd0f3e)))) (q (q (q (w 0x1d443fb866b007a 0x245c5e782710c8e 0x11c41d389091322 0xb5c5e680ad148a) (w 0xa8407e882680af 0x1d3c173803d06d6 0xb5c1ea8bcf05d6 0x86c388407f87b6)) (q (w 0x1edc2d4854b0d4a 0x1dc43c380e100fe 0x1e4c3cd87430de6 0xa6c323866b0f3e) (w 0x96405683a719a6 0x33f466086a480ff 0xf7c1e080150b7e 0x2abc3c7805f142a))) (q (q (w 0x18e41d38d2d179e 0x130c52284710c7a 0x193c02b807f013b 0xe9c6968bcd19a6) (w 0x2914238863d0c72 0x12436180250986 0x8442d084c9005e 0x21045e78310804b)) (q (w 0x291423883a71a5a 0x84401288f50986 0xb9c64140258926 0x1e345c68006805f) (w 0x19ac68f879e8093 0x1fe32780578c8e 0x2ae2238453001d 0x309a058c5f304c1))))) (q (q (q (q (w 0xe3a070c4930b4e 0x5ac429808f15c2 0x38426181f3116a 0x23fa070c4930b4e) (w 0x3f641e88a91972 0x34b43ee85430d3d 0x1444480867b15b6 0x5ac58b8aa5011e)) (q (w 0x7cc45a8853177e 0x169c07080fd0986 0x142a070c493090e 0x121c69c80fd8b22) (w 0x34345cd41a7804a 0x25743618d0f1892 0x73e46985c10986 0x2dc06280151a41))) (q (q (w 0x1b0c0e78d0f1892 0x17042df84c312ba 0x3f46a041cf91a6 0x3841b28487039e) (w 0x2032070c1a7004a 0x12544528835177e 0x1b440b58b0a83b3 0x1254452888f106a)) (q (w 0x1ccc46a81d883bb 0x191c327866b0f3e 0x9424380fd03ba 0x2c20ecc0e1034e) (w 0x35c40640b18d9a 0x23844478bc703bb 0x121c07e849500fe 0x19ac3c9894701c2)))) (q (q (q (w 0x2c4323864f03b2 0x236203fc025034e 0x14fc2bb80b10a16 0x325c4aa40e18ade) (w 0x76643b89890322 0x38403f80fd092a 0x69c26184870926 0x13f4672407f804a)) (q (w 0xb945f687b681c3 0x3f43c241a784aa 0x9603f8487004a 0x1fe35285430565) (w 0x3f61cd81bb0601 0x22320f9c1991829 0xbf451d826d063e 0x19ec23786a3185a))) (q (q (w 0x134c0b88cd108ca 0x2a9458b88e50a6e 0x130c368895302d6 0xcc40ee41fb906a) (w 0x1d0c68f836b111e 0x217c47088a504b2 0x251c0fd81cf11ca 0x19ac3cf86f30f26)) (q (w 0x21dc3238bc30c9e 0x34e401284c319da 0x2eec1cf41dd892a 0x584064847f1342) (w 0x7741738cf90182 0x1bcc4a381fb114a 0x191c335879f0f26 0x193c67688771786))))))))) (q (q (q (q (q (q (q (q (w 0x20d469c84c3004a 0x3f403f41dd892a 0x11bc5cd8d0d0766 0x18cc31c864108e2) (w 0x20d40ee8955018e 0x130c012853b092a 0x1b400e407f9a72 0x23c0b8846505fa)) (q (w 0x1b440b58b170a6e 0x6dc66f401d8986 0x11c4237839f1a1a 0x14ec3cc8b9b0c66) (w 0x26f2047c5851a02 0x223a07ec4a912c6 0x1fb417380fd1952 0x239404780ad0182))) (q (q (w 0x76400e88a5039e 0x2c42618495106a 0x161460b8d011a72 0x7603f80250a76) (w 0x7e1138697003d 0x14ec1d3854519d6 0x740128583071a 0x151404e801e80ff)) (q (w 0x160c1c6853b074e 0x1fc14d801d004a 0x21b41958856803b 0x2eec0168744803f) (w 0x13ec247402581ea 0x158c50e820680ff 0x18dc33f868116ce 0x1b242ec893306f6)))) (q (q (q (w 0x162c2b4408f869e 0x11b44ee409d8786 0x23ac06f889681fb 0x7664e9866a839f) (w 0x22b20eec46d091d 0x117a0fdc87f1726 0x176c56a42118b1a 0x90e0cf8a0a844f)) (q (w 0x94627b84b90a5d 0x956242836f08f9 0x238a130c4ff19dd 0x2aca13fc8fd0f4e) (w 0x13c0df42e58da6 0x244a175c5650ac6 0x2ad446388f905f2 0xfd40b984648603))) (q (q (w 0x11bc25d8a4507de 0x12ec296853102b2 0xc46173882482e7 0x45218ac01d114d) (w 0x11bc3cc84ad05a6 0x19ec35184bb0cf6 0x4560b984bb0a62 0x34520b9caa111dd)) (q (w 0xd061f783f51a96 0x190a02dc14500b5 0x4521b3c17f0302 0xede368836f89e6) (w 0x1cd21edc4a31489 0x15f40b943ff89ea 0x23a42c18aa882e7 0x10e41a085ff0b8e))))) (q (q (q (q (w 0xffc47984bb0a6e 0x24d4477825b0cf6 0x1f3c3688b0b10c2 0x1e1c1db8839103a) (w 0x192c0b9866b0f36 0x12ec4cb88790c8e 0x218433d83ff11e6 0xedc41c86d11616)) (q (w 0x123a0b9c01d02d6 0x192c4794341877a 0xd0627c8340876f 0x3ac071845f073d) (w 0x19a422283bd0682 0x107e27c8b96880b 0x2a441cd89b90531 0x5400c800f16f6))) (q (q (w 0x35c06f85108863 0x5cc36885311386 0x5ce261816b1332 0x12263cd878712c1) (w 0xe6c24644a384b6 0x28c400a801907fa 0x5c423244bb88b2 0x270c27984bb1a4e)) (q (w 0x1b442618ba50a62 0x198403f44bb82d6 0xdbc5418d2480ff 0x1b440b584bb083e) (w 0x1a3c30d86908977 0x20e25f80828993 0x142e1d385910a99 0x14fe07580e30735)))) (q (q (q (w 0x22122a1c5ad0ded 0x16863e58afb0fd6 0x1214240849d09a1 0x1f140378876893b) (w 0x1494027872e8b4f 0x17ee1798cda8b83 0x290230dc641081d 0xc6a30ec1990c7e)) (q (w 0x123a08bc11705a6 0x1d12169c39d073e 0xaaa33bc497074e 0xaae39d873f125a) (w 0x16c638f87790b61 0x81c3c482d101f1 0xd6c1c7838b042a 0xba40a140f9869e))) (q (q (w 0xa5614a89128287 0x10ea1adcbd1071e 0xe2a339c6730ce2 0xb9217dc16505f6) (w 0xf5c14e42e582b6 0x2f3452280ad0c7a 0x1a3434584af0b52 0x6042b443d7874e)) (q (w 0x20e433283c302fa 0x1a3e00e88788d03 0x1dba349c275195d 0xc2c5db884b0b8e) (w 0x4c006801703ee 0x2a9a185c3d50406 0x2c6234dc18102fa 0x2f2234fc17b02fe)))))) (q (q (q (q (q (w 0x11b41b346d98b66 0x5ec36c8a748dbb 0x19942b2856903fa 0x34427801d0ec2) (w 0x5f40c08013002e 0x1b7633c86dc8dbf 0x743b086650dbe 0x5c009800d109e)) (q (w 0x1c3606c87fe8dbf 0x1c4606f876b0652 0x1cde009800d002e 0x127c252852d1079) (w 0x1a143018605092e 0x1d441b38bc90bb2 0x2104101817b0af6 0x5c009800d0e8a))) (q (q (w 0x28d435644a58d0e 0x180e322866f0c96 0x255455184b91a19 0x1dac15e82851046) (w 0x4c006801701be 0x19443b5468588da 0x20f4342877381be 0x1d143cf8733092e)) (q (w 0x1a1600b8013001a 0x19aa3bcc0df0ed5 0x11b425286850ee6 0x15a42b283c90e6e) (w 0x340c0817d0cca 0x1b7c32280170026 0x4c5ed44a59082 0x20e2342c18102fa)))) (q (q (q (w 0x1d2425286df892a 0x5c009800d0e8a 0x1cde57d8a10894b 0xbbc411897d0565) (w 0x5ec0bf82dd05d2 0x3436f87448ee7 0x12da3c1c0170026 0x246c49784e5080e)) (q (w 0x1dac4a68a110d16 0x37c3a18931128e 0x10943cf87950f26 0x19bc3018b5d0cd6) (w 0x211441786450ee6 0x4c00b800d090e 0x33f4507478b8c96 0x6040bd878b109e))) (q (q (w 0x4c00b800d08da 0x1e3c29c87788f17 0xff420780ad018e 0x4c00680170cfe) (w 0x37c5c5478d88da 0x1e3424b883d09f6 0x36436e884f0ee6 0x80c0fe878b0e9e)) (q (w 0x4c00b800d0e92 0x3400b87490e22 0x256427747118026 0x1a6c1e4871089df) (w 0x1d1442087830cca 0x15bc00b8013001a 0xcc43014711894a 0x77427d894d10a6))))) (q (q (q (q (w 0x15bc0068497107a 0x1e0e243855b0b8a 0x10cc0778d270bdd 0x11b40ee87990dba) (w 0x1e2e0fe8497107a 0x14d4298840b07f9 0x1e0c3c5884e8f1b 0x5c00687450e92)) (q (w 0x1c442ad80130aba 0x1d1436f8841094a 0x1296009800d002e 0x1294420817b19f5) (w 0xa8431383d6894b 0x2b4063878f07af 0x2fac009800d002e 0x1e7c3ca86f31262))) (q (q (w 0x5ec2b7866b0ee6 0x213c32284a50c9a 0x3400b8749003a 0x5ec4f6455b8026) (w 0x151a2adc55b0302 0x1d122aec18102f6 0x5c2ad8711892a 0x1b722adc013001a)) (q (w 0x27b441a46dd8cc2 0x6040bd856f0aee 0x1a541a18d1c8f07 0x19b45c9884f186e) (w 0x11b4009800d002e 0x26f442943438b52 0x11b41a183670cc2 0x24c43cf86f30e66)))) (q (q (q (w 0x19343c1866b0f2a 0x4c006876b0c8e 0x19841b34343802e 0x2844346874f0cda) (w 0x12a4056847f095e 0x5c006846d0ee6 0x20f21b3c6470026 0x34740568799092e)) (q (w 0x1dac1b3884f186e 0x34236874501be 0xd0a1b3c013002e 0xd9c1d3854b01be) (w 0x1e7c3ca86f31262 0x5ec32387830cd6 0x1d84252864d0302 0x4c00680170e92))) (q (q (w 0x130c262831a8687 0x2a8c1598677107a 0xd0c41180c70212 0x5ec0bf81f708da) (w 0x3400b87610406 0x27b21a1c55b0026 0xd9e0c0817b0b1a 0x2b40608c390035)) (q (w 0x1296009800d002e 0x34c21bcc3790e71 0x2ffc41a455b8af2 0x163c34944a5894a) (w 0xc2c0ba4677903e 0x137c16181a5103e 0x1e4c4a38343067a 0x214c335894d02eb))))))) (q (q (q (q (q (q (w 0x125c41a87830dba 0x743b084bb107a 0xd0c009800d002e 0x1292161c6470cb6) (w 0x1e0c335879f0de6 0x191c142865b092e 0x156a252c2c3109e 0x1ccc1bc455b8ade)) (q (w 0x19ac301879f0616 0x3400b88350ab6 0x191c32d83430026 0xc2c2bb8c6c8617) (w 0xa1432d870d067a 0xde6161884f0c8e 0xf540ee842707a1 0x127c35a46958026))) (q (q (w 0x2f6420f85ed07fa 0x14d42058695106a 0x5ac36584fb0a62 0x7f6330834303fa) (w 0x1d3c0fe84a51079 0x4c006801706f2 0x11141fe41fd8a9e 0x14c429a84b90982)) (q (w 0x12962608a8086f3 0xde427e84f507fa 0x1b4c4c245ed8d96 0x2c741fe87510982) (w 0x5c26984f709fe 0xd0c0b58013001a 0x100432a84f08d2b 0x212c2e38b1d1496)))) (q (q (q (w 0x251c34a83790da6 0x19ac3ca87931262 0x19bc18587ff0352 0x5ac2f688531182) (w 0x125441e88350ab6 0x213c0fe88390926 0x211441786470586 0x2d720d4c65b0686)) (q (w 0xc7c40582c389d6 0x29a4429861118be 0x37c41c801d109e 0x5c009876b0686) (w 0x210c2a5430b801a 0x18cc1b383a7148a 0x6040bd81f70616 0x37c41c8783003a))) (q (q (w 0x4c00b800d0ed6 0x37c41c87110617 0x3400b81a90ed6 0x16444d941a98026) (w 0x1a7c4114379903e 0x208c183855889e3 0x6a458c88228ab3 0x25320bfc17b02fe)) (q (w 0x251c539884f003a 0x191c335879302ea 0x173c329800d0616 0x156c278817f09ba) (w 0x124c41c4175906a 0x1d3c53484f103fa 0x34009801702ea 0x25320bac4970686))))) (q (q (q (q (w 0x6a600684e709da 0x7f6323864d0cd5 0x155421086250d55 0x173c32681a50f02) (w 0x137662a82bc8843 0x1dc44a3842106f1 0x13c418581fd0f26 0xc2e2ad883502fe)) (q (w 0x20d418585ed0e9d 0xd0c0ba883d02d6 0xc2e0098017001a 0x1b7c27d8b910f19) (w 0x5d441e816b0d96 0xc2c1ea83d10686 0x153c009817f0836 0x7f41a88a7286f3))) (q (q (w 0x1d8425d81a9109e 0x214c2e784f1092a 0x20f4185857706f2 0x4c006801702ea) (w 0x14d20bac17f0686 0x29720bfc6cb09f6 0x170c0d4c18102f6 0x6040bd81f70a8e)) (q (w 0x7f620a854a83ef 0x5ec0ba8cfb1081 0xd4624b88350617 0x7da1bcc4c50909) (w 0x12e429841f78ade 0x233a210c4f307a3 0x2722adc3f509e6 0x210441a881f0cca)))) (q (q (q (w 0x5f42b8857b0afa 0x28a45fa409d8302 0x173e322866f0656 0x1c420fbc5f303ed) (w 0x1a2c2d4854b074e 0x5ec33587951262 0x1a7c3c786470302 0x213c429866f0c9e)) (q (w 0x5c006801d03ee 0x33ec41a46118026 0x194e0bd8841092a 0x29fc59a8c0312c1) (w 0x171c58e840109a6 0x1f7c0b284c50ca6 0xbd417189470f0e 0x18443c9879b05e6))) (q (q (w 0x214c33781f70cd6 0xd4441e8845105e 0x193c34f878f0c8e 0x5c006801d109e) (w 0x1c420fbc3430026 0x12e41fe45ed8bda 0x109c68546118982 0x17b2329c18102fa)) (q (w 0x17b61a8883d02d6 0xd0c0098017001a 0x194c30841f783ee 0x5ac0bf88410a62) (w 0x13ec1a186cb02ea 0x1d841a8883d0cc2 0x4c00b800d03ee 0xa1419e8c6c82ff)))))) (q (q (q (q (q (w 0x191c06f876b06a3 0x214c06c880b0c96 0x5c00680130ec2 0x1d8404e869f0f1e) (w 0x5c006817f03ee 0x19943b7409d8026 0x15c42e3860282ff 0x194e555878e83ef)) (q (w 0x1a5614282e916f9 0x37c4a6833d0ed5 0x191c329469f890e 0x20243a546538cd6) (w 0x158c11d85ee8d57 0x237c1c8423b8ad2 0x170c2a545ef8716 0x2741cd8aaa8dbb))) (q (q (w 0x15c411d876e8dbf 0xe741d085f30ade 0x15c40bf809d07e6 0x24f4356417f8d52) (w 0x1e7c3c98733128e 0x1dac3b785c70ca6 0x2741cd86690cca 0x8ee0bf864b0d3e)) (q (w 0x67450480e90ed5 0x1e3c3b785c50ada 0x251c36f8bb50d62 0x1e7c3c9850f0e66) (w 0x2d743a58653091a 0xe741cd83a109a6 0x192c35483f907e6 0x27434f817f0476)))) (q (q (q (w 0xe7c1ce823b091e 0x9143c8417f813a 0x10e421e844119a2 0xfcc1ce839b07f2) (w 0x11f211dc09d07da 0x324c5bb4245895e 0x1e743b4851b027a 0x8ec284880b09a6)) (q (w 0x1c2c24b8cd1048a 0xfcc0bf874f09f6 0xe6c1cf83f907da 0x1bc233413d813a) (w 0x19ac2b783dd07c6 0x194424b8cd1027a 0x1e3c06f86470ed6 0xe741cd85f31556))) (q (q (w 0x5fc3a784fb0e16 0x2741fc83ed07e6 0x2741cf839d091e 0x4f60bf874f0cc2) (w 0x30400d82f507ad 0x24c432489d9015a 0x2c443cf87950de6 0x4f45b4839f0c9e)) (q (w 0x2741fc83ed07e6 0x2741cf839b0d56 0x5fc249870a82ff 0xfe4668813d16d2) (w 0x5fe04e83ed07e6 0x33441ce839b16c1 0xfb41f9817f0e72 0x1e3a0bfc09d07f2))))) (q (q (q (q (w 0xe6c1cf817f1546 0x4f45b48495013a 0x2741fc83f307da 0x5fe27c8c22827b) (w 0x257a11dc4f31845 0x4fc4d3424582d6 0x7d41a9831a87af 0x1b0c08a443d859e)) (q (w 0x66c01583e0822b 0x22642a2821f081a 0x93c07b868a87c3 0x31424040f785ee) (w 0x34c44583a0849f 0x142631e86311846 0x143e06880db0ec1 0x18c602e80670ec1))) (q (q (w 0x2d2a0a5c14b14a1 0xdca329c9a51262 0x14c234fc257027e 0x11643a646ab898a) (w 0x64444346b1889a 0x89e1e482268dbf 0x33d2385c1a50581 0xe9c50b470d8072)) (q (w 0x964658474993b2 0x192417489708ee7 0x1e0e20584668f03 0x1c3216cc0c505b1) (w 0x1e2e062802b158a 0xb660aa82d91909 0x227c57a82850f01 0x125461d88e48f03)))) (q (q (q (w 0x23cc3278b11122e 0x64c240886d08da 0x1c3425786530f2a 0x191c0c18039006a) (w 0x1e462b7866a8f1b 0x21423cbc03510a1 0x1e5c23684810072 0x158c219848e8073)) (q (w 0x33145c047978cca 0x133425f800e8f43 0x19941e487ae8f8f 0x1f7e2608c9c8f5f) (w 0x1d3a3fec53b1145 0x128408547ff814a 0x15fc3d388e48217 0x20262388b828943))) (q (q (w 0x1b7a40ec193130d 0x24640c1881b0f02 0x207416c82b7003a 0xe4479849311fe) (w 0x2a7412c87ca85b3 0x1d3a36fc86d122e 0x310c61d87a700be 0x23fa40ec6df0f03)) (q (w 0xbbc40e882f8926 0x193c00e89190c8a 0xe447982d91a82 0x1be0378d4085b3) (w 0x207647984c5105d 0x23cc40e835d1a81 0xb643fd835d8072 0x84c018807a85b3)))))))) (q (q (q (q (q (q (q (w 0x1ac404380970122 0xc626084b90e9a 0x1bc018870d1909 0x5243ec881b11fe) (w 0xd743fd81450276 0xb6409b803911e6 0x48452681248063 0x24601a87be80df)) (q (w 0x5ac4798a4f1a81 0xb663c88c2e8243 0x9d4335896707e1 0x246432282d903be) (w 0x263c2ce89a50f2a 0x1d3c02e804b009a 0x261c09080ad016e 0x740c1816b0122))) (q (q (w 0x22d401c88f30c9e 0xb2415e40918062 0x23cc048882e8243 0x20bc47940918072) (w 0x98c0c742c98072 0x12e403a874d0d62 0x1d3c2dc8c430982 0x86c45783050056)) (q (w 0x263c63989651776 0x5ac0488853110e 0x63e01888b50592 0x32144c382b706c5) (w 0x1e0447242d9870e 0x193c5888917092a 0xb621aec01d1232 0x7d40fc82130436)))) (q (q (q (w 0x84e14d816b0336 0x13143fd82f50f19 0x7448c82130e1a 0x244164818f11e6) (w 0xc601c8031116a 0x1bcc01cc4a9130d 0xd7443640918f3e 0x1fec17a8091031f)) (q (w 0x2464056898f0182 0xc45f54091803a 0xafa109c9190c8a 0x24c410941cb8396) (w 0x1fec17a818f0f2a 0x246424a88e50dd2 0x1ffa109c091003a 0x84c4438b191776))) (q (q (w 0x246018816b0122 0x129c48d862713dd 0x12bc26282dd0ff6 0x214c35d85b90566) (w 0x321440d89870062 0x20a425086de8427 0x1b5a164c86d0276 0x113404b89c304ce)) (q (w 0x24ec20980770e9a 0xbfc4aa848508de 0xb243fd84c5061e 0x2464322885305ba) (w 0x1fea03bc81b116a 0x24b4262873b09aa 0xa0c320817712aa 0x10402380770566))))) (q (q (q (q (w 0x261c40d82130022 0x193c2438031190a 0x24445a89190c8a 0x5141b94047803a) (w 0x26d40c7407785de 0x1f64177869f0e7e 0x5540b487fb1036 0x7448c886d02c2)) (q (w 0xc45f58d40812f 0x63c3ca89310c8a 0x221c00e891905d2 0x24445a8097008e) (w 0x263c1748038808f 0x1e7c3798047015a 0x246404888b5031e 0x21444794039803a))) (q (q (w 0xea412740398072 0x23cc2368851008f 0x24624b849311ca 0xde204bc4bf08fd) (w 0x1314297418f8182 0x195c1428b7c8427 0x2bfa127c2ef0656 0x2eec07a847f005a)) (q (w 0x99e0b084c5031e 0x2d0a164c13f1835 0x16f464f42d98d8e 0xfac1fa84d085ff) (w 0x26e41de800e86bb 0x10a42058ad086c7 0x27c5ff43798936 0x104e1d68c2087e3)))) (q (q (q (w 0xf5a250c169183d 0x34c3c743d784ae 0x1d8c28d44a781ba 0x1ac6359873a89ab) (w 0x129c359c0c501f9 0x131c64e8ad08dbf 0x2b42374c36f1516 0x1a82386c44b08ae)) (q (w 0x312c29a476388b6 0x1e3614a83888f03 0x1e460af8b091955 0x126c26084fd15a1) (w 0x16342298a9e8fb3 0x20762c08a628fff 0x1f2c39e862113fd 0x1f8c57d814500ee))) (q (q (w 0x294321482f8c8a 0x11b404f847f093e 0x89a052c53b0cca 0x16d43fa42278cca) (w 0x89c5688d0d093f 0x1d74680878f014a 0x15ec29d88551106 0x15bc43b85e30afe)) (q (w 0xf0c1bc83dc8ebb 0x1845d547f59672 0xfe2030c3e300d6 0x114c5688c43018a) (w 0x1841e28c4f1046 0x21541ac83a717fe 0x1fd443e8ce30af2 0x15bc3ae83a70206)))))) (q (q (q (q (q (w 0x1d76686848080c3 0x1fd643b857b1105 0x11a1afc19306bd 0x1a3c419c4a708da) (w 0x21ec3be84a6906f 0x20dc43b868f092e 0x21161d58c6a9087 0x213629285c1079d)) (q (w 0x2b4438684450fe9 0x21ea429c40b0972 0x21e442988678926 0x14ec44c406180c2) (w 0x222e2b78853874e 0x219a027c04f174d 0x21e42058ad1088a 0x219a446c3791672))) (q (q (w 0x2ce443c888d0972 0x1ebc568437986f2 0x21e443d846d0972 0xde443b8495092e) (w 0x2bec41443798816 0x20cc43b48678c8a 0x20ce249849710f2 0x221c19e8af30c05)) (q (w 0x364494886f1006 0x125443c80df08da 0x1c34213844510ee 0x221420584b915a2) (w 0x21ec1bc80611086 0x28143ac40619066 0x109c049892886f3 0xcac593488d8856)))) (q (q (q (w 0x22b60308a44912f 0x21bc48d80d51005 0x2dc17783f914b6 0x184411847f12fa) (w 0x19ac3cf874308de 0x15c432683b30c8a 0x22fe237806108fa 0x1845f084a70d1d)) (q (w 0x129e45f888508de 0x326a45fc6a110f1 0xf7a463c6450c96 0x1a45d948cd80be) (w 0x141c3308b3c919f 0x160411348df8bbe 0x454386852c844f 0x1b0434784c709f6))) (q (q (w 0x1ee110807a898f 0x1b0629a80610a61 0x1aba47cc0c515ad 0x310c3c746af818a) (w 0x219e43387e29213 0x2b4249ac6cb0d81 0x1b4c3ef49398982 0x70e32281c29277)) (q (w 0x2d2249ec3b3169d 0x8fc4fb49418d92 0x8fe33c86b9138e 0x24e20b1c1630a5d) (w 0x2e342a149398972 0x1ccc37989310d22 0x14e43cf8795015e 0x194432285710cd6))))) (q (q (q (q (w 0xeda2a1c2f5050a 0x9fc48a43b78c9e 0xa6c19487a284ff 0x5dc3d14691818e) (w 0x24b44da866b0c3e 0x187e327873b0e7e 0xa6c30f869106e1 0x24544358259018e)) (q (w 0xc8c3724691803a 0xf1c1c247a3865a 0x11d4341492d8cce 0xb5405d8b3a88eb) (w 0x14ec33384710c86 0x2ec15942d5851e 0x81c0ca85470446 0x5c147853b0372))) (q (q (w 0x88c15940bb85aa 0x62341c1950a8e 0x1d7a4a2ca070cf6 0xf3c3218945170a) (w 0x81c2f380e3014e 0x1594217809f0d06 0x5c16a80bb1146 0xa3c29d86670022)) (q (w 0x27436c884a8023 0xd9c34240bb82f6 0x283216ac09d1096 0x29041cd43678bb6) (w 0x1c443b045e78a92 0x15a40de85e70332 0xb5429d801106ce 0x6642f343678cce)))) (q (q (q (w 0x15942b181bd073a 0x199c16a80110a76 0x4f609e87508ac7 0x228a341c5e70332) (w 0x14ec34181bd009a 0x6f633382d50022 0xe742a2860507b9 0xd9c4968b33074e)) (q (w 0x199c16a8563037a 0x2aaa0dec0110a76 0x6f400885e716aa 0x2e1408440118a76) (w 0x27442580bb0e5e 0x190c008817d0406 0x14ec14781bd08da 0xf341c240118cce))) (q (q (w 0x14ec0de80110cce 0x2ee04e884a8023 0x6f60cc83b10a95 0x4f2101c4cb0d49) (w 0x442c080db178a 0x654290401181a2 0xd9e3ea8ad885ab 0x238a1c2cd0d0a89)) (q (w 0x148647883b1892a 0x1bac1cb83990e35 0x8342e9877b0e2a 0x126411585f9080e) (w 0x28445c9893f084a 0x2734356836b0cd6 0x251c39e87950f5a 0x192c39089a50de6))))))) (q (q (q (w 0xba433786450d0e 0x109424c89f2872f 0x2734356822b0bea 0x1e7c3a1864b06d6) (w 0x1a1c49f8793128e 0x28443378b93080e 0x1e54498864505d2 0x2dc06283f28733)) (q (w 0x12e42608b0e8ac7 0x179e12b80768ba7 0xf8a2fac15504a1 0xe741cd813d0b0e) (w 0xe8c22983e68bf3 0xcf4304866a88a7 0x27c2304c6510c8a 0x231c3458bb9080e))) (q (w 0x1264337864b0c8a 0x1e7c3a1866f0d1a 0x1e4c4a387951262 0x1094322864b0cd6) (w 0x321c60316ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(2,1022658462838857901531946696754),(3,1823994134176776196),(7,119860593524869),(8,15503646901),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,2072663),(15,9371765736939972976680),(18,7379584926581276164168),(19,515044718053547161499015979150),(23,11806208975238309601309),(24,17047003262),(25,4462669914206844764081977826623621),(28,1144038011685601406),(33,9076843046387410083975),(34,1044949476249731207),(35,14094508165),(36,3456776136663793465659835037880726712045682692),(39,37222562563496288468169595146541793415),(41,89464347903039054343880711),(43,4686004476657223000117),(45,35667148894162007829487633),(48,121510062096436),(50,936859236700397701),(55,5111711971772587458231506138464396),(59,11806479192864883712017),(61,918838238302544004),(62,47522051017484428944849675546907615249),(63,1148541614467727558),(64,4442283510990026350577335271522436),(65,140202430685341),(69,62568626536596447358476422),(70,108203399286036679835312166),(71,631423777865825845540898136226),(72,17046683745),(73,1153061708313116883),(74,515044718533180521813973803150),(75,120410617389204),(76,1085491216597000332),(78,1335409),(80,1491011),(81,138554573168781),(82,127008291610771),(84,100067639189659),(85,1085487370991116421),(88,139104395993257),(93,1966243),(94,99517144924221),(95,106115020243101),(100,14765236357),(101,16980025501),(112,9408920465212465315952),(114,115457101795695841719599151),(123,517278381691273799240357174214102670778376),(124,633902377732338309335967088800),(125,119687567144360528807575596),(126,14429618309),(127,77075699505508196780597405),(128,76473450484245892672528553),(129,14765711561),(130,1153045214564843713),(131,114852565098911132782436397),(132,14765711541),(133,995397782834733202),(135,140204712665261),(137,3837341632337058996253),(138,1148557008301703387),(139,9298154414233064145051),(142,1035950524204638342),(144,51510140712461438352523464740866195486),(145,11806353092076256960529),(149,1148557009375518910),(150,287228385649131817761157406740),(154,9408771818932743168154),(158,131951194325124),(161,4686035998006323879967),(165,11806353092076122742801),(171,11806208965891655467037),(177,8302034753246813462673),(183,114362699792520),(184,140754468610253),(185,139103321989303),(186,1335399),(187,11437373174605322534943),(188,1071984270166769847),(191,9076811512392852299911),(196,1315075283132653572),(197,75867068865325044331724948),(199,15101100189),(205,810742502202318980),(211,61150735102735887864749181754398883885),(212,15570935971),(213,17614360195764928077432756408097587204),(214,262460819745340580137078677510),(215,123158255804585),(221,9076838540037728886919),(222,1062973770632175749),(223,819750800968704134),(224,311994441502579288907440308268),(225,1711437685778645052),(226,1035927981531652230),(229,93696104699460626541748233),(230,11806425167262682431505),(231,7181353014),(233,11363757363134139375652),(235,1134987379305578550),(236,209464884887656),(237,71946858883413538964472055771764768809),(238,135254830145734),(248,110513872085161),(249,129757540163717),(251,572025879736934462),(253,114855037223830736656498795),(254,1017935025579524260),(255,864795044384989340),(256,1657456611449176144),(257,1139548160517578940),(258,111225344855152482161532945),(259,102266259734690),(264,1085481872896082053),(265,1013431975908999325),(267,110513066606725),(268,9445746396616359190688),(270,98967322140813),(275,132506655056079),(276,93696104699460627078701094),(279,66498188942734347585355909),(283,1044962119425335471),(285,9076811514592211124359),(287,77380661434359819607441570),(289,2150098843603716459575852614696964),(290,1148541614937571521),(292,1441187618040832017),(295,38388006751547119590703133),(296,1013430326641557663),(298,1044956072983822504),(304,8302025738897511932049),(307,123705931047060),(310,869296994543485073),(312,14765555869),(318,8043721778971679006760),(319,9297771570876174303304),(320,11843278096073809494024),(324,419247152002633912475140212974032112369668),(330,8892199938873414262946),(332,8892371098750475092164),(334,1387141674136010772),(337,9408969986663605567636),(338,14020097521897922011165),(339,92368976379944),(341,1445720358551797815),(342,103366643851433),(348,170428463505446),(352,1396180759362314278),(353,4686036001856091045919),(356,11806208975237504294929),(357,13154877621),(358,130870721258093759498174490),(361,74357129229031411410845828),(362,1139534963693494445),(363,67),(364,77077913376038260135559344),(365,1148524020133937318),(368,262463237855265752723526688774),(370,8892344059559316627615),(373,609138438975003871658447847592),(376,11363716799951167463444),(381,77379554359468629844836509),(383,77380144830927622167199917),(384,633898146196650609570183643295),(389,1646755),(392,314471832664470944517015724061),(393,12655038443398837493791),(394,139102583783488),(395,131951395651696),(396,9298064316948259307644),(402,14093884494345342033979),(416,9076811512392852299977),(417,1573027),(419,869299742987010207),(420,1148524020670759074),(424,38387748726840606822146079),(427,1148522920622260386),(428,13960290473),(429,348490022376541597985392620583243331420320),(430,1135030266232430748),(431,124258304204933),(432,864796144030818462),(433,8043748802220925706402),(435,1080969473349263401),(436,100616589312040),(439,1153060607929049303),(444,114856513170561249278140508),(445,9445881521099197178046),(450,1062977070576648398),(454,127558852616361),(457,1139543211977179324),(458,140204713058524),(459,93394205601230858849075253),(460,933445177628094913627862581301),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(472,138551887888471),(475,17047404663),(476,117661166739542),(477,12027736546106405347334),(485,74357719596934552620417159),(487,963883583378350214),(488,1153045214564933792),(489,1035945575865442438),(491,38388006850631808145678353),(493,122610312241353),(496,41875550220002216351079281962383638693),(500,15053020595190753755202),(502,923326993851793540),(504,14430052499),(505,932334193106534532),(507,14093884494344268242975),(508,986377388634980484),(509,1085491218744918212),(510,119860593524899),(511,77380661420837475651690679),(512,933444573054567718107344601165),(514,70125999540869394259697826),(519,14094540948),(520,9408979020803848028308),(521,15101173908),(523,631417429234200762587020525716),(524,130302598054029),(526,12027736547755672788998),(527,9445746393866841956512),(528,1153045214363574432),(536,4564081967666118052877509807964262),(538,76472859994752709356159124),(541,309519165997544756919495245870),(542,9408974489714014150812),(553,1085495067304075400),(554,1080973873946370102),(559,1044949476249747589),(561,671093523109830709),(565,8892344059559316570269),(570,9076816018189959184531),(571,35665710003088262814752797),(580,13909353998814947180592),(582,139103322169540),(590,9298167931629485654164),(591,132506654974148),(592,1153054010859290769),(593,113945427958292047303352337),(594,1153045213423935648),(595,66196400173633820154142772),(596,1387141674270367764),(597,1148544912062750855),(603,262472305979671133941301526556),(605,139103322169537),(611,77078356138425126000951348),(612,1711436585126035516),(618,314466089898014505589604278304),(620,1144031963700273247),(621,14362787959),(622,93696621532591249995259954),(625,122407650373614628820762655),(631,2150173131189928875084353894891550),(632,1335348),(644,15235530967),(645,129755862343844),(647,117660026175574),(651,1153045214564450385),(652,38388006895667805359087654),(654,51510160994871042077953842285075800082),(656,138552828035196),(658,140203907670214),(668,468407350286786580),(671,968382234062241924),(673,2535581006038571652189612952322077),(683,1044931881915711621),(684,139101174259764),(685,74357424422003927749820550),(686,15839592611),(688,131404995559591),(689,113810326331526),(691,1071984270166769830),(693,12148088979),(697,9408979015304142626978),(715,633902378027445676620377243712),(718,1387138925356941332),(720,5111612925686824602780340018610208),(721,88517128732700),(722,584376010969020972419532619944),(723,810723254305456144),(727,1639371844329504812),(728,37480722275684918933962796),(732,990891434696556676),(733,421967749017621098016838501415330152423445),(736,140203907670151),(737,1135039063399170220),(741,14765260933),(743,63478344906699133715551532805798723639),(745,1013431426019033128),(746,65894242622850079749456006),(747,1144040762612105321),(750,74357830281905344559308966),(753,1035937877538447412),(755,11806479192864413949969),(758,77076142177812074378330199),(759,9445602263833949544608),(760,1144045712428351662),(762,123709756670111),(763,9371954918371362455710),(764,69822882403525879189782660),(765,93091900318791571029205033),(766,8301791526421677801502),(769,572025879535616062),(772,4686036001853943365663),(773,13909417045358889328681),(776,123709890871459),(780,109964048392256),(781,13758783636),(782,127555496738949),(783,6511277449286816624439370619191327),(790,37783433390982034291671069),(791,1153061708313116862),(792,963863238788849750),(799,124806717800596),(801,21104030011616605112678070520719589436),(809,126035128903311657187844132),(810,1720444884026613847),(825,37783470270965980770877486),(826,8560226109437798326417),(827,132504104493096),(830,9445881507353221144751),(832,1044962120633180246),(836,851262250169065525),(839,139102583685172),(840,4868226489950081894173753462751263),(841,1085495066498506915),(842,37783285587326621494714400),(844,1071984270166646959),(845,1071983719337214115),(847,11806208974137992667153),(848,109963243085876),(851,109963377303606),(853,1153045214564450461),(855,14765072517),(856,1445725305683058743),(857,1761413),(861,963869838073380998),(862,4685941404821291966514),(864,9445746397713320378420),(878,76171182090802697717776548),(879,14429880372),(880,11363433064927097757716),(881,5192905994554511962466671706652840),(882,1751958533056086060),(883,1842008532686258180),(884,633901773564549397697394901044),(886,126035128903311657187844116),(887,15532626910815719833636),(888,8302039248048467902494),(889,3547445),(890,77077913371520365246292130),(891,51177630760659505729110241412768743430),(892,8154384229017440518280),(893,14352044320389790793794),(894,93696437024583479422476329),(895,3318037),(896,9445872500153832145056),(897,3547423),(898,1747420847360221188),(899,3252517),(901,11437512807084491972649),(902,8892344073304956895284),(903,1153045213558153375),(904,900800198816596055),(905,3547433),(907,14942340130748496445506),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(913,14765162629),(914,3121461),(915,9445881521099398504638),(916,14093884498193834369086),(918,3137847),(919,140203907670182),(920,115466288296759797763022903),(921,3547447),(922,9445881521098123124919),(923,940888837274727844113514463297),(924,756685010740740136),(928,118208774717480),(929,3547457),(930,900800198816596040),(932,8560194572693655421060),(933,1134987379439861884),(934,1144034165945630846),(935,1143994578694602878),(938,3383639),(939,16846127252),(940,1711437685778645084),(941,8302034753246813479069),(942,119860861976724),(944,963850593599782998),(945,8892344068355207651380),(948,3514721),(949,819735405523927094),(951,1035908187637710950),(952,3383655),(953,89464680079549715785760804),(955,9408924951217087725728),(956,968354193227153462),(958,139103322169477),(959,1008886589873487968),(960,77380661308245834894655648),(961,8855446083207178076304),(962,126457259802711),(963,3481969),(964,1148555905367113890),(965,141302345015429),(966,633898145016045481903590367394),(967,810728206269186100),(968,9445881489758954471581),(971,70126220951342273326080198),(972,139103322128532),(976,74357498236005667501949096),(977,14352044306644888551455),(979,132506252288136),(980,1085494518890438791),(983,1040455223410835663),(984,8892267485169968095374),(987,13577375657532561612848),(989,123705862881296),(990,711654512695975969),(991,92919471177861),(992,114855184725738376880095292),(995,121509860581509),(996,15101214877),(997,35667591791666760671166496),(1001,9445872508950931947689),(1004,9408852910118408716340),(1006,77379812613877415105822880),(1007,1153054010859167904),(1012,314474553264218049226603929629),(1013,1134992872366907445),(1018,1080973873812152372),(1022,1044962120432017574),(1023,1153054009516957872),(1028,13154820243),(1029,711649014467035166),(1034,77077322904563873509294228),(1038,9445818464106874249392),(1040,35667148894162008299274269),(1042,38387674885799676314124319),(1043,419247152002633912475140212974033521770502),(1044,35062685984358542472372253),(1046,963883583378350263),(1047,3651220003732326915047670390587409),(1048,1085491218744410245),(1049,12080390196),(1051,139101711269940),(1053,126457260343401),(1055,1148557008704381135),(1057,16980017204),(1058,70126184003803228830482565),(1059,76473118397796776538341508),(1060,15385147558008279416877),(1062,9408924972110023606472),(1064,139652406214782),(1065,9298240004619035574473),(1070,108314177585284),(1075,445705566861856298027952013343),(1082,11437512786193771020319),(1088,9445746390018014355616),(1093,9298240004067467796585),(1094,9445881505704490705103),(1099,14093884496544365289527),(1100,9298240004618700030148),(1110,945870834203263028),(1111,869298644079460514),(1116,1040449175090028713),(1118,1950123513998663730),(1119,117661167419444),(1120,4686035992508094652447),(1121,1148557009039925468),(1122,76171218831155811610493076),(1123,572025879132864572),(1124,9445818464106941522125),(1125,72846082535909922618753184),(1126,936859236700815495),(1127,950370033166598281),(1128,1153061709319733421),(1129,140204713017569),(1130,11437553330685045284895),(1135,1148557009375387855),(1142,77380144655277889642840224),(1148,14093983877),(1152,1139516821281816738),(1156,905322490141638708),(1157,77378373754332164943773841),(1159,74357719601440902302277839),(1161,1085473625552068770),(1165,11806208974138932191261),(1166,130857387352233),(1167,14093884498194169839678),(1168,14093884498192089145375),(1169,9408852908468268966048),(1170,108313439240333),(1171,8301980702354099962018),(1172,1148536116574019782),(1173,886458764233252442975060287526),(1175,14093884498192760234015),(1176,3416445),(1177,9408924972108614082722),(1178,77077323035171011414982708),(1179,1153060609606951132),(1180,1013431426019131444),(1181,1085491219013312672),(1182,120960708673669),(1183,1711506404651393084),(1184,9408924972110560370878),(1185,1396180759832092725),(1187,3383679),(1188,3137917),(1189,314474553190408551085338230815),(1190,8859074590),(1191,99516540919941),(1192,115462211281029),(1194,14765670581),(1195,3121473),(1197,106113677393950),(1200,13577312605488175251504),(1202,123708011348104),(1204,1049444271125954600),(1205,1139543212044132548),(1206,1062973770363863209),(1207,74357498236005668642955430),(1209,123709152665801),(1211,14093884498192558989367),(1212,8560329696077853819015),(1213,2629943),(1214,9999646748),(1215,135802303979668),(1216,869296994543542434),(1217,120960038019220),(1218,9445818456959310438560),(1222,1153060609002799292),(1224,131951395471412),(1225,262470492037476332793191841836),(1226,12617949331),(1229,14362935393),(1230,14765711508),(1232,16979828883),(1233,9408924951217222000800),(1234,3416373),(1236,287221736372624968617094840352),(1237,810736450055700532),(1238,963858837386477632),(1239,88521222914112),(1240,92919471177873),(1242,3449209),(1243,3088705),(1245,292188912289551139880153907217),(1246,1396185707835744309),(1247,9445872500154973159629),(1248,140204712927420),(1249,1153045214430617760),(1250,1144045712428294318),(1252,9445818439365110866080),(1253,14429487134),(1255,1085478024068276390),(1256,1040445326731427912),(1257,3121529),(1258,114852565098911131708596253),(1259,112713432014996),(1260,14094508180),(1263,589329584920792349826102902918),(1264,3121463),(1265,127558517137613),(1266,111225344864159680946511889),(1267,11437553318590417354790),(1268,314474553190408538990576066592),(1269,33853944816841031409844268),(1273,2271904730338006202848682145497134),(1274,1013431976714641553),(1275,9445881522749001547998),(1276,7416460411876467294344),(1277,14020592970635370512500),(1278,77380661434355418943291554),(1280,11363716799950899028004),(1281,100617461989524),(1283,1139538264241840329),(1288,14020097521899197399100),(1289,11363937525265001259058),(1290,1013429776953188487),(1291,8560239617486827618436),(1292,9408965512753745240223),(1293,1724914395572043808),(1295,9445818464106941382829),(1296,1396163717401862197),(1297,11437373174605322436639),(1298,37783433354935644281241632),(1299,1108007568822427783),(1301,277331515939624790701357154348),(1302,138549136490620),(1306,210564396515432),(1307,900799097895395409),(1310,633902378470275652120437309614),(1311,14093623317),(1312,127558516768901),(1313,77078245444448234050519202),(1314,14765670601),(1315,9408947493956987871391),(1316,93696104744499372399837215),(1319,110512261300372),(1321,7084252354570109820981),(1322,549711270910478344857154977934),(1323,76169411045732989051043988),(1324,77077323039681759478710324),(1325,100617394618420),(1327,14430011540),(1328,14093884498192089227295),(1329,9445818464106941358256),(1331,14093884496544566927454),(1333,1040455223679312073),(1334,981897982156128310),(1335,9408965501208202059959),(1336,1135026966690889852),(1339,314470321470415540720478142508),(1341,117659959279749),(1342,99517749002373),(1343,2576128491667288936085707345477676),(1346,11806425149670295044137),(1348,9445818456959444705440),(1349,9445818456958974943392),(1350,74357424264358147099336872),(1351,110511657296005),(1352,1035947774888738918),(1353,37783433399999681524367420),(1354,8523332621290513662121),(1356,126457259827241),(1357,35667591791666760805482528),(1360,1139548160853287132),(1361,14094467253),(1365,14430011573),(1366,77380661420849018577494191),(1367,14765596853),(1368,1153027618216861757),(1372,42540468498609103542788855944636022918),(1373,314474553190408551085539557407),(1374,9298023808193663434908),(1375,936859236566106217),(1376,1108016912255041711),(1377,12148162693),(1379,1157565304919687264),(1380,9445818456959444590737),(1381,1085491218744901801),(1382,1085475274483900564),(1383,1135011022027219100),(1384,981897982156111924),(1385,9445881518900173586611),(1390,14093884498194169970750),(1391,9297978754048064987190),(1393,9298059818841827450941),(1394,127556839325829),(1395,123709488013469),(1396,131954817966121),(1398,92368977051688),(1399,1085491218744918185),(1400,77380661380311127124476073),(1401,8855473082259450224692),(1403,8560194574342520111236),(1404,815249400431542405),(1405,810733703222796349),(1406,9445818456959444811983),(1408,77380661164111952570761376),(1409,13909353997715502661680),(1410,633902378027486212865582768290),(1411,8486322024707429556361),(1414,10921224683490514436137),(1415,981897982156013608),(1416,1693422187287814185),(1417,1396163717401862163),(1419,1153045214430617793),(1420,12148162724),(1421,7674777890300112208007),(1422,14093884498193834369118),(1423,1148536116574019785),(1425,981897982156210240),(1426,11437512780695877263367),(1428,886403455877045606638934573126),(1429,9408978994411810865312),(1430,1657386792460812368),(1431,1711436585663029340),(1432,14020088509750529499195),(1435,1148557009039663292),(1440,1044931882184417416),(1442,9445818460256972906672),(1443,1720444884563615838),(1446,9408924972110828986569),(1449,11806488233050628382752),(1451,11806479192865621934111),(1452,6198808639032118452264),(1453,123705863176220),(1454,572025879132880958),(1455,9298167939327006572692),(1457,277332120402588641210264829996),(1458,8265145769249180598430),(1460,981902380337037398),(1461,936861435925414024),(1462,945868635180155013),(1463,8560253110688288522312),(1465,77380661420849020725223623),(1466,1139537163991171100),(1467,981897982155915292),(1469,1080983771162443888),(1470,35665710034617308832743456),(1471,17047535735),(1475,14093884498194169970782),(1478,11437512807084491948039),(1480,140202431144134),(1481,14020088513050138124341),(1483,9445746397715132653728),(1484,77380587593326033643094178),(1485,139103322013844),(1486,11806488200064943783967),(1487,8818588628804915822793),(1488,14765162643),(1489,77380144857960215047700649),(1492,869299743725289634),(1494,8744747577974843482260),(1495,7342560826347343609896),(1496,111225344855152483302244369),(1501,10738630791),(1502,42540184495352216030265569345459986601),(1504,1085495068713197741),(1505,131954818482281),(1506,12282404997),(1508,132506990731428),(1509,14093884498192559169598),(1510,14765596820),(1511,14765596805),(1512,74357424264358147099312296),(1513,14765711556),(1514,1153060608667295932),(1515,77380144848956865694474416),(1516,9445818456959444656288),(1519,1126035162276708530),(1520,14765670533),(1521,111225344864159681416273961),(1522,887312492832915590),(1523,990906280721301637),(1524,8302039248048468779060),(1527,9445818456959444811977),(1528,990907379897245829),(1529,120959769223301),(1530,11806488200064943972400),(1531,100617462030484),(1532,103366241099924),(1533,9408884439714182586569),(1534,9445881521099398504670),(1535,14430052500),(1536,1153060607928950977),(1537,1013431976714305617),(1539,945882908765622199109221318703),(1540,628947897750361596845895303334),(1541,9445881514501254799550),(1542,9445881516150522241214),(1545,623994323909180582197724250245),(1548,123708011249797),(1550,77380661380308926490812592),(1553,1108007568553951367),(1556,11363757332347545362452),(1557,940927524376686025993053708338),(1561,93091568047714663261249556),(1562,16980263069),(1563,16980304029),(1565,132506252288133),(1566,8302025738900263403679),(1568,8560329692229227577479),(1569,1646739),(1570,13490364563),(1573,1153061706366836926),(1575,132505581248713),(1576,1148541614803255489),(1577,127557309112518),(1579,8892375602350102446216),(1580,8228180212511533465736),(1581,314474553264303628067703414878),(1582,11806479219254303899693),(1584,8892393620046341374120),(1585,1135000024628928636),(1586,98966717890612),(1587,131956832010345),(1589,70126184003803232857030790),(1592,123705729646728),(1593,12617949344),(1594,1153045212618539184),(1595,9076870068535266394247),(1596,99517749076101),(1597,309520677413136735485586300957),(1598,77077839584549018143350918),(1599,963883583378350217),(1600,4353954076130995003445),(1603,9445818456958035108000),(1605,8892344050210917433480),(1606,1153054010859307153),(1607,139103322169492),(1608,14094508189),(1610,139103322169525),(1611,116010624778388),(1612,1076477972109123721),(1616,14430052445),(1617,35667591791657413547163656),(1618,10738622600),(1619,11437373174605322559519),(1620,109963444781128),(1622,10738532485),(1625,10920936392637465042952),(1626,105563787657280),(1627,123708548587653),(1630,419247152002633912475140212972383449022470),(1632,851279296895164548),(1636,9408852910117267865652),(1637,1080962877890568244),(1638,1080990365681262694),(1640,981897982156275784),(1641,131952670482535),(1644,7084410015749225414812),(1649,1080990366486569012),(1651,9445746397716005101769),(1656,1139532215585407016),(1657,9445881522746383933623),(1659,127558517227653),(1661,15503794340),(1663,13577312602188096577573),(1664,127558852354181),(1665,990907378822610996),(1666,1044958822098149512),(1668,14765555859),(1670,14631420101),(1672,14161658053),(1676,122406174444905658178387972),(1677,123155302629472),(1679,1950128462002315317),(1681,65894242622850078675615876),(1683,139104395993248),(1684,14765744276),(1689,9445818439365111021737),(1691,1144019320927789214),(1692,15034024023),(1695,77380661420846272550281435),(1696,139651399532631),(1698,9445881516149314166943),(1700,9445818456958437687455),(1703,4219253766397522424581977686638737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2534202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f427d86110489 0x2d341e48835092e 0x5d442085d90d36 0x27604e884b0302) (w 0x4c04e85ed1071 0x2761a48017001a 0xb645fe82350f11 0x17b624a88788303)) (q (w 0xbb41b5820d0d15 0xdac4ab8a10841b 0x3332341c32b05de 0x1b14679468599a6) (w 0x1b663648d448d37 0x19f2375c5851a01 0x1a4c05d467d8d96 0x143e06f850e8d27))) (q (q (w 0x339a08ac4f50229 0x16441c647158982 0x336066861c871b 0x8ea1ffc67f07fd) (w 0x141c446423b88e6 0x18763678b9888e7 0x23a38dc65d1649 0x16642d8408f8cc6)) (q (w 0x17ee32485fa8b63 0x2d8a1e4c3c90f2d 0x194415547218b36 0xc0636983008557) (w 0x194a218c3fd0861 0x196c5c646538c92 0xce01b80328cb7 0x12201bc64b0b9d)))) (q (q (q (w 0x195c28e40498cb2 0x238c2bb89048a3b 0x223c2bb88948b9f 0x21ac2be89148cb3) (w 0x1d4603989f88e7b 0x1ba3afc5711209 0x1ba051c0a3175a 0x1d7c48a406f924a)) (q (w 0x1b4c0b58bd88ebf 0x7ee2cc81fa8ef7 0x34fa1d2c3a5093d 0x26123cbc6c70cfe) (w 0x1f560b5877b0936 0x159241ec93305b1 0x197c31b87890466 0x2a442bb8cd08467))) (q (q (w 0x1fb42bb87f28f13 0x2236007813c9097 0x228e471857f10d5 0x2496447801110ed) (w 0x15fc42b801110a9 0x83c5004925924a 0x1bcc32282f30386 0x24b63ca89310f3e)) (q (w 0x1d640e182f7096d 0x25160fa8abc85ef 0x254e32685790f95 0x742358c6b11739) (w 0x3743bf42298452 0x160c4b7495781a6 0x308a4acc6650a76 0x33424aec66109f6))))) (q (q (q (q (w 0x2f524afc4b90982 0x112c36b49638d9a 0x2e824b3c9c30a5e 0x7447440b98172) (w 0x132c25e878892df 0x1b3c307842b0fa6 0x9d42b785b30202 0x21aa080cc671076)) (q (w 0x2ac415046cf803a 0xf423c4c285057a 0x5a44d843d189ee 0x25c631e854689ef) (w 0x2fca4bac88118ad 0xa3c57c4987898a 0x1ccc3b8892a9313 0x2912495c79f0f26))) (q (q (w 0x318a4c5c46f0972 0x16dc04e498f8ad6 0x9d43648af1160a 0xc660348318932f) (w 0x26240ebc0d103ad 0x19044a84989913a 0x2f448d495198f2 0x1d7a05ec29b0c3e)) (q (w 0x28b440c80bd071a 0x7c4459898912a2 0x2f63fc88c50762 0x2f40d7898f12c9) (w 0x7c624988fc817b 0x1d7e47c864114f9 0x75c44e4951945a 0x85c5dd874a83af)))) (q (q (q (w 0xb842ce4989988a 0x2762170c6471402 0x29c43a5846f006a 0xf9c1f18447078e) (w 0xe9c67d8c430632 0x21ac2bc8905074a 0xd62b7873d1146 0x14ec67d83a707c1)) (q (w 0x374069874a8633 0x11bc25c8954874b 0x1cf6063841287c3 0x31c24283a70761) (w 0x9ea451c10911e2 0x14f430a4235846a 0xd8424082350c26 0x177c646862f0126))) (q (q (w 0x24e22586c709fa 0xdc207ec0fd0749 0x24c48a82590556 0x29c406382b70652) (w 0xd443583e10e7a 0x2ae2049c1271166 0x295c58c86910f16 0xa3c47881d701b6)) (q (w 0x4ec049889d01be 0x22cc01a87f9109e 0x228c26280c70546 0x2544638409391fa) (w 0x8d647e80c702aa 0x5ac36584170f01 0x31c42784fd0126 0x23f41f0873d14e2)))))) (q (q (q (q (q (w 0x1482049c2351032 0x3d44c4875f074a 0x3f4478427b818e 0x1f5c19882c90c3e) (w 0x9ec0b581691166 0x21ac01a80931232 0x206447e80c70536 0x231448a4035846a)) (q (w 0x1cfc4a389b50e62 0x22cc4828b9d0e76 0x19845b989288127 0x25140c580931232) (w 0x1ebc427816b0a56 0x1fe427b87d70272 0x23c427c80df113a 0x3d2049c2dd017a))) (q (q (w 0x3745f28093131e 0x2f44788aab08da 0x131411a8819006a 0xf8439e8a711146) (w 0xe9201ac0c711fa 0x23c2049caab0766 0xd404980bd8926 0x23e40158c96806b)) (q (w 0x16041754093818e 0x19ac4db82c881fb 0x1ae209cc3290ca2 0x44474418b8706) (w 0x1a402f89088023 0x30407a423590ee 0x33ec586856484f7 0x178a164c5830a76)))) (q (q (q (w 0x1b02175c54f07aa 0xd8636387df1992 0xe9643d84fb0bd9 0x215443e825712a5) (w 0xe8c1f38acb0b0e 0xe943228877046a 0x1a3c568888515f6 0x13ec29184f509fa)) (q (w 0x1f144d58161026e 0x6021d2c87b02d2 0x1e5c317870d143e 0x60636388230bb2) (w 0xbac11ac2350f4d 0x15bc0c0887d0bc6 0x21c44d589348303 0x8c41b542eb90f6))) (q (q (w 0x110c3a187870bfe 0x2c44417879f0f36 0x92c1ac875310aa 0x19c42d586730df6) (w 0x21cc43f868d0992 0x1b7c43c864f0c8a 0x12540ec823190ee 0x12bc03089390836)) (q (w 0x21e4327810d0c8a 0x1b0436388830dbe 0x9742d0424b90f6 0x14b409b845d0f8a) (w 0x1da1b5c64f0d82 0x27d43e2407784ba 0x19ac3cf874300ee 0x105e43b864f0c8a))))) (q (q (q (q (w 0x6862e481a10aa9 0x2f421d7c3af0909 0x1ac1f344439582 0xd6442a445d8756) (w 0x1b4c0ad898489ef 0x24942d38d048a47 0x2d743e2856f0afe 0x71c275833107ae)) (q (w 0xf5c06b880287af 0x210c4428887056e 0x296c65b86a087af 0x1b7c43c83d710e2) (w 0x12bc46343d790f6 0xf5e41983d68a5b 0x215429ec6eb14b5 0x1b2c1ff43d787ae))) (q (q (w 0x1b1c4648ad08b43 0x22622d3c5d90f2e 0xe9c12a8545082a 0x20cc43d44158d1e) (w 0x2fec20a85a70bc7 0x14ec29e83d70b06 0xf5e36f88790d42 0xdaa20ac14f0d81)) (q (w 0x2bec24a88770a5a 0x22143228879082a 0x299a1b5c6df0d1e 0x19341b584d3146a) (w 0x2214337864510fa 0x1a3c36b8ce31106 0xdae1b286a90dbe 0xdac40183310585)))) (q (q (q (w 0x21e4671883310f6 0xb0e36f868f110a 0x116c335857909ed 0x21f4326849510ee) (w 0x2214322887907ae 0x1cda1b5c6df0d1e 0x1b7c45f44f7895e 0x84c27b852e8a7b)) (q (w 0x19145e584d302aa 0x1a3c4428a611006 0x291227bc6df10f2 0x191457d8a11095e) (w 0x169e36f868f110a 0x53c10989730de1 0x200c29e845b0b4e 0x1e4c498894714c2))) (q (q (w 0x221443c836b0f2a 0xf5c16186df0d1e 0x14ba0a7c83310f6 0x8d443b42c38ec6) (w 0x1d0c03b87c4846b 0x8c412587ad02d2 0x106c118c7e315f6 0x144c2578939098a)) (q (w 0x106c27e823086d7 0x340c2578939098a 0xf5c4418ce3115a 0x178c289814f110e) (w 0x21dc36f868f110a 0x1b7c43c8495046a 0xdac443414f8bc6 0x18457d851f1576))))))) (q (q (q (q (q (q (w 0x2f3c4c380f5095e 0x35c52d8803018a 0x208c24a8877119e 0x2214322887908e2) (w 0x220c0a7846d0d1e 0x1e9a118c3d719c6 0x8c42388823119e 0x11b443c86a1029e)) (q (w 0x155a0a7c5e3029e 0x1b7c2f6406b80d6 0x21c465b8a5a8463 0x14f4419887b029e) (w 0x8d619386e4829f 0x272218cc5830631 0xd842f1436b8d92 0x1a3c46f84c686c3))) (q (q (w 0x200c0c08867110a 0xd840aa83a502c2 0x178c289814f10de 0x221457d86b08303) (w 0x1b7c43c868f09d6 0x4dc0aa81611006 0x221c0a785e310de 0xb0a1d2c8710302)) (q (w 0x251c43c891f09a6 0xdb4257873b0dbe 0xcac2f1865113d2 0x604443814f10de) (w 0x14ba161cafb0c8a 0x21c2f189390262 0x200c3e284610f62 0x178c161813b028a)))) (q (q (q (w 0x1b3437441318fc6 0x5da161c5e30d1e 0x1ee424587330c56 0x134c37889770626) (w 0x2bbc10989d7076a 0x53c437865108b6 0x21e44be8181110e 0x4c408685e30dbe)) (q (w 0x21e435082c3110a 0x4c643883a50dbe 0x310c61d87a90f1d 0x12542bc887710fa) (w 0x53c43786510cd6 0x84e32288550bc6 0xcac2f1845b09ed 0x251c45f814f10de))) (q (q (w 0x84c3ca87931262 0x1b7c43c868f110a 0x21c40c088870262 0x6060d282b88263) (w 0x21dc4da8c870425 0x1bc449084950f6a 0x21bc36f893b10f2 0x221436986c1029e)) (q (w 0x26ac1b088870586 0x178c289813106ca 0x91458b8a588263 0x178a109c5e30d96) (w 0x18469442b99992 0x2b4422286a08587 0x21e424284090586 0x200a161c0610bc6))))) (q (q (q (q (w 0x111406a87f510ce 0x4c42f1814f10de 0x2a432f8bde8627 0x129c23784ad10fa) (w 0x21c41898ad10cfe 0x220c0a782130572 0x18434788850262 0x31405b878f0182)) (q (w 0x114435040a98586 0x2a62f188790152 0x248a0b1c4c502c5 0x1b2c0b686c10fb2) (w 0x63c433416d8bc6 0x22142f1814f10de 0x19d466542138d1e 0x200c1d182130ade))) (q (q (w 0x22fc09885010572 0x178c054816d10e2 0x332c0388d048427 0x1c609885e30ade) (w 0x105c40181590495 0x1f8c57d807110ce 0x22fc1ea821302c6 0x53c437816d10e2)) (q (w 0x22142f188790a26 0x2a409888830d1e 0xca409f89ba80e3 0x14043ad413f8ca2) (w 0x1f8c262813f1006 0x19ac3cf874300ee 0x178c0a7886f0ca2 0x220c34788850c8a)))) (q (q (q (w 0x1c43e280a90262 0x1304684878e80e3 0x222c1d384ab08ba 0x15bc66587f519c6) (w 0x2a42f1868f0262 0x21c40548c5082db 0x2a62f1816d00e2 0x2a449c84fd05d5)) (q (w 0x178c289816d00e2 0x2212038c6df110e 0x2a5418c40a99086 0x4c42f184510746) (w 0x1a840b6c0a90d0e 0x248440185e317d2 0x53c4378793128e 0x1c405486df10f2))) (q (q (w 0x10dc045856c8427 0x120403089390c66 0x3143df83b3090a 0x56c2e28c6501aa) (w 0x1e4c4a389211006 0x21bc328866b0426 0x2a43228071029e 0x14ec2f186df10f2)) (q (w 0x5b4445406190e2 0x4c403087f50117 0x22a030c0a90d0e 0x4c43fa80a90d0e) (w 0x139c2d682f68117 0x1b7c43c8a7f0caa 0x24c44a38b8702db 0x1e543c983350676)))))) (q (q (q (q (q (w 0x22c33586030802 0x1944439887f00c2 0x178c289814f10de 0x19bc32281311106) (w 0x5b2030c0710152 0x178c289887310fe 0xcec19a866f0802 0x2e1c3ca89310c06)) (q (w 0x338c3358793128e 0x4c457988830c8a 0x53c437865100e2 0x186054806102db) (w 0x4c45798ce30c05 0x21bc030832b0152 0x200a109c071029e 0xdc4908afb082a))) (q (q (w 0x1d0c498894710f2 0x1e543c986df09a6 0x22c3358b5d0f3e 0xd9419586d70426) (w 0x2a4343864500c2 0x178c0a7886f0ca2 0x4c444180710d52 0x24e45e7890880c3)) (q (w 0x125443b83bf078e 0x1842f186df10f2 0x20dc0b6888480c3 0x186030823110ee) (w 0x16e2038c9d91335 0x1934008408b8ebe 0x109c5b4401189b6 0x16444b683e3081a)))) (q (q (q (w 0x8a2054c3a706b2 0x4c60cf87330e26 0x1820a7c4fd1511 0xbd4254416d8eee) (w 0x176429d80fc8427 0xa5454640fd8cbe 0x13d41224229871e 0x182125c4b90463)) (q (w 0x161c41e4295915e 0x116c5de42b988b6 0xbae18380608587 0xbde27a84fd16d1) (w 0x14d425c844b16d1 0x1832183c7df0a62 0x112c4e1843313f6 0xcd61ae8b648627))) (q (q (w 0x5fe11d817f0029 0x8ee29d85811781 0xd8632f867f0d71 0x3ea1d2c6cd137d) (w 0x1bfc0598b13064e 0x8c0c487090e0e 0x3ee00e88d68167 0x22241e3c0df114d)) (q (w 0x15ec33586510c9e 0xf1e24a83c687af 0x24f21d7c4c1075d 0x3141d78b230972) (w 0xfe2204c46d0f5e 0x20ac591817f01a6 0x2dc06e83ec82ff 0x1ebc204817f0826))))) (q (q (q (q (w 0x5fe236882b0cca 0x102606e80d30279 0x105624a88a70be6 0x1ca419e80d9100d) (w 0xa8c03044179156 0x12bc29585430d6a 0x3d44d78b5b127a 0x24ac0d2885900ce)) (q (w 0x77459183b5085e 0x22d433084fb0ab6 0xf5c3c98947082e 0x1df41d788b30c8a) (w 0x22ac20a8009018a 0xf1c444865102fe 0x1254453857b1142 0x5fe1ea84971152))) (q (q (w 0x4f2151c28f1631 0x2e5c5bd43c7819e 0x59435543d781c2 0x105e18b8bfe882b) (w 0xf1420b443781ba 0x10dc24988ee882f 0x8b40d5445d91c2 0xa143288943057e)) (q (w 0x8b621b88ee8357 0x30f41ec825116f5 0x304262818f13ae 0x1a3466981d884a3) (w 0x158c2578903149e 0x2ec61e80d5077e 0x17c55f42bf82d6 0x121405683170a72)))) (q (q (q (w 0x2dec22884c10746 0x1fdc17a898b057e 0x19bc460881704a2 0x5ac3238651122e) (w 0x912128c01d122a 0x129407083d70972 0x105c4778251158e 0x2452070c8fb02d6)) (q (w 0x12941eb42459182 0x912128c8fb158e 0x270c47788170986 0x1a12122c41f0e1e) (w 0x1eac4da866b0632 0xbd418b868d149e 0x12bc26287f701aa 0x5ac323829b187a))) (q (q (w 0x230411642bf922a 0x245433782bf102e 0x5ac32882450da2 0x121402f8316845b) (w 0x114426083a307be 0x94448b822d16f6 0x23ec0b580e11316 0x260a070c8e108ba)) (q (w 0x2eec09e422d8982 0x85c4c88c45048b 0x2384070806102d6 0xafe24988fa84a3) (w 0x2ffa128c8ef04a2 0x238407082511322 0x124c06f88ee81c3 0x94647d80e11136)))))))) (q (q (q (q (q (q (q (w 0x36c65b80d10279 0x2384070889b04a2 0x9d42c9806a81c3 0xc741688bd080d7) (w 0x1e3437142d1959e 0x7660ec81c2862f 0x161c221828f05a1 0x5cc1bf8bd70c26)) (q (w 0x117a1ebc45b0da6 0x18521ecc5870786 0x101622d84050be2 0x17c44e284f903b9) (w 0xdd4111861303bb 0x116c3698ba90696 0xdfc1ad44178cd2 0x7d40ee435b84ca))) (q (q (w 0x19a422d861307ae 0x105c1ad86d3071e 0x77623586690da6 0x29bc317863b0885) (w 0x7d6334834f09f6 0x66441880291405 0xc5c0ee822305a2 0x34235866902e6)) (q (w 0x1ac22d83d903ea 0x163420241dd8da6 0x7741a2834b1226 0x1ac00686d303ea) (w 0x762035c45b07b2 0x23a20eec64705ea 0xbfa0fac64f0c9a 0x1bd41e9426f84de)))) (q (q (q (w 0x13042918be70a22 0x1b4c1f583ef0e2a 0x1ac004800d08b6 0xa42c38c5685a3) (w 0x12e45f3848507a6 0xea4004845b001e 0xa661df829885ff 0xa64004811d0ef5)) (q (w 0x116c10883a905fe 0x1ae070806b05a2 0xe6c161816b0451 0xff400a80190572) (w 0x198c1a783ff181a 0x35c288411d8da6 0x2e7a108c11d0ef6 0x9d42c98ba3168a))) (q (q (w 0x1a3416e838a8533 0x19ac18f87951262 0xae6337864516ba 0x75a161c56f18a5) (w 0x134c21682c30572 0x5ac4c28535095e 0x1b4c0b982b70072 0x84414c864f08b6)) (q (w 0x262c08e845b0da6 0xe603580e10a1e 0x38c29f839d07b9 0x38e22d858d01d6) (w 0xff430884f317dd 0x19a4071846d0682 0x1ac07086d30072 0x1ae2c386808073))))) (q (q (q (q (w 0x1b4c01c816b0949 0x5ac3ef403981c2 0x3342071c0e10da6 0x3ae36983ff181a) (w 0x1c0c250807d0f99 0x252c3dc84af096a 0x203447284eb123e 0x2ea41a6834f0412)) (q (w 0x191446e88b7063e 0x1fb4327817311c6 0x20d447682dd08d6 0x2f84654411d8da6) (w 0x1b4c58b8cd108de 0x15bc0bc883a83af 0x26d4219842d0cd6 0x1a3422587ab0a6a))) (q (q (w 0x19bc0eb84af12be 0x47407589c911ca 0x38c0b588ed05ba 0x38436988d70c9e) (w 0xe44718645106a 0x108466840e382e6 0x1b4c0b58a8b0fbe 0x38e01c80e101c6)) (q (w 0xa72075c0f9011d 0xa41f940f9841e 0x5e600e88e6823b 0x620ebc3cd0f41) (w 0x189c5c9420f88ea 0xa6627a83608423 0xa8215cc2ed0e3d 0x10cc2b342118422)))) (q (q (q (w 0x42e085811e8587 0x343208fc45b12e9 0xba461442d189e6 0x27cc0f78a2a85db) (w 0xbfe1df831883df 0x76a1a0c5e51815 0x10940f741db850a 0x25dc3568499080e)) (q (w 0x1ee4508893f1726 0x195c33781db0f5a 0x192417482b70142 0x25e237809683df) (w 0x25e20f7c32b03dd 0x253c1e340438086 0x7ba0a8c15101aa 0x133c3f741ef8d0e))) (q (q (w 0x111450a85d4868b 0x3c691434b88a2 0x21645ac886a869b 0x229c17787ee86b7) (w 0x6400a888c86c3 0xf1e3968896877f 0xefa1a6c0150699 0x83a1e6c4bd0996)) (q (w 0xf1c4de420f852e 0x11441df42978cde 0xf5e1948694878f 0xd2a05cc4c50171) (w 0x262c52283e708e2 0x6943b943d9874e 0x8d6190823487fb 0x2bb41e2805f07c5)))))) (q (q (q (q (q (w 0x124c43083a717fe 0x133c5f944058ade 0x107e3428602882f 0x2c3a182c30500c1) (w 0x17f41e8893b1a92 0x182219c3651002 0x10bc4fb443798e6 0x110e33085071252)) (q (w 0x8fc23e85031a19 0x1984236844319e2 0x207c362801d10c2 0x102c1e288cc847f) (w 0x11b45af847d15da 0x2c3c24b885f0746 0x21b408685130a06 0x11765768bfe8887))) (q (q (w 0x11b46118aed14bd 0x125c42f445f8cc2 0x308c06987390752 0x117e22f866108da) (w 0x110e436823f0886 0x141c6118aed16bd 0x1984236844307ea 0x21b411f810d0a26)) (q (w 0x18cc0c580f4847f 0x276462288cf0596 0x19fc5af4443874e 0x124c43044758c72) (w 0x275a11fc23f0943 0x125c42f84a78182 0x117c2838503161e 0x1284436823f0fc2)))) (q (q (q (w 0x117e31c8480847f 0x14d429b84fd0ba5 0x8fc43186cb0953 0x174c11844ab90da) (w 0x21b42288445161e 0x14c2228c23f10c6 0x11ce27d84730ba6 0x217c239849510c1)) (q (w 0x218c36584ab08a2 0x218c0b5886d047e 0x13d4298423f847e 0x12a422585d3161e) (w 0xc4c28844518fbe 0x15bc0b5877b0faa 0xcf43d98b5d1262 0x10cc09384eb1242))) (q (q (w 0x218436786450cde 0x215c369823f0d52 0xe62f983d50072 0xe423685d31489) (w 0x128201cc039189e 0xc4e01c8863189e 0x2004219c0d90941 0xe9c284837888e7)) (q (w 0x2d743d9856f1262 0x37c42b833d125e 0x40c678886b0bee 0x49c18986a91942) (w 0x8fc01c886309be 0x11cc01c88630942 0x1a1201cc03910c6 0xcf45ae856f10a6))))) (q (q (q (q (w 0xc4e3438039047e 0x215c24980df10c1 0x275c11f84df0626 0x2ffa189c4730182) (w 0x215c19e87e9054e 0x200426f84a101be 0x192c18987e10866 0x32dc1b44313847e)) (q (w 0x107a1b4c31310c6 0x21a411f88650b8e 0x2c3c0208b6a86f3 0xde453587af142a) (w 0x39c1e28801067a 0xc4c4318039047e 0x1174236836910ae 0x2bb42e98bcc81cf))) (q (q (w 0x21921e2c31310c6 0x30f4257854305fe 0x216c03088c11002 0x8fc343803910d2) (w 0xda442b831310c6 0x1ce201cc0e710c2 0x30f217fc217188a 0x23043f08801098a)) (q (w 0xf1417f80610072 0x21841b48857047e 0xc4c431816b01ce 0x11141e0816e8073) (w 0xe402f831310c6 0xbfe2b783d882df 0x20021e2c0ad0425 0x1e4c4a3892101aa)))) (q (q (q (w 0x5bc2e982ff0cd6 0x192c40f803900be 0xc4c4318645047e 0x39c430836910ae) (w 0x1b3c22e88608073 0x1b3c43080dd0072 0xe9c12a40398072 0x2db404f873881cf)) (q (w 0x1be20b7c46d081e 0xe8c0b7847d0082 0x9562368b1f161e 0x5bc0148c59161d) (w 0x297c04f80dd0e72 0x2ffa014c46d091e 0x123c24d802908f6 0x1ce2014c10308da))) (q (q (w 0x34c06e827d00ca 0x12f443181cd0f86 0x215c15581030986 0x171c20f886b0d0a) (w 0x17cc332886d10ca 0x21640148669003e 0x2e4412a401f8072 0x1014335401f803e)) (q (w 0x33c4431886b0c8a 0x7c43440298ba6 0x40c01483bd189e 0x310c5d783fa803f) (w 0x15bc3428c571876 0x124c32288630cd6 0xe9c00f88610d9e 0x3254430401f8cae))))))) (q (q (q (q (q (q (w 0x1254435806110c6 0x19ac3228647092e 0x195c00f885f1076 0x75c576847e803f) (w 0x19ac2b7853b0053 0x11b44aa80610c8e 0x174c01440398cca 0x20ec33287af0a76)) (q (w 0x22f2014c46d0ade 0x184032c79f050a 0x20044aa8039067a 0xadc3d780d90ba6) (w 0x20a201cc65108da 0x21ac322885906b6 0x1b4c545409f8fc2 0x8fc0b5833d06f2))) (q (q (w 0x20020b7c86b013e 0x13140b781cd81b2 0x1e6415b8029133a 0x174c23f416f88da) (w 0x11b4576816f82de 0x5be236816e83af 0xa844d28795003d 0x25743f0886d05ea)) (q (w 0x2bb40608649050a 0x11b40b780ad054e 0x5be5738060803f 0x1bb212ac4570749) (w 0xeb4242427d8c92 0xbfe06082a7899a 0xa92149c29300c1 0xeba189cb1d1292)))) (q (q (q (w 0x8bc0c7435b818a 0x18417a87ef098a 0x24c434682dd18e6 0x314322866b0f2a) (w 0xda60608266845f 0x182187c30f00c1 0xac403040bf817e 0xabe15780608563)) (q (w 0x18217cc2f900c1 0x31c03043038606 0xace1598060818f 0x18215ac2b500c1) (w 0x30c03040b5816a 0xa3e14780608187 0x18218ec29b0639 0xa4403042a98552))) (q (q (w 0x6460c880608523 0x1820cac19500c1 0xa6c0cd41998332 0xde64aa80608337) (w 0x1821d1caa300c1 0x242c03043a59556 0xef631f8060875f 0x1821ecc5b900c1)) (q (w 0x311403043fb8d76 0x85e10b8060880b 0x18220fcaaf00c1 0x3254030443397f2) (w 0x11ce14d8a1688bb 0x18223dcbf700c1 0xab403041098212 0x12862b58060855b))))) (q (q (q (q (w 0x1820d7c1af00c1 0x2f1403044a997e2 0x7fe14d81fe8957 0x182256c81500c1) (w 0x3fc03044c7959a 0x10d621a806081ff 0x182279c8cb00c1 0x32c03044f792fe)) (q (w 0x142614d88468197 0x3362288c29b18c1 0xa6c2d245238536 0xb2e16580608a57) (w 0x1820f9c1f300c1 0xc0403040cd819a 0x14f614d8cc08603 0x18229fc80900c1))) (q (q (w 0xa6c10e4543932a 0x7ee14d81fa843b 0x1ba0dec1bd00c1 0x2b0c030406f8536) (w 0xb5616a80608aaf 0x182051c29b0145 0xd403043e187c2 0xc6614d8318806b)) (q (w 0x1822adcc9700c1 0xa8c03040938126 0x4600880608547 0x1d22045c08b00c1) (w 0x1d4403045678536 0x8ee11d80608ad7 0x1820a8c15100c1 0xa6c07340618886)))) (q (q (q (w 0x15f412d8ca281cf 0x116c2c683e48537 0x15b607e88e88887 0x13ba123c24700a5) (w 0x19bc356891f084a 0x23a445c8860884b 0x13be1ea85770afe 0x70c346840700f9)) (q (w 0x26438189310f9e 0x82411087b90f66 0x203c18f8ba9123e 0x22ec47582e51392) (w 0x134c23587ef0c8a 0xedc41c88ed05ba 0xc1c17b88f30cde 0x23c40b5893b0da6))) (q (q (w 0x3dc53b407d82e6 0x1f3c288805511d2 0x9e425884b5058e 0xe3c3468b871226) (w 0xc7c3898931128e 0x1e7c3ca87930b52 0x218433581dd16ba 0xedc479866f00fa)) (q (w 0x1fbc26982f705ba 0x11ac49d830711da 0x1b4c45d883902d6 0x13bc0b988f10c8a) (w 0x13ca03ec8ef01c6 0x23bc41c807d02d6 0xd3c365878080fb 0x12bc117409989fa)))))) (q (q (q (q (q (w 0x1efc4b28bc30d5e 0x17cc28780c5196e 0x23c433783b700fa 0x26b447388f302e6) (w 0x35c40740f786ca 0xefc1ad850e8443 0x3dc365809907fe 0xd944d6807d0be6)) (q (w 0x118c23f40f791ce 0x1d82117c46f07c2 0xecc23882e59776 0xd944d6848508fe) (w 0x68c12343ff8a26 0xfa438486e70312 0x19c42d586730e2e 0x212434684c9015e))) (q (q (w 0x130c26288f10fde 0xefc20d83ff095e 0x17cc45d88eb0826 0x1e544988713015a) (w 0x1e7c379829f0046 0xa1432384db0cd6 0x144c07b88910a72 0x22413180948313)) (q (w 0x130403a8d0d089a 0x1d8404584a10a7e 0x25945dd82670126 0x6240638437052a) (w 0x144c1b289ad1072 0x12e4117408b87aa 0x144c07b88910116 0x1c044e183be8117)))) (q (q (q (w 0x191c18841898da2 0x91e22283c6845f 0x190415481fd0905 0x188404641fd875a) (w 0xaa616f82b8811b 0x1e1218053000d 0x152a029c16b042d 0x121431e80c50a7a)) (q (w 0x314391424388fa 0x269449882108573 0x17cc1df42118c92 0x278434643118862) (w 0x4721e3c66f1286 0xe9c4ec83df0082 0x384458411d88da 0x91c1b1811c87ff))) (q (q (w 0x130425c80bb077e 0x313c08ec3f10206 0x1a3417a83a486c7 0x19bc33587951262) (w 0x1fc1ee874d0ade 0x19341ce839b0c8a 0x18440078a7116ee 0x116c1b18311002a)) (q (w 0x130426283f1023a 0x40c25784c30972 0xdf435f407f88da 0x6f403c41038d6a) (w 0x57c0b383030832 0xeac15a803b077a 0x1e60cc821700d2 0xbd433586530f29))))) (q (q (q (q (w 0x16cc4b1411d8c8a 0x206406b889c837b 0x3a444e4217803a 0xc52188c81911e2) (w 0x5ce0b9880701d2 0x56c368836f0431 0x2014444848d0986 0x224a0b9c1731122)) (q (w 0x5cc473881101d2 0xcfc19d82170622 0x18d415840e9865e 0xc24085812482e7) (w 0x2c1c0f2410b83f2 0xac2b3412583da 0x15e45b788d701ea 0x1944335856f0afe))) (q (q (w 0x2df20f2c8610c8e 0x23c20fcc28505ce 0x85e17482e7068a 0x1a345c984070b5d) (w 0x239a10cc2e90c92 0x12b4320830980e2 0x2592188c839055e 0x31c25081af0c62)) (q (w 0x104c33e8b68835f 0x62a19dc0c707c2 0x11fc5dd81730936 0x11bc1d9839b0a82) (w 0x11d421e8b69093a 0xa5419d830505d6 0x1ae20c5c0c71072 0x2eec0a983830a1a)))) (q (q (q (w 0x103c2ab8633073e 0x10f40c583ef0c36 0xcec18282eb08ea 0x62e0638839052a) (w 0x12745af85410ab5 0x31c0c583eb07ea 0xa5419d82eb060a 0x310c4cd418b9072)) (q (w 0x20e414a833b11ce 0x107c19a8060867f 0x54c1dc80c708ea 0x62c06687611776) (w 0xc1421e80c7067e 0xa5419d88e705d6 0x59c1c340619072 0x18418840cd84c6))) (q (q (w 0x266c4734061818e 0x98e24b89ac8317 0x19044ec88d7086e 0xde2188c0c7055e) (w 0x15fc5494335895e 0x19bc43083b70c8a 0xcd419dc8d711e6 0x23c416e8061035e)) (q (w 0x26b45dd433585d6 0x155c3b0833b0966 0x31c19a864108e2 0x1fbc16e8061035e) (w 0xc4417588f1060a 0x1be424e4061914e 0x1d844678965009a 0x107c621807913b2))))))))) (q (q (q (q (q (q (q (q (w 0xc141758061074e 0x229c41c80c70622 0x1e639982c080c3 0x19ac474879f034a) (w 0x191c2b78583035f 0x224426d88610ace 0x11bc46780db0152 0x310c4ec87610c7a)) (q (w 0x266c4d640a99072 0xcf41e342c19776 0x15ec04542eb8c8e 0x1b2c18388ef0623) (w 0xbd417588f305ee 0x136c3f788f1129a 0x3dc13384c31122 0x229c41c88e7135a))) (q (q (w 0x11fc257840f11ae 0x2a4160876108e2 0x184054899b00c2 0x7d42e282c88153) (w 0x96c220866b0bfe 0x26d43b687130afa 0xb063b387870eca 0x2ae2c680ab07cd)) (q (w 0x15845e8855f15c9 0x40c1a782db1582 0xb0428d84d309b2 0x1f3c05588ef0882) (w 0x4dc0a9816714f6 0x1a41af80f510c2 0x117c15c84af1336 0x11bc31e86410c66)))) (q (q (q (w 0x2ae32383b30902 0x23c450c82f50675 0x32dc3df8a7b0fde 0x26b407b818f1736) (w 0x18445380ab11ce 0x18cc22f82b9095e 0x2a605483b30902 0x2ae48d897b1491)) (q (w 0x1c12081c329101d 0x65415a4235846a 0x194403242c1813a 0x43c478406583ca) (w 0x19618f8064821f 0x293c4cd86cb11cd 0x20e416080651602 0x14e42b78b4083cb))) (q (q (w 0x9a431888f105ea 0x23ba160c8391656 0x21842be85790ada 0x14e417a810e8593) (w 0x2dc3f782c10592 0x27415b80c70182 0x43e0f280ad06a6 0xadc03282c908c5)) (q (w 0xd4c087829505ba 0x15bc0f640659072 0x2b405b85390c62 0x49457888ee83cb) (w 0x235c640856f0af6 0x191c03281e5149e 0xddc1ba82230436 0xd4c08782dd052a))))) (q (q (q (q (w 0xadc41c831f013a 0x22c0c540658ca2 0x14e40568a4f11ae 0x43e41c82dd052a) (w 0x16a45278a130a15 0x1e6c37987871762 0x1944142866b0f3e 0x235c478864511de)) (q (w 0x239c3e78497055a 0x1b2c12082731302 0x23bc087838b070e 0x20e4595806506d6) (w 0x20e42b5410f91e6 0x14e40568a4e824b 0x239c4cd82dd024a 0x97c1c783870d96))) (q (q (w 0x43e4798065021e 0x15c446b838d11d1 0xdac477810f0af6 0x1fba087c8f300ca) (w 0x49605680c10426 0x1e7c37983650152 0x194408788611622 0x1e603c879e8317)) (q (w 0x99449982c9035d 0xadc41c86c9071e 0x191c43080650ca2 0x15cc38588e8835f) (w 0x1e7c36287330716 0x15f40c5866b11e2 0x20e432381af11de 0x218447980650ca2)))) (q (q (q (w 0xd940304065821e 0xf62032c065021f 0x31c2618bbb0572 0x128431880f48317) (w 0x156c03841af818e 0xb92038c8e7018e 0x6644cd81e59886 0x20e413388e700e2)) (q (w 0x20a4448421b818e 0x62c478850f0c8a 0x235c2bf849711ce 0x184063883903ca) (w 0x86c3f781af10c2 0x62c2558a7a8317 0xb7421b4127824e 0x3543b04127824e))) (q (q (w 0x31c15a85430332 0x6be0cc894c8317 0xcec0a681350f8d 0x81c478831b022e) (w 0x12a4111869d095e 0xa444a683b303e6 0xef42ad82b113b2 0x71c0c582dd035e)) (q (w 0x1841b280c71072 0x1a742e14117901e 0x12a42638223026b 0x7f42ad83b303e6) (w 0x25340c883bd0562 0x31c08b88610866 0xca41418b7c822f 0x10cc44882b105ba)))))) (q (q (q (q (q (w 0x31c008847b0322 0x45c093813700c2 0x15fc32288288023 0x1e6446b87ef11e2) (w 0x1c444889d904ce 0x31c41c82a30ab6 0x44430811700c2 0x154140869e80e3)) (q (w 0x239c0b487cf04ae 0x49c030857f092e 0x60c0088861022e 0x15bc155414d80e2) (w 0x134194891b07c6 0x1d820c5c0db1122 0x233c3f7818b0332 0x310c20f89d90236))) (q (q (w 0x1c40a688d7074e 0x184063883905ba 0xc22038c117024e 0xd941b088f10f32) (w 0x1f3c32281388237 0x32e065815d11e2 0x32c063811b00c1 0x224446b857f029a)) (q (w 0xabc320828f13b2 0x49c008886100e2 0x460638061022e 0x1e7c39981810e41) (w 0x20745b440718656 0x250449985d90a0a 0x1b641aa86c91072 0x1e603c866a8197)))) (q (q (q (w 0x32c47481a50af2 0xdac43086470ca2 0x20e40a9816d06aa 0x198c07582288197) (w 0xd541b580cb1122 0x32e364883902a6 0x20e404785870771 0x2d941ed408f81ee)) (q (w 0x3074065850d01d7 0x9bc5b441178d92 0x45c39a85970cfe 0x98c46b858d183a) (w 0x1f4364883906fe 0xc5a03ec8a711de 0x198c047807d1a66 0x229c47786c9069e))) (q (q (w 0x268c114407d9072 0xd3c331808f00fa 0x23bc45386c91072 0x2244354806480fb) (w 0x3f61a980fc811f 0xdec478866d13a9 0x1e5449880fd0256 0x136c36486470cd6)) (q (w 0x1fbc4d6810f0bb2 0x3f6453808f02be 0x694087864700f1 0x229c26d80fd11d2) (w 0x2da203cc89110c2 0x27441bd8a630cfe 0x14941a982650bc2 0x15e4164857f11d2))))) (q (q (q (q (w 0x1b2443080790ade 0x20e44cb4079914e 0x266c0758b6881fb 0x16dc04e862f1896) (w 0x163c307861514c6 0x26b40b580cb0d92 0x31aa065c8a704ea 0x1ffc4e78073009e)) (q (w 0x1b242c7899b074e 0x3f413a816702d6 0x1e406585df011e 0x229c03e808f135a) (w 0x56c180404f91de 0x29ec09780f480f3 0x152c112803a80fb 0x290c03e403b832e))) (q (q (w 0xba4463407d8d7e 0x218442c886d0d9e 0x24143148b28811f 0x60c329829f04fe) (w 0x7424985c30a96 0x1dc43cf86f30f2a 0x32e323866b0f26 0xcbc20181a70b61)) (q (w 0x2f8c19286290f6e 0x154c12c8a85118e 0x23a447788a70b8e 0x1e7c37987430196) (w 0x1e1c3c989470ee2 0x7d4323866b0f36 0x3ae10b88a68197 0xba43f584c511f9)))) (q (q (q (w 0x63c08e87e681fb 0x60c07e88a91166 0x7424985c30a96 0x7d425780cb01d6) (w 0xc400e86dc8197 0x12bc04780cb11e6 0xed42c6856f07aa 0xec03e8bcd07d6)) (q (w 0x10b42b1839d0c7a 0xf9c2c1842f0782 0x233c1ac83a707be 0x18cc31c846d1886) (w 0x741ae407d8616 0x2a407a8cb702be 0x2f34236807d06ca 0xf7c1e08563073a))) (q (q (w 0xe9c621830b119e 0x7cc09a82b280fb 0x2f3401d807d0332 0xfac1e08563073a) (w 0x16341ef863d0c82 0x310c18588cf07ce 0x189c345407d874e 0x1f402683d2811f)) (q (w 0xe9c1f383df0b06 0x310c18588cf08da 0x2a620584d080fb 0x3d2065c40d0b85) (w 0xdf408540fd82be 0x109c007410b8db6 0x171c35a8030822f 0x22ac36d836712c2))))))) (q (q (q (q (q (q (w 0xba407e83ff12d2 0x1e543cd86530f0e 0x15bc32383d50cd6 0x23c207ec18303ea) (w 0x152c07e811b83e2 0x18e4319803b0b86 0x11e42578439119e 0x10ac185834b0152)) (q (w 0x18f444c84290892 0x111c2138319074e 0x310c237840b069a 0x74a01dc46d00fa) (w 0x135c2a589930306 0x16a42d685ab0b92 0x50430085ff0a36 0x2184474880f04b6))) (q (q (w 0x1e7c37982d70926 0x1e6c3c3879d0ed2 0x19ac3ca8931165e 0x52a07ec64703ea) (w 0x3f41ff886905d2 0x7d4335879f0e86 0x124c3e740fd8c8e 0x42c35f40fd81fa)) (q (w 0xc410e819b0d6a 0x17fc2d485c70a96 0x2c443cd87870c02 0x23d447d87d104b6) (w 0x35408d80fd10c6 0x15bc0fa803b073e 0x109c21488990632 0x106c223842b0892)))) (q (q (q (w 0x11e420580a9069a 0x18cc1d383d5095e 0x10e4236863d0c72 0x11bc185807d0696) (w 0x18a40d0403b9886 0x1dc437082a1104e 0xbd43cf87930de6 0x23ec3f888f71622)) (q (w 0x3f6323886311ea 0x61c31481a10511 0x42e14e82a1030a 0x42c17a84930fdd) (w 0x1e4c3b8879f0de6 0x9f208ec6470cd6 0x1fda093c2f50966 0x49c3f987e1023a))) (q (q (w 0x1e543cd87870402 0x191c21c80fd0cd6 0x160c01e811b03ea 0xe7c056856f0b1a) (w 0x2f3c5e680e704e2 0x11b416b83a70076 0x11bc185807d0696 0x109c1a6403b9886)) (q (w 0x16444b683e3081a 0x233c237863d074e 0x39e03e8c430616 0xf8c2398a07022d) (w 0x90c10141178c7a 0x18e41a683cd081a 0x90c352411b88de 0x1b142e38030823b))))) (q (q (q (q (w 0x20843c388a70bfe 0x19ac0a3825b0f36 0x218447787ef0f9e 0x744b7817903ea) (w 0x18f42a5846d0c8e 0x47631c811d099e 0x1f3c2e384a30cd5 0x25bc0fa886111de)) (q (w 0x27dc0188647003a 0x18f4319854b023a 0x96c581411d88da 0x218447787cf0cd6) (w 0x4ae323801d03ea 0x1124214811d0b52 0x16342c1811b0856 0xe9c01d81170ade))) (q (q (w 0xd2c21c88cf08da 0x310c237830b00fa 0x171c244403b81ce 0x23ec47f83670cd6) (w 0x2fc249886311ea 0x7401a80a90c8a 0x45e0fa80110872 0x1cfc0c181a50ddd)) (q (w 0x48c2a5889106ce 0x1a5c52188610f9e 0xb5400e896f02f2 0x1b6a08dc3650db6) (w 0x18400e80a9017e 0x1ad435f831f0236 0xf8c2b78583022e 0x10ac22484270852)))) (q (q (q (w 0x107c205834d088e 0x1f41a580e70076 0x18f4237846d119e 0xc2c31986390c82) (w 0x23ca01dcc43074e 0x3ac2ff8b370b8e 0x16a4085825b05ba 0x4ac43088ef0f9e)) (q (w 0x119c1ae801d12de 0x1bcc21c840b0402 0x1e1c3c987710f3e 0x191c0fa866b0f36) (w 0x1fbc09388f080c3 0x3f447e407d91ce 0x1f61e6807d0926 0xf403083df0782))) (q (q (w 0x191c0fa866b0f2a 0x285458d83be80c3 0x29141d3898b0982 0x11c621813d00be) (w 0x112458d40a98076 0x184335879500fa 0xf405682d703ea 0x3102030c64700be)) (q (w 0x1a14030407d8b06 0x1341f1406181ba 0xe8c0308591017f 0x2a402f807d13b2) (w 0x29140238c43027a 0x1861d3803b1922 0xf9c1ee805f0739 0x1842c680be80fb)))))) (q (q (q (q (q (w 0x142202fc3a700be 0xe841f184d100e6 0x116c02f839d07f2 0x1842c6807d0816) (w 0xe8c6488a45008e 0xe9c1858c430076 0x17e26181788077 0x186238846f0699)) (q (w 0xd203ec3570d6d 0x2fe323864508ba 0x37c208809f10ad 0x8fc363845101de) (w 0x216204fc81f10da 0x349c25d8137045e 0xe400f40e788ba 0x39c43580df10ae))) (q (q (w 0x7e03f87e1013e 0x7c01cc46d0f91 0x3740eb401f839a 0x174c2e5409f80fe) (w 0x11b404f87af0812 0x1d0204fc741003e 0x5ac3e18859027e 0x7c434809f02d2)) (q (w 0x7e06c8801017e 0x1fc00f80df0051 0xa601d885e803f 0x7e00f8861092a) (w 0x11fa04fc6c71819 0x65415940bf80c2 0x218c24b802881cf 0x191c619401f803e)))) (q (q (q (w 0x3ae19481f88053 0x3be53083311435 0xfa201fc03f0359 0x300207ec4e509da) (w 0x3434295410b8da2 0x2a8431b86390cf6 0x42c26185b30726 0x45c36887d2822f)) (q (w 0x62208bc10b0986 0x5ac36886a30cf6 0x20208dc4c3022e 0x1841368799016e) (w 0x5c4232807b077e 0xc3448085370572 0x5ac261811b05fa 0x1b4408581170176))) (q (q (w 0x31c21a407b8076 0x1ee03d816b0ab2 0x81a040c42b121d 0x9e1f580270112) (w 0xadc05080070e39 0x2260aa8d26800f 0x4dc0aa810306e1 0x42e2e389e48207)) (q (w 0x3ae32e813b01d5 0x19e451e81ff0d45 0x46e1998a20822f 0xd5c2f585e51479) (w 0x7a08ec9fd0cc6 0x28fc3464123923a 0x4ae3228c7a824f 0x15a2097c32b0731))))) (q (q (q (q (w 0x7a09ac56518fa 0x10fc102413f8322 0x51e01d899a8283 0xde20a5c07b11ce) (w 0x203a0a6c8250c8e 0x235c2bf814d0112 0xec479863905ba 0x4dc1ca8937131a)) (q (w 0x2c400f86cd0986 0x226693807b114e 0xe9427880d30735 0x43c1d280dd0766) (w 0x43e19e8b5c8163 0xad20a6c1ed003d 0x2102061c0c30332 0xa4c158415b82ea))) (q (q (w 0x125c44740b5816a 0x17e4035813c82bb 0x5b624b874480d7 0x24ba0b8c05d0279) (w 0x24bc40641758f66 0x60601d8d3882f3 0x18ec15741858a26 0x81c55683888313)) (q (w 0x1b240ca818b8692 0xad40bd818909ee 0xb2a0ccc2af0522 0x15446c81a7874e) (w 0x2c432781830536 0x19140d6c4930fa2 0x65404e8207019a 0xabc14880b1095a)))) (q (q (q (w 0x10cc00f82b502f6 0x30c122409d857e 0x1b1404e80348187 0x12b40c484f70316) (w 0xa4405882b502f6 0xad40ca8199055e 0xd400e80b0813b 0x23ec2488250819b)) (q (w 0x17bc0b381ac8313 0x10cc157801f0522 0x1a1c32286d50312 0x27415a80b1019a) (w 0x2eec1fd82ae813b 0x2740b580b1090e 0xabc14980c2813b 0x2c204ec09d02a6))) (q (q (w 0xaba061c1a71a72 0x5ac36985ef0522 0x27615a809d0186 0x2c4243840501d9) (w 0x30c27880788187 0x1e4202813c80f3 0x14e0b58bbb00a6 0x103c686844d0129)) (q (w 0xebc11e83e10902 0x5c053829504da 0xc14058848701da 0x5ac5dd809d05f2) (w 0x9e4099838e80f3 0x5ac03c81511592 0x24c5dd807480f3 0x1e403ac16b12ca)))))))) (q (q (q (q (q (q (w 0x14c03a407980a6 0x149c01383be80a7 0x18c02c83d90826 0x2ec029896507c2) (w 0xc1403c83810da6 0x5ac04e82f90606 0x12840498170804f 0x14e01386d312ca)) (q (w 0x16634987dd0529 0x2c424384a101d9 0x18c278834680c7 0x64402c81e1071e) (w 0x5ac1818bbb01ea 0x60404e802700a6 0x60405840278162 0x16601d88e480a7))) (q (q (w 0x36c09e809312c9 0x5ac27884f301a2 0x7a013c053004e 0x31c013405380ba) (w 0x17601d88e2804f 0x269449881271851 0xec44740638c92 0x1e60ae889280eb)) (q (w 0x24e06980dd0ef1 0x1aa04ac1e9003d 0x23ba035c48701a6 0x3a4072409d8112) (w 0x2c64a38424814f 0x36c00d885d031d 0x743f7401b81a2 0x30e09b85168177)))) (q (q (q (w 0x33647f807f11c9 0x34da072c01d1121 0x12e40b5823107a2 0x3b62c0815a81d3) (w 0x157430289df02b5 0x116c1cd817d0742 0xe6c09e80ed027a 0xe6c076813c824f)) (q (w 0x220416186108267 0x56c0b585370a6a 0x1b4c1cd817d0266 0xe6c1a18127027a) (w 0x1dfc185816c824f 0x5b2093c39b024e 0x49c1d0813d12d6 0x1d2c093848d0efe))) (q (q (w 0x4cc00e87608267 0x164c00f41338e96 0x54e22d824682a3 0x1bf20adc4fb05ed) (w 0x167c0fd415d8cae 0x5c6328894282db 0x6820acc15904c1 0x166c0e0417d8aea)) (q (w 0x1f6331807c8313 0x7720c5c59913d5 0x192c0ec41918c96 0x66609d822e832b) (w 0x4d20d0c2e90421 0x2c01941358cbe 0x69e03083a28067 0xf5a0d6c66f180d))))) (q (q (q (q (w 0x61c00041af8cba 0x61e134801e8003 0x7a0e0c26b003d 0x9d400f41cd84be) (w 0x75e2c7801e83a7 0x7a0ecc585003d 0x162c00f41dd8b12 0x79613b801e83c3)) (q (w 0x7a0efc1df003d 0x1cc00f406d80da 0x19e033801e80e7 0x7a0d8c1b1003d) (w 0x6d400f41b7836e 0x6360c6801e836b 0x7a0c9c193003d 0x78c00f41b38366))) (q (q (w 0x7a60f5801e83c7 0x6fa00fc1e7003d 0x71c0cd41bf838e 0x71e0e385948337) (w 0xb4c0ad86090e9d 0x79e24383ed0266 0x79c30486610e9d 0x125c3bf80d91016)) (q (w 0x16343a2856f0266 0x1dbc06f876b034a 0x79e09e81d70b02 0x15220f5c03b0e89) (w 0x49c1d241ed827e 0x19840ad848e83e3 0x87c0cd41fb890e 0x7c40cdc5450a92)))) (q (q (q (w 0x7c60f381270742 0x60c2ce87250eb1 0x16a405684af0e9e 0x297c23e81fb0a92) (w 0x125c3bf8779070a 0xfb41cf839d0266 0x7c40f683f307f2 0x4ce1d0812703ce)) (q (w 0x1d140f6c07307c5 0x49c0f381f10266 0xec4524133873a 0x7ee0eb854883cf) (w 0x1d82079c0f30299 0xb12099c133092a 0xc720a6c66315a6 0x5ec09941fd859e))) (q (q (w 0x4f401d81fb0e8a 0xd0a099c3a1024e 0x3b40cd417b8cee 0xe84093813d03e2) (w 0x7aa076c7610266 0xec38841338afe 0x8e40df40ed81da 0xfb41f981a6827b)) (q (w 0x49c07680270686 0x32e30380ca81db 0x532004c0091089 0xeb42a641278366) (w 0x15ec46b414d8b6a 0xe7c2da804511de 0x11c42a28cf713c6 0x6a41d6847d0c7a)))))) (q (q (q (q (q (w 0x13041d68bd30ade 0x66e46083b0808b 0x66c0d3c4951019 0x23bc17a83108353) (w 0x1b4436988f111ae 0x6cc0d48d408367 0x6ce36586d1004e 0x6fe3658d4111e5)) (q (w 0x11fc38c84690009 0x1e4c496800585c6 0x19ac04585c70b9a 0x15ec26280c10c06) (w 0x23bc3f7866f067a 0x23ac47888d7101e 0xa140d981bf0352 0x1b4436980270c8e))) (q (q (w 0x1a9c44841a989b6 0x10407641a98352 0x1a344e98b108083 0x3d42428067095e) (w 0x2e00580c5004a 0x3b20d9c0671831 0x1040dfcca501b6 0x7ae24a87ec8083)) (q (w 0x10460c802d031e 0x7a20f8c16b01a2 0x1ff411b86991932 0x6e60dc856f15d2) (w 0x15bc0dc853b1811 0xbd400541b98cce 0x22940b581f11952 0x191c5748b5d0662)))) (q (q (q (w 0x66c44784eb0c96 0x17cc00e88e30cde 0x22940d98ca88017 0x7c600e88e314c2) (w 0x1ed44da81b90cd5 0x34e400581b503e2 0x203400e819b111e 0x192c3548647092a)) (q (w 0x2e3c284870be6 0x125400e8c5b11c5 0x66e2b8864b0c8e 0x2c0cd84eb034d) (w 0x66e39981708017 0xd420dcc0df111d 0x5fc45241f18c8e 0x6e624b81b882ff))) (q (q (w 0x33e06a80cf01d9 0x25c200fc193003d 0x255a051c47f0146 0x37468d8a5f0766) (w 0x7ee1ea8d3911ce 0x7ec0ffc03b11b1 0xecc0cb87c083f7 0x8061d983a4832f)) (q (w 0x76429d81931481 0x80e65681be8327 0x816149813f0561 0xde19580370c85) (w 0x846399832702e1 0x100210bc2e305e1 0x7643fe41898312 0x174456e421b836a))))) (q (q (q (q (w 0x15dc0ff421d865e 0x6c42ee41ff91ea 0x6407641b183ba 0x2bf2007c00f002a) (w 0x70430b401589f2 0x232200cc1d70b6e 0x287c119421f8b02 0x102112c5d905b2)) (q (w 0x8a60b581b301a2 0x264020835b077d 0x1062d0816b01a2 0xefa04cc16b0721) (w 0x3a117c3410532 0xc740748233829e 0x26463a87df059e 0x9c0b5817b0f22))) (q (q (w 0x92c00740e983a6 0x14ca0bdc16b0fbe 0x184a11cc4b909ea 0x3b211ec4570b7a) (w 0x3600b800d0026 0x3a009c7df001d 0x1f7c298844b0972 0x4a00bc16b020a)) (q (w 0x3a009ca8b0842 0x2f2211fc3d109fe 0x54a121c18d0b6e 0x5ea0a9c5310972) (w 0x54c29a417b89fa 0x13f427a800e82a7 0x3b20a9c4a502a6 0x2432033c05300ce)))) (w 0x62c0d0424582da 0x1a1842e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(2,309063387521382013534650809646006401307214425513902124),(3,3300654586387551407578436753094382396029157380),(4,8560325195776761331845),(5,7379409268051517562933),(6,163),(7,14631420108),(8,14362001460),(9,1153054010859249824),(10,9445818456959310553295),(11,1153054010859307201),(12,1153054009718054952),(13,1013410532345020444),(14,2072663),(15,8560081975004242157608),(18,7379584926581276164168),(19,1581108),(20,11363487112521276694548),(23,11806208975238309601309),(24,17047003262),(25,66498963746530484617977989),(26,16912449588),(27,4259959615288764853431135390722284227186360375),(28,15101255837),(29,201),(31,262464748901864310168371920935),(32,1148549861475885239),(33,74357498236005668173193351),(34,123708816302166),(35,14094508165),(36,3456759802611396243640586916833859183545827332),(39,1148535560240545856),(41,9195020328),(43,4686004476657223000117),(44,17046683720),(45,35667148894162007829487633),(46,16912449608),(47,139103053725792),(48,14161658060),(49,126038264890353077132386357),(50,7896075746245157240887),(51,9799016488),(53,8523364146483743998084),(54,9731907624),(55,41875144485144063628145144922815725621),(56,513166913083113010316411518301177356058665),(57,13490004008),(58,12214403126),(59,11806479219254303629329),(60,123158725574710),(61,16980385985),(62,77380661420844620061180066),(63,15101255881),(64,9076843046387410673871),(65,140202430685341),(68,1139543211977130070),(69,557137702330722682755609075772),(70,13208422760010325221414),(71,14020088509751603200051),(72,17046683745),(73,14429487158),(74,1044926384022028328),(75,14698127508),(76,1153045212618522800),(78,1139534415145074774),(79,1148550411231813822),(80,1491011),(81,41875550220000402630155324511766085685),(82,127008291610771),(83,945824577984145328812505956399),(84,16107970761),(85,292173496529775498564542390301),(88,4605276767710550536411412497807127082120495134),(89,51509734987504691061652396035407052821),(90,11007057972),(92,15100780691),(93,139102583488540),(94,138552827412577),(95,120960105152660),(97,1153045214563803169),(99,1220660),(100,14765236357),(101,1135037412252459180),(102,1144032511308595272),(103,1302660),(112,131954348261448),(113,1013416031312281672),(114,139102583701558),(115,846774598091571252),(116,633902378433359637726061051944),(117,3210026233041367851037),(118,9798992004),(119,38388006850631809420754975),(121,8560081973906408382504),(123,963876435411075158),(124,11363685274753373151252),(125,139102583849032),(126,123315119551120690450546719),(127,77075441242078467832651828),(128,1139537162985283689),(129,792349635115928289197573988400),(130,1153045214564843713),(131,114852565098911132782436397),(132,14765711412),(133,911162256478245238451405856785),(135,4686036001856560750623),(137,3837341632337058996253),(138,140204712927451),(139,348491518001465399547181101263222794846261),(141,11437373171306787676191),(142,633902378470248612377576964258),(143,633898146455049152787792527496),(144,51510140712461438352523464740866195486),(145,130857387352104),(146,93095183987895063867220021),(147,77380661366775036253364264),(149,37783285762968656699187229),(150,287228385649131817761157406740),(151,933445177628094913627862523957),(152,1072091741169988442425332670500),(153,657599221734383657),(154,631419546256495281921452195974),(156,35062685984355792753778705),(158,860287595594170409),(159,11073388584),(160,111225344855152481691770897),(161,4686035998006323879967),(163,1753185),(165,139102583791702),(166,132506722082980),(167,9445881516150522241184),(168,132506789158952),(169,1153061707440529568),(171,11806208965891655467037),(172,1013430876330254481),(173,1148541615004549206),(174,11437553313092724973609),(177,1013431975908974737),(182,1711473419906539573),(183,123709487816756),(184,170428463505461),(185,135800693096500),(186,15348263095205009743903),(187,11437373174605322534943),(188,945846642134754414652547465271),(189,9445881516150522372289),(190,108203214796074095909134377),(191,109964048605248),(192,1835095),(194,794711),(195,106114751766568),(196,34438037446718363979876512228184744485480835694636),(197,4132561606655657492524),(198,11611185192),(199,15101100189),(200,4686036004056255078429),(201,15503237160),(202,4686036008454570442812),(203,114854336103445145865584700),(204,4685941404821157568541),(205,238048428613685),(208,567642165837551512716315800057129845751828),(211,109961766690846),(212,77681785908953378146664606),(213,51509735027119074660969479674926350340),(214,945882908765635709908103430191),(215,37782141889190203077427231),(216,9076883578784056729640),(217,123708011225128),(218,127005875298344),(219,127004801294376),(220,118210922553398),(221,9076838540037728886919),(222,139104395993276),(223,100616052473988),(224,132503030833192),(225,1711437685778645052),(226,1035927981531652230),(227,1080992019110232105),(229,93696104699460626541748233),(230,106114751782952),(231,7181353014),(233,132504104607784),(235,16175145000),(236,15638257704),(237,8782575547291691768124030245576745),(238,132506789404712),(239,128104984256552),(240,128108608430120),(241,792724804889280552),(242,132503030603816),(243,12885491776),(244,1044931881714384936),(245,109961632473116),(246,1044945627757707304),(247,314474553042879622396837797929),(248,4686004476656551895071),(249,129757539770420),(250,15436791927),(251,572025879736934462),(252,35665710034614559919308829),(253,1835104),(254,9298019304593834606645),(255,126458870440032),(256,14429495348),(257,12282232968),(258,81373725884456),(259,102266259734690),(262,940931148534693700615275003949),(263,9076816011044274528403),(264,1950094376470749231),(265,11363757329598631878676),(268,940944446718709459337173442604),(269,127006882062376),(270,115457101809206639930646575),(271,9445818464106874413261),(272,117660025798686),(274,5192928283823850728894325843427490),(275,132506655056079),(276,123708011634728),(278,123708817088660),(279,77380661375804778315612350),(280,1148541614803345601),(281,77380661380305078938337440),(282,262462935697606831461552660484),(283,1044962119425335471),(284,9445881507354026573984),(285,132506654711860),(286,77380144857960215316136109),(287,9445746398264686805151),(289,132506654711848),(290,1711506409751666741),(292,1441187618040832017),(295,38388006751547119590703133),(298,1139543211977195725),(305,963858836715282496),(317,10738704520),(328,12550823988),(331,4686036005153149476917),(337,12282265652),(338,14020097521897922011165),(339,13758603412),(340,15089999660526313381934),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(348,1802373),(358,130870721258093759498174490),(360,1013432526134952133),(363,67),(368,6247244621162348395399592877989894),(374,11363757335096324431892),(381,77379554359468629844836509),(383,1679517),(391,103915459944500),(393,314474553079777631738687561757),(394,139102583783488),(398,9298010295745312423989),(416,9445881510652964102334),(427,1148522920622260386),(430,1135030266232430748),(432,7896071240446439505981),(436,15100821661),(439,1153060607929049303),(444,14765670452),(450,1062977070576648398),(459,93394205601230858849075253),(463,950348591616016516),(465,14094467124),(472,138551887888471),(475,17047404663),(477,12027736546106405347334),(482,11363865454472730157085),(484,8560329705974398599375),(485,74357719596934552620417159),(487,963883583378350214),(488,1153045214363123871),(489,1035945575865442438),(492,990880987457028148),(496,15101288500),(505,932334193106534532),(507,14093884494344268242975),(510,89464680079549716725309476),(511,131948912115776),(516,16107888772),(519,14094540948),(521,15101173908),(522,1153045214564720797),(523,139101711081605),(526,12027736547755672788998),(541,309519165997544756919495245870),(545,1085491218744918152),(553,1085495067304075400),(554,1080973873946370102),(571,35665710003088262814752797),(591,132506654974148),(595,13758963869),(597,12282011700),(603,262472305979671133941301526556),(605,139103322169537),(612,1711436585126035516),(618,314466089898014505589604278304),(620,1144031963700273247),(621,14362787959),(622,93696621532591249995259954),(625,122407650373614628820762655),(647,12282003542),(652,38388006895667805359087654),(654,6287861445940965755745994382024722),(656,138552828035196),(657,7084410015748688412725),(662,995365345026703420),(668,468407350286786580),(685,116009483796532),(721,88517128732700),(733,421967749017621098016838501415330152423445),(736,140203907670151),(737,1135039063399170220),(743,1135033563357347945),(747,1144040762612105321),(755,11806479192864413949969),(762,123709756670111),(765,11363757328498919055401),(769,572025879535616062),(773,13909417045358889328681),(780,109964048392256),(782,9335137989766461898914),(790,37783433390982034291671069),(791,1153061708313116862),(801,21104030011616605112678070520719589436),(812,1035937877672665142),(813,1396172513025081351),(825,37783470270965980770877486),(833,314474553190408538990240464925),(836,851262250169065525),(845,1148557007093506231),(851,109963377303606),(857,1761413),(862,4685941404821291966514),(882,1751958533056086060),(889,3547445),(891,51177630760659505729110241412768743430),(901,11437512807084491972649),(905,3547433),(909,11437373169107428777991),(910,1819512527466643500),(911,1842030525603495980),(912,33854018585804027250196524),(915,9445881521099398504638),(919,140203907670182),(921,3547447),(929,3547457),(938,3383639),(939,16846127252),(942,119860861976724),(944,963850593599782998),(952,3383655),(956,968354193227153462),(961,8855446083207178076304),(962,126457259802711),(963,3481969),(964,51513832452707051477913798063742689300),(971,1148550411634614491),(972,139103322128532),(977,14352044306644888551455),(989,123705862881296),(990,711654512695975969),(992,114855184725738376880095292),(997,35667591791666760671166496),(1007,1153054010859167904),(1013,1134992872366907445),(1022,1044962120432017574),(1040,35667148894162008299274269),(1042,38387674885799676314124319),(1044,35062685984358542472372253),(1046,963883583378350263),(1055,1148557008704381135),(1060,15385147558008279416877),(1061,1035937875927834652),(1062,9408924972110023606472),(1064,139652406214782),(1070,108314177585284),(1082,11437512786193771020319),(1099,14093884496544365289527),(1120,4686035992508094652447),(1121,1148557009039925468),(1123,572025879132864572),(1128,1153061709319733421),(1129,140204713017569),(1130,11437553330685045284895),(1171,8301980702354099962018),(1176,3416445),(1181,1085491219013312672),(1183,1711506404651393084),(1187,3383679),(1190,8859074590),(1196,127008023060646),(1197,106113677393950),(1199,1013431426019295304),(1202,123708011348104),(1203,628949710585643654533508235424),(1229,14362935393),(1232,16979828883),(1234,3416373),(1236,287221736372624968617094840352),(1246,1396185707835744309),(1248,140204712927420),(1249,1153045214430617760),(1253,14429487134),(1256,1040445326731427912),(1267,11437553318590417354790),(1268,314474553190408538990576066592),(1280,11363716799950899028004),(1295,9445818464106941382829),(1296,1396163717401862197),(1297,11437373174605322436639),(1298,37783433354935644281241632),(1299,1108007568822427783),(1307,900799097895395409),(1315,9408947493956987871391),(1321,7084252354570109820981),(1322,549711270910478344857154977934),(1334,981897982156128310),(1346,11806425149670295044137),(1351,110511657296005),(1356,126457259827241),(1357,35667591791666760805482528),(1373,314474553190408551085539557407),(1390,14093884498194169970750),(1391,9297978754048064987190),(1393,9298059818841827450941),(1396,131954817966121),(1403,8560194574342520111236),(1430,1657386792460812368),(1431,1711436585663029340),(1432,14020088509750529499195),(1443,1720444884563615838),(1449,11806488233050628382752),(1451,11806479192865621934111),(1454,572025879132880958),(1460,981902380337037398),(1466,1139537163991171100),(1471,17047535735),(1481,14020088513050138124341),(1485,139103322013844),(1486,11806488200064943783967),(1501,10738630791),(1511,14765596805),(1513,14765711556),(1521,111225344864159681416273961),(1530,11806488200064943972400),(1534,9445881521099398504670),(1537,1013431976714305617),(1540,628947897750361596845895303334),(1545,623994323909180582197724250245),(1553,1108007568553951367),(1557,940927524376686025993053708338),(1562,16980263069),(1563,16980304029),(1565,132506252288133),(1576,1148541614803255489),(1582,11806479219254303899693),(1587,131956832010345),(1594,1153045212618539184),(1595,9076870068535266394247),(1599,963883583378350217),(1605,8892344050210917433480),(1606,1153054010859307153),(1607,139103322169492),(1619,11437373174605322559519),(1620,109963444781128),(1625,10920936392637465042952),(1626,105563787657280),(1630,419247152002633912475140212972383449022470),(1640,981897982156275784),(1663,13577312602188096577573),(1670,14631420101),(1672,14161658053),(1676,122406174444905658178387972),(1679,1950128462002315317),(1692,15034024023),(1696,139651399532631),(1703,4219253766397522424581977686638737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2534202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5840398a8f037d 0xe3c0e682fa837f 0x47c221416582ca 0x47e0a8807302d6) (w 0x1aa0e6c23502e1 0x78403981ed0756 0x1ae4ac81b70786 0x1f40ad81c10479)) (q (w 0x6d42b286370d6a 0x1b1c0ee85d90cbe 0x1ff4026813480fb 0x4d60da853b03b2) (w 0x20820a5c14b114d 0x16fc46141ed8276 0x39e18780e6842f 0xb8211ac42317c5))) (q (q (w 0x1e7c37982850262 0x4c632886470cd6 0x8d620e82350775 0x122c274818909c5) (w 0xaa438e8747046a 0x18ac0cf81a50346 0x1ccc0bb8a230c4e 0x1e1c3c987550f3e)) (q (w 0x22220c4c2df0f36 0x170409e41a3804e 0xa142fd413d8e5e 0x87e10f800e846b) (w 0x87a0edc2e903b5 0x87e2ec86c70f2e 0x22c211ec4bd001d 0x125c452417f82fe)))) (q (q (q (w 0x34c35980ec848f 0x11b43308c230497 0x95e06280ec84a3 0x7ea12dc0d301ea) (w 0x1b412d425f892e 0x103a12dc1370f7a 0x3b2130c46d018e 0x31605b80c501ba)) (q (w 0x94428385030eb9 0x114a062c0c508da 0x294a128c15100e6 0x225c0e7426585d2) (w 0x1c820e7c59f0b36 0x7642a3422b8456 0x9a627c82d084cf 0x3a135c5bf001d))) (q (q (w 0x2f4a136c44d08b2 0x464009426984d2 0x46664781bd0d9a 0x3a137c94715b9) (w 0x1b3412a836f002a 0x3d40698066802b 0x4e369801284ab 0x9c626684bf001d)) (q (w 0xd5a103c00d040d 0x3457b4273801a 0x9de006839e84eb 0xfca13cc00d10b9) (w 0x34493427d801a 0x3fe00680fe84ff 0xf62140c00d0c39 0x341b44289801a))))) (q (q (q (q (w 0x6e006801a851f 0x59208ec00d0239 0x341124165801a 0x36006807c844b) (w 0x5626182690029 0x952009c16b0025 0x135203ec15f0182 0x9f2134c33d09be)) (q (w 0x14ec133427d81ba 0x2de05b825684cf 0x353a00fc1d7003d 0x77c1c241d7889e) (w 0x77e23e863d0a96 0x77a0a9c6cb02a5 0x8c44e180cb1a1a 0x32e0c3816b18a2))) (q (q (w 0x47a0efc0d100cd 0x4ec077411f8da6 0xfd4019801a8463 0x95e0c78161021a) (w 0x80a127c145049d 0x2382149c16900da 0x287c13942958076 0x1fe214cc09f0bbe)) (q (w 0x1ec45340bb8176 0xcdc09482cc8537 0x1e7c171828707ee 0x19bc3258793128e) (w 0x154c01f85548253 0xa1e14d88f0807f 0xa8465e8627014d 0x23c15040a78c8e)))) (q (q (q (w 0x11b4031408f8c8e 0x22604488f08537 0x227a027c04f11e5 0x23a214ec891018a) (w 0x206a150c907018a 0x229a154c80f018a 0x23fa155c8b5018a 0x2442156c8e7018a)) (q (w 0x2272157c8eb018a 0xc5445940e581ca 0xbcc07c808e857f 0xe1425e8280811f) (w 0x89c29d85b30362 0x8f207cc66503ba 0xa6409e423d8996 0x21342c0844b0682))) (q (q (w 0xa1c473413d8d8e 0x23bc06289168503 0x3e607c88e28533 0xa0208cc11911c1) (w 0x4643f642c1803a 0x33606280cc8233 0x239208bc523022d 0x1fba161c8d7018a)) (q (w 0x23a162c7fb018a 0x1e54498879f0de6 0x1bcc3ca86470342 0x191c615408f8f3e) (w 0x36c61d83ce8343 0x10bc0fd88ef0a1e 0xb26091821b01be 0xb2e16480df11d1)))))) (q (q (q (q (q (w 0x37c0fd80a911ad 0xb2c2f9857b0153 0x22604481fa8597 0x1eb2166c1e51915) (w 0x99c2d481c30336 0xba41cb829f0306 0x66e14286470656 0xa3c63a81fd0131)) (q (w 0x2ff204cc1d30da6 0x56c22581c3844a 0x23cc42686c7008a 0x90c04c88a70336) (w 0x27444880890ade 0xb2c01d81fb11de 0x3b4209820e808b 0x90c10380dd016e))) (q (q (w 0x14ec0d882270326 0x64c20441b18cca 0x7ec0d8c1b103a7 0x1cac0b84045808a) (w 0x19bc19582e900c6 0x81e00988aa83fb 0x24120fec46d03fa 0x240c44a81fd002a)) (q (w 0x11447a82a111d2 0x11141f240158596 0xec46b404593a2 0x74c00a857b03fb) (w 0x319a107c0150be6 0x83c00a85f30076 0x23cc0cc880e802b 0x6fc00680d70fde)))) (q (q (q (w 0x3a006c11f114e 0x4bc479879704a2 0x3444884db0cd6 0x1cc08f8045114e) (w 0x77416b864707aa 0x15c44a400d91d2 0x2dfc150801501be 0x6cc4284045818a)) (q (w 0x229c1218098837f 0x112c27e81c283bb 0x23cc42686c70387 0x136c33581dd025e) (w 0x764164800d1122 0x23a4477809d0112 0x3600a82d70c8e 0x344818045040d))) (q (q (w 0x20b2006c00d0362 0x2a460485e907aa 0x199c0da81230436 0x1af204ec53b03b2) (w 0x2744488285002a 0x342f988e90d52 0x1fbc17a808a813b 0xa0401d828f11ae)) (q (w 0x8240e640a9914e 0x60c01182670b86 0x14e405684131402 0x4be323868705d2) (w 0x234c41f811504d5 0x1ccc379812f11e2 0x224426d866b0f3e 0x274479803b026a))))) (q (q (q (q (w 0x191c47588e90152 0x27600685f3002a 0x27400685f303a5 0x4be11488948153) (w 0x4bc335829b0f29 0x1f433787f305ea 0x11445584bb120a 0x54323864b0152)) (q (w 0x74c1504015813a 0x342f9809d002a 0x8fc00b400d83f6 0x560b586d31276) (w 0x2b406087eb0a71 0x27636580e8808b 0x176c24f806104fd 0x64c091821b04f2))) (q (q (w 0x3a624a80748153 0x3a4097c19b0761 0x3400e81fb0152 0x8dc0f440a98076) (w 0x86c604842f18fe 0x76433381b50246 0x270c1c241238a76 0x12bc2d4815507a2)) (q (w 0xba446381950016 0x191c07284551136 0x7436b803b090e 0x48c09783650d52) (w 0x14ec0ec84870152 0x340fd803b003a 0x26430c40a98d52 0x7ec01d801d0486)))) (q (q (q (w 0xffa097c0a9001a 0x2a0d8c00d092a 0x2a409781b1019e 0x2a600681930076) (w 0x4be36381c3043d 0x764097849500b1 0x48e09a81228363 0x7ec05481b101d2)) (q (w 0x4d600684870076 0x28a0dac4950019 0x26942628a010306 0x1cac3f68137015a) (w 0x329c07581af025a 0xba40da80cf101a 0xec00e81d90c8e 0x2a40d883650326))) (q (q (w 0xec409a800d03f6 0x28e006803b003a 0x90c09780991169 0x1342b4409983b2) (w 0x84c3f3404d836e 0x5fa097c0ad0182 0xc209ac03b0132 0x6dc02680950cbe)) (q (w 0x412018c0b701e2 0x350432f84fd0102 0x11c423f84b9001e 0xc4209896500ce) (w 0x48c09a80cf0352 0x64c05480a30132 0x7ec243801d0076 0xc629d81d9001a))))))) (q (q (q (q (q (q (w 0x34018803b0f09 0x2942078a6c8063 0x37406f8779016e 0x7644cd846d0792) (w 0xc401d81930a76 0x124c018404d8a9e 0x125c16140958a9e 0x153c01880950133)) (q (w 0x2dc11e847e8147 0x66c06e83c911c6 0x76424b899b08da 0x1342a780310a76) (w 0x7e2026c03b0146 0x28e19586510292 0x18413b80810085 0x268420b86330c7a))) (q (q (w 0x23c405d84a7186a 0x153c24b80308087 0xc4249803b0586 0x57c13d40618a9e) (w 0x229c03582468103 0x254026854f0062 0x266c03e87ec809b 0x153c01880a5892e)) (q (w 0x3640bc40a9809a 0x1e9424b899b128e 0x153c01880a9054a 0x10a05dc03b00c2) (w 0x254054806b03c2 0x266c01840438176 0x1ac24b80f880d7 0x13405d854f0062)))) (q (q (q (w 0x2a62a7806a812b 0x941348167146d 0x120423f84af01a6 0x96c24b880d11c2) (w 0x11b406e80d9016e 0x153c01880950152 0x10c086804d00c2 0x6e405440258076)) (q (w 0xec012854f0062 0x1bdc05780b2804b 0x10e436388e119fe 0xb5c323852f0a62) (w 0x55417682e9050a 0x10e653880d0a02 0x2cc43f68d190e39 0x1ccc02184af098a))) (q (q (w 0x24c416b88dd0422 0x8c3cd87870f2a 0x19ac3cf86f31402 0x238c17485390c8e) (w 0x1240b8404d803a 0xa1416b804d0006 0x2804011873311ba 0x191c335879f0de6)) (q (w 0x7447182e90a72 0x12bc32d80428007 0x1e1c50080031092 0x1e543cd87330de6) (w 0xa14323866b0f3e 0x7447182e911ba 0x1f7c0a78cd08007 0x10e363815507a2))))) (q (q (q (q (w 0x63c04b814f1a19 0x4b43f68137015a 0x10c40680eb035e 0xba40018c670d8e) (w 0x125445288e511c6 0x191c4cd803103f6 0xe00e802503ea 0x125425780cb11c9)) (q (w 0x26c01181ab1092 0x19c49f8a01058e 0x25940c382dd063a 0x2b40b28c750716) (w 0x24c40b88789063e 0x1e7c3ca87330de6 0x7414282d70c8e 0x2742eb404382d6))) (q (q (w 0xec2024c02518ce 0x6a4024866b0086 0xc40fd81b3019e 0x191c00e80031336) (w 0xe15b802503ea 0x9b40378197019d 0x63c26280830a5e 0x191c33587951262)) (q (w 0xba4343802503ea 0x23cc2808155114e 0x1ccc14288748087 0x191c2bb866b0f3e) (w 0x14c40b487ce8093 0x85c2d4815b0282 0xa6402f86c311a6 0x239c479808911e2)))) (q (q (q (w 0x82c0898372809b 0x5c419081ab1092 0x8c02187ef015e 0xbb40248a01101e) (w 0x239c026812505d2 0xa1416b88a71336 0x1ccc3a1879511d6 0x1e6c3c3879f0de6)) (q (w 0xa8416185770cd6 0x940fa86470006 0xd9413180648047 0xec00182c30046) (w 0x8e0ef82028007 0x5541e887df0465 0x2dc3ab40438d8e 0x18633186b7024e))) (q (q (w 0x171401f86250431 0x1dd44af8061007f 0x23843d186c7013e 0xdcc18f825d04a6) (w 0x4dc1248b5706da 0x35c01187cd101a 0x125444788e50526 0x1d0c4988771048a)) (q (w 0x19ac3cf87950f26 0x196174801d0c8e 0x27c4af82b91951 0x14a422580be80df) (w 0x70400c814d01e6 0x8c0378273031a 0x19642bb85d70d8e 0x7ec032856f18ce)))))) (q (q (q (q (q (w 0x7d430c806b1336 0x741d88003004a 0xc35340198076 0x1941148d3880cb) (w 0x18200cc03b0032 0x1dd401f862f0a3e 0x94c14c87a30d8e 0x2a6c3e5831f04ba)) (q (w 0x203c09b824916ae 0xa4c06b80230f9e 0x23cc174899b11ce 0x1d0c001889111d6) (w 0x1dc43ca89310f3e 0xb0c2bb866b0f26 0x7d432380190542 0x234408b403f804a))) (q (q (w 0x17c36189c1051e 0x23c44cd88e70112 0x23cc3318025007e 0x6445380031122) (w 0x266c07b403f8076 0xfc001805f9122 0x1e0c1ef40618032 0x1a6c1ae406587a6)) (q (w 0x2f3c011816700ca 0x17cc03080810752 0x344027876100ce 0xfc1b280db0452) (w 0xc00c88f31122 0x44c25b4003804a 0x166420384e709c2 0x6544638b5d1536)))) (q (q (q (w 0xcac17482d70c8e 0x131406480ce8033 0x2140e2801e807f 0xb340f280cf01aa) (w 0x1fb412787cd00da 0x319c2bb880d007e 0x186401288c10032 0x124c0fd86a70062)) (q (w 0xec4001802503ea 0x23040d34019803a 0x7ec0d980cf0d4e 0xec400c80030926) (w 0x69a00cc03b003a 0x4dc06b861901de 0x7ec011816104ca 0xec00c80030926))) (q (q (w 0x7c1148180803f 0x125402e40198032 0x6600e8019003f 0x101c24c85150161) (w 0x6544638b5d0f26 0x15dc0248a9b0cd6 0xba447582d70c8e 0x2e72018c1fd0656)) (q (w 0x35c011880f026e 0x15dc335879f0e86 0x2244174864711ae 0x7d400188e90062) (w 0x8e01d8019004a 0x266c47381b309b9 0x15dc335879f0e66 0xc0fa864711ae))))) (q (q (q (q (w 0x8c453802511d2 0xc601d82850032 0x6401188a700be 0x5440048274807f) (w 0x1fbc26c831311de 0xfc039808101ae 0x229c018889101ee 0x23a400186a90046)) (q (w 0x229a004c0250032 0x235c2bb800300ae 0x940fa801911d2 0x8c03d825e8047) (w 0x6400488f111ae 0x42c3e740238076 0x239c044829311de 0x19ac3cd87871336))) (q (q (w 0x39400181f50c8e 0x235c2bb80090046 0xe012801911d2 0x235c001828704bd) (w 0xe01d80090032 0x3f4094820d0e3d 0xb5c3238331104a 0x1e7c3a182e90cde)) (q (w 0x242004c7951262 0x3641544019818a 0xaac00c80cd0092 0x2dfc2438907053a) (w 0x8e0018025018a 0x11fc03184c504c9 0x1bcc3ca866f025e 0x15a018c46d0f3e)))) (q (q (q (w 0xc01280c516fe 0x12624b81e6807f 0x1e7c39989bd00e9 0x191c3358049092e) (w 0x8c01280c516fe 0x36440240578006 0x30dc3f2819900bf 0xc011803f113a)) (q (w 0xcc40048b5c807f 0x191c174868d080e 0x1e54498866f1726 0xfc4de821d00be) (w 0x251c3cf8733039e 0x2dfc323866b0f26 0x340118025018a 0x260018057090e))) (q (q (w 0x22cc64786890379 0x24444817f0062 0x8c02b81fb00fe 0x3145bf86470cd6) (w 0x2362004c0250006 0x30dc47140238232 0xec00180251096 0x2dd448240318aee)) (q (w 0xfc0518030807f 0x2400180250146 0xec01188e28063 0xc400685710aee) (w 0x11dc0048003090e 0xa1401280c516fe 0x1fc0fd40238006 0x364406403f8006)))))))) (q (q (q (q (q (q (q (w 0x15dc0118057807e 0xc2438031001a 0xec32c40238012 0x8c01280090063) (w 0x22ac2bb81e68047 0x24011802500bf 0x1862a882968047 0x50c03080d91025)) (q (w 0x2401280030a32 0xe446c40618046 0x15dc012803f1096 0xe60018487001a) (w 0x2ac39d855104dd 0x3145bf8039005e 0x3419582e9004a 0x15dc02b8003090e))) (q (q (w 0xc2438061001a 0x9401880230012 0x24012805f0012 0x8c01d85d68047) (w 0xc06280250012 0x2dfc19e82bc8013 0xc1428025018a 0x8c12f880c8047)) (q (w 0x1e7c399803b01b2 0x3145bf86470cd6 0x8e28980250006 0x173a017c07d0005) (w 0x94011803b0202 0x18c0ba40238012 0x11b406c82f5101a 0x19bc24b803b014a)))) (q (q (q (w 0x8e00480030046 0x6601180190005 0x940628b7f03e1 0x36440c40238006) (w 0x12ec0fd40318006 0xc600180230062 0xbc00180d90fb5 0x84c0568254805f)) (q (w 0x8c4ad8003005e 0x19ac3cf86f30062 0x940628b7f0c8e 0x47c0ff40238006) (w 0x15c42bb83ff004a 0xd940018487001a 0xffc00988d8804b 0x8c2bb83650ae2))) (q (q (w 0x940018487001a 0x6fc156400d8046 0x3142438019001a 0x24a006c0090006) (w 0xc006846d008e 0x4e289800d00f2 0x3740d980d30ef1 0x3400988930012)) (q (w 0xe00180df0006 0x374125400980b6 0x203c00e8818801b 0x3415f4013801a) (w 0x8e00681468033 0x96006803b0a41 0x9400e804d01f5 0x6401d80231a3e))))) (q (q (q (q (w 0x19ac3cd87870f3e 0x34072864709b6 0x9600680bc8033 0x34012801d0295) (w 0x7a012c01906ca 0x341b282810582 0x253200cc019004a 0xba419481a10766)) (q (w 0x1bcc00688a703b6 0x19ac3ca89310f3e 0x7e14280030c8e 0x3b4012c02d0f81) (w 0x2bc2d18bbb01ea 0x28040c180010136 0xbb402283270642 0x1ccc0ed817705d2))) (q (q (w 0x1e54498879f0de6 0x1a1c00186470cd6 0x1a430c4001850a 0x201c0aa80f5196a) (w 0xa3c3f3402d91aa 0x16ec098402f83f6 0x46c19c802f0426 0x1c6c37982d71442)) (q (w 0x43cf8733050a 0x24c40b68023003e 0xc323866b0f2a 0xbe00684db0032) (w 0x32d4090802b0049 0xbc403815501ea 0x7c000812f005a 0x1bcc3998285046a)))) (q (q (q (w 0x1e54498816d0f3e 0xc32384db0cd6 0x3401181fb0032 0x3424a88908003) (w 0x6000801f80ea 0x203a012c03b1019 0x5c00a84d3021e 0x12015c00d0da6)) (q (w 0xbd43f784c50e16 0x19bc01588ef0116 0xa14399879302ba 0x23ac01181fb046a) (w 0x19ac3cf86f3024a 0xec46b80030c8e 0x56c20a4005801a 0x22c17a82c5054e))) (q (q (w 0x14479804f0d96 0x1bcc092803b11ae 0xd94323866b0f3e 0x16006802303f6) (w 0x38400ac0150049 0x235401181fb092a 0x191c335879f0e66 0xa3c3f6402b800a)) (q (w 0x2bc28e402d8076 0x1bcc16b82130262 0x1ccc00182850e36 0x1254016402f8f3e) (w 0x300a016c1fb005e 0x2d1c59684af09a6 0x24c4015802d165e 0x1e1c3c989470f2a)))))) (q (q (q (q (q (w 0x5ac323866b0f36 0xae002802303f6 0x1b4c00b817b00b1 0x1254002401781c2) (w 0x3426d80190002 0xac01181fb002e 0x3426d80190002 0x104c1e287ec802f)) (q (w 0x54c46d822f05fe 0x12540b580590d96 0x1ccc510831f0e16 0xac002879f0de6) (w 0x191c33580170be6 0x401181fb0006 0x7c00c800d09b6 0x3404488ee8003))) (q (q (w 0x340a381fa800b 0x25c019850e802f 0x40b080c1031e 0x5c00688f10986) (w 0x2e6c68887988033 0x2dc01e80a6803f 0x1bcc4a3801f015a 0x1e7c3c987cf02b2)) (q (w 0x66433580090026 0xc16b86470c96 0x1447884c311d6 0x643f782e70a26) (w 0x160068017050e 0x88c08e821716d1 0x270436188d3022a 0x130c044800511e6)))) (q (q (q (w 0x23c400080170a26 0xecc2874005801a 0x5c3f7818f0027 0x7d200bc00d0002) (w 0x3400183b7027a 0x2b42098b688033 0x203c04781590bea 0x6640d684af096a)) (q (w 0x1d0c00282f5118e 0x19ac3c989470f3e 0x243e784610c8e 0x7ec00b803b0032) (w 0x7e00688ef0046 0x32340ad81690fbd 0x1f3c00f88f30d8e 0x5c01d80190012))) (q (q (w 0x34477802303f6 0x40f682208013 0x340018259002e 0x4c2a540198012) (w 0x26a451281830b52 0x4ec11040138c8e 0x18840fa853b0026 0x2412c80190c46)) (q (w 0xbd4000800d0006 0x3da002c005002e 0x3400288a7028e 0x260c080058002) (w 0x6a009c4c504ad 0x24000818f0766 0x1f7c11c800e802f 0x7aa00cc6c7029e))))) (q (q (q (q (w 0x5e002803b002e 0x80c06d806901d9 0x7402e401b81a2 0x2d4c0c5401f800a) (w 0x12d4047811102ae 0x1d0c0c888c7035a 0x19ac3c989470f3e 0xc32380050c9e)) (q (w 0x8b446d402b85ea 0x13d42e2800f011a 0x1ae435b80ad0392 0x19b4014829f0e4e) (w 0x27c3ba82190c4e 0xc7c196824d0dca 0x9409581ed0646 0x1e7c37986c70086))) (q (q (w 0x24c412287930ee2 0xac02c8663003a 0xbd400480e303ce 0x19ac3ca8017003e) (w 0xc32380050c9e 0x9200fc2950002 0x412c81ed01ae 0xc3278017003e)) (q (w 0x35c0054017800a 0x1040b580590036 0x7c2f9801703ce 0x600480050002) (w 0x260b484610031 0x600284950001 0x15fc006803b01f5 0x7f2002c0030002)))) (q (q (q (w 0xc000857f001a 0x230400a81e68017 0x2a6409e805903de 0x15e42be803b15d2) (w 0x42bf800500ba 0x8c0fd800b0006 0xbfc05f4015801a 0x1fb425780130182)) (q (w 0x2c32382311576 0x1d407181e705d2 0x1402e857d002a 0x2a64574813d00b2) (w 0x3401181fb0076 0x1600180010afe 0x9400a80d700e9 0xc000857f000a))) (q (q (w 0x31c102827c8003 0x42001c0010402 0x40068035003a 0x2e07380fe800b) (w 0x3c076849b144d 0x4241008173016a 0x42001c0c70006 0x4fc00140118002)) (q (w 0xe00082610002 0x78a009c1850022 0x85407680530096 0xe8c148831b0766) (w 0x156c158828f016a 0x1434380c7056a 0x4c0fd8001027e 0x9c2009c001004e))))))) (q (q (q (q (q (q (w 0x2a643f6853b0792 0x11b401d856f0afe 0x272a00ac0010212 0x18b400a8b5d09be) (w 0x14100866f0c8a 0x4c4cd832b0002 0x1c200ac0490076 0x6942e882bb0516)) (q (w 0x1ccc20d860303ee 0x19bc3cf8743041a 0x19ac3ca89310656 0x5e32b857f0c8a) (w 0xd840b084c512cd 0x24c44a38017006e 0x1e543c984d30e86 0x19ac0078b5d0f3e))) (q (q (w 0x19141f084130afe 0x3447588e711ae 0x28400286870656 0x4c32b86a9056e) (w 0x400a803b018e 0x5400688a6802b 0xa0c0c182b2802b 0x1c840cf89e703a2)) (q (w 0x83416e82df0456 0x1ccc38989310c86 0x1e7c3ca860b0e86 0x284301866b0b36) (w 0xcac32b866f056e 0x31da00bc0010c8a 0x32409983790c66 0x14ec2b780b9098a)))) (q (q (q (w 0x6e000803b1532 0x51412081d70f99 0x14bc25789e90d06 0x8c4012815509fe) (w 0x8ec00d87ed15c6 0x5c2bf8a990bb6 0xec34385f30896 0x104c1f0800f0836)) (q (w 0x40028645018e 0xb7c21d86008037 0x1e1c1b88bf50186 0x1e7c3cd82590e86) (w 0x5c26984e10b9a 0x2ba45ae86030cd6 0x1a1c322801b0dae 0x195c35482b70142))) (q (q (w 0xf84007841b0076 0x6140fd80c70826 0x5e000832b000a 0x5400b849503cd) (w 0x5600080270026 0x23ca00bc03b0131 0xb143dd816f0032 0x36447940198002)) (q (w 0x20a400dc2a90086 0xaac322801905de 0xf84007844b004e 0x4e400d40198002) (w 0x5c15684130032 0x15fc01382ab018e 0x14322803b0586 0x5f400340198002))))) (q (q (q (q (w 0x18a4145828d020e 0x32cc01081cb0c4e 0x1c4c39982af07fa 0x1dc43ca89310f3e) (w 0x19142bf866b0f26 0xaac14c82590ca2 0xa22003c001004e 0x13140ce81f30796)) (q (w 0x50416281d50b52 0x15fc002807700aa 0xaac12c803b0586 0x3c2f2853b004e) (w 0x197c1f080c70826 0x6e000800d11e6 0x1a3426483270ce5 0x14bc1b084af150a))) (q (q (w 0x6c3e7826d02c6 0x34479810302b6 0x3c20d80070542 0x5c15683e10826) (w 0x1e1c00c829904b2 0x1e6c3a187131262 0x15fc335879f0f2a 0xadc05082ab0586)) (q (w 0x191401d8027018e 0x1e0008651000a 0x3600a80130926 0x9454c81390f99) (w 0x1914021813d0012 0x9c01d88a5000a 0xecc60940098002 0x60c0288025019e)))) (q (q (q (w 0xff465981c71446 0x31c343854f034a 0x9c45288e104b2 0x19ac3cf87130e66) (w 0x14322803b15d2 0x2a1200bc0010ca2 0x2841948c5d0312 0x663cf8743056e)) (q (w 0xa2432081bb0015 0x3c26283790572 0x14ec1f080c70826 0x2952005c0010cbe) (w 0x2a143e6831f010e 0x2c3f68ae30bce 0x640128155148e 0x5c46d865f0bca))) (q (q (w 0x2384335879f0e86 0x229427e800915d2 0x9c343805911ba 0x194400286450076) (w 0x104c0078007090e 0x125400083e1018e 0x54003800d03f6 0xa8c03a40078026)) (q (w 0x4424a8001027e 0x12ac65440038006 0x403a80098076 0xde456f852c8017) (w 0x434381a3053a 0x14236816f01be 0xc005825f0afe 0xe00380110002)))))) (w 0x16001800701d1 0x1424a80010011 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h76 h92 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2534202 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3963,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z332,Z4045,Z332,Z332⟩,Z1232,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨⟨Z648,Z4149,Z648,Z648⟩,Z1533,Z2418,Z3465⟩,⟨(R u85 (R u65 Z875 65) 85),Z1647,(R u114 Z2674 114),Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1311 u28 28),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨Z719,Z1554,Z2469,Z3563⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4004,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1182,Z2031,(R u121 Z2944 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4086,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R (R Z1366 u11 11) u28 28),(R u106 Z2366 106),Z3292⟩,⟨Z786,Z1574,(R u114 Z2583 114),Z3618⟩,⟨Z984,Z1798,(R u114 Z2797 114),Z3899⟩⟩,⟨⟨⟨Z177,Z4024,Z177,Z177⟩,Z1215,Z2057,(R u121 Z3037 121)⟩,⟨⟨(R u75 Z550 75),Z4110,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1506,Z2394,Z3321⟩,⟨(R u76 Z816 76),Z1600,Z2639,Z3756⟩,⟨Z1034,Z1867,Z2841,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z1932 101),Z2903⟩,⟨⟨Z336,Z4050,Z336,Z336⟩,(R u57 Z1245 57),(R u44 Z2175 44),(R Z3179 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4154,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1540,Z2427,Z3495⟩,⟨(R Z906 u50 50),(R Z1654 u92 92),Z2680,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1319,(R u101 Z2320 101),Z3211⟩,⟨Z728,Z1559,Z2476,Z3572⟩,⟨Z954,(R u106 Z1753 106),Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z2044,(R u57 Z2953 57)⟩,⟨⟨(R u106 Z503 106),Z4094,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1449 21),Z2371,Z3299⟩,⟨Z793,Z1583,(R (R u114 Z2591 114) u122 122),Z3661⟩,⟨Z990,Z1808,Z2813,Z3904⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4030,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1219,Z2064,(R u121 Z3041 121)⟩,⟨⟨(R u75 Z557 75),Z4126,(R u75 Z557 75),(R u75 Z557 75)⟩,Z1513,Z2400,Z3328⟩,⟨(R u76 Z821 76),(R Z1627 u28 28),Z2644,Z3762⟩,⟨(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),Z2851,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2908⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,(R u121 Z1268 121),(R u44 Z2228 44),(R Z3184 u64 64)⟩,⟨⟨Z684,Z4160,Z684,Z684⟩,Z1544,Z2434,Z3512⟩,⟨(R u114 Z924 114),(R Z1658 u92 92),(R u114 Z2689 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,(R (R Z1338 u92 92) u122 122),Z2339,(R Z3235 u64 64)⟩,⟨(R u75 Z768 75),Z1563,(R Z2484 u108 108),Z3578⟩,⟨Z969,(R u114 Z1757 114),(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1195,Z2048,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4100,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u85 Z1478 85),Z2379,Z3306⟩,⟨(R u76 Z808 76),Z1587,Z2601,Z3670⟩,⟨(R Z1011 u28 28),Z1814,Z2824,Z3909⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,Z1224,(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4131,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1517,Z2406,Z3337⟩,⟨Z830,(R (R Z1631 u28 28) u64 64),(R u60 Z2652 60),Z3784⟩,⟨(R u21 Z1049 21),(R u101 Z1892 101),Z2858,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,Z1282,(R u37 Z2278 37),Z3199⟩,⟨⟨Z709,Z4167,Z709,Z709⟩,Z1548,(R u44 Z2448 44),Z3521⟩,⟨(R u114 Z929 114),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u106 Z492 106),Z4080,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1362 u11 11) u28 28),(R u106 Z2356 106),Z3260⟩,⟨Z779,Z1570,(R Z2511 u50 50),Z3613⟩,⟨Z980,Z1782,Z2793,Z3886⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4019,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1200,Z2052,(R u57 Z3013 57)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4105,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,(R u85 Z1490 85),Z2388,(R Z3315 u124 124)⟩,⟨Z812,Z1595,Z2619,Z3722⟩,⟨Z1016,Z1845,Z2837,Z3917⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4040,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1228,(R u106 Z2150 106),(R u121 Z3132 121)⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,Z1527,Z2413,Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),Z1640,(R u60 Z2656 60),Z3817⟩,⟨(R u85 Z1062 85),(R u101 Z1898 101),Z2866,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),(R u37 Z1908 37),Z2887⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,Z1235,(R (R u106 Z2168 106) u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z665 u69 69),Z4150,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1537,Z2420,Z3467⟩,⟨Z883,Z1648,(R u114 Z2676 114),Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4066,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1312 u28 28),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨Z720,Z1556,Z2470,Z3564⟩,⟨Z944,(R u106 Z1749 106),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,Z2033,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z499 76),Z4089,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u75 Z1379 75),(R u106 Z2367 106),Z3293⟩,⟨Z787,Z1577,(R u114 Z2586 114),Z3619⟩,⟨Z985,Z1799,Z2803,Z3900⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4025,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1216,Z2059,(R u121 Z3038 121)⟩,⟨⟨(R u75 Z554 75),Z4112,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1507,Z2395,Z3322⟩,⟨Z818,Z1605,Z2641,Z3758⟩,⟨(R Z1036 u92 92),(R Z1868 u108 108),Z2842,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u101 Z1933 101),Z2904⟩,⟨⟨Z346,Z4051,Z346,Z346⟩,(R u57 Z1248 57),(R Z2196 u11 11),(R Z3180 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1541,Z2428,Z3501⟩,⟨Z920,(R Z1655 u92 92),Z2683,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1331,(R u101 Z2322 101),(R Z3232 u64 64)⟩,⟨(R Z747 u11 11),Z1560,Z2477,Z3574⟩,⟨Z956,(R u114 Z1754 114),Z2767,Z3876⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4010,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1191,Z2045,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u106 Z504 106),Z4095,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1462 21),(R u106 Z2372 106),Z3300⟩,⟨Z797,Z1584,(R (R u114 Z2592 114) u122 122),Z3663⟩,⟨Z992,Z1810,Z2814,Z3905⟩⟩,⟨⟨⟨Z183,Z4032,Z183,Z183⟩,Z1221,(R u57 Z2080 57),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u75 Z558 75),Z4127,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1514,Z2401,Z3330⟩,⟨(R u76 Z822 76),(R (R Z1628 u28 28) u64 64),Z2645,Z3763⟩,⟨(R Z1040 u92 92),(R u101 Z1889 101),Z2852,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2909⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,(R u121 Z1271 121),(R u60 (R u44 Z2229 44) 60),Z3187⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,Z1545,Z2435,Z3515⟩,⟨(R u114 Z925 114),Z1659,Z2692,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4077,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1339 u122 122),Z2345,(R Z3236 u64 64)⟩,⟨(R u75 Z769 75),Z1565,Z2485,Z3579⟩,⟨Z970,(R u114 (R u106 Z1758 106) 114),(R u114 Z2790 114),Z3882⟩⟩,⟨⟨⟨Z151,Z4016,Z151,Z151⟩,Z1196,Z2049,(R u57 Z3010 57)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4101,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u85 Z1481 85),Z2382,Z3310⟩,⟨(R u76 Z809 76),Z1588,Z2615,Z3689⟩,⟨(R Z1013 u28 28),Z1817,Z2829,Z3913⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4036,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1225,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z602 76),Z4132,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1518,Z2409,Z3339⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1632 u28 28) u64 64),Z2653,Z3787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2859,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),Z1958,(R u57 Z2915 57)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1288,(R u101 Z2304 101),Z3200⟩,⟨Z713,Z1550,(R Z2459 u64 64),Z3522⟩,⟨Z930,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3862⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u85 Z1168 85),Z2025,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z495 106),Z4083,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1363 u28 28),Z2358,Z3261⟩,⟨Z780,Z1571,(R u121 (R u114 Z2516 114) 121),Z3614⟩,⟨Z981,Z1788,Z2794,Z3896⟩⟩,⟨⟨⟨Z174,Z4020,Z174,Z174⟩,Z1201,Z2054,(R u57 Z3014 57)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4107,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1496,Z2389,(R Z3316 u124 124)⟩,⟨Z813,Z1597,Z2625,Z3724⟩,⟨Z1021,Z1854,Z2838,Z3940⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,(R u106 Z2161 106),(R u121 Z3137 121)⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1529,Z2414,Z3408⟩,⟨(R u85 (R u65 Z862 65) 85),Z1641,(R u60 Z2664 60),Z3820⟩,⟨(R u85 Z1064 85),(R u101 Z1901 101),(R Z2880 u64 64),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1073 85),(R u37 Z1909 37),Z2888⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u57 Z1239 57),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3155⟩,⟨⟨(R Z666 u69 69),Z4152,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1538,Z2424,Z3488⟩,⟨Z894,Z1652,(R u114 Z2677 114),Z3828⟩⟩,⟨⟨⟨Z61,Z3985,Z61,Z61⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4067,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1313,(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨Z723,Z1557,Z2471,Z3566⟩,⟨Z945,(R u114 Z1750 114),(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,Z2042,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4090,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1389 u92 92),(R u106 Z2368 106),Z3294⟩,⟨Z791,Z1580,(R (R u114 Z2588 114) u122 122),Z3620⟩,⟨Z988,Z1800,Z2806,Z3901⟩⟩,⟨⟨⟨Z180,Z4027,Z180,Z180⟩,Z1217,Z2060,(R u121 Z3039 121)⟩,⟨⟨(R u75 Z555 75),Z4113,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1511,Z2398,Z3325⟩,⟨Z819,Z1606,Z2642,Z3760⟩,⟨(R Z1037 u92 92),(R Z1869 u108 108),Z2849,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2906⟩,⟨⟨(R Z352 u69 69),Z4052,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u75 Z2214 75),(R Z3181 u64 64)⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1542,Z2430,Z3508⟩,⟨(R u114 Z922 114),Z1656,(R u114 Z2685 114),Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2929 57)⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R (R Z1336 u92 92) u122 122),Z2325,(R Z3233 u64 64)⟩,⟨(R Z749 u11 11),Z1561,(R Z2482 u108 108),Z3575⟩,⟨Z957,(R u114 (R u106 Z1755 106) 114),Z2768,Z3879⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4013,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1193,Z2046,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u106 Z505 106),Z4096,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1470,(R u106 Z2373 106),Z3304⟩,⟨(R u76 Z804 76),Z1585,(R (R u114 Z2593 114) u122 122),Z3665⟩,⟨Z993,Z1811,Z2815,Z3906⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4033,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1222,(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨⟨(R u75 Z564 75),Z4128,(R u75 Z564 75),(R u75 Z564 75)⟩,Z1515,Z2402,Z3331⟩,⟨Z823,(R (R Z1629 u28 28) u64 64),Z2646,Z3764⟩,⟨(R Z1041 u92 92),(R u101 Z1890 101),Z2855,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2910⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,(R u121 Z1274 121),(R u60 (R u44 Z2231 44) 60),Z3192⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,Z1546,Z2439,Z3517⟩,⟨(R u114 Z927 114),(R u37 (R u1 Z1672 1) 37),(R Z2698 u124 124),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z488 76),Z4078,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1340 u92 92) u122 122),Z2349,Z3258⟩,⟨Z774,Z1566,(R Z2486 u108 108),Z3596⟩,⟨Z971,Z1765,(R u114 Z2791 114),Z3883⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,Z1197,Z2050,(R u57 Z3011 57)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4102,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u85 Z1482 85),Z2385,(R Z3311 u124 124)⟩,⟨(R u76 Z810 76),Z1589,Z2616,Z3716⟩,⟨(R Z1014 u28 28),Z1818,Z2830,Z3914⟩⟩,⟨⟨⟨Z190,Z4037,Z190,Z190⟩,Z1226,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4134,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1519,Z2411,Z3341⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2654,Z3810⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2863,Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3981,Z35,Z35⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u57 Z2916 57)⟩,⟨⟨(R Z429 u11 11),Z4063,(R Z429 u11 11),(R Z429 u11 11)⟩,(R Z1309 u28 28),(R u101 Z2307 101),Z3204⟩,⟨Z715,Z1551,Z2464,Z3524⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3863⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u85 Z1169 85),Z2028,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z496 76),Z4084,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1364 u11 11) u28 28),(R u106 Z2361 106),Z3262⟩,⟨Z781,Z1572,(R u114 Z2579 114),Z3615⟩,⟨Z982,Z1796,Z2795,Z3897⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4021,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1202,Z2055,(R u57 Z3015 57)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4108,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1500,Z2390,Z3317⟩,⟨(R u76 Z814 76),Z1598,Z2626,Z3742⟩,⟨Z1022,(R Z1865 u108 108),Z2839,Z3941⟩⟩,⟨⟨⟨Z308,Z4043,Z308,Z308⟩,Z1230,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z645,Z4139,Z645,Z645⟩,Z1530,Z2416,Z3412⟩,⟨(R u85 (R u65 Z868 65) 85),Z1642,(R u60 Z2665 60),Z3821⟩,⟨(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),Z2901⟩,⟨⟨Z335,Z4049,Z335,Z335⟩,(R u57 Z1242 57),Z2170,Z3158⟩,⟨⟨(R Z668 u69 69),Z4153,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1539,Z2425,Z3491⟩,⟨Z897,(R Z1653 u92 92),Z2679,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4069,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1314 u28 28),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨Z724,Z1558,Z2475,Z3570⟩,⟨Z946,(R u114 (R u106 Z1752 106) 114),(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4008,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1189,Z2043,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4092,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1447,Z2369,Z3298⟩,⟨Z792,Z1582,(R (R u114 Z2589 114) u122 122),Z3651⟩,⟨Z989,Z1801,Z2811,Z3903⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4029,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1218,Z2061,(R u121 Z3040 121)⟩,⟨⟨(R u75 Z556 75),Z4124,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1512,Z2399,Z3327⟩,⟨(R u76 Z820 76),Z1614,Z2643,Z3761⟩,⟨Z1038,(R Z1870 u108 108),Z2850,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2907⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,(R u121 Z1265 121),(R Z2217 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z677,Z4159,Z677,Z677⟩,Z1543,Z2432,Z3510⟩,⟨Z923,(R Z1657 u92 92),(R u114 Z2686 114),Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,(R (R Z1337 u92 92) u122 122),Z2329,(R Z3234 u64 64)⟩,⟨(R u75 Z756 75),Z1562,(R Z2483 u108 108),Z3577⟩,⟨Z968,(R u106 Z1756 106),(R Z2776 u50 50),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,Z2047,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4099,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u85 Z1475 85),(R u106 Z2374 106),Z3305⟩,⟨Z807,Z1586,Z2594,Z3668⟩,⟨Z995,Z1813,Z2823,Z3908⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4034,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1223,(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4129,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1516,Z2404,Z3333⟩,⟨Z827,(R Z1630 u64 64),Z2647,Z3769⟩,⟨(R u21 Z1044 21),(R u101 Z1891 101),Z2856,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z2911⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R u121 Z1280 121),(R u60 (R u44 Z2240 44) 60),Z3198⟩,⟨⟨Z707,Z4164,Z707,Z707⟩,Z1547,(R u44 Z2440 44),Z3519⟩,⟨(R u114 Z928 114),(R u37 (R u1 Z1677 1) 37),Z2700,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),Z2009,(R u121 Z2939 121)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4079,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1341,(R Z2351 u42 42),Z3259⟩,⟨Z777,Z1569,(R Z2487 u108 108),Z3610⟩,⟨Z972,Z1773,(R u114 Z2792 114),Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4018,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1199,Z2051,(R u57 Z3012 57)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4104,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u85 Z1487 85),Z2386,(R Z3312 u124 124)⟩,⟨Z811,Z1592,Z2618,Z3719⟩,⟨(R Z1015 u28 28),(R u44 Z1827 44),Z2832,Z3916⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4038,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,(R u106 Z2148 106),(R u57 Z3118 57)⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,Z1520,Z2412,Z3351⟩,⟨(R u21 (R u1 Z847 1) 21),Z1636,(R u60 Z2655 60),Z3816⟩,⟨(R u85 Z1061 85),(R u101 Z1896 101),Z2865,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4064,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R Z1310 u28 28),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨Z718,Z1553,Z2465,Z3525⟩,⟨Z941,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2030,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z497 76),Z4085,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1365 u11 11) u28 28),(R u106 Z2362 106),Z3263⟩,⟨Z785,Z1573,(R u114 Z2580 114),Z3616⟩,⟨Z983,Z1797,(R u114 Z2796 114),Z3898⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4022,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1213,Z2056,(R u121 Z3036 121)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4109,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,Z1504,Z2392,Z3318⟩,⟨(R u76 Z815 76),Z1599,Z2627,Z3752⟩,⟨Z1028,(R Z1866 u108 108),Z2840,Z3942⟩⟩,⟨⟨⟨Z309,Z4044,Z309,Z309⟩,Z1231,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,Z1532,Z2417,Z3418⟩,⟨(R u85 (R u65 Z873 65) 85),Z1646,(R u60 Z2667 60),Z3823⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R Z2884 u64 64),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2742546 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16913358972) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 1540278906820018198) (lf 3293509)) (node (lf 927828394321764486) (lf 11363716799950764670996) (lf 127558718357668) (lf 3309953)) (node (lf 1269787) (lf 106115557171377) (lf 16040714415) (lf 15771877406)) (node (lf 123705863938193) (lf 7315529805) (lf 3252619) (lf 12885737536))) (node (node (lf 10000343173) (lf 15906218125) (lf 68725987057693) (lf 3473751)) (node (lf 15944596496403) (lf 106115288703129) (lf 62129454243881) (lf 85772107743256)) (node (lf 51129237069845) (lf 55530236715013) (lf 1085498367919587504) (lf 983075)) (node (lf 55528894308389) (lf 5436465223) (lf 3375385) (lf 1925187))) (node (node (lf 7305658333200028598407) (lf 62126769446957) (lf 1826911) (lf 3457383)) (node (lf 12147990677) (lf 68723839311925) (lf 131957033566408) (lf 131951596797976)) (node (lf 86441664369572614550765582) (lf 98530627489893313900199942) (lf 8389566517) (lf 105565196386356)) (node (lf 1368103) (lf 62127843418185) (lf 3457321) (lf 138551887888456))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 12986944728738600452128) (lf 3252619)) (node (lf 83573018345606) (lf 139101174472877) (lf 132507057823949) (lf 15771861020)) (node (lf 35736342732817) (lf 14027399305) (lf 8389599329) (lf 13422362678)) (node (lf 10920940888539839889416) (lf 132506252353737) (lf 3408183) (lf 15301656676)))) (node (node (node (lf 1597573) (lf 1925295) (lf 1646745) (lf 3408201)) (node (lf 6493974569610265067656) (lf 103366442524836) (lf 56631493189671) (lf 92368640737296)) (node (lf 87421711769747) (lf 106115490054304) (lf 7584211025) (lf 11274616867)) (node (lf 123708011454617) (lf 7315628109) (lf 3350935) (lf 12885884992))) (node (node (lf 11074183301) (lf 7449485359) (lf 16980353243) (lf 3318163)) (node (lf 29138736029701) (lf 105565532782744) (lf 66528037642341) (lf 98966247473176)) (node (lf 103914386186381) (lf 15369576645) (lf 958563) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 5302181903) (lf 3522841) (lf 983107))) (node (node (lf 22541666164741) (lf 91882494582086001678942224) (lf 52232909938719) (lf 3195245)) (node (lf 30238247673875) (lf 68723570810925) (lf 876643) (lf 10469269532)) (node (lf 1318945) (lf 1646665) (lf 8255135803) (lf 12080300084)) (node (lf 56627600613383) (lf 62127843385361) (lf 3244331) (lf 876630))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 1013431976714698912) (lf 3449251)) (node (lf 1261025489527685140) (lf 139100905971869) (lf 139104127590605) (lf 10603487262)) (node (lf 53330676293657) (lf 1695949) (lf 8389402689) (lf 835638)) (node (lf 128104984289445) (lf 8855378520966094717072) (lf 3211583) (lf 15301804132)))) (node (node (node (lf 106662426886276) (lf 4094042157) (lf 6376087579) (lf 3195211)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 13208364209916567142438) (lf 13087408144)) (node (lf 120407060603027) (lf 565315) (lf 111225344864161882050265136) (lf 1597475)) (node (lf 303139) (lf 14027432077) (lf 3547567) (lf 704579))) (node (node (lf 4764803079) (lf 7449468943) (lf 15101304989) (lf 3514795)) (node (lf 99516071190675) (lf 12685107355) (lf 66528037642313) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 15369543813) (lf 811091) (lf 123156577386536)) (node (lf 99517145063557) (lf 14027448463) (lf 3522847) (lf 13422477384))) (node (node (lf 40133852274697) (lf 132503030849705) (lf 123710025097375) (lf 3285391)) (node (lf 30238247673863) (lf 139101174472891) (lf 1941613) (lf 105563585773596)) (node (lf 18144022437905) (lf 12101424440460528091144) (lf 114852565098911132447113276) (lf 12080472116)) (node (lf 88859811084653856798556166) (lf 132505178595529) (lf 3211569) (lf 16912449622))) (node (node (lf 1171471) (lf 3959873587) (lf 107598678076773038304280612) (lf 3187075)) (node (lf 10805780631) (lf 35738356244535) (lf 9298226494919463764140) (lf 105563719991326)) (node (lf 106113677910169) (lf 1695939) (lf 7584096321) (lf 983094)) (node (lf 8560118009301034123428) (lf 1810629) (lf 3350935) (lf 16107044966)))) (node (node (node (lf 4630585349) (lf 12684992677) (lf 122060556427418) (lf 3178833)) (node (lf 82814444134824463330082835) (lf 1396149973036711958) (lf 57731273498697) (lf 9664512016)) (node (lf 837756402579759250) (lf 1614019) (lf 132507191877809) (lf 15301640227)) (node (lf 1351717) (lf 14832738445) (lf 3358995) (lf 15301640259))) (node (node (lf 4765048839) (lf 1071953480082833550) (lf 16980353229) (lf 3457381)) (node (lf 10537345173) (lf 33539064504349) (lf 132506789388489) (lf 125354526933016)) (node (lf 1302559) (lf 56630687899719) (lf 8389599349) (lf 131952670539816)) (node (lf 125906229436549) (lf 16040714383) (lf 3211559) (lf 13422649416))) (node (node (lf 92918464454791) (lf 106114751766697) (lf 1008928926708908190) (lf 3539313)) (node (lf 47832446984211) (lf 106115557138605) (lf 68726792429613) (lf 123155772080156)) (node (lf 53330676293663) (lf 14027399365) (lf 16980345020) (lf 138550545711156)) (node (lf 1384489) (lf 132505178579145) (lf 3473717) (lf 15772418144))) (node (node (lf 113809185431687) (lf 11363464594523139899412) (lf 130307766132901) (lf 3391869)) (node (lf 10805780617) (lf 11732417495893935505438) (lf 13503521126143666798638) (lf 10603905054)) (node (lf 88521223381137) (lf 1925339) (lf 3162371) (lf 109964048269376)) (node (lf 8560118009301034107016) (lf 47834326425623) (lf 3547567) (lf 16108052592))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107110512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 1540282755446259734) (lf 3342661)) (node (lf 927837191354310790) (lf 103916265447573) (lf 129757741613220) (lf 3342721)) (node (lf 32437673631771) (lf 106115557105825) (lf 1080995317913600174) (lf 131951999451166)) (node (lf 123708011454621) (lf 6241755205) (lf 3260675) (lf 12885778496))) (node (node (lf 11074084997) (lf 1433647) (lf 15101305051) (lf 3490135)) (node (lf 29138736029715) (lf 101716973658265) (lf 66527500755017) (lf 86871619387416)) (node (lf 85837127663781805736280076) (lf 11953832472922519257092) (lf 1085498367919390896) (lf 16912449571)) (node (lf 55528088969221) (lf 6376005711) (lf 3408153) (lf 1597547))) (node (node (lf 1122313) (lf 35737416572945) (lf 53332690034775) (lf 3506535)) (node (lf 12147925125) (lf 35738221912093) (lf 128108407095464) (lf 10201530392)) (node (lf 999887088878043286) (lf 98531217785703672605851654) (lf 7852564533) (lf 12080144436)) (node (lf 30239724216359) (lf 53331750395921) (lf 3522857) (lf 15033172054))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 15101321425) (lf 3375481)) (node (lf 86871620378758) (lf 139101174472861) (lf 132507057823917) (lf 131951865233436)) (node (lf 53328528777233) (lf 15638012041) (lf 8389599297) (lf 704566)) (node (lf 10920940892388331929608) (lf 132505178546321) (lf 3473719) (lf 15301697636)))) (node (node (node (lf 1204359) (lf 128655344124076) (lf 15034024088) (lf 3457353)) (node (lf 7674566190327676371080) (lf 103366442524820) (lf 13208364209916567371846) (lf 98965710602256)) (node (lf 102815008792731) (lf 106115489988768) (lf 7584210993) (lf 12080021539)) (node (lf 123708011454609) (lf 14027432133) (lf 3416479) (lf 138551351017536))) (node (node (lf 13221798021) (lf 4228243495) (lf 14832853149) (lf 3375457)) (node (lf 29139004465157) (lf 1531963) (lf 62129454227529) (lf 10200989720)) (node (lf 103914654638229) (lf 13490495621) (lf 958547) (lf 13087604776)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3293467) (lf 1597560))) (node (node (lf 40133852209157) (lf 91882494649641645491191824) (lf 52232641437727) (lf 3309933)) (node (lf 47830433718291) (lf 68723570810909) (lf 1007723) (lf 92369446043676)) (node (lf 18144022470681) (lf 40136939708425) (lf 13946297033705294348346) (lf 123157382692916)) (node (lf 56628540203047) (lf 62128917192721) (lf 3260715) (lf 1925206))) (node (node (lf 112710479126669) (lf 3691421747) (lf 6913040483) (lf 3473785)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 139104127590573) (lf 92369580261406)) (node (lf 88521357631633) (lf 1679555) (lf 8121098337) (lf 876598)) (node (lf 128105521160357) (lf 6107619411) (lf 3277119) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 104576584825608357357961242) (lf 3244363)) (node (lf 1204243) (lf 34638307680295) (lf 1908841) (lf 109960827043856)) (node (lf 120409073885339) (lf 581699) (lf 132507192107217) (lf 13422362659)) (node (lf 319523) (lf 15906480325) (lf 3383707) (lf 1597526))) (node (node (lf 4764852231) (lf 16040468655) (lf 139103322218701) (lf 3539297)) (node (lf 99516339626131) (lf 12617998490) (lf 66528037642281) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 8412634141899923931268) (lf 811059) (lf 125355600674856)) (node (lf 125906229469349) (lf 16040714439) (lf 3178789) (lf 123158724870216))) (node (node (lf 40134926016521) (lf 106114751783057) (lf 15101321375) (lf 3309935)) (node (lf 47830433718279) (lf 103916399665309) (lf 62129722662989) (lf 13087506460)) (node (lf 35736342749209) (lf 12101532526851584983048) (lf 139104127525053) (lf 15772057652)) (node (lf 96218610196615) (lf 132506252353743) (lf 3309873) (lf 125359358771296))) (node (node (lf 9961593105863934074886) (lf 3691405331) (lf 107598678058756990325784612) (lf 3195259)) (node (lf 12416393367) (lf 35738356211743) (lf 1957999) (lf 10603749406)) (node (lf 106113677910161) (lf 1794255) (lf 1729450434685173824) (lf 16912449590)) (node (lf 8560081976655523119240) (lf 1810581) (lf 3375425) (lf 983142)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 1810525) (lf 3244369)) (node (lf 10403111059) (lf 1396146124410372118) (lf 57731273498665) (lf 15771762704)) (node (lf 981871590655615122) (lf 1630403) (lf 132507057856721) (lf 835619)) (node (lf 29140078370853) (lf 15906480269) (lf 3473683) (lf 15302418532))) (node (node (lf 10134560903) (lf 1450033) (lf 14832738461) (lf 3539301)) (node (lf 12147957909) (lf 68723570860085) (lf 132506789388457) (lf 10201382936)) (node (lf 52231030431771) (lf 47833655336967) (lf 8121131109) (lf 11275272232)) (node (lf 810742502202318980) (lf 1712209) (lf 3309863) (lf 15772221512))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 1843297) (lf 3359091)) (node (lf 47832447049751) (lf 106115557138589) (lf 110016382146554406048989228) (lf 125354795368476)) (node (lf 18143888220177) (lf 15638012101) (lf 139104060407996) (lf 12885426230)) (node (lf 26940786663433) (lf 132506252353741) (lf 3506485) (lf 131956428636256))) (node (node (lf 96217938927759) (lf 11363716799950764785700) (lf 130307497435301) (lf 3416479)) (node (lf 12416458905) (lf 1581121) (lf 16175194319) (lf 123155906297886)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 3187075) (lf 12885606464)) (node (lf 483373) (lf 52232641372183) (lf 3178821) (lf 983147))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1843401) (lf 3342663)) (node (lf 26939175854089) (lf 101716973625493) (lf 1062977070777794724) (lf 85771570872336)) (node (lf 50029859676187) (lf 869298094524989600) (lf 1974385) (lf 10604183582)) (node (lf 106113677861009) (lf 7315497029) (lf 3293443) (lf 15772155968))) (node (node (lf 11074117765) (lf 3288719399) (lf 139103322218715) (lf 3539287)) (node (lf 15944596496389) (lf 106115288604825) (lf 66527500754985) (lf 10200834072)) (node (lf 103914654638235) (lf 11953940561512599404548) (lf 1085498367650955440) (lf 98967321215016)) (node (lf 55528894341157) (lf 7449747535) (lf 3473689) (lf 16107044931))) (node (node (lf 22541666164743) (lf 62126769446953) (lf 53332690001999) (lf 3539303)) (node (lf 6641530511650192507012) (lf 68723839311901) (lf 893035) (lf 138548666662936)) (node (lf 999887088878043278) (lf 113263121064130) (lf 206716307144808) (lf 13087703092)) (node (lf 30239321546759) (lf 62128917192777) (lf 3162411) (lf 15301640278))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 15101321377) (lf 3408249)) (node (lf 1253401) (lf 103915996946589) (lf 139104396091597) (lf 10469965852)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 8389533793) (lf 15033172022)) (node (lf 10920940892388331913224) (lf 132506252353681) (lf 3506487) (lf 15772450916)))) (node (node (node (lf 1597575) (lf 1417261) (lf 1794139) (lf 3490121)) (node (lf 7674638247921714299016) (lf 101167217803412) (lf 13208364209916567371814) (lf 9664118800)) (node (lf 120407194837147) (lf 106115221553312) (lf 7584194609) (lf 442403)) (node (lf 7084274890716363292816) (lf 14832771277) (lf 3482023) (lf 13422362691))) (node (node (lf 1105927) (lf 7449468967) (lf 15101305037) (lf 3408225)) (node (lf 10182728842672787832836) (lf 4228358203) (lf 66527500738633) (lf 105563317338136)) (node (lf 103914386137229) (lf 125907571875973) (lf 958515) (lf 109962437656616)) (node (lf 99517413531813) (lf 14966989007) (lf 3522845) (lf 16912449603))) (node (node (lf 40134925950981) (lf 106114751783081) (lf 15101321435) (lf 3211631)) (node (lf 30238650343447) (lf 106115557187765) (lf 1941739) (lf 98966515908636)) (node (lf 35736342749213) (lf 44535120437257) (lf 2072701) (lf 125356405981236)) (node (lf 56628540137479) (lf 101553901283135817486237712) (lf 3309867) (lf 16107044950))) (node (node (lf 918828891648401540) (lf 3959857203) (lf 1876069) (lf 3506553)) (node (lf 1261025489527685128) (lf 7084401006900703232156) (lf 8855504637150434525356) (lf 98966650126366)) (node (lf 106113677910173) (lf 1794253) (lf 8121098305) (lf 1925174)) (node (lf 128105521160329) (lf 5839151123) (lf 3309887) (lf 876646)))) (node (node (node (lf 1409359877) (lf 11879686285) (lf 14967087323) (lf 3293515)) (node (lf 1543675923) (lf 34638307581975) (lf 62129454243941) (lf 9664380944)) (node (lf 102815008776339) (lf 680003) (lf 132507192107185) (lf 704547)) (node (lf 417827) (lf 13758931085) (lf 3178761) (lf 15033172035))) (node (node (lf 2617434119) (lf 16040452263) (lf 123709890863261) (lf 3375461)) (node (lf 10537312403) (lf 1548349) (lf 62129453998121) (lf 10201251864)) (node (lf 8117414157133615939724) (lf 1630279) (lf 679987) (lf 11275124776)) (node (lf 125905424130181) (lf 13893165199) (lf 3227941) (lf 125357748158536))) (node (node (lf 40134926082057) (lf 132504104607919) (lf 14967070879) (lf 3342703)) (node (lf 47832447000599) (lf 139100906021045) (lf 62129722662957) (lf 109961632350236)) (node (lf 53328528793625) (lf 12101532530700077023240) (lf 16980476124) (lf 131953475846196)) (node (lf 11275657350) (lf 123709085573265) (lf 3375413) (lf 15033221216))) (node (node (lf 87420906365063) (lf 1482805) (lf 107598678076773038304034852) (lf 3219847)) (node (lf 10805780629) (lf 34638576148511) (lf 62129856897103) (lf 13087522846)) (node (lf 123705863954577) (lf 1925327) (lf 1729450434685042752) (lf 12885450816)) (node (lf 8560118005452542083208) (lf 14765555860) (lf 3440961) (lf 16912449638)))) (node (node (node (lf 4630683653) (lf 15906218149) (lf 68725718605853) (lf 3359063)) (node (lf 84672462880915) (lf 1396149973036613654) (lf 66528037642343) (lf 9664659472)) (node (lf 981886983952629915) (lf 1613893) (lf 132507057856689) (lf 1925155)) (node (lf 55528357437477) (lf 8707854109071898083468) (lf 3178773) (lf 835651))) (node (node (lf 11208302727) (lf 35737416622121) (lf 16980353181) (lf 3359079)) (node (lf 99516339626117) (lf 35738221977645) (lf 128108474212521) (lf 10201423896)) (node (lf 86441664234464075638292494) (lf 56630687948871) (lf 8121131061) (lf 138549740404776)) (node (lf 1026915284316102788) (lf 53331750412361) (lf 3375401) (lf 131954818023496))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 6510338129) (lf 3391859)) (node (lf 47832446984199) (lf 139101174472885) (lf 110016824881924623630434348) (lf 10469818396)) (node (lf 35736342732825) (lf 13490495625) (lf 1949918) (lf 548918)) (node (lf 26940786647049) (lf 123709085556881) (lf 3522869) (lf 15033368672))) (node (node (lf 113810124972175) (lf 11363716799950764785684) (lf 129757943210180) (lf 3383707)) (node (lf 12416393353) (lf 4362592305) (lf 16175194287) (lf 125354929586206)) (node (lf 123705863938201) (lf 1679437) (lf 3195139) (lf 123158187999296)) (node (lf 385059) (lf 1540282755446358086) (lf 3195205) (lf 1925240))))) (node (node (node (node (node (lf 1204357) (lf 16912449656) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 1843353) (lf 3375433)) (node (lf 114910844559501) (lf 103915996881045) (lf 57731273252903) (lf 86871082516496)) (node (lf 10404369013426501156891) (lf 106115490054320) (lf 7584211053) (lf 138549069316126)) (node (lf 123705863905425) (lf 5167947789) (lf 3326211) (lf 131954281152576))) (node (node (lf 13221601413) (lf 4228259887) (lf 123709890977949) (lf 3391835)) (node (lf 29139004497941) (lf 101716906541208) (lf 57731273269289) (lf 92369177608216)) (node (lf 103914386186389) (lf 125907840344261) (lf 1085497268139327664) (lf 11274731560)) (node (lf 55528894275589) (lf 7449731143) (lf 3490073) (lf 16107724912))) (node (node (lf 40133852209159) (lf 62125695639569) (lf 53332690001951) (lf 3178861)) (node (lf 1237015) (lf 33538661785629) (lf 909419) (lf 86871887822876)) (node (lf 999887088878010510) (lf 113263053914246) (lf 8389615707) (lf 109963242962996)) (node (lf 56628540153895) (lf 53331750363153) (lf 3195179) (lf 835670))) (node (node (lf 86321394720901) (lf 132503030800529) (lf 15101304993) (lf 3424633)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 139104396091565) (lf 138548935098396)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 8389533761) (lf 15301640246)) (node (lf 101716705222821) (lf 8265082710607389065360) (lf 3522871) (lf 131956697071716)))) (node (node (node (lf 1597587) (lf 3288703013) (lf 6376087635) (lf 3162443)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 13208337187768711561254) (lf 9664225296)) (node (lf 102814874558611) (lf 1597507) (lf 7583965233) (lf 12885426211)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 3514795) (lf 13423370312))) (node (node (lf 2617319431) (lf 7449600047) (lf 16980386013) (lf 3490145)) (node (lf 10182836931262867980292) (lf 4094124083) (lf 66527500738601) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 15369609413) (lf 1007699) (lf 11274993704)) (node (lf 125905692598437) (lf 16040730831) (lf 3490079) (lf 16913031292))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 15101321423) (lf 3244399)) (node (lf 47830836387863) (lf 106115557187741) (lf 1958123) (lf 10469425180)) (node (lf 53328528793629) (lf 12101532530700077023300) (lf 8389615725) (lf 12080431156)) (node (lf 88858040197222780681601030) (lf 101553901350691461298487312) (lf 3326251) (lf 983126))) (node (node (lf 918828892453707908) (lf 3557187603) (lf 107598678076773038304280644) (lf 3539321)) (node (lf 1261025489527668744) (lf 9298010295745849426076) (lf 9298240007368015970476) (lf 10603642910)) (node (lf 123705863954589) (lf 1925325) (lf 8120967233) (lf 16107044918)) (node (lf 6789194545579406164104) (lf 6107586579) (lf 3326271) (lf 1925222)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 14832853147) (lf 3342667)) (node (lf 1812111379) (lf 1396149973036711974) (lf 66527500755045) (lf 123154966773776)) (node (lf 120409073901723) (lf 811075) (lf 132507192074449) (lf 15033172003)) (node (lf 811043) (lf 15906611405) (lf 3293455) (lf 15033983072))) (node (node (lf 4764917767) (lf 16040452239) (lf 139103322218653) (lf 3391845)) (node (lf 12147925139) (lf 35738222026781) (lf 66527500509225) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 13651140117477859147826) (lf 15771959336)) (node (lf 125906229502117) (lf 14966972559) (lf 3309861) (lf 13422608456))) (node (node (lf 79791760605864921497911300) (lf 132503030849681) (lf 14966972575) (lf 3482023)) (node (lf 30238650327059) (lf 139100906021021) (lf 68726792429645) (lf 10469687324)) (node (lf 53328528793617) (lf 12101532530700077006856) (lf 16980476092) (lf 12080578612)) (node (lf 11678310534) (lf 132505178595473) (lf 3391797) (lf 15033262176))) (node (node (lf 96216999387271) (lf 33538661720085) (lf 130307766132933) (lf 3375485)) (node (lf 12416393365) (lf 34638307647519) (lf 62129856897071) (lf 109961766567966)) (node (lf 123708011454623) (lf 1794243) (lf 1729450434148171840) (lf 13087801408)) (node (lf 8560118009301034123400) (lf 52232641470535) (lf 3522881) (lf 16107044971)))) (node (node (node (lf 4630814725) (lf 15906349229) (lf 68725987057741) (lf 3408215)) (node (lf 1220629) (lf 106115288703145) (lf 62129454243913) (lf 138548129792016)) (node (lf 1286173) (lf 55530505183301) (lf 1085498367919587536) (lf 16107044899)) (node (lf 29139809902597) (lf 1695823) (lf 3277077) (lf 1597542))) (node (node (lf 13355835527) (lf 35737416605737) (lf 9298167940976811278492) (lf 3408231)) (node (lf 10537312389) (lf 35738221977629) (lf 132506789159081) (lf 15771828248)) (node (lf 86441664369572614550798358) (lf 56630687883271) (lf 8389566565) (lf 12080037940)) (node (lf 1026919682631049348) (lf 53331750395977) (lf 3408169) (lf 13422755912))) (node (node (lf 92918464454789) (lf 106114751766673) (lf 6510338081) (lf 3539315)) (node (lf 86871620378770) (lf 106115557073053) (lf 139104396091621) (lf 10469859356)) (node (lf 53328528777241) (lf 15638077641) (lf 8389599345) (lf 1597494)) (node (lf 10920940892388331929636) (lf 132505178579089) (lf 3359031) (lf 138553498501216))) (node (node (lf 113811198697607) (lf 11363716796102272647188) (lf 129757943210148) (lf 3211649)) (node (lf 6789122479188201341064) (lf 11806208975238779502624) (lf 132507191861423) (lf 10604036126)) (node (lf 106113677893777) (lf 5436448837) (lf 3227907) (lf 125357211287616)) (node (lf 483363) (lf 1540282755446358038) (lf 3227973) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff2265c4cb0a95 0x10f4372454b8672 0x2f40d882909013 0x18de33d8636817b) (w 0x16842c9861d0805 0xe54036480b81da 0x203e2238402901b 0x1872408c2a10515)) (q (w 0x14cc14d461d8cfa 0x19042f28813891e 0x1884311858d0b1e 0xce425381c70806) (w 0x163e33e85de8b1b 0x9ac07482990b42 0x19e633d8678902b 0xdec03780790119))) (q (q (w 0xffc30e85a080f3 0x206629a83fe902f 0x36c40dc26b0531 0x207e053827c903b) (w 0x208629a852b057e 0x1b12407c0cf101d 0x137c3a648238aaa 0x1ae2412c7550eb2)) (q (w 0xa84394482789be 0x11ac24548298546 0x20b620487be9057 0x10243a3482f8d86) (w 0x1c140bb87889063 0x137c2aa48338fba 0x20de3c3877f106b 0x1b1436088271045)))) (q (q (q (w 0x209e33a86109047 0x20e63c482a50e75 0x20ee0c481710df5 0x156241ec4070e61) (w 0x1ab4362883f85ba 0x164c32d85369083 0x210e151873a8cb7 0x101c422c4090f65)) (q (w 0x190432b8620908f 0x212e2c785d49093 0x1c9a426c4090ef1 0x1aac427c75b054a) (w 0x18be318862e90a3 0x1ab2429c8390d85 0x20a641486a7053e 0x1d82421c8430ead))) (q (q (w 0x125c3e948558812 0x21662c785f290af 0xa5a42dc2590415 0x9ac13f485d8bbe) (w 0xa04296827890bf 0x1734314861484f3 0x82a140c20106ce 0xb4417084cf09fa)) (q (w 0x218605b828a8c2b 0xa42431c265060d 0x13f429041ad835a 0x219e0b8830c90cb) (w 0x173e10085890b9d 0x21a62eb867b0cc9 0x1562435c53308e5 0x19ec2eb42e985d2))))) (q (q (q (q (w 0x1eae3d5801090db 0x21be36084a90d71 0x1dea438c43d05d1 0x156a439c7c30312) (w 0x19a4333487589a2 0x19a633e863c8ccf 0x3fa43bc48f0c6a 0x137c290487982e2)) (q (w 0x17362e6820090f7 0xba243ec42f0ab1 0x44420c487f886e 0x22062b686c08223) (w 0x220e0bb8453028d 0x120237ac6f50021 0x175c13c48858652 0x19322c5c58b0332))) (q (q (w 0x15fa413c367104e 0x221e00185c90cc2 0xb9e16a82e70415 0xa5a444c26b04f5) (w 0xbac105488b84d6 0x16242c342d785ae 0x161e318862285d7 0x6840ef45898bca)) (q (w 0x223615a830a8c47 0xa6a447c5890805 0x9ac20185898b12 0x18c4306489181aa) (w 0x16a62c885a88c1b 0xa449c16d0619 0x21722bfc5810afe 0xe3c27845818b26)))) (q (q (q (w 0x3b242ec5210a4a 0x16442e14895809e 0x179e2c885e68b87 0x177209ac10b0269) (w 0x221c10045918b22 0x17262e482008bbb 0x3ba443c05506a5 0x184c1b348978292)) (q (w 0x2266166820a8c27 0xb4e17282d30415 0x1154086c10d0831 0x175c33d85a285cb) (w 0x182631b86088baf 0x182a10cc2190515 0x226e2d2860b8cae 0x227602a80510d11))) (q (q (w 0x15e62bd85790005 0x10022bdc6570b81 0x13c34a45c18b12 0x228606880ec913f) (w 0x3a2451c1730609 0xbcc14e48a5813e 0x22a606786ee914f 0xa6a455c5d704fd)) (q (w 0x10c07648ad84d6 0xfd418e8350915f 0x22ce19884809163 0xa6a45ac5350801) (w 0x3b22c9c5930bbe 0x19f42de45df9136 0x226616c88989137 0x77a425c84b04f9)))))) (q (q (q (q (q (w 0x14cc23848b78b86 0x148245dc27f1173 0x122a45ec525071e 0x226245fc4010a62) (w 0x2306186830904a6 0x23a461c3c906a9 0x10143df48c580f6 0x23260348136918f)) (q (w 0x232e16e88011131 0xb3e16782df0415 0xa222fec6750bf9 0x123a102c205037a) (w 0x95418648cd8a62 0x234605d828c919f 0x18f2320c6570c81 0x195c31c463d9136))) (q (q (w 0x195e46684008c73 0x226e201861d0cc5 0x4ca469c10b0565 0x12943db48d58216) (w 0x137c2ab48d7896e 0x1f3419c87bc91b3 0x12e41f0852491b7 0x237e1cd806e91bb)) (q (w 0x1fca175c2eb0005 0x95444c48e1838e 0x12cc25787e691c7 0x1dbc06d870291cb) (w 0x23a60dc828c91cf 0xa32475c46b0919 0x17e42fb42198432 0x23b6235848e8bef)))) (q (q (q (w 0x2c06f48ef8672 0x5dc18640df81c6 0xb84168820a81c7 0x80c10382ee91e3) (w 0x16c62fc85b091e7 0x23d62b1856d1009 0x23de25b84b30f79 0x238e18688e30611)) (q (w 0x23e637f80db0ed1 0x23ee012821b0379 0xd1a406c0271019 0x133c28143478636) (w 0xc6e18d83448a07 0x13b2199c3190665 0x13342774345899a 0x13be26684f089db))) (q (q (w 0x136a26ec4c509b9 0x64c0e744db898a 0x7460c981d0839f 0xd02192c3110649) (w 0xc4c1a143418626 0x6a60c881a88687 0xc8a278c4c709f1 0x6440d543238622)) (q (w 0x13e629e885e8357 0x229a42fc49911dd 0x3403c48ef81b6 0x16162c2800280f3) (w 0xa2bec57d0005 0x166404c40038b06 0x2662cd80988b07 0x8022ccc5c50401))))) (q (q (q (q (w 0x172c100459b8b8e 0x171630783668403 0xd9a2e3c61106cd 0x189c20943678c2e) (w 0x172e32e85368827 0x132a29bc65f0a6d 0x19f42c144cb8ce6 0x104e33d84128b07)) (q (w 0x169a2e5c67b0b95 0x18c42d745a78c62 0x16b62fc85ac8b5f 0x17122ccc6710b31) (w 0x19d432445c58ce2 0x15f633a857c8bf3 0x171a2cdc6750b35 0x19d426545c78cea))) (q (q (w 0x16d633085b48997 0xa2ffc6610bfd 0x194410040038ca2 0x165e31485968403) (w 0x18022d5c6290b55 0x18a42c246018c52 0x17be2f885ee8b0b 0x421b8c3710021)) (q (w 0x1c4400843198632 0x183e3d180108be3 0x42187c30f0021 0xddc008436b86d6) (w 0x1846395801086ef 0x4230bc79b0021 0x1ddc00846278f1e 0x18c63d780108c53)))) (q (q (q (w 0x42324c7a70021 0x1d7c00846518f26 0x197e3cf80108cbb 0x42330c6b10021) (w 0x1d1400846718f2e 0x19d634880108ce7 0xdea008c6d30021 0x241bd400f801e)) (q (w 0x36006837a8013 0x22ea03cc00500f1 0x216417f437b8342 0x19f6179881d0cf7) (w 0x1a460d0886b04f5 0x9b6137826d0bb9 0x1ac613c827d033e 0xa3410c80230379))) (q (q (w 0x21b431b86908047 0x3c3d546918a86 0x1b4e3fe8009001a 0x1c4617980db0531) (w 0x1cae27083db0a3d 0x1d16226844f0019 0xd143afc21f0ab1 0x1e3e434827c8eef)) (q (w 0xa023c9c1b30519 0x11cc2628213070a 0xce43a7479788e2 0xcec2bf479b8e8e) (w 0x1e7e1ff840307da 0x1fc20d8c1b10519 0x15523d1c4970952 0x14ec3f547778eee))))))) (q (q (q (q (q (q (w 0x14f43a647a78a72 0x12b43a647af8a76 0xc7423748598e8e 0x19f615f867c90d3) (w 0xbcc135884b1039 0x22ee18e83f49097 0x81447ec0290511 0xe5c10e8344840b)) (q (w 0x155c2ac828911ff 0x816102828a9203 0x97e12f82530415 0x3ba064c0c90afd) (w 0x71c4754903814a 0x64c0c881de920b 0x19662d48658920f 0x24263fe825f0d39))) (q (q (w 0xa62485c2730531 0xc2cf490d8a6a 0xe561ca806e8007 0x167e1c9802b0665) (w 0x1b4a487c1c7091d 0x155c2ac83970852 0x244e05085849223 0x1f3a288c6590a21)) (q (w 0x3c31446598ad6 0xa6a48ac009001a 0x3440644917838a 0x34606682988193) (w 0xab417c82010bd5 0x17ae2b288068403 0x174248cc16d0615 0xe0412584dd0bf2)))) (q (q (q (w 0x171430c424b8426 0xc8c17586028703 0x17e6188801d0b8b 0x179c07681db0535) (w 0x66414741db8b52 0x132626484708c33 0x246e11382250539 0x24760c9819103c1)) (q (w 0x2ba48fc1730615 0xdc24740038006 0x8a411288ea806f 0x11c431c866a815f) (w 0x89629d846b0a8a 0x122a114c8cb0521 0xb6c37349218756 0xd401b492385ba))) (q (q (w 0xde2d4866e806b 0x11c2492c54501da 0x246c0ee85330496 0x16a42f380ed03b6) (w 0x7761bf832283b7 0x782125c46b08dd 0x13c0ed491b80aa 0xe0c1c4847483b7)) (q (w 0x1ffc41f87828707 0x1c8c41f870e8713 0x249e02a835488eb 0x6f2262c4c50991) (w 0x11445044c989ce 0x24a600d81e09143 0x24007800d0c2d 0x24b606186309257))))) (q (q (q (q (w 0xc2a497c60d0cd9 0x1e1448a493184d2 0x15bc2b0878a922b 0x24d6066829a9267) (w 0x19aa30cc61903bd 0x24e62a289378c82 0xfd249dc56f0ef5 0x8fc2e6486990d2)) (q (w 0x15843e8423d847a 0x1f1a11fc41b107e 0x12bc2ae84f3120a 0x240068650927b) (w 0x3b249fc7cb001e 0x115c37c80cd03b6 0x110420a8461127e 0x18dc334862f127a))) (q (q (w 0x1994331866d0b52 0x12bc3b185450cde 0xe5c11f82fb0a76 0x1f4441f82dd0aae) (w 0x1d8c49c893c83b7 0x186211fc53b095e 0x16a42e180e9013e 0x1d8c33781c7019a)) (q (w 0x115c37c85450f8e 0x76c11f8415127e 0xb7441f8557072e 0x14ec25785610fa2) (w 0x76e32c893b0f8a 0x1a5416d82691231 0x59c36b877b0df2 0x76c0af816902aa)))) (q (q (q (w 0xd4a0edc6590f9a 0x10e4369423f8642 0x1966134891e872f 0x126c48283a7091d) (w 0x1f3a48fc1c708d6 0x2419941db83b6 0x24ee2f386449273 0x82a2c0c5810b79)) (q (w 0xc1c49ec26104aa 0x18b631684609283 0x19224a1c63708dd 0x25163fc800f001a) (w 0x155247ec8fd0515 0x24fc4a3c4e50872 0x252e03a80889293 0x25024a6c0cd0df1))) (q (q (w 0x13241444941840a 0x2482264c55711fa 0x135c23748fd866e 0x253e29f831f1243) (w 0x254606682f30531 0x5024a9c3930665 0x7ca4aac0cd05e6 0x73414d49578086)) (q (w 0x17242c280c912b3 0xe84245495b8b9a 0x193427843a5874a 0xc441a7878c92bb) (w 0x334453495f8626 0x258619481bc914f 0x1ce24b1c4e10a4d 0x122a4b2c7330952)))))) (q (q (q (q (q (w 0x1cd24b3c4f5066e 0x24024b4c72d0946 0xcac4b044c98992 0x2336466854a92c3) (w 0x11fe27181b708fd 0x148a4b5c4b10e71 0xce4201496d8776 0xb8c21e855892df)) (q (w 0x100c424848a92e3 0x25d6424848e92e7 0xc242ae8233059d 0x22fa4bbc89302da) (w 0x157245fc61d0cd2 0x181c1aa49798466 0x11ac24a847092f7 0x64c0ca829692fb))) (q (q (w 0x25fe06a8400852f 0xf941a880510d1d 0xd4618883130776 0x3a24c0c58f0cc5) (w 0x13f42ae4983814e 0x261e2b587a5130b 0x26262ae8237028d 0x18744c5c6630a89)) (q (w 0x263e1f28468931b 0x15724c8c3e10f19 0x265627d8993889e 0xc3a4cbc42f0f59) (w 0x265a4ccc00f0012 0x15843d649978a72 0x24bc2a2499b8f2a 0x156e171855a925f)))) (q (q (q (w 0x26762b0883f0f59 0x15124cfc98d12fd 0x268e31b89a18cca 0x15724d2c4530ab9) (w 0x267a4d3c4fb08ae 0x10143c68791095a 0x155a4cfc3150626 0x2642275c4eb05c2)) (q (w 0x137c3d2435186a2 0x267c2b687990aaa 0x22dc31d4991885e 0x26a62c8863a933f) (w 0x2072068c26b01a1 0x60c23449ab8bce 0x4fc2d785e4935b 0x26be066895105e6))) (q (q (w 0x1a3c4d8c05101d9 0x9f2347c14902ea 0x7da4d9c26b0a82 0x15124dac05b054a) (w 0x12c43d249b7896e 0x1e341dd835112be 0x257e135827c86a3 0x11a228cc5190615)) (q (w 0x114c23449b98862 0x2544379868f1377 0x179c06a852d132e 0xc544bf86250b52) (w 0x26443d6468f8626 0x182c1a8868f0ac6 0xc4c3c8897f0c42 0x10143ae878d062a))))) (q (q (q (q (w 0x1a3e132852686a3 0x198c2a284a30f39 0xc4c3c8897f0c3a 0x10143ae878d062a) (w 0x1eb441f87428de7 0x1bcc29c853d132e 0x1aba1a8c3510eea 0x15121a8c351080e)) (q (w 0x344cc46af895e 0x88427646f38f42 0x1d76226841889db 0xeb61d683af0ab9) (w 0x2421a8c3510f51 0x26461ef878d80d6 0xff424b89430c3d 0x157422087910f3a))) (q (q (w 0x1e64379853b09f6 0x236421c842909a2 0xc5418985590aae 0x250e3d483170622) (w 0x14824cbc3d10a49 0x14921d7c527075e 0xeb4291499989f6 0x154c4788255137b)) (q (w 0x1bcc4a184fb0f42 0x1e943d684290872 0x15bc2b585610eea 0x1bce3d483510f2a) (w 0x266e3d483511335 0x1e542b587a51286 0x11ba4a1c7a906a2 0xc4618b8311092e)))) (q (q (q (w 0x18dc18884df0f31 0x155430f879d09a2 0x23c44c3844107fa 0x26743a1853d1286) (w 0x15bc2b587750f4a 0x1e5418a87a10626 0x266c37987a906a2 0x8b427843178f22)) (q (w 0x1bce217855486a3 0x2c60d980b10519 0x200c3c48567100d 0x148412a88f08f3b) (w 0xa6a3d0c4df11b2 0x6cc14447a59032 0x216e126885a9287 0x122c247822d039d))) (q (q (w 0x259e24f8966839f 0x19824c3c1770615 0x1afc004800d001e 0x27605b809c9337) (w 0x267625184b10fe1 0xa624dfc53d0a89 0x163c06a89c19032 0x244a249c38c3a)) (q (w 0x52c4c149458ff2 0x9b6136827c9307 0x16d406e89170355 0x16d62e685c90b0a) (w 0x271611b83b90a05 0x15124e3c3a10685 0x100a4e4c0e9006e 0x272e19c885f1092)))))))) (q (q (q (q (q (q (q (w 0x246a2f8c0b70be1 0x6c248dc1910326 0x158438b41b18186 0x273e3908405139b) (w 0x1c7a4e8c56f0e1d 0x19ac2a249d38ad6 0xdc07749d58af6 0x275e220855c806f)) (q (w 0x14ec39184df0e31 0x128c38d49d98a72 0x178c320848c93b7 0x277e4c0829a93bb) (w 0x27860ca81930a8a 0x64c14d80d50e29 0x276c38949e3832a 0x27642aa49e5880a))) (q (q (w 0x27942a2856d0e3e 0x278c2c78663085e 0x278e38684070d4a 0x278c2a6842f08e9) (w 0x35414d44758e42 0x27960b8830893c7 0x1c244ec86af0e31 0xb7414f855711b2)) (q (w 0x15bc2b5870f0e3e 0x163c33184750e2e 0x1a9438a80d50536 0x6540c9870d0e42) (w 0x279e29583fe93b3 0x1c5c4ec82a113a1 0x25024ecc72108ea 0xb7418388d904ca)))) (q (q (q (w 0x1c5c4e889d90e3a 0x1c844e9872108ea 0x278223ac4750e2e 0x13cc4eb494181aa) (w 0x6540c989e293a3 0x1c8c2b1872093a7 0x157c39149d788ea 0x1c324ecc72108ea)) (q (w 0x1c8c39085391282 0xb344a149e388ea 0x56c07749e9853e 0x1c3c14f879293d7) (w 0x842f849ed93ae 0x7e40f8803d13da 0x216c4ec871f0976 0x1c7414f81b313d2))) (q (q (w 0x1c52010c9d70e1e 0x1c6c25285f193c6 0x27b601087090e42 0x36c05d88790dd1) (w 0x31c4eb870f0e1a 0x170c48e80430e2a 0x14e44f085450cde 0x129438684750e46)) (q (w 0x1c8438d80210e12 0x24762c7898a90f3 0x21e643c89ed0d49 0x11d439185390a89) (w 0x1c6c0108709094a 0x17bc17c498b8e42 0x123c1d383410c0a 0x19a449a8297091a))))) (q (q (q (q (w 0x262c33786630bce 0x65c00081950326 0x1a944f181ff03fa 0x275c38788790542) (w 0x8438484a50e1a 0x246a000c7210e36 0xa84352800113aa 0x8438484a510f2)) (q (w 0x11d439187210a72 0x638d89d70e1e 0x1c6c38c84970be1 0x238a000c0010e42) (w 0x1c7c2b087170312 0x11d4391871d13b2 0x435282a10e42 0x13c2000c9d70e1e))) (q (q (w 0x12bc3904021904e 0x1c8420389cc8313 0x7f619483f4832f 0x1c2c2a089410e41) (w 0x276c39041ff8002 0x11d60a4830a8683 0x7fc1a089cf0e25 0x65e0cb86a50e1a)) (q (w 0x1c5a0ffc4fb132d 0xad443a4341880e 0x156421e86c88bdf 0x9fc15a80a70be3) (w 0x14f44ea46c984f6 0x1c4e000870b0e42 0x9ec413c86d1341 0x5c418582b510eb)))) (q (q (q (w 0x1c8429e8191032a 0x1c3a43cc0010e16 0xbf611d887905fa 0x1c2c390853d104d) (w 0xa944f248278002 0x1c3c15f85f090f3 0x209c13d82b510f2 0x1c4c17e89070e12)) (q (w 0x14f40cb87230322 0xa5c000870b0e42 0x64c14d80db0dd2 0x15bc1a04297832a) (w 0x13f447842fd8e42 0x15ac38f87a111b2 0xa5c24983418e3a 0xbf438784070e2e))) (q (q (w 0xa5e39081970e46 0x1c2411d8189120d 0x9ec15a88790616 0x6440ca85c30b22) (w 0x6260b880010e16 0x15142f8c4970e35 0xa5c38c81890cde 0x1c8429e82fd0e1e)) (q (w 0x36c37480010e16 0x1a940ca81930536 0xd042f887188313 0x15bc2a2870f0926) (w 0x163c33184070e2e 0x14f40cb87230312 0x1a94000870b0e42 0x274c38641898e1a)))))) (q (q (q (q (q (w 0x1b240c485d50b1e 0x1c8c0c881950312 0x1c2c390853d032e 0x13b2000c7150002) (w 0x125c47641898736 0x64e24b88ea8323 0xc420cac53b0d5d 0xa8c05841978a76)) (q (w 0xa5e0a6867c8163 0x2552112c4970449 0x54c4d742fd82a6 0xd062a1837a8623) (w 0x1f821bdc49b1209 0x1eaa276c4a5095e 0x11ca2f8c73b00ba 0x19f623581a10a86))) (q (q (w 0x1a9600080a51225 0x19f2357c8d712d1 0x26fa364c4971346 0x1772374c53d0f1e) (w 0x89c1568095006a 0xa6c0ef827f04f6 0x179c2e185911116 0x89e00081c704d6)) (q (w 0x89c0ef821104f5 0x71c13585c30b22 0x8bc2c081de8423 0xdec0e3849b015e) (w 0xd404a8584844f 0x9fc239829b003a 0x16f443686370b1e 0xc5c13585430b7e)))) (q (q (q (w 0x71c24d81a108d6 0x5413f401d8002 0xc5c13585910422 0xd2c1c283228423) (w 0x18ec23984710032 0x180400e81e10422 0x126c24785430b9a 0x9ac113846b038e)) (q (w 0x41bd84c70342 0x15241f78536803b 0x184c2ff8322844f 0x89c2e243ef870a) (w 0xe14109801d07de 0x18ec23984710696 0x247c18b85430422 0xc40ef837b098e))) (q (q (w 0x71c24d848f03c2 0x9fa0efc00108d6 0xeec1aa4227834e 0x163c30e87a48697) (w 0xfb4065840087df 0x26a423945378672 0x122a2a4c54304fe 0x16fe23585818672)) (q (w 0x24aa2e2c0d501d5 0x2542fc45dd8fca 0x180600080ef01da 0x1002384c0cb07fd) (w 0x134c237470b8672 0xc7e298852b063e 0x134e06c82730535 0x3540ca83ef0cc5))))) (q (q (q (q (w 0x1c3e15081b08e1b 0xc64389c43f07e9 0xfd238ac36b06ee 0x15ac40247178666) (w 0x17ae2f588028e33 0x17ac38cc5610e31 0x1c6e3fe88e28bd7 0x158438ec80111c5)) (q (w 0xb7415085eb0e36 0x2ec3c945eb81e2 0xa84468471b8542 0xcce19987128e3f) (w 0x102405d836f06f2 0x102389c2db05ba 0x1c8611b84ff0636 0x11641b684150e2d))) (q (q (w 0x8e403f855d0e47 0x26d40e984c10e42 0xb74204871503a6 0x1c4c42d889905b6) (w 0x5c438d82cd0e1e 0x2ec2f582a101fe 0xdb420b871680ff 0x1fc04ec09d023a)) (q (w 0xa8405d80ff02e2 0xb6c16684090e1e 0xc3203fc71b0bd6 0x1c4c42d807f01f2) (w 0x1c3c15082cd0e36 0x1fe15080bb0516 0x3fe1b483730665 0xa8408ec0bb0515)))) (q (q (q (w 0x3fe07f87228667 0x3fc26087210ab9 0x27433881d3136a 0xb6c204870f0176) (w 0xb3442d82dd1132 0x3c4199807f0fb2 0x74c0f7409d81f2 0x27405881b30ce2)) (q (w 0x226438782a101f2 0x1f6419982cd10b6 0x216c150830d00fe 0x1fc3ec8333059a) (w 0xb3442d830c813b 0x1f64199809d02e2 0x1f6a03fc2a100fe 0x1594401409d8abe))) (q (q (w 0x1a1c0b186c68163 0x53c0ab868481e3 0x3c33a40f181e2 0x3fe34d800d0012) (w 0x55e1ed843508d1 0x11c41c284d50501 0xffa1b9c00108e6 0xd0a21ac0cf0892)) (q (w 0x54c07643438c0a 0x435844d5819e 0x1a1600087968bd7 0x15f22bcc0010af1) (w 0x4175457d8002 0x15fe000857e85d7 0x17322c2c0010b09 0x42e745cd8002))))))) (q (q (q (q (q (q (w 0x172600085c88b9f 0x166a2ccc0010b31 0x43cf459b8002 0xa0600082808d63) (w 0x17e211ec0010479 0x400145f98002 0x80600082008007 0x256a064c0010191)) (q (w 0x4136470f8002 0x600085b484db 0x16d62c285bb03a1 0x1a7a389c5850b99) (w 0x165238ac7c1078e 0x16da02bc0570af2 0x19c20d5c1ab0b0a 0x1f640078009001a))) (q (q (w 0x1c6e17583668b2b 0x8940cc83f3051d 0x134441f86bb0d86 0x236435c82dd0aae) (w 0x5fc185472185ba 0xa6c299848c8e47 0x19bc33185e70cd2 0x10bc2b586b68f1f)) (q (w 0x1b0c39086c1107e 0x1e5e0d0827e8e43 0x9ec13e801b0355 0x87c10b830a8357) (w 0x80c10382ec842f 0x15b42af878a843f 0x1e8606183f48f3f 0x209e13580d50531)))) (q (q (q (w 0x21e63fc82650e6d 0x1652468c4cd0aad 0xde41ba836f0ac2 0x157c40048ed8ffa) (w 0x65445b866e920b 0x12742528878916f 0x71c066829c90f3 0x1d4c16e8556920f)) (q (w 0x133429c853d1002 0x246e0a880ec9227 0x1eec02989d503c9 0x11f424184b90332) (w 0x9a407f84cd0476 0x244c1b7837906ea 0xce449f492b8ffa 0x1514336860d06a6))) (q (q (w 0x14c1bc837506de 0x24ac18e83290f76 0x9a407f87371226 0x21e41b7837906ea) (w 0x1bcc3ec48798ffa 0x13342af856b1002 0x21e4495c7f90ffa 0x133437948798fca)) (q (w 0x68438f87529283 0x1afc11d88b70332 0x1f2c3b681c70e1a 0x1cdc24d855d0882) (w 0x1c7e43c84cf0ffa 0x78a386c1c70e19 0x28c2fc4879838e 0x25564cf8470916f))))) (q (q (q (q (w 0x82440088cb11a1 0x1ba405386e08413 0x10bc2b585948dc3 0x15541bc837506de) (w 0x1c7c13287f9099a 0x9943fc89050ffa 0xd3a1b7c7fd0e3e 0x3541f7471f8672)) (q (w 0x25a60ed875292b7 0x1fba1a1c2eb0685 0x14d44bf436f86de 0x3641ff498b8536) (w 0x267e2b18800932f 0x1ff24d0c56f0fb1 0x24344bf49a98ade 0x187433785e701aa))) (q (q (w 0x79c147490d8cc6 0x20044a087d883cf 0x26be3c285630ade 0x195a466c3391199) (w 0x233232bc33f01ba 0x11043e5876d038e 0x1e124dac4cf0aba 0x16324e6c36f1352)) (q (w 0x1bcc4cf49cf81b6 0x1f641b78785099a 0x7921b7c7fd139a 0x12e43f241e580aa) (w 0x19a4466499f8f76 0x173c32a48cd8c3a 0x23aa4e9c4f1139b 0x1c2a311c6230c7a)))) (q (q (q (w 0x16142dd463d8c3a 0x18241a741cf839e 0x150c13d45bb88de 0xb8c37046098342) (w 0x1db2370c7fd056a 0x200446886e104d6 0xd52370c2090ea6 0x1a6c19c8051125e)) (q (w 0x244c47683e50f96 0x12fc37087bb0776 0x148424987fd0fde 0xdbc26684cf0a46) (w 0xd5419c87ca8dc3 0x1eec1dd869b00a2 0x68406a896891a3 0x13c0b381e101da))) (q (q (w 0x12e41f187e50d36 0x26d43dd469b8926 0x170c30e86690d36 0x151433786630b52) (w 0x148424989130a46 0x1ff426684cf06de 0x1db43708737038e 0x24bc468469b8fde)) (q (w 0x1a6c3ec83e107ca 0x148c48984930fde 0xdbc26684cf0a42 0x28c387469b8ffa) (w 0x1fe434d87848dc3 0xe041e7469b8d7e 0x72419f81908703 0x1ff42b1869a8393)))))) (q (q (q (q (q (w 0xf3c3798800879f 0x1ff434d89a1099a 0x1a6e02a8356879f 0x7162e481c50afd) (w 0x241235fc1c70f49 0x1ff41e787d91282 0x32c06982ea8f4b 0x1ff42b587a48fcb)) (q (w 0xbc4c543cf879e 0x16e2017c0d50062 0xf3a0e8c1d10b36 0x148a2dcc7d9080e) (w 0x14843fc47a587ca 0x1ff23ddc7bb0962 0x71c3f747d9935e 0x16e422380db07de))) (q (q (w 0x158410447f98cc6 0x16e43fe87530fb2 0x1d4e06e857e8413 0x267a400c9a90b71) (w 0x1fbc13d89b50342 0x5c41858521056a 0xf3c1b784cd099e 0x1874337859104d6)) (q (w 0x1fe438086630cd2 0x82429e85450e6e 0x1f64495876d0ffa 0x15e42ce80ac8413) (w 0x219c22c855c815b 0xdbc1bc8375099e 0xa942dc845b079e 0x8241e788010f0a)))) (q (q (q (w 0xdd60e686568413 0xde6115822f0919 0x782104c2090f95 0x8460d0846b0422) (w 0xf3a0dfc1bf03e5 0x133426787bb0812 0x82424987fd06de 0x11406980ea8413)) (q (w 0x54c06789c886df 0xbac19f8400879f 0x21fc47a44cd8fca 0xd1a267c7db0dc6) (w 0xd9404783b500ea 0x133e2b684ce876b 0xbe22cec453131d 0x60c37d45b98bd2))) (q (q (w 0x20d43aa465782da 0x1b12380c7590e9a 0x24a239bc6a90e42 0xb8c3ad476d802a) (w 0x154c24147858d9e 0x1d2c41f87de8f77 0x1f664c386a28f97 0x1e2a1c4c3890ea1)) (q (w 0xa8411447ef906e 0x1fe641a876e8453 0x1ff60cd82c704f1 0x242a400c1c70921) (w 0x20fc3c0483781b2 0x7c00c81e090ff 0x82a468c4d305d6 0x82403c420b8412))))) (q (q (q (q (w 0x2176104885c80f3 0xb4a16bc20905ad 0x82444c42d38412 0xb3e10482ce9133) (w 0xb9a475c20911e1 0x82446042e78412 0x2610480089183 0x3212fc20904bd)) (q (w 0x824007400d8412 0x1d161048744801f 0x24f2476c2091271 0x82447148f18412) (w 0x2416104897691c7 0x1a8a104c20910b5 0x20ee41d86b702ee 0x1df2339c0090ce5))) (q (q (w 0x3c32e47cb8f96 0x3c318485b8012 0x3c006865e9217 0x13f444c49138012) (w 0x22641844929860e 0x19ca495c30d049a 0x1212339c00f001a 0x6be25d81af09c6)) (q (w 0xc12497c9ab0cdd 0xb7414549398412 0x240078610927b 0xb44104830c8c23) (w 0xb7443149418612 0x25de4c282e692d3 0x11ac23849878516 0x24006890a9317)))) (q (q (q (w 0x261e4c387da9217 0x51a4cfc46b08e5 0x15724d0c55d138a 0x25dc2ac49a989e6) (w 0x1a4e4c7869292ef 0x15624d5c07b0111 0x97410549af85ae 0x12fc0f989b584a2)) (q (w 0x275e067898293ab 0x1bba4ecc2a51281 0x52c4e449db82ee 0x1cdc35649e1819e) (w 0x115422b891493c7 0x26d427e852293cb 0x155c1c682d505ce 0x421c6c4e50aaa))) (q (q (w 0x27b6004800f001a 0x1652209c5470825 0xe344f7c45508ae 0xe3637d87db130e) (w 0x261e1f084bf0a49 0xaf615e81a504f5 0x114c21b8989135d 0x10de39e86eb0d96)) (q (w 0x216a308c00d0c21 0x42c49c485b801a 0x1b24f8c1331273 0x4bc182839904c6) (w 0x1d92036c93913e2 0x8240fc430593b6 0xe660d989e9097a 0x24e60e9805b03dd))))))))) (q (q (q (q (q (q (q (q (w 0x1b24edc3d308d1 0x1b616d80bd035a 0x2f61ea83dd0da5 0x25fa0d6c8d30415) (w 0x354074497592ea 0x994494855c93e3 0x15541c784689253 0x148a4f9c4530eee)) (q (w 0x115436949f589fe 0x27e60b3869c93ef 0x7ba4fdc03d0f55 0x13a40e9874512f2) (w 0x6cc2ac855505ce 0x27f61a2855692f3 0x12324ffc3390b75 0x1b4a246c4f70396))) (q (q (w 0x182c1aa44f785ca 0x113422786d29403 0x27de22b89f69407 0x2172502c9431201) (w 0xb3c16f8a0789fa 0x1a2c028835485bf 0x1a2e234898f0776 0x2826069804701d5)) (q (w 0x6d60da832d0901 0x802196c5d701d1 0x54c0744a0b8456 0x10c19a8364941b) (w 0xcfc19e871a866b 0x284603e808e941f 0x96e12d824f0415 0x2502509c5711005)))) (q (q (q (w 0x1e244298a1582e2 0x13da50bc6c303b2 0x13a416b855d0a02 0x27da16bc5550ab2) (w 0xb5e16b855509d2 0xed20dac4bd0369 0x33c50643b580c6 0x115422b885a89ef)) (q (w 0x286633481de941b 0x28622c4c58907fd 0x11c431d86350b86 0x2866135846b0342) (w 0x17aa44ac1671129 0x17bc1a045eb8ffa 0x175c075434184f2 0x1ff60bb86ea8bdf))) (q (q (w 0x286e3f484ab1005 0x287639884af0fa5 0x1cb2472c8e512c9 0x12a43e9496591ee) (w 0x23c443244a98fb6 0x137c46c82d111d6 0x124c27684b30fe2 0x1d34257872490cb)) (q (w 0x288646c86fc943f 0xa6a511c0cf0e09 0x2776296852913ba 0x28963b788d90ecd) (w 0x289e3ed88d90fa5 0x3c004800d0c4d 0x35406783049453 0x28b62eb82789457))))) (q (q (q (q (w 0x28be3f3849d0fc1 0x1e02518c2230bd5 0x95c4624a33894a 0x262e24d898a946b) (w 0x28de22a84571451 0x1dda022c04501d9 0x41a51cc555071e 0x66c13d41078822)) (q (w 0x9e01383948823 0xc7a1cac49b0cf9 0x15bc267431f8956 0x133e0ba859c8957) (w 0x25a22cec29f1279 0x14f44af467d853e 0x1b2629d86c8927b 0x89a21ac3eb0869))) (q (q (w 0x129443c42278a86 0x257e29e89b690f3 0xaf21a1c3130685 0xa7c1cc42bd8a86) (w 0x6b616981ac8733 0x2852495c29f1255 0xa7c4944969854a 0x1b614f806c9253)) (q (w 0x188a507c313141d 0x29c4f046238936 0x286624d8a18942b 0xa2a0efc1a103bd) (w 0x13141b94a3b8546 0x16fe24c85be86e7 0x2862036c16d00d9 0xb8c16f4a198a86)))) (q (q (q (w 0x171602a85c485bf 0x1c6a51ec1c11199 0x1492026c3c1009a 0x3ba1e0c3d109fe) (w 0x77a51fc16500a2 0x23ba520c6690af6 0x24ec247467b8cf6 0xd3c0268352891f)) (q (w 0x114c4bb404d896a 0x29160ae80e89487 0x17022c9c5930b41 0x25d606a89750a66) (w 0x1862523c2d50409 0xa2a30cc3ef0b7a 0x125c39a4a4985ce 0x1f52276c4ed0e66))) (q (q (w 0x1ce2399c731094a 0x1f6a525c49d094a 0x2592259c7310966 0x1fe247bc8f712d6) (w 0x1d3a4b2c945084a 0x1f524b5c74d092e 0x125c35d485790ae 0xb9c2ac4a4d8d72)) (q (w 0x12b424b87b6949f 0x1ed425187e094a3 0x1e8c51747b594a2 0x15b42b787da945f) (w 0x1ef424e87b694a3 0x13dc067881694a7 0x295e027869c94ab 0x68443686370681)))))) (q (q (q (q (q (w 0x205e40b80e88683 0x9bc065832d04fd 0xfb4065881694b3 0x10a421c86108197) (w 0x1d7e3af8554902f 0xad43c28a3111d5 0x19c05f81368f0b 0x114403e814680cf)) (q (w 0xc5c17d878480fb 0x10a41cb40bf8ed6 0xf2450085a4872f 0x27b2228ca3f00a2) (w 0x17323c2c4290872 0x173215bc2b70586 0x21aa500c2b9058e 0x21ae0d382270642))) (q (q (w 0x1e5a18fc31f0c25 0xe420147978a86 0x26ba01cc0dd0536 0x6044c74a31887a) (w 0x296e0d081e4947f 0xcbc006800f0631 0x23b41fa4a5d8662 0x11c19d880a91db)) (q (w 0xc601883428677 0x1121a1c37f06a5 0x10f4086404581a6 0x6840cd8000821b) (w 0x66e12b85248003 0x252fc1651361 0x1b52000c31704d6 0xc2530c6d9080a)))) (q (q (q (w 0xc61ff8401088a 0x1162454c0d51151 0x2b2531c36906da 0xfb44cb40ad862e) (w 0x1d603a808a932f 0x222045c5851401 0x2fc1844a0180ee 0x1b6205fc7270eb6)) (q (w 0x27c05c893d057e 0x245e06e891694cb 0x299e0d088b90c11 0x1a44534c09f1175) (w 0x9ac30443418682 0xafc40485588d23 0xf041cb4809856a 0xb4447888eb106a))) (q (q (w 0x27d2535c4b911b2 0xc0e47585530606 0x2042536c6371315 0x29be2b8878905ba) (w 0x278a538c1bd051d 0x89a539c6c10ae2 0x141c4aa4a758156 0x11ac0d085430c46)) (q (w 0x9e413785f88c47 0xe142ab82b504f6 0x68411281c909a2 0x19a433785910d92) (w 0x14f425285450cc6 0x1dbc47386be94ef 0x29e627485548d7f 0x29b2509c56f1425))))) (q (q (q (q (w 0x217c311863f0a1a 0x150c0d08771038e 0x1fcc40184b50fd2 0x27dc1cb8a78896b) (w 0x226c4df463f88ae 0x1c0c22388e71137 0x20044e888cc94db 0xdd4246808a94f3)) (q (w 0x1874334822704fa 0x32c2d185a110da 0x11ac3b8826b13ae 0x1ea43f48543092a) (w 0x1b9405388030ff6 0x22e38287f312e2 0x1234065c2c70401 0x163c334827d104e))) (q (q (w 0x3a42d185a110da 0x150c05380d504d6 0x22fa100c46b092a 0x71c1f744959352) (w 0x71c2c980e894f7 0x28922c9c0d504d6 0x121c13e8935056a 0x163c30e880f1032)) (q (w 0x168c2d087a310da 0x33c22389d7142a 0x1fc436080a70a7a 0xa6c1638a0a8f47) (w 0x163c49e88271417 0x3a42d185a110da 0x29f605380d504d6 0x57c3fb87a30ede)))) (q (q (q (w 0x1b043c389710dc6 0x1e5c05581de8f47 0x178c436857b0c82 0x23423fbc26b0bc2) (w 0x89c2a485d90af6 0x245c269857d0156 0x68424d846b0fee 0x9f2055c1c704d6)) (q (w 0xbd429585cf058e 0x18744e183ff05ee 0x275c2d185a110da 0x152606780a704d6) (w 0x21b441045cf888e 0x29c4eb8a550b46 0xe5c20c86d294ab 0x29fe4a3855d09f6))) (q (q (w 0xad4243880f1441 0x163c30e893d0536 0x168c2d0849710da 0x29c0af80e91392) (w 0x2886454826b0a7a 0x125c11282771391 0x23642ab86db09a2 0x24f2540c53d056a)) (q (w 0x1e12541c0e90bae 0x20d426f84bb075e 0xbd40d2870e875f 0x19a44e1827b06f2) (w 0x19bc33185e70b22 0x1b6c24b846b137e 0x2a0c05480a3075e 0x1b1c22381551502))))))) (q (q (q (q (q (q (w 0x9ac29e8a210dbe 0x9944548971062e 0xe417b81d0875f 0x270c1f782c70572) (w 0x1684541858f0c3a 0x111c0a789d7014e 0x9ac3f686ff0dba 0xebc36541d19152)) (q (w 0xae64b881d11442 0x1b1c4df89811269 0x9ac51084a5038e 0x1bfc50a86dc858f) (w 0x14f415c82c710ca 0x121c4df42b992e2 0x18741f786650806 0x1f8a163c5d510da))) (q (q (w 0xad43f688d9092e 0x57c4e48a8314fa 0xebe06a853d014e 0x12940e389df137d) (w 0x24e404046c784d6 0x8e40cc855d076e 0xad4475827b09fa 0x198c1f781c1060e)) (q (w 0x61413280db04d6 0x1572040c2a51282 0x205c22a85590c2a 0x18564d389470c22) (w 0x156446c84290bb9 0x45c17646df928e 0x10a420c875f0ab2 0x261451889a7122a)))) (q (q (q (w 0x1b3a40bc94713ca 0xad413e86ab014e 0x24e650a86ce90cb 0x76429e830710a2) (w 0x33c355485184ca 0x187442888651032 0x151433786630b22 0x21ec3b348518a7a)) (q (w 0x125c51288eb09fa 0x214413285050926 0x206445486aa90a3 0x1874337859110ca) (w 0x24e435548658cc6 0x1c9a43dc9710a7a 0x111c428887b094a 0x1182428c6ef12e2))) (q (q (w 0x21ee20d855312da 0x10a42a989bd08b1 0x68411249398aba 0x23ac506898492db) (w 0x1efc53587e8937b 0xa9418347f78fee 0x279c13e49df84ca 0x168c2d0886d0c3a)) (q (w 0x3540af80a701d2 0x1fdc14d4a0d84d6 0x1cec0e3826b0b1a 0x2064295827c8fef) (w 0x1684436861d07fe 0x28f43df4a258b46 0xf4431584930472 0xc0c43d85210762))))) (q (q (q (q (w 0x23ac1cb855309fe 0x3a21d8c2d111e2 0x33c053887b944a 0x24be49789be944b) (w 0x16ea51ec0db14f5 0x150c2358499063a 0x1fa426883c707ea 0x3d441a85550d3a)) (q (w 0xc1c19c83b1030a 0x1b0c429882f1282 0xbec223814f0b9e 0x1dc44b886e50ff6) (w 0xec613281d90fe6 0x269c4c288eb1221 0x1fda2ddc94713ee 0x1c1422380db0762))) (q (q (w 0x1dc43f986830b76 0xbec2a685050ae6 0x1b0a1d8c9710dca 0x1c140a78447144a) (w 0x16ee15a89710dca 0x118418e841b07e9 0x1874305862b069e 0x1dc406d84030c42)) (q (w 0xf1424f833901ea 0x16ec152882d1282 0x53c22388030fe6 0x16ee4b886e50e0a) (w 0x21b430e89e704fd 0x12042d185a10332 0x1dc425e826b1306 0x102c06780a70116)))) (q (q (q (w 0x1c144b886e50d86 0x100a045c55907e2 0x18ac3b8861d01b6 0x20b41e2833908c2) (w 0x200c22d87f30116 0x1b94382814f088e 0x16ec2ac841b12e2 0x162c240408b8762)) (q (w 0x3a425e83290b46 0x1dc410080d50fd2 0x200c3fd82b50fe6 0x285c0af80a70272) (w 0xf164b886e505f6 0xd9415981150be1 0x13ac25e81b50416 0xecc3f982010fd2))) (q (q (w 0xeb43b8855d0a02 0x156448883f108ae 0x7644b886e50ff6 0xf1417d8a170272) (w 0x285c4b4815f0816 0x1b9417d845b0116 0x22e1d8880312e2 0x164a0dac9cf0ee1)) (q (w 0x6d44178201814e 0x111c0a787f30ee2 0x1cec4b886e50e0a 0x28343b841b58116) (w 0xece15a86e50d86 0x18fc2c680c71311 0x5c441684b50ee2 0x1cec1d889710766)))))) (q (q (q (q (q (w 0x23ac3f981b50116 0x219c07989888767 0x8cc10086c302e2 0x110422f855d0ee2) (w 0x25c437288eb0766 0x1fcc0da808b0e76 0x29c0af85928403 0xc2407989a08767)) (q (w 0x1dc41d986c302e2 0x1fcc100891108ae 0x1cec1d889710dca 0xb1a045c1b50116) (w 0x24f435d86a301b6 0x21443b440f38572 0xd641fa809f01e6 0x157449c85250882))) (q (q (w 0xbec22d88eb09fa 0x99425f81b5856a 0xbec22d87a30816 0x23e446686f68403) (w 0x198c2c883ef0102 0x20629e89bf0cde 0x215423583c713fd 0x2043b487670d1a)) (q (w 0x254c01581ef0382 0xfd426887b5063a 0x24e42aa8441106a 0x14f422d84fd0aba) (w 0xb4410488eb0812 0x250407c80f5030a 0x2674536402b854a 0x2063f887bd11b6)))) (q (q (q (w 0x804015c4090056 0x266c510885081eb 0x99425f81ff1226 0xbec22d87a30816) (w 0x3d42ac84390852 0x1024431808081f3 0x20607a80f9054a 0xbec35082b910a1)) (q (w 0x218a07ac9710dba 0x1b8c07a82a50056 0x3ca015c9710102 0x15141fa8865013e) (w 0x24e4249835b0882 0x23c427e81b50aba 0x116c15a82d111d6 0x63a040c53d12e2))) (q (q (w 0xa9c183830904d2 0x102c4b882750102 0xac17d87a308b6 0x1184090813c8103) (w 0x19bc2d8814f01b6 0x1bfa079c66d0c5e 0x3d637e86eb0d92 0x19bc2c880f31279)) (q (w 0x213c364876681e7 0x3cc05640f98ed2 0x9ac49e8039132e 0x4c03880f501f2) (w 0xc7401389530112 0xc3407e80f707ea 0xeec1d683e7030a 0x110441a84c30a4a))))) (q (q (q (q (w 0x13f42ae89390aaa 0xb8416888eb11e2 0x25c417d845b056a 0x19bc2c885e701ca) (w 0x1abc2a286630c3a 0x9e4a3853d0812 0xe618380fb0615 0x100c51e83390e59)) (q (w 0x1eda038c61d01b6 0x1bda044c699078e 0x2152079c687078e 0x3cc038868d078e) (w 0x157422084610112 0xe4134851501e2 0x9c2ac85570836 0x19b4317866312e2))) (q (q (w 0x14f420486af0a8a 0x1ce422386be804f 0x9c30e87030fe2 0x151433786630bce) (w 0xac04084090d5e 0x71c46640278a7a 0x115451b89130057 0x23ac4de89850882)) (q (w 0x262c4894081934e 0x1b7c21484d10342 0x18dc04085590aae 0x1abc2a286650cc6) (w 0x18544d389470a7a 0x27b41d9899a8103 0x26f44c284551226 0x244a044c9a711d6)))) (q (q (q (w 0x156436f842914ee 0x2041a484090112 0x269c4a389710c2a 0x2261d7899a8103) (w 0x26f44c2845513da 0x269c09c82fb11d6 0x1e14044885a81e3 0x25a407885590852)) (q (w 0x251c09c897105f6 0x29e2040c081134e 0x2260e386630cd2 0x1ef446d876f0a8a) (w 0x25a420487391496 0xbec04087f10f46 0x22c2b580270a7a 0x20606d889a804f))) (q (q (w 0x1d6a045c0d50d8d 0x1e04378844700e2 0x28cc2a286630812 0x1dfa038c53d0e52) (w 0x27c304843d03fa 0x289407488190da2 0x1ab420580cf02aa 0x16a42c8861d00e2)) (q (w 0x28cc2a2866f0cc6 0x111c29e845b0e52 0x1d6a038c2b50de2 0x1e0419c84a30102) (w 0xd641fa40f18de2 0x94427e80f38a4a 0x1b4404f843d135e 0x33c0aa8a2510f6)))))))) (q (q (q (q (q (q (q (w 0x21343bc86ad097e 0x1e1c15a807101e2 0x1e02038c6f1088e 0x3c625680810672) (w 0x2854519849703a1 0x1d6c078884d0d5a 0x236421e877f0da2 0x1bc422380710ab2)) (q (w 0x1e1c40b87870a7a 0x9c13a856f0ad6 0x36c447871080e3 0xce43b880f184d6) (w 0x3d638287890fe6 0x174417e80850491 0x16bc17f84d5057a 0x17cc2d085d50afa))) (q (q (w 0x28644e1833f0bca 0x9ac17980f1103a 0x1dc411187e909a2 0x10f44d788350aaa) (w 0x295405180a90dca 0x3d441780cf10f6 0x1e2440487a90fe6 0x1c1422381590e0a)) (q (w 0xac453f40858f12 0xe5a078c75f0416 0x261407880f5934e 0x244207bc94713ee) (w 0x284c04280f7134e 0x9c03887890ae2 0xce44c68402804f 0xd64292407181b6)))) (q (q (q (w 0x27c25f80f2810b 0x1aa438689c90e4a 0x25ac03888310e8e 0x20d438080db0f5e) (w 0x53c27e89390e7e 0x1d3c478820b088e 0xb8416886ed0d9a 0x25c422d854d05ba)) (q (w 0x1bb44e7872481e7 0x46c00381bd0452 0x99412a88f10566 0x139c46c854d0072) (w 0x20443a740398aae 0xe61a4840b0072 0x75207bc8111061 0x12fc1b1823900f2))) (q (q (w 0x11641f183c1076e 0x13f4185855d031e 0x12fc4ab407984aa 0x16a439280ed04ca) (w 0x15140cc866f051e 0x14ec24b870d044a 0x139c33e8a7081f3 0x55407c40fb8aae)) (q (w 0x75c07d86ed104a 0xacc08d80070016 0x278c45480790416 0x23642a680f70816) (w 0xe42ab84e709a2 0x46c159400b88b6 0x3ec03c80070416 0x2c07b874f0f6e))))) (q (q (q (q (w 0x155c27388d90072 0x664112400b88b6 0x1cfc3b48767051e 0x13ec00480fa8073) (w 0x1104223855d0dda 0xfcc26880390016 0x15642ab88d90852 0x2e4a3897101e6)) (q (w 0x65401cca3d0cc5 0x3ce04f89c880f3 0x1514296852b0b11 0x292c0e38a3d0cc6) (w 0x239c39c87f101ef 0x111c3aa859d0ede 0x1fc207cc56b0e06 0xffc2958545090e))) (q (q (w 0x18741f7866d0806 0x33c07485a10b4e 0x2ec539876f0e06 0x53c22380f9013e) (w 0x2c3aa86e30e06 0x15bc013854d12e2 0x3cc1fa400b8ad6 0x1de442683590d5a)) (q (w 0x1c43bc84bf0a4a 0x14ec27e80db1272 0x1e43948251092e 0x2702079c2e70de2) (w 0x19bc33185e70c3a 0x116c07940f98a8a 0x21c4368814f088e 0x3ce3c387410de2)))) (q (q (q (w 0x1ca425c858d0ef1 0x24e41d682510a3e 0x137c27e86f101b6 0x1fbc4a38429122a) (w 0x116c2a680f30efe 0x1d0417386f1088e 0x20a2079c7810f0e 0xa3c144809f1392)) (q (w 0x125c29d82250332 0x155c26880db00f2 0x1e043a088d90efe 0x53c223878701e6) (w 0x1bc43a088710da2 0x15bc013800b0eb6 0x11544c2400b8ad6 0xb8416886730416))) (q (q (w 0x118203cc9a705ba 0x180c2ae81dd0882 0xdec42f88d109e6 0x19a4317846f06ea) (w 0x179c2e186370c3a 0x1994331866d0346 0x71c0ca82250cde 0x11ac24b853b062e)) (q (w 0x19f430a865d01e7 0x19cc007800902c6 0x134407f800d1226 0x1b7c20d84290f0a) (w 0x1e42ac85570cb2 0x1e64b88947134e 0xa7c0a480f30e71 0x11b41a28901042e)))))) (q (q (q (q (q (w 0x134441f841b05ba 0x5c439040f38fe2 0x3ee06380d51342 0x3fe4ee878f0a89) (w 0x1ce452581c701f6 0x1f9c275820b13d2 0x13cc28087f101e6 0x251422b876f0aba)) (q (w 0x20fc2ab84290872 0x1e603c875505ba 0x1e2079c0d51129 0x1e6005856b004e) (w 0x25dc21489a71229 0x1d043c3894713ca 0x15bc2b5800b00f2 0x1a94074400b804e))) (q (q (w 0x28f436185a11142 0x1fcc34084c90542 0xb742b9873b11b2 0x1ea42a682fb0cfa) (w 0x36c28288710dca 0x165c11e40798ee2 0x40c1d4803300e6 0x90c09f81410806)) (q (w 0x179417f85af0b0e 0x71c51e88ef0be6 0x1fcc019c2f301b6 0x1fec15a82e70446) (w 0x21c4372814f088e 0x1c143b887890e76 0x13c416189cc80e7 0x50408182310066)))) (q (q (q (w 0x19042d7837b027e 0x71c47785e30bca 0x1fa43f982f301b6 0x1cc48888d9073e) (w 0x53c22387fb0e76 0x141443886e50e0a 0xce3c487570ee2 0x6c41fa840912a5)) (q (w 0x1ce0ec88430176 0xfd420584bf0109 0x13dc07dc09f010b 0x1cc36189c30b42) (w 0xbcc49c88350aaa 0xb544da87710e0a 0x1ce3ab82e709fa 0x40e34e80510f7d))) (q (q (w 0x46e143828303e1 0x1c14223845b00e5 0x472039c0330f12 0x4763ab81d91086) (w 0x72c352865309e1 0xce44e5833b12e6 0x1ea424984bf0f7e 0xa2a090c46b0a0a)) (q (w 0xeec090852503ce 0x18ac27b8461013e 0x47436189c30b42 0x21c4372814f088e) (w 0xe7c3b882f301b6 0x156420d891109f6 0x1fcc46c87e90eae 0x1e43c4803300e6))))) (q (q (q (q (w 0x1b94382814f088e 0x2c013875710e2 0x1ce05d8a6e8067 0x118404f850f0c31) (w 0x28f42d0862b01d2 0x111c2508771038e 0x20fc20d82dd029e 0x1b943f9873b019e)) (q (w 0x29cc509878910e2 0x2c3ab880300e6 0xc1a03cc54d004e 0x24ac14f818f04c6) (w 0x1e2416e807300f2 0x116c0198a131006 0x1c14013875710e2 0x3d44bb40338016))) (q (q (w 0x225203cc94713ee 0x3d61e582470a22 0xec002806f00e9 0x85c484811501c2) (w 0x5cc1858145028e 0x128407a40058d3a 0x1cec14f8a048077 0x13cc4e280050076)) (q (w 0x1dc43f9855d01aa 0x10e41d684d108ae 0x20fc53985571222 0x200c3c4807305ba) (w 0x21c42a680791426 0xcc013800b0eae 0x2e4a983f4800b 0x9e13980970621)))) (q (q (q (w 0xce06d80d50d45 0x3c00480c507e9 0x1e5a01dc4e914ba 0x18ec2e185910eda) (w 0x126c0d08a191316 0x1be0e3826b0a86 0x1ce2d0861d1031 0x29c0af832d0f2d)) (q (w 0x25e51680ee80eb 0x188a062c5df06a9 0x3d60e3806f0a1a 0x170414d8531091d) (w 0x4764ba8535022b 0x1cc43e9896d0fa9 0xa9a090c74b0fba 0x15542688121080e))) (q (q (w 0x1b6405587648243 0x1e5439887d30faa 0x48421780ab8e96 0x48633f868312e2) (w 0x2ae34180ab0cfd 0x13f418684650ab9 0x156416888eb11e2 0x4844b880ab085e)) (q (w 0x13ec4d389388157 0x1bcc21483010b2a 0x137c4a388350aae 0x4e61b785ea8243) (w 0x82c1d68303119d 0x1bcc21482d10b2a 0x251c27588350aae 0x15dc055812109be))))))) (q (q (q (q (q (q (w 0xbec28280050a9a 0x486504826c8157 0x156209ec42f0681 0x4f6217813d056a) (w 0x1b6c11180a70271 0x1f8c15a82e311d6 0x4f433241398f32 0x4fe257813d8a8a)) (q (w 0xb4447588f113e9 0x1d9403787d48283 0x9ac43a414789a2 0x14f415a876502b3) (w 0x58e002874b0342 0x28740b181470aad 0x143a587310fa6 0x1bec11d8296828f))) (q (q (w 0x13ec1d689a70a46 0x10a436c85950eca 0x51c26f8835087a 0x1d2c3ee877d128e) (w 0x24ba0a3c0ab000a 0x37c21b872705e6 0x101c08f810d024a 0x11343ae82b105da)) (q (w 0x58e217854d0e52 0x1f84203808b0d71 0x1ebc0b1813d0ece 0x184209ec4e709da) (w 0x4f44ca85dd027e 0x2ac37987af09ca 0xbcc486413d828e 0x1514354873f0dda)))) (q (q (q (w 0x1e6c176840705ca 0x19cc3ae84050562 0x1d044a3875f132a 0x2ac3d7813d143e) (w 0x1dc2055c147085e 0x1bcc26887f300de 0x2ac3f487570e76 0x51c2178559028e)) (q (w 0x2ae0a3842f106a 0x1104150870d0d6d 0x1d9427d855d0992 0x20fc21487d50b2a) (w 0x251c3e9873105ba 0x11bc23587d4827b 0xc742a286650c6e 0x4fe29d80bb07ea))) (q (q (w 0x13c1ad819b0d2d 0xfd4076840b06b2 0x2724337809f0b52 0x1adc0ae80d50a8a) (w 0x14ec43886d9027e 0x134427e87650fba 0x217a0a3c2e70aaa 0x19a43ea8163838e)) (q (w 0x66e29d85450cc6 0x1bec0e382f30cf5 0x1a5c4d387d502c2 0xf44291823b04ae) (w 0x154c2ca819b0f66 0x13f43b281470852 0x21c436c82b505ce 0x211a0a3c7dd128e))))) (q (q (q (q (w 0x1f4c50e87650336 0xaa426441618e62 0x4f43be814702c2 0x1f743e98a1d0e62) (w 0x51e0ad80ec827b 0x4f6002813d0155 0x289a0b0c3390189 0x66e236850505ba)) (q (w 0x1a5a0dac4571309 0x8ec121852307ae 0x23bc2c785f305fe 0x6d437d814d05e6) (w 0x13f43ea8765038e 0x10a415a82e70b2a 0x1df44a388350aae 0x1b6409e84df0336))) (q (q (w 0x2ac43880050e62 0x4f4217883e827b 0x2dc005419b8156 0x1d742028119000e) (w 0x290c4ca899b0017 0xaa452389470de6 0x2ac2178871080e 0x18420dec19b027a)) (q (w 0x1bcc52189950016 0x2e2178871128e 0x10141fa859f0519 0x27220e8c6f3085e) (w 0x17740ae853b095e 0x4643ae891513da 0x10bc4388a43132a 0x74404f80b7128e)))) (q (q (q (w 0x75607282a9148e 0x22a20e8c2a903a1 0xb5400581d51486 0x1de2005c42f0ab2) (w 0x2c0de41d5880a 0x2e0cd80ab027a 0x1b4c05b81190eb9 0x251c03c899503a2)) (q (w 0x10bc527820710e2 0x4f40cd800b080e 0x10bc41a400b8156 0x1c2005c13d0016) (w 0x1d942ae88470882 0x14ec27e87d510ae 0x1c64b486fb0fa6 0x1c403cc8eb0ab1))) (q (q (w 0x99427e80848157 0xcac0df413d80f2 0x102c1ae835b046a 0x21610183f5010a) (w 0x4f20cdc26b0ec9 0x1ba2055c7dd0156 0x156442b82b50336 0x1f743a580ab013e)) (q (w 0x23ac4ef40ab8cfa 0x269c37d407180e2 0x1c435b8a15027b 0x1b643e9853b0e96) (w 0x10a42ca8857087a 0x2ac33e80050872 0x1c600287dd0016 0x29943ea846b10d1)))))) (q (q (q (w 0x19bc33285910c6e 0x1554268853b0a8a 0x1f4c25688448157 0x1d2c3b280ab0337) (w 0x4fa055c77d0fa6 0x2ac42b855509a2 0x1c4409e40ab8fa6 0x151433785e704d6)) (q (w 0x1df429d874b0eca 0x9c434282fe827b 0x1c4415a81990a66 0x179c31b8a3b051a) (w 0x19bc33284490bee 0x88c29d854501f2 0xbcc06d82a31492 0xa8c1c68765029a))) (q (q (w 0xe7c0cd813d0176 0x10f421486d90b2a 0x1f4c3ca85050156 0x212055c9470efa) (w 0x29c36c89af04a2 0x1f7435b86e9013e 0x1d2c1358559056a 0x2163ee876510ae)) (q (w 0x35442b80fb1391 0x94427e815d0eca 0x2144388a4f0db2 0x1df435b87d30a76) (w 0x858fba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,19949194611137382822494212),(2,16979337303),(4,119860593524869),(5,139104395526231),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,886396201694690895436865437737),(16,277332120402534598015944507438),(17,8412544059460069523593),(19,28412155085388391460806675),(21,1022569908321486752808014635049),(23,103374594950219900188172295),(24,56826565865771390820551685318968942596),(25,711652309847171095),(26,13208337187768711176199),(27,1697874653382606856),(28,113945058951344181303648287),(29,5132036482521614609736889760186520),(34,10330568516987066195975),(38,3657476037802967013552518815928230494878187526),(43,178283314408939000453610389508),(51,8117414157133615865989),(54,7121258456903845126292),(55,3984960646211910934569),(56,9335137994166588940375),(57,1265563178176503830),(58,250093206342352544623625445398),(60,139102986444974),(62,8301967166263765680273),(63,1008912431551160473),(64,299612925046751744395705753631),(66,42041723991980810410619070636301746263),(68,933438225492907840121103376425),(69,36573806464465124410597401),(75,18135842811238431282331656),(76,128149162370373057381564435),(78,1080987064260829280),(85,42041723991980809377497810918963937367),(86,1033125766064871882756),(87,13208337187768912715823),(88,131949784924257),(94,1013429776952729720),(95,419269916614342248237778062503214271594502),(98,257515709381291294091886379016),(100,14647012062339038109700),(101,262462633466178954350228127773),(104,11437260579116945760281),(111,10604445847),(113,1013416031379914911),(120,76473450421188899544350840),(121,84628386433217748785111057),(122,34155991790806896419971113),(123,39880247617973512483042267437761552406),(124,299616552193177004301131112470),(127,36574064795469738422878230),(129,900799098364567561),(131,10404391531424638009371),(134,1139532766213562525),(136,999920078253432979),(138,257522661221262924919569956886),(141,70124671222156655263531157),(142,257522661221262924918764544022),(144,230498539772774873085302701470427350963989195387994116),(154,66497856896837421320347788),(156,3434695918866127648865157844216339742209679385),(160,76473450484232698465886397),(163,10330307299411914530824),(171,8892344075503711551645),(172,36574286156374983437623332),(176,2109625640724954896877488093446152),(177,108202661339699891323461673),(196,138554573168781),(200,13208413748962578186278),(201,13208413752811003355174),(202,206716307021865),(203,13134626775416653520963),(212,10773132750418941878276),(213,419247151880939454853230208444748456411142),(214,815247201609703581),(215,1085493417432424617),(216,101167217844357),(218,132505044115615),(226,17613609726801645310645872814238875652),(228,108203325431501441642864647),(231,487301631484059930168359232224634370834436),(234,123707943616576),(237,8412530502476195242009),(238,1459210814321369092),(239,7261835529744121302002566739337220),(242,89464347903039054343864345),(254,125908846977172),(255,1085495067438293168),(258,8412562077158187901096),(260,106115355779241),(261,12483674284),(264,4828598669015099560052797649971023293461110822),(268,101167217877140),(271,864795044384989340),(274,544994935452770340),(275,11363649242107861958661),(276,58337349301477045922070652),(287,99135754586070623149162501),(293,107598678076773038438522948),(301,102266461036689),(303,106115355779217),(316,1387141674136010772),(320,262470492037476332793191841836),(347,14905446628856040898589),(359,106115557081245),(361,103915996954781),(363,9335083946568651612280),(367,72846340947958439605567645),(370,120960977199261),(371,139100905971886),(372,139102986346653),(373,1842008532686258180),(386,869283245211435038),(391,80273342496835),(392,28412155085398837223964697),(395,67),(396,108311694327940),(397,13826064583),(399,65804006608978724842772776996427079746),(401,1459208065542299652),(402,1459221259950268420),(409,106115490029721),(410,8560226109437797523465),(417,99135754496000829826842632),(418,1080994217999302828),(419,13826056326),(421,12102005421855090458632),(424,1648379043718479911),(435,15053020595190753755202),(437,112709740839044),(439,10330568516986596392967),(440,113809252466820),(441,3969690555134157295794631275832246199942234148),(442,108211478896886720403791879),(443,120406322233476),(444,13208337187768711503919),(445,13208364209366676987945),(448,2271892347914856037619194541916176),(449,107598678058756989990314020),(452,990860094923604020),(458,13134545706772720951337),(460,8449514115399096279176),(466,13208337187768711651407),(470,1712335),(474,4706034071859284608588584395726993),(480,8892375592454497632431),(487,299616552193145467007030992916),(503,15237433991081509568534),(520,93091568025196665124528169),(521,126035128804232467466305562),(538,1540281106178498585),(552,279805883643345844957060694033),(570,106115489988641),(575,1085495068914524333),(582,108203030288100962167349295),(586,124829781698010181263736854),(596,8855464099249048592480),(597,1080963424491937820),(601,8855446054064213532768),(610,13134604256868827963428),(613,1769982831532654650),(614,8296352310013454361379438493581316),(615,1085491220019667089),(617,1396163716931960851),(618,10330568530181138620424),(621,13429734148748914294828),(622,13429788193594314162220),(631,1135037413527748780),(632,1648379043718479918),(635,10330568530181138620436),(636,11363739315200122454036),(641,131957436039342),(652,8892407118750864081056),(667,12618036865012607426579),(676,8295767999594828446152434102018073),(677,12618036868861838114889),(685,1139540462862344349),(700,1751936540138848260),(701,3481897),(702,1769950938648330244),(703,1787965337157812228),(704,108202919607636519910301769),(705,124824616366432827151122451),(706,1823994134176776196),(707,3514711),(708,28412966863738020437475350),(711,3383607),(712,3547445),(714,1008926177124515936),(716,1751958533056086060),(717,1769972931565568044),(718,1139516820744904852),(723,3514649),(724,3547417),(725,3318043),(726,3547421),(730,252559716987521837668862312452),(732,14462535618802949144606),(735,13208364209366677250121),(736,26297162157928486757777430),(737,3547433),(738,84628017435285879810891796),(739,14499618272979467206722),(740,1783483730447679532),(741,15385134060406556999730),(742,1819512527466643500),(747,2531609),(750,1026940575633997924),(755,3547447),(757,419247152002633912475140212972383449022470),(759,1391626030229389320),(763,3547457),(764,2804229396311583113222),(766,3219781),(767,3252549),(768,693269394247027544480156811270),(772,11363649245956354228265),(773,3481929),(774,3514697),(775,80273342496875),(776,981897982156013608),(777,14610298737421724516418),(779,1026900988382969956),(782,3383639),(787,900800198816596040),(788,864771401797632064),(790,15348127970173423058976),(791,3514721),(792,1134987379439861884),(795,3416421),(796,3481957),(798,15237474523479968129046),(800,3481959),(804,1080944183911415920),(808,80273342496854),(811,869283249305419806),(812,1085473625686139025),(813,15237560107816880586802),(814,80273342496822),(815,80273342496870),(816,684627416702812184),(819,3449209),(820,3383655),(824,1008886589873487968),(825,981897982156111924),(826,657604719426961424),(828,3416445),(830,1139543209829376169),(834,3969690553638714945877731433676775144420655140),(837,3657650282149774601021430936966082725358764057),(839,8892393620597372362921),(840,11363649245956488470569),(841,596755109204251885999418310672),(845,99135754491495030840434713),(850,14942159953224739758086),(855,109962438058089),(856,983027757818548728225922727940),(867,4464575966839457521686),(873,119860593524856),(880,28317776302989068642130713966038496449290116964356),(884,4464580473187864035348),(889,16980476129),(890,711649014467035166),(900,12617996332616565071891),(901,12618036865013211799574),(902,299612623073582792313586130969),(903,3456759802610970293228846808983953707041439748),(904,11437373174605322534943),(905,262463237744553761983627837444),(906,9298059812248247607377),(907,8412706201693186064516),(908,138554572218465),(909,262470492037476332790507159556),(910,76171218835661061310644348),(911,99135754595085519656919108),(913,869298093987963025),(917,8892402627798036652237),(921,1008898683628757088),(923,869278299288141848),(930,123710025072775),(937,119989097627488584571437060),(942,123709823869082),(943,16980345005),(950,10920940888539839766533),(955,1139542662422692044),(966,62871706577752443885592712),(969,1031425481885687956),(971,11363649242107862130708),(973,900818887359651892),(974,138554572800120),(975,138551350993009),(976,120959433875589),(978,8892402629996791070865),(979,138553766912117),(981,80273342496888),(983,125356406153333),(986,125357748330601),(989,9335083947120890716324),(997,8265132205116064530484),(1004,68009198643308840133836824),(1010,15089828501747556081668),(1020,1139536614570983478),(1022,8301904120267162320926),(1024,108202919607636518030991401),(1029,28412966809682178847457288),(1030,108313439240333),(1031,12618009843414641926169),(1033,886458763716739087168616841238),(1034,18740379584583234373206036),(1036,1540282755446104086),(1037,1396149973036736534),(1038,11437373172956055117855),(1039,93091568025196665124397081),(1040,11363568183911840456729),(1041,8117252007752800960536),(1042,8744567407048492089396),(1043,11437373172956055117849),(1045,13208364209916567396422),(1046,10268639304),(1047,8053653528),(1049,725145517147291678),(1050,139104396026076),(1051,1396163717401862163),(1052,833250051756654632),(1053,869283245211238424),(1054,92369245175848),(1055,139102986444981),(1056,8117382627535962505240),(1059,10268442696),(1060,2941271),(1061,287228385649131817761157406740),(1067,1026943868463816800),(1068,8412616116501197168692),(1069,119860593524790),(1070,76171219038349435975631020),(1071,13208332683068834390054),(1072,103366442524819),(1075,869295894964723865),(1077,7221300425026880611669835067326469),(1078,3416373),(1079,8855464059666629992472),(1080,16980025501),(1081,725163659089330240),(1083,13171443699621292458022),(1084,89464975227449398050234376),(1085,232759023736076107084845989908),(1086,16980385980),(1087,1139531664151330880),(1088,1080947481573335064),(1089,1013416029701980302),(1090,127558718398628),(1091,99135754459968184181399577),(1092,11363716799950899028004),(1093,1396149973036736550),(1094,106114684551229),(1096,28412966809694825110355993),(1097,869295894964723869),(1098,10330613552982870114321),(1099,1261096408027660296),(1100,106115557138606),(1102,756683907134595081),(1103,648565628093014025),(1105,7121289990348714795153),(1106,1261089811427696662),(1107,11437274089914821238809),(1108,86867257270295),(1109,10367592616121956859924),(1110,1396146124611698710),(1111,1261083214357930006),(1112,99140034442368754744082440),(1113,127558718095493),(1114,1540278906014556182),(1115,22972247214602081519443974),(1116,107598678076773038303895588),(1117,14765162565),(1118,1085498367650930864),(1119,124825649627337670324174870),(1120,869295895300276369),(1121,99136086640974748803276808),(1122,62870636662092569238446216),(1123,15100477512),(1124,66497856833787026402869393),(1125,869298644079460476),(1126,124825428261900238379884582),(1129,103366643671197),(1130,66497856896837421320347796),(1131,109959283810345),(1132,139104396026044),(1133,1080973869248733255),(1134,8892402626148500578480),(1135,1067447680156934276),(1136,65974388989991),(1137,1085473625417883808),(1138,1080989266169765993),(1140,1031425481885515909),(1141,139101174472878),(1142,68916889267324277317238932),(1144,132504104681649),(1145,1135011022027219100),(1146,138554572218433),(1147,1080973873006977129),(1149,125355601207437),(1150,108202698242201286787850313),(1151,1080994217999442085),(1153,10330320812410021150725),(1154,999905232497664157),(1155,93695551328666361425813529),(1157,1135026966690889852),(1158,13909236883231651323929),(1159,108202698242201285109932073),(1161,119860593524838),(1162,981897982156210240),(1163,11437373169107428777991),(1164,869298093987979421),(1165,10330316306611169271816),(1166,170982179242088),(1167,13208332683068297371689),(1168,881451091183166767883663024196),(1169,869298644079050780),(1170,36574286156359588261314568),(1171,99135754491495030974652441),(1172,1085489568940466345),(1173,106115020169376),(1174,9297974246605583335548),(1176,1085473625686147217),(1177,138551350992993),(1178,11437229051169768464409),(1179,3088743),(1181,2941239),(1182,11363739317949035880468),(1183,119860593524822),(1185,1031427681110368425),(1186,1080983771162443888),(1187,16980517069),(1188,1139543211507302486),(1189,53198639737299335484866695),(1190,711616023815725079),(1191,107599010100150317097787465),(1192,11437274089915626545177),(1194,2353026940507877404979661744947236),(1195,8560081976655523119113),(1196,11437445226701466550279),(1197,15237433991081509568537),(1198,1765472634030112814),(1199,1693419985244168233),(1200,905331838540906661),(1201,8892375604549595537584),(1202,626470203877201505787961016374),(1203,13208377720165357969481),(1204,1139516819939516569),(1207,12618036868861838041110),(1208,16980123805),(1212,5132016674272060070901730235187335),(1213,15200585535083281694728),(1214,107598678099293235598630948),(1215,12617964804669589348377),(1216,3088695),(1218,16175055023),(1219,8892402623947866505385),(1221,107598678076772488547999780),(1223,8892344075504718184593),(1224,72845344589573134576918664),(1225,15973753039),(1226,16175079631),(1227,1540282755446136851),(1228,1085495067505451184),(1229,981897982155882520),(1230,131949516365897),(1231,107598678058758090038738980),(1232,1080985967098323094),(1233,196270946680936),(1234,15973752991),(1235,16174932127),(1236,1818735),(1237,53199193144132843315757192),(1238,8302034753246813757597),(1240,10330505461644010897425),(1241,11363757332347545362452),(1243,1693419988130013225),(1244,1013431975908999325),(1245,1013430876397371551),(1247,206716307046453),(1249,15237433991081979469849),(1250,16108085391),(1251,12027736547755672788998),(1252,36574286156359588261314580),(1256,909407),(1257,33854018603818425759678508),(1258,72845197060661489580671112),(1259,10330568523584068886553),(1260,1139516819939524761),(1261,8892344075504718569632),(1263,1085473625686220953),(1264,299616552193145448315199102996),(1265,684615317376630808),(1268,1031430430090764457),(1269,10330307299411780313096),(1270,981897982155915292),(1271,1008928925768999008),(1272,10330568524683647590420),(1273,76473413554725100748800159),(1275,122609238007928),(1276,648584323548848153),(1277,752181411314696312),(1278,9335133490565619351724),(1280,53199193144125146398785671),(1281,123710025072760),(1283,76171219011325635698483372),(1285,421967748551138058346705483395675688509462),(1287,262474421489161483201370275844),(1288,62871780364728738858016904),(1290,299616552193145460409961259033),(1293,1080989262948409417),(1297,711634717660880919),(1300,981897982156275784),(1301,7121168344774290382871),(1303,131956697145449),(1304,16979968157),(1306,72845455265533977341075592),(1308,1139542662422692049),(1310,124825391327875843876003871),(1311,8892344075504718160017),(1312,8621046651157975999391358970568708),(1313,9335137992517052965023),(1314,10330469431197724491796),(1317,1080956277666685031),(1318,1026904286045216792),(1319,139102986346670),(1320,131956428709953),(1321,1080973869852729416),(1323,648584319790686217),(1324,287228385206301860954808418323),(1325,732891939054826197901231071257),(1326,125908712800453),(1327,10330505479785952755729),(1328,85768350007324),(1329,123160269267102),(1331,7221300425027028199148617258672169),(1332,14764515349),(1338,11363649242107862032389),(1345,299599625423736802445373915156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742546,get4 s2742546 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742546 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c3b280d51505 0x1df40ae874b057e 0x1a1410785cc81f7 0x10d417f853304e2) (w 0xadc37d82f312a2 0x1f5c3ca8223036a 0x1f5209ec39f02ba 0x13441478199044a)) (q (w 0x1a9409e82e70aae 0x18dc30e80ed005e 0x27c2fb85e70b52 0x272433786650cc6) (w 0x57429d87950a8a 0x3ec42b876501aa 0x10f421486d90b2a 0x251c05586b7010a))) (q (q (w 0x2c3e980710efa 0x1652038c0050fba 0x20d4042c4290872 0x13ec1d6851e8157) (w 0x1c426f84bb0156 0x1522038c00b000a 0x27b442d86f50c1e 0x266c3398009001e)) (q (w 0x110422684530e8a 0x19f44b884fd0aba 0x10bc03c8407128e 0x2ac27f89928157) (w 0x142a685770d06 0x10bc03c82fb0a0a 0x2ae0ad89b080f3 0x48207dc0a71279)))) (q (q (q (w 0x48613c81a510d6 0x2e005807900e1 0x82a03cc44d0ab9 0x11343ae82b1130a) (w 0x15643af899b027b 0x4fe2178407128e 0x28a404f84ad0dd1 0x9ac09e88ed0bba)) (q (w 0x494345414d856a 0xac4306879b05da 0x1514226875d0cda 0x53442c87470ce6) (w 0x10bc4a385590ebe 0x15620a6c4050f5e 0x216c217875f027a 0x4f609f814d128e))) (q (q (w 0x46400380b70e2d 0xf3c33040078eba 0x14ec256809f0dea 0x23b4006800f0176) (w 0x24542ee8a290012 0x21c44a38a43000e 0x1e2178a4f040e 0x14cc23585b50535)) (q (w 0xbc1fa831d08de 0x3b404f80a50142 0x16a42f380d51392 0x187433286370cde) (w 0xbe29d85450cc6 0x265409e8405000d 0x11344c280f0800f 0x10bc4a385590da6))))) (q (q (q (q (w 0x26540058071000e 0x1c4217883500e2 0x2e04f83f4800f 0x26fc337859104fa) (w 0x14ec254876504d6 0x156415a87dd0fa6 0x29613586e880e3 0x25a435b8765014e)) (q (w 0x285420486b681e3 0x15541c980708233 0x1c62a687770f96 0x3d63b280f50fa9) (w 0xdd424682710e25 0x1874334829b09a6 0x19bc33181a30bce 0x11ac29d8545044a))) (q (q (w 0x2ec114413d838e 0x35409e87d4827f 0x83410e813f0d6e 0x155c26883450406) (w 0x153407a874b05ba 0x1f4c25487d70f2a 0x1df403887650872 0x1f7400387db14a2)) (q (w 0x9644fe40f5800a 0x6640fa81f30602 0x7041aa82250086 0x16fc42f85090a0e) (w 0x1df43d984c10672 0x29443ed80710872 0x19a43ea80f50e62 0x1514336860d0cc6)))) (q (q (q (w 0x1f4c29d80070952 0x1b62038c0050fba 0x14ec25489710232 0x14528877d0fa6) (w 0x1adc06588268233 0x46437d896901e2 0x179c334848d00e2 0x1f5c2a2866f0cc6)) (q (w 0x14ec25489710db2 0x1df43b280f50e62 0x1f7400387db14a2 0x143e987d508d6) (w 0x52451589c880e3 0x167449586b7013e 0x1cc4038874b00fe 0x12a43e9853b01ea))) (q (q (w 0x1f740038a510efa 0x22ec0264071800a 0x2004269809f09ea 0x9ac0e38917127a) (w 0x19a433785910bce 0x1514336860d0cc6 0x1d94026c3390a7a 0xad43ea87d70f2a)) (q (w 0xdbc35b40cb8ab2 0x7f404f88470bd6 0x16a42c880cb0f66 0x1f5c3ca85450cde) (w 0xad429e89710db2 0x1df42ac88eb0446 0x15542748595081a 0x1cc42a680850f96)))))) (q (q (q (q (q (w 0x20ec22b89a0810b 0xa6c06380db0df6 0x26fc045866f0bce 0x472065c1c704d6) (w 0x3dc37d40f181aa 0x13cc2ae844108ae 0xccc35b80d501fe 0x12cc065874b05ba)) (q (w 0x1d9439887d5038e 0x1df43ed84b3010a 0x32e4e888be810b 0x10243d983390102) (w 0x1f544b486fb01b6 0x3d63b289bf0cc6 0x3544138a0b0dd1 0x3d435b8a15014e))) (q (q (w 0x9ac4df866f0bce 0x25c436c87d70a7a 0x250a07ac77d0eca 0x1d2a07bc2dd053e) (w 0x1f5424e80f701ea 0x29443be8071010a 0x1c00287dd0fb6 0x68411287f080e3)) (q (w 0x25f2042c7390fce 0x1a9c35c80f58342 0x22c05386ca81ef 0x3d409c4119927a) (w 0xad407b81190e4e 0x18dc33785910b52 0x1d9a07ac5450cca 0x24f413c87270342)))) (q (q (q (w 0x3d435d86dd014e 0xad437984d1010a 0x19bc2c889710ab2 0x20fc3d788e50a8a) (w 0x35409e4085885e 0x25f40ce873f01eb 0x1d343aa87370e9e 0x2143a887430e4a)) (q (w 0x15342a286650c6e 0x1ebc47286f309a2 0x2162178407107e 0x3de39c8a670fcd) (w 0x15b43948a670efd 0x19942c8863701ee 0x239429e85450cde 0x272426985f881ef))) (q (q (w 0x179c06a81c702c6 0x198c33481c90cde 0x11bc3b7853b0a8a 0x1514332863708d6) (w 0x1b040ae87f10a76 0x1e1c3f384ab080e 0xdf447287550e72 0xad404280f70eee)) (q (w 0x1bcc268842f0ab2 0x1d6a08ec00700e2 0x1e0c4be819d01ea 0x151433286370eea) (w 0x101c42087810a76 0x15b4394877f0e82 0x13442a680f7023a 0x10bc2ac82b50de6))))) (q (q (q (q (w 0x1c038808511ca 0x22c2038822810b 0x1d5439c89650fe2 0x1bcc274846d0a9a) (w 0x1aea07ac42f107e 0x1af435586b3009a 0x2fa026c3170d4e 0x2854053830506de)) (q (w 0x16a417d87270d9e 0x14f42a2866f0b22 0x46405386dc817f 0x164402680bf127a) (w 0xad429e85450cde 0x1364b8842f0ab2 0x1e6c05fc1c701e1 0x278c392873f0e9e))) (q (q (w 0xbec2a680f5009a 0xec20288f7081a 0x20fc4b886f3080e 0x20fc20382a7085e) (w 0x15b448a404d885e 0xce407840f5928a 0x1ef43f880f7838e 0x46639c89650d82)) (q (w 0x1e0419c80bf0eb5 0x15b439486ad0ef2 0x101c20288f70232 0x1bcc04284e9009a) (w 0x1360388007000a 0x23ac08cc5011325 0x236a08ec42f0ab2 0x292c0e380f1080a)))) (q (q (q (w 0x1ce436087f90fe2 0x75209cc42f080e 0x12740e380f10672 0x1e0439486ad0eb6) (w 0x47420381390ada 0x2140268071000e 0x2e005893c809b 0x26fc042c66f0b22)) (q (w 0x153439b886f0d56 0x1ddc1c98559056a 0x1d5209cc6f3085e 0x1c6a09ec6e301f6) (w 0x1c2c29b896707d6 0x4fc2028746827f 0x8941ba846f003e 0x1d341c4874f08d6))) (q (q (w 0x1874334813d0016 0x199433185910c6e 0x35418b85450cde 0x13444b882fb0a9a) (w 0x20fc3d78559056a 0x10bc3bb839306fa 0x131c090400b8de6 0x133430183230b7e)) (q (w 0x9bc0d3819708de 0x9e43b385330a6a 0x16442d480a70dd2 0x187433286370cde) (w 0x1b3c4df86630cd2 0x25c447582230ed2 0x156415a86f309a2 0x1ddc1be883f0f5e))))))) (q (q (q (q (q (q (w 0x1cfc09c800b085e 0x4e4217883f0016 0x220c351400b945e 0x198c45f80c701b6) (w 0x15742a284f3138a 0x14f435d84b10672 0x1b0439b86ab0d66 0x255c1a941218a9a)) (q (w 0x11ec19c82090382 0x1b7414d831d08ee 0x179c30683f514c2 0x19bc336809f014e) (w 0x35413589bf0dd2 0x122c424897e8273 0x198c2a285290a56 0x1e6c2ae84f3117e))) (q (q (w 0x25c406a81390e9e 0x14cc2c04139907e 0x198c37484f30cd2 0x26fc05387690aba) (w 0x4e439f87610d9e 0x294a09cc83f12e2 0x48409c813d933a 0x2c01d844d080a)) (q (w 0x20fc15a82d1080e 0x10bc379855912e2 0x1340388007000a 0x1ab2005c071023a) (w 0x15b43aa411d9102 0x1ebc2a280850e82 0x1ddc1c98559056a 0x2c03886f3085e)))) (q (q (q (w 0x5740174121800e 0x10bc3c387e70dc6 0x88c18b86f309a2 0x1ddc1c983f4805f) (w 0x1bc209cc6f3085e 0x27244f0814913e6 0x1b4429d8139013e 0x4e6438842f0efe)) (q (w 0x4e42b6802f05cd 0x76406a812110e2 0x101c08e842f0ab2 0x1c0058071009a) (w 0x15b4003876f005f 0xbe017800b0eb6 0x4863ad856d0edd 0x74c02c80770081))) (q (q (w 0xfa418d820b06ee 0x37c1fa84690662 0x4340888127024a 0x101c22686f309d2) (w 0x1d7415884050ebe 0x198a020c42f0ab2 0x160203bc0d5092a 0x25fc31086411352)) (q (w 0x1dc2a285290a56 0x1ef43f888db01bf 0x1de419c80de821b 0x15b408640df90fe) (w 0x10417680df81be 0x1d74158844d009a 0x101c202811d0ab2 0x1bcc01784e901ea))))) (q (q (q (q (w 0x1c005842f0ebe 0x1c005812100e2 0x26fc19480848083 0x1de2026c755021a) (w 0x21403b83290672 0x15b43a08781137e 0x113c01782b5009a 0x15640208407023a)) (q (w 0x1c0058071085e 0x1014203811d01be 0x104003800b089e 0x2c0908071085e) (w 0x101409e400b800e 0x2e03880070016 0x69c2be85370645 0xa6c238846f039a))) (q (q (w 0x17642c7861d0c72 0x354135827d0baa 0x1dc42a1846b0bfa 0x1ea43bb87e906fa) (w 0x1fcc15a86f309a2 0x156420386c3014e 0x1b94217883f0eae 0x190404c402f92e2)) (q (w 0x14a4295857d0b02 0x1754075827d0096 0x3c445f81cd0b42 0x13cc19c80d504d6) (w 0x157408087bf0ee2 0xec226875d080a 0xad437987a9005e 0x101c36180a70fe6)))) (q (q (q (w 0x1d5c2ac88eb0232 0x25c4372842f107e 0xbc24f88c6805f 0xbec2ba87f30cfe) (w 0x2c40180050a9a 0x4c2002c071000e 0x29c08086e508ca 0x1c144258311013e)) (q (w 0x156415a844108a6 0x1bcc21787770736 0xbe13587e90a86 0xee10f85030ab9) (w 0x10bc2ac812b07e9 0x1b0c01784690076 0x1e242ac8757080e 0xda40058a39000a))) (q (q (w 0x10bc00387770726 0x242017c0710de6 0x8ec34e804308ca 0x168417f80ab01da) (w 0x10143df89c30be6 0x1104229870505e6 0x1ddc1cd8a39056a 0x57421785590de6)) (q (w 0x3543c488710dca 0xfd201dc4070d86 0x21c40c6824f0236 0xfd404f84508083) (w 0x70402081750d3a 0xce405f80f10e76 0x10143f984c10f7e 0xb9c361803b08d2)))))) (q (q (q (q (q (w 0x1564401802f080e 0x28e400580050f12 0x10bc00387770726 0x2c3b880710de6) (w 0x113c24a85a0805f 0x1efc3698339148a 0xac420287f30eba 0x156437282ed014e)) (q (w 0x3543c4842f0ebe 0x1bcc27484070d86 0x16043f9403b8eae 0x28c02381ab0a52) (w 0x10143df84f701da 0xbfc2858241048a 0x21b432085a70be6 0x17842f185e50b1e))) (q (q (w 0x1c1417981530e22 0x1d5c135803b05ae 0xad400388030f52 0x1e24236842f0ab2) (w 0xbc20386c301aa 0xee0058071000a 0x22ba020c0f70f7d 0x8cc45f81f30b42)) (q (w 0xce423b855d09e6 0x1a7402c8978809b 0x2dc14184510f56 0x15641fa87a1013e) (w 0x6cc0e0804d085e 0x10419c873b01e2 0xb9c372815d0fe6 0x200c06a803b10e2)))) (q (q (q (w 0x1efc3c48559000e 0x1b0c2178a03080a 0x1bcc01784e9080e 0x1dc40058071000a) (w 0x127c3f940058016 0x1c400284050f7e 0x16003800b1006 0x3da003c8ab0b89)) (q (w 0x1104201400b894e 0x35433180770c3a 0x170c0e38210805f 0x1060d084c50077) (w 0xff2026c15f13e1 0x1f92038c313062a 0x12448140778092 0x2662fc8796810b))) (q (q (w 0x1fb2055c0d90ea5 0x257206fc4c70b7e 0x16fc42f85c7045a 0x6419240df81be) (w 0xba07ac355069e 0x28c17540f78672 0x304036410d8152 0x46625e888480db)) (q (w 0x18741f784870805 0x1d3c25187468237 0x48619c8886823b 0xba095c7fd0e51) (w 0x29c4e441398f36 0x58e025823e829b 0x34e069833f0805 0x73a0c6c3ed0e11))))) (q (q (q (q (w 0x12420cbc3390a6e 0x66e33488bf052a 0x2b20d1c2631145 0x19a40cb4095812a) (w 0x30c47440ad8c3a 0xde01b85448187 0xff20cbc1c30389 0x6d61d283a30a62)) (q (w 0x2a40cb80c90535 0x2412064c26b0146 0x3344e441bd88a6 0x716002877a837f) (w 0x1a5412d8a0106ed 0x10c028872f0662 0x92c1ab869b0f8a 0x199433686370c1a))) (q (q (w 0xc743e384a3137e 0x134423483f50776 0xac409281270252 0x155420c8a310a7a) (w 0x1ec435a87490ab2 0x4441748005080a 0x20d43e24111884a 0x49625884ad0f9a)) (q (w 0x494374826b0ec5 0x29c2ac87b1056a 0x1b5c35a8749080a 0x4460028111084a) (w 0xb9c2b689850f99 0x71400284250ab2 0x101c2128111107e 0x13c0ad80368223)))) (q (q (q (w 0x49e0288036824b 0x246a0e2c4df0f89 0x260444541c9809e 0x74648e829c839f) (w 0x1c7a0eac42b05c9 0xb2c07d41e7893e 0x3b400a80e881f7 0x73419f80f08403)) (q (w 0x81e0c5808e8407 0x22ca108c2c90821 0x103c06f42178372 0x1874334894f0e16) (w 0x168c2d083a30c6e 0x11ac40580ed018a 0xc22114c3390932 0xa2a118c183059e))) (q (q (w 0x1302119c29f1132 0x7d4132820913d2 0x1d220fac29f03de 0xcdc1a74239800a) (w 0x8fe2528544847b 0x21b431b88b9044d 0x17620d3c1a70a86 0x89e13585d51482)) (q (w 0x14318855f0da5 0xddc1b58371127e 0x4be034812e8483 0x4fe30e8669027d) (w 0x1e72122c005100d 0x26dc3594247800a 0x94429c86c484a3 0x28c2be4251800a)))))))) (q (q (q (q (q (q (q (w 0x12c02380ac84af 0x71c2358954815b 0x96e0e388ac84b3 0x452003c26b000d) (w 0xfd208ac1c70672 0x12dc0f2426d8846 0xa7c13281f083cb 0xe540e3887684df)) (q (w 0x89a13ec49b08d6 0x9ac304827d0642 0x9f6179881c844f 0xc2a041c2370105) (w 0x9c40cb4283859e 0xa1e0bd830c832f 0x5b41848255059d 0xf644b142959126))) (q (q (w 0x95447588d8852f 0xaa62b087588547 0x15fa041c3b90105 0x2562023c04b008e) (w 0x9a43914035806a 0xae613487a4856f 0x94c12f82cf0269 0x94e0548256826b)) (q (w 0x1b5a0dac3a10369 0x95e3a486b5014e 0xc8a15ec55f0d81 0x90432440198032) (w 0xd3444b8468857f 0x15b43bd42c38776 0xb4612387ce858f 0x1e1a16ac1811371)))) (q (q (q (w 0x1f3216bc79f11ea 0x1e72163c7cf058e 0x157c3ef42d785ae 0xb9652e847c85c3) (w 0xb9e211842d0c21 0x27aa174c5690fb9 0x1142bf42ed814e 0xd444154085810a)) (q (w 0x10b436942fd8322 0x114c4f743018846 0x1f60ba807c8607 0x84214bc4b9052d) (w 0x129c09042118a82 0x77e13581de8243 0x1ac209ac17f0269 0x28c52c407180e2))) (q (q (w 0x53629e814c860b 0x45212cc49b04b1 0x126c0204115894e 0xee24d803a8083) (w 0x1fd2056c0550159 0x1faa188c7c10946 0x1da2189c7f5092e 0x1b1218ac7610946)) (q (w 0x109c4d642bd857a 0x1b5425186dc8637 0x1f0425b873c8643 0xcae10784708647) (w 0xcb62a082cb103d 0xabe15782ad0531 0x1cf2198c0050f8d 0x2dc1464337800a))))) (q (q (q (q (w 0x2a40ef433b8332 0x15ec2f0886d0f2e 0x77e14d85e30c82 0x198c2f386691025) (w 0x71c11f833f8cde 0x27442c44341894a 0xd16295852d01fe 0x9be499826f0e31)) (q (w 0x9ba1a6c20903e1 0x71c39e81b3097a 0x1e9c3ac83450382 0xd32137c7df0a7a) (w 0xd3614f81b313d2 0x3b41a8c1670d3d 0x13e2031c04300c6 0x1b9c036875904a6))) (q (q (w 0x1eb42be820102be 0xbec38382f90bd2 0x132c24485ca84a7 0xbe41f685e90802) (w 0x72c06a829304a6 0xdcc402429385f6 0x18c1cc89290fd6 0x122440d87c10eb2)) (q (w 0x11142f386370672 0x199448684410886 0x1eb42a280f90cde 0x1d6207cc1cb01aa) (w 0xd4e29e87a70366 0xa6414e827101f1 0x151433785e701aa 0x110c223829281f3)))) (q (q (q (w 0xe0c0fe87ea8527 0x283c1e184610836 0x2494100809f00ae 0xce40aa87c11392) (w 0xffc201825307d6 0x1eb43ff8293132e 0x72c39e820301aa 0x199431b866f0b22)) (q (w 0x19b431786630c3a 0x12ec38c42938a8a 0x14f43d38759069a 0x17e409f84dc86af) (w 0x11ac238899f070a 0x192c0f781b30fd6 0x249410086a50086 0x1b9c0af804d0142))) (q (q (w 0x22243ac829f00da 0x164431b82090e0e 0xaac0fd82f5055a 0xa4c33786650cc6) (w 0x1ffc0e083570a8a 0x1cf410180d50f5a 0x111c1388252827f 0x16444ad829b09a6)) (q (w 0x151433786630bce 0x4fc07f8345045e 0x4fe39e820301aa 0x74606a834503a1) (w 0x7440e0835701f1 0x1fd207cc73d027e 0x14ac29c870b000a 0x275438c413f81aa)))))) (q (q (q (q (q (w 0xa6c0e0827b0332 0x102436280630556 0x9c42c885e7055e 0x1e9c2a2866f0b52) (w 0x3e43fa41fb8f82 0x1d6414f81ef0332 0x1024362806303f6 0x704178878b0412)) (q (w 0x179c2d4829b0532 0x9c415585450cde 0x7ee39e87c10f4e 0x1f040fd84050fbd) (w 0x57c0a641fb8626 0x1d6425d834c84f7 0xc32149c53d0f4e 0x962155c265054a))) (q (q (w 0x1c643ef4259833a 0xabe20387de855b 0x201c3c582f18ade 0xd14203807e868b) (w 0x23340e3877280ff 0x1fd419c83550c0e 0x1c543838053088e 0x1cf40c281710d3e)) (q (w 0xc8c3e084070fbe 0x201203fc07f0812 0x1f7c03f856b0e3a 0x1fd203fc807080e) (w 0x201a191c73d094a 0xabc150878b0ade 0xbc61788806855f 0x1f44178807f0f15)))) (q (q (q (w 0x71c3fa407f855e 0xbc61a98884855f 0x1de074807701dd 0xd16110839b09dd) (w 0x171c023834306a9 0x11e278864d0c9e 0x180403b86030031 0x1d5a03bc0450bf2)) (q (w 0x22d414c43438abe 0x3121abc58f0c3a 0x16a40e443598792 0xd7625b892686b7) (w 0x8e43ac83430ea9 0x6341008a0e8687 0x111c0aa880f019e 0xdae202811c86c7))) (q (q (w 0xaa21b7c0cf0805 0x8e63ab874b0472 0x8e2110c22111bd 0x47409c42a9880e) (w 0x4763a7873f0eae 0x14ec3ac88250de5 0x4e611c87570a72 0xdae11c836b0ead)) (q (w 0xdac2a284050239 0x141409c87570472 0xaa4354411d8e92 0x544492411d823a) (w 0x4741a1413980a2 0xa8c10288f0823b 0xb74183826505ba 0x134403742058542))))) (q (q (q (q (w 0x8e641a85550f8a 0x238a0a0c1410aad 0x10143e142a98542 0x47415a80a48687) (w 0x25c441f855904ae 0x2962038763085e 0xd0c3d884b10f86 0x15ac2af87d10687)) (q (w 0x24fa1b5c7cd058e 0x1094219851f09f6 0x1ec441a84df07c2 0x124c24b84a30f8a) (w 0xdce22789da86e3 0xdcc4a4844d0221 0x265449f4111885e 0xe0e212843306ef))) (q (q (w 0x4441b54389906a 0xaa6154811c8223 0x9ac1bc82f50dc1 0x69415a80d1127a) (w 0x99408e830b0ec6 0x11ac3c887c91256 0xbd44e940d1892e 0xdec483891f045e)) (q (w 0x344397819d0ec6 0x11bc203801f0d6a 0x179c2c886370cd2 0x89433786650cc6) (w 0x14143e484d10a8a 0x3463e2849708d6 0x72427982b90d29 0x1ad43b180cd06f6)))) (q (q (q (w 0x19bc2d487c5080e 0x1cbc11f86630cd2 0x114c37c87c701a2 0x158c3bd83db08d2) (w 0xdac08887d10a72 0x164407d86d68573 0xc2c33786b5059e 0x1d8c27e89bf0556)) (q (w 0x24ac132811d0a46 0x1f1c24b80d10572 0xf6c23484530df2 0x158c3bd853906d6) (w 0x3463e281110fa2 0x1574185851705bd 0x1ad2155c0fb0dae 0x19bc2c882ab080e))) (q (q (w 0x24ac132811d137e 0x1f442b1877b0ec6 0x1f143e384970222 0xdcc49f844d08d2) (w 0x82155c36b01a2 0x253c1bd891f015e 0x170c31b866903c6 0x14c33786650cc6)) (q (w 0xaac397823f038e 0xf8423584970f62 0x11a43e387630d2a 0x24fc206844d131e) (w 0x1e443e480d106e6 0x1f4429c836b0a0a 0xdda010c7c50222 0xdac010842d0846))))))) (q (q (q (q (q (q (w 0x1b5c0de86f88043 0x9ac07d82a7126a 0x2be35a876304ea 0x8ec134889f10f1) (w 0x6f644c811c81a3 0x164406880af0616 0x19bc0e385e70b86 0x14e4397823f0ec6)) (q (w 0x1ba2057c7c70d6a 0x101412b87b10946 0x1d8c13582b5059e 0x24ac132811d0616) (w 0x3463e384fd015e 0x12ec2918255015d 0x24fc1ed872b09c2 0x3442ae844d089e))) (q (q (w 0x158c3bd8021080e 0x861b581110fa2 0x76a057c1cf137d 0x81416e86b511b2) (w 0x10541d68a5c81a3 0x6642ae85230f76 0xad4475888909fa 0x137c151883511b2)) (q (w 0x18dc33480410f8a 0x19bc33286630b22 0x34408e853d137e 0x1cbc3b187c7094a) (w 0x125c0e285208083 0x13f412b86e90926 0x9ac15a88eb05c6 0x99408e87630616)))) (q (q (q (w 0x1f1c02089d90cfa 0x15bc2b0877b0fa2 0x861b580210f86 0x532020c3710f8d) (w 0x20fc08e4111819a 0x10602080a4829b 0xc741fa809f0dd1 0x1d8c13589a30496)) (q (w 0x13443e382b5092e 0x1f1408e85550ab2 0x29641f88350f5e 0x277c08e81110d69) (w 0x1b5c01081490cfa 0x154c4d386f912e2 0x50426f87c5092e 0x10e4214893f075a))) (q (q (w 0x472088c0a50f8e 0x444397806f01a2 0x50426884df0f8a 0x1043e187c7075a) (w 0x29421c8429127e 0x15ac1a140418ec6 0x4e2020c0410f9a 0x1014052c7b10946)) (q (w 0x3340c586950a72 0x1ad43e181770df2 0x1043e8856110e6 0x292068c02105f6) (w 0x27a408e40a5819a 0x1f1c06887628223 0x158c4a387d081a3 0x50606882c70ef6))))) (q (q (q (q (w 0x71622684250831 0x10942ae85150aa9 0x5044ca893f089a 0x158c3e8856f0f86) (w 0x50606882c70ef6 0x15120e7c3831485 0xad417f85f50cce 0xdc429d814910fa)) (q (w 0xe243e280210f8e 0x158c3e8856f0f86 0xbcc06882c70ef6 0x15bc3e181cf0df2) (w 0x1dec16385630fa2 0x35c2c241e381a2 0x16641388299006a 0x7c0d485b30b6e))) (q (q (w 0x19a4238846f041e 0x199433185e70c6e 0x88c2a2846b0cde 0x10bc3798a4f09a2) (w 0x14ec3c887c903b2 0x1f1c1b883890f8a 0x1f0c0e786f905e6 0xb1c2b187d10ade)) (q (w 0x4740f180d10ef6 0x1ad448e88a6803f 0x90c0e38695030e 0x14ec0f1801f0e5e) (w 0x1f1c1b883890f8a 0x4740e786f90042 0x158c3e8856f0f86 0x1d8c06882c70ef6)))) (q (q (q (w 0xac40e2893e803f 0x251c3af820b132a 0x1f0c163842f10fa 0x1dec2b187d10ade) (w 0x29434a403581a2 0x6044c386b50df2 0x87c397817d02de 0x1d8c217887d0472)) (q (w 0x7c13a803509fa 0x1f1429d87c70282 0x15bc3e887c30712 0x3443bd82c70ac6) (w 0xb7408e401f8042 0x232c11a855c8043 0x7044ad84410512 0x3dc3fa40358cc6))) (q (q (w 0xd41a684bd0f82 0x6cc14f807f0d8a 0x1e4a01ac0050a8a 0x7e401e8631016e) (w 0xd42498217069a 0x140d989e90412 0x21844964035853e 0x29614f88990466)) (q (w 0x7bc12688990511 0x16a407c80630332 0xc4c3ef85450cde 0x76406a8035080a) (w 0xa7c002807f0d8a 0x18e00287f50ee6 0x18c3d384bd0699 0x14242454063800a)))))) (q (q (q (q (q (w 0x1884305864106aa 0x20143b9804312fe 0x14ac1a9829303ea 0xc4403f86c50a52) (w 0x1fd403187c10672 0xd43b940d1800a 0xc7c0234035800a 0xeac0b183eb0afe)) (q (w 0x183420184010a6e 0x19b431b861d117e 0x15140e586650cc6 0x1dcc06a820301e2) (w 0xce406880350fd6 0x1fd403187c10622 0x1fc36287ad0ffe 0xc4c2a24047800a))) (q (q (w 0x4643e040638f4e 0x18c0d98035027e 0x16842d3861d0cda 0x27c34f815b13e2) (w 0xa7c44c82330346 0x1b4373807f0d8a 0xce43fa406d800a 0x14ac02381c10b82)) (q (w 0x1b1406a80350a5a 0x1c1a068c00500fe 0x1fc36289e100da 0x1b9c04f83130f4e) (w 0x1b600282330182 0x111c129833b057d 0x101449487df0362 0x7ec14e84d30882)))) (q (q (q (w 0x16a42c8895b0f82 0x19bc33183390bce 0xc4c03180f10406 0x7043fa829f03b2) (w 0x1403f86c501aa 0x18e02381d30446 0x3443e084bd05e1 0xd60028063006a)) (q (w 0xf406883990f81 0x1401a80a500da 0xd60028773008e 0x102a01ec0b71259) (w 0x119c186404780fe 0x1f040f2823b008e 0x1da023c07f0d8a 0x18e2398471070a))) (q (q (w 0x18c298846b0061 0x1340af80a1124a 0x10143e887df01aa 0x18dc30e80470692) (w 0x199433185a90b86 0x1fac3d381950cde 0x1b143d680130186 0x664145892300fe)) (q (w 0xa6a009c03d051a 0x71c0e882f904e2 0x3541ff8031088e 0x256c2f683f70092) (w 0xc635285e70c3a 0x24944e4866f0cc6 0x80c05f826f0a8a 0x57c06a87f5038e))))) (q (q (q (q (w 0xd2420287df0fa2 0x1fc362873d0f5a 0x1f42023c0930646 0x14b42a240498016) (w 0x15ec2c7866b0536 0x1fd2031c1e10b7a 0x18c402387c10092 0x1b1417d8013008f)) (q (w 0x232c111892300fe 0x1cf43b983230516 0x97c4d54013807a 0x56c0a5869f0e0e) (w 0x30c02340498292 0x248c03f86c505f6 0x1dcc14588cb0446 0x1f42023c03d0e7a))) (q (q (w 0x124492806d81aa 0x11c3d3802311f6 0x248c146807f0d8a 0xc8c14588cb059a) (w 0xfd2011c03d0ee6 0x8c02a87c112c2 0x864146807f0d8a 0x4e009803d0e7a)) (q (w 0x163c011c2af0535 0x11e00587f4807b 0x19bc33180a10061 0x151449289c9045e) (w 0x2fc13781d101fe 0x1f0406a87ad038e 0xc63ef815f008e 0x1b14191873d0fea)))) (q (q (q (w 0xb43e8840500fe 0x4e17d87730026 0x1cf400980470f81 0x1fc36287730fa2) (w 0x1b9c060828a8027 0xf2009c0131246 0x72449285a10a5a 0x1c1c34f80cd009e)) (q (w 0x11e0a4816d02fe 0xf644a803d0b41 0x12603f806d0d89 0x124492852d0079) (w 0x1fc3628167009e 0xab201ec69f0fbe 0x11c491803d1262 0x1b143b983230dce))) (q (q (w 0xfd201ec73d00fe 0x10c4085825f101a 0x1d143184047842a 0x97c043810f1372) (w 0x72434f806700d6 0x4cc18580470e0e 0x11e0c18431026e 0x19b42a2852d0045)) (q (w 0x11c2d085a70b1e 0x30401e87d101aa 0x1b1439e89230dce 0x8e3b9832300fe) (w 0xc201ec1c701fd 0x2c10187c1080a 0x1b1417d87f50fa2 0x1dcc191802300fe))))))))) (q (q (q (q (q (q (q (q (w 0x26aa011c8070e7a 0x65a018c2cf026a 0x71c0ef404784e6 0x19e1e184608093) (w 0x122036c0050d89 0x143e6404984d6 0x1c6420287da80ef 0x1de40187bd00ee)) (q (w 0xa42043c2b30415 0xb742ab883f11fe 0x29613482068127 0x235205fc1771375) (w 0x5b412a88f1059e 0x1f4401a80128187 0xd603f86c48027 0x1f0a020c0050081))) (q (q (w 0xe1445b40d1800a 0x267c1c2801881af 0x76c08e4019844a 0xa64023829c81f3) (w 0x6644444047862e 0x2ee05d811c8217 0x4ba03dc07b0289 0x42403d81ad05a6)) (q (w 0x3544a6407b8166 0x306060811c8167 0x43e07485d71365 0xfb42c1813b020d) (w 0x1c0cf800100e2 0x17242e680c90b56 0x70c413861d062e 0x9ac06a858f0536)))) (q (q (q (w 0x29c2f7832c8003 0x1c60a5810e800f 0xcb42a082110001 0xb6c08e400184d6) (w 0x1cbc2b083368193 0x9a43c641078e76 0x23c448c411982fe 0x12c05480ea825f)) (q (w 0x1cbc2af83368097 0x33c09c41338e76 0x11a419c834a826b 0x114c4d382e70e6a) (w 0x183409a86eb0256 0x1ce417d85450cda 0x1cbc19b85390266 0x2274344873b0e62))) (q (q (w 0x4ae083883d0d4e 0x11a4375844106dd 0xce44ca82e7099e 0xf940c5861d0e6a) (w 0x1abc2a2812b0cc6 0x1cbc35383370a72 0x41c398873b107a 0x4ae39681330e72)) (q (w 0x4aa099c0cd0271 0x1ca40838731080a 0x1439741078ac6 0x41e39d81070e7a) (w 0x472095c2a10239 0xa2c08e4135851a 0x4ee166811c826f 0x47209fc2d90239))))) (q (q (q (q (w 0xa4408e4141851e 0x2de05b811c82fb 0x4720c3c2850239 0x9d41774197853e) (w 0x68e0d9811c833f 0x4720d4c1b70239 0x9d40dd41b18372 0x6de169811c8367)) (q (w 0x23ca0dcc8c10239 0x238c08e41bb84ea 0x7161cc811c8387 0x4720d6c1ad0239) (w 0x85c08e41cf8666 0x74e23f811c83a3 0x47203fc07f0239 0x4c08e4035806a))) (q (q (w 0x8e011811c8027 0x472049c0930239 0x144176407b80f6 0x149c1c58484823b) (w 0x23240d641db89c2 0x15a440341b7836e 0x55a0f0c00503bf 0x84c19541e382de)) (q (w 0x7d60c282a883cb 0x198c33489a91001 0x138425c847c83f7 0x9541834205864e) (w 0x82600f87ce840f 0x2be116822f015d 0x11c427c80d7133d 0x35e23584970a76)))) (q (q (q (w 0x1f3a107c005003d 0x26cc3b84213800a 0x85e05887dc842b 0x1df204ec5610139) (w 0x15843b942198ac6 0x88e2b086c4843f 0x2ce45480b30ec5 0x1cc439985390249)) (q (w 0x4963ef86d90d2e 0x8e2b080231265 0x1b143fa808b0ee5 0x7c08385610046) (w 0x11f2112c20f0812 0x1b12116c55d0a26 0x59c34a422f86a2 0x8ce11780050d6a))) (q (q (w 0x27c411ac11b0b41 0x7f4383809f037e 0x110420a845501aa 0x71429e822d0ee6) (w 0x1e2c362890b0fea 0x12e400f856f000a 0x8941b083d107b2 0xf8c2b082330652)) (q (w 0x10ac36c42258812 0x1adc04f80a703fa 0x46c3b242338812 0x33c07489c90b42) (w 0x110418186fb02a2 0x1f540e28233045a 0x12e419485630efa 0x165420486b706c2)))))) (q (q (q (q (q (w 0x14e43e183e30d2e 0xf4411280d10fbe 0x1bea0e2c40507b2 0x49401b81d502a2) (w 0x1cc402787df0a72 0x51a01bc7330d2e 0x10ac3b286d901aa 0x16a401b809f03fa)) (q (w 0x16543ea823f0cde 0x3443ef85390f86 0xf8c34b8731009e 0xf641e882250d6e) (w 0xde0e28409080a 0x1d94027c0d5021d 0x4963be820b0222 0x52c34b83b50df5))) (q (q (w 0xb2c092814902b6 0x4443e184090d6e 0x99429284fd0416 0x1df419481af0972) (w 0x8d40df4125880a 0x10640a489f10882 0x1bec059830b0eca 0x10ac0ea82cf0226)) (q (w 0x44411981250db2 0x14943ea84fd0416 0x12e42b1877d04ca 0x1f0c20486b7006e) (w 0x101406887df0a72 0x7fa088c329035e 0x12e42b1877d04ca 0x44e20280d10fbe)))) (q (q (q (w 0x1df2092c265052d 0x165427085630d1e 0xdc25c81110226 0x44620280d10fbe) (w 0x44e27181a90909 0x71c1a0833500c5 0x1d943ea873301aa 0x1f0c01b84810332)) (q (w 0x1cc406887df0a72 0x102420286b70222 0x1fd2031c3290972 0x158401186c50116) (w 0x18c2048005020e 0xad40434023803e 0x1b9c0af80a71506 0x46a043c42b082e))) (q (q (w 0x1994074854508be 0x17542ed886d0b4e 0x21c0fe809f09f2 0x14943fa890b09fa) (w 0x1584499826503fe 0x6bc031803701aa 0x66400f80050652 0x12e444281a30a7a)) (q (w 0x1411182050046 0x8e0318409003e 0xde3b18005043d 0x8141598117087d) (w 0x261410581bd035a 0xca425c8113080a 0x61c28a8306810f 0x8c01b80628223))))) (q (q (q (q (w 0xde2b487888047 0x18e20280230fba 0xba2089c4b91109 0x4420a3c4050046) (w 0x157423e81fd037a 0x111c3828087130a 0x12e4089854d0882 0x10143ee87cf0652)) (q (w 0x88404640878046 0x149c0ff8347007e 0x1a74021826906ca 0x1f3c06a80f301da) (w 0x1684470895a807f 0x47c0af803f011b 0x225201fc7cf0972 0x35415b869d011a))) (q (q (w 0xfc37280c9011b 0x6c40a38789010e 0x44c0d1873b105e 0x1f743e783290ee2) (w 0xfe1a48023080a 0xeec2308087006d 0x22542d4863302ce 0x1cec01f83e30d3a)) (q (w 0x1dc406a81130346 0x20bc20287dd0f9e 0x1b9201fc3490046 0x106c21081fd0182) (w 0x101401187dd007e 0xfe01187cf048a 0x201a043c0230425 0x9541e04111806e)))) (q (q (q (w 0x51e21586d3059e 0x61e053804f0ee1 0x4440a386e502be 0xd2441784b9040a) (w 0x201c3e784050fba 0xad401f8023010e 0x51e271847c8223 0x57c16580a7009d)) (q (w 0x10ac37287710353 0x295c04b41ad900e 0x49414b873b04d2 0x10fc0af82cb014e) (w 0x25e40387dd0dca 0x110439d808d0ee1 0x13ec0ff855d04ca 0x6b404b843b0da6))) (q (q (w 0x1f741a4882f0972 0x21c01f87cf080a 0x44c0cc81110046 0x1f740438807006e) (w 0x7f401bc023080a 0x1f3c0318244810f 0x4b401840638046 0x10c185869d0e0a)) (q (w 0x5240b381550dca 0x169c027804d01d6 0x35404f82790bb6 0x169c23a80e88063) (w 0xc413f82b50bb6 0x15043b880d504d6 0xd2441781fd013e 0x6643e784050fba))))))) (q (q (q (q (q (q (w 0x8c01b8835100e 0xc60318265007e 0xca425c81470365 0x7f2018c031007e) (w 0x221401b80310052 0x159412240298972 0x1f7201bc7cf0063 0xc4401403f8062)) (q (w 0x101401f87ce809b 0x1f72031c0291006 0x10d41b1408d880a 0x6f428c8468812f) (w 0x44e02082128223 0x4963df896f0f9d 0x2002096c2a5020d 0xbd440e41478672))) (q (q (w 0x17c02c87aa82cf 0x17fc07a41ad820e 0x1aca07ac6130702 0x8e52684a30046) (w 0x5f20d7c1f9020d 0x68c083417d8192 0x27604e807e8347 0x14941d6808707cd)) (q (w 0x7d427e885d117a 0x73c010813f037a 0x73c09d88f1080e 0xeb41af83e6810f) (w 0x11e409a41b194c6 0x298c0d8852309de 0x6f40fa84fd130a 0x101c0e78021027e)))) (q (q (q (w 0x23c40958867010e 0x272043c1cf0276 0x101c0e780870042 0x101c010807f042e) (w 0x41a03fc1cf010e 0x2ec03f405b80b6 0x21e19c87d480ff 0xff422081fb0fa9)) (q (w 0x198c30e84b7010e 0x243c3ea409d92be 0x19a404e8531010e 0x21e25b895f0cc6) (w 0x25204ec0db07dd 0x12c43f9401b8036 0x54c3614095893e 0x57436140bb8e0a))) (q (q (w 0x1584338412b8dca 0x194400286308277 0x6c625f810682bb 0xc20e2c07f0e6d) (w 0xf9405240318ad6 0x4661ef8118814b 0xbf2015c4a70055 0x5ac0db41cf892e)) (q (w 0x6de12e810682d7 0x41a0fac24d020d 0x99408341f984c6 0x81625d810683fb) (w 0x41a0cbc197020d 0x93c083421784ce 0x7a60f48106843f 0x41a030c061020d))))) (q (q (q (q (w 0x17c083406580ca 0x16602c810680bf 0x41a02ec05d020d 0x7ac08341ed83da) (w 0x7c60f8810683d7 0x41a0f7c1ef020d 0x7cc08341f783ee 0x6ce0ec81b2820f)) (q (w 0x5720ecc56302b9 0x68c24041f38ac2 0x120410e81b28443 0x4b4143421d88fa) (w 0x7ce0f986708447 0x8960ae84070275 0x1eaa110c2050441 0x26cc32e4225844a))) (q (q (w 0x296c0fe422d82ba 0x8b415a830b0476 0x89433082bf095a 0x120a116c5910b86) (w 0x98410e81b30a3a 0x146c05f421d83fa 0x9e40cc84810906 0x185c10e830b056a)) (q (w 0xafc18c8591045a 0x1eac0ec862902ee 0x197a0bbc4050c4e 0x19bc10ec9bf0946) (w 0x101431387ab02ee 0x87610e862682ef 0x1494291820509dd 0x294048808300d2)))) (q (q (q (w 0x19d408c81fd07ca 0x5240a8804300aa 0x275c07480eb0022 0x33c10e866f0b52) (w 0x76431481770dea 0x19440ae854d057e 0x19843d584050c4e 0xc641fa4069844a)) (q (w 0x1972034c069013e 0x874337859101f6 0x1eac03484310022 0x5741128661080a) (w 0x197a008c7ab03e6 0x37a034c7ab092e 0x25fc20183eb11fa 0x19a419c861d01aa))) (q (q (w 0x133432a408388d6 0x19a406f81cf07d6 0x29630e85370672 0x20c0568355074a) (w 0xc3c19c894f02c6 0x19a433286370482 0x197c235866d0c1a 0x198403485450cc6)) (q (w 0x19440ae8539044a 0x101409d40698f56 0x1eac0ae80690c4e 0xdec4e8870c80d3) (w 0x1a603486168107 0x189c32e800b0cbd 0x194403480290442 0xc6411286610022)))))) (q (q (q (q (q (w 0x65c0094069857e 0x151449b81928027 0x27209dc7a70fd6 0x6c408387730382) (w 0x20c3b9415d83fa 0x24cc00c819902ba 0x34c0c682eb0c06 0x24944e48043002a)) (q (w 0x33c3d68155088e 0x187433286370fd6 0xc4c2a286630cd2 0x563e080290f4e) (w 0x2a4075801704fd 0x660cb8306802f 0x1efc3e7833906dd 0x1384197848482bb))) (q (q (w 0x1f042af87bc82ef 0x10140c9c7b1000a 0x7f42b18778839f 0xf6c27088d70a4e) (w 0x1ec400287c1039e 0x149a0e7c493080a 0xc442b1878103fa 0x10141ed84e10662)) (q (w 0x73c25b84a30926 0x73c25184b10fe2 0x200c27082e4839f 0x124c0e787bf012a) (w 0x73e202836d06d2 0x7660fe82050a4d 0x7ce34e81031185 0xe6c1b6836905c9)))) (q (q (q (w 0xf240a880c4843b 0x1c143df869d0206 0x62c18640c581c6 0x38c38280cf018a) (w 0x73c24181eb03d2 0x1fcc19c84070d86 0x10143df832f0f9e 0xe6c1c881d91006)) (q (w 0x7cc3df40c5843a 0x7a605f870481c7 0x33c0a5810f0ee1 0x1b9416580bf0e0a) (w 0x201c1fa809f016a 0x17c02c84e900d2 0x7e41ee8091073a 0x10b419787cf0316))) (q (q (w 0xdba05ac4070d86 0x187419c80cf0196 0x7ae1c780be8197 0x268427980c7117d) (w 0x7ac1ce8463134a 0x116c06588330e0a 0x141417d87f30672 0x1fcc19c80e30c0e)) (q (w 0x13840ec41eb8f7e 0x3141ce41d987b6 0x7aa062c32f085a 0xdb406280bd0722) (w 0x1f3c20386c3039e 0x200c202842d065e 0x32c0f440bd83b2 0x1fcc19c80e30c0e))))) (q (q (q (q (w 0x2dc1fa40c58f7e 0x24402f805900d2 0x3140c581f9016a 0x2f41c784e90312) (w 0x73c20281d91006 0x1b0c216832f0f9e 0x2c3b840b5880e 0x1b0c3e780b5017b)) (q (w 0x1fcc20287bf080e 0x114c511880a816b 0x2f436140c58882 0x1efc3e787f3080e) (w 0x81417240bd880a 0x2f41b6836909c2 0xb4205ac0b505a2 0x940d940bd85f6))) (q (q (w 0x96241839d0436 0x92065c0c102f9 0x16e2012c3db09c2 0x21c3d9417d8b36) (w 0x1f7403f87650812 0x62606882e0810f 0x274420141b38fba 0x179c13582990336)) (q (w 0x26fc331861d0cde 0x1f5419c807f0fba 0x7a60fe8866839f 0x73a0f5c12d0fb6) (w 0x7ac37d876501b6 0x211c25180870a0a 0x6cc3ed87dd0faa 0x1f7406887df0432)))) (q (q (q (w 0x6ce02c894a810f 0x150426c81a508e1 0x11c413b8550839f 0x14bc29586370cf2) (w 0xa43d941eb8a62 0x215c24e84a30fb6 0x3443ef41f38faa 0x6260c487da8433)) (q (w 0x6c4164810b020d 0x1ecc05180430e1e 0x4e40df892505ea 0xc2c34b81490cae) (w 0x7f40e0822b056e 0x206c36388ad002e 0x179c29c87d70f2a 0x164419686d90b52))) (q (q (w 0x42e13589bf0cde 0xfba09cc1fd0031 0x198c0e3803d13a2 0x35408585450272) (w 0x1adc3ea85390eca 0x281c0de410b810e 0xb7c36c80fb027e 0x1f4c04181fd0362)) (q (w 0x19a419c87b30052 0x19bc331802f0b22 0x1adc3ea85390a8a 0x1d943ef810b010e) (w 0x6240f980d10f86 0x1df42b1821881a3 0x19a401d40d181a2 0x1b1201dc66f0cc6)))))))) (q (q (q (q (q (w 0x7dc0cc812d01ae 0x2ac327410b820e 0x2bc1d384f10412 0x70409d88ad0322) (w 0x18dc3348a750216 0x199433185e70b22 0x1eb413589bf0cde 0x6c402e8349005a)) (q (w 0x2ae3f5849703fa 0x42c38381c11269 0x164431b86c51232 0x199411182df0bce) (w 0x2ac4df86e70cde 0xd240fe802d092e 0x9ac3f5805d0362 0xa43fa80130ee6))) (q (q (w 0x704223809c805b 0x16c43381f70e0e 0x26fc331802f00da 0x128c10483390ee6) (w 0x17607b801e80b7 0x4b42a286c50ee6 0x4c29e805b0157 0xb43e084a303fa)) (q (w 0x16e2b0856b1266 0xb43e084a30155 0x2ae2b0856b1266 0xce422380810ee5) (w 0x1f0425182090026 0x49c34f4081805a 0x1b9c0a48173014e 0xa54009830d0d8a)))) (q (q (q (w 0x2ac040870710ce 0x128c02d82050f4e 0x24cc01687c103fa 0x15843fa85610ad6) (w 0x19a40418034805b 0x1ffc0ca86630076 0x16e3b9803b8a76 0x2060fd84410055)) (q (w 0x2c0e28089137d 0xa43e083390ee6 0x24cc104805b0fd6 0x1fd401684a50ac2) (w 0xb6068820f0ac2 0x20633183390101 0xec3e080290fd5 0x129411f87730102))) (q (q (w 0xee0e287f50a7a 0xec07283490815 0x158410789330412 0x16c3f5403b81a2) (w 0xec3fa87c10052 0x3442b0820f0412 0x1f0402e89be8077 0x6c43fa87730ac2)) (q (w 0xc4202dc5610926 0x7a02ec3130052 0x35c3f5408181aa 0x66402887c10052) (w 0xb3c15b81070d3e 0x10c0e685910c6e 0x3fc33786650dce 0x1744df827b124a))))) (q (q (q (q (w 0x13cc27e87f503ae 0x20e3b9853d03fa 0x17400a80f7137d 0x115438382090fea) (w 0x22f42ae83ad1216 0x1dcc0fe80830a4a 0xb3c27e88bc802b 0x269c0ea86591216)) (q (w 0x8bc0aa86e70e0e 0x1dcc040801502be 0xec07281fd00b6 0x15841078933005a) (w 0xec2b0801301a2 0x56068820f1266 0xc1a02dc1bb040d 0x7f400a86c5025a))) (q (q (w 0x3442b089330076 0xce400f4081841e 0x26fc336860d06aa 0x1fd402180610e2a) (w 0x7ba030c5610f82 0x124c0d8806103ae 0x7f4111812d00b6 0x17403040839266)) (q (w 0x158404181af00ca 0x196499812d03fa 0x14f424981590ee5 0x75c0fb40838332) (w 0x17415a808300c2 0x7f4111812d00b6 0x540e286c500ca 0x24cc040802d0076)))) (q (q (q (w 0x10240688561041e 0x3442b080150d8a 0x10438c4015841e 0x15bc2b580150f0e) (w 0x6dc293401581a2 0x52016c20509c6 0x133c34f403b880e 0x16a43888a5f0e0e)) (q (w 0x14ac20086250bce 0x35407b85450a5a 0x7c19c82d7002a 0x10610785630fea) (w 0x108c21689951215 0x158c16b80150082 0xc440368773041e 0xec10785630f82))) (q (w 0x3dc2a24041803e 0x29202dc4a30eb6 0x253c0b18355036a 0x187433480ad0c1a) (w 0x1994331866d0c6e 0x18623584a30672 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562197647966791730944219014152751562432537),(1,19949194611137382822494212),(2,2072663),(3,37780887443024900887068680),(4,119860593524869),(5,3800421132487614603289),(6,119860593524871),(7,119860593524883),(8,80273342496821),(9,9298028276055538040872),(10,1835129),(11,762655693287050616750425161733),(12,869298093987102760),(13,1365185175439756402694),(14,886396201694690895436865437737),(15,991318),(16,139101174472756),(17,8892015257198864949272),(18,596756318240751967822045159465),(19,28412155085388391460806675),(20,16175112393),(21,124825391327875845084078121),(22,1085493418237730856),(23,113945095885364726375833625),(24,7584096343),(25,711652309847171095),(26,138546787024920),(27,8053989473),(28,113945058951344181303648287),(29,1253497),(30,36574064795469738422902806),(31,123153356300375),(32,109964048670785),(34,10330568516987066195975),(35,767554863178799545422083964932),(36,31133566345106709893292054),(37,10330505473188882989061),(38,131949449191511),(39,309511306171778702873188311060),(43,178283314408939000453610389508),(44,79723788034088),(45,475405549371737911789688979481),(46,1135039605571002473),(47,79723788017704),(48,513166580958658233957501565704512916078617),(49,15369576568),(51,106389051217826614702506001),(52,9798992004),(55,3984960646211910934569),(56,2535449769885858562826891715330068),(57,1265563178176503830),(58,250093206342352544623625445398),(59,16107044936),(60,15973753051),(61,67101286662874168533590068),(62,1013423726283374737),(63,12953264180),(66,8052809885368284702762095335383058),(67,123155570753623),(69,36573806464465124410597401),(70,13489864800),(73,76473413554707506146738228),(74,7584161865),(75,6937277362911205783907758458003481),(76,51177326549277879107529656045695811590),(78,15237433991081509568543),(88,131949784924257),(89,10603405335),(90,125909182554232),(91,10000425012),(93,711652312061845537),(94,16107110465),(95,1013430876397641887),(96,10537312308),(97,72845898068465885511917716),(98,557140419720475068624024051720),(100,106115556941876),(101,869295894159401012),(105,12618036868861837647879),(111,59485224696296771090072243376925253698),(113,812149117375392979105582989337),(120,31435871731111196889497625),(121,84628386433217748785111057),(122,29962032551311633104973249542144464379913752297488),(123,113945095885364726577160217),(124,8412152194057900466201),(125,93091900341310668878880793),(129,900799098364567561),(134,15089733919008555704326),(135,309503145738019844644566908948),(136,4888652517829099682532340031291444),(137,2072769),(138,31133049917338539434254358),(140,8892253987565024190600),(141,124825465155388385798840342),(142,10330505473189151449105),(144,99135717629532080812924953),(146,12618473732320418054166),(149,702645112807104545),(151,8892199941622662946973),(153,299616552193082411114689667089),(154,101166076821556),(155,103366442254388),(158,131954818097257),(159,106115557072948),(160,103365100077108),(163,886398317425758365056938467369),(166,139102986444852),(171,8892344075503711551645),(174,103370536815168864699801625),(176,2109625640724954896877488093446152),(179,11437373171306787676191),(181,66497340261900917880791092),(187,1085495068914720932),(190,32038895686787773401235486),(195,309521280805937221542332309529),(198,1540282755445891091),(201,131954818097224),(203,106115287646248),(205,1022571721747150195295640870967),(207,9298010295745312423989),(209,125905154768936),(211,126034501659974902866935813),(212,37782510923150869070585881),(213,419247151880939454853230208444748456411142),(214,657605269384003624),(215,8560118009300698333224),(216,132506789158952),(217,53198639737299335484858408),(218,108211478896886720404004943),(220,869295893890867252),(221,1135011021691519029),(222,106115557081140),(225,1085473625417711668),(228,10330361345906179227665),(231,107599010100150317097590829),(232,127558717841460),(233,1085495068914458676),(234,14698143901),(236,8892362091551488745512),(237,8892375604549393973412),(238,1459210814321369092),(239,138546518958145),(240,65977207939137),(241,8892344075503711543453),(242,107598678058756990325628973),(243,99136086636478846428848196),(244,8892199939421827702824),(245,8458074322377402419131193340895253),(246,128105520898088),(247,6789194543930004275240),(248,8560118009300832780328),(250,106114751782952),(252,106114751537192),(253,113949449321478517550407721),(254,132504104607784),(255,1085495067438293168),(256,1261025489527685125),(257,3837386685925652897799),(258,132506789388328),(260,86),(261,12483674284),(263,2072697),(264,11363757328498919055401),(265,2072696),(266,11363757365333229740052),(267,132503030603816),(271,97318524297256),(273,869291495643095080),(275,255046176163273525740431646761),(276,170159794741748499914795756004939950899208),(280,1013416031379898525),(286,99135754595081671299113028),(287,1693419988130258985),(290,8322482263),(291,131954281218135),(296,113646406426018295895629848),(300,287234733911821991750637297705),(301,11437445226701668032534),(310,123709756571796),(318,11437373174605322559519),(320,262470492037476332793191841836),(321,869291496784003229),(347,1085473625686122641),(350,1135039057694236696),(351,131951194325124),(353,5679631829143646060664992987029524),(359,106115557081245),(360,16107700344),(362,1013431975908974737),(367,72846340947958439605567645),(373,1842008532686258180),(384,123709890871416),(386,35062058741003645136085011),(394,109959283810358),(395,67),(397,8302034752697057943709),(400,900805695502098460),(402,1459221259950268420),(406,11363757328498918924313),(415,113945095885355379520225302),(418,138554371768461),(427,15237402456538739040278),(428,2292169798806289013269453636509704),(429,15975065032461302022161),(430,99136381680793537099407385),(435,15053020595190753755202),(439,12617996332615759814681),(441,1085491220020060320),(442,108211478896886720403791879),(444,13208337187768711503919),(458,13134545706772720951337),(470,1712335),(521,126035128804232467466305562),(538,1540281106178498585),(615,1085491220019667089),(618,10330568530181138620424),(621,13429734148748914294828),(641,131957436039342),(677,12618036868861838114889),(685,1139540462862344349),(700,1751936540138848260),(703,1787965337157812228),(704,108202919607636519910301769),(707,3514711),(711,3383607),(712,3547445),(724,3547417),(726,3547421),(735,13208364209366677250121),(737,3547433),(740,1783483730447679532),(755,3547447),(773,3481929),(774,3514697),(777,14610298737421724516418),(782,3383639),(790,15348127970173423058976),(791,3514721),(795,3416421),(798,15237474523479968129046),(800,3481959),(812,1085473625686139025),(813,15237560107816880586802),(820,3383655),(840,11363649245956488470569),(841,596755109204251885999418310672),(850,14942159953224739758086),(873,119860593524856),(903,3456759802610970293228846808983953707041439748),(942,123709823869082),(950,10920940888539839766533),(986,125357748330601),(1004,68009198643308840133836824),(1024,108202919607636518030991401),(1029,28412966809682178847457288),(1031,12618009843414641926169),(1034,18740379584583234373206036),(1036,1540282755446104086),(1038,11437373172956055117855),(1040,11363568183911840456729),(1043,11437373172956055117849),(1046,10268639304),(1049,725145517147291678),(1051,1396163717401862163),(1052,833250051756654632),(1059,10268442696),(1069,119860593524790),(1070,76171219038349435975631020),(1075,869295894964723865),(1078,3416373),(1085,232759023736076107084845989908),(1089,1013416029701980302),(1092,11363716799950899028004),(1094,106114684551229),(1096,28412966809694825110355993),(1106,1261089811427696662),(1108,86867257270295),(1112,99140034442368754744082440),(1117,14765162565),(1118,1085498367650930864),(1119,124825649627337670324174870),(1122,62870636662092569238446216),(1123,15100477512),(1129,103366643671197),(1131,109959283810345),(1133,1080973869248733255),(1134,8892402626148500578480),(1144,132504104681649),(1159,108202698242201285109932073),(1161,119860593524838),(1164,869298093987979421),(1168,881451091183166767883663024196),(1170,36574286156359588261314568),(1181,2941239),(1191,107599010100150317097787465),(1213,15200585535083281694728),(1218,16175055023),(1221,107598678076772488547999780),(1223,8892344075504718184593),(1224,72845344589573134576918664),(1226,16175079631),(1227,1540282755446136851),(1228,1085495067505451184),(1234,15973752991),(1235,16174932127),(1241,11363757332347545362452),(1244,1013431975908999325),(1247,206716307046453),(1250,16108085391),(1251,12027736547755672788998),(1256,909407),(1259,10330568523584068886553),(1275,122609238007928),(1276,648584323548848153),(1277,752181411314696312),(1281,123710025072760),(1287,262474421489161483201370275844),(1288,62871780364728738858016904),(1293,1080989262948409417),(1300,981897982156275784),(1306,72845455265533977341075592),(1310,124825391327875843876003871),(1311,8892344075504718160017),(1327,10330505479785952755729),(1332,14764515349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742546 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ab43c5853900b5 0xec02087790f02 0x52020c20f003e 0x106020805b880a) (w 0xaf2032c18b0371 0x3dc3b9406d841e 0x3dc3b740818fea 0x26fc040855f0fe2)) (q (w 0x83c01d806d003e 0x151201dc13d0326 0x1fc43b788db005e 0x7c009855f0a72) (w 0x10401d807f00da 0x1dca009c13d041e 0x1dba017c7f50016 0xbc2af87f10016))) (q (q (w 0xec03f806d003e 0x64c020820f0026 0x3c00680108027 0x60c0ab402f8012) (w 0x1aec07d86dc8077 0xcb4367406d8fea 0x1604059853303aa 0x11342ae84f3117e)) (q (w 0xce43b381d9005e 0x1aac3b0876900c2 0x265418b85050ee6 0x198c334866f0b22) (w 0x4c203801f0a8a 0x14f400a820f0082 0x67c10681aa8103 0x1f640ea8117056a)))) (q (q (q (w 0x22fc40e88370066 0x1acc19c85bf0336 0x19a430e837504d6 0x2260c182828107) (w 0x3dc3e080fb0daa 0x1040fe820f0106 0x16442f386630a7a 0x2614211875d0cde)) (q (w 0xbc226855d09e6 0x20e00a8013132a 0x2614041808900d9 0x7f4107802f089a) (w 0x5400989950082 0x1b52041c66f0b22 0xce43e086b301f6 0x157401d84f3117e))) (q (q (w 0x4c020820f002a 0x1acc00b8a0e8077 0xffc19c83eb0f72 0xec22089970806) (w 0x187433785910b52 0x9ac29e85450cc6 0x7b44c8401786fa 0xc34185869905be)) (q (w 0x1b437f81830266 0xcc00b87b70d76 0x10b41ed81d9017e 0x19bc2c880810106) (w 0x7c0fe83170a8a 0x10400984070a7a 0x1a4a00bc015041e 0x29c087814902b6))))) (q (q (q (q (w 0xb2c01184a301aa 0x5244c786988047 0x29c003810f00a2 0x8c3db86bb01aa) (w 0x261404483210596 0x9ac0178423089a 0x1743da831503b2 0x7c0fe8995002e)) (q (w 0x83c0208013080e 0x11944c24017802a 0x7f400c830d037a 0x5c0cb80150026) (w 0x47436740178082 0x1034226831b01ea 0x1dac18b850508b6 0xbc21680248047))) (q (q (w 0xdfc1dd81b50046 0x4843b38355063a 0x1da403080550672 0x83c3b986ab0ec2) (w 0x19bc2d483170a0a 0x183433186690c3a 0x4c20385450cda 0x235c29e801f0082)) (q (w 0x1aca011c015002e 0x1bfa012c6bb028e 0x1b400081d505ea 0x209c3fa87ed0f6e) (w 0x157427980250116 0x16442f3820f089a 0x151433186690cde 0x5446b853d080e)))) (q (q (q (w 0x1bfc0b38000804b 0x1fd43f687b70d76 0xf6c05f803304b6 0x8c012802f085a) (w 0x19bc33185e70b22 0x83c4ca84070a8a 0x5400f80130082 0x629e801711ae)) (q (w 0x1134136809f0585 0x3d2011c31d0846 0x1bbc45481c9086a 0x8c42d842d017e) (w 0xd741bf83bb036a 0x1874334860d0242 0x198c33680610b52 0x14e411f83390cde))) (q (q (w 0x1dcc35587610ed2 0x1414107845b0ed6 0x235c00a83170026 0x104000807f002e) (w 0x114c0194023803e 0x71c19c833f03f6 0x5435d86b304a2 0x13cc03c402591ae)) (q (w 0x2654005803d1452 0xbe06a80150026 0x26142ae81490221 0x154211844d124a) (w 0x1fd43db89130a72 0x265446b820f005e 0x9406a80150026 0xe2017c04100fe)))))) (q (q (q (q (q (w 0x14e42ae85450882 0xf43e086f709e6 0xce06a820f0016 0x9a436e80c90615) (w 0x249434c81490296 0x1bfc29c80550266 0x2fc01987f50f6e 0x354017842d07b6)) (q (w 0x83c4ca8023004a 0x5c46b80150026 0x7c020800100fe 0x3400480688003) (w 0x16c0004009801e 0x3604387c28003 0x76c00483d31331 0x8c2007c2050346))) (q (q (w 0x4e0c1830d03ea 0x241f18455031d 0x217445e852511ba 0x70c0de84fd130a) (w 0x324010807f03fe 0xbdc2e44015827e 0x5f200bc04705ea 0x7e14e829b04e2)) (q (w 0x842011c5470c25 0x17c15f402584d6 0x424008402f80b2 0x1ac02c805f0262) (w 0x4610b89910876 0xada019c1791321 0xf74004403985c6 0x78c004403b87aa)))) (q (q (q (w 0xa0201ec16f06e6 0x43c40a82bb05ee 0x1060668367021a 0x10408682c9021d) (w 0x40a020c0cd06ce 0x22023c0430232 0x7ba004c43b0856 0xef411e405983f2)) (q (w 0x17601487e880b7 0x1a74081815b01cd 0x18612287ce80bf 0x6ea034c0a700e1) (w 0xc2c07181b30252 0x7d4303809b01c2 0x140c45f8883028a 0x26941d684f3138a))) (q (q (w 0x15343828833017e 0x200c24f833900c2 0x1b0c3b8800b01aa 0x1f743e787f30f7e) (w 0x7e41f4406b8f12 0xcb2036c3ad0616 0x13cc37288bf0baa 0x1c1403589a50862)) (q (w 0x1fcc24f833900c2 0x1dc406a826b0f7e 0x1f3c01887dd0d86 0x29a40f340719006) (w 0x22fc2ea86071366 0x26e41dd855d09e6 0x1a437281830862 0x1efc401849f0672))))) (q (q (q (q (w 0x1b203cc7cf01aa 0xa040c189b906fa 0xb2c15d82c90dca 0x11242258079056a) (w 0x1fec3d4844100e2 0x72c00580610f12 0x127c361833901e2 0x1f743b887f30f7e)) (q (w 0x1b640187cf0062 0x10c4382845300d5 0x18942c8832d0dca 0x1fcc06a806d024a) (w 0x1dc413580610d86 0x200c3e780310fba 0x2d40d287e880d7 0x1e40b38a030b92))) (q (q (w 0x2224051857f00d6 0x5fc18582b51366 0xcb407186e503f2 0x16a42c8860b0096) (w 0x49431286210bce 0x1ea401887dd00da 0x1842a087890ff6 0x80c00580d504d6)) (q (w 0x1f3c19c80f10396 0x1efc401849f0d86 0x1f3a018c7710fe6 0x1014018404b809a) (w 0xc605e804b0fba 0x1362d085350c79 0x168c436888d1365 0x134003406b81d6)))) (q (q (q (w 0x1efc3e7810300be 0xc042674007814e 0x13c0af87dd009b 0x1f3c05382cb000e) (w 0x27e2003c6c30062 0x27c3ee880b0022 0x261403589a50882 0x1b4c167804709fa)) (q (w 0x1b940b681d51232 0x1b0c00581fd000e 0x269c3df87cf0672 0x84c40387710062) (w 0x102a003c7890fe6 0x1f4026401188b6 0x1c06a8770809b 0x912003c7cf0d86))) (q (q (w 0x13e3e787710352 0x5b401882df0615 0x1b0c014804f0dca 0x1e240fe80070362) (w 0x1243f4404f8062 0x1c0188029009e 0x1f3c361877101aa 0x1e003808d0fe6)) (q (w 0x1c3c26b80a9034d 0x72c0e7833d0082 0x203c1ba8435031a 0x19a404e811b02ce) (w 0x168431b858f0c3a 0x111c0aa80cf0b46 0x18b2020c46b04d6 0x135c02b81eb0786))))))) (q (q (q (q (q (q (w 0x25c1ba83ff083e 0x111c30e86690236 0x3a4051820101da 0x1260aa80cf0082) (w 0x34c20f806700ad 0x8040768447012e 0x2222027c155019e 0xbdc38782c9034a)) (q (w 0x18942f38167104e 0x1242ea862b009e 0x10407482010146 0xa43f4854300c2) (w 0xc43fd87a904d6 0x1c143618155019e 0x1fcc0088349000e 0x275a020c7710f9e))) (q (q (w 0x111c067807500e6 0x18ec1ad869c8093 0x156c268898b0072 0x135c04c4039887a) (w 0xe544c580d31032 0x168443686370c3a 0x13e0d085430b46 0xadc2918237059d)) (q (w 0x244047834504d2 0x1a741f1826902fe 0x13c07681c90086 0x1243728039100e) (w 0x1fa42a181a1060a 0x1e2401887f30052 0x111c3618155019e 0xd243e780070e0a)))) (q (q (q (w 0x1a2008c0410022 0x182c45840298596 0x3b403585a5013e 0x26e451f83bb0206) (w 0x1efc19c80310862 0x33c01486e50306 0x201c00387050f9e 0x1f743c486c30226)) (q (w 0x11c06240398022 0xce401880391406 0x33c01486e50f7e 0x201c00387050f9e) (w 0x1e2400887dd0226 0x59c38740398d86 0x18dc05480a3039e 0x1ac23584990bce))) (q (q (w 0x1fa4312861f0396 0x2d40ae8891008e 0x1ea44dc84411406 0x1efc19c826b0ff6) (w 0x33c01486e50306 0x1e2408988070f9e 0xe40a8869d07ca 0x1f7400387050d86)) (q (w 0x1fcc3b880310022 0x1e018878903fa 0x1dc4014c00b0fe5 0x1c3df86c30f9e) (w 0x1c008808c800f 0x52c165887a800f 0x77a008c0cf014e 0x10600380398426))))) (q (q (q (q (w 0x1c01cc0390fb9 0x1b940958186808f 0x18416086c30f9e 0x75401e4049800e) (w 0x11c018803d8862 0x15e0248441009f 0x16842c7827d0ee1 0x1f3c00386c309aa)) (q (w 0x40c1f282d480bf 0x12402b870500be 0x110402386c30062 0x20842a587f28093) (w 0x168c2d0886d0c3a 0x1b9409580a701de 0x1c36187bf0f9e 0x114c02740578092))) (q (q (w 0x1fca027c057008e 0x2ec067880b0672 0x1efc3e7804f0e0a 0x13e02480070d86) (w 0x21ec38280c70099 0x1b9409580a70022 0x1c03082c10f9e 0x1b0c02781030092)) (q (w 0x26e2003c0470062 0x1c0c089911406 0x40c02a83e5042e 0x1efc023804f0086) (w 0x1f7420280310d86 0x460f480078082 0xf1c34e81850619 0x49430e862b08c2)))) (q (q (q (w 0x53c3df81fd0fe6 0x1c1422380070842 0x88a008c7cf0022 0x44372803183fa) (w 0x10240034011800e 0x20e402580110083 0x460308789000e 0x1dc413581150fe5)) (q (w 0x20b2023c7cf0f7e 0x10402340498692 0x7a402540118022 0x1063c480071072) (w 0x10438280db0ee1 0x25ea020c0110f9e 0x14c19c84a70056 0x3f4019404d878e))) (q (q (w 0x11043f9804d0d3a 0x1b4c18582cf130a 0x1b9405c81d50186 0x5c43b8841b0842) (w 0xce4d387cf0f7e 0xbac091838706cd 0x22241a7876d0036 0x16442d6860d042a)) (q (w 0x200432286430b86 0x40427984a7038e 0x117c0a1855d0fe6 0x110c22283fb08ba) (w 0x3943fd87a90882 0x5c406e80d9018e 0x1dc406d87050a82 0x154200dc7cf000e)))))) (q (q (q (q (q (w 0xc9426d805b0046 0x50c20b88ba8047 0xefc4fb86d3069e 0x1fec3d4802306fa) (w 0x15e42bf85fb0c8e 0x854012809f0eda 0x19dc2de85d50c0e 0x129c0e3802b044e)) (q (w 0xcc00d87f30672 0x1efc0258505134e 0x36402080c70f52 0x36c382817101ba) (w 0x1e243e780110ee2 0x6e0308541000e 0x19a432d83f9121d 0x11ac24d85d50a9e))) (q (q (w 0x1504135869100de 0x6c02587f300ba 0x443e7877100c2 0x1104026401b8082) (w 0x1a7415887f30286 0x219c184826911e2 0x1c06d870502e2 0x1dc43e787bf018e)) (q (w 0x10400887890096 0x4600380490036 0x1c1400dc8d3025d 0x1343f94023888e) (w 0x11a012c6590d3a 0x8c012870501b6 0x1b9402580310ee2 0x1f3c3df80610596)))) (q (q (q (w 0x4415a8789000e 0x7449d825a804b 0x269c00480c2803b 0x743f940098616) (w 0x1fa4004870501b6 0xc43e780630172 0x1b94003817b0ee2 0x18416582bb0592)) (q (w 0x4415a80250096 0x263e781e10f12 0x243ee8407000d 0x11240828412800f) (w 0x201c08987888013 0x7610f88c48023 0xf2003c001000d 0x4030402588a6))) (q (q (w 0xc600086c28057 0x32019c0010f11 0x3601584070ad2 0x4003807f0f12) (w 0x5ac017801c807b 0x114c060843100f6 0x2200ec00702ea 0xc2004c3eb083a)) (q (w 0x2dc09a402f807a 0x1c0cb80ca8063 0x7601d801c807b 0xe201dc5690055) (w 0x1c01840398002 0x6bc4fd81f08063 0xc410281fd03a2 0x10600381a3032e))))) (q (q (q (q (w 0x1f7401c87890162 0x82a01cc0010056 0x1b4c3ae811703a6 0x280c4ca89850602) (w 0x11e00382f30e0a 0xac40a488a50281 0x82c180898f0eba 0x13f427d8a03001e)) (q (w 0x85c1f2802d0a4a 0xd5c2d08a5f0d3a 0x82406a87bf0672 0x5dc023802f00c6) (w 0x401c82050346 0xb4400087f3000e 0x162007c00105f6 0x181c07680e30086))) (q (q (w 0xb600381970b42 0x187445f89d10249 0xce407881c1005a 0x3543df80950fe6) (w 0x7e40d681ee805b 0x56c078869d0382 0x2543f9802d0672 0x10401886e51006)) (q (w 0x3c3c48197007a 0x403187bf0412 0x3e003802f0346 0x3c01780290411) (w 0x3e00080630f7e 0x1dc2014c00700c9 0x4da007c001001e 0x1c060402d800e)))) (q (q (q (w 0x8600380208063 0x53201cc0070379 0x1c001403d800e 0x10600380f88007) (w 0xd2023c0070385 0x1c0494035800e 0x12e00380c88093 0x65a026c00700fd)) (q (w 0x1c00c404f800e 0x1e00380148033 0x2e3e7800b0f7d 0x1f7200ac04b0059) (w 0x7f400c402d8002 0xc400a40218042 0x7941244015809e 0x14e00087e88063))) (q (q (w 0x1363c4804d0d85 0x3c02940558002 0xd4002820880a7 0x15e2b4802c806b) (w 0xee01d84050059 0x36000800d0d85 0xc51f8441004d 0xc2001c11f0862)) (q (w 0xb1435282ff0ba6 0x91c2b380030dca 0x80452f80e90d3a 0x1f742f985a10c6a) (w 0x54c179856906ae 0x14fc235831705f6 0x72c06a82030056 0x824006833901e2)))))))) (q (q (q (q (q (w 0x14c01d87bf0932 0x8a2001c0010ee2 0x12640b2805106b2 0x9400e40278672) (w 0x5a409587dd03aa 0x10c508401d81ca 0x133c11481750602 0x159c3ee83e5042e)) (q (w 0x1a7400e81e1048e 0x1efc0018705004e 0x1dc400680d50076 0x14c01582090002) (w 0x43f982fb062e 0x6c400380188007 0x1e243df804f03fa 0x1e00180770002))) (q (q (w 0x1e0038001006d 0x3541a481030451 0x37a006c00f0fd2 0x18ac4a78461077a) (w 0x187431b80090c82 0x111c407861f0c42 0xce400681730e0a 0x5243f4846b0932)) (q (w 0x201c3f9800f0842 0x1f3c00a86e50042 0x1dc4401804f008e 0xc000804d0f12) (w 0xfcc01e4009862e 0x3c3c488070092 0x1e2402785050aca 0x1c00480010006)))) (q (q (q (w 0x40c11487ce800f 0x1fcc06684050f7e 0xa400881491066 0x200c3ee804f008e) (w 0x1fa402687890ee2 0x1c18b80030002 0x231c3ee4009801e 0x582006c001000e)) (q (w 0xf242828a1b02b6 0x1fcc007869d00a2 0x1b9400687cf01aa 0x1f7402780290026) (w 0x402687890ee2 0xe00180070012 0x71c14e8379003d 0x15c01940078006))) (q (q (w 0x12c00d4009806a 0x2417d8054801b 0x2422d88468013 0x4420286b28023) (w 0x28d401c40118012 0x102009c65902e6 0x78400ac003001e 0xadc34e40198022)) (q (w 0x6e001804b01e6 0x168400eca3d0fe5 0x3401187050036 0x18d2006c0030096) (w 0x6743f9898b147a 0xc3f4853f09b2 0x126c490401b801e 0x271c0ee83a1079a))))) (q (q (q (q (w 0xdbc1ff84610a62 0x179431b85870c5e 0x111c00d80170bc2 0x186c00880d50ff6) (w 0x3c00187e90a7e 0x5c0098704802f 0x180c30285730842 0xf8c04282eb0d02)) (q (w 0x1a7405086a50086 0x11410080e901da 0x1b940af80d501e6 0xc0088789001a) (w 0xc223801c801b 0x79426c82588027 0x1fcc24d846b000e 0x14403853f0026))) (q (q (w 0x168431b858f0cd2 0x35400c800d0b46 0x1fec0088015062e 0x1dc400780030fd2) (w 0x43ee80011006 0x1e00087be800b 0x160038405000a 0xc3b8800b0fe5)) (q (w 0x2e0008349000f 0x1b0a004c0050012 0x260048001080e 0x16004800b0009) (w 0xc00780410059 0xc000803e8007 0x1c202802f000a 0x2f0002)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h64 h81 h95 h106 h108 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742546 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4159,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2194 u44 44) u59 59),Z3639⟩,⟨(R Z348 u69 69),(R Z1314 u28 28),(R (R Z2591 u113 113) u122 122),Z3891⟩,⟨Z618,Z1643,(R u127 Z2852 127),Z3976⟩,⟨Z818,(R u37 Z1908 37),Z3322,(R Z4072 u115 115)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2345,Z3721⟩,⟨Z460,Z1432,Z2654,Z3918⟩,⟨Z678,Z1728,(R Z2907 u128 128),(R Z4011 u124 124)⟩,⟨Z898,(R u37 Z1959 37),Z3432,Z4092⟩⟩,⟨⟨Z139,Z1197,Z2382,Z3789⟩,⟨(R u106 Z504 106),Z1513,(R (R Z2694 u115 115) u124 124),Z3936⟩,⟨Z749,Z1787,(R u57 Z2953 57),Z4035⟩,⟨Z936,Z2023,Z3512,Z4112⟩⟩,⟨⟨Z184,Z1223,(R Z2457 u44 44),Z3854⟩,⟨(R (R Z562 u91 91) u107 107),Z1541,Z2791,Z3956⟩,⟨Z791,(R u108 Z1862 108),(R u64 Z3276 64),(R Z4053 u91 91)⟩,⟨(R Z1013 u28 28),Z2054,Z3574,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1068 85),(R u108 (R u106 Z2264 106) 108),Z3653⟩,⟨Z400,(R (R Z1336 u89 89) u122 122),Z2610,Z3900⟩,⟨Z645,(R (R Z1655 u95 95) u128 128),(R u64 Z2867 64),Z3981⟩,⟨Z822,(R u37 Z1913 37),Z3328,(R Z4076 u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R u106 Z2361 106),Z3756⟩,⟨Z473,(R (R Z1445 u91 91) u124 124),Z2658,Z3923⟩,⟨Z705,(R u106 Z1752 106),(R u57 Z2916 57),Z4019⟩,⟨Z904,(R u37 Z1971 37),Z3439,(R Z4097 u124 124)⟩⟩,⟨⟨Z155,Z1205,Z2395,Z3811⟩,⟨Z515,Z1518,(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨Z777,Z1818,(R u57 Z3124 57),(R Z4040 u107 107)⟩,⟨Z946,Z2030,Z3521,(R Z4127 u107 107)⟩⟩,⟨⟨Z287,Z1228,(R Z2485 u128 128),Z3861⟩,⟨(R (R Z588 u28 28) u44 44),Z1545,Z2796,Z3961⟩,⟨Z796,(R u101 Z1889 101),(R u64 Z3280 64),(R (R Z4058 u91 91) u115 115)⟩,⟨Z1028,Z2060,Z3608,(R Z4145 u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1078 21),(R u37 Z2291 37),Z3663⟩,⟨Z405,(R Z1340 u122 122),(R Z2619 u59 59),Z3905⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),Z2882,Z3990⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),Z3339,(R Z4083 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1145 21),(R u106 Z2368 106),Z3763⟩,⟨Z488,(R u85 Z1481 85),Z2664,Z3927⟩,⟨Z719,(R u106 Z1758 106),(R u57 Z2926 57),Z4025⟩,⟨Z923,(R u101 Z1988 101),Z3467,(R Z4104 u107 107)⟩⟩,⟨⟨Z159,Z1215,Z2417,Z3823⟩,⟨Z520,Z1530,Z2753,Z3946⟩,⟨Z782,(R Z1840 u44 44),Z3183,Z4044⟩,⟨Z959,Z2043,Z3546,(R Z4131 u107 107)⟩⟩,⟨⟨Z300,(R u57 Z1248 57),Z2563,Z3866⟩,⟨(R u108 Z598 108),Z1554,Z2804,Z3966⟩,⟨Z809,(R u101 Z1894 101),(R u64 Z3284 64),(R (R Z4062 u91 91) u124 124)⟩,⟨Z1037,(R u108 (R u106 Z2154 106) 108),Z3613,(R Z4150 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1107 85),(R (R Z2325 u105 105) u125 125),Z3689⟩,⟨Z429,(R (R Z1364 u28 28) u59 59),Z2650,(R Z3911 u115 115)⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1692 65) 101),Z2895,Z4001⟩,⟨Z883,(R u101 Z1940 101),Z3401,Z4087⟩⟩,⟨⟨(R u1 Z104 1),(R Z1180 u95 95),(R u106 Z2372 106),Z3780⟩,⟨(R u106 Z498 106),Z1506,Z2685,Z3932⟩,⟨Z724,Z1773,(R u57 Z2947 57),Z4030⟩,⟨Z929,(R u101 Z2000 101),Z3500,Z4108⟩⟩,⟨⟨Z173,Z1219,(R Z2430 u107 107),Z3832⟩,⟨Z528,Z1537,Z2771,Z3952⟩,⟨Z787,(R u108 Z1855 108),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4048⟩,⟨Z989,Z2049,Z3568,Z4136⟩⟩,⟨⟨Z333,(R Z1309 u28 28),Z2580,Z3874⟩,⟨(R u108 Z609 108),(R Z1577 u63 63),(R Z2830 u63 63),(R Z3971 u107 107)⟩,⟨Z814,(R u101 Z1901 101),Z3317,Z4067⟩,⟨Z1041,Z2185,Z3620,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4162 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3641⟩,⟨(R Z352 u69 69),Z1326,(R (R Z2592 u113 113) u122 122),Z3892⟩,⟨Z621,Z1646,(R Z2855 u115 115),Z3977⟩,⟨Z819,(R u37 Z1910 37),Z3323,Z4073⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u106 Z2356 106),Z3722⟩,⟨Z462,Z1434,Z2655,Z3919⟩,⟨Z695,(R Z1734 u42 42),(R Z2909 u128 128),Z4013⟩,⟨Z899,(R u37 Z1960 37),Z3433,Z4093⟩⟩,⟨⟨Z141,Z1199,Z2383,Z3791⟩,⟨(R u106 Z505 106),Z1514,(R (R Z2697 u115 115) u124 124),(R Z3937 u124 124)⟩,⟨(R Z773 u95 95),Z1788,(R u57 Z2955 57),Z4036⟩,⟨Z941,Z2026,Z3515,(R Z4124 u107 107)⟩⟩,⟨⟨Z186,Z1225,(R u108 Z2466 108),Z3858⟩,⟨(R (R Z563 u91 91) u107 107),Z1542,Z2792,Z3957⟩,⟨Z792,(R u108 Z1864 108),(R u64 Z3277 64),(R (R Z4055 u91 91) u107 107)⟩,⟨(R Z1014 u28 28),Z2056,Z3577,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R u108 (R Z2274 u107 107) 108) u124 124),Z3656⟩,⟨Z401,(R (R Z1337 u89 89) u122 122),(R Z2615 u59 59),Z3901⟩,⟨Z647,(R (R Z1656 u95 95) u128 128),(R u64 Z2868 64),Z3983⟩,⟨Z823,(R u101 Z1932 101),Z3331,Z4077⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),(R u106 Z2362 106),Z3758⟩,⟨Z476,Z1447,Z2659,(R Z3924 u91 91)⟩,⟨Z709,(R u106 Z1753 106),(R u57 Z2917 57),Z4021⟩,⟨Z906,(R u37 Z1972 37),Z3447,(R Z4098 u124 124)⟩⟩,⟨⟨Z156,Z1206,Z2400,Z3816⟩,⟨Z516,Z1519,(R u37 (R u21 Z2720 21) 37),Z3943⟩,⟨Z778,Z1822,(R Z3129 u63 63),Z4041⟩,⟨Z954,Z2031,Z3522,(R Z4128 u107 107)⟩⟩,⟨⟨Z288,(R u57 Z1239 57),(R u57 Z2490 57),Z3862⟩,⟨(R (R Z589 u28 28) u44 44),Z1546,Z2797,Z3963⟩,⟨Z805,(R u101 Z1890 101),(R u64 Z3281 64),(R Z4059 u91 91)⟩,⟨Z1030,(R u57 Z2076 57),Z3610,Z4146⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1080 21),Z2299,Z3665⟩,⟨Z406,Z1352,Z2647,Z3906⟩,⟨Z654,(R u37 (R u1 Z1672 1) 37),Z2888,Z3993⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),Z3341,(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1159 85),Z2369,Z3764⟩,⟨Z491,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2665,Z3928⟩,⟨Z720,Z1761,(R u57 Z2927 57),Z4026⟩,⟨Z924,(R u101 Z1996 101),Z3488,Z4105⟩⟩,⟨⟨Z160,Z1216,(R u127 Z2418 127),Z3824⟩,⟨Z521,Z1532,Z2765,Z3948⟩,⟨Z783,(R Z1842 u44 44),Z3204,Z4045⟩,⟨Z968,Z2045,Z3550,Z4133⟩⟩,⟨⟨(R Z323 u5 5),(R u57 Z1251 57),Z2565,Z3867⟩,⟨(R u108 Z601 108),Z1559,Z2806,Z3967⟩,⟨Z811,(R u101 Z1895 101),(R u64 (R Z3286 u63 63) 64),(R Z4063 u91 91)⟩,⟨Z1038,(R u108 (R u106 Z2156 106) 108),Z3614,(R (R Z4151 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),Z2329,Z3691⟩,⟨(R u65 Z443 65),(R (R Z1365 u28 28) u59 59),Z2651,Z3913⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1698 65) 101),Z2897,(R Z4003 u115 115)⟩,⟨Z894,(R u101 Z1941 101),Z3407,Z4088⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R u106 Z2373 106),Z3783⟩,⟨(R u106 Z501 106),Z1507,Z2686,(R Z3933 u115 115)⟩,⟨Z740,Z1774,(R u57 Z2948 57),(R Z4031 u124 124)⟩,⟨(R Z930 u81 81),Z2011,Z3505,Z4109⟩⟩,⟨⟨Z175,Z1220,Z2435,Z3833⟩,⟨Z531,Z1538,Z2776,Z3953⟩,⟨Z788,(R u108 Z1858 108),(R (R Z3210 u122 122) u128 128),(R Z4050 u91 91)⟩,⟨Z995,Z2051,Z3569,Z4137⟩⟩,⟨⟨Z334,(R Z1310 u28 28),Z2586,Z3875⟩,⟨(R u108 Z610 108),Z1606,(R u127 Z2840 127),Z3972⟩,⟨Z815,(R u101 (R Z1904 u69 69) 101),Z3318,(R Z4069 u107 107)⟩,⟨(R u21 Z1046 21),Z2188,Z3632,(R Z4156 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4163,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u108 (R u106 Z2260 106) 108),Z3651⟩,⟨Z359,Z1328,(R Z2593 u122 122),Z3896⟩,⟨Z622,(R Z1653 u95 95),Z2859,(R Z3978 u124 124)⟩,⟨Z820,(R u37 Z1911 37),Z3325,Z4074⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),Z2358,Z3724⟩,⟨Z470,Z1437,Z2656,Z3920⟩,⟨Z700,(R Z1737 u42 42),(R Z2910 u128 128),Z4017⟩,⟨Z901,(R u37 Z1961 37),Z3436,Z4095⟩⟩,⟨⟨Z149,Z1200,Z2387,Z3792⟩,⟨Z506,Z1516,(R u37 (R u21 Z2710 21) 37),Z3938⟩,⟨(R Z774 u95 95),(R (R Z1812 u107 107) u115 115),(R (R (R Z3076 u28 28) u44 44) u59 59),Z4037⟩,⟨Z944,Z2028,Z3517,(R Z4125 u107 107)⟩⟩,⟨⟨Z187,Z1226,(R u108 Z2468 108),Z3859⟩,⟨Z565,Z1543,Z2793,(R Z3958 u124 124)⟩,⟨Z794,Z1867,(R u64 Z3278 64),(R Z4056 u91 91)⟩,⟨(R Z1015 u28 28),Z2057,Z3578,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,Z2276,Z3658⟩,⟨Z402,(R (R Z1338 u89 89) u122 122),(R Z2616 u59 59),(R Z3902 u91 91)⟩,⟨Z648,(R (R Z1657 u95 95) u128 128),(R u64 Z2874 64),(R Z3985 u91 91)⟩,⟨Z824,(R u101 Z1933 101),Z3335,Z4079⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R u106 Z2366 106),Z3759⟩,⟨(R Z481 u42 42),(R u21 Z1449 21),Z2661,Z3925⟩,⟨Z714,Z1754,(R u57 Z2918 57),Z4022⟩,⟨Z920,(R u101 Z1986 101),Z3458,Z4099⟩⟩,⟨⟨Z157,Z1213,(R u127 Z2411 127),Z3820⟩,⟨Z518,Z1527,(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨Z780,Z1831,Z3158,Z4042⟩,⟨Z956,Z2034,Z3524,(R Z4129 u107 107)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1242 57),Z2541,Z3863⟩,⟨(R (R Z590 u28 28) u44 44),Z1547,Z2802,Z3964⟩,⟨Z806,(R u101 Z1891 101),(R u64 Z3282 64),(R Z4060 u91 91)⟩,⟨Z1035,(R u57 Z2080 57),Z3611,(R Z4148 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1105 85),(R u101 Z2304 101),Z3668⟩,⟨(R u1 Z408 1),Z1358,Z2648,(R Z3908 u107 107)⟩,⟨Z656,(R u37 (R u1 Z1677 1) 37),Z2889,(R Z3997 u107 107)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),Z3351,Z4085⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),Z2370,Z3775⟩,⟨(R u106 Z492 106),Z1500,Z2666,(R Z3930 u107 107)⟩,⟨Z721,Z1765,(R u57 Z2928 57),(R Z4027 u115 115)⟩,⟨Z925,(R u101 Z1997 101),Z3491,Z4106⟩⟩,⟨⟨Z161,Z1217,(R u127 Z2424 127),Z3825⟩,⟨Z522,Z1533,Z2766,Z3949⟩,⟨Z784,(R Z1843 u44 44),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4046⟩,⟨(R (R (R Z986 u81 81) u91 91) u115 115),Z2046,Z3563,(R Z4134 u115 115)⟩⟩,⟨⟨Z331,Z1288,Z2567,Z3868⟩,⟨(R u108 Z604 108),Z1565,Z2812,Z3968⟩,⟨Z812,(R u101 Z1896 101),(R u64 (R Z3287 u63 63) 64),Z4065⟩,⟨Z1039,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3616,(R Z4152 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1109 85),Z2339,Z3716⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1366 u28 28) u59 59),Z2652,(R Z3915 u124 124)⟩,⟨(R Z668 u69 69),Z1712,Z2898,Z4006⟩,⟨Z896,Z1957,Z3412,(R Z4089 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u106 Z2374 106),Z3784⟩,⟨Z502,Z1511,Z2689,Z3934⟩,⟨Z746,Z1782,(R u57 Z2950 57),Z4032⟩,⟨(R Z932 u81 81),Z2016,Z3508,Z4110⟩⟩,⟨⟨Z177,Z1221,(R u64 Z2443 64),Z3835⟩,⟨Z532,Z1539,Z2777,(R Z3954 u115 115)⟩,⟨Z789,(R u108 Z1859 108),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z4051 u91 91)⟩,⟨Z1001,Z2052,Z3570,(R Z4138 u124 124)⟩⟩,⟨⟨Z335,(R Z1311 u28 28),(R (R Z2588 u113 113) u122 122),Z3881⟩,⟨(R u108 Z611 108),(R u64 Z1615 64),(R u127 Z2841 127),Z3973⟩,⟨Z816,Z1905,Z3319,Z4070⟩,⟨(R u21 Z1049 21),(R (R Z2191 u44 44) u59 59),Z3633,(R Z4157 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u108 (R u106 Z2262 106) 108),Z3652⟩,⟨Z395,Z1331,Z2604,Z3897⟩,⟨(R Z642 u5 5),(R (R Z1654 u95 95) u128 128),(R u64 Z2861 64),Z3979⟩,⟨Z821,(R u37 Z1912 37),Z3327,Z4075⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),Z2359,Z3735⟩,⟨Z471,(R (R Z1444 u91 91) u124 124),Z2657,Z3922⟩,⟨Z703,Z1750,(R Z2911 u128 128),(R Z4018 u91 91)⟩,⟨Z903,(R u37 Z1970 37),Z3437,Z4096⟩⟩,⟨⟨Z150,Z1201,Z2389,Z3810⟩,⟨Z512,Z1517,(R u37 (R u21 Z2716 21) 37),Z3940⟩,⟨(R Z775 u95 95),(R (R Z1817 u107 107) u115 115),(R u57 Z3111 57),Z4038⟩,⟨Z945,Z2029,Z3519,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨Z284,Z1227,(R u108 Z2474 108),Z3860⟩,⟨(R Z587 u44 44),Z1544,Z2794,Z3959⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u64 Z3279 64),(R Z4057 u91 91)⟩,⟨Z1026,Z2059,Z3579,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1077 21),(R u37 Z2287 37),Z3661⟩,⟨Z404,(R (R Z1339 u89 89) u122 122),(R Z2618 u59 59),Z3904⟩,⟨Z650,Z1659,(R u64 Z2879 64),Z3987⟩,⟨Z825,(R u101 Z1934 101),Z3337,Z4080⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R u106 Z2367 106),Z3762⟩,⟨(R Z484 u42 42),(R u21 Z1452 21),Z2662,Z3926⟩,⟨Z718,(R u106 Z1755 106),(R u57 Z2924 57),(R Z4024 u107 107)⟩,⟨Z922,(R u101 Z1987 101),Z3465,Z4100⟩⟩,⟨⟨Z158,Z1214,(R u127 Z2416 127),Z3821⟩,⟨Z519,Z1529,(R u101 (R u85 Z2742 85) 101),(R Z3945 u91 91)⟩,⟨Z781,(R Z1839 u44 44),(R u64 Z3160 64),(R Z4043 u115 115)⟩,⟨Z957,Z2035,Z3525,(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1245 57),Z2562,Z3864⟩,⟨(R (R Z591 u28 28) u44 44),Z1551,Z2803,(R Z3965 u91 91)⟩,⟨Z807,(R u101 Z1892 101),(R u64 Z3283 64),(R Z4061 u91 91)⟩,⟨Z1036,(R u57 Z2083 57),Z3612,(R Z4149 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R u101 Z2311 101),Z3670⟩,⟨(R u1 Z411 1),(R (R Z1363 u28 28) u59 59),Z2649,Z3909⟩,⟨Z660,(R u37 (R u1 Z1678 1) 37),Z2891,Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),Z3388,Z4086⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),Z2371,Z3776⟩,⟨(R u106 Z495 106),Z1503,Z2667,Z3931⟩,⟨Z723,Z1771,(R (R u57 Z2929 57) u59 59),Z4029⟩,⟨Z927,(R u101 Z1999 101),Z3495,(R Z4107 u115 115)⟩⟩,⟨⟨Z164,Z1218,(R u127 Z2428 127),Z3830⟩,⟨Z524,Z1536,Z2770,(R Z3951 u107 107)⟩,⟨Z786,(R Z1844 u44 44),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4047 u124 124)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2047,Z3564,Z4135⟩⟩,⟨⟨Z332,Z1305,Z2579,Z3873⟩,⟨(R u108 Z607 108),Z1570,Z2813,Z3969⟩,⟨Z813,(R u101 Z1898 101),(R u64 (R Z3288 u63 63) 64),Z4066⟩,⟨Z1040,Z2181,Z3619,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1111 85),Z2343,Z3718⟩,⟨Z459,Z1431,Z2653,Z3916⟩,⟨Z671,Z1724,(R Z2906 u128 128),Z4009⟩,⟨Z897,Z1958,Z3417,(R Z4090 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1193,Z2379,Z3786⟩,⟨(R u106 Z503 106),Z1512,Z2692,Z3935⟩,⟨Z747,Z1785,(R u57 Z2951 57),(R Z4034 u91 91)⟩,⟨(R Z934 u81 81),Z2022,Z3509,(R Z4111 u124 124)⟩⟩,⟨⟨Z179,Z1222,(R u64 Z2445 64),Z3841⟩,⟨(R (R Z561 u91 91) u107 107),Z1540,Z2790,Z3955⟩,⟨Z790,(R u108 Z1861 108),(R u64 Z3275 64),(R Z4052 u91 91)⟩,⟨(R Z1011 u28 28),Z2053,Z3572,Z4139⟩⟩,⟨⟨Z345,(R Z1312 u28 28),(R (R Z2589 u113 113) u122 122),Z3888⟩,⟨Z612,(R Z1627 u28 28),Z2842,(R Z3974 u115 115)⟩,⟨Z817,(R u37 Z1906 37),Z3321,Z4071⟩,⟨(R u21 Z1053 21),(R (R Z2193 u44 44) u59 59),Z3635,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

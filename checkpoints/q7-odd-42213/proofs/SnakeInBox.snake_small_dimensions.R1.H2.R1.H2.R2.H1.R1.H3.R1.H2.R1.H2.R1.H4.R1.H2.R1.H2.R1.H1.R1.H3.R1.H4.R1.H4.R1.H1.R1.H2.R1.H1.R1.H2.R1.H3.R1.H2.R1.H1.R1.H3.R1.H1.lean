import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 3959857203) (lf 1108003719927611542) (lf 68726792364093)) (node (lf 113261375783055) (lf 8523341871) (lf 140202833862871) (lf 3227975)) (node (lf 414364153214615564) (lf 127008023109831) (lf 7047274569) (lf 1835104)) (node (lf 1044931881915957384) (lf 13893165199) (lf 974899) (lf 1044931881915957384))) (node (node (lf 13221568645) (lf 134702859460773) (lf 9224371956933029675162) (lf 572024230805094494)) (node (lf 10403094675) (lf 106115557105825) (lf 141302345375905) (lf 3195245)) (node (lf 6510092321) (lf 114912455614601) (lf 128108541542568) (lf 125357748158536)) (node (lf 7315365933) (lf 123709085573321) (lf 2023603) (lf 7315365933))) (node (node (lf 13355786375) (lf 35738222026805) (lf 8389369941) (lf 141304291885280)) (node (lf 117110136283283) (lf 11953868503918762827780) (lf 4280131071041755430948) (lf 116557896908816)) (node (lf 125906229469349) (lf 5436448837) (lf 1957999) (lf 138553498501216)) (node (lf 3154436111) (lf 14698586323) (lf 7852564533) (lf 3154436111))) (node (node (lf 110512261111943) (lf 106115557187765) (lf 53332690001999) (lf 3326245)) (node (lf 10738647188) (lf 1630279) (lf 4353927054535982596166) (lf 138549740404776)) (node (lf 127005338427527) (lf 1695823) (lf 7449976913) (lf 127005338427527)) (node (lf 35737416622097) (lf 1098999269653364884) (lf 16577781975) (lf 35737416622097)))) (node (node (node (lf 1106053) (lf 12148170899) (lf 8255152219) (lf 563017030879117372)) (node (lf 2951695242168969052172) (lf 139650796044462) (lf 1008928926708973774) (lf 3195211)) (node (lf 1812127759) (lf 1035941177416278150) (lf 7047258153) (lf 2080894)) (node (lf 163831125229612) (lf 1712209) (lf 811091) (lf 163831125229612))) (node (node (lf 13221666949) (lf 1098977826827436180) (lf 6510321755) (lf 572022031244836926)) (node (lf 14161207443) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3309935)) (node (lf 123158188531856) (lf 1044945627757707400) (lf 8389501029) (lf 123159530176596)) (node (lf 15906250925) (lf 114912724066449) (lf 1859795) (lf 15906250925))) (node (node (lf 13355901063) (lf 68723570860085) (lf 139103053766869) (lf 3187075)) (node (lf 117110136283269) (lf 125907840344261) (lf 130307766132933) (lf 126453501706256)) (node (lf 125906229436549) (lf 7315497029) (lf 8523735119) (lf 139653278580836)) (node (lf 11879702695) (lf 14698569875) (lf 16980549813) (lf 11879702695))) (node (node (lf 13490004101) (lf 139101174472885) (lf 6510338127) (lf 3309863)) (node (lf 221203) (lf 56630687899719) (lf 131407277777063) (lf 109963242962996)) (node (lf 26940786663461) (lf 6375989319) (lf 7315529777) (lf 26940786663461)) (node (lf 3288703017) (lf 1761367) (lf 8389615675) (lf 3288703017)))) (node (node (node (lf 4630585349) (lf 33538661834773) (lf 14967087323) (lf 141304224653501)) (node (lf 7674566190327676371080) (lf 35738289143856) (lf 53332622934096) (lf 3342667)) (node (lf 423372451980984334) (lf 40136939708425) (lf 860233) (lf 123158187999296)) (node (lf 12483674284) (lf 53331750395977) (lf 2023669) (lf 12483674284))) (node (node (lf 1543577607) (lf 4094124083) (lf 53332555767885) (lf 9445881521099733975230)) (node (lf 5704425491) (lf 1153027620231053472) (lf 194620404039779) (lf 3277179)) (node (lf 29139809902597) (lf 745549) (lf 8389500973) (lf 139652204838996)) (node (lf 12684992653) (lf 1008921229322190992) (lf 1024117) (lf 12684992653))) (node (node (lf 40134925950983) (lf 68723839311925) (lf 139103053717709) (lf 3293443)) (node (lf 5838659591) (lf 125907571875973) (lf 8707908163813707907236) (lf 1376296)) (node (lf 1368103) (lf 14832771277) (lf 13503584176538181550126) (lf 1368103)) (node (lf 12819226791) (lf 522468140014780484) (lf 1040503) (lf 12819226791))) (node (node (lf 7379454313395251101828) (lf 1135012671898730668) (lf 8523604059) (lf 3326251)) (node (lf 14631256219) (lf 12027664488512367419398) (lf 9076843046387410583718) (lf 125356405981236)) (node (lf 468400752277356552) (lf 7449731087) (lf 60480119504944) (lf 468400752277356552)) (node (lf 4362477585) (lf 531472590289027094) (lf 13946306041455445753914) (lf 4362477585)))) (node (node (node (lf 4630814725) (lf 522450545680990228) (lf 16846151899) (lf 9445872513899808129212)) (node (lf 1543675923) (lf 35738154827808) (lf 123710025212065) (lf 3162467)) (node (lf 794657) (lf 468418346611163144) (lf 128108608659657) (lf 139650862661696)) (node (lf 7315267629) (lf 53331750363153) (lf 2007219) (lf 7315267629))) (node (node (lf 4764917767) (lf 12819341499) (lf 6510321741) (lf 141304359002337)) (node (lf 5704687637) (lf 55531042054213) (lf 59930162520133) (lf 98965710602256)) (node (lf 10773348927599370608644) (lf 1794253) (lf 139104127590605) (lf 138552827412566)) (node (lf 3288719399) (lf 5704933395) (lf 8389566565) (lf 3288719399))) (node (node (lf 9740205152082650513412) (lf 4094074925) (lf 1826911) (lf 3211529)) (node (lf 10805764245) (lf 125908377182341) (lf 1892455) (lf 117659019165736)) (node (lf 1324114368627269638) (lf 15906611405) (lf 140203773255855) (lf 1324114368627269638)) (node (lf 1450033) (lf 121510330785941) (lf 8523800663) (lf 1450033))) (node (node (lf 112161729912964) (lf 4362592303) (lf 8523604047) (lf 3227973)) (node (lf 6241394709) (lf 113812943986823) (lf 7047274597) (lf 1572928)) (node (lf 128104447385737) (lf 16040730831) (lf 958547) (lf 128104447385737)) (node (lf 106114751766673) (lf 122609976533143) (lf 17114816731) (lf 106114751766673))))) (node (node (node (node (lf 155653) (lf 3557187603) (lf 1108007568553853078) (lf 563017031416119388)) (node (lf 113261375774854) (lf 140200686117051) (lf 140202833862863) (lf 3293511)) (node (lf 6375612443) (lf 127007486173319) (lf 7047274537) (lf 1867876)) (node (lf 1044931881915941000) (lf 16040845519) (lf 1007715) (lf 1044931881915941000))) (node (node (lf 10000375941) (lf 846776247694688404) (lf 1810525) (lf 572024230805094462)) (node (lf 12013707411) (lf 141300197728433) (lf 1153045214564942032) (lf 3309933)) (node (lf 12953329809) (lf 1044949476249747652) (lf 128108541313192) (lf 126457259802696)) (node (lf 11879686309) (lf 114912858284177) (lf 2056419) (lf 11879686309))) (node (node (lf 10134610055) (lf 4362575931) (lf 8389369933) (lf 141304291655872)) (node (lf 12147925125) (lf 11953940561512800755716) (lf 4280113054993776934948) (lf 117657408552976)) (node (lf 125905424130181) (lf 6241787981) (lf 8523735143) (lf 139653010145376)) (node (lf 7449468967) (lf 14295916691) (lf 7852433461) (lf 7449468967))) (node (node (lf 9731907717) (lf 139101174472891) (lf 69825498701911) (lf 3162407)) (node (lf 10067542152) (lf 47834058006599) (lf 4353927054535982596134) (lf 139649252048936)) (node (lf 95668787273862) (lf 5436465223) (lf 7449976881) (lf 95668787273862)) (node (lf 4362477615) (lf 1098995421161226388) (lf 2056315) (lf 4362477615)))) (node (node (node (lf 1204357) (lf 12550824083) (lf 6376087635) (lf 4612235521360850026556)) (node (lf 2951695242168969052168) (lf 1581121) (lf 1144037465621479630) (lf 3244363)) (node (lf 4228079639) (lf 1035945575865442438) (lf 7047258185) (lf 109964048269376)) (node (lf 1433773) (lf 53331750412361) (lf 811059) (lf 1433773))) (node (node (lf 13221798021) (lf 9002857884217955877012) (lf 68725718605909) (lf 141304358887647)) (node (lf 7748434236364146507923) (lf 1153027620231151792) (lf 1153045214564843680) (lf 3252619)) (node (lf 1351717) (lf 1044949476249747592) (lf 7315693645) (lf 125358553464916)) (node (lf 12684992677) (lf 123709085556881) (lf 1859763) (lf 12684992677))) (node (node (lf 13356032135) (lf 8389107771) (lf 123709890928845) (lf 3195139)) (node (lf 954862087049461892) (lf 112713432342661) (lf 130307497435301) (lf 138548129792016)) (node (lf 810742502202318980) (lf 5167947789) (lf 8523735087) (lf 138553901154406)) (node (lf 12819243183) (lf 1744981) (lf 16443547861) (lf 12819243183))) (node (node (lf 11342585993) (lf 139101174472877) (lf 8523620447) (lf 3326247)) (node (lf 483355) (lf 47833655336967) (lf 9076870068535266394310) (lf 116560312827956)) (node (lf 468400752277372964) (lf 7449731143) (lf 60480388137040) (lf 468400752277372964)) (node (lf 4362477613) (lf 531476438915366982) (lf 8523833435) (lf 4362477613)))) (node (node (node (lf 4630618117) (lf 33538661720085) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 7674638256168252850316) (lf 35738289143840) (lf 53332622934048) (lf 3178833)) (node (lf 1318945) (lf 468418346611163204) (lf 860201) (lf 125357211287616)) (node (lf 1417261) (lf 5436448841) (lf 2056437) (lf 1417261))) (node (node (lf 2617319431) (lf 8254890043) (lf 68725987057749) (lf 9445881521099197104318)) (node (lf 46732801122323) (lf 1153027620096835744) (lf 15504023779) (lf 3309947)) (node (lf 55528894308389) (lf 745551) (lf 68726792429645) (lf 123159664394326)) (node (lf 15906349229) (lf 1728595) (lf 958565) (lf 15906349229))) (node (node (lf 40134925950981) (lf 4362575917) (lf 1008927827197329612) (lf 3326211)) (node (lf 14429642899) (lf 125908377247941) (lf 9003056068993060733092) (lf 105564391079976)) (node (lf 56628003282983) (lf 15906513101) (lf 140203773452495) (lf 56628003282983)) (node (lf 16040452263) (lf 522468140014780436) (lf 974951) (lf 16040452263))) (node (node (lf 3020005381) (lf 1564735) (lf 69825364418639) (lf 3309875)) (node (lf 4093861909) (lf 12027736546106405347334) (lf 9076870068535266164902) (lf 126455917625396)) (node (lf 92919941079177) (lf 4058707078566841466894) (lf 59380607877168) (lf 92919941079177)) (node (lf 106114751783081) (lf 531476438915268630) (lf 17114833147) (lf 106114751783081)))) (node (node (node (lf 9463472261) (lf 522446697188851732) (lf 14967070875) (lf 9335178535360133824700)) (node (lf 3422740499) (lf 106115691421857) (lf 141302345490593) (lf 3228003)) (node (lf 6509830161) (lf 468418346611146760) (lf 128108608659625) (lf 116561655005256)) (node (lf 4094009381) (lf 5436416017) (lf 2056439) (lf 4094009381))) (node (node (lf 4765048839) (lf 12685107355) (lf 8389402717) (lf 141304359002305)) (node (lf 46732801122309) (lf 46734143692805) (lf 55531981545509) (lf 1179664)) (node (lf 99517413531813) (lf 1794255) (lf 139104127590573) (lf 139652339056726)) (node (lf 4228259887) (lf 6107619411) (lf 8389566549) (lf 4228259887))) (node (node (lf 9731907719) (lf 68723570810925) (lf 53332690034775) (lf 3178789)) (node (lf 10805747849) (lf 954875284611965060) (lf 61029808365639) (lf 123156577386536)) (node (lf 96218610196615) (lf 14832738445) (lf 139654017630414) (lf 96218610196615)) (node (lf 35737416622121) (lf 121510330671253) (lf 7986798679) (lf 35737416622121))) (node (node (lf 3154255887) (lf 69823350956079) (lf 123710025195735) (lf 3293509)) (node (lf 6241296397) (lf 127008023060679) (lf 7047274597) (lf 1638472)) (node (lf 792726454291169416) (lf 14027448463) (lf 958515) (lf 792726454291169416)) (node (lf 106114751733905) (lf 1108007568553951430) (lf 17114816699) (lf 106114751733905))))) (node (node (node (node (lf 155655) (lf 1378133375302656018) (lf 9076798001593970114710) (lf 563017031416119356)) (node (lf 26939175854089) (lf 140200686117039) (lf 140202699612375) (lf 3342663)) (node (lf 6375612439) (lf 127008023044231) (lf 860261) (lf 1884262)) (node (lf 385069) (lf 14966972559) (lf 1007699) (lf 385069))) (node (node (lf 11074117765) (lf 1098981675319574692) (lf 53332555817045) (lf 572024230804963390)) (node (lf 10403111059) (lf 141300197728417) (lf 1013431976714698912) (lf 3342701)) (node (lf 15100813457) (lf 936859236700815496) (lf 128108407095464) (lf 138551887888456)) (node (lf 12685025453) (lf 123709085573265) (lf 2056403) (lf 12685025453))) (node (node (lf 13355835527) (lf 68723839311931) (lf 123709890978005) (lf 141304157438144)) (node (lf 14295408773) (lf 11953940565911115702276) (lf 4280131071041755185188) (lf 123154966773776)) (node (lf 99517413499013) (lf 7315529805) (lf 7449927759) (lf 126459138850916)) (node (lf 7449600047) (lf 14698602707) (lf 16980549861) (lf 7449600047))) (node (node (lf 110510650499205) (lf 139100906021045) (lf 6510338135) (lf 3211559)) (node (lf 10738647176) (lf 56630151028807) (lf 4353900032388126785574) (lf 1474612)) (node (lf 126455515504774) (lf 6376005711) (lf 7449747505) (lf 126455515504774)) (node (lf 35737416605737) (lf 9003002017000365523092) (lf 8523849851) (lf 35737416605737)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 8255168603) (lf 563013732344234044)) (node (lf 114910844690577) (lf 35738356260913) (lf 1144036915530088654) (lf 3260747)) (node (lf 6375858199) (lf 1646665) (lf 7047258153) (lf 116561118134336)) (node (lf 1532077) (lf 5436465225) (lf 679987) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 1098981675319459988) (lf 6241869909) (lf 9445881521099734106334)) (node (lf 1220629) (lf 1153027620231151776) (lf 1153045214430625952) (lf 3187075)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 7315693613) (lf 126458065109076)) (node (lf 11611185293) (lf 123709085524113) (lf 1728691) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 139103322218709) (lf 3227907)) (node (lf 1237015) (lf 125908377215173) (lf 9003074085041039229124) (lf 139647641436176)) (node (lf 1026915284316102788) (lf 7315628109) (lf 69826438291535) (lf 139653412798566)) (node (lf 11879702671) (lf 51132995624981) (lf 16443547829) (lf 11879702671))) (node (node (lf 13490069641) (lf 139100905971885) (lf 69825364451415) (lf 3244331)) (node (lf 745499) (lf 56630687948871) (lf 9076870068535266394278) (lf 117659824472116)) (node (lf 468396903785332744) (lf 5302181903) (lf 60480388137008) (lf 468396903785332744)) (node (lf 4362477609) (lf 423386199232135190) (lf 8523833403) (lf 4362477609)))) (node (node (node (lf 2483200005) (lf 270245118056103956) (lf 14832853147) (lf 9445872513900345131196)) (node (lf 7674638256168252850312) (lf 292768064666468384) (lf 53332622835744) (lf 3211601)) (node (lf 270353) (lf 3837283095438648967176) (lf 7047028777) (lf 126456722931776)) (node (lf 3288703013) (lf 6510223437) (lf 2007267) (lf 3288703013))) (node (node (lf 4764803079) (lf 3959840795) (lf 6510321749) (lf 9445881518900173848766)) (node (lf 3556941829) (lf 1613893) (lf 15436906723) (lf 3342715)) (node (lf 55528894341157) (lf 181425459019852) (lf 68726792429613) (lf 125358687682646)) (node (lf 15906218125) (lf 5839167571) (lf 958549) (lf 15906218125))) (node (node (lf 40134926016521) (lf 68723839311917) (lf 1135030266232520908) (lf 3350935)) (node (lf 14429642887) (lf 117111747289221) (lf 9003074083391570215076) (lf 109962437656616)) (node (lf 56627600613383) (lf 14832738501) (lf 140203773452463) (lf 56627600613383)) (node (lf 12819226767) (lf 522464291522641940) (lf 974935) (lf 12819226767))) (node (node (lf 95117487743109) (lf 4362592315) (lf 6376054863) (lf 3350935)) (node (lf 6241345557) (lf 118211393167559) (lf 9076870067985174806694) (lf 138550545711156)) (node (lf 128104447402149) (lf 14027448519) (lf 1007733) (lf 128104447402149)) (node (lf 106114751783057) (lf 122609976631495) (lf 16980599003) (lf 106114751783057)))) (node (node (node (lf 10000343173) (lf 522450545680875540) (lf 14698569883) (lf 9445872510601273245884)) (node (lf 3025491222364862709779) (lf 141300197744829) (lf 141302345474257) (lf 3309923)) (node (lf 6510092321) (lf 114912455614661) (lf 128108608430249) (lf 117661166649416)) (node (lf 3020201997) (lf 6510223377) (lf 2023651) (lf 3020201997))) (node (node (lf 10134560903) (lf 16845889723) (lf 68725718556749) (lf 141304358772929)) (node (lf 12147925139) (lf 55531042086981) (lf 59930162274341) (lf 105562780467216)) (node (lf 125905692598437) (lf 14631420108) (lf 130307430383788) (lf 125359358771296)) (node (lf 7449485359) (lf 5839151123) (lf 8389566517) (lf 7449485359))) (node (node (lf 11342520455) (lf 8389107765) (lf 69825498701915) (lf 3227941)) (node (lf 87970997764232) (lf 1026932878649892996) (lf 56631493189671) (lf 125355600674856)) (node (lf 127005338443943) (lf 15906480269) (lf 131407076245678) (lf 127005338443943)) (node (lf 26941189333009) (lf 1098999269653364932) (lf 17114783975) (lf 26941189333009))) (node (node (lf 3154239495) (lf 8523358271) (lf 140202833862875) (lf 3342661)) (node (lf 6241624085) (lf 118210990497927) (lf 57731273498665) (lf 1736788)) (node (lf 1044931881915957412) (lf 14966972615) (lf 1007735) (lf 1044931881915957412)) (node (lf 797232803100295312) (lf 999917328870719638) (lf 16846119099) (lf 797232803100295312))))) (node (node (node (node (lf 141838207991812) (lf 12550840499) (lf 6376104027) (lf 563017031415988284)) (node (lf 44532435656713) (lf 105565935583406) (lf 140202699579599) (lf 3162443)) (node (lf 6375858209) (lf 963883583378350214) (lf 7047258185) (lf 2064508)) (node (lf 483373) (lf 16040714383) (lf 1007667) (lf 483373))) (node (node (lf 11074183301) (lf 1098981675319574676) (lf 68725987057755) (lf 572024230268092478)) (node (lf 12013723795) (lf 141300197630113) (lf 1153045214564941984) (lf 3285391)) (node (lf 15101075617) (lf 8560226109437932765320) (lf 1941613) (lf 139651399532616)) (node (lf 11879686285) (lf 123709085556937) (lf 2056371) (lf 11879686285))) (node (node (lf 11208417415) (lf 4094124085) (lf 139103322218715) (lf 3162371)) (node (lf 14295670933) (lf 117111747322053) (lf 130307497681061) (lf 125353990062096)) (node (lf 125906229502117) (lf 6241755205) (lf 7449927727) (lf 138553766936676)) (node (lf 7449468943) (lf 14430134419) (lf 16980549845) (lf 7449468943))) (node (node (lf 11342520453) (lf 106115557138605) (lf 69825498701903) (lf 3227943)) (node (lf 10738630792) (lf 43435608825863) (lf 4353927054535982366758) (lf 105565196386356)) (node (lf 1384489) (lf 7449747535) (lf 7315726385) (lf 1384489)) (node (lf 26941055115281) (lf 1098999269653250196) (lf 8389615707) (lf 26941055115281)))) (node (node (node (lf 1409359877) (lf 33538661834789) (lf 4501428942933745877018) (lf 141304224653533)) (node (lf 6493974569610265067656) (lf 292768064666468384) (lf 1843297) (lf 3293515)) (node (lf 279240770828025870) (lf 44535120453701) (lf 57731139051561) (lf 117660629778496)) (node (lf 1532079) (lf 6510223439) (lf 4501537042519412064306) (lf 1532079))) (node (node (lf 1105927) (lf 4228358203) (lf 8389369947) (lf 9445881521099734106302)) (node (lf 3556941843) (lf 9445602264933595480224) (lf 6913040483) (lf 3219847)) (node (lf 55528357437477) (lf 647245) (lf 8389501005) (lf 138552693194836)) (node (lf 15906218149) (lf 941365585509941392) (lf 9224480056518695862450) (lf 15906218149))) (node (node (lf 1122313) (lf 4362575925) (lf 139103322218701) (lf 3252619)) (node (lf 5838659603) (lf 117111478853765) (lf 9003074085041039229092) (lf 98967321215016)) (node (lf 1026919682631049348) (lf 14027432133) (lf 69826438291503) (lf 139654889193596)) (node (lf 16040468655) (lf 51132995510293) (lf 16443416757) (lf 16040468655))) (node (node (lf 13490266249) (lf 864795044787683500) (lf 6376087639) (lf 3309867)) (node (lf 12483518610) (lf 56630687883271) (lf 8781695141208057757862) (lf 123157382692916)) (node (lf 468400752277372936) (lf 7449862223) (lf 495455339618631728) (lf 468400752277372936)) (node (lf 3288670225) (lf 531476438915366934) (lf 8255135803) (lf 3288670225)))) (node (node (node (lf 4630683653) (lf 522450545680990244) (lf 14967070931) (lf 9445872513900345000124)) (node (lf 7674638256168252833928) (lf 35738289045536) (lf 53332488618016) (lf 3318163)) (node (lf 532513) (lf 468414498119122952) (lf 7047028777) (lf 138551351017536)) (node (lf 4094042157) (lf 6510223433) (lf 2007251) (lf 4094042157))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 5704425477) (lf 46734412161093) (lf 1876069) (lf 92368640737296)) (node (lf 55528894275589) (lf 1695949) (lf 13429788191944442740780) (lf 126458199326806)) (node (lf 1433647) (lf 6107603027) (lf 958517) (lf 1433647))) (node (node (lf 9740205138888510980100) (lf 8389140541) (lf 1135028616763703500) (lf 3178761)) (node (lf 117657878806662) (lf 125907840311429) (lf 9003074085041038983332) (lf 116559507521576)) (node (lf 1324083581899038726) (lf 15906480325) (lf 131407143362735) (lf 1324083581899038726)) (node (lf 16040583343) (lf 522468140014665748) (lf 8523800679) (lf 16040583343))) (node (node (lf 112161729937549) (lf 69823350956091) (lf 8523604055) (lf 3178821)) (node (lf 4093911061) (lf 127007486189767) (lf 1908841) (lf 139650057355316)) (node (lf 97318121808009) (lf 14966989007) (lf 958563) (lf 97318121808009)) (node (lf 106114751766697) (lf 118211661586583) (lf 16980598971) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 103915996881045) (lf 16846119067) (lf 2089087)) (node (lf 10134659219) (lf 141300197744801) (lf 123709890896033) (lf 3342691)) (node (lf 6509830161) (lf 128106595147973) (lf 128108474212521) (lf 123158724870216)) (node (lf 7315234853) (lf 101553310987325458780586000) (lf 2023635) (lf 7315234853))) (node (node (lf 11208302727) (lf 1548349) (lf 6241820749) (lf 141304224555201)) (node (lf 14295408787) (lf 55531042021381) (lf 4280131071041755430980) (lf 109960827043856)) (node (lf 99517145063557) (lf 1679437) (lf 138554371571884) (lf 126458870415456)) (node (lf 4228243495) (lf 14430150867) (lf 7852564565) (lf 4228243495))) (node (node (lf 13490004103) (lf 8389107757) (lf 6510338139) (lf 3309861)) (node (lf 87970997764232) (lf 1026937276964839556) (lf 61029808136231) (lf 126455112319016)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 139654017433774) (lf 127004935774343)) (node (lf 3288719401) (lf 990909030104334484) (lf 17114783959) (lf 3288719401))) (node (node (lf 113811198713999) (lf 8523341883) (lf 123710025162959) (lf 3211591)) (node (lf 270233571573268492) (lf 127007083520135) (lf 860263) (lf 1753174)) (node (lf 1044928033423917192) (lf 16040714439) (lf 974931) (lf 1044928033423917192)) (node (lf 864788446912544912) (lf 1108007568553951382) (lf 2072701) (lf 864788446912544912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa3a8c2e907d5 0x1c123a9c2ed08c2 0x1664116475589fe 0x179431242238446) (w 0x1d661da83ee8eaf 0x1d6e301858507a1 0xa0e14182850321 0x1d762bf85850c49)) (q (w 0x12b2193c51d064d 0x15fc1f6475f8c7a 0x164c30c43ed87e6 0x121c1fd43f38c3a) (w 0xba41f646198bbe 0x13442ca84d68c3b 0x135e2a1862289a3 0x1d862cf85a50c59))) (q (q (w 0xfba3b1c0a101dd 0xf7a2c0c5810b1a 0xf821efc3e70b2e 0xf9e2e386130b4a) (w 0x1d962e385f30c25 0xffa3b3c3b507a5 0x179430347698bbe 0xff42cf84028ed7)) (q (w 0x100e23f82f507fb 0x1db606482cf07c5 0x13823b7c59b0c25 0x18ec30b4771895e) (w 0x31c1f047738be6 0x1dde2f986168eeb 0x1de613485c90ee5 0x185a3bdc63d094d)))) (q (q (q (w 0x1df631c85f304da 0x1323bfc4ff0ae1 0x1624261478185fa 0x1e1628f84cc8f07) (w 0x18823c3c2fb0801 0x161431047898bca 0xf5a3c6c3eb0f17 0xb1c1ee478f8b6a)) (q (w 0x1e4e2f986148f23 0xff23bac5cf0ee9 0x1e5e240879585fa 0x188a3bbc6390eed) (w 0x4ec0c847998ba2 0x1e762d082268f37 0xf7a3cfc1f70321 0x9cc14b47a1858e))) (q (q (w 0x8742bd82148f47 0x1b9406386fc842b 0x15ee2e386ea843b 0x1e9637b80c70e61) (w 0x18922bdc5c90af5 0x178c31247a78ba2 0x19bc34b868e8f53 0x1e323d5c189066a)) (q (w 0x321b8c36d06e2 0x9a430b478d85fa 0x62432a86708f5b 0x1ebe1df83e08ce3) (w 0xaaa3d8c3b507a9 0x9a409d87b38506 0x1ede2c584c28f6b 0xcaa3dcc5f70321))))) (q (q (q (q (w 0x12523ddc329069e 0x68c0c847bd88b2 0x1f0620d848a8f7f 0x1f0e37781270dcd) (w 0x1f1639481270e19 0x1f1e39981270e1d 0x185a3e4c4af0985 0x149c1f9449b8936)) (q (w 0x1ec62da87b08f97 0x18923cac47b0f29 0x17d421047cd8bd6 0x1f462c683d48f9f) (w 0x18a2337c66f0311 0x57c0c047d38a86 0x150c27047d58a3a 0x4ec0c147d7895e))) (q (q (w 0x7cc0c047d983ee 0x81c06b8191008e 0x181a3edc7d9014e 0x8523eec43b04ba) (w 0x104c2d747df8266 0x1f8e08982988fc3 0x16ba3f2c1f10531 0x163410c45fd8bfa)) (q (w 0x1fa613e82968fcf 0x17cc31647eb823a 0x1fbe355864c8fdb 0x14fa3f8c0070cda) (w 0x1fce26684d3035e 0x1fd6132826d0321 0xcd400387ef0d15 0x1fde355868a8fdf)))) (q (q (q (w 0xfaa3fcc5830981 0x13323fdc5d908c6 0x195432947fd8a72 0x19562c484be8ca7) (w 0x9cc3d447ff87a2 0x1424099816a8f53 0x200e2f286029003 0x10d4402c0b907a5)) (q (w 0x143c26148078b86 0x14a4381450f8266 0x202e1cb84969013 0xa62406c1ed052d) (w 0xe7424a480f83b2 0x204e15c83d09023 0x1936327864d000d 0xf4a327c5bb0c0d))) (q (q (w 0x1bc240ac21b0b1a 0x1bea40bc6e90572 0x64240cc7030572 0x145418c481b82ba) (w 0x1fc40c4481d872e 0x207e2c382188fe3 0x622410c3970625 0x160c25f41898cda)) (q (w 0x1a2e34583348cdb 0x181a411c2610321 0x209e1e888258b0a 0x89a400c1ed1001) (w 0xe7435f48298356 0x14ec267482b872e 0x19243238006905b 0x192621a84928c8f)))))) (q (q (q (q (q (w 0xf42417c4590925 0x17cc3174831856a 0x20d616c84d29067 0x20de2dc85290c05) (w 0x86441cc5870c0d 0x20f622c87689077 0x1b8a41fc3970e4d 0x1d9a420c6d908c6)) (q (w 0x210e05c85c3086a 0x124a422c0ad07a5 0x96c30248478232 0x1bc07348498a62) (w 0x21360f886ba9097 0x1882411c2671045 0xad41ef484f8a96 0x214e293856c90a3))) (q (q (w 0x189242ac3bf07c5 0x193a42bc47704fa 0x1302327c25d0882 0x216e10d88598b16) (w 0x16f405c84410ecd 0x217e2c484e090bb 0x7d4411486187e2 0x892431c2b1055a)) (q (w 0x6a430a85a70346 0x219e2a1862090cb 0x1eaa434c44107a5 0xfea435c0eb01da) (w 0x11ec1fd486d88fe 0x68c111486f878a 0x16fc1ea48718566 0x21d625784e290e7)))) (q (q (q (w 0x16ec2f284410c0d 0x21e6095822290ef 0x39222bc4570945 0x160c270487b807e) (w 0x21fe1d384ac90fb 0x14a43024881889e 0x221629484c49107 0xac2443c39b0635)) (q (w 0x150427048898392 0x22362d8876a9117 0x17443ab488f8846 0x88a449c4771123) (w 0x13aa44ac01d003e 0x16c41e948978a82 0x58a44cc441076a 0x1f4a44dc1d1008e))) (q (q (w 0xba41f847d38ba2 0x1efe0e587be913b 0x1efa44fc04109e1 0xacc113822d040e) (w 0x22862da8868845b 0xf8a3acc5d50eb1 0x150c3c448a3818e 0x16542d58224914b)) (q (w 0x22a62ee84f0914f 0x22ae2ca85ab0451 0x22b62e783bf1145 0x12b2457c1cf0c5d) (w 0x194c00348b186a6 0x22ce24083fc8ca7 0x15ca18dc0550635 0x176442b48b58736))))) (q (q (q (q (w 0x22e60c78270916f 0x22ee2e681490451 0x13445ec2e107d5 0x22fe17f832a809b) (w 0x1da2414c8290451 0x2406b48c18902 0x9f414a48c38016 0x231e2a1856c918b)) (q (w 0x18da43cc23f10f1 0x12bc27248c98a82 0x17642f288569197 0x2336166814c90af) (w 0x1b02467c22907c6 0x11341f048d183de 0x235622c84a691a7 0x235e13582630321))) (q (q (w 0x21a244bc2e1112d 0xf8a434c5c30172 0x132430948d98042 0xfc417083248993) (w 0x237612b870691b7 0x1fde19a87f70cf1 0x14a429788df8586 0x184c2d184d491c3)) (q (w 0x9a411682ac91c7 0x18cc2cd8634845b 0x1c9415c87468c67 0x239610480d68c6b) (w 0x1f523bec5c90ef9 0x171441647d580c2 0x20d62e58834905b 0x1d42451c5cf1145)))) (q (q (q (w 0x175c26b48e78bb6 0x1d4e2ed875289af 0x238a287c5c10a1d 0x9b443248e38b8a) (w 0xdc6239837090cb 0x2272474c43b108d 0x1944003489d8bb6 0x1e32580068ca3)) (q (w 0xcd2102c6730409 0x1a2419a464b8d0e 0x1a1e34683348ce7 0xcd2344c68f0669) (w 0x1a6c25843358d22 0x1a3e34f84b08d1b 0x12c2348c69d0961 0x1ac42f844b18d32))) (q (q (w 0x1a6e35a85f08d33 0x198a2f8c6b30be1 0x1ab432546638d5a 0x12c635684b08c97) (w 0x1a34ec6af0d41 0x1abc33940078d5e 0x1976355865c8ce7 0x19e2333c6ab0ccd)) (q (w 0x1aac34046798d56 0x1a36355868c8d03 0x19ea343c6a70d0d 0x1a5c341467b8d2e) (w 0x194634b86508d07 0x1982344c6970d11 0x19d433546618cea 0x19d62e488648cd7))))))) (q (q (q (q (q (q (w 0x86a1b8c5d906e1 0x4cc42d46978b16 0x1a8629384d48d3f 0x4cc26246a78c1a) (w 0x4cc3db82168d57 0x1abe167800c8d5b 0x11341f083df0786 0x8043f846b18b8e)) (q (w 0x85410c81310406 0x1ab62e086ac8d67 0x220a35ac24f0531 0x120c19e47b78b72) (w 0x6cc30b485b88fa 0x1694441c53d10cb 0x171c1f083df06ae 0x89a1f3c44d07ce))) (q (q (w 0x169c2fd882904e2 0x23ae13e82928bf7 0x32476c0b907a9 0x23aa477c0bf018a) (w 0x75c14348f1849e 0x23ce2f987ed0c62 0x23d623a846f0d11 0x1c2247bc5430de5)) (q (w 0x7c414b48f984fa 0x23f609f822891f7 0x1d2247fc5050de1 0x141438149018a0a) (w 0x141428887209207 0x17ee2c985fa920b 0x1d1a441c8830c25 0x32483c5b10b66)))) (q (q (q (w 0x1bc2484c7750786 0x220a485c5b30b6e 0x17cc486c3dd06ae 0x243e22685c70eca) (w 0x85a45ac5111169 0xf92488c1330b82 0x8fc14c4913856a 0x72c0ea808e922b)) (q (w 0x24660138224922f 0x180a48dc6770581 0x24762dc84c10b06 0x130a48fc395092d) (w 0x162411189218256 0x16fc3c783d1015a 0x24960d7853c9247 0x185c112892786b2))) (q (q (w 0x24a62cd85a10c2a 0x862495c4590809 0x6a43dc47d18fa2 0x1fc20d4c3f30c2e) (w 0x18c23dcc15302aa 0x6bc0a647f18be6 0x169c1128227004e 0x642496c3f30c2e)) (q (w 0x124a497c1f903ea 0x11743e6493188d6 0xe3c1ca83348f9b 0x24d62f5840e9267) (w 0xa6249bc45f0925 0x1a8c29b493983da 0xedc1e946a38d12 0x24de21289369277))))) (q (q (q (q (w 0x5aa49ec45d0925 0x1fc249fc4bb02b2 0x108c3e549418bbe 0x25161ac853c9287) (w 0x13824a3c5410ae1 0x17dc30b49498ba6 0x247e218891e9297 0x53249ec4291279)) (q (w 0x94c14c41a38346 0x253e17c8324929b 0x18624a8c3590c2d 0x11443c8495385ea) (w 0x255e21183d292ab 0x18924acc5270ad5 0x17b4235895b84fe 0x257e29484be92bb))) (q (q (w 0x258629484331239 0x24cc234c4690929 0x25962f4860692c7 0x177c31b49678496) (w 0x1db62e7876c92d3 0x25ae2a3815309c5 0x25b60dd81bd0c45 0x25be0dd81bd0c51)) (q (w 0xfea4b8c63b0f25 0x18324b9c5e105f6 0xaf43ff4975832e 0x9144b245338a66) (w 0x25de336860292cb 0x21d24bcc03909c9 0x13024bdc1bd0372 0xdbc270497d895e)))) (q (q (q (w 0xdc4bc497f86d2 0xb061a082c092f3 0x8aa4c0c4af097d 0x185a4c1c5c90fea) (w 0x1e9a4c2c22b0b4e 0x26124c3c2770bda 0xbec27549858b92 0x262e12180fe9313)) (q (w 0x184a465c5d31195 0xd9c310498d8a4e 0x18124c7c467092a 0x18124c8c535032e) (w 0xac006466d8cda 0x14d43fc89909327 0x25d60cc89748a6b 0x1e1a4c8c6450c61))) (q (q (w 0x174c43a4995877e 0x26660958170932f 0x188a4cdc12b0989 0xd5422a499d8bda) (w 0xd143ad499f87c6 0x179c30349a18682 0x76c0f2866e9347 0x269e13d8296934b)) (q (w 0x8240608829119d 0x189a467c76d0b9e 0x25ca313c6290afa 0xd5416e4629877e) (w 0x3044b9c3e107c6 0x10ec24949a98016 0x119c22e86889357 0x26b62a0862688bb)))))) (q (q (q (q (q (w 0x8a24d7c5290ae5 0x10cc38349b18b4e 0x248c11f88269367 0x10cc29487fe9247) (w 0xbd419e49b58b7e 0x26e6060800c936f 0x180a4ddc3bf0ed9 0x74c0b149bd8bce)) (q (w 0xec20b1c4f109d6 0xc8a4dfc32b0f76 0xc8a4e0c32b0042 0x3041f149c385be) (w 0x246648c82268183 0x1fb44e2c1d70ab9 0xf419249c79282 0xb2c1d483249393))) (q (q (w 0xf1c006406580ca 0xea61bc855e8597 0x1252234c38b08d1 0xec178497f92fe) (w 0xd9c1b184e085e3 0x248a4bfc97f1397 0x12141fd49238b72 0x273e1288604939b)) (q (w 0x124a4e8c37f0611 0x6c03c49d388ca 0x192200dc093012a 0x161447349d58242) (w 0x1b403c809693af 0x276e1d084aa93b3 0x1e2452c5d71149 0x2540d3802306b6)))) (q (q (q (w 0x230c06540238122 0x69e02f800c8123 0xd6e07080e5017a 0x277603480c301cd) (w 0x18f4141826710e1 0x8b62e4822c90e3 0x11643d349df8c7e 0x126624c849a8f4f)) (q (w 0x248a24dc44d07bd 0x16e433649238572 0x11fc02083088cdb 0x227a4f0c3ff0802) (w 0x141436e403f807e 0x278e06683ee913f 0x20ca474c46b11d1 0xe5c24a49e58c76))) (q (q (w 0x27a603180e693cf 0x13824f5c39d0ae5 0x19224f6c54505ca 0xf407349ef88d6) (w 0xa9411149f181c2 0x27ce010802b01ce 0xb0a466c2cf1199 0x5324fac6470cee)) (q (w 0x27de11488299052 0x27e62da80ad0ecd 0x1eaa463c4ff118d 0x18941b5854b0bda) (w 0x279a4fdc3eb0c4e 0x11ac4f349fd823e 0x1242500c11913ff 0x173c1134a0388ca))))) (q (q (q (q (w 0x281e1cb8490940b 0x248a409c5bf1025 0x17643ab49238a16 0x282e1df84009413) (w 0xdca506c5490c41 0xdc62a482e306e2 0x257a1b9c5d710cd 0xad41ee48678b72)) (q (w 0x283e1df83dc92bf 0x1302508c2cd07b9 0xa62509c4af09f2 0x1e6250ac25512ea) (w 0x102c1e947998bca 0xa41f0440b880e 0x8244c94a1787ba 0xf9450cc223044e))) (q (q (w 0x46e08d88109437 0x10ec50ec465108d 0x288617b84ea943f 0x88a511c5dd0aa6) (w 0x93c10c4a258282 0x17842004a278172 0x28ae0d7814a9453 0x1e1a516c06f01c5)) (q (w 0x132c1f247878bc2 0x28c616683e2945f 0x18524e1c9c11385 0x14ec2e285f304d6) (w 0x28d62e388d29467 0x100251bc3a50955 0x38251cc3ff06fa 0xd541f14a3b824e)))) (q (q (q (w 0x267c1f04a3d87c2 0x28fe1808618933f 0xf7a520c11d0925 0x1241ff4a438896) (w 0x47414b4a4587f6 0x18b44e28630948f 0x292602e8180938b 0x2552518c5cb1461)) (q (w 0x292e1df89558b8e 0xca2526c23b01dd 0x57c4544a4f85fe 0x185a454c2ff0966) (w 0x22c41f94a518b4a 0x18fc09384a69163 0xe9c164832494a7 0x295e2a1879894ab))) (q (q (w 0x31c52cc2cd07bd 0x8241e380aa94b7 0xcf2055c0d3017a 0xac23cac4030f2a) (w 0x1e5252ec17d03a2 0x17c06a82fd14aa 0x297e1e18a3094ab 0x1f3a530c4b309a5)) (q (w 0x18fc3d647cf88f6 0x11f42fc84208f5b 0xddc1bc863294c7 0xf742d2861294cb) (w 0x299e2e3834f06a6 0x12aa534c0690649 0xe6c2b84a6b824e 0x6cc29f4a6d83e2)))))))) (q (q (q (q (q (q (q (w 0x29be1e28a448a7f 0x1e1a538c1ed0ae1 0xbdc1954787878e 0x29ce090829285ef) (w 0xff402f83770649 0xc241fd4a7581aa 0x115419d841114ef 0x31c3d74a79947a)) (q (w 0x29ee1e283fe8f5f 0x16a42698a2b0999 0x2fc52f4a2b8b2e 0x29f602f80e494bf) (w 0x7b453fc1170531 0x11342e383dc9503 0x113431c87649507 0x31c2e78228950b))) (q (q (w 0xfca490c921150f 0xce42454a898472 0x2a3622c84a49517 0x8a2478c11711e1) (w 0x2a3e2e68141017a 0x52a548c06f01c9 0x30c00641ad835a 0xc141654a93817a)) (q (w 0xb2e2f083fd07fe 0x89254ac1cf0abd 0x1e7a54bc141040e 0x101c19a479f83e6) (w 0x17844ca434d869a 0x2a66015814a932b 0x194a280c50113d9 0x209a4f6c0b30176)))) (q (q (q (w 0xf143e74a9b8866 0xe9c19e47cf888e 0x8e40c84a9d8742 0x2a7e30b86130366) (w 0x2a86013801d02f5 0x27362ef83c51399 0x1e423eec5e50fb9 0xd8c17947918896)) (q (w 0x2a9623289e69547 0x23f62e780c911f9 0x2472553c1211355 0x16d43b34aa98a52) (w 0x2aae21a88468ecf 0x10d4556c46b108d 0x1e2e3c583ee955f 0x2ac62e4844d0f5d))) (q (q (w 0x1852559c5ad0451 0x262255ac44f0a7a 0x116431949898966 0xd5c16d4ab78a82) (w 0x2ae609382b085b7 0x212a503c433140d 0x233a55dc127018e 0x98454b48cf8786)) (q (w 0x19c0734abd8b9a 0x2b0621189d2957f 0x2b0e0af82ff09e1 0x1f2a562c0cd01c1) (w 0x2b442847cb847e 0x113452888d290a3 0xddc25648d38b8e 0xd8c2c287fa94a3))))) (q (q (q (q (w 0x13ec465498f931e 0x250e11f89429197 0x22c23c3c0d30f0d 0xefc51a48b1889e) (w 0x28ce31d8a32958f 0x265a3d7c5cf0f5d 0x172c508499789f6 0x299e1a88a669593)) (q (w 0x2a5a3d6c5c90f59 0x13e43eb4a978b9a 0x1aae2e086aa8faf 0x26a22fdc5f30bf5) (w 0x16f43ee49a98b9e 0x1ed631d87b48fbb 0x1f42487c639121d 0x164449447d18b86))) (q (q (w 0x209e2dd88269253 0x14ca3ffc5bf0ffd 0x15e441245338b76 0x271e2ef89c68af3) (w 0x27ca496c5c91259 0x173c50d49f38052 0x29760f98a5c9437 0x219a430c5db10c1)) (q (w 0x170434f48678a0a 0x26862dd89a08d3f 0xdc229ac1950a69 0x17643c5437188e6) (w 0x26462ee89908f17 0x13be277859d09e5 0x1f5a279c209151d 0xf0c4d4459d8bae)))) (q (q (q (w 0x14ce21e85328faf 0x14d24d0c43d1341 0xe341b845358b72 0x140c286874486e3) (w 0x4cc2e084c29353 0x1aaa547c4fb095e 0x142c35688131286 0x2b2e2db82189287)) (q (w 0x32566c6390fd9 0xba42704acf80ba 0x15de2bb869695a3 0x35434bc0d30019) (w 0xffc1be87c095a7 0x3244dc47c18802 0x4e24dcc3e10193 0x30c4f44ad5832a))) (q (q (w 0x34c05e80e093d3 0x173c4148a8695af 0x49c0734829818e 0x208c0ae8a7895b3) (w 0x38c15088c302f6 0x242e780e7142e 0x88c13485a100ce 0x16b43b680c7027e)) (q (w 0x47c24b4a7991fa 0xe6621d839915b7 0x1cea56ec1d302f5 0x1c2256fc46b08ca) (w 0x175437f4ae18ba2 0x2b9656f849295c7 0x1eda573c15b02f5 0x13cc3eb47f98ff2)))))) (q (q (q (q (q (w 0x29e4524800c95d3 0xa840bb80e69493 0x292403787d695d7 0x31c57581410302) (w 0x26fe18589be9493 0x1743cf8ae70321 0x99c1308209001a 0x31c2e782230452)) (q (w 0x5744df4ae794f2 0x34c4cf833b0322 0x98400683c30fae 0x50453c85cf04d2) (w 0x39c09181750276 0x2b9c0b980e3008e 0x22b44724175818e 0x11c0ba82271432))) (q (q (w 0x31c2e7817301c6 0x274c39c417595ce 0x2aa44e98734937f 0x1f6c27b8735937e) (w 0x1dd4211812b0e02 0x3544f881130282 0x16b4006805d01c6 0x2b9c53c82270412)) (q (w 0x2b923edc5cf018e 0x14f406a87db12e2 0x27c402e811301c6 0x28f43ba800d0846) (w 0x173c11385ad0412 0x5043808a79018e 0x2b7a3edcae70276 0x16942cf84590c62)))) (q (q (q (w 0xfbc21d8738937f 0x108c3ba83b3137e 0x1c0406a8ae30e6a 0x13dc0a082690256) (w 0x39c152829b0226 0x29240bc80e3019a 0x31c57381750fb6 0x108c0698734937f)) (q (w 0x44c4df8909001a 0x13dc0bc80e701c6 0x5d43ed82691492 0x1c04573812b0282) (w 0x129a0bac0c714f2 0x15fc506417994a2 0x66435147358b0a 0xff23edc56b0ae2))) (q (q (w 0xff24dfc0470096 0x1eaa506c03d0082 0x130c26083490a5a 0x178417d886e8987) (w 0x17ac236862090df 0x294634282f29493 0x29e61d583a50679 0x2b8e441853b0c25)) (q (w 0x2b9624a83430925 0x1c12573c38b0f55 0x122a575c70309f6 0x14644c44aed8822) (w 0x2bbe06883ee9313 0x55a323c6470cad 0x189a32bc1890cce 0x1740724af188e6))))) (q (q (q (q (w 0x2bd6099821a95e7 0x2bde0c0801f02f9 0x1e0257cc1270959 0x26fe06a89bf141a) (w 0x18c4978075011d 0x18841b2856a811f 0x84c2624afb8a92 0x16dc15c850b07aa)) (q (w 0x11cc17183ea898b 0x63c137450b8ba2 0x2e441d418f8316 0x6d403b483b8882) (w 0x289e2e18a2695fb 0xf7a57fc2b70fdd 0x1e3a580c2cf018a 0x2b45624b038172))) (q (q (w 0x10cc1e94b058eb2 0x2c260998170960f 0x228a585c51b099d 0x89c50c8b0d8b5a) (w 0x2c3e2e780c713e2 0x2c46345868105e5 0x2c4e2db83b51009 0x2c56072809f01cd)) (q (w 0x20a258bc5310f55 0x31456c48298eda 0x27ae29489ea9633 0x294255dcabb02e9) (w 0x2a642664a518ca6 0x17744f24a99899e 0x2c7602a816e9637 0x1fa243dc04710f5)))) (q (q (q (w 0x2fc07147e9822e 0x2840064b1f81a6 0xefc50b40a18052 0x1e3a590c44d0b8e) (w 0x33c3294b238426 0x6842604b25866a 0x93433844c18336 0x194c3424b278482)) (q (w 0x191e32380569653 0x181214ac2730529 0x4ac10a4b2b8bca 0x2cbe02d80e4965b) (w 0x52a598c0450611 0x15343104b33804e 0xbbc465446788ce 0x9dc4ce48cb82aa))) (q (q (w 0xd8c39a83ea933b 0x9cc0f682908e6b 0x179c2038602966b 0x17a41248604966f) (w 0x2cee0cb87aa9673 0x2cf625782b910cd 0x15aa11bc201046d 0x2cfe29786030686)) (q (w 0x2d0613d82770cdd 0x2d0e2a1887d09ad 0xa4a06fc05b01bd 0x1faa082c10d020a) (w 0x160c271410d83da 0x150c5a2c3730fd7 0xd9e1b387aa968f 0x138a5a4c121092d))))))) (q (q (q (q (q (q (w 0x38a5a5c1bf038a 0x15dc2874b4d818a 0x1e0a287c1330572 0x163440345778572) (w 0x1714267458d944e 0x2d3e05d864c8f07 0x5ba5a8c36b0ae1 0x2d4e17980350076)) (q (w 0x2d561b783650ae1 0x2d5e14c82531681 0x29242c7854b127d 0x19cc335809b0bd6) (w 0x2d4c33f8685000e 0x2a8c5a8493f8072 0xe4329868516a6 0xed42ea875907d6))) (q (q (w 0x2ca65948aa296a3 0x15ca5acc6390fe1 0x103a4d0c9a10a5e 0x2a8c1f5440f846a) (w 0x16d421589a296b7 0x161c20782049347 0x5c40dc8158881f 0xec0b64b5d82da)) (q (w 0x9a431f892c96bf 0x2d862ea8a48925b 0x2d8e09c81870409 0x2d9630d85e30c41) (w 0x4e40b7818502b1 0x2d720c2cb5d15aa 0x17c42c74b678cd6 0x199432f81848be3)))) (q (q (q (w 0x1c225b4c0070ca2 0x5ba5b5c7070ef2 0x27d25b6c16d15aa 0xa5a5b7c0110622) (w 0x2d5e4c389a516ae 0x2dc6099824f0429 0x2d725b9c4df0c4d 0x19441024b7589be)) (q (w 0x1f6c3358b7496ef 0x8523edc16d066a 0x2c925bac24d026a 0xafc01c83d3068e) (w 0x2c962da83b507aa 0xdac1b18a710df1 0x16d41e9842d164a 0xed42ea83eb0eb2))) (q (q (w 0x18d44ee835a964b 0x3343808127125a 0x24fa1adc4b70eb2 0x16d42b8836b0a86) (w 0xed42ea83eb0eb2 0xcf231ac2b9057e 0x18d437b892d88fa 0xe241d686b903de)) (q (w 0x294c44084ad02f2 0x205c37a87c30c7e 0xa2c25b835b0dde 0xd1c2118b251132) (w 0x16d41da83d507a6 0x196c333818486b7 0x5c231ac64b0d16 0x33c4fa46f583da))))) (q (q (q (q (w 0x196c3358184927f 0x24fa258c4b10d1e 0x18d232dc039068e 0x26c258858f0812) (w 0xc4417484b196d2 0xd1c1da865b05c6 0x2d9c34746358072 0x1be232dc16d09ba)) (q (w 0x18d400880190dea 0x17541f587590b6a 0xb8c3f74635876a 0x18d41ea468f8576) (w 0xd6c1da85b507a6 0x198426e8b6c8c6b 0x26c204867d0b1e 0xd1c4fa88df0586))) (q (q (w 0x7bc1cf46f58072 0x192c34981710fb6 0x640b684df16c2 0xe41a385b50dea) (w 0xfac17682e90eb2 0x2d82349c3b50baa 0x26c204858f09b6 0x1a4c0088b6f11be)) (q (w 0xd1c2da82e905da 0xed42ea83eb0072 0x19840c244db8eb2 0xb0c33b867d0cc6) (w 0x7a429b856a8cc3 0x1a0c1798aa306d6 0x2d7433286690d3a 0x1986330801902e2)))) (q (q (q (w 0x198415d82e30961 0xd1c1da85d50b6a 0x33c5b744b18072 0xe41a384db0962) (w 0x1d641da85d507d6 0x136e5b586e48963 0x18fc15946618846 0x12c4330466384d2)) (q (w 0xf4c1ea86351132 0xd6e1ad83b50b6a 0x12c617681530f55 0x256231ac2330b1d) (w 0xd6a330c36306d6 0xed42da83d3086a 0x185c3d482ac86b7 0x2614293899a8cfb))) (q (q (w 0x10fc3f7468387e6 0x5c2349c0b7085a 0x2dca34ec00f002a 0x6243338b5d04fa) (w 0x1a740b681db03ca 0x3e01c800f002a 0x26940b7808900ad 0x44413c827502b2)) (q (w 0xd8c1b682e305da 0x194432c86650d26 0x3e407d80f5000e 0xfac01c8099016e) (w 0x563ac83b50baa 0x15aa02bc35b0df2 0x1a4a07ac36306d6 0x89c2d3861b0cc2)))))) (q (q (q (q (q (w 0x108c05685c904d2 0x3e61da85d507d6 0x110407c8a3b0e81 0x33404c83eb0072) (w 0xed42ea875900ae 0x15e106835b015a 0x1be407cc11716ad 0x17541f580390ca2)) (q (w 0x198615b833481f7 0xf4400b809901f5 0xd6c3ac83b500ae 0x62207dc5b5041a) (w 0x22444b3825f038a 0x277a37ac8770f12 0x6223d4c701024e 0x49c33141dd83ba))) (q (q (w 0xd6c05687a88fb7 0x28ea43bc0fb041a 0x1d0249fc759019a 0x3ec43b893f0dea) (w 0xfac00b80390c9a 0x16d43ac809907a2 0xd6c05683b50baa 0x3e202bc057041a)) (q (w 0x26401c800f0ca2 0x15c1ad86e7130e 0x1d641da85d507d6 0x4b40cb8214801f) (w 0x3ee2f6895a81f3 0x1bd607c896f0311 0x18941b585eb0669 0x13045b748778c4e)))) (q (q (q (w 0x86c10a81710b16 0x21dc1408189025a 0xf541a380fb0dea 0x194c32685b507a6) (w 0xed42ea83eb0072 0x1bd63ac80cf0eb2 0x624333837316b9 0x161c10081970372)) (q (w 0x86c10a817102da 0xf5437a81310022 0xed41f580390b6a 0x1bd605c85d50eb2) (w 0xae45b4400f801e 0x1f0c5824877802e 0x3c145805706b6 0x15e09380dc801f))) (q (q (w 0x24fe18882e916b9 0x3a4a1c2b91285 0x2b143ac400f8dea 0x2d7421684b08deb) (w 0x6e407c81890cce 0x3e555800e81f3 0x77c0b781c30add 0x163c29b82010312)) (q (w 0xc3c34884090856 0x27d435282e90d1e 0x194c326865116de 0xed40988133025a) (w 0x12c45a8430f868e 0x6240ef842d02d6 0x199449f89f50982 0xf541a3864d000e))))) (q (q (q (q (w 0x17541f5803907a6 0x162c10a8759076a 0x10262da821b0402 0x440b680f902e1) (w 0xc3c10d82010812 0x16d41e983d5068e 0xed42ea83eb0072 0x1a2434840f98eb2)) (q (w 0x102617182e9061f 0xb8c20486890be1 0x1d6406780f88983 0x77c0c440f986b6) (w 0x79c0ee435b83d2 0x1c0402b86f883bb 0x6e4323816c80af 0x79e326818903ba))) (q (q (w 0x14de13a82790311 0x1ec0e0864702dd 0x90c07981890222 0x193429b8117051e) (w 0xba4188887680f7 0x17a4125860a8383 0x15be05c80f8851f 0x70400ac01507a1)) (q (w 0xa4a2f8c3b50b6a 0x1ec29b89a50486 0x1ee08b86510c9a 0x1ec305c1e51299) (w 0xfac01c8099022e 0x1ee3ac83b50baa 0x17c403d80170029 0xfac01c80f90132)))) (q (q (q (w 0x1d641da85d50b6a 0x1a4c1e840158ade 0x1ee1da82e30382 0x7065ae81ef0c8d) (w 0x108c37c844109b5 0x22408481008be3 0x13740b78647022a 0x1834528869b0b1e)) (q (w 0xcbc1988341040a 0x61c0cd819f033a 0x197c329813913ea 0x442044c0390ca2) (w 0x191c0e281c7022a 0x29443dc816f10ea 0x19340c4833301da 0x4261b1857281db))) (q (q (w 0x3b40cdc5ef0b1d 0x12f40848335081e 0x22409784bb057a 0xed401c86510ca6) (w 0x5c402780568113 0x62202bc0cd0112 0xcd44bd840f0336 0x1944326865314a2)) (q (w 0xaf425e80f50113 0xed40ca8ad50976 0x163a076c6510cbe 0x25d4323869b0cb6) (w 0x194c10281e703ba 0x15aa07ac6510c9a 0x197c3238b6d09be 0x21432d41098ca2))))))))) (q (q (q (q (q (q (q (q (w 0x8c411981110b1e 0x42408a8101045e 0xd2c52880f501d6 0xcbc19883410692) (w 0x19341ad408593ea 0x1c33281c081d7 0xbb4257808881eb 0xaf4075818701ea)) (q (w 0xf4402b80ed010a 0x264056807b0be2 0x17542da83eb0072 0x3c05b8759076a) (w 0x3e00a856f01f2 0xf4c1ea834713e9 0x15e33083d0802b 0x80c26086350431))) (q (q (w 0x1ee1da84090d1e 0x21637389830e2d 0x1ea007caab001d 0xbac347407b85d6) (w 0x3444f64089856e 0xadc044833507e2 0x11bc075c0b3076a 0x17d419e40ed88ea)) (q (w 0xfc401a8b5e81eb 0xd242b9403581a2 0x940d640f98682 0x3441f8402589aa) (w 0x80c46f865300f6 0xed410a82190262 0x83c2c7407b866a 0x151c0e1869102d6)))) (q (q (q (w 0x1a6435181df0ada 0x1a1c12382590ce2 0x11d447a807b066a 0x1d0a03dc347076a) (w 0x102c03d41018c7e 0x1ee1da83d307aa 0x42631d86390e21 0x40608481010e31)) (q (w 0x17542da80b900f5 0x14418c407b801e 0x4b412c82148223 0x3c23b807a822b) (w 0xd34101865280f7 0xf5434f821b057e 0xed423a813307a6 0x1ec09980350172))) (q (q (w 0x3c1da85d50b6a 0x2ec07688de80f7 0xbac02883168263 0xed4434807a830f) (w 0x2274188818480f7 0x194c04d818587e2 0x136c37c409b8586 0x45c0cec4770337)) (q (w 0x8d4118842301fe 0x26c0018013040a 0xcd432f86690cee 0x102c2ea86890c96) (w 0x16d41e983d5068e 0x2d8a001c475076a 0xd94088409b8cbe 0x19ec34482c306d2))))) (q (q (q (q (w 0x1400080350136 0xf5420583470006 0xed42ea85b507a6 0x272001c07b001e) (w 0x262a002c0e9019e 0x54c0f289a510d6 0x4c5ae816d02e2 0x1432980190022)) (q (w 0x1a2419a8669022e 0x102c0018475068e 0x16d41e983d5001e 0x19ec32f4003876a) (w 0xdc18c8b6d0586 0xda41b283f10062 0xdc1f840058002 0x197c175805116da))) (q (q (w 0x4002868911be 0xc211819c8003 0x102c1e983470002 0x3c03d85b507aa) (w 0x2d4a001c5d5076a 0x34456a83f105de 0x2dc3498035030e 0x19cc32f867f0162)) (q (w 0x10fc1e783b50d12 0x162ea840708ea 0x11bc23a80010fdd 0x197c33481848027) (w 0x23d400088df0132 0x11bc23a80170026 0x17540f680f90003 0x16d41da800507a2)))) (q (q (q (w 0x1b943d486f8800b 0x160568707000a 0x3a009c0b10d25 0x1194001807b000a) (w 0x49c1164003801e 0x1608087430e32 0xc609388710559 0x15ca04dc53b0295)) (q (w 0x1437b409d83da 0x59c232800e800b 0x3cc07b810e81d3 0x15440ef857281e7) (w 0x73c41140f78ad6 0x18f409380310562 0x18f4087c63301f3 0x193409c80348223))) (q (q (w 0x26844ba835b0cba 0x1ec2ea85b5076a 0x41a4828f02ce 0x59c007807b0baa) (w 0x11041e880b70162 0x43a000c5b5076a 0x4001410f90e2 0x59c001889902ce)) (q (w 0x247443c860c8003 0x6ec5a940038a52 0x232c06880f307e2 0x1eac340864d00fa) (w 0x163a03ec5d50d16 0x12f425c803516ee 0x1832079c40d166e 0xd409784bd00fa)))))) (q (q (q (q (q (w 0x17544b3868b0c9a 0x3c03d80f308ea 0x14cc05b80b102ce 0xed41e880011026) (w 0x1d9c2da85d512ce 0x161c30240358882 0x16d4220860c80fb 0x1b943d4870681e7)) (q (w 0x1ec00784650df2 0xf4c056803502ce 0x66a09cc3b50b6a 0x1ec01a81390846) (w 0x59c007847702ce 0x5b600983d48273 0x3441f881ed16a5 0x1a0405886531196))) (q (q (w 0x11d4237868b066a 0xf4c409800f0baa 0x4e41e882bd057e 0x42da83b502ce) (w 0x184c1d3853c830b 0x18e42f9877d0946 0xd438341878b92 0x12fc0c38818806b)) (q (w 0x23cc2ee8705095e 0x1ddc30982650a4e 0x16d438486390be6 0x108c14584b708b2) (w 0x401a87010b92 0x3c07481850272 0x59c03d86e502ce 0x60b3800f08ee)))) (q (q (q (w 0x442007c3a10679 0x1c9a01ac6db10e2 0xed4056884b1026 0x1ee3b380010dc6) (w 0x1b6c09388450069 0xd600085b5076a 0x2b4074c5b50005 0x18f4093810e8223)) (q (w 0x2b40888741021f 0xacc13382828223 0xa0c15641398562 0x7cc0fb8823030b) (w 0x4443b341398272 0x1b8443486ce8223 0x1f0a0cdc001076a 0x205a0cec46510ba))) (q (q (w 0x24743ff860d0426 0x16d4056884b0a52 0x6760ce8767096e 0x2b442588130e49) (w 0x6743a0812707a6 0x4440cd85b5076a 0x1ea088c46508b2 0x11940888743024e)) (q (w 0x27e4074871680f7 0x3a458986e681d3 0x7dc141407b80f6 0xd2074c2ad0566) (w 0x1b3a01ac45908ca 0xf4c01a81118172 0x42da83b50dc6 0xf4415a86a6806b))))) (q (q (q (q (w 0x173451288ab047e 0x119439e87410282 0x2b408785b5076a 0x2e43e1410f88b2) (w 0x3a431e87008337 0x3ac470860d047e 0x17542da83b507a2 0x2ee23784750176)) (q (w 0x212c39280eb07a1 0xed423a846f0176 0x66c37285d50b6a 0x2b403d810f08ca) (w 0xfa456f40bb806a 0x22ac11f86a681d7 0x43e0a085cd144a 0x1c9c08780ed0ded))) (q (q (w 0x11943a181271096 0x1d3c3a483d1056a 0x16d41da80ad0176 0x1d9c01a807b0baa) (w 0x43c05c86e6806b 0x2b41da83d1056a 0x436987170e26 0x1d9c03d80350b6a)) (q (w 0x1ed4103879e806b 0x17241348223044e 0x2ee131879e80f7 0x22042558447001d) (w 0x49c40986d514a6 0x3e00083b50db6 0x98c141879f0561 0x3b631d80e904d6)))) (q (q (q (w 0x2b403d819b8336 0x1574274817a833b 0x62c0fb813b0fb2 0xcec494853d0c5a) (w 0xd6409380db08a6 0x1de403d897101d2 0x18ec2f985c904d2 0x3c0ce83d281d3)) (q (w 0x18ec2da83b508ca 0x442007c459006a 0x18cc1e980ad01f2 0x1b7436d8a330506) (w 0x18ec00085b5076a 0x28cc3cf87b281f3 0x18ec13480e9157a 0x3a40cd83d281d3))) (q (q (w 0xf2c007846501f2 0xd422c85b5076a 0x2b405c8004801f 0x2af42fb8ab4800b) (w 0x7cc33a879f0352 0x3e62e482690cc6 0x3c075800507a5 0x1601a85b5076a)) (q (w 0x3e2d0820711e5 0x1e72002c0050df1 0x285433740358b22 0x6ec14940eb92ca) (w 0x1832075c0eb0532 0x446372870704a2 0x43e383810f0e05 0x43a0cdc587042d))))))) (q (q (q (q (q (q (w 0x2b400086d10006 0xed41e882b50ece 0x2982087c7070b6a 0x146c382419d8a36) (w 0xda41b784d109c2 0x4ac25e81310e06 0x268c2c38583042e 0x44412885270c0e)) (q (w 0xf4c00086d10dca 0x1408783d1056a 0x4c62da83b50baa 0xf4409883490221) (w 0x16d41da8005021e 0x4368410f8e0e 0x127c06688da8223 0x1bc425818701c6))) (q (q (w 0xed438087091032 0x2b4098c2b50baa 0x444232810f08b2 0xed41e88767096e) (w 0x3c11441878b6a 0x27e40d6c1410b92 0x1b4438087030c72 0x61c14580010e12)) (q (w 0x43c002845908ca 0x43e05c86e4800b 0xed42da800507a6 0x61e0ec8946800b) (w 0x6720e0c4650e01 0x4e20e1c5cd0282 0x110400241c78c7a 0xcf40e58a6483bb)))) (q (q (q (w 0x298c0ad835302f6 0x1d8c00684a303cb 0x2f406180db043e 0x4c409587c883cf) (w 0x16d40d682290e06 0x1c1400780010da2 0x1ddc13288f30bba 0x116400284230b92)) (q (w 0x1740f2400f8c72 0x79c00680ef0952 0x3c05e80c3043e 0x9943fa88f30b3e) (w 0x172431c87770c26 0x1b443838b6b0be6 0x1421184590002 0x1b940ee81c108ca))) (q (q (w 0x65413c87aa801f 0x85414c82930402 0x45c12780b9144e 0x6b609386f88263) (w 0x11d409841c18382 0x3c20381c10263 0x1c1a0e0c005087e 0x1b440eec6f901da)) (q (w 0x70400284410002 0x14203843f0262 0x18b2002c709001e 0x44c070400f86fe) (w 0x4c63b380ad0926 0x1fc441983830911 0x1d6406681308383 0x7960028131886a))))) (q (q (q (q (w 0x1be43728127038d 0x71e0f281110e02 0x2dc328811701d5 0xed41e982570132) (w 0x17541f580390b6a 0x3ae2208759076a 0x1c14455851b09a5 0x20642e482e90282)) (q (w 0x79e15a87070df6 0x16d41da83d107d6 0x27e40668a2d0baa 0x71c07587590222) (w 0x5b2102c6e5000a 0x3441f582e303ce 0x16d41da8a2d0df6 0x1d6406681110baa))) (q (q (w 0x140e380eb040a 0x5ec0e6804c81a3 0x1fd4006805d02b6 0x1c1c2e48777043e) (w 0x33406880bd0186 0x17541da81110eb2 0x3ac10287010846 0x13600281e5038e)) (q (w 0xed4171808902d9 0x1b92068c42d0b6a 0xec4192404d809a 0x5b629b829281d7) (w 0x1320e3c1e50e01 0x79644c81cd8172 0x436881ad03b9 0x22a0eec1c703ca)))) (q (q (q (w 0xd8c1b6866f03c2 0x19643458b7500b2 0x1c328864d002a 0x34410082150032) (w 0x33c513824f085a 0xf4c1a380390d6e 0x1e2da83b507aa 0x193400a8b7502d9)) (q (w 0x80c10a80890032 0x44c513824f085a 0xed41ea83d30072 0xeb419240158b6a) (w 0x34400386d500da 0xb8400080cf022e 0xf5415a83d30072 0x17541f581cd0b6a))) (q (q (w 0x7740028759076a 0x1bea003c04d038e 0x10b410180891522 0x33400a8007144e) (w 0x143ac85d507d6 0xed40e683d507a6 0x1c242da804d03ba 0x1e262866c800b)) (q (w 0x1ad200ac5470ae1 0x118c555401983e2 0x16623b8004809b 0x15a044c63f01f1) (w 0x60a009c0130ca6 0x50455e851f0f3e 0x2dc058801280af 0x49c09887008027)))))) (q (q (q (q (q (w 0x16437a808b80b2 0x334579800c8163 0x1740bd40f98eb2 0x30c07c413182b6) (w 0x44404580b1017a 0x22e37286f900b2 0x188a058c2bb15fd 0x212c37d40f98a96)) (q (w 0x22dc2f5801282db 0x142c3ac83eb0072 0x142ea85b5076a 0x342009c08b00b2) (w 0x1d9c068c039019e 0x17541da83eb0026 0x1bea009c0590eb2 0x4c0668111145a))) (q (q (w 0x2c42088c0590eb2 0x17ac313836b0fa6 0xfac01c88b704fa 0x143ac85d5076a) (w 0x2b43b383d5068e 0xed402c80130222 0x15b2009c5b50116 0xed4476408b8a96)) (q (w 0xfaa088c0130b6a 0x17541da875901a2 0x199c34540d180b2 0x12bc2168b4b02ae) (w 0x1c0c17687d3168e 0xca428e851f0e0a 0x1d641f582e10072 0x1400085d5076a)))) (q (q (q (w 0x4441a382b500b2 0x2c4c06886fb00de 0x600086d10026 0x20b2002c3430625) (w 0x11945204013827a 0x346416819080b3 0x342088c1270111 0x7243fa8a97114e)) (q (w 0x147c068c17f0306 0x2b3a09ec14100de 0x123425141c780ce 0x184c19b833906a6) (w 0x2a5427541cd9106 0x3460a080d083bb 0xb6a045c96d0115 0xa626984cf0052))) (q (q (w 0xea419b82df064d 0xbfc27781cf152a 0x73e030815f0faa 0x89c11182070f35) (w 0x7962dd8b0683c3 0xf420f3c52f162d 0x177456642038b76 0x104422942058aa6)) (q (w 0xcf2109c359041f 0x113c19e421785f2 0xba42ce421b888e 0x8b62a98306843f) (w 0x1eaa118c1c902c9 0x1242119c43d0856 0xbb43f7423596b6 0x147c454425985de))))) (q (q (q (q (w 0xa3e13e87d284cb 0x6a215dc5d90ea1 0x28cc14142bd8396 0x2072161c631057f) (w 0xe0c3f842db80aa 0x962171c5f30c5e 0x1aca12cc7fb1492 0x1f2c34f42eb822a)) (q (w 0x176c56842ff842a 0xc9e0e9855c8623 0x134a0a5c1ab0295 0x26e2e284cd0136) (w 0xf4c11a89ed0d09 0x8d62da85d5076a 0xabc2c8859503b9 0x9cc2f181130c2e))) (q (q (w 0xd8c5788621092a 0x1094588836106d6 0xe411a84230862 0x118c3fd875905c2) (w 0x77630f85d5076a 0x1b5211ac513113d 0x144c368432f8a26 0x134a199c0010663)) (q (w 0x1ec41a0c2b5165a 0x77627b81dc8687 0x2465488b150121 0x8341f483cb02da) (w 0x49c380416d80de 0xccc0ee86fb02da 0x1e7c0c0416d8002 0x77403786fa83bb)))) (q (q (q (w 0x5b413582631036 0x5b600084f70666 0x1b7a1a5c8070e7d 0x49c1a5434d8a26) (w 0x5b60b687048697 0xcf21adc5130dc5 0xafc3f882e30822 0x17743b9879306b2)) (q (w 0xd8e11a85c506b6 0x235c1b4c5551635 0xd8c11a835b057e 0xdae282873c86c7) (w 0x240407681271086 0x1fc420881c086db 0x17142ee82bf0ee6 0x246048884a8383))) (q (q (w 0xe860378743024e 0x70607681270381 0x210c0e083a10e4d 0x8341f483cb06da) (w 0xe862aa84ec86db 0x1bc25987270bba 0x2bdc0be8181029e 0x98c46b879f1036)) (q (w 0x13dc1b1836d04d6 0xd2c076436d841a 0xdb43a685130dbe 0x5b600083b502da) (w 0x2421a5c4351439 0x1ba4037834b0f86 0x5f2048c3e90796 0x504009879f1036)))))))) (q (q (q (q (q (q (q (w 0xdaa0bec4b3157a 0x2440be8111009a 0x4199816d09ee 0x444026873e8123) (w 0x24437985130dbe 0xd32026c16d0002 0x70447f409186c6 0x84c3c941c18dee)) (q (w 0x5f4480877901d2 0xf2c0e085c90222 0x1d12074c4f707d2 0x1c8c379813d0a0a) (w 0x1ba403781808223 0x98c134879f1036 0x24408880e904d6 0x427b816d009a))) (q (q (w 0x2ca2026c0010a22 0x124404c80b70072 0xed41e987fb0eb2 0x1b6c21a84630b6a) (w 0x18ec1ad863f0a26 0x1c02048c04d0002 0x1bba04cc63f1086 0x26631f80990696)) (q (w 0x89c0e780bd0019 0x2de48284f71232 0x2dc103881b03b9 0x5f4482806f0fb2) (w 0x18ec1e580990b92 0x427b8091009a 0x15c42186f28133 0x141439f806f0e8a)))) (q (q (q (w 0x210c37440b78e46 0x206c0c0806f0e3e 0x9ac151826304d2 0x13dc04880b70132) (w 0x1444026863f0002 0x13fc000404d8002 0xda2026c04d0123 0x26646b826b0506)) (q (w 0xbaa05bc58306e5 0x13437c40e9836e 0x64440d83a0809b 0xb243fe41118bba) (w 0x5b627e897c827b 0x2a620bec55d1065 0x1a8a0e0c6130b46 0xd4c44141cf868a))) (q (q (w 0x5f6171817c83bb 0x184a109c23904dd 0xd7457e41dd83ba 0xbae2f0898884c7) (w 0x200a1a5c5d10f11 0x16f4424435d8b62 0xda62eb846686c7 0x273a1b6c5b91109)) (q (w 0x16ec54d43a18b7a 0xf3e2e789b88753 0x20ea1eac5c31029 0x18f401844078b7a) (w 0x10262eb8b468063 0x1cd2205c5b10c0d 0x16cc001440d86ca 0x103e2ec89fa8007))))) (q (q (q (q (w 0x101a047c123011d 0x1764206440784ba 0xe2828002881b 0x1fba215c2b910e5) (w 0x11dc147443f80a6 0x17d422381cc851f 0x119e02f832a839b 0x1e4a237c1a10ad9)) (q (w 0x225c313447592a2 0x5f411c82868913 0x78c338449f831e 0x1fd40f044a983d6) (w 0x1b7427d86de83c3 0x144419744b99352 0x12ee2f188b6865f 0xd0a25fc27d0c4d))) (q (q (w 0x427b80b9049e 0x11dc24483ea8687 0x108c02c448984fa 0x7862e481e080b3) (w 0x17243fa894b0321 0x168c2ca86168983 0x136e4818000898b 0x136c25985c50685)) (q (w 0x43aa86e5009a 0x13cc0e380d0809b 0x136c199800109ee 0x13fc391404d809a) (w 0xbfe09982fe838f 0x184a0acc03302b1 0x114419e43438bea 0x2643b944db8892)))) (q (q (q (w 0x20d401383de89bb 0x7d40d444df85b2 0x21943b241a9855e 0x235a157c5c70be6) (w 0x2d92074c23f01d2 0x269a274c5270ac2 0x143434f41db83b6 0x14e416984d489e7)) (q (w 0xaf415944fd8b8e 0x50c41a42bd855a 0x94c337450b8966 0xeec49a45338486) (w 0x80410c453788da 0x15be2e08af48aa3 0xb122e0c2d30679 0x71442945eb8cee))) (q (q (w 0x17c611d826e8bdf 0x11b623683bb07dd 0x1eaa302c1130f45 0xe2404e46278872) (w 0x18ce30984ad0a4e 0x18d60f681f10d6d 0x193608981250d6a 0x116452984770e31)) (q (w 0x2c7232dc3ef0cb3 0x7b43f4465d83de 0x198647887088cbf 0x3a4331c63f0579) (w 0x39402e86d10df2 0x340d6802f0b6e 0x2b4330844d0b8e 0x382074c0c5017e)))))) (q (q (q (q (q (w 0x1b9433080e9035a 0xd3c1bc833c81d3 0x8fc33186f8835b 0x19642db85810432) (w 0x11342e380ad01b2 0xecc32d4581819a 0x17543308581146a 0x1b9407480cd089a)) (q (w 0x12ec30b40e98e02 0x12ee08988eb047e 0x4cc2c0c8591221 0x198605689128cb7) (w 0x199e2e382ff0d5a 0x4cc35688510429 0x19ee16e8a828cef 0x235a342c04d0df9))) (q (q (w 0x1a1e15882b303a2 0x1a3e2cf85a11051 0x171c22483c107b9 0x1a4e05682fe8d23) (w 0xa22330c6610d55 0x1be2144c18b031a 0xe743634699849e 0x62c0c682868d37)) (q (w 0x220c1ab83de8d4b 0x1a9e2f985c70eca 0xf72355c2b50d55 0x2ccc1f246cf8b4a) (w 0x31c11346ef89aa 0x1a0e48986828deb 0xb7239ac5a50ee9 0x31c24d85ad11fa)))) (q (q (q (w 0x19ea16ec44d0eea 0x19ee22685c7142e 0x7743a8c1270ebd 0x1d6622685c70be6) (w 0x1d7e22680c70d4d 0x14e4226892d14a5 0x1dd42f84767950a 0x11343bb83c114c6)) (q (w 0x299c19e45f18b8e 0x171c09384ad039a 0x49c0bc477d889a 0x84a3cec44d0f37) (w 0xde453287610eea 0x13d23d1c4830946 0xc0e2ab81610606 0x5ea0e3c511038d))) (q (q (w 0x53c24f815f03fe 0x167c0068125031e 0x12b406280bf01b6 0xabc3bb86a7121e) (w 0x11342e385f303ba 0x1e6c3be40db8ebe 0x169433d449f889a 0x11342e381dd14ce)) (q (w 0x17d426486908aaf 0x63c0be44c98b8e 0x171c3bb82af0426 0x120c102418f889a) (w 0xe4421c8496840b 0x10e629982988427 0x1d9411f85270b01 0x17cc09985c70c2e))))) (q (q (q (q (w 0x5b40b489968b03 0x17544c741698b66 0x10e64d2843882db 0x6a33dc423108d) (w 0x1c0a049c0930362 0x8fc32d87490b02 0xf72353c527046a 0xa0c4f2877d8b3e)) (q (w 0x1ea637b85c70dce 0x1ea42a081690ad9 0x1b9c37b84dd0de6 0x171c36886a70de2) (w 0xd5c293890b046a 0x1c0a353c1b30a7a 0x1ea611a823f0cb6 0x284c0b8815902d5))) (q (q (w 0x3ec338812f03d2 0x1a2419a8669025f 0x1b9c46b81b7127a 0x5b436887a90de2) (w 0xcfc293890b092a 0x118c11a81b30a7a 0x56608c85d50d4e 0x1d2437186670ded)) (q (w 0x13ac0b083068367 0x5864aa852509da 0xcf41b988d70dbe 0x1ea2183c3e90da6) (w 0xcfe23184950ac2 0x19a611f86670e05 0xcf447b816111ad 0x150418386690dce)))) (q (q (q (w 0x17d40d984630c42 0x166c2d185a50bc6 0xfa40ac87650c26 0x8d411f85d50b8e) (w 0x58606383de82b3 0x17cc3b2888306ae 0x5a2183c5c70e32 0x4ba0b4c8c70a86)) (q (w 0x24f424a89330cd6 0x118c0db85b30baa 0x13042938119025f 0x9b436983070e26) (w 0x4ba335c23504d2 0x46423184950ac2 0x184c2f1812f8c42 0x130418384630cd6))) (q (q (w 0x9a413687130da6 0x8d42ea85c702b2 0x1fc091801a82b3 0x1adc1c48307925e) (w 0x19ae19b8811092a 0xdd41d1852509d5 0x13ae497807f0036 0x19ac089811f0d6e)) (q (w 0xdcc13588d70dbe 0x19ae23183370da6 0x9ac46b83070d71 0x12543738389073a) (w 0x1504335890b067e 0x6cc23185d50c42 0x17dc2f9823f0b4a 0x220c2cd85a30bc6))))))) (q (q (q (q (q (q (w 0xc1e11a85c7066e 0x235c08f84eb0d71 0x19a437388f704d6 0x150433583070226) (w 0x17540d984630c42 0x168c2cd8235047e 0x17cc2fb85e30b4a 0x6ce2e383371106)) (q (w 0x1c642608463025d 0x9a413687130da6 0x220c2f185f30366 0x17542e38159066e) (w 0x1164423412f846a 0x6ce2118a1c82b3 0x6cc3b9412f825e 0x48c0d443078b8e))) (q (q (w 0x6a408d86b68353 0x178c31282730b8e 0x1b8c2ea85c70c2e 0x19ec1f483071082) (w 0xfa436983071082 0x171c33082fe860f 0xcfc37a86f6867f 0x1d2429385a50b4e)) (q (w 0x171c3b983f30c2e 0x130611a83070366 0x1c642f981b30c2d 0x1b1a0d9c5c70982) (w 0x130623188110352 0xcfc40881a90d71 0x16941f985270982 0x175411a862504e6)))) (q (q (q (w 0x171c30b85e308c6 0x1304089867c8983 0x1bd42e384630baa 0xc1c2e386170b4e) (w 0xab2260c12f0366 0xe5420744eb8226 0x178c30a853d0326 0x118c31287cd0eba)) (q (w 0x103c13984ea881f 0x118c2ea84930922 0x171c260842308a2 0x1a0a207c12f0366) (w 0x169419f86e7018e 0x171c1f986170a4e 0x103c33d87130b66 0x4bc18381b308c6))) (q (q (w 0x22f4192412f846a 0x6ce4aa806d0766 0x8fc14c81ed0da1 0xc1e097811d025e) (w 0x1662f980590c2d 0x71421486890a65 0xe3c1f985270ada 0x124c24a8ae50846)) (q (w 0xcfe0f682970532 0xcfa207c1c50ad9 0x474368823508ca 0x20ca097c12f060e) (w 0x1bec14182cd0efa 0x171c2b685410df2 0x1d9429382af13ce 0x2c044ec43078a26))))) (q (q (q (q (w 0x1be435d86fb0246 0x7643b28539055e 0xe741c489e7060e 0x1b442328709092a) (w 0xc1e08c8ac1025e 0xb3419fc6cf0c2d 0x279c24987270846 0x191a260c5c708ca)) (q (w 0x5ac05a80af0066 0x4b40f4811502e2 0x5b4572893d0f56 0x279c28980fb092a) (w 0xce23185d51022 0x1b4437288d7036e 0x178c4c6416d84d2 0xc1c08c816c89d7))) (q (q (w 0xc9410b800c82db 0x297c0d98b010d22 0x1c2c036c2cd00da 0x108c1c481b38d7a) (w 0x279c24984951022 0x5b408c84630baa 0x278a0b6c12f060e 0x161415d45f78766)) (q (w 0x108c19f42bb86e6 0x1b5416685c70926 0x1bd219fc46313ce 0x6a435f4647961a) (w 0x171c30b85a51422 0x185c2f1862504e6 0x279c24988110846 0x118c09785d50b8e)))) (q (q (q (w 0x15ca0d4c16d060e 0xc0c19e462583de 0x6a608c81a88cc3 0x1c542a085191441) (w 0x17d41b98621067a 0x131429c859b0bc6 0x1c2c21183f30c2e 0x118c08c89e70926)) (q (w 0x5b40d485c70baa 0xc920b6c12f060e 0xe2403641a9842e 0x124c24a86d50846) (w 0x1194183c5d513ce 0x5b409782990c6a 0x8fc0b68939047e 0x19a60a88408898b))) (q (q (w 0x13160b6811d0989 0x1662e380590dc5 0x108c2b68ab70925 0x17cc3c986170a4e) (w 0x171c14b82730982 0x4bc02c811d03da 0x136a02cc4c502da 0xd3430b84b31446)) (q (w 0xd6c27f832f0be6 0x4bc2e3805909ee 0x48419f4059898a 0x5b42628059021a) (w 0x231a02cc701025e 0x1bba097c37309d6 0x168c2d28523059a 0x231c29386130382)))))) (q (q (q (q (q (w 0x194a0b6c5c709b2 0x5ac05780b502aa 0xcd4351812d022a 0x231c5b08571068a) (w 0x4bc23980af8a86 0x16944c6412d8bfe 0x5562e386670cb6 0x5ae0f681170d69)) (q (w 0x12bc0a98b610985 0x2d416041c18a86 0x2d609986ad042a 0xb063728269161d) (w 0x1ae437a85ad0ee9 0x171c1608123054a 0x3f427484f28583 0x19e416080b5047e))) (q (q (w 0x171c02687090d16 0x18ec21182350baa 0x279c1c7839d0e06 0x2b94368848f00b2) (w 0x1be424a84930852 0x1dc205ac4650232 0x1eaa07ec54505da 0xa5c2f9861b0bde)) (q (w 0x190c11f82530486 0x10a449c81ed071e 0x2b9424984950846 0x123c02c85c70242) (w 0x1b4428680b50516 0xb06464856c816b 0x2d638184650169 0x2d440883070d6d)))) (q (q (q (w 0x1b4c1f4863b1082 0x26a183c48f00b2 0x26e1668a5b1602 0x1b6393806d0d99) (w 0x231c34e81a101fd 0x96433781e900e6 0x16142f680cf0216 0x1f4c1b9878b02a6)) (q (w 0x1a242ea85430812 0x124c2148495071e 0x1614427803280e7 0xe458840338baa) (w 0x1ba201cc3eb07de 0x286a019c9e70066 0x48c13480c701be 0x33450886bf0066))) (q (q (w 0x18842b28b5307da 0x1cc01c85850766 0x18ec03686730cfe 0x279c1ce838f0366) (w 0x125421184290712 0x11942ea85c70926 0x123c02c80b5060e 0xcc2328ae48067)) (q (w 0x1334307809a8067 0xcbc1a682cd0966 0x140c01cc4f70b8e 0x123c02c83070066) (w 0x148a019c119016a 0x4ac26a84d10966 0x15cc0b882b50a4e 0xc340f780550636))))) (q (q (q (q (w 0xecc4af831680db 0xe2039c8e705d2 0xe6247805909fe 0x16622d84290925) (w 0x90c33886a3081d 0x24cc1c7829704a6 0x2b9424a81ed1272 0x1b5423280590bfe)) (q (w 0xcc05a84b7154a 0x33e0d383248137 0x28441d983eb05c2 0x125421183891602) (w 0x297c16685d50926 0x2d42e3809b08ca 0x2d2019c033023a 0x235a019c0330072))) (q (q (w 0x25415982b103aa 0xe60fd806b0246 0x3204dc8110d75 0x2c0458a80e50086) (w 0x1ac09180950df6 0x108c4f3809b03f6 0x46424a84930712 0x2fc00640438066)) (q (w 0xe3c0f587aa812b 0x1ad414981bb04ea 0x17dc071409b849e 0x171c37d806f07c2) (w 0x124c21189e70baa 0x16404d821d0066 0x10c24a86f915ca 0xcb2019c119009a)))) (q (q (q (w 0x10e166806f0a3e 0xc6418980110589 0xce232803280b3 0x34204dc5a90279) (w 0x144437d40b58a3e 0xd4c1a784cc81bf 0x1c5427d871281ff 0xcf404d89548367)) (q (w 0x10c348832906ea 0x26e16685c700de 0x7a627b8aeb038e 0x1c4a121c4ff0e29) (w 0x11dc4eb42598a0a 0x11dc15d42c5916e 0xc5e0198700860f 0x1b743ac821f0dc5))) (q (q (w 0x116415d431b8c7e 0x1e6c3b384a70dc6 0xc6c31f844d024e 0xc5c36f86d50da6) (w 0xcfe3ac849e8637 0x160438c435b87d2 0xd6c38986e7043e 0x1c2a1f6c90b089a)) (q (w 0xcbc1f483ed067e 0xfb419f871487db 0xc6e18d831707d2 0x239c15a83b31505) (w 0x129c1c484590626 0xba42268127095a 0x7db 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,815232904803950684),(2,3837341644433029382212),(3,2535568626940742380267085696106549),(7,77380661420849020725223623),(9,9335097462319832473769),(10,468430991464464431),(12,35737684934673),(13,62871669684270893737582734),(17,66800826099900788803485832),(18,604186074244249544311061151885),(20,604184865318429938479321612437),(24,9408852893623519715476),(25,139102515896407),(26,135802303979668),(28,9445872490807177846929),(31,9076843046387410083975),(33,1031441426616492201),(38,16979255381),(43,8449514115399096279176),(44,802216581217963559589350285382),(50,923348437818286213),(54,604183956373012938784044818449),(57,4949452701287430431932864573022216),(61,9408978994412616229012),(62,563013732343971891),(66,475422778704764485921533329460),(68,9335065917328211648672),(69,4686022498755199959087),(71,7121280977100065587333),(72,6912925781),(73,62871669742819887916654734),(74,117107988676740),(76,1148557008704118973),(77,9335097462318960287913),(78,486445939729899561),(80,108312298430598),(85,118209647952019),(87,21104009709399053990435351215378661417),(88,27203967239142594794635270),(90,9335083936124767641736),(91,69825901387870),(93,1139516821281841321),(96,9002970490152766840979),(100,117110136283270),(103,7674750867053080625284),(104,9335097462316812542088),(109,633902378470194579079666598057),(111,1638505),(116,9372085517260245696599),(117,554659404806737431020709216392),(118,1148557006153785504),(121,68726725189692),(122,139105066926284),(123,906210193905181372408134221865),(124,572024230804701231),(125,69826907979835),(126,4353900032388328251471),(127,9003056068993060839629),(128,1157564200911634496),(130,52231164887063),(132,1157565308946088000),(134,69825498456105),(135,12080291861),(136,77077581330138582339649705),(138,29140078370836),(141,6510329873),(150,2854839791713160067862540215337352118166487081),(151,633901773675207295757835812912),(152,792729753027379335),(156,9445881489759290073248),(158,76473561146694288360972489),(165,851279296895164548),(170,42540427859505028671113939533940826153),(172,14966071388),(176,120960574849205),(177,74357498236005667501834374),(180,572016533216993321),(181,4362510377),(182,348491185207624241786435772370330573398064),(186,1008923427472842921),(188,1153045214430617760),(190,77380661434359820144066734),(194,9445881489759759859872),(195,131403518640208),(196,217707194990636),(199,5192928284428498097131878931234996),(205,554006529867948068),(206,9003051565391419875492),(209,1026918033095172228),(211,110510717608068),(212,65894131933376791251583111),(214,131406270963909),(217,1035953271506542656),(224,172882718311401265676004948255727316951076),(225,1040457421158785193),(227,15436677225),(230,633902076238811734666483818710),(231,37480722248671019294900268),(237,571992889958408224),(238,77380587633871626778149073),(240,1139510223205376148),(242,563003285440184340),(243,4612176960270029504558),(244,1139537163857502313),(257,563000536661114948),(258,1148557008704381135),(263,1008928926910283980),(265,53331481927712),(266,32988905898004),(267,981896882443313287),(269,139103322218702),(270,9999908916),(271,572013784303591497),(273,103366241058964),(278,77077839584549018143350918),(280,126455716831366),(281,37782363340203724858834988),(282,15302197353),(283,4501284810151336255514),(289,126456722956352),(300,125357211328576),(305,15905980557),(306,9408879935013365555335),(321,140200686117036),(324,17047216301),(327,69825901289537),(330,860223266982592544),(343,9445881522747256512685),(349,572013783833829449),(350,77380587606836832525320352),(351,1148557008569901247),(352,631424986976067842365201383472),(353,633902378470293669817414828225),(354,572013783363952705),(357,1040453574142902404),(365,436889300727308305),(366,626466576952114665015452541097),(369,9445881522749001294014),(373,1071983720276877513),(376,12027664488512367419431),(379,8560329696078257004680),(383,633901772789241148365995319316),(385,9076838540037728886919),(387,69825901289545),(391,3763586205431351590988),(392,4058752127208774099017),(395,139103255044183),(397,42540427884268366507745839193166372928),(403,131407076245671),(407,13423149161),(408,1376361),(409,11275001941),(410,224306412503116),(415,77380587534781988675952833),(416,604184865318429859854844076052),(417,9445872510601273245915),(421,69827377872990),(422,126455112343654),(429,77380587534781988608680023),(430,69827377856604),(433,68727664451629),(435,33551012273072582468943916),(436,572024229798355023),(437,125359358812256),(438,563007134804508708),(440,69824827482185),(441,69827176489054),(460,68725986893841),(464,563017030878896181),(468,563003285440069692),(487,990909030104211590),(490,414377898519330836),(495,120960574849172),(499,9445872501804441968788),(502,5192923324204642566499796232364105),(505,1153060608667254972),(510,122060220711062),(513,1013428127551529110),(515,8389304373),(517,68727664771132),(518,69824827498575),(533,454910297112125460),(540,14905261977422021337120),(543,222852783929084819268595425286),(555,633901470742785174533928779980),(558,1824027674583752780),(563,1044949476249747591),(564,53331616145440),(566,572022029969711126),(567,495453137709432877),(570,77380661434362020106969276),(580,4990047236500343923826758267846721),(588,76473782561664169179316385),(589,1139534415078654100),(596,224854490431537),(600,2089311044680134223620899460161575),(604,126459139391593),(605,633901773675207314451144040513),(607,69826371108929),(609,2353017036080758040749745209983012),(612,77380587557302186238763221),(616,1062977070777794724),(619,69827176489022),(621,139103053717710),(622,9408979022453518598337),(623,8560320698775479427205),(631,1071984270166769830),(638,9335083949870810767524),(640,531481387455864905),(645,8560329707623531487365),(647,3726625148993387438100),(665,222105711386670),(666,563007134804353069),(667,572007736318550042),(671,138554371571901),(680,522450546083667988),(683,77380587534781988608811208),(695,454892702778335252),(699,35062686146501874832449572),(700,68725651431484),(701,139104663273524),(704,42540468506030397766196606320041697321),(710,53332018733109),(718,69825901404230),(736,1031444175731146949),(757,14315123807345938309124),(760,77078356066364233898000556),(765,1148555906575147156),(766,74357940935341590908985522),(770,105014165512240),(773,35737148137504),(780,1148536116574019782),(782,463922444504735766),(786,486445939729702929),(787,29319882625419318772744236),(788,1040453574143418569),(793,42540427933790804225251427467995389993),(794,92368640942129),(803,1098995420221636789),(804,53332622876704),(805,213861052039244),(806,1013402285940154421),(807,68727664713781),(808,222652312633348),(810,4280131071041755308100),(811,2140029502325107515398),(812,76776124611461118440431680),(814,468414496172720145),(815,8523358249),(816,74357461319995124302078087),(817,76473561115164140952322208),(820,752170963739402334),(822,4612172464368527114300),(823,222105241501740),(824,224854020571180),(825,216060075294796),(826,1153060604975915181),(827,66498778860209895488528425),(828,3252549),(832,3252551),(834,16980279383),(835,9445872482559699771552),(836,222657145061452),(837,217709342736460),(838,218259904036963),(839,9113718510239037694120),(840,139102919499972),(841,633901772789443812001715757097),(843,118207634522244),(844,12885401653),(845,1026899886589354065),(847,3984965149811403989012),(848,9003042556542897651821),(849,37480722248671019093557292),(850,12886466733),(853,7268503610982702424105),(854,3837377668281373466665),(855,959377234770149510),(856,9335065928324669931654),(857,287220224957064504802296365062),(858,35737685065760),(890,1098995419684708530),(922,138003474981045),(936,1148541614803255489),(937,463924093772251215),(938,1884265),(939,572025880072405054),(941,4612208495363965493316),(943,77380661434349924204060853),(944,1153061708313116883),(945,12483518613),(946,9445881522748330311893),(947,77078356084381930942480577),(948,1148539965200285846),(949,572025879938170940),(950,959382182841196677),(951,9445872512251077689564),(952,4353927054535982620742),(954,120960574963893),(955,9408979022453115945148),(956,1148557007965921461),(957,9408852909568585900192),(959,60480052396080),(960,64987179143083960426365063),(961,9335115478367811158180),(962,73753182891143743537709225),(963,127008023060627),(964,572025880072536158),(966,968384434159108228),(967,50583239688212),(968,9003024534998502449353),(969,9445881522748867313852),(970,8302003219252859027591),(971,9408852905719019782279),(972,69827377872958),(973,1153045214430617793),(974,9445872500154369171649),(975,106115355779241),(976,990909029768831124),(977,5192928275965058052566551132348588),(978,1143996227424780340),(979,122604070322238),(981,3320765255823988736044),(982,9335178524913699397813),(983,120960709206197),(987,68727664844860),(989,1044947826982305928),(990,122602056712224),(991,105015844151461),(992,76775866352537745818345622),(994,954851638131720256),(995,963858837386477632),(998,572022030372397118),(999,1139534415481462938),(1000,382843355748802580),(1001,69825901346878),(1003,1026937826452086931),(1005,1139534413736353968),(1006,69827377766453),(1007,454896551270359060),(1008,74357940935342691024781490),(1009,88515048603696),(1010,35738154696721),(1011,522463190534496276),(1012,8523358256),(1013,4538430527368699109414),(1014,9445881522749001547998),(1017,76171329691790631067287748),(1018,139100905971886),(1019,178676679950412),(1020,37783211994028203464687652),(1024,454899300049428518),(1026,522468140014780469),(1027,53332018872373),(1028,15301845101),(1029,53332488560672),(1030,35738288988192),(1031,97311141625888),(1036,125357748035653),(1038,436889300727308296),(1039,554006529867948052),(1040,468427692459999300),(1041,106115557138606),(1042,563013731270418492),(1043,563000536661000252),(1045,109960827248721),(1047,122602056810528),(1048,887272904441110610),(1050,8560320698775009263749),(1051,68727664844892),(1052,563013731270230067),(1054,1148536116573552735),(1055,1144024264971395153),(1059,6510329948),(1061,110512261300372),(1062,9664208945),(1066,1098996520874180756),(1067,69827377684545),(1069,140202833862860),(1071,4353927054535982473286),(1072,4058752127208035762198),(1073,9445602264933125587089),(1075,68726255534148),(1078,9076811512392852299974),(1079,1040455223679312073),(1080,77077322904565522776719508),(1082,4353927054535982620710),(1084,99515734925349),(1085,11208491143),(1086,4538430527368699109446),(1087,9445746396615486808224),(1088,9445872500153832251552),(1091,468414497984487432),(1092,9445602264932722991264),(1093,8818075149170713051206),(1094,69827377725500),(1095,121504558719036),(1096,69827377741886),(1097,69827377684542),(1098,103366240837765),(1100,68725315903508),(1101,105014636109975),(1102,463918595878494230),(1104,68725181661204),(1105,117112082825397),(1106,69827377815646),(1107,124807187701924),(1109,124806717800596),(1110,118211795779765),(1111,77380661420849018577494191),(1112,9445872500153832145056),(1113,1148541614467629206),(1114,59378527240209),(1116,1135012671898640556),(1117,1031423832416747653),(1119,8560329696077853819015),(1120,1148541614467727510),(1121,14362534021),(1122,571992890830880800),(1123,69826236964912),(1126,7859218307238809895077),(1127,959377233696587923),(1128,954842291477291049),(1129,9445872500154369015956),(1130,1153045214430232671),(1131,139101174472878),(1132,9002970490149545255045),(1134,16911966269),(1136,37782953658532082641051652),(1137,77380587570812985120686244),(1138,963869838073323654),(1139,463922444504809545),(1140,8523849825),(1141,69823350931488),(1143,14295408774),(1144,8523358261),(1145,77380661434359819607212218),(1147,1035926878865449012),(1148,17046183999),(1149,35738288914449),(1153,1867881),(1154,15302459497),(1155,16913301621),(1156,990909028157669508),(1157,15302295669),(1158,5192923331761572835450359744471250),(1159,9408979013657022865618),(1160,454896551270432809),(1162,103908211294240),(1163,7047444454062500708488),(1165,14315051745353585434628),(1166,4612172464368527310884),(1167,53332018831392),(1168,527417167196472924055941169220),(1169,6678284360167790911561),(1170,130307430383781),(1171,130307430523045),(1173,9076766473646993752159),(1175,106115355779217),(1176,69825498677280),(1177,224306882363473),(1179,53332421550112),(1180,35738154770464),(1181,522468140417458196),(1182,69825498669088),(1184,9445881522747390746814),(1185,633901768398830479986183807017),(1186,130307430523052),(1188,495453140528414790),(1191,7674777890300112208007),(1193,1148536116574019785),(1195,995359295028215828),(1198,69826908004411),(1200,4612154448320481894436),(1201,1837521980321554464),(1202,563013731270271035),(1203,68727262117947),(1204,9408965508355497582782),(1205,4353900032388126597161),(1206,572024230804594735),(1207,572022030170726447),(1208,9408979022453853921468),(1209,73752887671172173986431108),(1210,563013731270139949),(1211,37783211994028203464949828),(1212,4353900032388126400519),(1213,4353900032388327940143),(1215,35667149065323536439697440),(1216,4280131071041889673284),(1224,631425591586592153365460287678),(1225,108312969494662),(1226,1040449725718405270),(1228,743151116342337544),(1230,572022031244599355),(1231,76171329655755785862004884),(1233,68725584339004),(1237,68725987065888),(1238,131400163115070),(1239,563007134804607024),(1240,1130537659036631188),(1241,138544975421525),(1242,4612154448320481894468),(1243,981902929958609095),(1245,968391031363379333),(1246,563013732344234075),(1247,999917328266281095),(1248,1044949476249747589),(1249,70126110207823587592184006),(1250,77380661420849021262217422),(1251,77380661434351023514378446),(1252,7674750867053080666247),(1253,4353900032388126875727),(1254,140202431144134),(1256,1076486768202145926),(1257,53332488675360),(1258,53332622876737),(1261,9445746397715132653728),(1262,110513066606725),(1263,9335065917328211574932),(1264,609136020865038158979241525385),(1266,9408979023553499766974),(1267,53332622778400),(1268,99516540919941),(1269,4612154448320481591313),(1271,69825498619936),(1272,10738630791),(1273,1157533419083047045),(1275,73752887527039391577047172),(1278,53332622778385),(1279,69825498521632),(1280,8523620425),(1281,53332488675408),(1282,959370086871089300),(1283,563003286044188745),(1284,572025878461734974),(1285,1108003720128938134),(1286,122060220211335),(1287,1098999269787607236),(1289,522476937315917860),(1290,4612208486566060204064),(1291,1098999269653364869),(1292,9002898420463094104198),(1293,66498779337639292866560134),(1294,6510313559),(1295,8389402711),(1297,9408884439714182586569),(1298,1031427680908943508),(1299,46733606690866),(1300,1040449725517054102),(1301,70126147096801536703266948),(1302,110512261218452),(1303,604186376475677435718452682900),(1304,1031441426750709908),(1306,1139534415078768788),(1307,9445746397715132317841),(1308,1108003719927685270),(1310,1098995421161300116),(1311,1148544913002610895),(1313,1013427027905642644),(1314,1108007568553951367),(1315,53330676531248),(1317,1139528917520589001),(1318,12684845202),(1319,8560329692229227577479),(1321,1139534415682830529),(1322,1031448024156020871),(1323,69827377815614),(1324,1031445275242733716),(1325,1031445275242733749),(1326,77379812613877415105822880),(1327,125908377215123),(1331,1153060607123661005),(1332,936859236700815493),(1333,1153045214564843713),(1334,495453138514878481),(1335,1108007568822427783),(1336,495453138984640553),(1337,53330676531260),(1338,7933032307332180639879),(1339,609136020754357694537387278470),(1340,123709689569425),(1341,1108007568822427798),(1342,110511657238663),(1343,4362567728),(1344,4362567721),(1345,1139534415078768836),(1346,1148557009039925461),(1347,117110136520868),(1348,9445872506202152755387),(1349,1144037465621381325),(1350,1013430876397371487),(1351,463926291520200745),(1353,12147925126),(1358,123709689569481),(1359,77380587633871626241040558),(1360,792726454291046533),(1363,68725987065921),(1364,563007134804705316),(1365,6510329941),(1366,8523620444),(1367,8523620437),(1368,1139534415213011125),(1369,1098994319703179412),(1372,1153045212618539184),(1373,959377234502000809),(1375,92919471177861),(1377,74357498236005667703169159),(1379,1139534415213011092),(1380,1031445275242807497),(1381,32988906012692),(1382,9408979023553500029150),(1385,14429642884),(1387,118209648001171),(1388,123708011348104),(1389,53332488618001),(1390,8818336396986193051784),(1392,2080887),(1393,77380587633871626241147053),(1394,53332622811168),(1395,240187571441019956135555612716),(1396,959376683940782227),(1397,15436906601),(1398,1144037465621504206),(1399,531476438915366919),(1401,92919471194247),(1404,1153045214430625985),(1405,4686022498755199959119),(1408,120960574890117),(1409,50583239688245),(1412,3837377660034230853640),(1413,73753182900152593737392292),(1418,10738622600),(1420,1013427027099844741),(1421,9408979019154983493822),(1423,118211795378312),(1424,1139534415213011077),(1425,3394583752918373408805),(1427,1842007985816510510),(1429,572025879938302012),(1431,87970997739655),(1432,1035941177416278159),(1434,105007723020329),(1435,563013732344258651),(1436,563013732343963701),(1437,27203708975711765798461486),(1438,563006585048834121),(1439,4612235521360984342605),(1440,1819524072808636460),(1441,4686004476659773259838),(1442,38387748699819012279484454),(1444,53332488618049),(1445,4353900032388126728239),(1446,117108055801989),(1447,14647097629632178044934),(1450,57180980633648),(1452,9408979023552627589310),(1456,69826371084375),(1464,454899300049428500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a1f7c79d0ecd 0x299c2b5833d0a4e 0x49c3cd84ad0712 0x171c1f687270a86) (w 0xd0e1f7844d065e 0x10263d185f10679 0x2a143bb82af0a72 0xaea157c44d0b8e)) (q (w 0x113415787190cb2 0xc6c38283430e16 0xc1c385431b862e 0xc6c31f81010e2a) (w 0x1eb218dc3170066 0xc6c18b844d0e6a 0x18fc37c431b8df2 0x2d2c32884388687))) (q (q (w 0xef44bc8053045e 0x1cc14c82970b12 0x11640f688e70c3a 0x155c25684a30226) (w 0x14e2ea844d0b8e 0x3f412081c10e4d 0x200409981550b02 0x113402986e90e42)) (q (w 0xcbc36885d51216 0xf9a029c31b062e 0xc5c0298155818e 0xaec25d88d480a7) (w 0x11342e382af0dc6 0x8fc3f141c18516 0x7b42f987770c66 0x18cc53380f48483)))) (q (q (q (w 0x11342e38179095a 0x103e37b864d01eb 0x2d840c9c193039d 0xdc40b688c714e2) (w 0x7b4120840f0a86 0x12dc22685c70bfe 0x11cc0c941cf8382 0x5b44638a7116c2)) (q (w 0x9043938543025e 0x17fc0e786d503da 0x12dc226832f0b8e 0x4be029831b062e) (w 0x234c11f87e301e9 0x3d60e081ed018e 0x5e439381131189 0x8fc13685c10f46))) (q (q (w 0x1dd4469849b0782 0x7b4145844d018e 0x14c09780f50daa 0x14e18d8317065e) (w 0xc5c02986390e11 0x3d410f870281eb 0x4be4ce84b081eb 0x14ac2ce84e316c2)) (q (w 0x12bc2a181690a5a 0x3d436a87210e4e 0x18e418d832f0baa 0x19ca07ac31700a6) (w 0x19944638571068a 0x9ec32b815703d6 0x160c01b84d704ee 0xc4443084e716c2))))) (q (q (q (q (w 0x175437183710a86 0x2a34473403785d2 0x1b342c48389024a 0x55e536831114e2) (w 0xad426685a91505 0x171c04e83130a4e 0xef44bc843e813b 0x187403985890776)) (q (w 0x494252845911ce 0xe241c9839b0d9a 0x171c0ab8545013a 0x1ce174844d0baa) (w 0x1ca04ec0c51455 0x18e41978037058a 0xa640438170806f 0x1a540d0819f073e))) (q (q (w 0xd1420686730d46 0x7b45b088c714e2 0xdc36a87270a86 0x14c31c80f5096e) (w 0x148c19780330bfe 0x1bca01bc31b062e 0x11340aa83e70d26 0xdc38240538e8a)) (q (w 0x1d7c2cf818e806f 0x272a039c639121e 0x2bc2b88473016e 0xcfa043c5430baa) (w 0xcfc38940af8c7e 0x55437340b787d2 0x2b405b82ff06b6 0xd0c22684ff07ce)))) (q (q (q (w 0xb8454e8466816f 0x2fc0e6859d001a 0x1341f48b010f4a 0x9041f3844d0b8e) (w 0xf9c05685c705fe 0x4b43a440f5889a 0x3d40aa80730de2 0x113427f85c703da)) (q (w 0xc5c05b828b0a42 0xcb207ac0370da2 0xad40278691153a 0x4b60998a8f02e2) (w 0x2d84296852b025d 0x23dc463859d10ea 0x4be0f685d50dee 0x186c11f88f90521))) (q (q (w 0x169415a89810a4e 0x171c06387750936 0x4bc0f68639089a 0x13fc01b85b3025a) (w 0x1b440f683170c72 0x21e0f68086825b 0x2a74163821708cd 0x242424d812f8782)) (q (w 0x21c37880c70eea 0x18e409687491602 0x13fc2ff80b701ea 0xdc18b844d0da2) (w 0x10419140878a42 0xfbc15740b7865a 0x13f40a5861a81eb 0xc9417c833d0a72)))))) (q (q (q (q (q (w 0x296c006805f153a 0xb3434885c71602 0x2b241e185a90b4a 0xc5c043812d889a) (w 0x18fc0294087806e 0x21c39f834d0dbe 0x4bc35840538066 0x1bca097ca350936)) (q (w 0x4bc0568b71018e 0x14843a280530e2a 0x21c39f86df006e 0x21c39f812d0066) (w 0x130a01bc033006e 0xbbc0df8657026a 0x21d45b087d301f6 0x17542a184770b3a))) (q (q (w 0x175407e84af0b66 0x2bc38c871302ce 0xad4490405387d2 0x1b9c3ba81610b5a) (w 0x1cc2d984af00a6 0xdc1f480af0e26 0x14e5758317089a 0x14c14580730e11)) (q (w 0x14e029828f062e 0x49c33180bb0561 0xc5c22680f50e32 0x1ce01981010b8e) (w 0x21e38882bf0e85 0x1a4452e84cb0c25 0x123446b85f50992 0x49c3cd8a530cc6)))) (q (q (q (w 0x21c22680f50e32 0x171c1f4810100e6 0x147c04d40738066 0x1ddc31c8408810f) (w 0x14ec29c844d0b8e 0xa2c38480bb950a 0xc5c01b805300e6 0xcc183871e80e7)) (q (w 0x1cc0298037010e 0x1be431f83ec8203 0xdc02980870df6 0xa3c03940538202) (w 0x1c1401b81e900a6 0x14e31c80da806f 0x1b9c07481090b01 0xfa405786d30e26))) (q (q (w 0x242c18b844d0066 0x49431a829880e7 0x8fc0ee84ad0226 0x3a42f986390eee) (w 0xc5c22680330b8e 0x14c074407380e6 0xc5c01983e9015e 0x14c18b407380e6)) (q (w 0x167c28e8ac280a7 0x1eb437c40878b52 0x1cc22687750b4a 0x122438440af862e) (w 0x17540aa85250c72 0x16a41d9859f006e 0xc5c039844d0eea 0x249411540db815e))))) (q (q (q (q (w 0x19843fa41018c36 0x36c16381010d62 0x16942d685a90782 0x31c3ba849b0b3e) (w 0x1cc22680370b8e 0x14c38440db862e 0x14e057828b01b6 0x13d413e84771359)) (q (w 0x57402e80e30092 0x167c2d482d5001a 0xb743eb849b03c2 0xc5c01b844d0eea) (w 0x14c05780db00e6 0x1ac2029c073018e 0x14c0638a35010e 0xc5c01b807301b6))) (q (q (w 0x28bc30d40539206 0x1bd411185a70b5a 0x8aa039c2690b8e 0x3d2043c61b0996) (w 0x14c01980e90212 0x214265861a815f 0x3419e83030fea 0xf0c1e082d305b2)) (q (w 0x126c2cf85a50b5a 0x17fc063877500e6 0x83422684b30b8e 0xdc0298317015e) (w 0xcc05d80e880e7 0xc0c3fa403380a6 0xb642e08087001a 0x16942d683c30782)))) (q (q (q (w 0x31c3ba849b0b3e 0xcc22684b30b8e 0x14c01b80730516 0xae44da4033862e) (w 0x12041fd40378a0e 0x1ce0348b4c80a7 0xfea042c5031291 0x165c1fd4087877e)) (q (w 0x2ee3f383d2815f 0x2761ef809d07b9 0x36e29485090ad9 0x271a074c1d11111) (w 0x29452640f58c72 0x6bc3b1802c8203 0xc84006818d036a 0xfec522853d063a))) (q (q (w 0x185c1f985910b8a 0xeba080c0a50202 0x772084c3390676 0x111c2fa81091592) (w 0x245430b41098782 0x4262e38108825b 0x185c11d876301c5 0xffc1fe85910642)) (q (w 0xce41e287cf0202 0x40622384a30bea 0x22aa097c5910259 0x2b8c2d7826f098e) (w 0xce430b861303ba 0x1ad437641358bea 0x4d20aac04d0b92 0x9bc3b180ef0412))))))) (q (q (q (q (q (q (w 0xce430b8ae30476 0x4bc0aa841d0bea 0xa2c08984470bea 0x10842cb812c825f) (w 0x17d408081f1025e 0x111c25184a70226 0x123c08087c6825b 0x1340968447094e)) (q (w 0x4b408086c2825b 0x13422384a3075a 0x4b652283088203 0x4be05c824f0fa1) (w 0xce419d8125075d 0x4d622384a70946 0x1f9438641018202 0x129c52986c10226))) (q (q (w 0x4d408083ad0212 0x111c30b823f0946 0x643e241558bea 0x1b042538113091e) (w 0xeb408481550af6 0x40422384a3026a 0xfea080c47b0033 0x3e2084c47f05ea)) (q (w 0x11fc4ed41358502 0x55e2e2806c82ab 0x17841fd85a909e9 0x5a62ef8acc82c3) (w 0x1dfa0b6c3750679 0x1aec0c7c54303de 0xe2438487050da2 0x64e093863f0956)))) (q (q (q (w 0x5a414283790ab9 0x12ac0c9863f1282 0x86a0c9c1270c7e 0x64e0c9819f88fe) (w 0x1bec368865d0d75 0x5840b1815109ee 0xff41bc85a901aa 0x11fc18084ab07f6)) (q (w 0x18fc0c985e10436 0x26644714151824e 0x234428a8b090e56 0x1bac1a9834f00aa) (w 0x1c6c19e86d70d82 0x129c23d817915f2 0x1c0a0c9c63f024e 0x145c08782ff02ae))) (q (q (w 0xe2437d86d10d76 0x1b940c9863f15f2 0xcf41d5810f82a2 0x129c23d817915f2) (w 0xcf20a8c63f024e 0xf2c0a841578756 0x43c1d2821a82a3 0x12aa0d7c1510796)) (q (w 0x18fc0a881af033e 0x28dc0874151824e 0x18fc226821b08fe 0x299c1d7410f824e) (w 0x5e423d81570326 0x5440878af9094e 0x28da087c1270c7e 0x111c0fe833d08fe))))) (q (q (q (q (w 0xab445882bd0396 0x17243ed82690cea 0x43e31f8127021e 0x245c1d58aa100f1) (w 0x9ac46b80390d0e 0x1ac15982b101ce 0xe6093863f03f6 0xebc57c84470679)) (q (w 0x1e631f810f0072 0xc520a8c5910edd 0x55e37d86fd1032 0x168c27684f70a36) (w 0x7cc15881d701d2 0x64e1c481270c7e 0x171427684f702ad 0xb840c986130b2a))) (q (q (w 0x13c0a8840113c2 0x32c0698b15078e 0x2be41c48a6706a6 0x3a40448079089e) (w 0x18fc0f982b103ae 0x38203cc127021e 0x49c03c808995a6 0x1e45508abe80f3)) (q (w 0x49c31f81f301d2 0x235c4584079821e 0x1e419e81270c7e 0x206203cc63f0202) (w 0x149c30a878f0b8a 0x1bf437d86bb116a 0x2be2c880ae8197 0x113421180390195)))) (q (q (q (w 0x43c15981d902f2 0x8f431f8079024e 0xab455f879f015a 0x43c46b800d0566) (w 0xdd41fe80d301aa 0x11fc093863f0956 0x3a40bd403980f2 0x19c55f802703e6)) (q (w 0x354069800d0072 0x11fc255837507fa 0x18fc093810f00f2 0x404440833c8073) (w 0x18fc093803902aa 0x14e2ef80528073 0x1e630485750c19 0xff420084170915))) (q (q (w 0x2061c280808197 0x3a62ef848116b1 0x16942f187a707fd 0x149c03c410f8b36) (w 0x16842d683fa82a3 0x55e34286fe82ab 0x79a036c39b00d9 0x259c30381798bce)) (q (w 0x17a40bc41938876 0x134019872882f3 0x121c242833c833f 0x6d61288290835f) (w 0x162002c3470009 0x5a20e0c5290ad2 0x7b406d41698902 0xf7c211807881b7)))))) (q (q (q (q (q (w 0x3d20e5c2b5097a 0x2cc5a740f58902 0x124408384968167 0x736225887e820f) (w 0x12aa0e7c4771149 0x125a0e8c63d0902 0x14bc3ad41dd8232 0xe5c0ee41e1856e)) (q (w 0x138c17884e083d3 0x7c621389bc83d7 0x7f622085791141 0xf8a0f0c43d03c1) (w 0x179441b42178b96 0xab43df82b2843f 0x8ee2e783dc8457 0x102a003c2b9000d))) (q (q (w 0x1eaa11ecacb0b0e 0x10bc125825f0116 0x116c248408b8886 0x11fc5224241872e) (w 0x97e23d8a448497 0xfc2135c1270ef5 0x62136c57d0b0a 0x15241a540198c72)) (q (w 0x3141f1426f96aa 0x2bec04587b684ef 0x22e29485e506ba 0x248a13dc0c71409) (w 0x20e448842858882 0x134219874e851f 0x16fc2bb83d0855b 0xe4421b8496855f)))) (q (q (q (w 0x10441be85c08563 0x17841df82cb0802 0xdfc1c183fc856f 0x1784180886c857b) (w 0xb76222833c858b 0xa62060c5cf0181 0x3020ccc1a10332 0xb3c13b40c18786)) (q (w 0xcdc19d84548343 0xbbe1698a4284ef 0x16ba178c5490465 0x27c05183ff0832) (w 0xadc05385ae813f 0x27c1f083e30826 0x12cc2f085cb077e 0x28e28886e8813f))) (q (q (w 0xc22005c00b013d 0x280a04fc9cd14de 0x1d8430c40a78712 0xbfe1bc8375056f) (w 0x2d22181c4af10cd 0x11ac25f4307872e 0x177c15f82e2862b 0x18ec2ef82c285c7)) (q (w 0xc5e22c8aaa8587 0x1382171c63b05c5 0xecc2c483fb05c2 0x14640e984f08637) (w 0x157c2f082fb0966 0x264c194431d8ab6 0x69e03481a68643 0x28a2191c3371515))))) (q (q (q (q (w 0x31446c4305860a 0xcfe22f87aa8673 0x10821a1c44b0679 0x2caa050c3dd0142) (w 0x17e44e2434f8b62 0x2a7c0eb87ec86b7 0x4a1bac5f30c62 0x10aa009c4b30a36)) (q (w 0xdf615c85290caa 0xc863c382fb0641 0x7c2012c02506bd 0xf243f041f18b72) (w 0xe161e485fc86bf 0x17340a482d709a9 0xe4e228861a85af 0x188a1cdc2571271))) (q (q (w 0xe842e882910ac6 0x19b2148c2510bca 0xd143d5439f84a2 0xa64149860d0376) (w 0x321a2ca1512ca 0x17340a482270412 0x109c57343ad8446 0xef65728493092a)) (q (w 0x178c2c1888b0c6d 0x28240e287888793 0xd3627f834c87db 0x621f7c51b0a15) (w 0x634047401988fa 0x4f62e2813c811f 0x2ce20e8c12703a1 0xf1412f43f38b7a)))) (q (q (q (w 0x85e1df821684bf 0xe4a17fc48705fd 0x176c07e43938b8e 0xf162e7864681fb) (w 0xaba15bc487056d 0x175c5a142af8572 0x2762e5809c8813 0xc6a147c5b9051d)) (q (w 0x1414045431b8afe 0x7062b381c08117 0x19ba036c16700d9 0x28b207cc68901f2) (w 0xca417083f1019a 0x110405683d1056a 0x427b83b51132 0xccc03785d50b6a))) (q (q (w 0x1c92199c04d0e0e 0x20c40e143d18a22 0x241419784070146 0x1341e88441038e) (w 0x28e00083b50b6a 0xc3c2c743338666 0xed60c588b8861f 0xf4638683330e1d)) (q (w 0xfc61a585610921 0x88a205c0d50019 0x1204522440d8186 0xcc396440f8bbe) (w 0x139a209c737009a 0x12aa0dfc1bf038a 0x4b4057441785fe 0x85e16c8216825b)))))))) (q (q (q (q (q (q (q (w 0x10661e084451591 0x10761e084450ee9 0x31c19c801f1565 0x164c4d8442b8b9e) (w 0x10f62cb8ab28873 0xf4c1db83b90161 0x35453e40b18f1e 0xee456b800c8773)) (q (w 0xf1c46043d393ba 0xe7456d443f81a6 0x116e325891a873b 0x22a1b6c2b506d9) (w 0x11f453c408b8ba2 0x14a40f8893288cf 0xb5616a83de83e3 0x1252096c5970259))) (q (q (w 0xd1424b44738716 0x139a1a2c43b04ae 0x12420dcc1b9037a 0xd120dec38f08c2) (w 0xcec1ad43458242 0xe061c08b3086b7 0x2b9424a819706cd 0xc544b787cd01f6)) (q (w 0x9f408e829711d6 0xc5641186e4832f 0xcf21b3c2690dc9 0x18c2125c25f0496) (w 0xdbc07c425f8bf2 0x25207cc7570c46 0xdbe1df8a351642 0xc1216ac44b05a9)))) (q (q (q (w 0x17ec372430581aa 0x1226242835a88fb 0xf7a147c423051d 0x122e21186010d56) (w 0x33e3c382fb019d 0x12362ef848514f5 0x31c24ac44b0f41 0x173c50c88548937)) (q (w 0x2f40698a2c893f 0x1de44938222894b 0x2134c26912e2 0x9741a744b1869a) (w 0x17542e987368977 0x1cdc199872c897b 0x13064f78726897f 0x10cc1ae846b07e1))) (q (q (w 0x9fc14087aa87e3 0x5160a2840c8987 0x1cca00ec01d0019 0xe1419e419f833e) (w 0x13162c383a0870b 0x247434f80ad0915 0xc0415b448b8266 0x95433842b78aa6)) (q (w 0x131626282188603 0x1fe2147c28f0ced 0x1832263c5290b72 0x16e44bb44c98876) (w 0x27cc37244cb8a52 0x13bc0d6832a89c7 0xf3400341ad8652 0x141c29484cb06fa))))) (q (q (q (q (w 0xdf606983fe800f 0x1b92273c40b0595 0x34c165449f893e 0x72c26344e789ce) (w 0x22fa0e5c5290cda 0x21e403c403f807e 0x13a6219852912c2 0x6b2275ca9d1381)) (q (w 0x27da01ec03d008e 0x1fb20d6c9730b5a 0x1372277c553090e 0xe1215bc2b709b6) (w 0x192c2f5420b8416 0x2bc007812c870b 0x4b6240800f8b26 0x18b419b837908ad))) (q (q (w 0x1eaa1adc35b138a 0x2841f043b7876e 0x2862fa84490b8e 0x162224c5c107b9) (w 0x1fb202cc5290a5e 0x177c243861906fe 0x164c2d283e288af 0x13d629484ba89e7)) (q (w 0x65a27ec2f514e9 0x2720cbc5d108d6 0x121404f409d859a 0x824372409f8676) (w 0xb5606282d48413 0xa641d081950335 0x65612685b70332 0x6660e8863d05fd)))) (q (q (q (w 0x1b920cdc0d51329 0x894372413b8276 0x8a611486e4844b 0x1b92113c2270dc9) (w 0x99c372426184c2 0x31e06386e484cf 0x1b92111c2230dc9 0x30c37240bd817a)) (q (w 0x14162e486e48187 0x1b92283c5cf0dc9 0x4fc37245098b9a 0x81e10386e4827f) (w 0x1b920a0c1410dc9 0x5243724147828e 0x53e106814e8293 0x1b92110c2210dc9))) (q (q (w 0x2254372450b8eea 0x145645186e48a1b 0x1b92292c8ad0dc9 0x1fd4372452b8cea) (w 0x14ee45d86e48a5b 0x1b9229ec8630dc9 0x22ac3724557914e 0x157648486e48ab7)) (q (w 0x1b922afc8e50dc9 0x233c37245678fae 0x15d63b686e48ad3 0x1b922bbc7790dc9) (w 0x2774372457b90e2 0x160652d86e48aff 0x1b922cbca1b0dc9 0x2864372459b944a)))))) (q (q (q (q (q (w 0x2ae05586e48b3b 0x1b922d1cab10dc9 0x2a1c37245bf9526 0x17364dd86e48b93) (w 0x1b922e7c7af0dc9 0x5d437243cf879e 0x175656b86e482eb 0x1b922ebc9e90dc9)) (q (w 0x2ba437245eb9246 0x32606486e48bdb 0x1b922f7cabb0dc9 0xc37240318062) (w 0x15e02b86e48007 0x1b920e1c1c30dc9 0x277c37241398272 0xd601a86e48be3))) (q (q (w 0x1b9203dc07b0dc9 0x9ec37240d181a2 0x17d634786e484f7 0x1b9205ac0b50dc9) (w 0x8ec37243c5878a 0x52e106814a8477 0x1b92060c0c10dc9 0x83401242d785ae)) (q (w 0xeb61d686e4804b 0x1b9220ec41d0dc9 0x10f437244398872 0x103620686e4887b) (w 0x1b92215c42b0dc9 0xf4c3724285850a 0x5160a286e487a7 0x1b92252c4a50dc9)))) (q (q (q (w 0x9a4372449b8936 0x13a627486e484d3 0x2720d6c1ad0dc9 0x7bc0b8409d841a) (w 0x11c426141718a26 0x79c25d420d88f2 0x8bc4b68b3a8977 0xd3c57d856d166e)) (q (w 0x174459f87890f32 0x3c2117c5e50b62 0x172c2244415882a 0x15f43f54449877e) (w 0xc0612283008987 0x33e17d8a69019d 0x14740b0889b0c6d 0x16941fe8a230aa6))) (q (q (w 0xbec2f083fb0b52 0x154e093857e82c3 0x13522fbc3bf12a5 0xf7c2d480c50296) (w 0x182c5a0414b87ba 0x17ee090868914e6 0x282a262c5bd0989 0x2522fec2fd1392)) (q (w 0x1e442c885fd1602 0xefc1d382c7092a 0x3406a8794874f 0x17f61d38b01017e) (w 0x164412586af07bd 0xe9c1df85fd07c2 0x29ec05284208497 0x424125833d08f6))))) (q (q (q (q (w 0x17f41f085910b26 0x1d12052c3bf074e 0x92e3a5874d043e 0xc0e38183030e0d) (w 0x111419e80d30805 0x721d3c0a50896 0x28c400ec325141a 0x72201c3bf059a)) (q (w 0x100c181401d87b6 0xefc05783e3056a 0xb14201801d0496 0x2a744db85f708fe) (w 0x113421183bf067a 0xe9c052844b088a 0x111c22789b6803b 0x12cc2848b0a814b))) (q (q (w 0x18b414f86368497 0x98c16b8076853f 0xb42ad812304ce 0x15fc03482d10446) (w 0x13438340778292 0x98e18e82ea8293 0xb5e05781550451 0x8a2181c1250bad)) (q (w 0x105a1d3c5910b42 0x174409a43db8902 0x2ee2e180ba826b 0x12040e8835104d5) (w 0x7d409182a88807 0x105e104822683eb 0x38a223c4350739 0x93c387444d9186)))) (q (q (q (w 0x23bc226800c889f 0x69c166832505f2 0x38a226c3bf14be 0x11341858049018e) (w 0xc941968519077e 0x168652f81a7059a 0xc2c02483d901c5 0xc941968519077e)) (q (w 0x297c22681a7059a 0x86403e87068617 0x974383407d8b6e 0x14e4056807d07b3) (w 0xc2c52c80250a4e 0x10c226833d0b42 0xf042d482cd0b96 0x1f61a88454804b))) (q (q (w 0xc2e1e08025153a 0x864359858b12d5 0x1cfc12e8219822a 0x52226c5b70db6) (w 0x10ec11e401583be 0x12f4226823d84ba 0x10a621486268b43 0x86400a824703ba)) (q (w 0x1d2c3a081150ea6 0x12f42d087390dc2 0x2b427b8519005e 0x2c0452c809d001a) (w 0xe241df83b30616 0x297c1e08025153a 0xd4c0b640158b6e 0x172c28f87850652))))))) (q (q (q (q (q (q (w 0x69c1e085a9059a 0x5b204ec02514be 0x5b62d48329027a 0x136c1a9814b0725) (w 0xf042d285cb067a 0x18ec2a187088297 0x7bc35a870f0ae2 0x67c36c86c3023e)) (q (w 0x47e1df80330826 0x104c36c818f0d85 0x47c3f687090066 0x1b0a08fc3bf0b3e) (w 0x63e01986d90c4a 0xde41d18377023d 0x5b427b85190296 0xe240d382cd002a))) (q (q (w 0x297c1e08025153a 0xcc03e4015813a 0x2a7400a85810dfe 0x561e083bf004a) (w 0x15c44b885430e75 0x8640f7823f089e 0x63c36c86c30a4e 0xec413b80330826)) (q (w 0x16dc25e838906a2 0x1ccc11e8738804b 0x8f41ce86ca813b 0x52e2268740823f) (w 0xc9417c84db023e 0x12f40178423004a 0x112c54e81a8804b 0x17c56482cd0832)))) (q (q (q (w 0x540d08a5f001a 0xe8c4a7411f8b96 0x63e08989d282db 0x29c19280450045) (w 0x136c04e814b031e 0x2b425e802502da 0x8e02f802f0846 0x1f2012c519149d)) (q (w 0xff419284db0822 0x17c06a82fd09fa 0x1141a68022808b 0x39404681808047) (w 0xd44024804b0762 0x26c021832904ee 0x28c428a80230a3e 0x3408f805f004a))) (q (q (w 0x2b242e581a114be 0x16ba00ac2cd002a 0x54426840238412 0x10e2d88602804b) (w 0x1e4303856110f9 0xbb442f83ea808b 0x72a025c4610a8a 0xad442a408d847e)) (q (w 0xd141b28aa68137 0x10ec30385e7092e 0x29e2118aac813b 0x195a08fca9d0945) (w 0x11e419a414b8076 0x2cc058415188e2 0xb44534416d8b86 0x2c8c157418f801a))))) (q (q (q (q (w 0x18e400c811e833f 0x4fc11140198902 0x6c03f8190823f 0x14e419e401b866e) (w 0x18544a2861680ff 0x150c26184d6834f 0xef4234833e8353 0x8f641584968433)) (q (w 0x19ba123c9b30df9 0x146c068427787e6 0x50c2e2819d0042 0x34621a86fc8043) (w 0x13439d42af87de 0x28c37e42cd8e62 0x8b427842ed8dfe 0x2c0c37e422d89da))) (q (q (w 0xfbc2e2819d056a 0x1bf20cec2af0286 0x1c1c1f782f9880e 0x8fc206419d833a) (w 0x84157872f00f2 0x50c125852707de 0x1614021430b833a 0xabc38382038406)) (q (w 0x92c29382b50042 0xc2c0ce81c30286 0x67619986fe8043 0xbec02941c38dfa) (w 0x92e2aa828680a7 0xabe19b833b08a5 0x3456982fd1415 0x542fa85690aea)))) (q (q (q (w 0x1d0a185c3bf0bde 0x1d042088631043e 0xd9c14d873d08aa 0x39c56c8439074e) (w 0xce401584e30b3a 0x31c28389730012 0x14941aa8423077e 0x87e37f830b0b9e)) (q (w 0x3413084150155 0x14942e785070b3a 0xd9c22a430b818e 0x28345058411006a) (w 0x27c407181270082 0x14941aa80c701aa 0xb6410f40418b9e 0x1bfc29280410616))) (q (q (w 0xce62828268843f 0x18c20c1c1830da1 0xcee240863d0af6 0x8fc220888d0e11) (w 0x10e41d3833b0a1a 0x39c38386fd003e 0x30c38081270be2 0x3219dc21f0dfe)) (q (w 0xd16093833f8baa 0xd362828367044d 0xcfe37f833b067d 0x1d0a12fc5df04bd) (w 0x3c420d825f0ed6 0x8fc130829b054a 0xf1c30f87c086ab 0xcfc2208355006a)))))) (q (q (q (q (q (w 0xd3438387290b6a 0x2f41048ad30156 0x87c19d8345001a 0x17ac38f43938dfe) (w 0x88c569814d145a 0x123407843a38e7a 0xe4c3a183a3031a 0x11041aa82270a12)) (q (w 0x1ca456985b5067e 0x8241a687070156 0x87c1a2800d017a 0x3aa0c6c33b0dfe) (w 0x2405a82df09fa 0x25c205ac05f05fa 0x14141b3857706b2 0x16542d5822681d7))) (q (q (w 0x5060a086d08677 0x1c240f7826f0161 0x11042d886fb0d76 0x1204368832f0dfa) (w 0x2834056805b00ba 0xee438389f101ca 0x35438081270072 0x1bfc10f818d005e)) (q (w 0x34c1e3892a831b 0x2074006849105c2 0x82411441ef872e 0xe6435d421f817a) (w 0x7ba197c06304df 0x8fc44687090bbe 0x2f401b8703075a 0xc2c00682470dfa)))) (q (q (q (w 0x13c2ff86fb065e 0x9bc37d40378da2 0x1c2201bc03700b6 0x44c1f88649107a) (w 0x1bf406983c70baa 0x17c034830b001a 0xde0c686ff006e 0x5120f7c82f07f9)) (q (w 0x264c192414584ce 0x9be06a80d305ae 0x1b0446889eb0e55 0x13a434d8496865f) (w 0x1d22197c6d1065e 0x48c197433f911a 0x10ec25c857f0226 0x1bfc06185cd00ee))) (q (q (w 0x354069800d031a 0xc842ad43458dfe 0x58e17d85e102c6 0x48c0b184f7065d) (w 0x1dc2bf843b0226 0xd1400680c30b9a 0x63401b80d301aa 0x1e340f740778dfe)) (q (w 0x30c05e843b02c7 0x1bfc03b80e30232 0x77203bc037031a 0x16c405881ef8716) (w 0x63421d80ad005e 0x1c6a017c5bf0df6 0xbc063843b03d2 0x1bf2017c077031a))))) (q (q (q (q (w 0x24c438440b18082 0xa6c1d384390c62 0x127c185802b09c6 0x104408985250162) (w 0xefc073899f0876 0x123c37e85070b9e 0x48c11e402b8bfe 0x10cc07380b18226)) (q (w 0xfc4393402b8056 0x1dc017802a8617 0xae0c686ff006e 0xbe0ee8aad107d) (w 0x8241a64037831a 0x10d401b4077817a 0x10424f4037831a 0xd9c37e8041818e))) (q (q (w 0xc8601587070dfe 0x48c55784470d99 0x634190803707a6 0x51427340378dfe) (w 0x83c24489410506 0x15dc07582af067a 0x10401b85df0c76 0x1bfc015870706ce)) (q (w 0x29ea015c18d091e 0x364157833d041e 0x1ec076857701d6 0x3201bc5df02ea) (w 0x10606980d5157e 0x10142aa85590611 0x3c203dc5df0c6e 0xa740ac807b083e)))) (q (q (q (w 0x2ac1e38261062a 0xaa203dc3d3001a 0x88c09d81770506 0x37402e806700f6) (w 0xdc383843b0082 0x2bca020c48f0272 0x30c05e800d01aa 0x44c11e40418082)) (q (w 0x2ae06c816280f7 0xa6c09d81450446 0x1ec25281130506 0x1c1c21d80410246) (w 0x2aa06ec48f006e 0x2ae25281130186 0xa941508add0c5d 0x4fc08f8439062a))) (q (q (w 0x2ac51680d5001a 0x1ec252806f01ba 0x1c1c21d80410246 0x1bfc2ef848f006e) (w 0x1c6a01bc18d0056 0x280439840418616 0x10d438d407b886a 0x5d41e9807b80f6)) (q (w 0x5d403d40dd891e 0x102c516407b891e 0xc8c1fe40eb823e 0x364006878d016a) (w 0x1ec07580b58186 0xd9c03b80dd0246 0x1ee2478175048e 0xf4c07581230169))))))))) (q (q (q (q (q (q (q (q (w 0xbc03b836702ea 0x772017c07b091e 0x1de0fd882b00f6 0x862058c0b10565) (w 0x14bc29880410232 0x16c430380790bd2 0x2c411f8315036e 0x190403d817500ee)) (q (w 0x1060178707091e 0x3ac11f8003067d 0xf4c03780570156 0xbc3838041094a) (w 0x1bfc015803700f6 0x2f420b402b831a 0xde3c68400805f 0x18da020c5ad0449))) (q (q (w 0x48c597405793a2 0x1ee0f9813080ef 0x2ae2c985a7044d 0x1ca439582470005) (w 0xdac1238a1c8163 0xac058c0b10002 0xd34383827b0062 0xaaa05ac2270a12)) (q (w 0x2f61418191115e 0xf9206eca1f0e79 0xc075c42306da 0x2c40758aa881db) (w 0x51c09d823501ba 0xf12075c5ff0256 0x1ca402a871f119a 0x59c289800102e2)))) (q (q (q (w 0x2c202ac02b0256 0xc42ff81750b36 0x91c42340f18056 0x1afa098c5ff0e52) (w 0x3744f380150236 0x409880ed0232 0x154362411b8a26 0x7d4095811b00ab)) (q (w 0x16b407582830322 0x81c01580310b32 0x3c43688223016a 0xa0c31b84590263) (w 0x2ac01a802b01d6 0x16b42cc82230062 0xafc4f24139816a 0x4e4383413b84d2))) (q (q (w 0xd405a85990276 0x1fcc1ac823a8273 0xe7435d413b899a 0x108421181458e02) (w 0x54291813b0b82 0x56623287288277 0x4ee004813b0299 0x165c06e84230005)) (q (w 0x4c40ac813b075a 0x1c1c07780f10962 0x15542ac863b0c56 0xd40c880bd03ea) (w 0x88c01880ab0676 0x81c2d685990056 0xd609c80b50412 0x51c19c80eb0e0d))))) (q (q (q (q (w 0xc401580350157 0x2d42d685990446 0xd40558282806b 0xc405a85990b5a) (w 0x1bf2018c2230056 0x1c1c0a4802b0066 0x3b406e40358056 0x5d413d82350b5a)) (q (w 0x88c09580b10a0e 0x2ae01580350bfe 0x1c2402a84630235 0x16b4103822b0246) (w 0x166c0a382270da2 0x17fc32080ab0a12 0x88c095802b006a 0xfa40e140358062))) (q (q (w 0xaa2055c02b00ab 0x14240d1814d0512 0x38400f855f044e 0xac1f489f101ce) (w 0xd409380310446 0xc613d80aa803f 0x824006805d15b1 0xd400f811f0062)) (q (w 0x342b480aa803f 0x49c42589f10aa6 0x17041d280928063 0x8840a683e3147a) (w 0x154181841d0b92 0xc54497853d03aa 0xfa406b855f0152 0x7c13082670056)))) (q (q (q (w 0xd609380e113e2 0x2b6421589f100e1 0xd4038c0ab024e 0xc403840358062) (w 0x127400d833c80e3 0x16c0d6855d05de 0x141c56c841d00c6 0xa8c03883330dfa)) (q (w 0x984133802b006a 0x6e0188127003e 0xfa406b85ed00a9 0x49c4f880e10056) (w 0x200dc0310036 0x6f40c940318a26 0x1c0201ac43b00f2 0x16c401a401b8036))) (q (q (w 0x6c1b38707047e 0x7c18a81b70056 0x6c06380548037 0x174368401b8056) (w 0x25c1bd8082803f 0x48c0c581f9011e 0x2434309402b80c6 0x1c0c00a86fa806b)) (q (w 0x97421d807880ab 0x1c044f386fa80b7 0x1da450584590f1a 0x17600680d50bbe) (w 0x1bea031ca010df5 0x161c1b9407193fa 0x53c03d86d10ade 0x1e0203dc01b0316)))))) (q (q (q (q (q (w 0x2b403d80810cd2 0xc3402a870501c6 0x1e341fe801515d6 0x1dc35d846b00e2) (w 0x35407281270e02 0x1743848b1f001a 0x3540728113024e 0x341828b1f001a)) (q (w 0x5fc368405d963e 0x1de3c3800c80e3 0x143c1e6819f0d59 0xcf203dc9430572) (w 0x2844db40818f76 0x20e17e83bf1496 0x288c088820b0019 0x12cc0098265027a))) (q (q (w 0x240c19885dd0b8a 0x11d2009c4f70eaa 0x275437e40938be6 0xd6407487010b9e) (w 0x25c22c82c0812f 0x17cc29385391206 0x23e413985df051a 0x37c0108012812f)) (q (w 0x4e3aa89030662 0x18dc3d5854108dd 0xe54249845908be 0x177c010c497071e) (w 0x28600984230be6 0x2a637f803302ad 0x186c31c87010142 0x28611f85f30f26)))) (q (q (q (w 0x15b42a081af0c6d 0x2a42ef85f3012e 0x9cc47c828d0026 0x258c3d540978a4e) (w 0x2ae08e824d164e 0x2ac28280970141 0xa340108431084a 0x177c2f9827504f2)) (q (w 0x3a43808013023a 0x4e47c82730152 0x1222010c4f901f9 0x177427740978bbe) (w 0x27e2ef809e8143 0xb0a055c48702c1 0x17641f640b18be6 0xae004802a816b))) (q (q (w 0x4b2007c591001d 0x176c02540bd8bbe 0x35e12884c48097 0x97a06ec5dd0459) (w 0x16ec0f040eb8506 0x3be2be83c881db 0xd2078c5c7056d 0x14bc0e040358b8e)) (q (w 0x1e2de800681fb 0x1b42088c48b051d 0x7cc368411b83ee 0x48e0fd86d0823f) (w 0x1b42096c51b0da1 0x147436841318a3e 0x1ae03586d08273 0x1b42037c06f0da1))))) (q (q (q (q (w 0x184368406780ce 0x4ee09f86d080c3 0x1b4209ec15b0da1 0x57c368413f82ba) (w 0x50e0a186d0828f 0x1b420a6c1730da1 0x604368415982f6 0x5760b3852082b7)) (q (w 0x1c320afc06f0651 0x586389870b002a 0x3405b85110e39 0x16a41e184df01fe) (w 0x13dc2e582d307ba 0x112c16985cb141e 0x181c21781e6816f 0x9fc2a483d9069e))) (q (q (w 0x11dc448834b0502 0x1c242d885e50036 0x18f431f86ff0e0e 0x58e0338b1881ff) (w 0x11b4085842f0a6d 0xfa405487070ba2 0x1c1c44980b50976 0xdc423b80fb0152)) (q (w 0x12ea085c3e90ba2 0x3ec05a87890a92 0xcc39285d108ee 0xfaa0b3c0a30e36) (w 0x59c1dd8aef05e6 0x2d40c485490d02 0x17441b180fb0f12 0xcc39285e508ee)))) (q (q (q (w 0x28e08580a30e36 0xaec39280330e35 0x11dc04885430696 0x14a408840a38146) (w 0x3ee13e8290816b 0x392085c01f00b9 0x2704006411180d6 0x12cc18e8379007e)) (q (w 0xbec2f082eb0a32 0x2ac4e68080807f 0x59e12789388103 0x1edc056881f018d) (w 0x1ac09441718396 0xda094c0e301c2 0x89406180d90b5a 0x20d201bc02f0446))) (q (q (w 0x50e09684b30286 0xa7c153832702b1 0x38c07289c5004e 0xfdc17a878d07ea) (w 0x9e1e385a50bbe 0x42a0b9c07d0649 0x53a085c009077e 0x53e0ad80710236)) (q (w 0x14920bac787007d 0x30c29d417785b2 0x30c09d822282f7 0x8240a0822882ff) (w 0x1c20c0c5070ace 0x28a0c5c1830462 0x1d4015418d802a 0x1d612485508057))))))) (q (q (q (q (q (q (w 0x1629780050085 0x10e44e810511cd 0xf52082c1170735 0x4ce09980b9086a) (w 0x136c242807f0ec9 0x69a03fc2e30162 0x64e14386a50472 0x63e1e389bf031d)) (q (w 0xcf447983531511 0x3a401c81010946 0x12042ef80a10436 0x6640c781928143) (w 0x115c17f81d70be6 0x2bc0b4821b070e 0x3a400c80a50902 0x12042078a768033))) (q (q (w 0x100c19e40a58bbe 0xac07540af812e 0x100c273833d075e 0x3ae240819903a2) (w 0xaca057c199015d 0x28f416e4101824e 0xcf20c7c0c907c2 0x6662018199013e)) (q (w 0x67e25384451539 0x12aa0d1c48314d5 0x67e0e6885b033e 0x69e385843503d1) (w 0x1be437d80d1060d 0x19c00641ad8e02 0x437f41b7803e 0x12a419a41bd8dfa)))) (q (q (q (w 0x44c34c82928383 0x3d407483db04e6 0x29fa0e6c7070c72 0xd1c21685010382) (w 0x4bc05d858b0402 0x174c12780b9144e 0x3c2ac81928177 0x17cc07a80e902d2)) (q (w 0x20120c9c4810c72 0xdd422b84230766 0x177c31c80f5001e 0x2ec1e887170902) (w 0x12fa05dc5b5035a 0x6b405d8715039a 0x73438540bb880e 0x2ec20383330e3a))) (q (q (w 0x36416b40bb835a 0xf6c1bf82bd0282 0x18e407a81690326 0x6f40b4c4810e0e) (w 0x64e05d81ad038e 0xad42ad86a100f1 0x209c05681410a12 0x2cf422081fd0e06)) (q (w 0x2ec2ff870511ba 0x156c26a41938326 0x1e405682b50a4e 0x142422081fd104e) (w 0x5a414287130282 0x50428480408383 0xa140068713081e 0x8fc21f816902fe))))) (q (q (q (q (w 0x6b40c983d10382 0x10637e86fb0176 0xeec1d0850103cd 0x10c13a85850b12) (w 0x2ee2e982e9037e 0x6d41d085630621 0x10c05d85850b12 0x2ee10d83748087)) (q (w 0x77208dc11b0309 0x1bec380839701a2 0x1060e180410332 0x1be2009c013052d) (w 0x620b4c7010b1a 0x101c38340198c72 0x1040b48019030b 0x13fc0de41938dfa))) (q (q (w 0x64e0c981b5897e 0xdc03881c90a59 0x141409881410306 0x14cc14a41bf80de) (w 0x15042a3856512d2 0x1a24345868103d6 0x275424b8459126e 0x1c0c257897f01a2)) (q (w 0x1c04089891f037e 0x42ef830d07a6 0x1c1c0c980410be6 0x1e400b88e0837f) (w 0x23741d489a303fa 0x91c249849706ca 0xf4c08985ff0e02 0x64c02081bf061a)))) (q (q (q (w 0x174c38240178e0a 0x3200bc017037f 0x354069818b0276 0x5e00b86f88383) (w 0x60c089823f101d 0xde03783d3006e 0x10200bc0170379 0x237407941c98032)) (q (w 0x3643cb800c81e7 0x562061c43f0186 0xb40b281b103fe 0x4ec0bf831f076a) (w 0x704250800d04de 0x11f4071835b01aa 0x10fc1e981250186 0x10424085df00de))) (q (q (w 0x6f400b81930392 0x13dc01b8040802f 0x14240a082430bbe 0xb60c9801715d6) (w 0xde219882503c9 0x92061c4ff0825 0x110412b8827056a 0x2bac0a080c30e0e)) (q (w 0xb400b84f70326 0x5e37e80170486 0x842f3844308b5 0x47c0e9815a8043) (w 0x17cc15f817d0c5e 0xdf43c640258c76 0xcb419582d1004e 0x125c249838908b2)))))) (q (q (q (q (q (w 0x4c42ef8025048e 0x46400b804100de 0x1c1427f81bd0e02 0x254c22c89c6804b) (w 0x1c1c1d984930c76 0x34420388070232 0x6f402080170e02 0x1bfa012c02515d6)) (q (w 0x9431e8333015e 0x1dc43a34025802e 0x9400d40278e96 0x28200bc6fd002e) (w 0x5c012c1850c72 0x202016c2ed02d2 0x10617d813900de 0x32040c58d0e01))) (q (q (w 0x22cc27583c7007a 0xf643782fb00a6 0xb409c81690386 0x3441eb402d802e) (w 0x14e2da88190172 0x26458d81870555 0x14c1cb863b057e 0x5c37d80df0e0e)) (q (w 0x14e2038701005a 0x1374049848508a5 0x18ec04c85c50162 0x1e15c80068127) (w 0x14e00b804100a5 0x14e02981490dfd 0x1c0405c83d9006d 0xde02985ff0b6a)))) (q (q (q (w 0x14e31e804101d5 0x67201ec1390079 0x5c016803700a6 0x5c02081ac805b) (w 0xd5c29f8222806f 0x142426784d30052 0x266259812d0282 0x134c29382b50405)) (q (w 0x12cc0a08509099e 0x2be10382248143 0x1c1a050c12d0141 0x30e01b80a98152) (w 0x10cc05089030379 0xdc01680170186 0xde016801b0e02 0x18e428282050175))) (q (q (w 0x1c1c05dc4810bba 0x30e00b802d006e 0xdc05d803d0131 0x3ca01ec017005a) (w 0xf405d86f91012 0x30c00b8037005a 0x1bf4016801b033a 0xb604081a6802f)) (q (w 0x1bec058807b0e05 0x144c01680170c76 0x270a016c317002e 0x57419b82f506f2) (w 0x5c05889c70fda 0x1be418b863b0bbe 0x13437f8081005a 0x255a016c701030a))))) (q (q (q (q (w 0x15041ba831b0172 0x18e45668019017a 0x140c38384810bbe 0x101c2da802d002e) (w 0x3d200cc1b50e0a 0x1c0a016c63907b6 0x640b480930266 0x8da01bc701002e)) (q (w 0x77c0f381790492 0x14440e803b02de 0x1a2c354816d01ee 0x41c22f81030d12) (w 0x125c50380ed03de 0x187c37d8513072e 0x64380824709b2 0xee00b80370e0e))) (q (q (w 0x139c19e80650289 0xec17d89cd0156 0x6401b8701048e 0xb244da87028077) (w 0x1bec1c480cf056a 0x12145038491067a 0x91c01d8459090e 0x6438080370e0e)) (q (w 0xc6201bc0170a26 0xee1c6805105ce 0x1bfc01b80250031 0x24e200cc0170062) (w 0x1c040f6811d0026 0x1be2009c707002e 0x6400980258036 0x24dc13c81e68027)))) (q (q (q (w 0xd9431885e30c06 0x124c24b827308b2 0x25940f685df052e 0x191408e84330b6a) (w 0x4c2ff80170516 0x4c00c80248027 0x2644125862c8027 0x1c0201bc5a7040e)) (q (w 0x181401640138026 0x1be438380bb01d2 0x2374540402d8036 0x7b4082802c807b) (w 0x4c00b801b0df2 0x155c01440138032 0xc400986fe8033 0xac410c4013802e))) (q (q (w 0x4e00986fc802f 0xa640ca81bb002d 0x5e08e8a7304ea 0x285c34b402984a2) (w 0x108c016c3ff148a 0xe5c4f3849708b2 0x1c0437c86fb023a 0x13632285c7077e)) (q (w 0x177c0438a4500ad 0x177c0264051877e 0x3c016404d8026 0x125c4f3842308b2) (w 0xe5c00983bf0bbe 0x1c0437c86fb023a 0x20c043400f809a 0xb62ef8a4b035e)))))))) (q (q (q (q (q (q (q (w 0x154383825102e1 0xcf416385250df2 0xb43228907012e 0xc342fb801515d6) (w 0xc92007c013001e 0x1f43c6800d00c2 0xefc2e6823b0182 0x272026c33d058e)) (q (w 0x85c381405784ae 0x5c421f88ef001a 0x4c12883bf081e 0xdfc56687070b6e) (w 0x1be42ef8013010e 0x4c1df80a5038e 0x2374022831280c3 0x6fc022c7050df6))) (q (q (w 0x108c38385b1038e 0x141c42a82b507c2 0x19600983bf018e 0x10fc00681770e25) (w 0x108c15a80650996 0x1c1c06383e110aa 0xb8456680610a0e 0x294207808706fe)) (q (w 0x4c1df85df001e 0x42c1844061838e 0x18ec22b4065810e 0x4a03dc3bf0e0e) (w 0x19603085df00ca 0xad407384f3053d 0x23bc0698821036e 0x42c1ff82e106fe)))) (q (q (q (w 0x177c38086fb010e 0x164c4cf407d877e 0x1f4032408180a2 0x6640e380610026) (w 0xb4383406180c2 0x16a032c01300c2 0x4c02dc0151012 0x74380806100ca)) (q (w 0x8a032c0610026 0x543c685f9096a 0x19428385cd009a 0x742fb802d07f6) (w 0x4c1df85df00c2 0x9e0df80268047 0x139c51f84db142d 0x8c026c5c7077e))) (q (q (w 0xa437c40618026 0x1c0437d87070053 0x18400980230c52 0x15e090805680c3) (w 0x1322032c63b01e1 0x16dc383880907b2 0x8c273814300ca 0x18603087010026)) (q (w 0x1be4404839f0e05 0x11141ef82b50e0e 0xb540628143067a 0x103c029836f09ce) (w 0x18401183bf058a 0x2c00640538026 0x241405b8143067a 0x18420782c500a6))))) (q (q (q (q (w 0x8c31483bf07d2 0x2b406b400b8026 0xdc09d85c880a7 0x13432285df09ce) (w 0x6c009800b0046 0xb140c740378016 0xdc28383bf081e 0x2e00980230016)) (q (w 0x9cc30380ef0e09 0x9742db811d0526 0x1c1c38086f90876 0xa601486fa8047) (w 0xf3c104835f133d 0xfec25a878d0192 0xde00a85cd148a 0x14434c8b350df1))) (q (q (w 0x2c00987070be6 0x2914043830900f6 0x14600983bf0bbe 0x31404040298052) (w 0x27c1ff80d3001a 0x1862ef83bf148a 0x23c37d82db0d75 0xb8401480610506)) (q (w 0x29141ff80d3001a 0x21c1c0800b077e 0x1442ff85df0026 0x20242b540298e02) (w 0xa0c31b8541004e 0xe241a883b10056 0x5740118593065a 0x2c040d082cf00d2)))) (q (q (q (w 0xa42fb802d002a 0xb84069800d0a26 0x177c04383ff148a 0x8e0058013077e) (w 0x144c013c0b50e05 0x31410b804d0e0e 0x4c011800b09ce 0xb8415a88208047)) (q (w 0x177c00980870a4a 0x1bec011800b0a2e 0xfec04187068053 0x4c1df85df0052) (w 0x177c31480368057 0x17fc0148507077e 0x1c0401180130056 0x103c1b787068047))) (q (q (w 0xa60098023077e 0x340628217004d 0xa41df840f087e 0x2c28b80130046) (w 0x1c1c0228024804f 0x1c1c2d88423003a 0x2b1c1708855056a 0x28f419e82c5037e)) (q (w 0x32428383e1088a 0x177c043840f004e 0x8c28b8013077e 0x8c00e86fb0016) (w 0x1fc01a400b8026 0xefc2f984510c76 0x12043de8700803b 0x1c041cb81190016)))))) (q (q (q (q (q (w 0x28f2011c00b0902 0x9e28383bf018e 0x171c51e8a170129 0xefc02083050e4a) (w 0x3c24984231356 0xcf424084590026 0x8c0058487090a 0x2c041fc8172801f)) (q (w 0xb1c037805d00e6 0x4c1df801d0e4a 0x121c242833d0902 0x26aa014c0230016) (w 0xa4015c00b08b2 0xb4c390400f801e 0x28f41ee80ad0fbe 0x1c942e38451049e))) (q (q (w 0x59c38b40298e16 0xcf41df80291496 0x8c0058487090a 0x3e007802b0026) (w 0xcf4007801d0e0d 0x4c0058487090a 0x4c01381190056 0x2c2438485067a)) (q (w 0x2c2408700801f 0x10d4398400b801e 0xe5c4ff800b092e 0x3c260871a801f) (w 0x212007c1190016 0xda42a682e50b06 0x8e09684ce803b 0x1122013c1250221)))) (q (q (q (w 0xbc2014c47b08fe 0x58c04a402b8a96 0x96c0c4402d8216 0x2fc0db40358492) (w 0x1060628216806f 0xa2022c99d0295 0x28e2014c47f0686 0x8a026c00d01aa)) (q (w 0x1fda011c4b30b96 0x15cc2b880590a8a 0x6dc43d815880a3 0xa0a02cc0bf11de) (w 0x2ae408080590356 0x18f40cf4059824e 0x112c1d5875080c3 0x129c23384ac80cb))) (q (q (w 0x1c9c00a874880e7 0x1f6213824080f7 0x25ec07e853504ed 0x1a2402883850cf2) (w 0x4618c80110d16 0x8e38280230e05 0x85429385290256 0x14637c825101ae)) (q (w 0x1524015893b0f55 0x1d433881510696 0x80418740758b6e 0x16dc44880f908f2) (w 0xd2a03fc5e50ba2 0x1fc13f820d0056 0xd8c44689a3079a 0xedc2c7402b8bca))))) (q (q (q (q (w 0x844059868d0076 0x1d40158249006a 0xd8c2e885b7026a 0x1e00380ed0bca) (w 0x1bfc015c00b0e11 0xee23d833c806b 0x24f422e84730d11 0x1e0a03ac1210426)) (q (w 0xb3203fc12d0966 0x54c5a240818026 0x4c39840838a9e 0xd8c1068372810b) (w 0x150c27f8a57167e 0x72a043c5e50b6e 0x14e128852900a6 0x98c01f83c70211))) (q (q (w 0x11ec014403f8bc2 0x1be2014c14309ce 0x1c0a047c7070072 0x1bfc478808f09ea) (w 0xb40b180888127 0x24c01a402d824e 0xd0409740898e02 0x171414586990172)) (q (w 0x4b437e80fb0e0e 0x23a049c0290966 0x224014809305f2 0x1c0401a87050dfe) (w 0xcc07d87068053 0x51c0a740898052 0x1be40b18ad911de 0x1c04051806f0272)))) (q (q (q (w 0xccc37e80290112 0x240c02940898052 0x14e1f480a90e06 0xa41998089010a) (w 0x48c45a86ba8127 0x1bec0e5805903b2 0x18f4404806107b2 0x2a43848703024e)) (q (w 0xcc1f489030df2 0x1c041998089010a 0x18202cc0930052 0x46c0804061824e) (w 0x162044c63d024e 0xa62049c029031a 0x2560898125109a 0x13c03588870d75))) (q (q (w 0x1fcc15a809501ce 0x94402880ad05de 0x12dc054805501be 0x172c01984b3025a) (w 0x16400a87010516 0x392027c02907d2 0x13c201bc0e1006e 0x8a024c1470092)) (q (w 0xbbc56c814d0a7e 0xdc02488ef01ba 0x1c2409380890bba 0x12cc09684b70df2) (w 0x1c040198093009e 0xa41f48059002a 0x1c1401483e90386 0x57c16780768047))))))) (q (q (q (w 0x1bfc09c82fb0336 0x10ec0f486fa8053 0x8c02d84d90046 0x126019870709b2) (w 0x29c1f0404f806a 0xefc182805191de 0x18c01140598b8e 0x124014804f09b2)) (q (w 0xa400987088053 0x1bf41f887068093 0xa426c802302ae 0x34458140498092) (w 0xbec37e815f056a 0xa4024800f0272 0x1c8a014c4d90046 0x9440148023002e))) (q (w 0x1bec1288042802f 0xa437c8017038e 0x4dc01040178152 0x219c26387b700f2) (w 0x58412e8529095e 0xa438a87170366 0x5418680330796 0x21802e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,666601471106318388),(2,4612235514761699729478),(3,314474552747731728213809209385),(5,2089175),(7,118211728703585),(8,11419297427188972630412632392246229275133916782645),(9,2089172),(10,15369674953),(11,7896107289032117362728),(12,4949482416688061493138746183426100),(13,1581108),(14,4685936918815461417001),(15,9195020328),(16,64685390527097022622113832),(17,56081535901736),(18,524340),(19,123705125642280),(20,15502581800),(21,1761406),(22,1013428127954116648),(23,134153036259380),(24,5839167529),(25,16980287575),(26,1032278),(27,117108727005224),(28,139103322169537),(29,1013432526134952140),(30,16911966249),(31,9371986446867557441737),(32,125908511531141),(34,2576158206761113263406213667029031),(37,468430992605634639),(38,9076766473647597699204),(40,9002970490148605648993),(41,1026937818867834933),(42,14295007304),(43,68727262158913),(44,9335092951022750916705),(46,7933059333877411152004),(48,1148541614333436097),(50,9408852904619776942225),(51,9195003944),(54,9003042489464432959505),(55,13490004008),(56,1044926384022028328),(57,9445881507354093289617),(58,1824027674583572545),(59,1040449724912550020),(61,1144031411797000264),(62,563003285842878537),(63,9335115477818054836264),(64,139102583947390),(65,38387748672796864155082793),(66,14228111444),(67,69827377815605),(69,8523849829),(70,7859164237102091927653),(71,123709487546432),(72,6912925781),(76,76170850062924568141922344),(77,1098996520873787461),(80,69823915254531130474790952),(81,109959686316085),(84,1753212),(87,1098981675722113076),(90,7858875982535073374249),(99,14295408692),(101,76775866352537745550262422),(103,1040449725382860996),(109,563010433339367465),(111,1638505),(127,141302345416897),(133,968391030826131496),(134,69825498456105),(135,1130521714037350462),(138,29140078370836),(148,1008911879714799656),(150,128108608659496),(152,128108474212392),(156,128108608430120),(158,96218475716648),(159,127005338427432),(160,125905154768936),(164,8322211925),(170,122060220711091),(172,792724804889280552),(174,128108541542441),(181,4362510377),(184,7858875989132344860732),(186,1144041314314805449),(187,1031442526463107124),(189,125906027847732),(191,103363018915880),(192,7859213776699468972072),(193,1044931881580167208),(197,8560325168284608544808),(203,8523620417),(205,1040449725718405255),(208,1098995421161267333),(209,9445881507353288368321),(212,572014334193418278),(220,4353900032386247565359),(222,14363033704),(225,1753300),(227,15436677225),(229,7858979576871576707132),(231,69827377815639),(237,571992889958408224),(244,6510313545),(248,1837537374222688337),(259,12550823988),(270,9999908916),(271,134151425646644),(273,103365100077108),(276,1098976176620339252),(279,572025879535648872),(281,37782363340203724858834988),(300,125357211328576),(309,1148541614937571521),(310,67625804152854),(317,117110606282804),(342,9371513496330056687701),(354,1040455223410835663),(357,1040453574142902404),(373,1071983720276877513),(375,1031448024021835924),(379,8560329696078257004680),(384,1842040971433844782),(386,127008023134343),(387,53332488560705),(401,139653010940109),(423,69827377856572),(430,69827377856604),(467,135800693096500),(489,118210990178356),(492,16911933493),(499,9445872501804441968788),(505,68726724976693),(510,122060220711062),(516,572014334193483838),(526,123709756710964),(532,3579087227949844643884),(542,116009483796532),(586,1013427027905683604),(588,76473782561664169179316385),(589,1013427027905683508),(606,15436791927),(621,139103053717710),(627,127008492937348),(638,968387732828618887),(642,16980549684),(643,16443416628),(644,16443547700),(645,120960574963764),(650,117112082825268),(661,1153060604707446836),(662,139100905914420),(665,222105711386670),(700,68725651431484),(721,1139534415213010996),(742,968391031362986036),(743,120960709206068),(765,314466089750377500406322790441),(782,463922444504735766),(788,1040453574143418569),(804,53332622876704),(807,68727664713781),(811,2140029502325107515398),(815,8523358249),(853,7268503610982702424105),(963,127008023060627),(1001,69825901346878),(1006,69827377766453),(1012,8523358256),(1028,15301845101),(1029,53332488560672),(1030,35738288988192),(1040,468427692459999300),(1067,69827377684545),(1079,1040455223679312073),(1095,121504558719036),(1102,463918595878494230),(1134,16911966269),(1140,8523849825),(1141,69823350931488),(1143,14295408774),(1144,8523358261),(1148,17046183999),(1149,35738288914449),(1154,15302459497),(1155,16913301621),(1182,69825498669088),(1198,69826908004411),(1209,73752887671172173986431108),(1210,563013731270139949),(1212,4353900032388126400519),(1239,563007134804607024),(1289,522476937315917860),(1295,8389402711),(1315,53330676531248),(1322,1031448024156020871),(1340,123709689569425),(1351,463926291520200745),(1358,123709689569481),(1363,68725987065921),(1365,6510329941),(1366,8523620444),(1367,8523620437),(1392,2080887),(1397,15436906601),(1398,1144037465621504206),(1408,120960574890117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8400b801500a5 0x13944bc8656802f 0x25d42c1826d0372 0x10dc00283f30ae6) (w 0x12c41080110692 0x1c14174807d072e 0x9aa002c5b70052 0x227422c85790846)) (q (w 0xdc1ec80cd0c3a 0x1bec0028701024e 0x12f438281c70e12 0x5c01983cb0052) (w 0x4650f8700800b 0x42002c0050151 0x5c002870900c2 0x8a002c6ff0152))) (q (q (w 0x2a400288e9039e 0xac002c1c30dfe 0x5c47886f8802f 0x171c0d0805c802f) (w 0x11ac32486fd077e 0x1c2400b806f0232 0x142010c0050016 0x3c1df810b0b8e)) (q (w 0x2c38480170042 0x1f743844021800a 0x1c1c00280238016 0xb400b40218042) (w 0xa600280210e02 0x1794014864f0df9 0x1c240108701011e 0x1400580170516)))) (q (q (q (w 0xc941bb8aec800b 0xbec31482cf1602 0x1be40b58004802f 0xa603480768043) (w 0xff422c8aab0df9 0x1c0400a82fd01aa 0x1454787028057 0xca415a8705005b)) (q (w 0x17c17e802b02ba 0x26c016402b800a 0x1bf447780150b8e 0xd40438707155e) (w 0x1c04015870507d2 0x13f417582de8057 0xb2c06583230706 0x178400480d50336))) (q (q (w 0x2abc37e400985f6 0x1e1c00680170e02 0x2c01580090052 0x1c12004c3e9006a) (w 0x2401c8707010e 0x5e1f480350042 0x33c38188090d55 0x84145808f02ea)) (q (w 0x21bc54e80050016 0x142898009002e 0xf8405681148013 0x171c55684230852) (w 0x2c3848005077e 0x3e004800e802f 0x11ac4ae8083002e 0x23c3838701003a))))) (q (q (q (q (w 0x1457080210516 0x2437d800b0e12 0x2c38480870e0a 0x16400740178e0a) (w 0xa2c04787070e02 0x2c38480170042 0x139a00ec023001f 0x23bc02082ef0076)) (q (w 0x2d418282c50e06 0x3c00b8005077e 0x8c00386fc8047 0x1364002801d0e02) (w 0x1bec0058709002e 0x14289800f0012 0x44004c0a9000f 0x68a007c0070dfe))) (q (q (w 0x194222833d14f2 0x28c07f870900e6 0x1aec09380070dfe 0x15400a85cb00da) (w 0x8400780b50e06 0x1c0de80050012 0x260cb8700800f 0x160028513000d)) (q (w 0x24f403a85330bf5 0x15424b839103b6 0x136c1b084230242 0x1e00287070b9e) (w 0x5040c083a70099 0x5dc1df8015018e 0xc1c03d400f800a 0x2c2e78423000e)))) (q (q (q (w 0x7a43854007800a 0x6c2e78423000e 0x5425b8701000a 0x173c26d800f0b46) (w 0x1bfa003c0050e0e 0x1e00387070066 0x7c0ac804701c5 0x9c416c81a5001a)) (q (w 0x8a410f8515040e 0x14240638223087a 0x140a080070bfe 0x46002801a801f) (w 0x3e002801b001d 0xd428588dd111d 0x5600285ff004a 0x1c2ff803d0049))) (q (q (w 0x62a003c005001e 0x642007c00d00ce 0x14ac09e852d015e 0x1400f818300e2) (w 0x1c409f852c802f 0x34007806702fe 0x5e002821f002e 0x1401281970069)) (q (w 0x762318aa68037 0x7400381490df9 0x244050874c803b 0x20439882ad0e0e) (w 0x1c00983e9003a 0xc437e401d800a 0x94003801b003a 0x64111401b800a)))))) (q (q (q (q (q (w 0x6600280070a12 0x141200ec0050445 0x142834021800a 0xa600285088047) (w 0x1732015c0050439 0x142e7402d800a 0xe00280028063 0x31a01bc00504f5)) (q (w 0x141e94039800a 0xf6002849a8077 0x502020c0050839 0x140174043800a) (w 0x11e002821e805f 0x5ea024c00502fd 0x1404c404b800a 0x160028024809b))) (q (q (w 0x11c0988a55001d 0x62007c0430052 0x1fc09680170c22 0x13200bc0290086) (w 0x12c0064019800e 0xb841fe815501aa 0x188c22c858309c2 0x3a012c5430fa6)) (q (w 0x6c3808013007e 0x5c00c400f800e 0x1c1447c8024802f 0xd400780df002e) (w 0x10c023801315c2 0x141f480070052 0x1432f8708801f 0x3e0038013001e)))) (q (q (q (w 0x150c20480450351 0x1c00781c2802f 0x3401686fa800f 0xe409480d501a6) (w 0xc421181191016 0x1c0437f86fd021a 0x2abc388400f8df2 0x26008800f0012)) (q (w 0x1c1a007c0070e05 0x1c5a00cc0090066 0x65c386401b8066 0x2600481490032) (w 0x3a00cc5ad12e5 0x1c0400880090116 0x1bfc1df80148013 0x23ec09286ba802b))) (q (q (w 0x9f400486ff0076 0x12642734025822e 0x9c08780e50d92 0x12400680d5003e) (w 0x23ec475823f005e 0x26004827d0042 0x1fa412981e3002d 0x1bfc48288eb0012)) (q (w 0x1c08b827d0ba2 0x9f40128117101a 0x8cc37e40098e0e 0x152c2a4824504aa) (w 0xd74117834f002a 0x940048809120a 0x2a2004c005000e 0x2442b800907d2))))) (q (q (q (q (w 0x3601a8009800a 0x6200ac7070066 0x5e00380370092 0x5404281490069) (w 0x95c0b840158012 0x5427d80198b72 0x13ec0068001010a 0x1c22000c009001e)) (q (w 0x2bac00c40158012 0x1c01987070e8a 0x6409c82f68033 0xf4020833d153a) (w 0x15c380401980de 0x1c1c48380010032 0x600380130066 0x6619e8a9d05ed))) (q (q (w 0x600a80010019 0x1c0c482802b0395 0xcc383800104ae 0x5400983cb001a) (w 0x125400c4001800e 0x10401c813900de 0x400887188033 0x10ec001401f8012)) (q (w 0x6c00387130072 0x2c04280010e1e 0xe0088009003e 0x284c11f812b0039) (w 0x6438a85290396 0x1c4c2d982590072 0x6c38580070002 0x21400087110e1e)))) (q (q (q (w 0x2400f800b0006 0x23400b40038022 0x1c4c00d80230072 0x2c04280010e1e) (w 0xc288830d003e 0x600880070012 0x7c00083cb0025 0xe00480848003)) (q (w 0x72c18081c5148d 0x26bc06d803903e2 0x3401987070e06 0x40f685130e02) (w 0x144c000400b800e 0x2400580848003 0x18e401c83e68013 0x23740b8400b800e))) (q (w 0x241c3838001001e 0x5400480070016 0x61e580050006 0x80130029) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h44 h56 h60 h64 h76 h78 h91 h92 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1242 57),(R Z2220 u108 108),Z3178⟩,⟨(R (R Z350 u69 69) u79 79),(R u15 Z1573 15),Z2414,Z3645⟩,⟨(R (R u14 Z695 14) u142 142),Z1808,(R u56 Z2653 56),(R (R Z4056 u27 27) u91 91)⟩,⟨(R Z1040 u92 92),(R u101 Z1997 101),(R u57 Z2922 57),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),Z1332,Z2325,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z437 65),Z1646,Z2481,Z3811⟩,⟨(R u14 Z793 14),Z1851,(R (R Z2695 u120 120) u124 124),Z4106⟩,⟨(R u21 Z1085 21),Z2042,(R u121 Z2938 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,(R u14 Z2348 14),(R (R Z3311 u120 120) u124 124)⟩,⟨Z495,(R Z1734 u33 33),(R Z2563 u178 178),Z3907⟩,⟨Z924,(R u37 Z1906 37),Z2806,Z4139⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),(R u57 Z2955 57),(R u21 Z1141 21)⟩⟩,⟨⟨Z177,Z1527,Z2387,Z3496⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1765,(R Z2615 u179 179),Z4032⟩,⟨Z981,Z1958,(R u56 Z2862 56),Z981⟩,⟨Z1190,(R Z2166 u108 108),(R u121 Z3039 121),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),(R u37 Z2284 37),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z377 u136 136),(R (R Z1605 u79 79) u91 91),(R Z2430 u79 79),Z3663⟩,⟨(R u15 Z735 15),(R Z1814 u97 97),(R u56 Z2660 56),(R (R Z4064 u27 27) u91 91)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,(R u57 Z2926 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1338 u92 92),(R u14 Z2333 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R Z1653 u92 92),Z2485,Z3824⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1868 u108 108),(R u56 Z2764 56),Z4115⟩,⟨(R u85 Z1106 85),Z2050,(R u121 Z2942 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1507,Z2361,Z3318⟩,⟨Z505,Z1750,Z2579,Z3911⟩,⟨Z929,(R u37 Z1911 37),(R u56 Z2814 56),Z4147⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),(R u121 Z2979 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1539,(R u15 Z2391 15),Z3505⟩,⟨(R u15 (R u14 Z619 14) 15),Z1773,Z2627,Z4038⟩,⟨Z990,(R u37 Z1969 37),(R u56 Z2875 56),Z990⟩,⟨(R u56 Z1195 56),Z2170,(R u57 Z3112 57),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1294,(R u101 Z2304 101),Z3199⟩,⟨Z401,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R u15 Z748 15) u143 143),Z1822,(R u60 (R u56 Z2664 56) 60),Z4070⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2022,(R u121 Z2930 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1452 21),Z2340,Z3260⟩,⟨(R u14 Z466 14),(R Z1657 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3870⟩,⟨Z897,(R u37 Z1875 37),(R u56 Z2768 56),Z4123⟩,⟨(R u85 Z1110 85),(R Z2061 u120 120),(R u60 (R u57 Z2947 57) 60),(R u85 Z1110 85)⟩⟩,⟨⟨Z151,Z1513,Z2372,Z3325⟩,⟨(R u15 Z530 15),Z1754,Z2590,(R (R Z4018 u27 27) u91 91)⟩,⟨Z936,(R u101 Z1933 101),(R Z2832 u53 53),Z936⟩,⟨(R u85 Z1166 85),(R (R Z2138 u44 44) u170 170),(R u60 (R u57 Z3000 57) 60),(R u85 Z1166 85)⟩⟩,⟨⟨Z190,(R Z1550 u78 78),(R u15 Z2398 15),Z3525⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1787 u33 33),Z2644,Z4042⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1974 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u56 Z1202 56),(R (R Z2194 u44 44) u171 171),(R Z3129 u53 53),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1311 u28 28) u154 154),(R u101 Z2316 101),Z3208⟩,⟨(R u1 Z408 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2465,Z3765⟩,⟨(R u15 (R u14 Z781 14) 15),(R (R Z1843 u44 44) u164 164),Z2676,Z4078⟩,⟨(R u21 Z1080 21),Z2029,(R u121 Z2934 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R u14 Z2344 14),Z3293⟩,⟨(R u14 Z478 14),Z1726,Z2547,Z3901⟩,⟨(R Z908 u17 17),(R u101 Z1891 101),Z2796,Z4131⟩,⟨(R u21 Z1130 21),(R u57 Z2074 57),(R u57 Z2951 57),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z165 u12 12),(R u14 Z1517 14),Z2382,Z3352⟩,⟨(R u76 Z592 76),Z1758,Z2594,Z4024⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1939 101),Z2852,(R (R Z962 u17 17) u27 27)⟩,⟨Z1182,Z2150,(R u57 Z3011 57),Z1182⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u15 Z1561 15),(R u15 Z2402 15),Z3635⟩,⟨(R u14 Z684 14),Z1798,(R u56 Z2648 56),(R (R Z4050 u27 27) u91 91)⟩,⟨Z1031,(R u101 Z1987 101),(R u57 Z2917 57),Z1031⟩,⟨Z1222,Z2214,(R u121 Z3143 121),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1245 57),(R Z2221 u108 108),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R Z352 u69 69) u79 79),Z1583,Z2416,Z3649⟩,⟨(R u15 Z728 15),Z1810,(R u60 Z2656 60),(R (R Z4057 u27 27) u91 91)⟩,⟨(R Z1041 u92 92),(R u101 Z1998 101),(R u57 Z2923 57),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1335 u92 92),Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z440 65),Z1647,(R Z2482 u108 108),Z3816⟩,⟨(R u76 Z820 76),(R Z1865 u108 108),(R (R Z2698 u120 120) u124 124),Z4107⟩,⟨(R u85 Z1103 85),Z2044,(R u121 Z2939 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1503 14),(R u14 Z2349 14),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u76 Z499 76),(R Z1735 u33 33),(R Z2565 u178 178),Z3908⟩,⟨Z925,(R u37 Z1907 37),(R u56 Z2811 56),Z4140⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R u57 Z2956 57),(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1530,Z2388,Z3498⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1770,(R Z2616 u179 179),Z4033⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1959 37),(R u56 Z2863 56),(R (R Z983 u81 81) u91 91)⟩,⟨(R u56 Z1191 56),(R Z2167 u108 108),Z3105,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),(R u37 Z2287 37),(R Z3183 u190 190)⟩,⟨(R Z378 u136 136),Z1606,(R Z2432 u79 79),Z3665⟩,⟨(R u15 Z736 15),(R Z1817 u97 97),(R u60 Z2661 60),Z4067⟩,⟨(R u85 Z1060 85),Z2016,(R u57 Z2927 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1339,Z2335,Z3245⟩,⟨Z455,(R Z1654 u92 92),(R Z2486 u108 108),Z3854⟩,⟨Z883,(R Z1869 u108 108),(R u56 Z2765 56),Z4116⟩,⟨(R u85 Z1107 85),Z2052,(R u121 Z2943 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1510 14),Z2366,Z3319⟩,⟨(R Z510 u78 78),Z1751,Z2586,Z3916⟩,⟨(R Z930 u81 81),(R u37 Z1912 37),(R u56 Z2815 56),Z4152⟩,⟨(R u85 Z1157 85),Z2117,(R u121 Z2980 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1541,(R u15 Z2392 15),Z3506⟩,⟨(R u15 (R u14 Z621 14) 15),Z1774,Z2641,Z4039⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u56 Z1197 56),(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1305,(R u101 Z2310 101),Z3205⟩,⟨Z403,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z777,(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2665 56) 60),Z4071⟩,⟨Z1076,(R u56 Z2023 56),(R u121 Z2931 121),Z1076⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1456 21),Z2341,Z3261⟩,⟨Z469,(R Z1658 u92 92),(R u121 Z2516 121),Z3871⟩,⟨Z898,(R u37 Z1879 37),Z2770,Z4124⟩,⟨(R u85 Z1111 85),Z2064,(R u60 (R u57 Z2948 57) 60),(R u85 Z1111 85)⟩⟩,⟨⟨Z157,(R u14 Z1514 14),(R Z2377 u78 78),Z3327⟩,⟨(R u76 Z542 76),Z1755,Z2591,Z4019⟩,⟨Z943,(R u101 Z1934 101),Z2849,Z943⟩,⟨(R u85 Z1168 85),(R (R Z2140 u44 44) u170 170),(R u60 (R u57 Z3001 57) 60),(R u85 Z1168 85)⟩⟩,⟨⟨(R u14 Z264 14),Z1553,Z2399,Z3560⟩,⟨(R u14 Z677 14),(R Z1788 u33 33),Z2645,Z4043⟩,⟨Z1018,(R Z1983 u167 167),(R (R (R u56 Z2885 56) u64 64) u184 184),Z1018⟩,⟨Z1213,(R (R Z2195 u44 44) u171 171),(R u121 Z3132 121),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1312 u28 28) u154 154),(R u101 Z2317 101),Z3209⟩,⟨(R u1 Z420 1),Z1635,Z2471,Z3769⟩,⟨(R u15 Z786 15),(R (R Z1844 u44 44) u164 164),Z2677,Z4103⟩,⟨(R u21 Z1081 21),(R u56 Z2030 56),(R u121 Z2935 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R u14 Z2345 14),Z3294⟩,⟨Z479,Z1727,Z2551,(R (R Z3902 u27 27) u91 91)⟩,⟨Z920,(R u101 Z1895 101),Z2797,Z4132⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),(R u57 Z2952 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1518,Z2383,Z3488⟩,⟨(R u76 Z602 76),(R Z1760 u97 97),Z2606,Z4025⟩,⟨Z968,(R u101 Z1940 101),(R (R Z2853 u117 117) u120 120),Z968⟩,⟨Z1187,Z2161,(R u57 Z3013 57),Z1187⟩⟩,⟨⟨(R u15 Z308 15),Z1562,Z2409,Z3639⟩,⟨(R u14 Z689 14),Z1799,(R u60 Z2649 60),(R (R Z4053 u27 27) u91 91)⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),(R u57 Z2918 57),(R Z1036 u92 92)⟩,⟨Z1225,(R Z2217 u108 108),(R u121 Z3144 121),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1256 u17 17) u27 27),Z2222,(R (R Z3180 u64 64) u190 190)⟩,⟨Z359,Z1588,Z2420,Z3651⟩,⟨(R u15 Z731 15),Z1811,(R u60 (R u56 Z2658 56) 60),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),(R u57 Z2924 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u92 92),Z2330,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1648,(R Z2483 u108 108),Z3817⟩,⟨(R u76 Z821 76),(R Z1866 u108 108),(R (R Z2699 u120 120) u124 124),Z4112⟩,⟨(R u85 Z1104 85),Z2046,(R u121 Z2940 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1504,Z2356,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u76 Z500 76),(R Z1737 u33 33),(R Z2567 u178 178),Z3909⟩,⟨Z926,(R u37 Z1908 37),(R u56 Z2812 56),Z4141⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u121 Z2977 121),(R u21 Z1144 21)⟩⟩,⟨⟨Z180,Z1533,(R u15 Z2389 15),Z3500⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1771,(R Z2618 u179 179),(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1960 37),(R u56 Z2869 56),(R (R Z988 u81 81) u91 91)⟩,⟨Z1193,Z2168,(R u57 Z3106 57),Z1193⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,(R u37 Z2290 37),(R (R Z3184 u64 64) u190 190)⟩,⟨Z399,Z1608,(R Z2434 u79 79),Z3666⟩,⟨(R u15 Z743 15),Z1818,(R u60 Z2662 60),Z4068⟩,⟨(R u85 Z1062 85),(R u56 Z2017 56),(R u57 Z2928 57),(R u85 Z1062 85)⟩⟩,⟨⟨Z87,(R Z1340 u92 92),(R u14 Z2336 14),Z3258⟩,⟨Z459,(R Z1655 u92 92),(R Z2487 u108 108),Z3866⟩,⟨Z894,(R Z1870 u108 108),(R u56 Z2766 56),Z4117⟩,⟨(R u85 Z1108 85),Z2055,(R u121 Z2944 121),(R u85 Z1108 85)⟩⟩,⟨⟨Z139,Z1511,Z2367,Z3321⟩,⟨Z512,Z1752,Z2588,Z3917⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),Z2823,Z4153⟩,⟨(R u85 Z1158 85),Z2124,(R u121 Z2981 121),(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1544,Z2394,Z3521⟩,⟨(R u15 (R u14 Z622 14) 15),Z1782,Z2642,Z4040⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1971 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u56 Z1200 56),(R (R Z2192 u44 44) u171 171),(R u57 Z3118 57),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1309 u28 28) u154 154),(R u101 Z2311 101),Z3206⟩,⟨Z404,(R (R Z1630 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u15 (R u14 Z779 14) 15),(R Z1841 u164 164),(R u56 Z2666 56),Z4072⟩,⟨(R u21 Z1077 21),(R u56 Z2025 56),(R u121 Z2932 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1464 21),(R u14 Z2342 14),Z3262⟩,⟨(R u14 Z476 14),Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3872⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z4125⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),(R u60 (R u57 Z2949 57) 60),(R u85 Z1112 85)⟩⟩,⟨⟨Z160,Z1515,(R Z2379 u78 78),Z3328⟩,⟨(R u76 Z547 76),Z1756,Z2592,Z4022⟩,⟨Z946,(R u101 Z1936 101),Z2850,Z946⟩,⟨(R u85 Z1169 85),(R (R Z2141 u44 44) u170 170),(R u60 (R u57 Z3002 57) 60),(R u85 Z1169 85)⟩⟩,⟨⟨Z285,(R u15 Z1556 15),(R u15 Z2400 15),Z3613⟩,⟨(R u14 Z678 14),Z1796,Z2646,Z4048⟩,⟨Z1019,(R u101 Z1985 101),(R u57 Z2915 57),Z1019⟩,⟨Z1216,Z2207,(R u121 Z3137 121),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u154 154),(R u101 Z2320 101),Z3210⟩,⟨(R Z429 u137 137),Z1636,Z2475,Z3773⟩,⟨(R u15 Z787 15),Z1845,Z2683,Z4104⟩,⟨(R u21 Z1082 21),(R u56 Z2031 56),(R u121 Z2936 121),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),Z2346,Z3300⟩,⟨(R u76 Z488 76),Z1729,Z2560,Z3903⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2802 u117 117) u120 120),Z4133⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z2953 57),(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u14 Z1519 14),Z2385,Z3491⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1761 u97 97),Z2610,Z4026⟩,⟨Z969,(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120),Z969⟩,⟨Z1188,(R Z2164 u108 108),(R u121 Z3036 121),Z1188⟩⟩,⟨⟨(R u15 Z317 15),(R u15 Z1563 15),Z2411,Z3641⟩,⟨(R u14 Z690 14),Z1800,Z2651,(R (R Z4054 u27 27) u91 91)⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R u57 Z2919 57),(R Z1037 u92 92)⟩,⟨(R Z1231 u120 120),(R Z2218 u108 108),(R u121 Z3150 121),(R Z1231 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1268 121),(R u37 Z2278 37),(R (R Z3181 u64 64) u190 190)⟩,⟨Z371,(R (R Z1600 u79 79) u91 91),Z2425,Z3661⟩,⟨(R u15 Z734 15),(R Z1813 u97 97),(R u56 Z2659 56),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R u57 Z2925 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1337 u92 92),Z2332,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z446 65),Z1652,(R Z2484 u108 108),Z3823⟩,⟨(R u76 Z822 76),Z1867,Z2753,Z4113⟩,⟨(R u85 Z1105 85),Z2048,(R u121 Z2941 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1506 14),Z2358,Z3317⟩,⟨(R u76 Z501 76),Z1749,Z2574,Z3910⟩,⟨Z927,(R u37 Z1910 37),(R u56 Z2813 56),Z4146⟩,⟨(R u21 Z1145 21),(R u121 Z2106 121),(R u121 Z2978 121),(R u21 Z1145 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1537,Z2390,Z3501⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1772,(R Z2619 u179 179),Z4035⟩,⟨Z989,(R u37 Z1961 37),(R u56 Z2872 56),Z989⟩,⟨Z1194,(R Z2169 u108 108),(R u57 Z3111 57),Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1293,(R Z2299 u173 173),Z3198⟩,⟨Z400,(R (R Z1627 u28 28) u160 160),Z2435,Z3668⟩,⟨(R (R u15 Z745 15) u143 143),Z1819,Z2663,Z4069⟩,⟨(R u85 Z1066 85),(R u56 Z2019 56),(R (R u57 Z2929 57) u185 185),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),(R u14 Z2339 14),Z3259⟩,⟨(R u14 Z465 14),Z1656,(R u57 Z2490 57),Z3868⟩,⟨Z896,(R u37 Z1873 37),(R u56 Z2767 56),Z4122⟩,⟨(R u85 Z1109 85),(R Z2060 u120 120),(R u121 Z2945 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u14 Z1512 14),Z2369,Z3322⟩,⟨(R u15 Z525 15),Z1753,Z2589,Z4017⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),Z2824,Z4167⟩,⟨(R u85 Z1159 85),Z2135,(R u121 Z2982 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1547 u78 78),(R u15 Z2395 15),Z3524⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1785,Z2643,Z4041⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1972 37),(R (R u56 Z2882 56) u184 184),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u56 Z1201 56),(R (R Z2193 u44 44) u171 171),(R u57 Z3124 57),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1310 u28 28) u154 154),(R u101 Z2313 101),Z3207⟩,⟨Z405,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u15 (R u14 Z780 14) 15),(R (R Z1842 u44 44) u164 164),(R u60 Z2667 60),Z4077⟩,⟨(R u21 Z1078 21),(R u56 Z2028 56),(R u121 Z2933 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),Z2343,Z3263⟩,⟨(R u14 Z477 14),Z1723,Z2541,Z3900⟩,⟨Z903,(R u101 Z1889 101),(R Z2778 u53 53),Z4126⟩,⟨Z1129,(R u57 Z2070 57),(R u60 (R u57 Z2950 57) 60),Z1129⟩⟩,⟨⟨(R Z163 u12 12),(R u14 Z1516 14),(R Z2380 u78 78),Z3351⟩,⟨(R (R Z564 u79 79) u91 91),Z1757,Z2593,Z4023⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1937 101),Z2851,(R (R Z957 u17 17) u27 27)⟩,⟨(R u85 Z1170 85),(R (R Z2143 u44 44) u170 170),(R u57 Z3010 57),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1557,(R u15 Z2401 15),Z3632⟩,⟨(R u14 Z683 14),Z1797,Z2647,Z4049⟩,⟨Z1027,(R u101 Z1986 101),(R u57 Z2916 57),Z1027⟩,⟨Z1219,Z2211,(R u121 Z3138 121),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1331,(R u101 Z2322 101),Z3211⟩,⟨(R u65 Z434 65),Z1642,Z2476,Z3774⟩,⟨(R u14 Z792 14),Z1847,Z2689,Z4105⟩,⟨(R u21 Z1083 21),Z2033,(R u121 Z2937 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R u14 Z2347 14),Z3306⟩,⟨(R u76 Z489 76),Z1732,(R Z2562 u178 178),Z3906⟩,⟨Z923,Z1905,(R (R Z2803 u117 117) u120 120),Z4134⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R u57 Z2954 57),(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u14 Z1520 14),(R u15 Z2386 15),Z3495⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1763 u97 97),Z2613,Z4027⟩,⟨Z972,Z1957,(R (R Z2856 u117 117) u120 120),Z972⟩,⟨(R u56 Z1189 56),(R Z2165 u108 108),(R u121 Z3037 121),(R u56 Z1189 56)⟩⟩,⟨⟨Z336,(R u15 Z1569 15),Z2413,Z3644⟩,⟨(R (R u14 Z692 14) u142 142),Z1801,(R u60 (R u56 Z2652 56) 60),(R (R Z4055 u27 27) u91 91)⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),(R u57 Z2921 57),(R Z1039 u92 92)⟩,⟨(R Z1232 u120 120),(R Z2219 u108 108),Z3158,(R Z1232 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

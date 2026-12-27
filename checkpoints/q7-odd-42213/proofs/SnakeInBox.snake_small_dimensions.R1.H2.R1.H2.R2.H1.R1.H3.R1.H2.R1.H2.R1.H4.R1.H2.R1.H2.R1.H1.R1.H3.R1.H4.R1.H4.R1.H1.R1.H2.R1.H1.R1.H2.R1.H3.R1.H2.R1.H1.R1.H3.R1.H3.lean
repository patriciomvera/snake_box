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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 123709085524113) (lf 141304291885280)) (node (lf 13490266249) (lf 1548349) (lf 139103053717709) (lf 15771762704)) (node (lf 6241345549) (lf 1153027620231053472) (lf 61029808136231) (lf 126456722931776)) (node (lf 1368103) (lf 8560226109437932765320) (lf 69826438291503) (lf 17046683755))) (node (node (lf 2483101701) (lf 4362477615) (lf 46734747664404) (lf 3309861)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 6376087639) (lf 14362001443)) (node (lf 6375858199) (lf 55531042021381) (lf 7047274537) (lf 1925187)) (node (lf 26940786647049) (lf 1679437) (lf 1007715) (lf 26940786647049))) (node (node (lf 4764803079) (lf 106114751733905) (lf 1794139) (lf 3162443)) (node (lf 46732801122309) (lf 69823350956079) (lf 53332690051153) (lf 11274838056)) (node (lf 15101075617) (lf 56630687899719) (lf 128108474212521) (lf 117661971955796)) (node (lf 1044931881915941000) (lf 6376005711) (lf 8523833435) (lf 1044931881915941000))) (node (node (lf 40133315338245) (lf 103366241058964) (lf 8389369947) (lf 3187075)) (node (lf 14429642887) (lf 35738289045536) (lf 6913040483) (lf 116560312827956)) (node (lf 29140078338053) (lf 8486466157489704943750) (lf 8389501005) (lf 126458870415456)) (node (lf 7315267629) (lf 5436465225) (lf 69827176546398) (lf 7315267629)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 5839167571) (lf 3187075)) (node (lf 112161729937549) (lf 4094124085) (lf 1135030266232471756) (lf 11275624488)) (node (lf 6241624097) (lf 581699) (lf 495453140528185382) (lf 139650862661696)) (node (lf 56627600613383) (lf 647245) (lf 140203773255855) (lf 56627600613383))) (node (node (lf 4630814725) (lf 3288703017) (lf 1761367) (lf 3162411)) (node (lf 3025491222364862709779) (lf 139101174472885) (lf 8523604055) (lf 15301640227)) (node (lf 270353) (lf 117111747322053) (lf 7047258185) (lf 16913031292)) (node (lf 468400752277356552) (lf 6241755205) (lf 811059) (lf 468400752277356552))) (node (node (lf 10134560903) (lf 434227) (lf 6376087635) (lf 3342667)) (node (lf 14295408773) (lf 8523341883) (lf 53332622934048) (lf 117659019165736)) (node (lf 303139) (lf 56630687883271) (lf 128108407095464) (lf 14227955796)) (node (lf 1417379) (lf 5302181903) (lf 68727732019261) (lf 1417379))) (node (node (lf 9731907719) (lf 4161159190) (lf 6510321741) (lf 3342715)) (node (lf 10805764233) (lf 141300197744829) (lf 59930162520101) (lf 126455917625396)) (node (lf 88255274378863047984037892) (lf 44535120453641) (lf 110016824868412175078228012) (lf 139653010145376)) (node (lf 11879686309) (lf 6510223437) (lf 572024230268092478) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 5839151123) (lf 3260675)) (node (lf 1187857) (lf 4362575925) (lf 6510338139) (lf 12886237248)) (node (lf 414364153214615564) (lf 1630403) (lf 1071984270166769830) (lf 14228676692)) (node (lf 127005338443943) (lf 1794253) (lf 7449976913) (lf 127005338443943))) (node (node (lf 10000375941) (lf 4362477609) (lf 47834259308566) (lf 3326251)) (node (lf 84672462880915) (lf 1564735) (lf 123710025162959) (lf 1925155)) (node (lf 6509830161) (lf 117111478853765) (lf 57731139051561) (lf 117661166649416)) (node (lf 97318121808009) (lf 14027432133) (lf 2072789) (lf 97318121808009))) (node (node (lf 11208417415) (lf 417811) (lf 14967070875) (lf 3228003)) (node (lf 188435) (lf 8523341871) (lf 141302345474257) (lf 11275165736)) (node (lf 1351843) (lf 118211393167559) (lf 876643) (lf 123159664394326)) (node (lf 1532079) (lf 14966989007) (lf 68727664902204) (lf 1532079))) (node (node (lf 9731907717) (lf 1531963) (lf 8389369941) (lf 98965710602256)) (node (lf 10067542152) (lf 106115557105825) (lf 486445941139456036) (lf 139650057355316)) (node (lf 125906229469349) (lf 468418346611163144) (lf 1135037413930401964) (lf 138553766936676)) (node (lf 15906218149) (lf 6510223377) (lf 140754603065534) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 1450033) (lf 46734814781461) (lf 3178761)) (node (lf 2951695242168969052172) (lf 8389140541) (lf 69825498701903) (lf 13422362659)) (node (lf 4228128791) (lf 55531042054213) (lf 7047274597) (lf 15033983072)) (node (lf 1384489) (lf 1925327) (lf 60480388137040) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 122060220711062) (lf 3293509)) (node (lf 46732801122323) (lf 4362592303) (lf 140202699579599) (lf 16912769148)) (node (lf 6510092321) (lf 8412670172895966150788) (lf 7047028777) (lf 13422649416)) (node (lf 1044931881915957412) (lf 14832738501) (lf 1745077) (lf 1044931881915957412))) (node (node (lf 1122313) (lf 32988906012692) (lf 68725987057755) (lf 3285391)) (node (lf 5838659591) (lf 139650796044462) (lf 1153045214564941984) (lf 105565196386356)) (node (lf 55528357437477) (lf 127008023109831) (lf 1941613) (lf 15772336214)) (node (lf 1053944579064430754) (lf 16040714439) (lf 16980353213) (lf 1053944579064430754))) (node (node (lf 110512261111941) (lf 8254906427) (lf 139103053766869) (lf 116557896908816)) (node (lf 483355) (lf 869299194305052832) (lf 1892455) (lf 116561118134336)) (node (lf 125905692565637) (lf 114912455614601) (lf 7449927727) (lf 138553901154406)) (node (lf 3288719399) (lf 123709085573265) (lf 141304359002337) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 1008921229322191048) (lf 141304291885248)) (node (lf 7379454313395251101828) (lf 35738222026805) (lf 1135030266232520916) (lf 138548129792016)) (node (lf 6241624091) (lf 1153027620096835744) (lf 495453140528414790) (lf 12885778496)) (node (lf 3154452519) (lf 1044945627757707400) (lf 110621361574202983892762670) (lf 17047576702))) (node (node (lf 4630585349) (lf 3288719377) (lf 50583239688212) (lf 3211559)) (node (lf 1204243) (lf 106115557187765) (lf 8523604059) (lf 14362632278)) (node (lf 6375858191) (lf 97926090784102505085681668) (lf 7047274569) (lf 1597547)) (node (lf 468400752277372964) (lf 5436448837) (lf 1007699) (lf 468400752277372964))) (node (node (lf 2617434119) (lf 864788446912544936) (lf 6376104027) (lf 3195211)) (node (lf 12147925139) (lf 8523358271) (lf 53332689952801) (lf 13087604776)) (node (lf 123708011454609) (lf 47833655336967) (lf 128108541542600) (lf 123159530176596)) (node (lf 483373) (lf 7449747535) (lf 8523833403) (lf 483373))) (node (node (lf 40134925950981) (lf 4228276247) (lf 53332555767885) (lf 3219847)) (node (lf 117657878806662) (lf 35738154827808) (lf 106993846205060452603936802) (lf 117659824472116)) (node (lf 55528894341157) (lf 1646665) (lf 8389500973) (lf 15033262176)) (node (lf 4094009381) (lf 44535523123217) (lf 69827176546366) (lf 4094009381)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 6107603027) (lf 3195139)) (node (lf 112161729912964) (lf 68723570860085) (lf 1826911) (lf 12080021539)) (node (lf 4093812749) (lf 680003) (lf 131407277777095) (lf 13422362691)) (node (lf 6912598055) (lf 12175328519692063703106) (lf 1144045712696983758) (lf 6912598055))) (node (node (lf 10000343173) (lf 4362477613) (lf 52232641470487) (lf 3195179)) (node (lf 10134659219) (lf 139101174472877) (lf 8523604047) (lf 15302156388)) (node (lf 532513) (lf 125907840344261) (lf 7047258153) (lf 17046683715)) (node (lf 97318121824421) (lf 7315497029) (lf 679987) (lf 97318121824421))) (node (node (lf 11208302727) (lf 3959857203) (lf 8255168603) (lf 3211601)) (node (lf 14295670933) (lf 516143) (lf 53332622835744) (lf 123156577386536)) (node (lf 319523) (lf 98530627489893313900199942) (lf 1925227) (lf 15772319828)) (node (lf 1532077) (lf 7449862223) (lf 68727731888189) (lf 1532077))) (node (node (lf 11342520455) (lf 3355754518) (lf 8389402717) (lf 9663963152)) (node (lf 87970997764232) (lf 106115691323553) (lf 55531981545509) (lf 12080472116)) (node (lf 88255274414894044026257412) (lf 468418346611163204) (lf 139104127590605) (lf 126459138850916)) (node (lf 12685025453) (lf 6510223433) (lf 141304358756543) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 102157552558725185994768402) (lf 3293443)) (node (lf 26940249612297) (lf 68723839311925) (lf 53332690001999) (lf 1597475)) (node (lf 2214813719) (lf 1613893) (lf 127558852591782) (lf 14362001475)) (node (lf 127004935774343) (lf 1925325) (lf 7449976881) (lf 127004935774343))) (node (node (lf 11074183301) (lf 3288670225) (lf 51682885550102) (lf 3178801)) (node (lf 1220629) (lf 4362592315) (lf 140202833862871) (lf 1335403)) (node (lf 6510092321) (lf 125907571875973) (lf 860233) (lf 123158724870216)) (node (lf 128104984289445) (lf 14832771277) (lf 2072757) (lf 128104984289445))) (node (node (lf 13355901063) (lf 1482805) (lf 122060556427418) (lf 3309923)) (node (lf 5838659603) (lf 140200686117051) (lf 123709890896033) (lf 15771959336)) (node (lf 1368227) (lf 127008023060679) (lf 1007723) (lf 125358687682646)) (node (lf 1925295) (lf 16040730831) (lf 68727664771132) (lf 1925295))) (node (node (lf 110510650499205) (lf 4228358203) (lf 8389369933) (lf 105562780467216)) (node (lf 10738647176) (lf 141300197728433) (lf 468429893160960036) (lf 12885450816)) (node (lf 125905424130181) (lf 468418346611146760) (lf 1957999) (lf 139653278580836)) (node (lf 12684992653) (lf 101553310987325458780586000) (lf 140754602934462) (lf 12684992653)))) (node (node (node (lf 873787397950718084) (lf 26941189333009) (lf 51132995510293) (lf 3178789)) (node (lf 114910844559497) (lf 4094074925) (lf 6510338127) (lf 13423108168)) (node (lf 6375612439) (lf 46734143692805) (lf 7047274597) (lf 15301640259)) (node (lf 26940786663461) (lf 1794243) (lf 60480388137008) (lf 26940786663461))) (node (node (lf 1105927) (lf 106114751783057) (lf 14899929238) (lf 3211591)) (node (lf 3556941829) (lf 532543) (lf 1008928926708973774) (lf 17046986878)) (node (lf 53330676293649) (lf 1630279) (lf 128108608659657) (lf 15772221512)) (node (lf 8560081976655523119240) (lf 14832738445) (lf 8523849851) (lf 8560081976655523119240))) (node (node (lf 40133315338247) (lf 29140413874196) (lf 6510321755) (lf 3309935)) (node (lf 712727) (lf 1581121) (lf 9445746397716005126304) (lf 12080144436)) (node (lf 29139809902597) (lf 127008023044231) (lf 8389501029) (lf 138552827412566)) (node (lf 1417261) (lf 16040845519) (lf 1153060608667254972) (lf 1417261))) (node (node (lf 11342585993) (lf 4501284810151336230938) (lf 123709890928845) (lf 117657408552976)) (node (lf 12483518610) (lf 1153027620231151792) (lf 61029808365639) (lf 117660629778496)) (node (lf 6641602578041397330052) (lf 128106595147913) (lf 8523735119) (lf 139653412798566)) (node (lf 4228259887) (lf 123709085556937) (lf 141304359002305) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 4228243471) (lf 941365585509941392) (lf 141304157438144)) (node (lf 1155085) (lf 4362575931) (lf 1135030266232520908) (lf 139647641436176)) (node (lf 4093911061) (lf 1597507) (lf 495453140528414758) (lf 15772155968)) (node (lf 2751782919) (lf 1044949476249747592) (lf 140203773452495) (lf 139654889193596))) (node (node (lf 2483200005) (lf 35737416605737) (lf 121510330671253) (lf 3227943)) (node (lf 1543675923) (lf 139101174472891) (lf 69825364418639) (lf 15033172003)) (node (lf 423372451980984334) (lf 97926681079912863791333380) (lf 7047274537) (lf 1925315)) (node (lf 468396903785332744) (lf 6241787981) (lf 1007667) (lf 468396903785332744))) (node (node (lf 4764917767) (lf 797232803100295312) (lf 6241869907) (lf 3244363)) (node (lf 14295408787) (lf 516155) (lf 53332622934096) (lf 109962437656616)) (node (lf 123158188531856) (lf 56629748359175) (lf 128108541542568) (lf 125358553464916)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 114248139091603012690067514) (lf 10994736881380318609442))) (node (node (lf 40134926016521) (lf 4228177943) (lf 68725987057749) (lf 3277179)) (node (lf 10805764245) (lf 106115691421873) (lf 1876069) (lf 123157382692916)) (node (lf 55528894275589) (lf 44535120453701) (lf 68726792429645) (lf 15772418144)) (node (lf 7315234853) (lf 6510223439) (lf 69827176415294) (lf 7315234853)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 5704933395) (lf 3227907)) (node (lf 1140973575) (lf 8389107771) (lf 53332690034775) (lf 12080930868)) (node (lf 6241624085) (lf 811075) (lf 130857454854342) (lf 13423370312)) (node (lf 6912532487) (lf 1695949) (lf 1076488969238724782) (lf 6912532487))) (node (node (lf 11074084997) (lf 3288702993) (lf 51682885648454) (lf 3244331)) (node (lf 10403094675) (lf 1135012671898730668) (lf 123710025195735) (lf 15435874339)) (node (lf 794657) (lf 112713432342661) (lf 7047258185) (lf 17047249022)) (node (lf 97318121824393) (lf 5167947789) (lf 67076786634802) (lf 97318121824393))) (node (node (lf 13355786375) (lf 3557187603) (lf 4501428942933745877018) (lf 3277139)) (node (lf 954862087049461892) (lf 8523341871) (lf 53332488618016) (lf 125355600674856)) (node (lf 417827) (lf 98531217785703672605851654) (lf 893035) (lf 138552693194836)) (node (lf 1925293) (lf 6375989263) (lf 68726792364093) (lf 1925293))) (node (node (lf 13490004103) (lf 4161060886) (lf 68725718556749) (lf 10939924496)) (node (lf 87970997764232) (lf 141300197744817) (lf 59930162274341) (lf 15772057652)) (node (lf 99517413531813) (lf 3837283095438648967176) (lf 139104127393965) (lf 15301697636)) (node (lf 15906250925) (lf 53331750363153) (lf 140203773386943) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 1744981) (lf 3326211)) (node (lf 2951623176328392572936) (lf 4362575917) (lf 69825498701911) (lf 1335363)) (node (lf 4228128795) (lf 46734412161093) (lf 130857387475110) (lf 14362894422)) (node (lf 783718705347707014) (lf 1695939) (lf 7449747505) (lf 783718705347707014))) (node (node (lf 13221666949) (lf 4362477585) (lf 122609976533143) (lf 3178821)) (node (lf 3556941843) (lf 4362592315) (lf 140202833862863) (lf 1925283)) (node (lf 4362346513) (lf 125908377247941) (lf 860201) (lf 125357748158536)) (node (lf 128104984289417) (lf 15906513101) (lf 1876181) (lf 128104984289417))) (node (node (lf 13356032135) (lf 33538661720085) (lf 1810525) (lf 3342691)) (node (lf 5838659603) (lf 140200686117039) (lf 1153045214564942032) (lf 138549740404776)) (node (lf 1351717) (lf 118210990497927) (lf 1941739) (lf 126458199326806)) (node (lf 1532067) (lf 14027448463) (lf 563017030879117372) (lf 1532067))) (node (node (lf 11342520453) (lf 4094124083) (lf 123709890978005) (lf 13087408144)) (node (lf 10738630792) (lf 141300197728417) (lf 486445941139210276) (lf 13087801408)) (node (lf 99517413499013) (lf 114912455614661) (lf 8523735143) (lf 15435915366)) (node (lf 15906218125) (lf 123709085573321) (lf 1153061708313116862) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 50583239802948) (lf 3195173)) (node (lf 6493974569610265067656) (lf 68723570810925) (lf 8523620447) (lf 14227767331)) (node (lf 6375858209) (lf 55530236715013) (lf 57731273498665) (lf 15302418532)) (node (lf 22542605918217) (lf 1925339) (lf 60480119504944) (lf 22542605918217))) (node (node (lf 1543577607) (lf 106114751766697) (lf 14430027926) (lf 3227975)) (node (lf 5704425477) (lf 8523358271) (lf 1144037465621479630) (lf 98967321215016)) (node (lf 12953329809) (lf 47834058006599) (lf 128108608659625) (lf 138551887888456)) (node (lf 1044928033423917192) (lf 1695823) (lf 8389615707) (lf 1044928033423917192))) (node (node (lf 40134925950983) (lf 32988905898004) (lf 68725718605909) (lf 3342703)) (node (lf 5838659591) (lf 35738289143856) (lf 1153045214564843680) (lf 13087703092)) (node (lf 55528894308389) (lf 7896134315035445444742) (lf 7315693645) (lf 139652339056726)) (node (lf 3288703013) (lf 1712209) (lf 2089087) (lf 3288703013))) (node (node (lf 13490069641) (lf 12819341499) (lf 139103322218709) (lf 123154966773776)) (node (lf 14631256219) (lf 1153027620231151776) (lf 61029808365607) (lf 123158187999296)) (node (lf 8412490009117514285188) (lf 1044949476249747652) (lf 8523735087) (lf 16912449643)) (node (lf 7449485359) (lf 114912724066449) (lf 141304358772929) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 1008921229322190992) (lf 3162371)) (node (lf 95117487743109) (lf 68723839311931) (lf 1135028616763703500) (lf 11274616867)) (node (lf 6241394709) (lf 565315) (lf 468430992672604198) (lf 138551351017536)) (node (lf 6912548903) (lf 1044949476249731208) (lf 140203773452463) (lf 6912548903))) (node (node (lf 4630683653) (lf 26941055115281) (lf 120960574849172) (lf 3309863)) (node (lf 3422724115) (lf 106115557138605) (lf 6376054863) (lf 15033720928)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 860261) (lf 16912449603)) (node (lf 468400752277372936) (lf 7315529805) (lf 811091) (lf 468400752277372936))) (node (node (lf 4765048839) (lf 864788446912544912) (lf 8255152219) (lf 3293515)) (node (lf 12147925125) (lf 8523341883) (lf 436900847076114464) (lf 116559507521576)) (node (lf 1335331) (lf 56630687948871) (lf 128108541313192) (lf 126458065109076)) (node (lf 1433773) (lf 7449731143) (lf 2072701) (lf 1433773))) (node (node (lf 9740205138888510980100) (lf 4161159206) (lf 6510321749) (lf 3309947)) (node (lf 10134659209) (lf 106115691421857) (lf 59930162520133) (lf 125356405981236)) (node (lf 88253503491431971867082756) (lf 40136939708425) (lf 68726792429613) (lf 138553498501216)) (node (lf 7315365933) (lf 53331750395977) (lf 69826371108926) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 6107619411) (lf 3252619)) (node (lf 113261375774854) (lf 35738221977645) (lf 69825498701915) (lf 12885426211)) (node (lf 414348759649124364) (lf 1614019) (lf 130857454854310) (lf 14227767363)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 1144045712696787118) (lf 88859811084653856798556166))) (node (node (lf 13221568645) (lf 35737416572945) (lf 51682885648406) (lf 3309867)) (node (lf 10403111059) (lf 1135011022429913260) (lf 140202833862875) (lf 15436374118)) (node (lf 4362346513) (lf 125908377215173) (lf 7047258153) (lf 116561655005256)) (node (lf 128104984289447) (lf 7315628109) (lf 2072805) (lf 128104984289447))) (node (node (lf 11208351879) (lf 483379) (lf 14967087323) (lf 3318163)) (node (lf 1237015) (lf 1040447) (lf 123710025212113) (lf 126455112319016)) (node (lf 811043) (lf 98531217821735768159698950) (lf 909419) (lf 139652204838996)) (node (lf 1433763) (lf 14027448519) (lf 68727664902236) (lf 1433763))) (node (node (lf 110512261111943) (lf 34088216215574) (lf 6241820749) (lf 92368640737296)) (node (lf 10738647188) (lf 141300197744801) (lf 486445941139456068) (lf 138550545711156)) (node (lf 99517145063557) (lf 468414498119122952) (lf 1067481769849749676) (lf 15772450916)) (node (lf 12684992677) (lf 5436416017) (lf 140754603065566) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 51132995624981) (lf 3350935)) (node (lf 2951695233922430500872) (lf 68723839311917) (lf 6510338135) (lf 1597603)) (node (lf 6375612443) (lf 55530505183301) (lf 1908841) (lf 15033172035)) (node (lf 1035923583015338118) (lf 1794255) (lf 7315529777) (lf 1035923583015338118))) (node (node (lf 13221798021) (lf 91880723694654925561987088) (lf 14899929286) (lf 3227973)) (node (lf 5704425491) (lf 69823350956091) (lf 140202699612375) (lf 16912449571)) (node (lf 6509830161) (lf 8412670172896167502018) (lf 7047028777) (lf 126457259802696)) (node (lf 792726454291169416) (lf 14027432077) (lf 1876149) (lf 792726454291169416))) (node (node (lf 7305658333200028598407) (lf 32988906012708) (lf 53332555817045) (lf 3309933)) (node (lf 188423) (lf 105565935583406) (lf 1013431976714698912) (lf 139649252048936)) (node (lf 29140078370853) (lf 127007083520135) (lf 1958123) (lf 14362173526)) (node (lf 1925307) (lf 14966972615) (lf 68726725247036) (lf 1925307))) (node (node (lf 13490004101) (lf 4228341787) (lf 139103322218715) (lf 109960827043856)) (node (lf 221203) (lf 141300197630113) (lf 1062977070777794724) (lf 109964048269376)) (node (lf 125906229502117) (lf 128106595147973) (lf 7449927759) (lf 15772467302)) (node (lf 1433647) (lf 114912858284177) (lf 140203706269886) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 35737416622097) (lf 50583239802900) (lf 3227941)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 69825364451415) (lf 14228414548)) (node (lf 6375563287) (lf 55531042086981) (lf 860263) (lf 15436636262)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 59380607877168) (lf 26940786663433))) (node (node (lf 2617319431) (lf 106114751766673) (lf 122060220711062) (lf 3342663)) (node (lf 5704687637) (lf 4362592303) (lf 1843297) (lf 105564391079976)) (node (lf 15100813457) (lf 56630151028807) (lf 128108608430249) (lf 139651399532616)) (node (lf 1044931881915957384) (lf 5436465223) (lf 8389615675) (lf 1044931881915957384))) (node (node (lf 22541129293829) (lf 12685058197) (lf 6241869909) (lf 3252619)) (node (lf 14429642899) (lf 35738289143840) (lf 1153045214430625952) (lf 109963242962996)) (node (lf 55528088969221) (lf 8486430125394151096454) (lf 7315693613) (lf 125359358771296)) (node (lf 4094042157) (lf 53331750412361) (lf 69826438225983) (lf 4094042157))) (node (node (lf 110512261177481) (lf 12685107355) (lf 139103322218701) (lf 125353990062096)) (node (lf 6241345557) (lf 9445602264933595480224) (lf 56631493189671) (lf 125357211287616)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 69826438291535) (lf 16913358972)) (node (lf 4228243495) (lf 123709085556881) (lf 141304224555201) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7a2e2c5530b89 0x1e2609587878576 0x17923c5c3410859 0x1e3e167878d8b76) (w 0x10723c8c409085d 0x7623c9c5cf0b46 0x17923cac2d305aa 0x17f426f47978b46)) (q (w 0x1e6e25c84368f33 0x1e7628385a904d5 0x1e3a3cfc3410865 0x60c13347a1893a) (w 0x18b40b481c5059a 0x1834304860f0c36 0x178a3d1c0070c0e 0x2b407d47a58aea))) (q (q (w 0x1e9e2d28268815b 0x16ac21747a98bca 0x1eb612482688f57 0x102420f47af81b6) (w 0x1ece2dd85d28f63 0x10243dac0db0861 0x12c41a884388f6f 0x1eee27085028f73)) (q (w 0x16723dec5fd09b1 0xd5402b47bf8a3e 0x1f062d384f280af 0x10f23e1c3530a25) (w 0x16ec2f047c586a6 0x1f26124825a8f8f 0x17923e5c3550871 0x12cc3e547cd857a)))) (q (q (q (w 0x1f4611e81d88f9f 0x1a7c3a587950e9d 0x8400f87c88fa7 0x81410082668fab) (w 0x81619484268403 0x1f5e36380cb0d79 0x1f6639780cb0dbd 0x16cc3edc5b10dc1)) (q (w 0x18bc32786468fbb 0x6a3efc1c50716 0x185c31847e186aa 0x10242104631838a) (w 0x1f962d484f28fc7 0x1f9e1c183b10709 0x7623f4c48b0995 0xaf417047eb83d2))) (q (q (w 0x1fbe22884bc8fdb 0x1b623f8c7e90875 0x1f823f9c6e50282 0x50437c47e18622) (w 0x50437d47f58e86 0x50435347f78ea2 0x5440a981bc8ff3 0x1ff62ac85da8ff7)) (q (w 0x17923e5c4ad0f95 0x16ac21047ff8b82 0x18be31781c49003 0x179a401c45509bd) (w 0x64c0df48058aea 0x15d428148078a7e 0x1e5c217480989c2 0x11ac14f85d29017))))) (q (q (q (q (w 0x203e2ad85d6901b 0x99a408c07d01d9 0x16ac12c4813857a 0x205e32f860c902b) (w 0x70240cc0070c5a 0x206e2b881ed03e2 0xe2c00388170c89 0x20761248256902f)) (q (w 0x13c240fc65f0c89 0x92413348218b42 0x185630b86149047 0x107430bc5a709dd) (w 0x14ac0ae81a2904b 0x20a6204842c904f 0x208a415c5bb0b9d 0x2fc20f482d857a))) (q (q (w 0x96a418c467105f 0x14c4279483382aa 0xc6437b483582ba 0xfc426548378dfe) (w 0x20ee18c841c9073 0x1a41ec3dd0999 0x107a306c60f0c1a 0x1b9a307c25b0b56)) (q (w 0x174a41fc6df0632 0xeac2e748418526 0x21160c881d89087 0x211e17c82b10bc5) (w 0x21261f5853706e1 0x96240cc8190389 0x2104149884b8b4a 0x21361f5836a9083)))) (q (q (q (w 0x99a316c62d0389 0x168c2e7484f8b52 0x16842774851883e 0x1916322838a90a7) (w 0x174a42ac2a303b1 0x216620e88578b46 0xc6442dc52906d5 0x217e118882690bb)) (q (w 0x21861f583f10ced 0x1072431c5a50bc9 0x181c003486588c6 0x119c20f46078c12) (w 0x219e23384c88c13 0x1322434c4951051 0xaec136486b8916 0x21be124826a90db))) (q (q (w 0x173a438c5ab0861 0x122c21d48738ab6 0x21de2d285d290eb 0x119c3d8487984b2) (w 0x96243ec0bf10f7 0xdc243fc29f017e 0xaec411488187d6 0x1a1403d86d69107)) (q (w 0x2cc20f488581ea 0x222609684c8910f 0x222e2b1829d0ba1 0x10b2446c08101e9) (w 0xa9c42a488f8b46 0x2246189842690ab 0x13c2449c4a90f99 0x1ec244ac25b0b52)))))) (q (q (q (q (q (w 0x226605f889788e2 0x226e21885a70a05 0xc0417e823b10a9 0xc0c11f8794913b) (w 0x15d42f0489f85fa 0x228e238841e9143 0x912452c58703b1 0xc0417e820f03d6)) (q (w 0x229e258843683d7 0x982454c4ad086d 0x2152455c30303d2 0x1082456c2a90efe) (w 0x138428248af906e 0x16ec23885d29163 0x22d60aa82609167 0x163a45bc48709a9))) (q (q (w 0x16043ef48b987b2 0x169c28348bb8afe 0x22fe02580f2917b 0x140a460c4a90f1d) (w 0xfec26f48c38b42 0x200a463c47f118b 0xa7c459480387ba 0x232e2ad85d09193)) (q (w 0x13d2466c3dd09bd 0x12a43c248cf8ab6 0xac07748d18eb6 0x115421348d381e6) (w 0x235e1f7837291ab 0x10c246cc20b0601 0xc4c1bf48bd917a 0x2376254878c91b7)))) (q (q (q (w 0xb6015802d04c1 0x237e29c85250e6d 0x1faa470c3410861 0x13428947eb841a) (w 0x23962ba87c691c7 0x135a2a3c5150a8d 0x12a43c848e7890e 0x23ae1da84de91d3)) (q (w 0xdca30ac615000d 0xac417e48ed80ca 0x167a478c28111df 0xac446e48f387de) (w 0x23de119868491eb 0xe12156c1d10559 0x12cc21d48f986ae 0x23f62ba859a91f7))) (q (q (w 0x141a45ac2811169 0x16ec44948ff89c2 0x240611986829127 0x19da481c2330cf1) (w 0x122c26c49058466 0xaac15281d8920f 0x242e05f88a29213 0x1cf2486c5730a29)) (q (w 0xac42f9490f8532 0xe2c40f86369223 0x156c2b0881f864a 0x1cf418c87709227) (w 0x162e2ab858a922b 0x16321b0c31106c1 0xc441af458d8aae 0xd76188835c86bf))))) (q (q (q (q (w 0xce219bc30f066d 0x54c0ca4339861e 0x65e0a98196832b 0x15ba2c7c5570b1d) (w 0x15542b8456f8aaa 0x5f60a8817c8ae3 0x5fa0bdc15102f5 0x5443f5417f82a2)) (q (w 0x22e62ab88b88fd7 0x63a2b4c54d0ad1 0xc2c209418f8296 0xc9e18383268827) (w 0xd2a192c3070649 0xc241a7434b8612 0xd36184834c869f 0xc8a0b3c14902cd))) (q (q (w 0x153c2c14323860e 0x138e2a884e28b07 0x5aa0b4c14902d1 0x1bc403416b8292) (w 0x21b606d886c900f 0x222240dc5551035 0x1534489491788d6 0x22ee2a788ba9227)) (q (w 0x1a3d1c1490f45 0x182c00346138c26 0x1e30880068c17 0x712308c6290389) (w 0x19041c541c58c56 0x18ae321838a8c53 0xe2a320c6470715 0x1934209438b8c92)))) (q (q (q (w 0x190e32884e28827 0x138a323c65509c5 0x19942e244e38ca6 0x193633485c48c93) (w 0x18422e2c6670b89 0x198431446118cc2 0x1876331861c8c53 0x712305c6630c15)) (q (w 0x198c31541c58cc6 0x187e32f861e8c57 0x18da312c65f0c49 0x197c31e46378cbe) (w 0x190e32f86428c7b 0x18e2003c659000d 0x193c30946398c9e 0x190632786408c27))) (q (q (w 0x6a327c7250035 0xc3c00d4395872a 0x1946349801a861f 0x6a329c7230035) (w 0xc4400d4305860a 0xe3e1c7801a8623 0x6a1cdc39b0035 0x1c7400d46558d86)) (q (w 0x197e386801a8cb3 0x6a330c7110035 0x1ca400d46638dea 0x199e396801a8ccb) (w 0x6a334c7150035 0x1c6400d46938e3e 0x1b7636e801a8d87 0xe7a00dc6750035))))))) (q (q (q (q (q (q (w 0x1a5c1cf40198032 0x3e007839e8ceb 0x19d200ac015073d 0x1ad4327439f8d6a) (w 0x19460a386508c9f 0xc12329c6b30ca5 0x53c32343058d2a 0x138e0a784e28c8f)) (q (w 0x1952321c14f0c85 0x1aac32c46558d12 0x197e34d865e8cb3 0x198a330c69f0cc1) (w 0x1ae433246638d22 0x199e35d86668ccb 0x1a4a334c6a30cd1 0x1a9c36146758d5e))) (q (q (w 0x1a4e34686dc8d23 0x244a00dc66d0035 0x16a412d466d860e 0x1b0e0ae88948d2f) (w 0x13d236ec2bb0f5d 0x1f9412b46f582ba 0x92c40c470d82ba 0xccc1c3424d849a)) (q (w 0x1c5614882e28e23 0x1c6615d80db04d1 0x1c7625784b50029 0x96238fc2cf0f5d) (w 0xb0c16f47238492 0x1ba2394c2910e4b 0xb5a396c6df0682 0x1f962f785f3042e)))) (q (q (q (w 0x10cc20883430c19 0x12843204895885e 0x15d43744913894e 0x1dcc18c873e9233) (w 0x247611a82e09237 0x1dca48fc5270dcd 0x14cc39a49218a4e 0x149c3b849238a4e)) (q (w 0x249e2938744924b 0x23ca494c2990f11 0xa443c448f38a66 0x24b60ae82569257) (w 0x10f2497c8cb0b4a 0x85404e4931819e 0x18d4191420d841a 0x13c42d085ce9267))) (q (q (w 0x10342058816926b 0x24de1f58372902f 0x13ca49cc3e90999 0x2cc2d3826102aa) (w 0x10fa49dc423083a 0x8ec0ec493d8916 0xac417c41d9847e 0x24fe16782688477)) (q (w 0xe2a4a0c48f0ffd 0x22c24a1c3e507d2 0x12442644945830e 0xb8a4a4c45b128f) (w 0x153c2cd494b8462 0x195c2b4494d8a9a 0x102c20f45698c82 0x253e12882688caf))))) (q (q (q (q (w 0x250c4a3c457128d 0x254e22b841c92a3 0x1ff24aac48f0991 0x1e5c20f495788aa) (w 0x256e2d5826892b3 0x255249cc4631271 0xa54171495588b6 0x257e0c3850692bb)) (q (w 0x2586167849d0bcd 0x10f424580cf0f51 0xd443cd4963886e 0x5400c866292cb) (w 0x16941334967801e 0x25ae067843a92d3 0x199a4b6c18504d5 0x25be3c1800f002a))) (q (q (w 0x107a4b8c5fb0be5 0xb242f2497388aa 0x25de2e1849d12eb 0x25e62a6854f0b31) (w 0x5240a784f10d51 0x106620c85ac829f 0x17824bdc5750b31 0x156c277497d893a)) (q (w 0xc3438d872712ff 0x17443be4981860e 0x24d24c1c54d0aa6 0x13324c2c55b08ca) (w 0x126c265495192a2 0x173a4c4c943130f 0x93c2d6498b8aa6 0x263e165826c931b)))) (q (q (q (w 0x174a4c8c2bf05c1 0x265614689938b7e 0x265e0fd81fd0bc5 0x266618583070839) (w 0x265a4cdc91b0839 0x25a60fd81f912d2 0x10da4cec02709e9 0x1544278499f86a6)) (q (w 0x268e2d485069343 0x262a4d2c1fb04cd 0x5240d2498b8a9a 0xc7c41249a78296) (w 0xa1c4c949a98aca 0x26b642985ce9357 0x141a4d7c5650746 0x7e445849b1808a))) (q (q (w 0x138427849b383fa 0x108c18f8816936b 0x140a4dbc999083e 0x26c24dcc3c50796) (w 0xe8c19149b18086 0x26f615882669377 0x26724dfc4e109dd 0x153c2f0499d82be)) (q (w 0x16842f049c18aa6 0xadc2e185e49387 0x271e2d9877c938b 0x1d324e4c3af09dd) (w 0xd4c28649cb8b72 0x273e27089b0939b 0x17424d0c54d1341 0x274e2b389d183be)))))) (q (q (q (q (q (w 0xc3a4eac8530ba1 0x20844e949d7806e 0x105c2d649d38ace 0x276e01281a493b3) (w 0x3c00c80150cb1 0x277e30285f293bb 0x22b24e5c5b31395 0x275a456c2a90d72)) (q (w 0x1c144b349d782a2 0x27862e185e292cf 0x1e4a4f1c0190621 0x19124f2c3a3074e) (w 0x27a61a789e78c7a 0x6400780150cd1 0x102c20e49eb8eb2 0x9a42d287cc93db))) (q (q (w 0x27c6127826893df 0x1e124f9c3530709 0x11ac26449f5893a 0x1264247864093ef) (w 0x254e205895293f3 0x25be3c1801912dd 0x167a4fdc5730bcd 0xf3c20149fd8ab6)) (q (w 0x28061f684ca93ff 0x280e2ab85ef0f05 0x16b2502c3ed0cf1 0xa0442c4a0784c6) (w 0x156c4124a099276 0xd544f14a0b88ca 0xa5c17149e386a2 0x1f9c19c8382941b)))) (q (q (q (w 0x27be15e89ee941f 0x144c28682130329 0xe14017837c9423 0x285619c837c9427) (w 0x17cc2f782170b19 0x2866024837e942f 0x1cc19683fd06fd 0x286e1e9858e80e7)) (q (w 0xb8210fc21f1321 0x159427749919366 0xf7c4c349b3862e 0x26e64dc84ca943b) (w 0x99a50fc0470695 0x9aa510c2b90316 0xefc2814a23831a 0x26e64dc8a258786))) (q (q (w 0x10da4c8c2bf1321 0xa4c2e84a27896e 0x28ae1ec835e9453 0x14c1eb843506b9) (w 0x28be24b84c8945b 0x120e24483910905 0x1372244c13910cd 0xf5c1b04a3187ea)) (q (w 0x28ce06380f486c3 0xa9c4554a3580ee 0x2822455c5fd0f2a 0x156c4ea4a098632) (w 0xdba51cc319146f 0x1341af4a3b8632 0x28f621d843d0962 0x179a471c04b11c5))))) (q (q (q (q (w 0xa4c51b490d921a 0x28fe29386cc946f 0x132a520c5fb0be1 0x1c407a4a4387d6) (w 0x291e0938866948b 0x1332524c3f10b3d 0x1e3436a4a4b87e2 0x293e2458866949b)) (q (w 0x1e42528c4970f21 0x148c3674a5381b6 0x12744334a558d8a 0x3bc02480f494af) (w 0x3d417a826094b3 0xc9252dc02f006e 0x1ec252ec6070c6a 0x147c47e4a5f8166))) (q (q (w 0x298e09684ca94c3 0x290a532c1371485 0x29a60968a67893a 0x1332535c4970989) (w 0xfac2624a6d88ce 0x29c624b84ca94df 0x167a504c52d1411 0x15ec2f04a7387d6)) (q (w 0x29de2d986d494eb 0x29e6270851909e1 0x107a53dc5bb0bc5 0x99a53ec4430892) (w 0x260253fc14b029a 0x1c9a4c0c71b0a4e 0x17f42ff872b0b76 0x2662541c4d91503)))) (q (q (q (w 0x9242d64a8588ca 0x2a26186830b150f 0x20e24ccc4711331 0xc2c2104a8b8262) (w 0x1c3c36d80bf060e 0x2a3e2d885b3151b 0x22224c0c5c71301 0x2a4e2358a91892e)) (q (w 0xc1c184853306d5 0x26643874a958e16 0x21324ccc7270b72 0x2a5e18383090a66) (w 0xc34183852709dd 0xc2c18487b49533 0x2a662ad8a988f6b 0x33c54dc2bb0f59))) (q (q (w 0x1ed63da8712953b 0x1e2254fc17104c1 0xaec48e4aa18526 0x2a960d5850e9547) (w 0xc12553c4b50be9 0x962554c019001e 0x2ab605f8aab8522 0x21d42644aaf8492)) (q (w 0x2ace1a98a109563 0x2a0a55ac08101e1 0x284c50a4a838966 0x2ade1588268942b) (w 0x137255cc29f04b1 0x5040774abb87f2 0x2afe03d80ea957b 0x1f32560c22f05c1)))))))) (q (q (q (q (q (q (q (w 0x11ec2134ac38b76 0x10dc029843a958b 0x2b2609982e0958f 0x17242774acb8576) (w 0x2b3624a8ac28b93 0x1c2a567c0b304b1 0x9fc07d4ad1952e 0xc24483842c95a7)) (q (w 0x23ac2ed4ad58616 0x17fc0a084d891d7 0x2b660978aa295af 0x2ae256dc2990e45) (w 0xcac1bf4add8492 0x15d453d4adf87f6 0x37c06180b095c3 0x1ee43e5801495c7))) (q (q (w 0x1f2e49486f28f73 0x545544ae58282 0x2b9e09a82e29553 0x1ee2554c7211551) (w 0x1b4070835515be 0x2b7e54c87268f73 0x1c9a574c4ad08a5 0x16dc38d8a990b66)) (q (w 0x2bae15e82dc9533 0x17d2546ca991519 0x1c4a576c3d107a6 0x2a0e0a08ad51506) (w 0x1cac2dd85b10e4d 0x24ac3794a839506 0x2a0e5448a830de7 0x2a345418a810de5)))) (q (q (q (w 0x1bce54c86db1512 0x2a0e1ee83f51529 0x2a0c26e8a810f95 0x16ec39584b515ca) (w 0x11d423d87271552 0x2a3454486f308fa 0x2b72379ca990db6 0x1dc1bf47cb8166)) (q (w 0x2a0e0a084dc9503 0x924544c2bd04d1 0x8d41f7859c951b 0x2a661498256952b) (w 0x1fa241ec83d06fd 0xb3c4b14ad587e2 0x1c2c4b2872b06a2 0x1c2e3798717152e))) (q (q (w 0x13da38dc5b50e35 0x1c2c554472b82aa 0xb7a23cc48108f2 0x11e43da44818272) (w 0x3d223cc71b15be 0xd7c21b470b805e 0x11e420e870e8e37 0x11e6183830b08aa)) (q (w 0x1b6a3dac4650839 0x258e39389990f96 0x11e4213832f1301 0x1c9c542870f12c6) (w 0x1c5c56886f30e2e 0x49c3c344798de6 0x11e654784788de7 0x20ca09dc13b1239))))) (q (q (q (q (w 0x1b407948338166 0x260614882dc92c7 0x136a4ccc2b105b9 0x3c226dc48b07ba) (w 0x176a542c02f006a 0x4ac394427d84fa 0x2a3e04080f28e53 0x9aa54bc4b30bdd)) (q (w 0x643304aa98f56 0x2b463a58015001e 0x2b7e06180c70cc1 0x10c23e8c2390fa1) (w 0x109419c4ae58812 0x110c1c54339806a 0xb343ef4425875e 0x30430a4aef858e))) (q (q (w 0x119442c4af18172 0x2ba623b8ae890b3 0x2bce1fa83fb0029 0x6da57ac7ab04d1) (w 0x96257bc0330056 0x16ec406424d849a 0x3744b68168901b 0x18bc31686130c3e)) (q (w 0x95c0f285d695f3 0x11c2184afb853a 0x290a57ec0dd04d6 0xcec2194aff892e) (w 0x53e2ad814e9603 0x2c0e14c812b05bd 0x2c1606180c70ca1 0x24d2583c29905bd)))) (q (q (q (w 0x122c2174b098ab6 0x119c4444b0b8bee 0x119c24e8888961b 0x1a6455986ac961f) (w 0x145c34385390a4a 0x2c4e06d826a9623 0x1a86350814d0296 0x29fa3d4c2cf0f51)) (q (w 0xb3c1374a7f8576 0x15cc24585f4962b 0x2c660a08300962f 0x141258dc46b0999) (w 0x1d43284b1d8a4a 0x50407780f501be 0xbc40c881b6963f 0x5bc07a826110aa))) (q (q (w 0x51c06f865100ea 0x2c1453f868f0d62 0x2804335414786b6 0x3bc2458127027a) (w 0x2c1458f86a50876 0x1a640a38a7f0d1e 0x19aa0a3c35b06a6 0x16403280eb027a)) (q (w 0x52c13589a7019e 0x2c4453f868f029a 0x1a6458281470d0e 0x9aa0a3c35306b6) (w 0x52e0a6814b1262 0x52a328c46514dd 0x1ada0a3c6a1028e 0x1aa428d85b3029e)))))) (q (q (q (q (q (w 0x51e0a386ad0b6e 0x95c0a3829f0d15 0x51c3458149029a 0x53e03a80f48297) (w 0x1ff2335c0cf01dd 0x2fc12d46878502 0x51c345814d0292 0x5260598890828f)) (q (w 0x132a0a6c3d109bd 0x1a72345c48b07ba 0x23fa0a3c5b1028e 0xa044ab468f8a36) (w 0x1a7606f87c48d33 0x1ada350c47f11d5 0x1f220a3c14b028e 0xc34271414b8166))) (q (q (w 0x190e186864289c7 0xce2186c30d0c8d 0x32c56f43398772 0x191e28d88b08773) (w 0x1092352c51b139d 0x146440444258a9a 0x87e097821e8d53 0x296a2b4c54d0ad1)) (q (w 0x149c4bf46ad806a 0x1ade0ee89d28d63 0x2512404c22b1419 0x11b44d448918a3a) (w 0x23fe1d289ae91d7 0x283a498c46d13c9 0x1daa4a2c383006a 0x1f224abc5250a5e)))) (q (q (q (w 0x118c1c5497f82ba 0x237c52a49a788ae 0x20ec34c86f491bf 0x206234cc52d0e1a) (w 0x7ec13980a51362 0x9ac0d1825b04ae 0x51c0c382491046 0x68c0ef82569033)) (q (w 0x20660c382491032 0x92440c801f04b5 0x147440cc1a508f2 0x26a60ae84e1030e) (w 0x16b2448c8910a9e 0x3541318615061a 0x10bc3c683430682 0xc6c0a38479085a))) (q (q (w 0x102420e84090632 0x26be0b2825a84c7 0x17ba4e7c14714b9 0x61c13549d38bf2) (w 0x108457889a693cb 0x99a500c1471076 0x141213ac27304ea 0x213e0fe81fb109e)) (q (w 0x2772506c3410a05 0x37c33349dd8ede 0xf5c3f74a5581c2 0x3321ebc43d0876) (w 0x13323f7c0110012 0x15742774a5b88aa 0x29be2d3831714bb 0x273c1c5845d0839))))) (q (q (q (q (w 0x9aa53fc1470c2a 0x107256fc0d504a2 0x160a421c46d1086 0x7740b54b058406) (w 0x29160638a449623 0x2c7e06f80c301dd 0x1332590c14101e9 0x2c961f68b23826e)) (q (w 0x84c0db4b2788d6 0x2cae0968a429653 0x2cb624e84970eb9 0x36c25482cf1015) (w 0x208641088ca9017 0x229628a85571149 0xfc439d81d90ced 0x6400d4b2f87d6))) (q (q (w 0x2cc63408015001e 0x205a0a6c14d09b1 0x158420f84230636 0x1312599c1470b9a) (w 0x167259ac4450892 0x29d259bc1f90406 0x12bc4f54a758b46 0x17ec0a084d9118e)) (q (w 0x1bd259cc7310ea2 0x156c49a86c30836 0x15a259dc15d0a5e 0x15a62cc859d03c2) (w 0x10e2209c4490825 0x10e259ec05100aa 0x1f7a59fc049009a 0x13cc27883ab0abe)))) (q (q (q (w 0xd4c4544b41828e 0xb3c06d826c9687 0x170424f85e0968b 0x2d263d385e2968f) (w 0x1f7a5a5c63f0699 0x127e0a3849f094a 0x2d361ff83f9001d 0x2d3e26583a50991)) (q (w 0x181a45dc1471175 0x51c0034607828e 0x182e0a3860a800f 0x185240bc147102d) (w 0x51c3064615828e 0x184e0a386128c1b 0x18c2317c1470c5d 0x51c3164631828e))) (q (q (w 0x18460a386108c5b 0x22520e2c1470389 0x51c4db4895828e 0x1f7e0a387de936f) (w 0x932577c14715dd 0x51c578424d828e 0x51e0a38af895e3 0x63a57cc3df0fbd)) (q (w 0x12f2313c6130c4e 0x14ec4e644bd889e 0x2d4e309862e96a3 0x1b225aac0d9085d) (w 0x6da5abc75302ba 0xfb43414b5980f6 0x181c30c4b5b8e7a 0x5a430986208c33))))))) (q (q (q (q (q (q (w 0x2d7e1f5859c96bb 0x1a425b0c06b01e5 0x1d9400c800f002a 0x2d9630a838a96c7) (w 0x1194211825510ad 0x9ac2d4850496cf 0x57412d4b69830e 0x2db60a084de96d7)) (q (w 0x3b2422c1531089 0x15a5b7c0e1167e 0x15e0708b3d167e 0x95c12c802516b9) (w 0x764043809c96bb 0x5e427b409d80e2 0x17841e0859882f3 0x95427a4b718af6))) (q (q (w 0x2dce18c852d0842 0x21e25bac16304ad 0x3a5bbc471017e 0xc545b24b799406) (w 0x107405e80b716f7 0xd0c19e8409112e 0xcc4064842696fb 0x109c015837e96ff)) (q (w 0x2fc211402b8662 0x15542ed8b8188aa 0x2cec3bf4b838632 0x2cee17282ed1706) (w 0x9042028b8109bd 0xd8c18c8b3b0da6 0xbb417583990726 0x27343d887589677)))) (q (q (q (w 0x2e0e2ab853f1703 0x2e0c369815d0c1d 0x9240c0826e9707 0x12cc287875901b6) (w 0x1e3412287830a7e 0x137c3bf848b0802 0x2e0c22a85db09b2 0x15540e98557039a)) (q (w 0x1cec05f82ed0562 0x2cee17582e51676 0xbb4200897309bd 0x13da4b9c2eb017e) (w 0x9142108313154a 0x27343ac840912e6 0x155c0e6853b017e 0x2cec3b7855503a6))) (q (q (w 0x1e44059866a92e7 0x12cc4f54b858f62 0x122c3c68783170a 0x2e1626f84dd08aa) (w 0xe741cc8393080a 0x1dfc4b982eb0562 0xbb459d876f0b5e 0x2e1e06780f292e7)) (q (w 0x26c5c4c24904d2 0x1dfc4b98b850562 0xe4c59d876f0b5e 0xbac158839d0732) (w 0xa2c3ef409b85da 0x152c2be87b3091e 0x122c50183cb0e42 0x11942b08563098a))))) (q (q (q (q (w 0x280e0c0850e92e7 0x16bc4ee8549104e 0x2d7c2cf89730efe 0x1ad42ab8219165e) (w 0xe741cc839303ae 0x2d8c369873b05da 0x2cee1ce83930732 0xf1c2ae88171401)) (q (w 0x2d7c2cf805b00c2 0x1c842a5837310ba 0x1dfa030c31907da 0x2d7c2cf85af12e6) (w 0x2cc41f680610ede 0xbb410c8b3b0482 0xe741c9839916c6 0x18639d85330e76))) (q (q (w 0x1dfa4b9c465083d 0x155422a84650bb6 0x1dbc29d8b809403 0x18405f8a011706) (w 0xe4c2ab809b16c6 0xb94176839d0732 0x26e15887ae80c3 0x3ba59dc04d06b9)) (q (w 0x2e0613480cf0f96 0x1dfc17582b10492 0x186030874b0b62 0x2e0e29385b50edd) (w 0x26ec10186110c69 0x167c2cd80230836 0x209c0d486c309ea 0x24bc14e828b126a)))) (q (q (q (w 0x3aa27ac15d0ab6 0x208c067819d0296 0x52e02c824904d2 0x2a92413c15d0351) (w 0x14320d9c5570366 0x26ee2ab850f00aa 0x184552c5b90dd9 0x2cc451877e970b)) (q (w 0x16ac0aa82610b66 0x6bc36982670346 0x145c37682190302 0x16cc44b877e9717) (w 0x14c3ac80eb0166 0x2e2c28a835b009a 0x1bb415885571376 0x23341b54b8b8e96))) (q (q (w 0x282422a84650eca 0x277418c85b30efe 0xe641c9839d0b6e 0x2b92466c33b0e76) (w 0xdec1a98759170e 0xdee19d8517119a 0xdec28a81af0329 0x225a1bdc1d30aae)) (q (w 0x9843ac8b8d8166 0x65446681ab139a 0x155c1bd850f0a1a 0xb9417682eb03a6) (w 0x16cc3bf8b850e96 0x1bb42db89dd0a4e 0xe641c9839d00c2 0xb941758b851716)))))) (q (q (q (q (q (w 0x18f41a6406180c2 0xb451941ab8c8a 0x32c5c6874a86f7 0x28ce0c38266919b) (w 0x98e2dd849504c5 0x98407a81b102f9 0x1dfc1bd81cd119a 0x16dc17582e50b66)) (q (w 0x2e2e0c381a6970b 0x1b403586d311be 0x193c07080f300b2 0xdec5c289eb163e) (w 0xe741cc83930432 0x1843bb82e505d6 0x28ce1248a32970b 0x16c43bf4b8d8562))) (q (q (w 0x1b4c0358b88971f 0x1ddc17582b1171a 0x2e265c286ed00c2 0xd7a5c6c409105d) (w 0x37c079843d0102 0x11543a58b8d13d6 0xe641c985db0b62 0x2ae25c8c555073a)) (q (w 0x2e043bf4ab98166 0xbac15882491722 0x1bb403082e505da 0xb965c4864f170a) (w 0xbb607980ab01e9 0xac41728a330da5 0x2e1437680610eee 0x234c0678ab680c3)))) (q (q (q (w 0x1bb4124806105d6 0x12745b14061970a 0x2ade24e84c485cb 0x2d9e2328b670839) (w 0x16f420f82550ba5 0xf945b3881f0816 0x122c26283eb07d2 0x2d8c30084650bee)) (q (w 0x192c53e862a96cf 0x169c53f83f30172 0x15841e0804106d2 0x167428485050bc2) (w 0x1e0c2ba88fd0b76 0x155c5b384bf0bfa 0x152c1ce83990726 0x69c0ad877f0e42))) (q (q (w 0x61c376874b0346 0x8642db85b50b5e 0x244369852100c2 0x74c0e6876f048a) (w 0x3cc070864e86d3 0x16ec4be43f385da 0x17c43c1464b8aea 0x192e2ab864b12fb)) (q (w 0x192c5b3c5af0efd 0x2e0605f87228c97 0x2e1614082a90dda 0x11542e985bb12f9) (w 0x1dfc17e82810aae 0x2e262ab85f092fb 0x16ec2ce84db0bc1 0x25f45c487830aea))))) (q (q (q (q (w 0x50c17e8b850efe 0x1d2c290864b0eca 0x73412280610432 0xda4369876f03a6) (w 0x1f7a1b4c76f0b6a 0xcec34744db8ac6 0x25f6062864e8c97 0x2e162ab80610be1)) (q (w 0x141c02c833b0709 0xf745978187034e 0x13840eb86b50b3e 0x139427c85450a3a) (w 0x2d8c2fd877f0ab6 0xe741c983990bfa 0x8643698369170a 0x3d406483f28a0f))) (q (q (w 0x61c167826c970b 0x1645c54b91819e 0x11ac5c74b938da6 0x127443384c90e96) (w 0x8645c980f3024e 0x1e0c1b4851d1722 0x2e2a5c7c6d30a0e 0x25fc3764b918a3a)) (q (w 0x3d41f980b3018e 0xda436980590282 0x8645c787651722 0xe641ce89eb0da6) (w 0x2d121b4c3690726 0xda42838783030e 0x32459043698da6 0x155c0308a408a0f)))) (q (q (q (w 0x50415782fc968b 0x167c1f887650bfa 0x8645a2877f0ab6 0x90459881d7039a) (w 0xda41c9839d0732 0x2e3e12980610a3e 0x2d8a5c8c55b1491 0x2cc410c85fd1492)) (q (w 0xe4c1ce83990482 0x17c41b4855b0a3e 0x1dfa5c9c55700c2 0x1bb45c98b958b66) (w 0x16d43a54b8f971e 0x1bb25cbc7911727 0x1f7c2dc824f16ba 0x119422c85cd0e96))) (q (q (w 0x2e5c26280d501ba 0x1dbc0cc87210a96 0xe741c9839916c6 0x158c2bc8577092e) (w 0xfc42cf87bf0ac2 0x2cc45c485fd16c6 0x2e5e1c9839d0732 0x1504040871107e5)) (q (w 0x122c0988a430e76 0x17da388c5570bee 0x2e5c3ac4b998976 0x17f45b1876f0e22) (w 0xe741cc8b311712 0xbdc2fe84070726 0xe6412082191712 0x18428f83690726))))))))) (q (q (q (q (q (q (q (q (w 0x2d143bf4711971e 0xfc43df47118e22 0x137a5a2c5ff16c6 0x1d940a082fd0bb2) (w 0x17663df83dd07e2 0x22345c7c0b30e45 0x18410c85d8972f 0xe741cc82411662)) (q (w 0xda43bf85750726 0x8645a287110f06 0xe741cc82411662 0x1c443c185750726) (w 0x22da2ecc77f06d2 0xfc43b787650b6a 0x1efc245855b07ba 0xe741c988a111fa))) (q (q (w 0x147c2dd85c70aea 0x90459887110f06 0xda41c9839d0732 0x193a45bc5d90432) (w 0x3cc1c38053006a 0x204446838505da 0xfbc3b7873b0a82 0x23f43df855b07ba)) (q (w 0xe4c1ce83991662 0x86428f87830aea 0x176438883690482 0x2d2a01ac8b705ee) (w 0x1ad459743698c2a 0x6cc27b45d983ae 0x28045b141b38aaa 0x3d40a082f705e2)))) (q (q (q (w 0xc4c210841d0166 0x16d43a580810366 0xe641ce80350eee 0x202c3c147118726) (w 0x1c442048758916f 0x1dbc369874b139a 0x149c29a8b830e76 0x155c01a87770a66)) (q (w 0x1d64204874a9403 0x155c4e685b50e22 0x1432388c0350eee 0x1cec1f7836b0676) (w 0x155c0d983130e22 0x90459880350eee 0x6ce1c9839d0732 0xcec42e85b10e95))) (q (q (w 0x155c01a87770a1a 0xfbc2cf855b0efe 0x8641208b310e76 0xe7450081b313ba) (w 0x143a0d9c3990726 0x92458947118aae 0x1c44589c1811403 0x1ddc0d989cd0eb2)) (q (w 0x6520d9c557006a 0x6cc28781d31376 0x6ce01a87770aae 0x2e1a388c48b0f1d) (w 0x145c0d3826b00b2 0xb3c0a549bb8492 0x7343698245027a 0x33c49f414b83a6))))) (q (q (q (q (w 0x2d1612480f3165f 0xd3c322831506dd 0x16b421584490826 0x170c13485e50af6) (w 0x138c31f82c713c2 0x184c30a80070f46 0x1c432744138c1a 0x104c0518b4500d2)) (q (w 0x56c3b7853b0e76 0x52c0d4815d02ae 0x152c10c89bb030a 0x145c01a87770e42) (w 0x1b4c122813d0492 0x52e0e981cd0366 0x139427a83630a91 0x2e3c07544138a2e))) (q (q (w 0x167c26280590b9a 0x1cec51685d91092 0x2d8c209876f0a76 0x17f4245833b0efe) (w 0x17c42fb88a51482 0x91409e814b0f06 0x1ad42ab81cd0432 0xe641c981d703a6)) (q (w 0x1ddc030854b073a 0x1b4c0d98517006a 0x104e14f877e8297 0x604122813d1375) (w 0x73410c86d30296 0x13120a5c1b303a6 0x9a45b185df021a 0x3ac17e80cf0bfe)))) (q (q (q (w 0x1f2412b80b30502 0x354217410d8492 0x112619d8514848b 0x155c08684ed10b6) (w 0x1ddc1ce83990726 0x4362ad877f07de 0xbc45b18a5b0bb5 0x434093814105ee)) (q (w 0x16740da81af0aaa 0x156c3bf8a410f06 0x14fc39d83ef0b3e 0x86428b82411662) (w 0x6cc0a5853d13ba 0x1ddc1cc8393073a 0x4362ab8061006a 0x12ea0a5c13d01e9))) (q (q (w 0x1e0c2f885f70bfa 0xe741cc85571016 0x18603087590852 0xbcc516848709b1) (w 0xc441bd88d30552 0xe4c35a8141163e 0x1ddc0308353073a 0x6ce08686ed006a)) (q (w 0xc640dac5b70edd 0x1d942ec836b05e7 0x1bb419d84150366 0xd4c39d8533021a) (w 0x6ce01a877700c2 0x6cc1bdc5b90e95 0x1820d9c10d0dda 0xd43bb81b306b6)))))) (q (q (q (q (q (w 0x6ce028819480c3 0x1cea27ac10d1549 0x1d6421187c505e6 0x1445ca88cd08e2) (w 0x14340d781d3032a 0x1ddc27a874b0a2a 0x2cc0308557006a 0x982179c10d0dda)) (q (w 0x55417980eb05e2 0x12c28b86d30346 0x6040d7819500a2 0x43437685150a1a) (w 0x1ddc10c81d30aae 0x22fa01ac061006a 0x14fc121404b80a2 0x18601a81d3039a))) (q (q (w 0x3c2086c12b0fd9 0x10ca179c0df018a 0x73412144f581b6 0x99a121c03503a6) (w 0x17dc3c1455590c6 0x17662ab82b1057a 0x8642efc12b05c1 0x176601a87050bb2)) (q (w 0x1c1421685ab0e31 0x176419d848b006a 0x71231fc35b0eb2 0x63c5a0862303c6) (w 0x15ec2be85a10b82 0x27142f387cd0086 0xaf42aa89ef15d6 0x13e410c87210a96)))) (q (q (q (w 0x145c2ec848b0332 0xd4382853d0ede 0x4cc52147cd8486 0x1f343c184b30eca) (w 0x176424580350e0a 0x12cc5658764917f 0xd438285d90432 0x1e0c15e8554919b)) (q (w 0x122c01a8705119a 0x155c28781810bb2 0xe6431f835d117e 0x1f343c1463f8e76) (w 0x155c0e68511114a 0x14323e6c1d70d6a 0x90c2ab87cd035e 0x1f36064897c835f))) (q (q (w 0x20a4067874b01e2 0x1d6419d848b1552 0xd4c1ab8181035a 0x90c0d7863f0bb2) (w 0x6bc31f80610a1e 0xa3c5ba40618aae 0x289451087de835b 0x16842e083a703ce)) (q (w 0x23f42ce89e10b4a 0x152c28f85750f4a 0x1843bb82190e42 0x6be01a8705057a) (w 0x1dfa121c6dd0e09 0x16d42d7874b16ee 0xe9e01a87050522 0x176601a82910e09))))) (q (q (q (q (w 0x108a31fc3dd0b3d 0x12cc2fb482984aa 0xb0c3c148bf8aae 0xac40998765117e) (w 0x8642ec82dd05c6 0x1c122ecc0350e0a 0x10ba466c0350586 0x232c17185a30232)) (q (w 0x17e4245877f0526 0x23343c185f10bee 0x1c1410c85570562 0x1c1410c8981006a) (w 0x86456448fd806a 0x23f43b280350e0a 0x23345cc878292fb 0x1d6447e897d0562))) (q (q (w 0x155c1d3876f0bb2 0x18521d3c39d0732 0x2c2c5aa838b01a6 0x16f401483a90786) (w 0x175c2cf859b0b46 0x156c35888cb14f2 0x122c25d85f90efe 0xe642ab85f10bee)) (q (w 0x864390854b073a 0x1ddc28d84e10eb2 0x1c1410c899900c2 0x2bac3c14061806a) (w 0xd4382821900c2 0x34e449870480c3 0x1c142d982990efd 0x6d403086ed006a)))) (q (q (q (w 0x13c2030c3a70dda 0x1d921d3c1e303ce 0x1e0c16b8133117e 0xaec17081d703a6) (w 0x6bc01a87050432 0x1c1410c82bb05ba 0x1a0201ac061006a 0x155c54b406180f6)) (q (w 0xa0c1478630835f 0x224e03e83848bb3 0x22fe0c389a31025 0x22f2033c61900cd) (w 0x18b230cc34901ba 0x59e0b388bd8c3e 0x23362de845d0b9d 0x1f7a32ec6310cb9))) (q (q (w 0x16ec2e848fd8af2 0x260624a8a4292fb 0x2914327806907e5 0x13121f9c13d163e) (w 0x16f43ef4999892a 0x157c2ae87de9347 0x288618988d49377 0x2822516c28104b1)) (q (w 0x92c12b4a5b88ca 0x57c19084f2952f 0x6241a4868e9593 0xade15b89e08313) (w 0x1832226c1150899 0x9ac585c62d030a 0x16f422185ce968b 0x268e2df89a29697))))))) (q (q (q (q (q (q (w 0x2d562df828b0ba1 0x1f7a5bac5f9035d 0xc643584b8783be 0x9a41248aa49733) (w 0x2e62552c43b019e 0x8ac16e4b9989c2 0x147c4e687769737 0x16625cec5570a2e)) (q (w 0x1f8a5cfc59d03c2 0x118c26647e38626 0x2e8e24e87829743 0x188a5d2c0470c29) (w 0xe942cc4623838a 0xdaa5d3c5610b9e 0x63a5d4c3c1078a 0x230c3d24bab8c46))) (q (q (w 0x34c5ca47a58aea 0x210e204884281a7 0x180c26c8aa5090d 0x171c2ee839d0726) (w 0x1c14561848b057a 0x34e5ca80d30eb2 0x34c09382990e49 0x982069cb950e0a)) (q (w 0x23045ca48c38502 0x234c59f864e954b 0x101447348d381e6 0x3843278a350b72) (w 0xfcc58f871111a6 0x34c0a08aa50eb2 0xe641c98b950b8e 0xd043bb40d3873a)))) (q (q (q (w 0x1c2c21348d386e2 0x8d43f6470b8192 0x49c09f868111cf 0x8d403080ec954b) (w 0x33c3918aeb0166 0xa4412482bd04d2 0x18655280d30dda 0x1b4c118829115d5)) (q (w 0x34c376870500c2 0xbc21340618eca 0x34c39186ec954b 0xa0416c82fe9587) (w 0x16c43a580bf1586 0xd40eb81d30bfe 0x50406986ed0bba 0x23d415782f885b3))) (q (q (w 0x50401a81d7039a 0x23d606982d90efe 0x1d643888b2f0875 0xb643bf824911ea) (w 0x1d9406986ed00c2 0x17e416b8b8880c3 0x1dfa069c1d703a6 0x1c1406982d99252)) (q (w 0x34e3b280610f06 0x10543c88487120d 0x171c1bd839d0726 0x2e542fe80db0282) (w 0x1843c1876501a6 0x34c12186ec81a7 0x17f404d83008487 0x34c37682430282))))) (q (q (q (q (w 0x1843c18765006a 0x1c145ba82d881a7 0x34c3ac81af0bfa 0x1863b280610f06) (w 0x1332069c52d0369 0x2c0445241af8272 0x1ad40e6818104ca 0x1eac38c424383ae)) (q (w 0x1dda132c49701b6 0x1eac13481870486 0x18424b80db1552 0xb6606d8a508487) (w 0x18437685b90e96 0x1e4606e860c8ecb 0x90e45b82430da5 0x2aa23d5c26500c1))) (q (q (w 0xfc446948f581b6 0x2cec340873b114a 0x6dc02c807b0102 0x1ad40e688f50302) (w 0x10a401a839903ae 0x95c0aa8243116e 0x7363b2824900c2 0xe642ab84bb0be9)) (q (w 0x90e03084bf073a 0x17ec3bf829f0399 0x1eac382809b0486 0x7363b288b70852) (w 0x1412121c18d0c31 0x73225dc1ff040e 0x1820e6c061092e 0x32407846b58902)))) (q (q (q (w 0x1c1415d86b48ecb 0x208c0cd82568d6b 0x1823d5c24905ba 0x20e60308839026e) (w 0x1d6441c83f30d01 0x4c434043f3839a 0x20e609380611022 0xb1416581191689)) (q (w 0x924390854b0172 0x229637686d31726 0x1cec340813d1021 0x229426583eb07e2) (w 0x229605983f300c2 0x17dc3bb84350a29 0x2cbc1358783030e 0x74c2ab80cf0366))) (q (q (w 0x22943b741b38da6 0x95c0ad815d02ae 0x1bb412487230366 0x1d6435a82b107e6) (w 0x1ad2452c6d3039a 0x299434048b787e6 0x294639d88d380f6 0x184093883901d6)) (q (w 0x4f455f4aa98166 0x2ad439d83ed0d02 0x2cc0308aa90996 0x60403a81b69553) (w 0x38406f826b0c9e 0x5545548035019e 0x1d64124872304ae 0x1bb435a88a5039a)))))) (q (q (q (q (q (w 0x291c03046b5916e 0xd4c440873a914b 0x1ddc0ce85150676 0x208c51982570302) (w 0x1d6403085570492 0x1bb436986b5039a 0x29440db419d916e 0x2cc0c08155156a)) (q (w 0x924391882304ae 0x1bb435a8061006a 0x1eb20cec19d116e 0x1bb435a819d019e) (w 0x219c030419d916e 0x1bb41bd80610266 0x1ad615d8a3286f7 0x57418c86971069))) (q (q (w 0xdec148819c8d2f 0xfce1f9837b8e0a 0x1dbc382c29f16cd 0x924059825b02ba) (w 0x1dde0ce83f30dda 0x1843bb883910cd 0x20e623384c48eef 0x1cec030888187d6)) (q (w 0x138440c47778eee 0x16c4209481982ba 0xfcc376819d0827 0x1dde36987770e96) (w 0x33c13482b10365 0x1d643bb82490367 0x1dde1f986ed039a 0x1ec34083ed1071)))) (q (q (q (w 0x2cc3e48155036e 0x3aa45bc061006a 0x2a3c39d88b711a6 0xbe415888230302) (w 0xa040308035114a 0x1ddc1f986ed033a 0x104c3a5477786f6 0x1bb40ce87770827)) (q (w 0x229417c477787e6 0xa0401a82690562 0x924067837b033a 0x104c1f986ed0eee) (w 0x6760ce83f30dda 0x17da1bdc3190f81 0xfce0ce848b0aae 0x10ec3ac44139746))) (q (q (w 0x155e0ce848b039a 0x75c0e982d70825 0x19120ebc19d00c2 0x173c128860d0ac2) (w 0x9b43d381b3030a 0x33c390854b0da6 0xac400e849b0922 0x17ec3bf846507e6)) (q (w 0x12745bc81d70f06 0x193c0ce848b00c2 0x1d642ab80e101be 0xe741c98399039a) (w 0xfc404f86808367 0x1d409684cd07ba 0x23c01a84650366 0x1dfc1f982ef03a6))))) (q (q (q (q (w 0x193c2458b790bf6 0xe4c1cc80e101be 0x67424e8783073a 0x1d642ab81d700c2) (w 0x12142134035839a 0x1d2c3e68b85005e 0xfcc2fd82ef006a 0x193c24e878316f2)) (q (w 0x155c07080df03ae 0x7343ac819d0916 0x12fc1ce83990726 0x149c0da402f80c2) (w 0x676060860c806b 0x1bb201ac035005d 0xd403084091062 0x2e7401740358eb2))) (q (q (w 0x16bc43c877e8367 0x1dbc3768705017e 0x6cc39d852d01a6 0x184017803508ce) (w 0xd45c1874a806b 0x564317402f805e 0x11c0d340358c82 0x1672030c34d0082)) (q (w 0x6a2069c3cb0782 0x41416e41b38052 0x17e42f941b585c2 0x107421284ee839b) (w 0xc7c4e4841c83a7 0xb5e22385ac83af 0x1742177c0470349 0x86417f43938b7e)))) (q (q (q (w 0xe762e285ac8733 0x61c5c58b110349 0x184c1b4862107e7 0x69458881a68827) (w 0x8c1b389ce884b 0x3c00c869286cf 0x1b4332454b95e6 0x13ee27d85ac8aaf)) (q (w 0xe4a288c9fb0a21 0xa40d24287850e 0xd9c1a08187139e 0xc6c19e8b6486cf) (w 0xaa42ff83028b8b 0x1a06118894c8c9f 0x2d920d9c0230365 0x1b4e05e845f08de))) (q (q (w 0x6a2376c01f13b5 0x16b200fc01f004a 0x1662382c5530aa2 0x18b2390c3bf078e) (w 0x504327421b8436 0x1cee2e189748c9f 0x19a3a5c57d0bcd 0xc6434c40998132)) (q (w 0x9240ab87a28d33 0x2cc077475982ba 0x1dde0ef81a28edf 0x138a3bfc2bf05b9) (w 0x1e0e19e83410c82 0xcf43c186410739 0x8a410e862c867b 0x86e113821a873b)))))))) (q (q (q (q (q (q (q (w 0x86c0fc80670349 0x1e0e23c860d0c5a 0x18b23d3c28b152d 0x17523e0c2b5057e) (w 0x69a3e6c5bf051a 0x8944ae40998132 0x26623c8098844b 0xea42e284e305ad)) (q (w 0x1f2420f842102ba 0xd0420482490e0a 0x68c0c1862c85af 0x22de1008208914b) (w 0x107c21083a9139d 0x3040ad87c891a7 0x1b942d9876692bb 0x99c13c85ac92eb))) (q (q (w 0x27264e386ea84f3 0x9d413382770221 0x19c049821b049e 0xeb41b48413030e) (w 0x183420d89cf0712 0x16942e7409388f2 0x171210dc2670223 0x2bc213bc3150686)) (q (w 0x9dc1c5843101b2 0xe2605c8409062a 0xbba4edc4a70942 0xbbe06c84310082) (w 0x207c1d183ab0b3d 0x128406080d313b6 0x291e2ff876893f7 0x29462fd85f90df9)))) (q (q (q (w 0x291e5288a470e11 0x972528c059034d 0x2a254bc1570536 0x142427140a981aa) (w 0xe2c0c185ad0796 0x1d640a3864905ae 0x1c30988d30c2a 0x257414481030152)) (q (w 0x96453e8afd0e0a 0x107c21083a90492 0x2fc3e481570812 0x1f22003c47914a6) (w 0x1c16bc15d017e 0xc9431b839c800f 0xd0c02e836e89c7 0x102448580068c6f))) (q (q (w 0x19260c38508800f 0x6a207bc0f70151 0x18e4310470583ca 0x10c1b88425064a) (w 0xf141e08431007a 0x10c2184aa98002 0x18841a1805d084a 0x45548641103e)) (q (w 0x10c41a480608003 0xbbc31b80d91622 0x18ec05b80bd0da6 0x1024320862b0c42) (w 0x2d9206cc46f0836 0x18de25084a70002 0x61c12885c50355 0x129c43687190862))))) (q (q (q (q (w 0x3da2e2c40901b6 0xd3207bc63704a2 0x18ec001831b06ce 0x2724000862b01ee) (w 0x29f406d84a70862 0x102420f84210752 0xe06a894e8003 0x6d2000c4790001)) (q (w 0x9dc1b440f78462 0xaec07b41b5804e 0x13741fa854a81ef 0x11dc05b82770dbe) (w 0xbc3758ad708fe 0x36606c841c869b 0x1bac36c87f3069a 0x291c23c84090dca))) (q (q (w 0x36c21880f70b66 0x12a425384a10812 0xcf21a6c0010916 0x207c0538003058a) (w 0x128425384a90c6e 0x29e01380db0862 0xbc0a088ab05f9 0x104c0468096867b)) (q (w 0x16434189010146 0x296407a84010cca 0xeb439e8a3509ba 0x9c05383a3062a) (w 0x10c425380b30916 0x5043be840901b6 0x1bbc21488d10bfa 0x1d9c07b870701b2)))) (q (q (q (w 0x129c250834d0efa 0x23600084790812 0x61404bc0410849 0x61404b8430814f) (w 0x25e30e860b01ba 0x1bc206cc2310b3d 0xbc3ca40f78b66 0xd9e0178854869b)) (q (w 0x2422209c02f0fd5 0xbc44e4425805e 0x3e017800e8a97 0x762305c02f113d) (w 0xbc00a41d9805e 0x660178018802b 0x22aa30ec02f0e39 0xbc4f1462b805e))) (q (q (w 0x1e5601787b88e3b 0x2bca3dcc02f0fa1 0xbc5a647d1805e 0x276017809c8fd7) (w 0xe72017c02f1089 0x29c030824f0c3e 0x6d413b863b15fa 0x25e0138409012e)) (q (w 0x1df2053c24f04f1 0x7940b541b59316 0xc04107836684f3 0x17d42fe8141067a) (w 0x1db242ac5fd108b 0x25a44ec6eb0b6e 0x12842538479016e 0x294c44e80db0862)))))) (q (q (q (q (q (w 0x263204bc409000e 0x11c4046489f8b7e 0x25c20e82d9000e 0x211204bca530812) (w 0x24c04c48458c56 0xe8c1d6811d0246 0x18dc13688e10862 0x1bb4529840901b6)) (q (w 0x2b7c30c800708f2 0x1024238841d030e 0x234003889d012e 0x2360038a5305b2) (w 0x3c3494093912e 0x294c0498000812f 0x18ba000c08d000e 0x2c142b4408d8572))) (q (q (w 0x1df4320865b030e 0x48e45a85d68127 0x69a1d6c55b126a 0x11c44c5403d807a) (w 0x186625081aa8ad3 0x229231bc2c50fbd 0x159c44f865b8f06 0x139e23c860d09ce)) (q (w 0x196e23c860d0cb5 0x196c2d082a10ba9 0xbbc27387cd09e2 0x13b45a5864489cf) (w 0x11e43068a5311d6 0x228c05b80bd09ce 0x1024238883b083a 0x11c42eb465b8002)))) (q (q (q (w 0x2640fd821a8f07 0xf343c181050216 0x18b40c1865b0782 0x56452984790c1a) (w 0x139c27684eb113e 0x20ec45180b7017a 0x42388409083a 0x2640888afc8133)) (q (w 0x2dc05e84e709da 0x11c4451883b083a 0x230a04cc0010812 0x11c445185d50166) (w 0x154c37589a102aa 0x1c20480990a9a 0xf1430c40998002 0x35456f8431030e))) (q (q (w 0x42e23c8409000a 0x11e425384a10c89 0x128431b421b863e 0x5641e2806103f6) (w 0xbbc0c4843104da 0x18f430680dd030a 0x11e4190810b0436 0x102441d841d063e)) (q (w 0x1e12000ca530002 0x294c24585b30f7a 0x115416c89750282 0x18600380990002) (w 0x122c0308ad70ddd 0x115416c897514a6 0x18600380990002 0x1b64085c5b30e0d))))) (q (q (q (q (w 0x26400380610313 0x1992030ca530952 0x5433a41fb8032 0x108210dc00f0032) (w 0x61423786d30b8a 0x129c15d886d0006 0x110c03084790812 0x1baa000ca530002)) (q (w 0x43be80070b66 0x14fc1be40018132 0x1b2c3158854800f 0x92457e40618d12) (w 0xbbe41d873e8133 0x1b5c20480b3111a 0x1821e6c7b10002 0x10243658141110e))) (q (q (w 0x20ec32f40618002 0x171605983ac89cf 0x17f40a086b91089 0x171605985c50ece) (w 0xc0c2eac2a70699 0xd3417e46198602 0x186411c823d06ce 0x17162e287b08c33)) (q (w 0x102436a890b0d79 0x22643f9465b8002 0x95441f46d3892e 0x156c49a88250bae) (w 0x1ec427280b3111a 0x20ec39e42558da6 0x50420f80b3111a 0x196c20482550ece)))) (q (q (q (w 0x95624b848b0b8a 0x9543b481410799 0xeb43834255892e 0x2e3436c43cd94be) (w 0x25a12ac255079a 0xd321e6c019002a 0x171617e8303047a 0x186245849700c1)) (q (w 0x1af202dc05b06e1 0x1b5c20f8061017e 0x1aaa030c0010812 0x504422465b8b6e) (w 0x16dc3af46d38bfa 0x2cc32d86d3092e 0x2fc3f946d38916 0x112c5be87b68f9b))) (q (q (w 0x171436f82810ba6 0x1a3437285fd111a 0xbe2225c4790dde 0x8642eb82810136) (w 0x10741c489fb0cda 0x128425380c10812 0x1cf41c4841c8137 0x129c250809b111a)) (q (w 0x1f3422584790812 0x2cc12a86d3092e 0x276c378409b80c2 0x504446873f0b6e) (w 0x1dcc20e84970ed2 0x95420480b30136 0x1863d8806108f2 0x16dc04dc0bf0db1))))))) (q (q (q (q (q (q (w 0x1ec412a80610dfe 0x3c00c865480c3 0x11dc1fa87d104ab 0x1b1456b88c709ba) (w 0x102436581411076 0x1ee418043898002 0x171415582a5069a 0x223427342a58bf6)) (q (w 0xa9400b800d0026 0x112e05985b30f9a 0x139e34687f30549 0x107a369c1410549) (w 0x102424b83890896 0xe2624580610bf6 0x112e00085af0d99 0x16cc20f80bf09cd))) (q (q (w 0x10241c484970896 0x2fc07b438980c2 0x10241c4841f01ef 0x16cc04d438980c2) (w 0x1861c480610f62 0x1dc204dc2930bad 0x169412b43898b6e 0x139e49480608897)) (q (w 0x21b40018ba50861 0x12841c582bb01b6 0x11e403087b7894e 0x1ec4204841d004e) (w 0x210c2d287188f63 0x102420e831f0712 0x7ea1c4c0610f62 0x18ba0fdc00f002a)))) (q (q (q (w 0x1bba3d8c283051e 0x1841c484e70dba 0x139e22585d28713 0x19c21c4c5b30711) (w 0x49c09f87cd9546 0x125c37280611087 0xc543db48458712 0x1af4422888d0dbe)) (q (w 0x9c05984790002 0x1841c4841f083a 0x18603086dd0812 0x25d21c4c07b01e9) (w 0x211624b806108e2 0x18242ac5fd0c31 0x453b488788e2 0x42e0a0810a9133))) (q (q (w 0x62c3ef82950f11 0x2f421082770356 0x1edc2188047049e 0xaec43687190006) (w 0x1024237810b0007 0x36c25380610886 0x1ae442a410b88f2 0x17e426c42778b66)) (q (w 0x11bc00182770e0e 0x221c06d88990216 0x102423c84a7108a 0x18422184550916) (w 0x42e24b86e48007 0x1f343f942778006 0x136425f8127027e 0x221c37782770bf2))))) (q (q (q (q (w 0xc03084550916 0x9de15a87de8007 0x186c2d684eb02d1 0x2a430a86070c9a) (w 0xa414481030536 0x11c43e482590842 0x2641248479017e 0x110c00084090006)) (q (w 0x2a8c342400180c2 0x49c0a0813f0e12 0xe00084970ed2 0x444385b30f09) (w 0x3dc51682fc80c3 0x1c641588709148e 0x18437882490f5e 0x221c3c284970006))) (q (q (w 0xf642f740018002 0x1ec2db867e8007 0x60008a5280c3 0x2752054c01504a9) (w 0x88417040f796e6 0x8d438a41038572 0x13ae06d88e884ab 0xc6c5bd40018002)) (q (w 0x181e2be85e28b5b 0xb72326c1e504ad 0x15f42cd4685932e 0xe961d2836a8f6f) (w 0x1bac4e385690001 0x154c54345698002 0x42b485510812 0x15a645c850e8003)))) (q (q (q (w 0xfec3e6c32d06fd 0x14fc1ab8944908b 0x98e2328262910f 0x226603a806b0cc9) (w 0x63a3dbc9970f6d 0x62c282489d966e 0x136a2bcc579114b 0x4fc33844db8ac2)) (q (w 0x22d62d08b409157 0x189a45cc2350ce1 0x16144e948c3966e 0x11dc23f83cc91a3) (w 0x1a16160868491d3 0x15040b9833309ed 0x82e10581969203 0x1f7a484c57b0fbd))) (q (q (w 0x8ea22ec46d08ba 0x14f40e0423b8502 0x58c3ef49458482 0xd241a38b64929f) (w 0xd260c68b52868f 0x96c46980290841 0x236159808c91a7 0x1eea4bac2c31009)) (q (w 0x56c3ac498d8b22 0x17c41ed85f28eb3 0x63c0b1862287b7 0x16b618385ac831f) (w 0x188e12e86870d85 0x17942be857b1169 0x1312343c73b0bce 0x14428948b587ca)))))) (q (q (q (q (q (w 0x1b2c297875e80a3 0x272629a8a3e938f 0x276e3fd87b9037d 0x1a224f1c5350d9d) (w 0x16bc4e449fb8a6a 0x28fe2c38a40945b 0x21f4523c5270ebd 0x16bc49082a50282)) (q (w 0x1a6c04087fa90fb 0x145c516887d0ff7 0x1af2275c00109d6 0x16bc48f487d8a6a) (w 0x427585b3145b 0x294a275c0010a66 0x276a52fc429165a 0x1632017c081005e))) (q (q (w 0x147c00049db841e 0x2aa63fd868894ef 0x28fa2b4c5690a25 0x28fe21282ab069a) (w 0x6400780150cbd 0x2b0e28f876a957f 0x429385af0dfd 0x1bc44344eb89d6)) (q (w 0x147628e89b480df 0x1ec2443c58d0be1 0xf6c44349b58c26 0x2bce11087b0910f) (w 0x95a47ec57711f9 0x14a45374b0182ae 0x1a0629a868094df 0x273a40bc30b102d)))) (q (q (q (w 0x14945c549cf860e 0x19e23c8066960b 0xba1b4c30906d1 0x1274545402f8a7e) (w 0x276006809c9623 0x6aa183c307103d 0x17f419e41ab8612 0x136e2a684da867b)) (q (w 0xd1a40fc54d1375 0x153c47e43478612 0x213e0c5884e91fb 0x24a4ddc81714fd) (w 0x4f404e40938e4e 0x29fe14f8b76813b 0x2cca1d6c5270759 0xc642104b338a9a))) (q (q (w 0x241e09389068843 0x160a59dc06d0709 0xce41bf45838cba 0x12d4518433981ea) (w 0x2d062e087de8cbb 0x12bc30e8019012d 0x18c230ec4b5012f 0x1b3a5a2c22b0442)) (q (w 0x255e4ab86cd0a36 0x1aba5a6c2c30bcd 0x2b0a5b2c6ab0a36 0x1b7448f4ac38a4e) (w 0x1aaa275c4eb0002 0x16cc2754b678a4e 0x2dce28f86e889d7 0x70e0e1828316b9))))) (q (q (q (q (w 0x13aa5bac32513d9 0x147c39b44eb8b5e 0x188e0ae862296ef 0xb825bcc033084d) (w 0x1b0a579c2df15e6 0x11fc5684b7b8a5e 0x7742cf4b7d88ee 0xfec1c34b8383ca)) (q (w 0xa1414a862e970b 0xa2414d862e9713 0x2e3612582589717 0x37413580470865) (w 0x2e5619d836e9727 0x51a5cec3d30a29 0x11e4124815d02ae 0x16e1f7805a9747))) (q (q (w 0x208a122c4110489 0x1f7a208c2cd0306 0x8d43374ba588d2 0x2d43094bad8462) (w 0x22e645c810c975f 0x9724b6c0dd12d9 0x5260ae870d0292 0x2e2c05a80bb0c25)) (q (w 0x13ac38f86e084bb 0x2e2e27585b10e9e 0x10925d8c2491259 0x2ece18083030422) (w 0xd1c5dac0bb135d 0x2e4c1658baa868f 0x279612489e49727 0x1bd25dbc3f10cfd)))) (q (q (q (w 0xc742794bb98626 0x2802279c53102be 0x2c5c44d4a01830e 0x1e6258bc34109ea) (w 0x5040a64bbb8282 0x2dde2998b76977b 0x2342528c21914a1 0x16ac47048d1896a)) (q (w 0x20625dfc0db0e32 0x20660ae89a1030e 0xf9c234c4690999 0x14740cd86469783) (w 0x191e22a88888a3b 0x2f0e53085750a39 0x9da444c48b1111 0x10b213bc3e508b6))) (q (q (w 0xdfa184c3090616 0x2ec5d14bc580fa 0x15d45b44bc7816a 0x132413b84ca9793) (w 0x8ac0464277969e 0x11a25e5c2e305be 0xc7449b446987d2 0x27043c0406380c6)) (q (w 0x10bc02281aa863b 0x116c26441ab885a 0x9040db448d891a 0x1a6c1f880810036) (w 0x34009815102a6 0x41c39149c1802e 0xfac26281078212 0x15d45a341099486)))))))))) (q (q (q (q (q (w 0xc0410a8424968f 0x1ec09e809f0606 0x40c5c4409f8482 0x6a10ac6411796) (w 0x4c0a8815316b2 0x1e425acc017001a 0xacc5d5479181aa 0xace3d6826b0572)) (q (w 0xdc41b58023064d 0xc9e05a87228047 0x8525c4c81f0b3d 0x14cc39f4bcb88d2) (w 0x1c0428d86fe979b 0x1c0429186f6979f 0x2f4e28f870097a3 0x2cea5eac5270dfd))) (q (q (w 0x256c47047d18fa2 0x17d424584f492b7 0x70a2fac5730a02 0xaec2ef41c38496) (w 0x1ac34845df8462 0x184630886329677 0x282a319c7ff0d0d 0x10da343c5290632)) (q (w 0xfac4bc47ff8966 0x2f6603b876497af 0x194a5edc4650ba5 0x2f7600a800f0032) (w 0x1c0a48bc48b122d 0x2c725efc6eb1452 0x2f722a8c5510a9e 0x107a58ec47708fe)))) (q (q (q (w 0x60c5854815902a 0x183423086449617 0x3e413d4bdd88f2 0x9245d1825681f3) (w 0x2f8e29b8b5e97c3 0x2f962ad852b0b35 0x2b4a108c21111b1 0x2b401c48d9815e)) (q (w 0xc440e581f503e2 0x2b1c2b7837506f2 0x23642ed85af086e 0x75407d40ad815e) (w 0x2ba421d80af015a 0x2b623b84d50722 0x13ac2d987150dc5 0x13640568235024e))) (q (q (w 0x2b43fb40fb88ee 0x3ec23b84d9097e 0x2b433d40fb89d6 0x11dc26a840101f6) (w 0x2b1c1af40ad89d6 0xe5c09f840481f7 0x11dc26c84d50722 0x1be2056c0ad03e3)) (q (w 0x9543fa41f58b62 0x19e426c8127097e 0x7c420085b10fba 0x2b6056847709aa) (w 0xaac2ed41f1895a 0x1b8427586e284ab 0x16c4275866086eb 0xe461a8843686f3))))) (q (q (w 0xe422b7c319137d 0x15cc2a343918962 0xb4430345478676 0x23662588a308e2b) (w 0x2b42518c0190199 0xd7a569c9eb09d6 0x2c52574c3cf002a 0x2a410d8249030e)) (q (w 0x11dc23f88e912de 0x24fc3bd4b15819e 0x2d225f3c24913ca 0x1b5c3678575059e) (w 0xbe797ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1153061707239252167),(3,8523332621290513662121),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,468400752277233669),(17,802216581217963559589350285382),(21,8117526773515532419205),(22,103366240837765),(23,8523301091694270054569),(26,17614319690372888063741565640026431525),(30,3837138962656239214599),(37,11208491143),(40,1044962120431755399),(43,999917328266281095),(45,468414498118705159),(48,815244450481340432),(49,3837377684225164386309),(51,2656412220204165152772),(55,69823878752916079658573959),(57,923348437818286213),(70,1819512527936544812),(73,343025563712515896203524595548913280557095),(75,77077323039681759478710324),(76,47834259169287),(77,563009333223759925),(78,7121280977100065587333),(79,77380587444692400922181777),(83,53881573171238),(84,981897982156013608),(86,1153060607929073883),(105,57180980633648),(108,486445939729899561),(123,2535568626940742380267085696106549),(124,549473243426676786),(125,8486502191234996043975),(129,4362461216),(131,6241558561),(132,53332622778421),(133,1008905278953545780),(134,8523358256),(136,68726725247027),(145,6678387956154433765413),(157,53330676531217),(163,144296340689158281091032394228289358675972),(164,66498778860209895488528425),(165,106112805380232),(166,1153045214430617760),(167,92919471177861),(179,262460819671553603842240454660),(180,10773348923201055662084),(181,10773348927599370608644),(188,8707908163811694452869),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(196,105561438289972),(199,17614340000011127101951973209923690502),(202,95668787273862),(203,126455515504774),(206,119989023840511190087385094),(213,2150187986168168849249794175631432),(214,454899300049502253),(215,53332488618049),(217,468412297619251205),(218,16912310364),(225,247607957531442167461206704134),(226,1769972931565568044),(230,1148557008301703358),(233,67792737405722999415309849591187800130),(235,3837377684775725842509),(236,869296994543485073),(245,77380070868302693309612176),(248,1153060607929049303),(250,139101106503744),(253,1135026966690889852),(256,3355828239),(258,990909029768831124),(261,126455716831366),(262,7047444454062500708488),(264,1153027619224346784),(266,32039854985043497655476256),(269,1035947774888738918),(271,4362461201),(274,35737148137504),(285,869291495843684413),(289,57181517570055),(290,6308945939),(294,2150098844208105591415719610859524),(298,9445872506202152771757),(302,32038969464754120205443078),(305,4686035998007800537161),(306,6510272577),(314,4094124070),(315,2150175606766890452641867815551008),(316,10773389486384832880644),(318,9445872506202152755387),(323,68726725025851),(338,9408978994411810865312),(342,1135012671898640556),(345,2150187977402091431328198667976710),(347,69826370871355),(363,55531041890345),(364,6510272597),(370,8265123243004034801759),(374,10738622600),(375,76774168810667520975085650),(377,118211795378312),(386,80273342496835),(387,262473514794756239832910438404),(388,6308945987),(390,224307217989731),(391,887298196832829572),(392,896305396087570564),(398,17046528094),(401,11953868503918762827780),(402,11953940561512800755716),(403,4026966035),(411,1026937276964864197),(412,68916926115773679280586888),(414,77077322904563873509294228),(419,17614360282430403414693036235013111826),(420,2150190453584585906418744278794244),(421,12027664488512367419398),(422,1148524020670759074),(423,12027736550504854511622),(430,963883583378350214),(431,1035941177416278150),(432,1035950524204638342),(435,869298644079460514),(436,30830486416546749686530052),(442,1139528367697461300),(444,1139490979067232343),(445,3837377677628765970468),(452,92919471177873),(453,15053020595190753755202),(455,923326993851793540),(456,123709488226505),(457,68726724984891),(458,932334193106534532),(460,9445602264933595349041),(461,986377388634980484),(462,1783483730447704105),(463,119860593524899),(466,3837341644433029382212),(467,468429893160902701),(470,815232904803950684),(476,99515802632276),(486,981897982156111924),(491,1144037465084092566),(493,140754602811582),(505,722988418814451728636589441028),(520,69822545518633),(521,105015844151461),(524,4501446953482488004629),(528,454910297112125460),(530,1139516821281816738),(548,130857387212871),(549,67623992074276),(550,36875705900513246224834593),(558,2535563671855448907461402672087084),(564,6510190624),(572,67),(576,53330676531260),(577,138553499295956),(580,53332622876737),(582,53332421566496),(591,2576128491667288936085707345477676),(605,468430992672546863),(606,1144037465621504206),(621,37782953658532082238308398),(625,2150183028967181355598220370452484),(627,563000534983155748),(629,16979255381),(633,454917443333464069),(634,6308945990),(637,4501505510174121058354),(643,1013427027099844741),(648,70126220825214540153864254),(654,4058770141607484596265),(675,8597083550644242866247),(677,77378373754332164943773841),(680,58830784634918),(682,69825297104934),(683,9298064316948259307644),(692,1144041864204501158),(695,3984965150914137202761),(696,138554371571884),(700,57181517660207),(705,311994441502579288907440308268),(709,139654017630414),(710,131407076245678),(711,139654017433774),(726,262470492295739760873408970758),(738,77380661164111952570761376),(740,37783470230429187420225597),(746,9408708777335999340706),(748,15089914069593136472110),(751,532521),(762,77380661150558818061180967),(771,69827176153135),(772,53332018872340),(773,77380661164111952100982929),(774,1787965337157812228),(775,414377898519330836),(776,1373656164356964396),(777,1823994134176776196),(778,1842008532686258180),(779,486445941139333188),(780,77380661164108104280064160),(782,9408852910117267865652),(783,3252517),(785,633901772789241148365995319316),(786,3252519),(787,252559716987521837668862312452),(788,14352044320389790793794),(789,631417429234200762587020525716),(790,1783483730447679532),(791,1819512527466643500),(792,1842030525603495980),(793,314468810350084060072934621220),(795,262470492037476332793527386156),(796,3318085),(798,3252551),(799,114906213711920),(800,14942340130748496445506),(801,218259904036963),(802,14610298737421724516418),(803,14831853662),(804,495453140528185385),(805,109408320004134),(806,490925348289396781),(807,1139534413736353968),(808,563003286044188745),(809,80273342496875),(810,756685010740740136),(811,50583642480660),(812,1026900988382969956),(813,12148039780),(814,9445881507353221210272),(815,900800198816596040),(816,954843394345042004),(817,864771401797632064),(818,1134987379439861884),(819,1143994578694602878),(820,963850593599782998),(821,10738630679),(822,37782953658532082641051652),(826,1035908187637710950),(832,7181180969),(834,572024227247915055),(835,563005485268770889),(837,122609573044256),(839,56631627399206),(840,1008886589873487968),(841,810728206269186100),(843,3726625148993387438100),(844,633901768398830479986183807017),(846,127008023060627),(848,9445872500153832145056),(850,56631627014151),(852,69825901404230),(854,1157533419083047045),(856,68726255534148),(858,56629211340841),(859,563007134804353069),(865,3984965149811403989012),(873,9408979012005607579810),(878,5839003701),(886,468396903785209861),(889,10805059644),(890,3984965149812410720297),(898,4021858608821228085256),(901,120960574554245),(902,3837377668281373466665),(904,14966317181),(906,8523825199),(908,5839003698),(909,8486502191234996043910),(910,65894390187793823386845316),(911,8523538485),(912,59380607868999),(913,4026966036),(914,69823350931488),(916,8523358261),(917,1062977070777794597),(918,8486403092793753395252),(925,8523595835),(933,69825297104943),(940,2576128482901506729126833940480006),(946,117108055801989),(951,10738647061),(955,3837197511650619736100),(959,35738154827823),(961,68726725189692),(963,4362567712),(964,532540),(965,463922444504809545),(966,69827377741886),(967,8523849822),(968,1787976885251268612),(969,563009333223923780),(970,1031448024156020871),(971,69825297276990),(972,9408852908468268966048),(973,140202162643142),(974,468430990793293846),(975,463922444504735766),(976,8523849825),(977,172881056695185275556332245608118544809988),(978,572014334193483838),(979,68723436593188),(980,8523595798),(981,292768064666509353),(982,4161183766),(983,5838979125),(984,14905446628856040955950),(985,69827377725500),(986,563003285440184388),(987,572024230133956655),(988,869296994543542434),(989,495453140528439366),(990,9408852909568585900192),(991,60480052396080),(992,1783483730917580844),(993,1044962121573015718),(994,127008023060630),(995,69827377872990),(996,3557064724),(997,10000244789),(998,7674768883100991684741),(999,9408852905719019782279),(1000,8560302679977648242823),(1001,7822288786995836600404),(1002,3556843525),(1003,756686656652083240),(1004,900801844728102964),(1005,139100301197364),(1006,16979230772),(1007,262470492037476332793191841836),(1008,7933005284632488460420),(1009,108307734503444),(1010,1153061707239129274),(1011,1044947826982305928),(1012,122602056712224),(1013,1013429776952729733),(1014,69823350833184),(1015,116560313360519),(1016,968356389766955040),(1017,810736450055700532),(1018,954851638131720256),(1019,963858837386477632),(1020,106113812144224),(1021,127554691555400),(1022,1153060607593250925),(1023,140202833797318),(1024,46733808001044),(1025,1153045210403151953),(1026,69825901346878),(1027,1040442026653720711),(1028,68723839180832),(1029,1040471),(1030,69827377766453),(1031,68726255484988),(1032,905311496099233937),(1033,69823350849574),(1034,414377898989232148),(1035,32039670540121858879045636),(1036,468430992873791529),(1037,9298226493818341236872),(1038,4026966052),(1039,32946955232168386186657838),(1040,4612172464368527048740),(1041,4161183782),(1042,3984965149814021595204),(1043,3837377660034230853640),(1044,3394583752918373408805),(1045,69827377856604),(1046,69823350874150),(1047,50583239802933),(1048,53332018872373),(1049,90719708946482),(1050,3726683695789549985833),(1051,8412616123095850721344),(1052,53332622876752),(1053,454914145604223049),(1054,60755828229068605277044768),(1055,8412616116498780954676),(1056,563000535318700052),(1057,1013408883009921076),(1058,8301958181607116439685),(1059,58337607564899076342235246),(1060,436889300727308296),(1061,67623992074260),(1062,468427692459999300),(1063,57181517258799),(1064,563009333223923732),(1065,554002134774620228),(1066,77077322904560024413290656),(1067,68725651431484),(1068,563003285440069692),(1069,454907547729051716),(1070,454910296977907782),(1071,454899300049428518),(1072,109960827248721),(1073,69825297104947),(1074,436895898602676292),(1075,53332622876704),(1076,572010484829167686),(1077,122602056810528),(1078,5839003686),(1079,3557081110),(1080,47833453846550),(1081,68727664844892),(1082,14429634655),(1083,68725651243059),(1084,563000534983155732),(1085,53332153114644),(1086,98967321649204),(1087,68725181423666),(1088,53332622876745),(1089,4362510374),(1090,9371666646757148000272),(1091,1153061707775983790),(1092,14966071388),(1093,68727664451629),(1094,110512261300372),(1095,67626274054214),(1096,56631627259945),(1097,1044949476249747601),(1098,119989355976491107170304004),(1099,68725315903508),(1100,1135000024628928636),(1101,4058752127208035762198),(1102,88859885123853721069215750),(1103,68726054076475),(1104,69827176489054),(1105,68725181661204),(1106,495453140528414767),(1107,123709488226502),(1108,123709756727494),(1109,1013408883009814544),(1110,869298644079460476),(1111,68916151280401209981665300),(1112,495453140528439334),(1113,69827377668156),(1114,53332622934095),(1115,4058562946884010631206),(1116,810727106287247412),(1117,314470321470415540720478142508),(1118,1319612968828518444),(1119,4685941425713019625513),(1120,8523849815),(1121,2109623162728739484342333489594372),(1122,9445746396615486808224),(1123,9445872500153832251552),(1124,69827377668149),(1125,68727664844860),(1126,68726725238869),(1127,563007134804508708),(1128,1148557008704381135),(1129,16617074155171688346047988177509171206),(1130,117111142907997),(1131,468414497984487432),(1132,9445746393866841956512),(1133,936859236700323909),(1134,69827377684542),(1135,126457260343401),(1136,463918595878494230),(1137,127558852092039),(1138,69827377815646),(1139,69823350702097),(1140,9335065932723052249140),(1141,563007134804648013),(1142,3837283095438514528273),(1143,1153027620096704575),(1144,1153027618216861757),(1145,59378527240209),(1146,6308945958),(1147,1143993478645424169),(1148,8560329696077853819015),(1149,140202833797270),(1150,33551491928950896100589612),(1151,563007134804615245),(1152,1062975419631083653),(1153,954842291477291049),(1154,900799095143538729),(1155,1153045214429700129),(1156,2576140874392338474293128824471596),(1157,68725181661237),(1158,8523287566048020906046),(1159,1135017062092513341),(1160,140754602934335),(1161,14942340133497879494722),(1162,9298185943824139460677),(1163,14966300769),(1164,1035926878865449012),(1165,9371972920119111884869),(1166,35738288914449),(1167,125356406022196),(1168,139653278580841),(1169,15302459497),(1170,138553766936681),(1171,125358553505876),(1172,1024065),(1173,532533),(1174,454896551270432809),(1175,563005482785480745),(1176,68725181653069),(1177,14315051745353585434628),(1178,4612172464368527310884),(1179,468427692459982856),(1180,53332018831392),(1181,56826191711672146827321412),(1182,118210788769887),(1183,8523235350),(1184,69825498669118),(1185,15053020599039849799746),(1186,69823915560818241636016264),(1187,53332421550112),(1188,6510305312),(1189,35738154770464),(1190,7181500464),(1191,17614319690372888063741565640496234533),(1192,123314344747335549339582496),(1193,53332421550148),(1194,69825498669088),(1195,126459139391593),(1196,4685896383670438576148),(1197,463918595274424342),(1198,46732801286149),(1199,468430992672604201),(1200,8523726945),(1201,110511657238663),(1202,140202162643145),(1203,981897982156210240),(1204,8523227183),(1205,14899929111),(1206,47832111587335),(1207,1144034165945630846),(1208,1148557008100139198),(1209,563003285440184340),(1210,69825901346881),(1211,8523620411),(1212,7181500496),(1213,572016533284118608),(1214,69827377856572),(1215,55528894308372),(1216,572010484829069344),(1217,16912310332),(1218,4612154448320481894436),(1219,53331683303456),(1220,123314344747334449425301536),(1221,8389484636),(1222,4021858639061556273222),(1223,3154427926),(1224,3837386693622905561120),(1225,68725651243067),(1226,8389361723),(1227,69827176046639),(1228,572010485164728400),(1229,76775202161615765030740050),(1230,3984965149810598518789),(1231,127008492937417),(1232,58830852235300),(1233,309522188201359284755134529580),(1234,27491079413798),(1235,123314344747336099095494722),(1236,477438192128532521),(1237,68725651284027),(1238,4612172464368527310916),(1239,454892702778163205),(1240,468430992672219143),(1241,4612154448320548937801),(1242,2150098845719558045365482201071620),(1243,262473817100029646078455365636),(1244,3837386691975785865248),(1245,170158797759864815615706548080821821030404),(1246,12818202662),(1247,486445941273698372),(1248,7121204410405620424776),(1249,69826371149918),(1250,69825297129531),(1251,1026943871617933408),(1252,15302197353),(1253,12147720276),(1254,1071984270166909129),(1255,30225949719762040749342724),(1256,563017030878765101),(1257,1148557009174143198),(1258,4612172464368527114300),(1259,108312969494662),(1260,4501446957881608257557),(1261,131407076245681),(1262,1026940575633997924),(1263,9408974507858170740926),(1264,69826370846779),(1265,126455112343654),(1266,56628405936150),(1267,12064648055249806393410),(1268,2150187984959095415146879673450502),(1269,981902380337037398),(1270,50583642480708),(1271,69825297129494),(1272,4161232918),(1273,8560329699926614810760),(1274,1144052852139499615),(1275,68725987065888),(1276,122408425186410819356295234),(1277,11275624553),(1278,563007134804607024),(1279,1008921229187940551),(1280,56630687735849),(1281,130857454854183),(1282,7822068058931142991945),(1283,549493036112404503),(1284,6678284360167790911561),(1285,4612154448320481894468),(1286,4058752127208774099017),(1287,70126110207819738898301060),(1288,1044962120431894662),(1289,1044949476249747589),(1290,70126110207823587592184006),(1291,1153061707776245966),(1292,7674750867053080666247),(1293,139654017458350),(1294,53331616145440),(1295,12027664488512367419431),(1296,117107921231941),(1297,56628204453895),(1298,468430992672694351),(1299,140202431144134),(1300,563017030878896181),(1301,1076486768202145926),(1302,139100301369396),(1303,53332488675360),(1304,65894279516338228376543364),(1305,56629010014249),(1306,110513066606725),(1307,4612154448318535573557),(1308,4612154448319676489788),(1309,3837377677628094857224),(1310,8486515702033475092617),(1311,9408979015304142626978),(1312,1148557009173881022),(1313,53332622778400),(1314,99516540919941),(1315,125359358812256),(1316,486445940870610961),(1317,53332488224785),(1318,9297915687712309362728),(1319,122602056753184),(1320,797212457570738214),(1321,6308946005),(1322,1144032512986611838),(1323,69825498619936),(1324,10738630791),(1325,6678284360168126455881),(1326,468429893161033796),(1327,139644487000149),(1328,69826236964912),(1329,6510329936),(1330,53332622778385),(1331,69825498521632),(1332,8523620425),(1333,53332488675408),(1334,53332018855968),(1335,55530907869257),(1336,53332153073696),(1337,486445940870815792),(1338,69825297277007),(1339,6912925781),(1340,59380540940324),(1341,69827377872958),(1342,52232909922324),(1343,8389304373),(1344,936859236700815493),(1345,1153045214564843713),(1346,13221675141),(1347,67076786634805),(1348,69823350849558),(1349,6510329873),(1350,69823350874134),(1351,110512261300374),(1352,6510313559),(1353,8389402711),(1354,495453138514878481),(1355,29140078370836),(1356,562985691106394148),(1357,4362510358),(1358,10133970997),(1359,1031427680908943508),(1360,8389140533),(1361,4362338321),(1362,990909025943101573),(1363,9445881514501254799550),(1364,127554288156712),(1365,35737685082132),(1366,46733606690866),(1367,5704785973),(1368,968356389767053344),(1369,8560329699926144778374),(1370,110512261218452),(1371,69825498677328),(1372,81922005311538),(1373,9445746397715132317841),(1374,123708011364500),(1375,981897982156275784),(1376,292768063391268881),(1377,15436906601),(1378,1013427027905642644),(1379,14899929223),(1380,3837377684775725506565),(1381,6510092336),(1382,572025878663061569),(1383,81917643235378),(1384,981901280825409620),(1385,9335034403677772824780),(1386,122602056318993),(1387,1139534415682830529),(1388,532497),(1389,68723839246356),(1390,8389042196),(1391,5838782483),(1392,69827377815614),(1393,118209647952019),(1394,47834460635158),(1395,35738154827793),(1396,8486484173537817460935),(1397,69823350931504),(1398,1153061706366836926),(1399,314468809833471633322033012780),(1400,15089819494550180372486),(1401,14905446628856108064800),(1402,51682885484566),(1403,792726454291046533),(1404,17614238560735380151456110419145769004),(1405,563000534513369133),(1406,47834259144711),(1407,53332153016352),(1408,270245118056177705),(1409,8389140542),(1410,56628070391816),(1411,68723839320096),(1412,563007134804705316),(1413,262463237744544753136515039236),(1414,6510329941),(1415,8523620437),(1416,8523620369),(1417,11207893045),(1418,5152358506508939348184827054850199),(1419,633902376145346312359803166742),(1420,1153045212618539184),(1421,68725986951200),(1422,1139534415615606891),(1423,118209648001171),(1424,123708011348104),(1425,53332488618001),(1426,53332488560657),(1427,68725986893841),(1428,8818336396986193051784),(1429,6510329929),(1430,139652338819167),(1431,10134478898),(1432,981897982155816976),(1433,2535571097077574703578763847958534),(1434,53332421533776),(1435,57179973738535),(1436,5172640913089870573641432885280840),(1437,8264902533632448561248),(1438,122060220457095),(1439,122060220211335),(1440,2576170584952838601561957374214188),(1441,1040455223679312073),(1442,1842030526073356337),(1443,69825901322327),(1444,69826370846742),(1445,68726725271643),(1446,69826371108929),(1447,53332622811168),(1448,1071983720276877513),(1449,262463237744553761983627837444),(1450,68726724976693),(1451,8412679160296561352741),(1452,96768365977616),(1453,9298059812248247607377),(1454,2028404386586195586886435954900998),(1455,495453140125556784),(1456,92919471194247),(1457,1008926177124515936),(1458,126459139350633),(1459,15302156393),(1460,495453140527947798),(1461,454892702778335252),(1462,1153045214430625985),(1463,999917325514866823),(1464,572024230133956687),(1465,126455917649972),(1466,802215371997027567726993408004),(1467,15436677225),(1468,990909029164556421),(1469,486444288650321940),(1470,9335065932723455115348),(1471,120960574890117),(1472,5704745013),(1473,57179973722149),(1474,8560302672830822645896),(1475,2150158270771006118243477641109550),(1476,2109620689871492142604052427309102),(1477,139654956744791),(1478,32989308690452),(1479,9999712309),(1480,4612154448320481591313),(1481,17614339982688731633137785590465757223),(1482,896273505350877192),(1483,905316444571926581),(1484,563006585048834121),(1485,35738289143853),(1486,1040446426780844198),(1487,60480119504941),(1488,436895898468458528),(1489,2150150837085292667578302660231172),(1490,2150175606465544500002193808932908),(1491,563017031013433421),(1492,468426593351049284),(1493,262474118076930293647676858374),(1494,92368640942129),(1495,14942159966418610733060),(1496,55529364168745),(1497,77380587377129060528570528),(1498,55528894382085),(1499,1026899886589354065),(1500,7268503610982702424105),(1501,1148541614803255489),(1502,1153045214430617793),(1503,56630687899713),(1504,53331481927712),(1505,572016533216993321),(1506,936859236700815505),(1507,262469584605138265085242023957),(1508,572014334193246230),(1509,32040113293504824629272608),(1510,139651399532649),(1511,1035953271506542656),(1512,1035937878343753792),(1513,126456722956352),(1514,125357211328576),(1515,58830852202569),(1516,117111478468741),(1517,563017030140862524),(1518,309517049787010576661472133124),(1519,7084360440965059412075),(1520,2150150837689940076354300782198788),(1521,495449290224042025),(1522,563010433339228201),(1523,1144040760464023574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc435e8bc90dd1 0x10e406788df17ce 0x5042ff84dd15d2 0x163246fc47f08ee) (w 0x17cc4e982d507a6 0x17fc26e88df0bfe 0x20c07948df8282 0x12cc00a800f162a)) (q (w 0x11fc0a088df0962 0x24fc4b748df88ee 0x3cc21b80cf0966 0x3c04183110492) (w 0x50447480150032 0x10da041c47708fe 0x20c49fc4b106b2 0x16bc3a2408391be))) (q (q (w 0x240c29b882711bf 0x1b1c33c86e100ca 0xa045c048278e5e 0x2c543508404962b) (w 0x5045b685ff029a 0x2d025e4c8270bfe 0x1cec2f2857b03ca 0x8cc47985e70352)) (q (w 0xb3c032842503ee 0x19c429c83a10d42 0x1bc435e86df079a 0x12b42598bc90dd6) (w 0x20c26c814d0916 0x20e2ff814108f2 0x2db434683cd07fe 0x50426c84ad029a)))) (q (q (q (w 0x6044864b418bfe 0xb3c51985550436 0x2a44b7839f0622 0xffc3f580150032) (w 0x12b42598b411792 0x2db426c814d0916 0x243620a85ff0282 0xe7c5a0c311086d)) (q (w 0x133c3f580150032 0x1fae23b847f07f2 0x61406882890f45 0x55c41182690e46) (w 0xb3c307815b02ba 0x2a44b78249017e 0x137425884b3163a 0x11542ff814108f2))) (q (q (w 0x10da3d1c47708fe 0x20c1cf8b1d879e 0x11fc20a84cf0fd6 0x23a2267c90d08ee) (w 0x133c26e87a30962 0x133e0a085ff121a 0x1a7c2588abb0105 0x5042ff847d16fa)) (q (w 0x16c45684083899e 0x16c441347a387fe 0x13640a684ad0f46 0x17fc267808316da) (w 0x22a041c5b30282 0x2ecc10683ff15ee 0x3d41558425013e 0x1ec181830116b2))))) (q (q (q (q (w 0x5042ff80910482 0x11f423b8a308117 0x22c2d9840516da 0xdb204fc5ff0106) (w 0x16cc3ee86df107e 0x143c28b87230b5e 0x16421e8a3d0676 0x16c406680df05da)) (q (w 0x27c23f8b6d07ba 0xa0410885b30166 0x8e418082170606 0x27e0a080830bfe) (w 0x33c06f87ad0d25 0x16cc04f80ef14b2 0x17fc11c83010562 0x53a04fc1410106))) (q (q (w 0x8e4108809f15ee 0x27e04181410bfe 0x3400784250d41 0x2e0434f420d8bfe) (w 0xa0421285b10d1a 0x5042d985ff0d42 0x122c05f8958842f 0x10145b684dd08aa)) (q (w 0x199c16785b10cc2 0xf3400c80150da6 0x27c1068217073e 0x5042d985ff03e2) (w 0x1372041c0830116 0x20c2588141163a 0xb3c3d640838bfe 0x20411c81b68117)))) (q (q (q (w 0x8362458436813f 0x33c167826910c6 0xe7c007871d01e6 0x27740ae83cc842f) (w 0x86c508853b0b66 0x2cc41198b050352 0x14d410b805900fa 0x1c74108809f0152)) (q (w 0x231c0078015073e 0x50404188d903e2 0x145410d409f8bfe 0x65410b8059160a) (w 0x3c00a871d0152 0xe7c21283030432 0x7c404188d9118e 0x3320cac1410bfe))) (q (q (w 0x654108c88d0b66 0x3c00c85b10b1e 0x23640f888c712de 0x6562ff81410106) (w 0xbf2108c1410421 0x5ec32782a90826 0x71c0e8809f0422 0x642d8896f032a)) (q (w 0x231c46c81f1001e 0x1ffc0a085ff0106 0x231c007839f0e3a 0x50404188d903e2) (w 0x15ec2f340838bfe 0x150427b409f8932 0x156c5ae417b865e 0x290c37e41958ac6)))))) (q (q (q (q (q (w 0x12cc0e642118dee 0x19c403e86de839b 0x86e14e8b00842f 0x11143218a07085d) (w 0x15ec10384db0c5a 0x1f1c3c688a10e76 0x9a2197c5630b76 0x18bc127889f0856)) (q (w 0x19043038ae10c86 0x12942218aef0c8a 0x158c1d785bb065e 0xdb615d8480865f) (w 0x7d41d7c0010df5 0x10ae2de84da884b 0x111623589950ba6 0x1f7a215c5bf0855))) (q (q (w 0x1d459d44cf9366 0x1a862d887428c9f 0x16dc2a147a389d6 0x54c28947eb837a) (w 0xf32413c6a306a6 0xdd2431c4b9096e 0x15d433a43758b62 0x3400b81c9005e)) (q (w 0x1452486c1d50026 0xea41d2495982a6 0x25be25989d2874b 0xe7a503c2bd1691) (w 0x28c626e84d90766 0x25623fdc7fb13f5 0x11542eb495986a6 0x149455449fb884e)))) (q (q (q (w 0x2aa6000869e947b 0x13b618984ed13f5 0x198a4fdc1390e49 0x148c51e4abb9256) (w 0x24a435c4ad18a2e 0x3434686630b66 0x9aa331c0170026 0x18340b4818d0d4a)) (q (w 0x1acc34a862d0c3e 0x3455d86628d4b 0x672331c0170026 0x103420f419d8172) (w 0x102c25d87de9577 0x12ee35986950b4e 0x196257bc52306e1 0x16d45b24b018632))) (q (q (w 0x2d43524b1d89f2 0x1c8c40e8afb132a 0x9245da829f08d6 0x2cc656880008d4b) (w 0x16403d88d70035 0x2cee009800d002e 0x226c1a08ab50d35 0x61c2fa8ab90d12)) (q (w 0x199c13582b10d72 0x202c06d87af0b62 0x2c7412486a301c6 0x4c00b800d0cc2) (w 0x15e435286a68beb 0x206434480811642 0x1a6c2da865909c2 0x198c009800d002e))))) (q (q (q (q (w 0xfac58d46a5963a 0x2c8409386a71137 0x1a9a58dc66301ea 0x10dc24584b314ca) (w 0x1641f78af70676 0x3400b807b0036 0x16c435c8b1b0026 0x2d262da86aa9637)) (q (w 0x5c58d86551032 0x1ae43528013001a 0x1ae455c8b1d0b62 0x19842fa82490b62) (w 0x20660098017001a 0x1ae404181090d4d 0x2a0a084c6630f1e 0x10e4353835f079e))) (q (q (w 0xd8c084848b093a 0x1fe2541c6630026 0x1a6c4868a8f12c2 0x9a434480cf1506) (w 0x206435d82cf1466 0x92427c86630bea 0x2a3c17b81b68beb 0x9a434480cf0102)) (q (w 0x198c0a981511466 0x2ae435247f98492 0x9242d886b90d4b 0x4c00b800d0cc2) (w 0x48408c8a429033 0x19540c3826b1466 0x1ae43538ab91636 0x92433185b10bfa)))) (q (q (q (w 0x3433085f51032 0x1ae2541c013002e 0x1274353808315c2 0x2a0c35d82cf0212) (w 0x1662084c6631032 0x140420789c109b6 0x125c27a842f0f3e 0x17f40c386a70d12)) (q (w 0x9ac16282cb0d72 0x36c3d785b10cce 0x17d408486a31016 0x198c34a8661163a) (w 0x4c00b800d0492 0x131408e84cc8213 0x12442268946881f 0x24c44a184bb0b7a))) (q (q (w 0x147c57d8631081e 0x17f435c86a708ca 0xb3c16586670bf6 0x1acc34a87f9058a) (w 0x3408482490cc6 0x199a226c013002e 0x73c15882cf110e 0x4c00b800d09f2)) (q (w 0x33455a444d889a 0x28cc1348689019e 0x10541248253089a 0x113600b800d0212) (w 0x205c5438447105d 0xc6c18a85ad09fe 0xfbc02c8b3b15ee 0x54c0a88b59036e))))))) (q (q (q (q (q (q (w 0x34441181090d66 0x1a24124826901ae 0x113432f85231466 0x111e0098017001a) (w 0x122c2b985fb0bdd 0x2c445328b5f0cce 0x3400b80830d4e 0x2cca27fc6630026)) (q (w 0x654215836b0832 0x167447984fd0a02 0x6c1f784ff0d72 0x62c22382190482) (w 0x208c34480d101ae 0x198c34a8a3304d2 0x42459886690492 0x34226865f0a46))) (q (q (w 0x42220cc013002e 0x17ec443410994fe 0xb3c33381090d72 0x3400b84190562) (w 0x13e433181cf0026 0x1a2448689608213 0xb3c24e8555030e 0x1a9433044198cc6)) (q (w 0x924009800d002e 0x113628b8a3c888f 0x17ba27ec3cf06bd 0xfd41cf44ff8b1a) (w 0x136426e847508f6 0x1a9623d88c48a03 0x140425a84af073e 0x2cc07a45018bfa)))) (q (q (q (w 0x20661678ae08ff3 0xecc27e8a27090d 0x17f425984dd09b2 0x198c2dc80130282) (w 0x20be1408856890f 0x121c3538a5b0cb5 0x1a342dc869f06c6 0x97c1d644878d72)) (q (w 0x5c2db865908ca 0x16e434f8013001a 0xa8425d826e84bf 0x215c4ca818d01ae) (w 0xc8420f88170b56 0x97c130893b0166 0x11942db865911d6 0x1a7c56886b90d66))) (q (q (w 0x544084868d0b72 0x97e0098017001a 0x17f425988d909fd 0x1a6c12f86a70282) (w 0x1ae440c8667090e 0x2cc433484f9039e 0x1a3433185b90d3e 0x4c00b800d0212)) (q (w 0x9be2d9868c84bf 0x1ae2084c10904be 0x1a6a12fc26f1032 0x289426244198832) (w 0x16dc32c84e10936 0x16e435c869f08ca 0x5c084868d04de 0x121e226800d0026))))) (q (q (q (q (w 0x42422384651169 0x111e24381090936 0x20454782eb036d 0x9a451980cf0d12) (w 0x198c0a981510562 0x1ae42fd88870492 0x13e40e78487088e 0x5c20c86670d36)) (q (w 0xbae331800d0026 0x6dc10c85770f7d 0x192220cc15302a2 0x16420c86550aee) (w 0x3400b852315ee 0xbac19f83df0026 0xf144e142eb8212 0x15fc0c386490a0a))) (q (q (w 0x1a245978a8e867f 0x42412f8249067e 0x198c17586a70282 0x13fa12fc44d0d36) (w 0x1a7c59886690966 0x97c33385fd0a02 0xef427c81cf0d36 0xbac35381410212)) (q (w 0x4c00b800d0cc6 0x12cc5138a3084bf 0x16e42fa8692867f 0xcfc3518b310cc2) (w 0xbac35381410bfa 0xd7c00b800d0cc6 0x4241de825f06c6 0x1ae212fc4f90026)))) (q (q (q (w 0xde4252833f8f8e 0x1066009800d002e 0x19a404184ab067d 0x97c35d857f0832) (w 0x3400b82eb0d4e 0x42608486630026 0x97e2fe84b309b9 0x1a4a175cba90fbd)) (q (w 0x290c26285b9020e 0x5c006866107d6 0x41e1f588390026 0x41a11bc611046d) (w 0x16e4346433f892e 0xdac18b87df16aa 0xcfc33484370676 0x166435b83cb03fa))) (q (q (w 0x14a42ad8b4b0b3e 0x4c00680170cb2 0x122c1f586b30d2a 0x41e2da86b9020e) (w 0x27820fec1090ce9 0x16c4083433f858e 0x41c233869e820f 0x106609684cc820f)) (q (w 0x111e18a85610f25 0x41c226c3eb0831 0x121e2ba8960820f 0x140a1a5c9e70695) (w 0x9ba25dc505143e 0x14ec32a865905ae 0x42435788270a7e 0x1a6c1bc85b10d3e)))))) (q (q (q (q (q (w 0x4c00b800d020e 0x16d4554882685af 0xa7c34944ff8a76 0x1ae40a8828104c2) (w 0x3400b80b305ae 0x11941d645f58026 0x24bc34685b90d3e 0x14d427f86590bea)) (q (w 0x424357802f0caa 0x1a6c0ea81c90cc6 0x4c00b800d020e 0x17d605982d70d72) (w 0xbc27f85350ca9 0x1aac33181090d5e 0x41c34d81d50392 0x13fe0098017001a))) (q (q (w 0x1a7c308c46510a1 0x19545bd868d0b72 0x198c08486af005e 0x4c00680170392) (w 0x17d427f855b03aa 0x41c34d82d70d72 0x41e1678a32805f 0x163a0e4c25304dd)) (q (w 0x73c4ac83530ffe 0x203c32c41cf8722 0x1ae434f84710b6e 0x4c00b800d0392) (w 0x7f20eac5b90502 0x7f60098017001a 0x1982137c5b716cd 0x9bc16bc0010b72)))) (q (q (q (w 0x9be0098017001a 0x11c42118b010cbd 0x1a7c05981cf0b6e 0x4242dc82610d5e) (w 0x1ae401786a702a2 0x9bc33481d50392 0x7260098017001a 0x11c40e7c8571145)) (q (w 0x174c19785d083ab 0x16ec35986951196 0x341bc86b90d76 0x1a4c14f8013002e) (w 0x341bc86b90392 0x2d22137c013002e 0xe7a197c5990ab6 0x2d9a1cfc47b08ea))) (q (q (w 0x12d426e44ff8b6a 0x5042fe8bbb073e 0x54c1e78b9c8beb 0x14542b9832e8cb7) (w 0x17d41ee865b06ba 0x50428081090d5e 0xbc353815309fe 0x341bc86b90852)) (q (w 0x9bc3318013002e 0x145c29987fa82a7 0x54e0a9869f0002 0x7243498a7f0d71) (w 0x20c0098017001a 0xbc35381530cd2 0x198c00b800d0026 0x196c1cf426f8d3e))))) (q (q (q (q (w 0x50412f86af09b2 0x9bc33185fd0212 0x19a401786a70966 0x4c00b800d02a6) (w 0x22e067808a84df 0x1eb2197c7110876 0xcbc35d435d92d6 0x5c00680130cd2)) (q (w 0xbc35380830d72 0x54c33481c90d26 0x4c00b800d04de 0x11543fe84ee805f) (w 0x198a0a9c4230b4e 0x12cc5a0402f805e 0x27c43ef41c9805e 0x33c49c89470936))) (q (q (w 0x194c521848b087e 0x8ac0178311060a 0x2d8c09582e10442 0xe6c1c783950392) (w 0x1a2c1bf426f805e 0x9bc55f807f086e 0x4ec00d8311061e 0x4ac17082310caa)) (q (w 0xe3c1ca81c916c6 0x1a4a09dc02f0736 0x4ec33085b90522 0x173a09dc12b05be) (w 0x18c44a841c98ac2 0x147c289867484df 0xe7e01783110a2e 0x111a09dc2bb0275)))) (q (q (q (w 0x27bc33344ff88da 0xc4421e80cf0276 0xbc5a0848b005e 0x14062dd88728277) (w 0x27722fac63d0975 0x2d02329c5270b6e 0xbc332878d0916 0x20c4b3465b859e)) (q (w 0xe3c1cd83950276 0xe3c172865b005e 0xb96017839b072a 0x15cc28a81810aa9) (w 0xb9440285e70cea 0xb9601782cf0622 0xfc455f8bc50035 0xc3c1cd83dd07d6))) (q (q (w 0xbc1c783950622 0x6c2458a628037 0xb9433384b316c6 0xbc1cd838f072a) (w 0xbc18884370037 0x196e2da866085cb 0x2dec49a80b311a9 0x196c32c855b02ba)) (q (w 0xc3c29a80010cc2 0xe3c1ca82e513d6 0xde4332802f0736 0xe3c1ca82e513d6) (w 0x112a32dc02f0736 0x112e445829d02c6 0x58c2de847311f9 0x2d5446585d70b32)))))))) (q (q (q (q (q (q (q (w 0x19d414f855b14f2 0xdfc1c183dd0a7e 0x16c433285270102 0xc3c18285b50cb2) (w 0xe541cd8abf0622 0x196c32a802f071e 0x4589839e860b 0xb9418289eb0cc2)) (q (w 0xbc1ca838f0736 0xe7e28b8000860b 0xb944f5865305ad 0xbc1c783950736) (w 0x3da16bc3050d26 0x1edc3ef40f78632 0x11cc230828d0542 0x196414f88ca860b))) (q (q (w 0x1a4c1bc86650b6a 0x14cc00086610b72 0xe5417289eb05ae 0x194e017839b071e) (w 0x175c2ad85b513b9 0x14cc0008661053e 0xb944f583790cca 0xbc1cd838f072a)) (q (w 0x16e4349465585ae 0x14cc00086610caa 0xe5417289eb05ae 0x1956017839b071e) (w 0x14cc000866111aa 0xe5417289eb05ae 0xbc187839b071e 0x172c2dc8693159e)))) (q (q (q (w 0x198432985a50caa 0xde429986650002 0xe3c17289eb05ae 0xb5e017839b072a) (w 0x2b1a172c4b1158d 0x5043de4379895a 0xe6e2d18430872b 0xe02056c5f90159)) (q (w 0xa842e8438187fa 0x89c38285d08963 0x168c41d42278542 0x2dc418288ca8ca7) (w 0xc162ad85bb1056 0x24dc390804113d1 0x118c22b83eb10ba 0x31c33444578632))) (q (q (w 0x11c450444638186 0x1c403486688cab 0x2ab405f88008cb3 0x197e43b892c8cb7) (w 0x1dca117c22f15cd 0x11943c246638b6a 0xdee1bd841c8ccf 0x1e1233ac03716f1)) (q (w 0x144508468b9252 0x11ec23a800e80a3 0xac43d646958cea 0x1aae1458b0a8d37) (w 0x175a082c1050bad 0x53a357c2a10ac6 0xa7c40e40338066 0x5542dc86f10d67))))) (q (q (q (q (w 0x1ade3a785b10f0a 0x172235dc29915cd 0xfec40d45c98b42 0x1c161998901070e) (w 0x1332097c12f1581 0x10f2390c4651262 0xe5c242479381be 0xd4400747b7871a)) (q (w 0xecc1e6471d8e3a 0x2b123dec44f07a2 0xfe41e64335866a 0x7ac2f847bf87fe) (w 0x11762bd845c83d7 0x1fee07080df0d25 0xd3a2fac5f50c59 0x14dc42e893700ba))) (q (q (w 0xcec3dd47fd87d6 0x206e1d984049033 0x1f1a413c55b1785 0xdd437789190952) (w 0x8f40bf44a98852 0x1f7c4e88a6082ff 0xb2425184ab09b6 0x29ec5d388e505a2)) (q (w 0x149437586db0b76 0xb4648c86e90d7a 0x1b8c16880830ddd 0x77453c42d18952) (w 0x1ba2254c55f14c2 0x20e619d83530d52 0x21de2f889db05f5 0x173a443c24f1615)))) (q (q (q (w 0x12d41e646538ca6 0x167a227c44f08f6 0x1b9a45ac5370452 0x1fcc12f48c590e6) (w 0x1b7a46ac2db0dca 0x2dfc3fd48d98a66 0x24362da891e91d7 0x289a431c8630875)) (q (w 0x2c9c338492d81f6 0x1b8c00086e09263 0x1b6445c86f09277 0x1ef404189d307f2) (w 0x2ada45cc3d306ea 0x22e4372845507ba 0x17ec0d786d89287 0xf744a186f10bde))) (q (q (w 0xf4c45c86e508aa 0xf7420c48b98f7a 0x23a4372894388aa 0x256624188b99172) (w 0x223235dc2350d75 0x1c141768967819a 0x236443e891f0102 0x256426985171172)) (q (w 0x29ac3724959921a 0xf741e683f51383 0x267c37183b308aa 0x11d44e049c38f7a) (w 0xf744cf86e31386 0x1b9a4e1c7bd08aa 0x267c37149019202 0x1ef44e186e10002)))))) (q (q (q (q (q (w 0xcc4a249c392b2 0x2c2c135403380e2 0x18ba4a2c5ab081a 0x2dc3098b0b131e) (w 0x1af402e89451146 0x21741b886e70066 0x24a436c89950d5e 0x33c3fd833b003a)) (q (w 0x4371843b086e 0xf3420284750dc2 0x11541ee86eb0db6 0x1bbc4ac83b30f7a) (w 0x134c4e186df1172 0x69c0c085148067 0x145635e823300ca 0x16fc111822d099d))) (q (q (w 0x21cc2cf85a10b7a 0x14f4286422d8ab6 0x1bac36d822d0dce 0xf3c1e983bd07ba) (w 0x19c428a83f90ce2 0xcc1e983cf07f2 0x22e4377895908aa 0x29aa019c9c30dbe)) (q (w 0xcc372845507ba 0x8b421b86e2845b 0xecc3de803313fe 0x3240a540339386) (w 0x218c50b87fb0c0a 0x1b9c2ad897b0de2 0xf74203807d0b6a 0x22e437783b30f7a)))) (q (q (q (w 0xe5c01986e912b2 0xb3c48c8a7a8297 0xb42116ca270de2 0x1b642ac855b1202) (w 0x285c378892912f6 0x120a168c6e90ff6 0xecc346871d0296 0x1344168414b9172)) (q (w 0xf741e7843b0296 0x256445c86ef0f7a 0x8b41e6414b8066 0xcc0a583b307ea) (w 0xf32116c8b90dde 0x1bc43388a2707ee 0x1b9426687a10262 0x11541ee814b045a))) (q (q (w 0x52e45c86ef0766 0x2dba116c3150845 0x1b62168c4fd0fde 0xa0414c82b105fe) (w 0x289c37887b315c2 0x23f42ce821905a2 0x1b8422389950d5e 0xf7436d844108ea)) (q (w 0x1b7c4ac87bd08aa 0x1bbc01986e90296 0xb4626984d11172 0x167415883990db1) (w 0x24645708281152a 0x19c43cd86f10f66 0xb441e687bf15d2 0x11541ee84d109a6))))) (q (q (q (q (w 0x52c36f89590766 0x22e437780330dd2 0xb443db840285a3 0x52e45c814b0766) (w 0x1af4470882f0b89 0x1cb41b8806501b6 0x1efc1fa86710dbe 0x13442698475079a)) (q (w 0xecc22a83dd0d1a 0x52c37180010dc2 0x1ba445c86ef12b2 0xf744e086d90066) (w 0xb460a586e308aa 0x11d43df86bb0ce1 0x22e437789430dca 0x52c37180010dc2))) (q (q (w 0x127a168c2d112b2 0x22842b0859d0446 0x1efc48c89950ce2 0x79c4cc86e508ea) (w 0x1bc42dd87b31056 0x1b8c00086e105a2 0x256401986e90296 0x1bac36d88b90dde)) (q (w 0x1e6a019c45507ba 0xaf42f1414b879e 0xb462da86e68447 0x11ac37243cf8ab6) (w 0xfe63ee86ee87ef 0x17dc2b983cf0b31 0xf740958b070562 0xf3e37087dd0dde)))) (q (q (q (w 0x1f6a0d7c3eb035d 0x1a201c6ef063e 0xf741fc883f1072 0x5640ee86bd0b3e) (w 0x13bc18984030fbe 0x15f42bd8919103e 0x1cec37586db0c66 0x17942e085a10bce)) (q (w 0x1e3c3778375059e 0x26c4511400789ca 0xc1e013830687f3 0xdd2201c48b1619) (w 0x120e36c84478106 0x10dc24fc33b0a05 0x84c28944cf8b4e 0x162c2c783530a76))) (q (q (w 0x1346036837e8427 0xdd421c80cf140d 0x1b9c1ba88390916 0x1f12269cb4d0b5e) (w 0x24644f784fd819e 0x10e2286c37509a6 0x834286451586a6 0xdd4269891906a6)) (q (w 0x14364eb838289a7 0x8c435e853f0376 0x60409582e10432 0x38403b82bb04da) (w 0xdd41a9869d0ff6 0x9445a941bb819e 0x9b4134818d049e 0x4ac170822b0442))))))) (q (q (q (q (q (q (w 0x1b6c3fd801d0576 0x1ba406783750dd6 0x206437441bb8376 0x1b9c51687c5087a) (w 0x15cc0dd83750b5e 0x13342ca82e08b17 0xd4c37487bb08ce 0x17dc21c82b10676)) (q (w 0xdd42d786e7145a 0x1bc40dd85b10dc2 0x1b84527858b09a6 0x23ec372458b8b62) (w 0x134c37883750b16 0x9ea0ddc12b0376 0x1274378424f849e 0x120e0dd848289a7))) (q (q (w 0x16bc3738a2d000d 0x2594003c6f1093a 0xdd424186e5079a 0x163e09686e48b17) (w 0x289c26945958906 0x20e450b86f089a7 0xdd424584d306a6 0x120c37285af0dce)) (q (w 0x165443344d3872e 0x1b942c587dd09a6 0x191c2ed44d38906 0xd3424582ab0ada) (w 0x1bc42b985f1142e 0xd4c37488390f76 0x1b9c516868d0676 0xe340dd86d90b5e)))) (q (q (q (w 0xaae24186e506ea 0x16c43708403086d 0xaac24186e506ea 0x17ec00342ab89a6) (w 0x1b940dd86d90556 0x214c2f240078906 0xaae18a88648377 0xc5616d87f30095)) (q (w 0x28bc371886b00ad 0x13c00386ef08d6 0x13e18a804b024e 0x1bbc1ba8ad51679) (w 0x19c402786df164e 0xc540258127027a 0x13e59386de8097 0x1b8c1ba8a930ddd))) (q (q (w 0x6fc0bf81bc80af 0xc560988afe82ff 0x14cc36f85b512cd 0x24008851702fe) (w 0x3ca025c04b00d6 0xcc26c417f81c2 0x232c168448389ba 0x120c245842f0b46)) (q (w 0x1bc42fe85c50502 0x1b8407980cf1182 0x15c00086ef0dca 0x12c0bf86e306ea) (w 0x292a025c06b0d1a 0x15e1ba86ef08d6 0x5fe37784150fb9 0x33421e8355009e))))) (q (q (q (q (w 0x2400880e101e2 0x19c416d87f300d6 0x49c02b804b027a 0x4f433882db0fe6) (w 0xd6c21e404b8096 0x2c4228871c809f 0x1a3447587930876 0x10f202bc4270652)) (q (w 0x1b7c1aa80cd81c2 0x162e49486d889a7 0x1bbc2da83050dcd 0x243437586db0b62) (w 0x1fec0738aa48b2b 0x1bbc2fe858a81cf 0x12cc07485b10906 0x16562ca86f111f6))) (q (q (w 0x11543388b250dbd 0x1fec073807100ee 0x1154444843a81cf 0x31402b85c581ce) (w 0x1b7c26980770d26 0xc4c5ca843c80af 0x1a4c06285c5084e 0x171602b890d00b2)) (q (w 0x2cfc338848b14c9 0x1fc2323c05700d2 0x1c433883ed0262 0x15e02b86470b8a) (w 0x15c1f6c5950dc9 0x15c07383ec80af 0x4f449887f280af 0x17f424140e78db2)))) (q (q (q (w 0x1f7a2cac4b307db 0x39c07a45c58922 0x15c3fd89290192 0xe9c0b340e782fe) (w 0x175c2bc85bf0c8f 0x257c2ad893510e6 0xcec1a986e909c2 0x115401986e706fe)) (q (w 0x23ac2da83310dde 0x243407386df000e 0x15c37587fb003a 0x11544d1887280af) (w 0xc4c2768427074e 0x4b452184d281cf 0x1b9406480c50036 0x15c21d848b11f6))) (q (q (w 0x26fc0738a788037 0x6c2d886ef0ab6 0x243437586db0aee 0x138402b88630742) (w 0x24343dd868f0406 0x6e02b843d0676 0x1ba41a98b2b0dbd 0x23ec372843d0036)) (q (w 0xb4402b843b0916 0x39e24f84388037 0x1bc402b88750f1d 0xf3200dc17f0036) (w 0x77c170405788f6 0x15e23a805682ff 0xc642ad86170841 0xd4c29f8a0e83bf)))))) (q (q (q (q (q (w 0xd4c28643a78102 0xfe40ca43cd8d3a 0x2d42e985d70b42 0xa7c124851f0e46) (w 0x134e14c86f8893f 0x1436148829f0e0d 0x1d04371887f0eb5 0x1cbc43f873c8c2f)) (q (w 0x1a3e18c88248d1b 0x28a416e85930bc5 0x2a2396c2930b76 0x1d3a3cdc47508f6) (w 0x15b412a47b79016 0x15b6017834c84ab 0x1324265845915f1 0x207c0dd4459969e))) (q (q (w 0x17042d7883f0dce 0x179c2f2857d0af6 0x1b6c24589c50586 0x17420ddc01b0dc2) (w 0xa5e14b82dd03c2 0x2df23dec51f13c5 0x12bc05647db88fa 0x2760e5809c815b)) (q (w 0x28ea12fc14104bd 0x14c403147dd8a5a 0x1fbe2938a3880c7 0x22521bdc31906f5) (w 0x1e438243098612 0xc1629383048e0b 0x18ca3f8c30b1289 0x4e45e546339342)))) (q (q (q (w 0x14c3f183828ff7 0x2cc000851705ae 0x2494485891e80a7 0xbb407a80530e0a) (w 0x1024275808101e6 0x14e0a080010a2e 0x29fc382c5350da9 0x4275805310fa)) (q (w 0x42db89c880a7 0x2b0c03782d68fc7 0x20444685b705da 0x5040298a350fc6) (w 0x18ba029c001082a 0x273a303c6410c0e 0x16dc43e43ab8756 0x1caa3f1c0011392))) (q (q (w 0x106c04d84e70ab2 0x1f8a395c2930626 0x420487051216 0x2abc38347e389d6) (w 0x10c40678ab49033 0x107418983830676 0x102444b84710166 0x1f8c04080010a2e)) (q (w 0x20642db86ee8863 0x14c0008431124a 0x262c183405389d6 0x2f7a183c41d083e) (w 0x14cc39e44318a9a 0x29fc2db88d88fc7 0x3c16b48199246 0x13ac40c87e2905f))))) (q (q (q (q (w 0x2072029c0530002 0x206614e897d03ca 0x1d12156c1c70559 0xf9c5d0483989d6) (w 0x1be402986fa87cf 0x218e4d281a290a7 0x21963e385910989 0x21d606f80e10d21)) (q (w 0x9823e1c53b0f85 0x12cc563487f818e 0x13ac2d88746912b 0xea40e448978eaa) (w 0x1f406580f48393 0xfc40988a709173 0x1b542d886c68263 0x7fc103850891c3))) (q (q (w 0x9a447882588a13 0xecc26e48eb8492 0x3ec21b48f189b2 0xe2609f838881f7) (w 0x1e72480c91506e5 0x2a8a485c525030e 0x4fc486c683024e 0x31c07a81410e0e)) (q (w 0x31c0618664924b 0x14c16c87669263 0xe0619583809287 0x1cf22abc0770aad) (w 0x2d6c59149459486 0x9743e449598d06 0x1a43324967903a 0x37c332497b80e2)))) (q (q (q (w 0x119c3a6498f81c2 0x122424d87fa9333 0x1df44d0c133128e 0x268e2dc874d0e4e) (w 0x94458549a58e0e 0x894142826d04d2 0x1c9c3be86d50f12 0x1d9a112c12b0576)) (q (w 0x263c03b8925134a 0x16e43a689430eb6 0x239c38349b185b6 0x4fc0a087850d06) (w 0x49c43387670f9e 0xd5421c848b151e 0x1d6c4c780c30cca 0x31c2dc874d1286))) (q (q (w 0xfc409e868291cf 0x49c4d184cd0e0e 0x263c492876708ce 0x250c3ad8ab501ea) (w 0x239c04085b90e9a 0x12cc595876691cf 0x239c39e85f70916 0x16e43a689430eb6)) (q (w 0x1d9c03a89249347 0xba421d89a5131e 0x1d344a1875b0bd6 0xb9c30c45eb8b72) (w 0x17bc2598767134a 0x1d6c35c89a30bd6 0x17ae2dc874d1286 0x269445682f11651))))))))) (q (q (q (q (q (q (q (q (w 0x199407a89250ece 0x17ae13085eb1132 0x10ec13f845101f9 0x17ac06f80b18162) (w 0x16e43a689430eb6 0x2c444c427f84c2 0x1d344a1875b01e2 0x219a058c2610b72)) (q (w 0x3a4492876713ea 0x1d6c09380b1131e 0x2c62dc874d1286 0x2c407a8b1f1131) (w 0x1d344a1875b04fe 0x16dc48040b18b72 0x1f8c02c807b16b6 0x16e43a688e70e7a))) (q (q (w 0x4f45ad8a6c84ff 0x1d3447389a5024e 0x9fc07545eb8b72 0x250c3ad898f0bd6) (w 0x2c40b785b90e9a 0x3bc486870684ff 0x9fc3b38abd0712 0x1d6c058816f131e)) (q (w 0x2c62dc874d1286 0x2c4070806b01e1 0x16e43a689430eb6 0x10e419d87a48163) (w 0x2a8c341427f8916 0x1d9c0a0813f0e0e 0x263c07981270bd6 0x2c40618899018e)))) (q (q (q (w 0x16e43a689430eb6 0x102c20685ac8163 0xdc21c4c423083e 0x168c1f185e9078e) (w 0x1a0c20f8389059e 0x2cfc4bd80b30916 0x1cf407980ef00b2 0x1e1405887050efa)) (q (w 0x1d6c070803b0022 0xf8e2dc874d1286 0xd3a2f4c0e112c5 0xdc418c831b07e6) (w 0x191430f863d11da 0x25408081248637 0xfbc1b8831b0792 0xb3c237845f0252))) (q (q (w 0x25ec3418b3f0916 0x1cf41f180f300b2 0x94c393877d0bd2 0x1e1405887050daa) (w 0x1d6c070803b0022 0x462dc874d1286 0x1de204ac8bf0ef1 0x4062aa81870f8a)) (q (w 0x10e419d83530129 0x1d6c4d881010916 0x2c436a87051286 0x25615e85b90e9a) (w 0x1d6a080c3ef0d05 0x16e43a689430876 0x28c4bd8100824b 0xdc41b783c30b5a))))) (q (q (q (q (w 0x3b4224877d00b2 0x6040c385730ef2 0x15542f385c10086 0x49424585e513de) (w 0x1b5438280111262 0xaf42dc874d0162 0x2563c280950e7a 0x263c080c01d0449)) (q (w 0x250c3ad8095019e 0x2562dc874d0162 0x16b430a81d30ee1 0x16ac12881850b6e) (w 0x128c134826d0b52 0x7439e82cf0956 0x2c7c067898f0aae 0x27d43b38abd01ea))) (q (q (w 0x250c3ad87270efa 0x1e1438280111262 0x16e43a680b10daa 0x1ea204ac0950e0e) (w 0x1e1404a80ef019e 0x2452008c0111262 0x1d3402c89370b6e 0x1c1407983630b72)) (q (w 0x22043a640958162 0x126c32241258b72 0x183415581250922 0x740c285ab04a2) (w 0x33c4c7826d04d2 0x1d6c393877d012a 0x1d3405886d51286 0x24c0d140958b72)))) (q (q (q (w 0x8a445a81e50abe 0x126c1f387df07d6 0xb2c162811d0922 0x1b542ee87270efa) (w 0x1d3405887050022 0x22043b380950b72 0x24e2dc874d0ece 0x28d42f48b1f0cc9)) (q (w 0x16e43a689430eb6 0x24e049873d012b 0x1c1a092c0df11f5 0x2bb440d41018202) (w 0x17f412f8a450c56 0x263c4988101072a 0x2c435c80cf01c2 0x1d6c00880930966))) (q (q (w 0x16e43a680951286 0x250c3ad801111f6 0x4604985b90e9a 0x1a0a049c2bb025d) (w 0x44093813f123a 0x26943b387070576 0x49c527843a812b 0x5043b389430eb6)) (q (w 0x16e43a68011012a 0xf743e68b5a8203 0x12dc25c84c703f6 0x2562094c48b086a) (w 0xcec485877906a6 0x263c0748129086e 0x250c3ad8101019e 0x4f405881270daa)))))) (q (q (q (q (q (w 0x1d9c2dc874d08ce 0x2c600880950282 0x119c05889f50991 0x49c04a81410ece) (w 0x462dc874d0022 0x26fa04ac2b70be9 0x2b2440b40b18a36 0x40629885a71366)) (q (w 0x173a094c4710711 0x1d742dd8a7b0b22 0x1d6c238875d059e 0x4be06587410b66) (w 0x2caa0e9c46b0ddd 0xfc459141fb8916 0x168c2de81aa844b 0xfa41f281d30b9e))) (q (q (w 0x1bbc375859f07d6 0x1b643f983ec8357 0x6c37041d38dca 0x1b6422386ee8453) (w 0x61c28986e88557 0x119c1bd42b78302 0x29c47e87fc8637 0xf1c32288170c7a)) (q (w 0xc6c0d084e917c6 0x1b6c375855d0abe 0x17403189530852 0xfac42d833b056e) (w 0xc6415586e5126e 0x1c2a483750dbe 0x14ac0cc84e50dde 0x20942b7845680c7)))) (q (q (q (w 0x1bac15586e500c6 0xc641ba84290db6 0x1bbc00386df0a56 0x1bbc1ba82290bbe) (w 0x1724314893280c7 0x21cc2eb815f0b7a 0x29e2ad852b126a 0x16f4103803509e1)) (q (w 0xe4c46582dd0b42 0x23fc1188be50786 0xa64295855b01b2 0x1b6c3758063006b) (w 0x416082885081b3 0x18c36d86eb0609 0x1bc422a882a8343 0x1b943f981d309ae))) (q (q (w 0xfac26080a68453 0x1b6c375848b0452 0x36447f83dd0ab6 0x10b2114c52b00c6) (w 0x29c2d185c906ca 0x42ad88730bae 0x1bc2053c52b11fe 0x11543cc82ab860a)) (q (w 0x6ac37287f3014e 0x167c1e183dd0452 0x1b6c375800117ca 0x1b642ad85c70a56) (w 0x1b82053c06301b2 0x29c371801b08e2 0x85c46d41ab80c6 0xd4c46a83f1104a))))) (q (q (q (q (w 0x1a3c28086df0de2 0x1ba42ad852b0356 0x1b8403180d90db2 0xf7405386e30036) (w 0xc4c1a9837e814f 0xfc450586df042e 0xf7400d86e10d0e 0x14ac053859e8357)) (q (w 0xaaa053c0630ab6 0x18c36d86eb0b2a 0x29c1198671027a 0x36436c84151276) (w 0x41426642298a56 0x8a437284650356 0x156c29584151276 0x9aa0d5c0630dd2))) (q (q (w 0x66c2df839d0f22 0x24d4439811102be 0x156c29586db0dd6 0x1b8400d86e3014e) (w 0x18a0d5c0630356 0x1efa114c1ab08d6 0x4f43cc8395095e 0xaac0d086f08557)) (q (w 0x6ac22a82290dca 0x1b6405382330ce2 0xaac1fb40a781b2 0x29c41386f108aa) (w 0x14745f240d980c6 0x192c1c141a18ab6 0x167c36f82170336 0x16fc47e88ff062e)))) (q (q (q (w 0x24406c88730b7a 0x6642a2852b0db6 0x2c418984e509f2 0x6842ad8a7902b2) (w 0xd82048c063014e 0xe1c3f98595009a 0xfbc36f81d306fa 0x29242cf86e507ba)) (q (w 0x1bc404886710466 0x151405888270626 0x14ac0cc84e505b6 0x29c27c80630ab6) (w 0x1b6c37580348123 0xd603180910db2 0x132a031c87104d1 0x16342fb409187be))) (q (q (w 0x4cc1f58a6c814f 0x36623281ae8163 0x1fea0acc9290ddd 0x27e15e809f1282) (w 0x6862e182c7049d 0x9cc318811d12a1 0x174c2e781e70596 0x1bbc23286db0dd6)) (q (w 0x34a08ec6df000e 0x1074183802709c6 0x168c2de85bf083e 0x11942cb84188357) (w 0x19b20d7c0070dde 0x167426181b3128e 0x6ac2e7849b035e 0x1bbc23286eb006a))))))) (q (q (q (q (q (q (w 0x1af443e86df000e 0x61c3e186e8835f 0x164c01e42298302 0x107401381af139e) (w 0x9b42d58251083e 0x6ac2e7811d04ce 0x1bbc232887d0dd6 0x1b9c36f8229000e)) (q (w 0x41201ec6bd006a 0x41623287210ac2 0x23342e785a3060d 0x18a431c8b74823b) (w 0x8413c861b0c42 0x4742cb81a70346 0x41401e84c507ca 0x1c37784650452))) (q (q (w 0x1b9c36d86eb0dbe 0x8635e887d006a 0xf61f584650831 0x1bba082c5631169) (w 0x1b9c01085af007a 0x1b8443e80351276 0xb42010c6bd0dca 0x8635e8021006a)) (q (w 0x10a41ba83f70ddd 0x16d452986e0806b 0x231201ec10b123e 0x24ec21785b50b46) (w 0x1bbc08580db007a 0xd601a842906ea 0x3d405080310d25 0x85c09e824105da)))) (q (q (q (w 0xf741f583f10ce2 0x86010804b0dca 0x1b7c36c800702b1 0x119c26683eb0042) (w 0x1b8c00d86e10dca 0x181a010c58f006a 0xa8425584a309fe 0x1b7c3d9878d051a)) (q (w 0x11c42dd86db0dd6 0x2ef404b4031859e 0xd601085fd072a 0xf3a01ec61d0041) (w 0xec401e85b5123e 0x14c3708033084e 0xd436c80210dc6 0x14c37084270762))) (q (q (w 0xf601980210dc6 0xdd437780350b15 0xb1458540338066 0x69c0828af50366) (w 0x36c03288ed0466 0x12c24586bd048a 0x19c435d86d903a6 0xfec1ff86df11b2)) (q (w 0x31406486930066 0x12fc36d86eb007a 0x8437180530dc2 0xce1ee83750dde) (w 0x1e6201ac37502b1 0x17f40a18483089e 0xd436c403d8042 0x14c3708033007a))))) (q (q (q (q (w 0x19c201ac0210dc6 0x2eea01ac03515b2 0x8401a86d90066 0x15c25a81d28067) (w 0x1b8425f80350066 0x1bc401086e300a6 0x12fc49481d28067 0x8437880330966)) (q (w 0xf61cb8a16806b 0x1bbc01080830065 0x210c241404b806a 0x17e4259804b0db2) (w 0x8401980350dde 0x6ec21b40338de2 0xdd401080830db2 0xd600388d90066))) (q (q (w 0x16642ce81e1046d 0xd601a86ee8097 0xd40198711086d 0xcc460803480af) (w 0x1b8a01ac0570dc6 0x1b8202bc03311ba 0x15c00d83530062 0xcc1678033006a)) (q (w 0x14c2da86e08063 0x236448f83530dc6 0x135a02bc0350042 0x23a41ee83ef1156) (w 0x1b640dd803506b2 0x1c36f80330106 0xc4377805706ea 0x16bc41f40218042)))) (q (q (q (w 0x6c370802106d6 0x1bbc00383750dbe 0xd419d80570062 0x168416785e2800f) (w 0x1ba401a833b0a06 0x1c5b980331232 0x6e5968b0c800f 0x178414d83c315dd)) (q (w 0x102c1d187230f2e 0x2fc41884230b46 0x1d42010c467098a 0x14ec3e84031961a) (w 0x1d54398844106ae 0x15f42ba812909b6 0x1d0438987570af6 0x4bc2ce40338076))) (q (q (w 0x1d5c18287530066 0x31c33480b30e26 0x20ac10c85dd0186 0x2654065874108e2) (w 0xd6065874108e2 0x174c0198281108d 0x1d5c18287531056 0x1d0423881410e26)) (q (w 0x2cc01a89950b76 0x11c406180c70cd2 0x1d4a019c0cb0e82 0xce01985270b6e) (w 0xce01985b30021 0x2b4a01ac18310c5 0x16c402bc0ad0cba 0xe3423f8b38812f)))))) (q (q (q (q (q (w 0x25e3a88363012e 0x1a082c4af0729 0xf14281410b86ce 0x4a62db8006823b) (w 0x4be23b847f13d5 0x520acc2a9000d 0x20e20d5c37905ca 0xf2c30341af8b62)) (q (w 0x2bba0ddc78d0bc6 0xb5a0e9c79714ea 0x156c37a41e1818a 0x13e070804e842f) (w 0x1d32114c251110d 0xf211bc75b1286 0x25a4104424f896e 0x8042c0818b051b))) (q (q (w 0xa2c4c942a1859a 0xaae22a865e8553 0x11542e68bb9084d 0xd4c26882d6856f) (w 0x7fc1a442c78d3a 0xb4612487ad04d6 0x812172c4b70875 0x17a416b420588f6)) (q (w 0x1332183ca35163e 0x37c55a43178782 0xa7c4be431b8186 0xd3e029874e8693) (w 0x14c3a343598eba 0x295c39f43618eaa 0x20ac24e886486cf 0x5d443f436b88ca)))) (q (q (q (w 0x1e3411d87b282eb 0xdbe3d187508477 0x17ca0d7c1af0ea5 0x156c3294375895e) (w 0x1b0c05982b686f3 0x52215bc15d126a 0x72419141498556 0x156c41042ab919e)) (q (w 0xe4e2ad89ac86fb 0x10ca1cec6ad000d 0x10fa06ec0dd0686 0x3da1e0ca8d019e) (w 0x156c1c981df082e 0x37c21d40f78a52 0xf0e07082d683bf 0x9b21e4c13d0c15))) (q (q (w 0x8a623c82690452 0x2b4a1e7c585154d 0x3c00a80190276 0x10ea09dc47f08fa) (w 0x16e400343df8786 0x11e414e86aa87c7 0xf7e0ef83de87cf 0xfa630585d50a95)) (q (w 0xfb605c80c107cd 0x156c4ea84ed06f9 0xfce47188f886fb 0x11942ad81231309) (w 0x1b1418c86c68247 0x10b614c86d487ef 0xa6437d44478d7e 0x6400a882e8893))))) (q (q (q (q (w 0x1be427586fa802b 0x161425c85ee889f 0x8a42d484f288af 0x158c088447d84d2) (w 0x2eaa241c2690452 0x7dc2b444c18506 0x130e27c81811756 0x52263c3fb0029)) (q (w 0x13641ff84af895e 0x1742265c14309be 0x3ea268c29d0c9a 0x1bfa001c4370006) (w 0x10243da40fb8ab6 0x5e60f6817889c7 0x7b64b284b3142d 0x8e2ad85610045))) (q (q (w 0x2dfa274c21916bd 0xa7c40744ed8766 0x16e42da80070d9a 0x13ce2d886d508d6) (w 0x18345ae85650c89 0x16f405a80bb15fa 0x174c39185d70b46 0x140e124829f15f6)) (q (w 0x140c2e983bf111d 0xc1c362451d853e 0x133433783eb027a 0x29fc003812d044a) (w 0x14a616c86c908ce 0x25c41aec2b106b9 0x14ae09688670916 0x1a298c3f9102d)))) (q (q (q (w 0x14a436a85b30a56 0x13cc36382d90d92 0x46c3d644f38dae 0x2eaa294c4cd081e) (w 0x1b2a295c343166e 0x155e36b84f304be 0x137426f84b50f35 0x155c36480530d8e)) (q (w 0x1b5c27986cb0bfa 0xfa61f480068aaf 0x1b545a1840514fe 0x52c0548477049e) (w 0x155c2fe86890766 0x13cc36580530d92 0x1b2425984d90dae 0x13cc36585fd00a6))) (q (q (w 0x16d44e4455d8dae 0x2a43cd81048abf 0x1b2c36b83fb07ea 0x1e6c26c40a989e6) (w 0x1f5a082c4b30296 0xec421380b315ba 0x17f43cd84cb080a 0x1b2c36b85b10daa)) (q (w 0x157436380a909e6 0x14ac13643b18aae 0x1abc06d806312b6 0x2bb422a82b1132a) (w 0x41436483b1177a 0x1b542af80a90d8a 0xf742ae86c70b62 0x1b2c2fe86d10aae)))))))) (q (q (q (q (q (q (w 0x1b2c0a086d709e6 0x2b8436740a989e6 0x156c1a441058152 0x132e2d886d48763) (w 0x13ce36380010d91 0x2932295c00111c1 0x33c21d848b0b62 0xb3c003824904d2)) (q (w 0x111c3c445578b72 0xb3c08244478d7e 0x16c436a84470152 0xe5c25b892c820b) (w 0x1df42d88748872f 0x2f8c09383988abb 0x17cc2b9848b1486 0x1a7c51f85fb0be2))) (q (q (w 0x1d1406d847c8733 0xac41a685af03b6 0xd9441a41db8d3e 0x10cc2cc87450b4e) (w 0x15642b58007085e 0x542ed85b301b6 0x122c1b783750fb6 0xf6c2f983990ae6)) (q (w 0x17ec51f81db0be2 0x1a7c2e3855d0852 0x16c43db80010b62 0x1b4c3a741db8002) (w 0x1a7c214836f1016 0xc5433c43658b62 0x16c434f82a5027a 0x171c0ed852b06ca)))) (q (q (q (w 0x42d887b70002 0x52e0a5825e83b7 0x1a18ac0e10f89 0xa8c003416d82da) (w 0xa9e15380068547 0x1a065c0cb000d 0x30c003426184c2 0x31e06380068187)) (q (w 0x1a1b2c5b3000d 0x94c157416f82de 0x5c60b88006855f 0x1a0bbc177000d) (w 0x152c003402d805a 0xf6e4e580068733 0x1a217c62b000d 0x2a7c0034433946a))) (q (q (w 0x14ae571800688fb 0x1a1dcc3b9000d 0x2914003454b963e 0x159650480068abf) (w 0x1a2b4ca5b000d 0xeb4003433d867a 0x15ae42a8006875b 0x1a2b7c619000d)) (q (w 0x94c5c5406180c2 0x16163f580068b03 0x185a218c2530861 0x22e4003425384a6) (w 0x4600880068b17 0x1a2c6c87f000d 0xc1c003458f8caa 0xce0198006860f))))) (q (q (q (q (w 0x1a231c463000d 0xc6c003417582ea 0x1e09180068637 0x48e1908801135d) (w 0x1f24068815b07cd 0xc863d688230e46 0xf9e29a82330351 0x107c2c8c0bf06c9)) (q (w 0x122c22a87410f2e 0x4bc16783f509ba 0x11fc2ff805706b2 0xd6446887548b2b) (w 0x9a413582cf031a 0xe2420f85ab01ae 0x4bc1de85950e62 0x16443a0875708aa))) (q (q (w 0x75c4a7412f8e82 0x16843cb85270c66 0x179c2be857b0bca 0x75c05f88d283af) (w 0x9a43cb80d101ae 0x2b4c39d8441059e 0x1d5c56b88c70916 0x53412483630e26)) (q (w 0x5362ff8741025e 0x12fc0a6809706b1 0x108204bc3650bfe 0xc6427785a7017e) (w 0x1cc43a081af0a5a 0x176c2ac809706ca 0x2c542d7812f0bfe 0x25e0a0874106ca)))) (q (q (q (w 0x1d4c23e82811165 0xcc44687310b1e 0x8dc351856b06b2 0xce3a08141012e) (w 0x94a097ca7d0375 0x25c019814d8492 0x8dc23887408067 0xfb409743bd812e)) (q (w 0x79c2dd88230516 0x4a43a9412f8f1a 0x14042b082cf025e 0x16ec1de85d31056) (w 0x25c11b87130eae 0x4be01986c90e82 0x1d4a0f3c56d05f9 0x25c11b81290ab6))) (q (q (w 0x1106059833c877b 0x8dc1de83ed0641 0xcc3648741012e 0x110420f43218eae) (w 0xc8441182670b56 0x4bc1ac87410d46 0xfb419e43218502 0x214408880b304ce)) (q (w 0x8dc35187570642 0xcc3648741012e 0x11c4140812f06b2 0xc863a08097046e) (w 0x1a8c19e80b303a9 0xd6404b82370e82 0x83c2f841d5825e 0x75408582d50602)))))) (q (q (q (q (w 0xd642fe81410d46 0x83e19081d5825e 0x16fc44f84170ba5 0x61430a8b0b061a) (w 0x30405c821b1762 0x9244118a330e46 0x1c4c3ab8321041e 0x1b243a08097046e)) (q (w 0xc344ec420f8066 0x61c2df8af10ba6 0x2ec41358b0b030a 0x1c8c06080b90436) (w 0x1c4c3ab81d50492 0x1b243a08097046e 0xa0417e40338066 0xd642fe81410066))) (q (q (w 0xce10782b1025e 0x17f40a088ef041d 0x228a0eac12f06b2 0x11c42e985a30ede) (w 0x25c11b81d50502 0xcc06787410282 0xc0452880ea8067 0xb14165862e812f)) (q (w 0x151c27b41d58c26 0x15642ce83710302 0xfbc0d3831302aa 0x19446b83e711e6) (w 0x66429983630466 0x1b240b88752841f 0x2e1a190c5350a4e 0x166c5a58273132e)))) (q (w 0x1f1c53d897d16e2 0xca139c5bb174e 0x16c43ad43bd8b6a 0xcc3a9837d07cf) (w 0xf8c1de87230166 0x3bd8066 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,9445881510103007027400),(3,44734867480189599946022964),(7,119860593524869),(8,16912449588),(10,14631420108),(12,119860593524883),(13,139652338819157),(15,468400752277233669),(16,38387305919408949328101429),(17,802222928410648003911128522822),(21,8117526773515532419205),(22,103363288014900),(23,163),(24,1008923970584100949),(25,1013427578131193942),(26,468401852191678500),(30,1153061707776245979),(37,2231327531125035324546893402669072),(39,15503908999),(40,1044962120431894679),(41,15100207189),(43,5192928284427723261816041662652576),(45,468414498118705159),(48,761183660283428880),(49,47833453936662),(51,2656412220204165152772),(55,69823878752916079658573959),(57,923348437818286213),(65,139103322169537),(69,10134478901),(70,1819512527936544812),(72,436900846203641888),(73,4362412049),(74,1416247061962520352205627033400171076249829420),(75,5192774760819871850736395191918630),(76,47834259169287),(77,563009333223759925),(78,869289845570257029),(79,572015433302425665),(83,9408875427565783204014),(84,106114147401768),(86,140204712927451),(88,53332018798657),(97,10000425012),(99,10000310324),(101,14295408692),(102,14430027911),(105,57180980633648),(108,563003285440110657),(110,51682885574663),(115,67103315764164038528655458),(123,4612140928723896008757),(124,549473243426676786),(125,1026926276546240576),(128,2535563674273300569215257234710534),(129,4362461216),(130,126458132758568),(131,69825901010985),(132,1335399),(133,869298643609600052),(134,8523358256),(136,68726725247027),(142,4058752127208774164559),(145,454910295165534213),(146,140202833797267),(148,1876020),(151,8301998720050741108822),(152,6510272529),(157,9335065932723857768513),(163,144296340689158281091032394228289358675972),(164,64379912048927321551708201),(165,1148541614467702977),(166,1135024768069320757),(167,92919471177861),(169,5192923313018056930514795263197204),(172,139101174472756),(179,262460819671553603842240454660),(180,10773348923201055662084),(181,10773348927599370608644),(182,95119098552372),(183,92919806599220),(184,125905424130100),(186,103365703934004),(187,125905692565556),(188,8560320682279919001733),(189,8707894644217054830756),(190,1026915284316102788),(191,292768064733552672),(196,105561438289972),(199,17614340000011127101951973209923690502),(202,2535571091334512887541831674511366),(203,126455515504774),(206,14647097636781151133702),(208,69823015378970),(213,123709488201863),(214,454899300049502253),(215,139103523487844),(217,468412297619251205),(218,16912310364),(221,21104030036375405381759748364321636396),(225,247607957531442167461206704134),(226,1769972931565568044),(228,68727664648261),(230,1148557008301646014),(231,563000536660934676),(233,314468809981099632956199682092),(234,32038969473756369778688004),(235,21103644618595827572617410329906200629),(236,869296994543485073),(237,9335092938920807817289),(239,14899929235),(240,117107988676740),(243,9445881489759759859872),(245,77380661164113052015263888),(246,9445881510103208353993),(248,1153060607929049303),(250,139101106503744),(253,14966071369),(254,1884323),(256,3355828239),(258,1013427027905683604),(261,126455716831366),(262,14430027871),(263,125898980663313),(264,8265042170506778247200),(265,9372022475663905243337),(266,32039854985043497655476256),(267,4612154448318535475241),(269,562979093835259945),(271,4362461201),(273,69827176546369),(274,6510313489),(275,37783433336910249849921544),(276,3910988990995329368068),(278,414377900130246676),(279,35738154770449),(283,138552828133500),(285,58337164770965571198763100),(289,57181517570055),(290,6308945939),(294,2150098844208105591415719610859524),(295,1153061707776221399),(297,9298122900023875641394),(298,9445872497405053116589),(302,32038969464754120205443078),(303,1148541614467711169),(304,103365100077108),(305,4686035998007800537161),(306,6510272577),(311,2150175606163128523610205039460384),(313,38388006954238243437871170),(314,4094124070),(315,2150175606766890452641867815551008),(316,10773389486384832880644),(318,9445872506202152755387),(319,64985297399522765199630398),(323,68726725025851),(326,4685968424769251753998),(331,563017027993190445),(336,69825900986415),(337,106115557187636),(338,9408978994411810865312),(339,106115557072948),(340,68725651234869),(341,6571810233469037438350902297919492),(342,138551351550127),(343,1135011022429847605),(345,2150187977402091431328198667976710),(347,527400239652400104080677445673),(355,8523364150336397279364),(360,2150190453584585937943940529537028),(363,9798992004),(364,6510272597),(370,140202431144086),(373,144297005465474876941082745361102432223276),(374,10738622600),(375,76774168810667520975085650),(377,118211795378312),(386,572025879267156034),(387,118210990178356),(388,14647138180724011745284),(390,224307217989731),(391,887298196832829572),(392,896305396087570564),(394,127008023060615),(395,436901396831920160),(397,968384432145850420),(398,17046528094),(400,963861037013712948),(401,11953868503918762827780),(402,11953940561512800755716),(403,4026966035),(407,118206023835701),(410,1031448024021835924),(411,1026937276964864197),(412,68916926115773679280586888),(414,77077322904563872234111028),(415,8523726907),(419,17614360282430403414693036235013111826),(420,69827377856565),(421,2150158273188931589491075288940550),(422,1148524020670759074),(423,1144038014638342231),(428,1144038014773264510),(430,122060220653621),(431,1035941177416278150),(432,1035951623716372582),(434,2072628),(435,9371846762701945110560),(436,30830486416546749686530052),(437,69827377766485),(438,6510092348),(439,139103255052384),(442,1153061707440677054),(444,563005484933226569),(445,3837377681477190885412),(446,7858979576871576707132),(448,70126147069782688925884552),(452,32039928803546089866297350),(453,15053020595190753755202),(455,923326993851793540),(456,123709488226505),(457,563007134804705348),(458,1148541614937571521),(459,1148544363515273416),(460,77378373754321719448969268),(461,67625804152854),(462,1157533419082653748),(463,15637078101),(466,468425493705203782),(467,69823878766432928002285700),(469,32946918257610494450909188),(470,666601471106318388),(471,963875880353570880),(472,69827377799221),(476,81922609545268),(478,8301998709599407620156),(480,8191322751507100082229),(481,118207634620548),(484,9445881489759759777937),(486,70126220901794977823129734),(487,9445881510652964102334),(491,1144037465084092566),(493,8322187316),(495,14899929220),(497,1744948),(499,117662039375958),(500,77380661164097658315481140),(505,1044962121103253639),(507,7822320299544079278120),(508,468430992672440327),(513,14966071381),(519,53332488618047),(520,69822545518633),(521,105015844151461),(524,6510313552),(528,454910297112125460),(530,1139528366354661440),(533,4612240021110173220910),(534,1134999469436674088),(535,631417429234200752141525745716),(536,864759856120029237),(537,110511657099316),(546,37782953690057279629918254),(547,138551351377960),(548,963875881762865213),(549,68726255165485),(550,6510313545),(551,1139528367697559616),(555,1153061707843297487),(556,20771337609746077662833545067477958688),(558,21104030009140724628202379155176013868),(561,963852242866847796),(564,6510190624),(572,67),(576,53330676531260),(577,37782842987066041464700932),(579,8523669601),(580,53332622876737),(582,53332421566496),(591,4612149939770971562024),(596,69825901404205),(599,1148541615004565708),(600,68727664902189),(605,807170154911494033511581073480),(606,1144037465621504206),(608,17614339910880350967769306588158156806),(609,5152306513325129757851586612486150),(611,1013429776953229513),(613,117109263663144),(615,8191322703127045267539),(616,563017027187785773),(617,954868682508107837),(621,37782953658532082238308398),(625,563003285574426692),(627,563000534983155748),(628,797197614164222025),(629,16979255381),(630,959381633353982085),(633,963886879764971560),(634,6308945990),(637,4501505510174121058354),(638,127008023060503),(639,68725181620297),(640,69827377799260),(641,309517049750157622013432602664),(643,1013427027099844741),(644,468430990793498671),(646,138551350501429),(648,70126220825214540153864254),(650,1040453574143320214),(654,2535563672157938657322735419957288),(660,436901396831928373),(661,118207835955252),(664,17614380569794185001388763292597895172),(677,118208238608436),(680,58830784634918),(682,69825297104934),(683,968391029148344360),(686,8322375764),(687,87970662096948),(690,4612140932572992053300),(692,4612140935321771122740),(693,77077322904553426873745460),(694,140200686117036),(695,77380661164101506740518964),(696,138554371571884),(700,57181517660207),(704,139654955982901),(705,311994441502579288907440308268),(706,69520614086670268863938612),(709,959377232287113268),(710,103365099954228),(711,563005484463366196),(738,2150175607069564678944540112306220),(748,15089914069593136472110),(751,532521),(756,118210990178439),(772,53332018872340),(774,1787965337157812228),(775,414377898519330836),(776,563009333559468052),(777,1823994134176776196),(783,3252517),(785,633901772789241148365995319316),(786,3252519),(787,252559716987521837668862312452),(788,14352044320389790793794),(790,1783483730447679532),(791,1819512527466643500),(792,1842030525603495980),(793,38387232150447051724275748),(795,262470492037476332793527386156),(796,3318085),(798,3252551),(799,114906213711920),(800,14942340130748496445506),(801,218259904036963),(802,14610298737421724516418),(803,144297005587189137069596036043523271991300),(804,495453140528185385),(807,1008899235062554720),(808,563003286044188745),(811,50583642480660),(812,963850594338021462),(813,46733808115765),(816,954843394345042004),(817,139652271947876),(819,9372080965826292457557),(821,10738630679),(826,120960574595205),(832,7181180969),(834,572024227247915055),(835,563005485268770889),(837,139654889193537),(838,9298113886226611609650),(840,1008886589873487968),(842,1013427027972497541),(843,3726625148993387438100),(844,633901768398830479986183807017),(845,12818227222),(846,127008023060627),(848,139103254085716),(850,9445746392767196111008),(852,69825901404230),(855,8389361709),(856,68726255534148),(857,8389042212),(858,56629211340841),(859,139649050722388),(873,9408979012005607579810),(878,5839003701),(886,468396903785209861),(889,10805059644),(901,120960574554245),(902,3837377668281373466665),(906,8523825199),(908,5839003698),(909,8486502191234996043910),(910,8043748802220925706402),(911,8523538485),(913,4026966036),(914,69823350931488),(916,8523358261),(917,574473393843658247406673633301),(918,572025876515373109),(925,8523595835),(933,69825297104943),(940,2576128482901506729126833940480006),(946,117108055801989),(955,3837197511650619736100),(959,35738154827823),(961,68726725189692),(963,4362567712),(964,532540),(965,463922444504809545),(966,69827377741886),(967,8523849822),(969,14430027923),(970,1031448024156020871),(971,69825297276990),(973,8302030245798761267240),(974,468430990793293846),(975,463922444504735766),(976,8523849825),(979,68723436593188),(980,8523595798),(981,292768064666509353),(982,4161183766),(983,5838979125),(984,14905446628856040955950),(985,69827377725500),(987,139652204519508),(988,869296994543542434),(989,495453140528439366),(990,15436415081),(992,1783483730917580844),(993,1040457422434017446),(994,127008023060630),(995,69827377872990),(996,3557064724),(997,10000244789),(999,9408852905719019782279),(1001,7822288786995836600404),(1002,3556843525),(1004,900801844728102964),(1006,454910296508121096),(1007,262470492037476332793191841836),(1008,7933005284632488460420),(1009,138551887888489),(1010,1153061707239129274),(1011,1044947826982305928),(1012,122602056712224),(1014,69823350833184),(1015,563005484463366204),(1016,262468981064588178354757353476),(1018,954851638131720256),(1019,963858837386477632),(1020,10738532373),(1023,140202833797318),(1025,1153045210403151953),(1026,69825901346878),(1027,1040442026653720711),(1028,68723839180832),(1029,1040471),(1030,69827377766453),(1031,68726255484988),(1032,905311496099233937),(1033,69823350849574),(1034,414377898989232148),(1036,69827377405997),(1038,4026966052),(1039,32946955232168386186657838),(1041,4161183782),(1042,3984965149814021595204),(1044,3394583752918373408805),(1046,69823350874150),(1048,53332018872373),(1049,90719708946482),(1051,8412616123095850721344),(1053,454914145604223049),(1054,60755828229068605277044768),(1056,563000535318700052),(1058,8301958181607116439685),(1060,436889300727308296),(1061,67623992074260),(1062,468427692459999300),(1063,57181517258799),(1064,563009333223923732),(1065,1013427578131185728),(1067,68725651431484),(1068,563003285440069692),(1070,454910296977907782),(1071,454899300049428518),(1072,109960827248721),(1075,53332622876704),(1076,572010484829167686),(1077,122602056810528),(1078,5839003686),(1079,3557081110),(1081,68727664844892),(1082,1008924524165496928),(1083,77380661330755035998961852),(1084,563000534983155732),(1085,53332153114644),(1089,4362510374),(1090,9371666646757148000272),(1092,14966071388),(1093,68727664451629),(1094,110512261300372),(1096,56631627259945),(1097,1044949476249747601),(1098,140202833797255),(1099,139103657705574),(1101,68725986893856),(1102,88859885123853721069215750),(1103,68726054076475),(1104,69827176489054),(1105,68725181661204),(1106,495453140528414767),(1107,123709488226502),(1108,123709756727494),(1111,68916151280401209981665300),(1112,495453140528439334),(1113,69827377668156),(1115,4058562946884010631206),(1117,314470321470415540720478142508),(1118,1319612968828518444),(1120,8523849815),(1121,2109623162728739484342333489594372),(1123,9445872500153832251552),(1124,69827377668149),(1125,68727664844860),(1127,563007134804508708),(1128,1148557008704381135),(1135,139102448812116),(1136,92367298920488),(1138,69827377815646),(1141,9445602248431860105236),(1144,1153045214564819104),(1145,59378527240209),(1146,6308945958),(1147,1143993478645424169),(1149,140202833797270),(1150,33551491928950896100589612),(1153,954842291477291049),(1154,900799095143538729),(1155,1153045214429700129),(1156,2576140874392338474293128824471596),(1159,1135017062092513341),(1160,140754602934335),(1161,14942340133497879494722),(1163,14966300769),(1165,9371972920119111884869),(1168,139653278580841),(1169,15302459497),(1171,125358553505876),(1172,1024065),(1173,532533),(1175,563005482785480745),(1178,4612172464368527310884),(1179,468427692459982856),(1180,53332018831392),(1182,118210788769887),(1183,127008694264015),(1184,69825498669118),(1185,138546787311701),(1186,9298059801251319365664),(1187,53332421550112),(1188,6510305312),(1189,35738154770464),(1190,7181500464),(1192,123314344747335549339582496),(1193,53332421550148),(1194,69825498669088),(1195,126459139391593),(1198,46732801286149),(1199,468430992672604201),(1200,8523726945),(1202,140202162643145),(1203,3911007010341976834054),(1205,14899929111),(1206,47832111587335),(1207,1148557009174143191),(1208,1148557008100139198),(1209,563003285440184340),(1210,69825901346881),(1211,8523620411),(1212,7181500496),(1215,55528894308372),(1216,572010484829069344),(1217,16912310332),(1219,53331683303456),(1220,123314344747334449425301536),(1221,8389484636),(1222,4021858639061556273222),(1224,3837386693622905561120),(1226,8389361723),(1228,1135023662652203101),(1229,76775202161615765030740050),(1230,3984965149810598518789),(1231,127008492937417),(1232,477434892520013889),(1235,123314344747336099095494722),(1236,477438192128532521),(1237,68725651284027),(1239,454892702778163205),(1242,2150098845719558045365482201071620),(1243,262473817100029646078455365636),(1244,3837386691975785865248),(1245,170158797759864815615706548080821821030404),(1246,12818202662),(1250,69825297129531),(1251,1026943871617933408),(1252,15302197353),(1254,1071984270166909129),(1255,30225949719762040749342724),(1263,9408974507858170740926),(1264,69826370846779),(1266,56628405936150),(1270,50583642480708),(1273,8560329699926614810760),(1275,68725987065888),(1276,122408425186410819356295234),(1277,69825498456124),(1278,563007134804607024),(1280,56630687735849),(1281,130857454854183),(1282,7822068058931142991945),(1283,69826370871318),(1286,4058752127208774099017),(1287,70126110207819738898301060),(1289,1044949476249747589),(1290,70126110207823587592184006),(1291,1153061707776245966),(1292,7674750867053080666247),(1293,139654017458350),(1294,53331616145440),(1296,117107921231941),(1299,140202431144134),(1301,1076486768202145926),(1305,56629010014249),(1307,4612154448318535573557),(1311,9408979015304142626978),(1312,1148557009173881022),(1313,53332622778400),(1315,125359358812256),(1316,486445940870610961),(1322,1144032512986611838),(1324,10738630791),(1326,468429893161033796),(1327,139644487000149),(1330,53332622778385),(1331,69825498521632),(1332,8523620425),(1334,53332018855968),(1335,55530907869257),(1337,486445940870815792),(1339,6912925781),(1340,59380540940324),(1343,8389304373),(1344,936859236700815493),(1346,13221675141),(1347,67076786634805),(1348,69823350849558),(1349,6510329873),(1352,6510313559),(1353,8389402711),(1355,29140078370836),(1356,562985691106394148),(1357,4362510358),(1358,10133970997),(1360,8389140533),(1365,35737685082132),(1367,5704785973),(1368,968356389767053344),(1369,8560329699926144778374),(1370,110512261218452),(1373,50583239294995),(1377,15436906601),(1379,14899929223),(1381,6510092336),(1382,572025878663061569),(1388,532497),(1389,68723839246356),(1390,8389042196),(1391,5838782483),(1392,69827377815614),(1394,47834460635158),(1397,69823350931504),(1400,15089819494550180372486),(1401,14905446628856108064800),(1405,563000534513369133),(1409,8389140542),(1410,56628070391816),(1412,563007134804705316),(1413,262463237744544753136515039236),(1414,6510329941),(1415,8523620437),(1416,8523620369),(1417,11207893045),(1419,633902376145346312359803166742),(1420,1153045212618539184),(1424,123708011348104),(1427,68725986893841),(1428,8818336396986193051784),(1429,6510329929),(1430,139652338819167),(1431,10134478898),(1433,2535571097077574703578763847958534),(1434,53332421533776),(1435,57179973738535),(1439,122060220211335),(1441,1040455223679312073),(1442,1842030526073356337),(1443,69825901322327),(1447,53332622811168),(1448,1071983720276877513),(1449,262463237744553761983627837444),(1450,68726724976693),(1451,8412679160296561352741),(1455,495453140125556784),(1456,92919471194247),(1457,1008926177124515936),(1460,495453140527947798),(1461,454892702778335252),(1467,15436677225),(1471,120960574890117),(1472,5704745013),(1473,57179973722149),(1474,8560302672830822645896),(1476,2109620689871492142604052427309102),(1478,32989308690452),(1479,9999712309),(1480,4612154448320481591313),(1481,17614339982688731633137785590465757223),(1483,905316444571926581),(1484,563006585048834121),(1485,35738289143853),(1487,60480119504941),(1489,2150150837085292667578302660231172),(1490,2150175606465544500002193808932908),(1492,468426593351049284),(1493,262474118076930293647676858374),(1494,92368640942129),(1495,14942159966418610733060),(1498,55528894382085),(1499,1026899886589354065),(1501,1148541614803255489),(1503,56630687899713),(1504,53331481927712),(1507,262469584605138265085242023957),(1510,139651399532649),(1511,1035953271506542656),(1512,1035937878343753792),(1513,126456722956352),(1514,125357211328576),(1515,58830852202569),(1516,117111478468741),(1517,563017030140862524),(1518,309517049787010576661472133124),(1520,2150150837689940076354300782198788),(1521,495449290224042025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13121f6c46b0a05 0x154c1f684930a3a 0xa7c23c846b0ba6 0xfd61fa84c687db) (w 0x13741fa8b430079 0x2a0416344418966 0x22f413c42c786a6 0x10ca13cc55b0ac6)) (q (w 0x22a41fa447d8282 0xea4191402b8056 0x2a6451b809b02ca 0x17f401e43238ab6) (w 0xc8c38082cf0ef6 0x2d540ff862f0c72 0x156c3d6826b0896 0x33c12487791586))) (q (q (w 0xd8c21d83e30b62 0x16d43b58775082a 0x207a01ecb43095a 0xcbc3bc43238956) (w 0x1c02197c3e30b62 0x7b42fe87230532 0xf8c059832f0ef6 0x7b62d882050ef2)) (q (w 0xf61c8803d0029 0x12416b41ed83da 0xd4c01580ab06fe 0xca410281ed0f8a) (w 0x10f2015c03d07f6 0xe3a01ec3551432 0xf45bf80c50212 0xac1fd8329040a)))) (q (q (q (w 0xac0d582d68057 0x2bc229403d96fe 0xf400c84ad0876 0x229a00cc02b0722) (w 0x11d401780150e3a 0x1c7200cc01908f6 0x249a015c47708fe 0x1c7c1b2403d8b5e)) (q (w 0x1fd446380570e9e 0x1d0401e81db0e5e 0x17fc16d8747097e 0x1632024c083007b) (w 0x2e2202bc3a702de 0x15ec2be873b1282 0x15c36389030bce 0xfc43878745124e))) (q (q (w 0x4f40ac81290cf2 0xc1c3fa849d059e 0x15e405874105b6 0x127402b88050e8d) (w 0x1d0418387f5059e 0x59a02bc2db1016 0x24d41c989950052 0x13ac4a140ab8ab6)) (q (w 0x59e09f855e815f 0x44e089811504d1 0x4560c280d704d5 0x12cc12f83b30729) (w 0x11940198750830b 0x14cc1de41ab882a 0x115448341ed853e 0xa4c3958858840b))))) (q (q (q (q (w 0x24d2197c4651082 0x1d6c1c7c55b08d6 0xc8418187530bf6 0x1d440aa841302ee) (w 0x15b4351842f04c2 0x19ac3d6417785a6 0x5de0bb82b10643 0xa941c8c5af16ad)) (q (w 0x1d0405f82530f92 0x226a129c2490d46 0x2b743ad4393825a 0x96a1cac6a3054a) (w 0x1c8c14f875b0722 0x2cc0658249072a 0x94e129839582ee 0x214134811f021d))) (q (q (w 0x19640ec80a10b56 0xf741f8867b0c12 0x119c09684cd10ce 0xcc3a882530186) (w 0x5dc05983950e82 0x21616982b10d46 0xa040858b8f0641 0x1a8c15882d5010a)) (q (w 0xef41c98750810b 0x1c8c059888d0e62 0x43e35182810216 0x47e10182071045) (w 0x160c2158b3509f5 0x18bc2b083c70c82 0x6ac11241778ac6 0x18e40bb802303b3)))) (q (q (q (w 0x4a4124811f0c5e 0x156c2b187530b3a 0x9c4389875711e6 0x7643ad402387e2) (w 0x2234419817a82ef 0x5ec0bb874082f7 0x29242ac855b0ea6 0x5de398875b0492)) (q (w 0x5dc09489fd0ea5 0x1d4433d83f10046 0x17f410c82410f72 0x21408782fd05f2) (w 0x1d7435182a50eb6 0xeb405981ce8047 0x4a423587410ea6 0x2e5c3a8828107c6))) (q (q (w 0x1843fc410f8502 0x1d04593858f039e 0x1cc415783e308d6 0x17f41408751021e) (w 0x74411c830105f2 0xa943ad8023038e 0x8e3ae80850d46 0x1d4c09485b50299)) (q (w 0x1a8c15280230a4e 0x16d43a040238eba 0x43e3a98a7f00c3 0x8641558a730ea1) (w 0xbe40d586390bfa 0x24d431785a105fa 0x1e9c2788281133a 0x24bc5b5855b006a)))))) (q (q (q (q (q (w 0x14d410d810f02ba 0x1b243ae80850eae 0x25a087c2490046 0x61c059886f019e) (w 0xa0451f87550e46 0x43c3ad85fb05fa 0x1d7404286a30a6a 0x7aa04bc0230d92)) (q (w 0x43e351808507d2 0x16d43a0849b0061 0x175c2ad84450ea6 0x43c2fe875108d6) (w 0x42c0ac81f70eb6 0x1a8c04b87130502 0x1d4a0bbc0230eba 0x1d443ad8129071e))) (q (q (w 0x98419e85fb02aa 0x2cc0bb817b85fa 0x1a8c04b8535010a 0x5de01186c90eba) (w 0x1a8c29a808502f5 0x1824030417b8d92 0x174c2ad85a30ea6 0x17f43a8846b0bae)) (q (w 0xa040ac810f0eb6 0x2f6c3ad406182f6 0x26ea087c28102b2 0x73c0e488731666) (w 0x1d6c06981b310a2 0xbf417c85fb0432 0x108c2d1840d021e 0xc43a884670c12)))) (q (q (q (w 0x32c01d87410066 0x1d5c0bb806108c6 0x25c29a80850e26 0x8e01186c90eba) (w 0x1212018c4670449 0x4c43b340618766 0x21e2042c75b0d06 0x14204bc29f08d6)) (q (w 0x2bc47040518a76 0x43e26d827281a7 0x24fc1ef879b0e15 0x155c36b4105820a) (w 0x1afa082c1050966 0x4fc0a0866f15b2 0x2a42234105820a 0x1b242d880d31182))) (q (q (w 0x156c0b440d3820a 0x1b4424087c10c3e 0x2bec05d80d30d96 0x11ac149809709ce) (w 0x174c2d280d30d96 0x34c365846b0136 0x41605486bf0526 0x4120b4c11f0bc5)) (q (w 0xf8c06986cb101a 0xfd426a40d38996 0x5de160874a820b 0x8320bdc1dd1039) (w 0xf842cc41ab86a6 0x16bc53f86d48367 0x72606986c70252 0xe2a0bfc17f05bd))))) (q (q (q (q (w 0x12ea0e8c4a30956 0x178c0e285a10c76 0x10c3d641c593c2 0x6ac26440439046) (w 0x267c2a28a148357 0xd441c681c901a6 0x80e0e489c883b3 0x48a103c33b0fb9)) (q (w 0x20a41bd41238182 0xdcc1df87dc841b 0x10a410184f284a7 0x2634412427381a6) (w 0xe1c44983130676 0x34c36386cf0a8a 0x80c1ee81c90d9a 0x1b1433781ab00fa))) (q (q (w 0x4e426683eb07e2 0x1b2406986c708ce 0xf1404a407d84e6 0x12a44c886a90aea) (w 0x1b3436884e112ea 0x25610182730392 0x1e5c14282210645 0x43420e89ed104a)) (q (w 0xb1c18982c30e4a 0x2543678b4307ea 0x1b1c0e486cd0d82 0x1f4365836301a6) (w 0x4ac10182730d92 0x1b54216880e8357 0x762101c1c90d9a 0x76613986c907a6)))) (q (q (q (w 0x7641fa813b09a9 0x80c4b785f9015a 0x1b2c0d586d70966 0x6ae13986c900fa) (w 0x12cc2fc80ad0209 0x4d404a86ce815b 0x10041fa866f1686 0x1b5405686d706c6)) (q (w 0x115406986c708e2 0x1b2403e86cb0356 0x2eb4086409584e6 0x2b426b813f0dae) (w 0x34c36384710daa 0x1f436581ab08aa 0x25604a82730d92 0xb0c0bf89090bcd))) (q (q (w 0x122c4e281770256 0x1b5405686d7012a 0x115422f847108de 0x1b1c36086d10356) (w 0x1b2c13986c901a6 0x11c4101407d80fa 0xd9406986c70daa 0x1b3403e83f70cb6)) (q (w 0x1f606986c70392 0x1b2a04ac4770275 0x34c3638083161e 0xc1436a82730d92) (w 0x1b4436081c90d9a 0x1f603e86bf0152 0x2a620a84eb0065 0xcc369880b06b1))))))) (q (q (q (q (q (q (w 0x34e04180a90d3e 0x1f44d485af035d 0x16c43a4803d01a6 0xf61b280830152) (w 0x1092054c16f04c1 0x34e01e852d155e 0xaca082c0430c4d 0x161248005014a)) (q (w 0xd9406985b10e81 0x14b42128719035e 0xf41b28249035e 0x34e16287ae814b) (w 0x2ba086c2cd02d1 0x28742e2413584c6 0xaf4396413b88b2 0x5de43084cc82d3))) (q (q (w 0x1d720d5c46b1331 0x19e20d7c74f09d6 0xd4c3ff41c9844a 0x80e0a0814e83b3) (w 0x98e3a6878f0e9d 0x9ce33c84eb0cf5 0x66423383910c1d 0xf42d887410ea2)) (q (w 0xa162d88741017e 0xfc41f18a6d0e81 0x49c3fb813d0cf6 0x177401142a58df6) (w 0xa963ae82a50df6 0x4f45968a8b0cf5 0x162c3a042ab8bba 0x1774534801b0e62)))) (q (q (q (w 0xa94588867b0556 0xf8c097401b85b6 0xb6c152801b0ea2 0x17cc28087688037) (w 0xcdc4b28b62825f 0xcb43f787328557 0x1e3c3b484b70556 0x4bc3af87430916)) (q (w 0x4423880110ebe 0x984140815905ce 0x3d43a18037073a 0x14043af412f818e) (w 0xd9400842ab88e2 0xaae3a182ab0567 0x5bc3af89c71611 0x2e6439942c182aa))) (q (q (w 0x161c21a876106fe 0xedc17a85f10be6 0xa9c08582e70112 0x11c416082610072) (w 0xaac3b483650022 0x1d0c006875f025e 0x31c07880f5027a 0x4be0e0807c8113)) (q (w 0x2220e0c7b30ed1 0x83c3af40898252 0x19f4008847106f2 0x1c403e81590e66) (w 0x224327802d00ee 0x1d7a005c7430016 0x2c00d40898b1e 0x10bc2f9400b87c6))))) (q (q (q (q (w 0x266a155c4b30bfa 0x402160c5ab0252 0x246c3b9841d04a6 0x45409487810a72) (w 0x1f423887b30582 0xaac016828100b2 0x22cc39f4101801a 0xaac01682810202)) (q (w 0x89c1144101801a 0x1cbc2dd82cf0a72 0x4043a787490cf2 0x4406780590556) (w 0x59c03e80ef01ea 0x80c0a0836508fa 0x3400e80c70016 0xb5a005c3e30036))) (q (q (w 0x1a42006c1410a96 0x6c005800d0a96 0x11442f981c08203 0xa8c17382f501fa) (w 0x17741eb41678502 0x3434888750a56 0x1cca0e0c01b0016 0x21d40be8ab50aca)) (q (w 0x3f20bec75f04c2 0x1da40be81cb05ca 0x11c40b381290382 0x14ac3a188750202) (w 0x1a4406183650022 0x2c00d83e3001a 0x1f40b885848017 0x21741b8875f00ca)))) (q (q (q (w 0xcec1ad804d00aa 0xd54399853307de 0x1d0c00d800b019a 0x3609e867d07c6) (w 0xd9409480890021 0x1363a185e90e66 0x184c4ca86af0c5d 0x5c403e4055816e)) (q (w 0x2c006804c819b 0x1dea006c01b07c6 0x1643c68b05009e 0x1dea026c06b00fa) (w 0x13c0268b05059e 0x136035807d00b2 0x13410c823b11ed 0x12cc03e826308e2))) (q (q (w 0x2cfc034806b0916 0x504041801101e6 0xf8c00580e1001a 0x4a439a400b8036) (w 0x1c416b80c3075a 0x36235890500d2 0x131419d80df1279 0x1c41f5884905ae)) (q (w 0x1062026c05900d2 0x36006804d10c2 0x171c00683e30355 0x3a4558400d80fa) (w 0x342358307024e 0x1d12006c00b0036 0x2c2c00f815f039e 0x174c2eb85bf03ca)))))) (q (q (q (q (q (w 0xa04094898308d6 0x28c06183e304c2 0x1360aa85c708f2 0x174c2eb85bf04f1) (w 0xb4140898308d6 0xb5a016c5c7003a 0x69c0c1802d009a 0xb603e80590352)) (q (w 0x4b4264848b167d 0x6c006802d08d6 0x3603e85350016 0x5d2016c86b0871) (w 0x2e443a2404d854e 0x1332034c6791206 0x1f40348007176e 0x1a63d98772800f))) (q (q (w 0x10cc093813d000d 0xf8c094846b12ae 0x20f2074c00b018e 0xc44187846b025a) (w 0x2c00681fd01d2 0x3a600d80e101be 0x4f45598517000d 0x4a4219846b024e)) (q (w 0x3a416b80c707c6 0x6c00580df01c2 0x3a61a9802c800f 0x3a40fe87e10059) (w 0x31c061846b005b 0x6c00380f1025a 0x2a003c00d0016 0x257c39b40e9922e)))) (q (q (q (w 0x3f621f833b06b6 0x3f4328849b0711 0x169c2a6803b01c2 0x214400d82d7083e) (w 0x31c05985350016 0x3f6005846b0186 0x32c235844d0e5d 0x1f400580e901fa)) (q (w 0x281426640e9800e 0x120a07ec127027a 0x198400e83eb081e 0x3ac06780df01c2) (w 0x1cbc0d5874901fa 0x3f62e3807d07c6 0x406093813d02ed 0x3f607e846501ea))) (q (q (w 0x3f20afc36b0e7d 0x6c006800701d2 0xb5a003c2b30016 0x3606f80e1029e) (w 0x10fc2c3858906bd 0x42c17488890bee 0xbe2074c307005e 0x9840b681b1069a)) (q (w 0x34075806b01d2 0x15bc1b2801108d6 0x3845b0400d805e 0x3406380c305ae) (w 0x30e0938176801b 0x984016c0e50059 0x15b4173816d009a 0x4f4061831b024e))))) (q (q (q (q (w 0xd94008846b001a 0x49c063802c809b 0x2ca42f8402d8636 0x2a408582f505e2) (w 0x2ad407082d702de 0xc6c040804d005a 0x11ac006813d0186 0x6c01783650022)) (q (w 0x1d3a006c00b000e 0x1ecc42b877305de 0x30e0af872e809b 0x2ad2074c4670e5d) (w 0x6aa054c0a90786 0x1064075c3e306ca 0xc0a07ec24110c2 0x4b409d41018202))) (q (q (w 0x16fc2b085630186 0x7dc0da85d30bae 0x3f408082810216 0x3ac01783e308f2) (w 0xd9400884bf0c02 0xa041d680688187 0xc1c094802d0152 0xd9400880c30636)) (q (w 0x6c003800d01d6 0x28ac2fb40078016 0x3627180ae8017 0x1d0c3a281ab0759) (w 0x291c0d58a908037 0x1c00dc01b0002 0xf8c1308151067a 0xb609483650022)))) (q (q (q (w 0x1cba034c4970e85 0x16c402b812d1302 0x1adc003842906de 0x9840038011015e) (w 0xf8c00d4057805a 0x4a400380570b8e 0x10a4460835880af 0x30e1f180070153)) (q (w 0x15c1b28011005a 0x1dcc09a8734805b 0x17f40f540578ebe 0x14c46083590fa6) (w 0xf8c3e940eb8852 0x14c15380071016 0x10a407180170732 0x3bc52c802d000e))) (q (q (w 0xa9c07540178282 0x50401681590022 0x5e00b83e3000e 0x17f402983e30f6d) (w 0x4200bc007002e 0x30e01681590186 0x5c061802f0ad5 0x14d400040178282)) (q (w 0x38e1f1869e8187 0x1c1f181290035 0x5c01681590022 0x1294166810e802f) (w 0x22845a38ae1067e 0x32c029874908f2 0x442ba851f0b76 0x6e00b8007007a)))))))) (q (q (q (q (q (q (q (w 0x169413c84b10c59 0x9b413582c50596 0x17c30680f3019e 0x2b7c58281a300b2) (w 0x1ef433c8903030e 0x17f42b783e900fa 0xf4008801b06b2 0x14c1dc87490076)) (q (w 0x5c065842908f2 0x504003810909f2 0x454987428037 0x6c003802d8196) (w 0xf6a01dc0170a42 0x1f4003803b015e 0x17e53b80068077 0x138435785790155))) (q (q (w 0x1d140d580110a32 0x17c3a1874906ca 0x32c01d81990252 0x1d1200dc01b002e) (w 0x2cc451403b8252 0x1c20480af002e 0x1ae035807c80bf 0x1ba055c33909bd)) (q (w 0x32c3a383b90252 0x18fa037c01b002e 0x1d1405589030ab6 0x1d3c2fe805107d2) (w 0x1bc03e85351182 0x38c024801101e6 0xee41ab806d000e 0x6c00b80cb0e8e)))) (q (q (q (w 0x1c29a802c8093 0x9040e4402d802e 0x11ac016807d100e 0x1d0c00d87470772) (w 0xf6c00b80cb00be 0x19e2016c05f0092 0xb409e87f50262 0x32c02f800705b6)) (q (w 0x1a4262402d802e 0x1263a183eb0356 0x38c05485fd07d1 0x76c00880490282) (w 0xb43ec87470a66 0x5c065805f0036 0x156c3a24051800e 0x1f4481820f11e6))) (q (q (w 0xea036c6790ad6 0x1440368359060a 0x76c00880490282 0x11e401687d90a66) (w 0x1c3a480e30852 0x32c02f801b0e8e 0xf540474007802e 0x71c11f809d0142)) (q (w 0x175a00bc071027a 0x251200dc29f08d6 0xb6003812715ba 0xb401dcadd0ecd) (w 0x122c3f08141000e 0xbcc2d88ac7087a 0x3c405980f30026 0x6f403e401381c2))))) (q (q (q (q (w 0xbcc00982d6805b 0x14634e82d68093 0x1c3202fc1f90c4d 0xc6434b8417041a) (w 0x1f9c5b1406d8d32 0x12dc25c801480df 0x17644c487de811f 0x157204ec133051e)) (q (w 0x154c21840a1815e 0x2ae25c899e8153 0x5a071c54f0b05 0x3044d740178012) (w 0x3f61a685f281d7 0x2e8a080c5bb0d09 0x11e40ea410982b6 0x43e15b81488217))) (q (q (w 0x1f2098c30b03a5 0x8e403e413b847a 0x53e120807c8293 0x1f20a8c53d00f9) (w 0x14fc03e41598a82 0x1ee03d807c82bf 0x1f203fc07f00f9 0x1d403e40818102)) (q (w 0x59e0b7807c80eb 0x1f20b6c19100f9 0x5cc03e416f8326 0x1e603c807c82e3) (w 0x1f20b9c1b900f9 0x6fc03e4175836e 0x5de0cc854880fb 0x6ea0bec1990a89)))) (q (q (q (w 0x2041c141918a9a 0x1bfc2da86f88327 0x68e08f88a48333 0x26a0d8c18111e9) (w 0x15dc0d9409b88ca 0x1d6c0f687308367 0x23cc44241b78bfe 0xdf40a381dd0ac6)) (q (w 0x20745f0834f0f02 0x2ec05a82c50596 0xa7c39187af0166 0x2f343c2873f0f02) (w 0x50423c81b71016 0x17f42ff80070492 0x6de03a8506828f 0x39a087c55b021d))) (q (q (w 0x178c067848b0b42 0x15d416787ad100a 0x4e035801281cf 0xb5a0dcc28f1735) (w 0x84c1e983f31426 0x6ee1a98b510a76 0x21ba0dec52f021d 0x289c03741bf819e)) (q (w 0x2043b083530156 0x1be28b85350a3e 0x1c745b184b90871 0x1d9a0e0c2e50d4e) (w 0x17da0e3c29f0b62 0x257c2b985a9137a 0x32a0e4c1870c92 0xdf446580b31096)))))) (q (q (q (q (q (w 0x72e03a87648197 0xdf20e7c5b50ebd 0x291c0e9c7230166 0xdbc3b3829f03ab) (w 0x7762da875f000e 0x1d9c2da81d50ebd 0xea0e3c1c70b62 0x1c3a1803b817e)) (q (w 0x796030837e83ab 0x2012004c0090025 0x1a740dd401384fe 0x7ae06889b48377) (w 0x7b6063816704c1 0x7de097820b0059 0xf8c3a1839f0a25 0x6040c5833b0ec2))) (q (q (w 0xae406d886d00c6 0xa4c110877e80c7 0xdbc3b386fd00c6 0x21c00b40638852) (w 0x1c16587ae802f 0x9c3e4406380c6 0x2b943a140278052 0x544289833b03ba)) (q (w 0x7743a140878852 0x21c52381dd8002 0x1c589842901b6 0x1c8c1458108810f) (w 0x1c5c4b341fd8f92 0x9244b680630ec6 0x18c0ae81ce80c7 0x1c04380c30e86)))) (q (q (q (w 0x21e1458b8c80c7 0x18dc2b083a50b9d 0x147c21481dc8407 0x1bf2031c0630ec2) (w 0x1d7c09480630dba 0x4065874283bb 0xdbc3b381dd0a4e 0x18c37e82990852)) (q (w 0x18e214836f0ece 0x32e2b3816309e1 0x57c08a815d12cd 0x21bc16581810a26) (w 0x1d7c3b1871704d2 0x9241b783530b5e 0x7761b7836509fa 0xc6405f81530841))) (q (q (w 0x28fc35081538ebe 0x1f22105c5af0d4e 0x42e085815b0dda 0x9240c38a330436) (w 0x183a106c0d101ae 0x84e0ae80bf08ce 0x89e17d85ed086d 0xa2430681a30c59)) (q (w 0x3ac0b188151576 0x2fc27082490f92 0x6040df81ca81d7 0x68e179817505ae) (w 0x6fe23f84770029 0x9f20e5c03d0df1 0x135400787e5076a 0x73404183df03e2))))) (q (q (q (q (w 0x3e2598457037e 0xbc056802b0ffd 0x12cc44a871a8057 0x93c0c28014815b) (w 0x101400b80fc837f 0x52c12f818507be 0x6fa07ec4b3005e 0x50418141bf8296)) (q (w 0xf3c1ba801483e3 0x52c1cb80148473 0x41c3bc414b830a 0x11d41fa41078f0a) (w 0x12ba0c2c4dd09b2 0x6163528185096a 0x1bdc11dc4670899 0xb5a11fc6f9047b))) (q (q (w 0x1ce2035c06b00ea 0xebc37c424197ae 0x97e031875084a7 0xdb2130cb450715) (w 0x9e611f82638522 0x1d0c13ecaaf0df9 0x3342a1427984f2 0xaca13fc17500fa)) (q (w 0x26e43ef40d981b2 0x60413382750b52 0x86411582df04fe 0xaec49c89470206) (w 0x90423c81331596 0x2b6433b807b16ee 0x2e9206cc0d90e6e 0x1ec13f818104ea)))) (q (q (q (w 0x88411a84430cf2 0x290c26682190456 0x4cc565836d143a 0xfac5bb824108f2) (w 0x8fc13c80d90e5e 0xd94494801081b3 0x36613c80d90dfa 0x1312110c0a90ef9)) (q (w 0x17e4001422b8a52 0x214c38380038966 0x1c0211ac0d9155e 0x29fc11a423f955e) (w 0xe0018010846b 0xc11b81290149 0x296494823501b2 0x163c133c1290dfd))) (q (q (w 0x36405288530006 0x1e2437b40a5846a 0xa640014275814a 0x29439882750dee) (w 0x29606c8053046a 0x2cc54e86f301d9 0x8d6092806b0e46 0x1e2437c42758522)) (q (w 0x134c0014279814a 0x1be406c827504f2 0x2efc3974003814a 0xc3a086f90e8e) (w 0x4ec0f34003814a 0x4ec0c08172814b 0xac42b685431046 0x36600389710b5e))))))) (q (q (q (q (q (q (w 0x122c58685af02a5 0x1f24140815501b2 0x1c5bb80bf1702 0x15e431841538bf6) (w 0x25442d382890536 0x3a4418812d1702 0x11e40a987330e72 0x54e001800716ee)) (q (w 0x54c3b0823b0e6d 0x1d9c11d873c82a7 0x29fc003415382a6 0x35c0c6879c82e7) (w 0x5cc0a941e7868a 0x17f40df41538006 0xc0a5815282e7 0x7bc1ec822684eb))) (q (q (w 0x17bc50b856d03d2 0x290c24585f301b2 0x1cbc3a185fb025a 0x17da06cc00304ea) (w 0x1f5449b41e98ae6 0x6ac24f41ef804e 0x364113c74d0e1e 0x1c13a87470e86)) (q (w 0x366001814b0006 0x1d043a180691655 0x52e06c81530e5e 0x11cc5ee81950365) (w 0xa7c24f80bb016a 0x1d24121824915ba 0x72c3a685230e1e 0x1cbc019805305b6)))) (q (q (q (w 0x52c1b0803300a6 0xc00380d90006 0x15e41fc8b528007 0x169c14d8289004e) (w 0x20c45c08abb0846 0x1c0c38080bf08ce 0x11e455780d98492 0x2abc5e9414b84fa)) (q (w 0xf944c3414b8296 0x27413082e282a7 0x190457982bf056a 0x251c23c893902a6) (w 0x6ce0c08174813b 0xac130ca7f0e0d 0x52e55780030296 0x52e0a5892b0df1))) (q (q (w 0x1d5c04ec1330139 0x9e653f823684eb 0x94a13fc40d150d 0x52c55787010a3e) (w 0x1d2403482768547 0x9de3a181390e1e 0x2aac5da8baf0119 0x1d02046c2910902)) (q (w 0x52c37c82a78dba 0x59c16b414b8546 0xa8e07080df03ee 0x22c410c81550365) (w 0x153c4a6876d14f2 0x52c15941b38a9a 0x40c404826e8557 0x6d423c8307024e))))) (q (q (q (q (w 0x9be23289ab0b8e 0x1ac401485790c8d 0xe040a2402989c2 0xa8c0fb81c106aa) (w 0x3340ac8081060e 0xa43c140cd84de 0x1d7c2ad828714f2 0x9bc3b18761019a)) (q (w 0xa60a580030556 0xc92066c31f14b9 0x13844b9841d017a 0x265447e84bb099e) (w 0x122c31a863d0d5e 0x251c0a986290c8a 0xc1c09389390992 0x1194380870306c6))) (q (q (w 0x1bf423c80010312 0xa60a580030052 0x1c4c3ab89470429 0x138406689b90002) (w 0x1d4412981290ea6 0x94c3a881330002 0x2cc30840bd8002 0x1d540a580bc819b)) (q (w 0xa014c0290002 0x1f3c16b402b8056 0x2f609280c701ca 0x65c0f9824702e9) (w 0x7b41bb82ad0072 0xa8c16b843702ce 0x4fc05e80f101c2 0x12cc0408125060e)))) (q (q (q (w 0xa40a5802b0006 0x156c22487828053 0x4a43a98365046e 0x52c014802b8002) (w 0xa40948ac28053 0x4e424640298296 0xaec58183da817b 0xa6014814b0df2)) (q (w 0xe1419981df0fc1 0x13241ee848b070e 0x16bc01781ab099a 0x4b4001808102b2) (w 0x39601485af03aa 0x8c09e80310cf5 0x394078c25f0063 0x39601485dd14ee))) (q (q (w 0x16bc05f80970ef1 0x133a04bc0e50ec2 0xa6c205848b11fa 0x2e0441888670512) (w 0x952072c12d1272 0x15b4075801508aa 0x17ec43b83f9049e 0x7544b284e10502)) (q (w 0x924072875f1702 0x25c56184790366 0x39600180290102 0x25c44db82b10085) (w 0x122c24d81650ef2 0x2c343e48a7f08ce 0x1d843ba876b017e 0x3c404b802901ca)))))) (q (q (q (q (q (w 0x177404b8ac30002 0x6fc01940978052 0xa404b85fd00a6 0x3960298032812f) (w 0x1fe0a7807f025d 0x3ae3bc87bb0ee1 0x25e0148097000d 0x1d1c3a185af044d)) (q (w 0x1f2c07a40f1812e 0x72c3a680810282 0xc014809705b6 0x1832078c0f10007) (w 0x1f7c3228289064e 0x54c2348949028b 0x2ed44b38163025a 0x1d24124857907f2))) (q (q (w 0x1d14270851f0e1e 0x25c3a1874701e2 0x3c62ad801a812f 0xa40038003012d) (w 0x1f403481b08007 0x90404e40298102 0x5fc2604069847a 0x2b2c1b681f90086)) (q (w 0x1f644181330576 0x14cc39c809d0ded 0x9d2034c27d00d2 0x94a04bc32f015e) (w 0x9d2099c6f70a66 0x17e4007414b8002 0xc5578261001f 0x2abc429416780d2)))) (q (q (q (w 0x1a60b3806902eb 0x57c0c9833300a1 0x59e3e1816f06a6 0x289c05587e70029) (w 0x5be1a9815f0102 0x25a0bfc00300d2 0x1a412f800302be 0x3041d5409782fe)) (q (w 0x3404d80990172 0x1d4c057840910f6 0x97c04b814b0a4e 0x360bf806906c6) (w 0x3437e82d90df5 0x7640ba400d82fe 0x360018069001a 0x290417d857309d1))) (q (q (w 0x25e2fd8a3f00d3 0x11e40f783eb1185 0x208c02187ad01a2 0xf2433b409b8562) (w 0x17ec51f80e9044a 0x26c04b40e98e7a 0x8aa04bc53309f2 0x25c04dc3eb0356)) (q (w 0x25e0178003001a 0x1a62fd853300d1 0xc017809701d1 0x25c34640e9801a) (w 0x25e12480e90b8e 0x3a629985fb0415 0xea07bc31901ed 0xc04b873301d2))))) (q (q (q (q (w 0xee001816f001a 0x2bc3a885dd0061 0x532018c03b001a 0xc42e3825f05b2) (w 0x5bc07e40318076 0xc4072803b8bfa 0x1cd2006c003001a 0x11e44d040318162)) (q (w 0x2c600682b2812f 0x119c24483170429 0x175a0a5c93908f2 0xc42b4855b121e) (w 0x4a40b784650b8e 0x99a018c00d0006 0x5bc37b414d8d0e 0x340018031029a))) (q (q (w 0x3409440318162 0x343998089029b 0xc0b780310162 0x1bec3ab80968063) (w 0x52a044c031015e 0x25e3a98139017a 0x11942ad80cd0759 0x171c09481b5012e)) (q (w 0x4a45ea409788ca 0x34044809704a6 0x1c018825f0062 0x1e1c37f4031801a) (w 0x163c3c386f68113 0x3d414081270112 0xf7c063807503da 0x2c409481d90966)))) (q (q (q (w 0x226018800d0006 0x1d4c293800d0055 0xc40298089029a 0x1f2006c00d000e) (w 0x1d0c3a4800309f2 0x2272015c00d0df2 0x191441180430c4a 0x54c158846908b6)) (q (w 0xfac034812d0456 0x5bc2d7872f124e 0x1d0c387874909f2 0xbc001802b147e) (w 0x14cc0ed4031801a 0x4dc3f4897080d3 0x4ec33c856d07e2 0x1cbc0af8029029e))) (q (q (w 0xc018874100d2 0xa6015800d0e86 0x1d0c0b7809b0e5d 0xae00680030052) (w 0xb2c06e82450c4d 0xc63d7849711ea 0xc2044c34300b5 0x1d02018c53303de)) (q (w 0xa43a6802b07da 0xa9a014c00d0e86 0xa40e58003001e 0xa4c11a402b801a) (w 0x34001803b0df2 0x53c33c403b8052 0x189c58c804700b6 0x1ebc43782b10596))))))))) (q (q (q (q (q (q (q (q (w 0x11e299870f01b6 0x11c397808101e9 0x2b7405a80b30176 0xa9c37c87f50bfa) (w 0xc27c803b0e82 0xac3a68029097e 0xae1b28029801a 0x1d3201dc0070df1)) (q (w 0xec006802b1252 0x272006c029001a 0x1d82014c00d0d02 0xa600680290d6a) (w 0x2852015c9111465 0x5f41c6835107a6 0xee2d78a170bde 0x362023c2850df5))) (q (q (w 0x34014853508f2 0x54c4a3834a80b7 0x1924022823b0232 0x290400a85730742) (w 0xac2a882b10972 0x11e40c38a3313ca 0x11c2fd824f0a6a 0x17ec01d402b89d6)) (q (w 0xac11d87370806 0xa4275804700b6 0x29fc3bc4029801a 0x1f7c5788a968057) (w 0x24e44a384c9134e 0xb2c08c812102a6 0x28cc4f28551058a 0x92408a8479030e)))) (q (q (q (w 0xa600680290056 0x1d9a015c0b91575 0x1d8c106403b8b5e 0x1d7c01d87610a4a) (w 0xa43b089e51122 0x25ac4f24029801a 0x3401484b3008b 0x16c0b9823e80b7)) (q (w 0x2abc37d405b8052 0x14c02d809781ca 0x67412640298052 0x56c1f589ce80b7) (w 0x108c015822b1272 0x119c09682130f92 0x26e1248115017e 0x77439940b1801a))) (q (q (w 0x227a05ec6fd01d2 0x2bc420b862d061a 0x183202dc72300b6 0x172c316864304fe) (w 0x22da02dc05b0516 0x60c08f821d0596 0xaa431640cd8492 0x36623c802b0c1a)) (q (w 0x25fc0ae841b119d 0x45406680d900b6 0x14d410d895d08f2 0x2f43b3805b8492) (w 0xa427c80b10ec6 0x1eaa058caaf001a 0xaec0c187ad03d6 0x2f612481151106))))) (q (q (q (q (w 0x17f40a0844101f9 0x1df405e870681b3 0x3453f801d08f2 0xa400783df01b2) (w 0x2f2007c0b10966 0x1ec411740bd803a 0x2e40338613043e 0x1b431181a9007e)) (q (w 0x1d4c0ae812310be 0x1d5c38985350b5e 0x2542fc82310186 0x3406180e50df6) (w 0x2c4014827911a2 0x177c006400f801e 0x2da415881e88053 0x25ac01fc18704da))) (q (q (w 0x100c00387010a6a 0xa400680070dfa 0x1cc00a4067801e 0xd4c1ef80ab144e) (w 0x133433983eb0dee 0x1bf4233812d044a 0x3c003802900ce 0x1c01486fd0806)) (q (w 0xb2c3164029801e 0xfa033c229058a 0x83c07d403f8966 0x8cc04986f711e6) (w 0x2c2c02e81a480db 0x187c05b805502d6 0x19c16588a306f2 0x3b406784830fe2)))) (q (q (q (w 0x1abc036867300e2 0x1c0c37b8471132a 0xf7c00e80c71252 0x15629a8479000e) (w 0x12cc21d80cf007d 0x1764948700807f 0x2ac03b88450029 0x1741ef83531686)) (q (w 0x1c2598055007e 0x104582403f8a6a 0x18b4282860d0b26 0x16a41288111003a) (w 0x1e7413582d70596 0x1abc06780e104da 0x61c21d8471132a 0x11e449487010e06))) (q (q (w 0xfc00840418a6a 0xa4007800d06ca 0x1560078364807f 0x4fc494806d0ce5) (w 0x1540088041133e 0x1c259800d007e 0xa60148125001e 0x1d4401fc2311595)) (q (w 0xa9400680290186 0x30c014800f0bba 0x177c37d400f801a 0xa4061800f01ca) (w 0xfc006400f801a 0x259a014c00f0e86 0x1d14411815d0306 0x1d244b885af0562)))))) (q (q (q (q (q (w 0x92400681150e1e 0x3c01486f9000e 0x2cc4bf88de807f 0x1c006800f1022) (w 0x1cc16b4041827a 0x10406f80e1086a 0x2a2c33c8b2b0e5e 0x3c01486f90e86)) (q (w 0xfe01f808f0916 0xd6124803512cd 0x1cbc1f5846b0455 0x1144cf87468083) (w 0x15610689e4808b 0xc4c19582170e89 0xff402a8747058e 0x122c0478a8b0cf2))) (q (q (w 0x1d0c3a48041008a 0x3429a803f0e9a 0x3c01486f9000e 0x61c068810a8053) (w 0x92408a8a3313ca 0xf7c05e86f8807f 0x12cc387874901b2 0xa6006800f0052)) (q (w 0xa400783650e99 0x1c49486f88083 0xa600780410052 0x34c122810912cd) (w 0x1c3c3a48497019a 0x34124896d0e86 0x106014800f0e82 0xb8414a82bf04ed)))) (q (q (q (w 0x8c43a0812b1296 0xa402080070df2 0x72a020c00d001e 0x3400780410bbe) (w 0x7f2022c00f0e9a 0x914309801f803e 0x1d1c11c83a11226 0x36c158862f13ca)) (q (w 0x14d43d780cd01a6 0x1b7437c85fd12da 0x1d0402282490436 0x343a4870f0052) (w 0x207202ec041001e 0x21bc17f819b0502 0x8643d780db0562 0x50c014874100cf))) (q (q (w 0x8c437c85fd1206 0x104007800d00ba 0x4ac269894a8053 0xa400386f9008a) (w 0x166a006c00d001e 0x3e25080e309b6 0x1eaa014c2490435 0x2b1c00540418526)) (q (w 0x33c34d400b886e 0x32005c43b0016 0x17630280458b62 0x1bf2036c35d0be5) (w 0x122c4958211025a 0x341f1805d00da 0xdfc17987e080bb 0x109c1dd80610072))))) (q (q (q (q (w 0x1c8c40e80b302aa 0x143419483e30102 0x1814127801507c6 0x3402e89650b62) (w 0xac42fb402f805e 0xf6447d80cf0f5a 0xbc1f18437015a 0x15b40534039801a)) (q (w 0x1a02ec13b0292 0x259a01cc0390016 0x3404081a302aa 0x6340ff84790efa) (w 0x1de406787ad10de 0x259402e8ac70b62 0xe421d8019005e 0x5543594061801a))) (q (q (w 0x18400680810346 0xbc563896500ba 0xf8c01c800d0032 0x5c40974039801a) (w 0x277a02ec07902b2 0x74a030c7ad0562 0x33c030406d8526 0x17ca030c0450876)) (q (w 0x1eb40d182b105ee 0x218426684550cea 0x10ec067804f133e 0x1d407a813d024e) (w 0x3401c83df0192 0x186030800d038e 0x6042fb850b0059 0x1a543d6886f0562)))) (q (q (q (w 0x10dc09283df00d6 0x23ec0678039127e 0x341f1800d00c2 0x18654d87068073) (w 0xb42038c92b0e0d 0x2ec05a8afb132a 0x1c0c38082490e46 0x11e414f846b1542)) (q (w 0x1cc55086fc80e7 0x280c437407180e2 0x1daa039c43b019e 0x15cc075810f0392) (w 0x101c00b856d0bee 0x5f403883870766 0x16d45bf833100ee 0x14d400589650b62))) (q (q (w 0xcec06780df05ae 0x3421b843b158e 0x2884115400b8072 0x14d439e83eb109a) (w 0x2f8c0cf8848802f 0x1cc2b981bd0e6a 0xcec2d8801710de 0x5dc21d80cf086e)) (q (w 0xe41ef80c90b6a 0x2e006800b133e 0x2c3af81bd0ecd 0xe400685b10b6a) (w 0x5e15d80408017 0x2c020c3e30019 0x73406c80608017 0x23ec06787ad0562))))))) (q (q (q (q (q (q (w 0x7458540618016 0xb5c56e80b5058a 0x11e444a80a9024a 0x1843d6886f0052) (w 0xe400588fb019e 0x341f1800b01b2 0x1d9c13187068017 0x7600584b3008a)) (q (w 0xbcc07a80c905ad 0x2994341807b027a 0x742d887670012 0x2c259848b001a) (w 0x7ec005401d8082 0xa7c0e981ce8073 0x3401c85330083 0xf8c00e800b0966))) (q (q (w 0x43c0e7401d801a 0x341f185b10ece 0x12cc01c801d0a72 0x16c439e401d8016) (w 0xbc4fb816f0073 0x2c259848b001a 0x10d40f2402f803a 0x2040248bd916fe)) (q (w 0x342d8873d0652 0x12e425b80150966 0x27da022c01d0016 0x114024c00b0916) (w 0x13b416b402f805e 0xca4027869d058e 0x1144d48778808b 0x16d43b8877d005e)))) (q (q (q (w 0x542d8801d0e7a 0x3400584b9096e 0x341f1812d0092 0x16c40208766802b) (w 0x5400584b3001a 0x7400a873300de 0x341f1800b0966 0x56233874e8017)) (q (w 0xfac533800b099a 0x741b3872e803b 0x1d2404f401d8016 0x154c2a78222805f) (w 0xb3408f85e68083 0x76096801c808b 0x11e4024c041013d 0xbe387802e809f))) (q (q (w 0xb5a030c479013d 0x1194383406f85da 0x1d3a038c6f90dfa 0x15f422e40738cce) (w 0x240db81e080eb 0x80459b828c8013 0x5e42b84079859a 0x1760ac805d09ee)) (q (w 0xa6c05f822d0fbd 0x23e24784990512 0x1832049c0c500d5 0x27ea04ac0d701a2) (w 0x2245d540a78522 0x69c0c181088157 0x14dc03282330352 0x17f40c24065848a))))) (q (q (q (q (w 0x5c45c2805c815b 0x2eea02ec1590666 0x96a058c47b07fe 0x1dc205bc25704ba) (w 0x47c03c40b98b6a 0x213c5af40798492 0x178205dc523023e 0x1de205ec57b0932)) (q (w 0xf438140c5912e 0x153c3c0877d0446 0xf437d40c78aa6 0xb2408b827a8193) (w 0x16ec145824b0e76 0x35e0e5874c819b 0x1e12064c0c90eb5 0x36621483590b62))) (q (q (w 0x116081811b0089 0xa0c0d0811305bd 0x6e402180451756 0x92440982bd1512) (w 0x1d432b87de808b 0x18c40e887c70af6 0x743a04075810e 0x2c3aa40878e86)) (q (w 0x2c3ad40dd8ef6 0x2c37d40df8f0a 0x2c3b440e18e12 0x2c3c040e38ea2) (w 0x7d438340e58eae 0x27e4048864081d3 0x1f22048cbc112aa 0x2baa075c72303c6)))) (q (q (q (w 0x1e2a076c28f02f6 0x168c5ee8a0d0796 0x13440b083a50b42 0x90c40e80d515f6) (w 0xa7429183410492 0x3541cd84d081ab 0x208a06ac3410492 0xa2412c40f5820a)) (q (w 0x3243a840fb8496 0x3f606b87428193 0x324005803d0ed1 0x16d43a3410381be) (w 0x42e1fa89f2820b 0x2c3a941119686 0x122c28841138ee6 0xaf441683c10302))) (q (q (w 0x1cc4057872e822f 0x4660508756815f 0x1cca08dc00d035d 0x1d8a01ec6f7007a) (w 0x16c406b4121818e 0x48e1b780c900a6 0x472081c10301c1 0x88c0e285e70b42)) (q (w 0x1d3a08ec2bd0082 0x2c39f87690032 0x642d8811a8033 0x1cc4005873e8033) (w 0x496006874e8237 0x18b2019c0330df5 0x2e4c3d74095812a 0x4ae124849711ea)))))) (q (q (q (q (q (w 0x130c2878573067d 0x3b441680430302 0x2040884139857a 0x145c4918a470ea6) (w 0x25c3a041118a4e 0x25e088825f0b6a 0x59c2da8aaf0e5d 0x23243f1413d8a66)) (q (w 0x16d4397813d007a 0x25c0058167179a 0x1d1a01ec5330222 0x149c3b585b5155e) (w 0x1740374097807a 0x25c5e980830282 0x1dac5bb80810f2a 0x149c01e87610eaa))) (q (q (w 0x10c02f82dc807b 0x140b282bb1106 0x11e41498adb103a 0x42a002c249035a) (w 0x37202ec08102be 0x1ca4064405f8e52 0xf9a037c7530762 0x1d74006875300da)) (q (w 0x1fdc011409780de 0xf403780970df6 0x1765a1805c80df 0xb3c230827b0321) (w 0xd242e980ff0ac2 0x222c23c829f15ba 0x18da04bc2490b76 0x4c438a80f51752)))) (q (q (q (w 0x11bc22f85a3081a 0x2fc21180eb115e 0x1bfc1248479176a 0x16c406b88370dee) (w 0x35a07ac05d0e0e 0x1ac0048793040e 0x33c07980ef00b2 0x1cf43b882cf0f5a)) (q (w 0x31c07a80830282 0x1ca4005803d012e 0x1de202cc06f00ba 0x1dac38080830762) (w 0x166037872900b2 0x16c404bcaaf0e9d 0x2c072800501be 0x6dc52a80ee800b))) (q (q (w 0x1d3a004c1410012 0x40c070800901ee 0x44c02e811b000a 0x1bc005805901ba) (w 0x1d8c23c8304800b 0x283c0458a8480b3 0x2041a9815f0326 0x4c438a82ea80bb)) (q (w 0x10842d18a6f0816 0x11e405f80eb01f6 0x1d0c02e87330632 0x1d7c02c87670b62) (w 0x1407187630ec2 0x112002c03d00de 0xa7c1de40458eae 0x17637d80c900b3))))) (q (q (q (q (w 0x1143ae85b50019 0xf6002803d00ba 0x54400580410271 0x65416780428083) (w 0xa7c56e8349016a 0x208a022c24908f2 0xa2414d80430986 0x31c06b8b81059e)) (q (w 0x5442da8041008a 0x10601e800b000a 0x20c3bc8a7f0209 0x14020805f0e02) (w 0x3440e14041807a 0x6e402187ad0986 0x39423c82bb1106 0x29fc08140458016))) (q (q (w 0x5442da874f008a 0xf4005804101ba 0x2bc201ec00509ca 0xb3c03a81d10086) (w 0x206427f810d0f1e 0xec3b184790b76 0x59c39985b50e86 0xf412f80e30ec2)) (q (w 0x160411b4005800a 0x1774002842902d2 0xec46080fc8077 0xf638f80048077) (w 0x2b2020c6dd0009 0x248c5ea80458282 0xa7c0e9405d9242 0x1743b980d900bf)))) (q (q (q (w 0x1be0318053024a 0x17e37f805f0e0d 0x1403180450b62 0x50405281f0808b) (w 0x22433f40758bfa 0x2d443782cb0c4e 0x11e439a80db0f5e 0x34c16580aa8113)) (q (w 0x1a0c39e87ad10de 0x2240b1837d019e 0x9459080ef00f6 0x1c8c40e89830166) (w 0x17c0a080750502 0x10402e806f008a 0x14c01e81250b62 0x3ca01ec00500c6))) (q (q (w 0xf2020c0ef0126 0xec3a7403d8b6a 0x18c029803d001a 0xcc4028403b800a) (w 0x57c1a983150326 0x116132803a807b 0x1f401d405389f2 0x13e402980e500bb)) (q (w 0x13e4053803a80a7 0x149c0e9405380a6 0x16d42ad811280bf 0x37c27c803b0036) (w 0xa7c02f401b8b62 0xec23c803080bf 0x16c439e84f90063 0xfb401d40638036)))))))) (q (q (q (q (q (q (w 0x1f6095803a80eb 0x18c27c80750035 0xa6c144807c80c7 0x1fc042407d8142) (w 0x1c1c03e825702aa 0x16c4031815f00ea 0x12fc124801b0852 0x6e02984f90076)) (q (w 0x1e8401d40539016 0x1f600d806389f2 0x13e401d8a690071 0x63a01cc07d0036) (w 0x18cc02185550afa 0x2cb4167896112ee 0xf43a987570a4e 0xec23c80390b6a))) (q (q (w 0x14c00d85dd09f2 0x1be409a86f68037 0x20ec02b4039959a 0x1c2439f8409065e) (w 0x12fc01c874f00e6 0x1bea01cc5c7001a 0x3401c875d02d2 0xe600d84f90076)) (q (w 0x13201ec09f035d 0x5a4149815100e6 0xec00685c70072 0xe600d813309f2) (w 0xe411b81190079 0xec00684790266 0x248201cc01b09f2 0x1c243ae8001065e)))) (q (q (q (w 0xda2000c00d0e9e 0x21ec01580990182 0x1c437d840910d2 0x16ec0b480bd0df2) (w 0x625f85c70002 0x8dc08c805d089d 0xe41b1815f0002 0x600d84f90076)) (q (w 0x343c0805d0e11 0x75a015c4f90036 0x254c167849d12ee 0x45c37c87030dfe) (w 0xc4c015835308f2 0x59c0af83530326 0x13e401d8001003a 0xb643ae40018036))) (q (q (w 0x13e401d800d0e9e 0xe6031802b8036 0x845c08467011d 0x14cc1f5807908f2) (w 0x2bc08c8069010e 0x40158039046e 0x6c27c803b097e 0xae405802a807b)) (q (w 0x8940aa807f04e5 0x92405f846704b6 0x427c803b02be 0x1d0401c8237007a) (w 0x2732000c01b0056 0xdc016816d1436 0x1f9c50a8193141e 0x59c040815f06a6))))) (q (q (q (q (w 0x13e401d8001003a 0x1c02000c01b001a 0x1bda00dc001008a 0x1c6424b80db0f3e) (w 0x822015c2490036 0x804427811f0a12 0x80a016c2490316 0x1ebc25384a10736)) (q (w 0x88406a847901b6 0x13d41a0802d0b62 0x1b745e886f70682 0x1c1a016c03b0002) (w 0x16c401680378dba 0xc439b402b8056 0x125c27a402d8002 0xfb439e83410063))) (q (q (w 0x1cd2016c5b1005a 0xb4406a81630b6a 0x207413880a3004a 0xa04157806b1306) (w 0x2c6417e8b210276 0x1eb447582b10166 0x10406785b108f2 0x45bb40258282)) (q (w 0x1eb41588b168073 0xe401287850e7a 0x50402080cf028e 0xac016803b04be) (w 0x2a841f340258b62 0x259a015c0250df6 0x126c0f381451706 0x7bc24880bb08d2)))) (q (q (q (w 0x49c3fb8a4307d6 0x148c01582db0046 0x943ab80dd0236 0xb42012c00108f2) (w 0x36c56e8bb5016a 0x66427080cb01a6 0x105423c8703179e 0x6c36e85b50492)) (q (w 0x6e2d880370002 0x16c400080750ef1 0x504056806e8057 0xb6c01285b504be) (w 0x2d3c1a3401b8036 0xc40968245091a 0xfb408c80b9092e 0x9242d8802b0036))) (q (q (w 0x146c03686fa8037 0x6c06e85b50226 0x11e4046402b8002 0x1d6c00c8249035a) (w 0xd8c20a86fb0056 0x146c27083f90eae 0x92401285b50226 0x66000801b01ba)) (q (w 0x8c3fb80f107cd 0x6c089801905b6 0x6e38f80198b6a 0x62011c75700c1) (w 0x2cbc02040258f42 0x2a8400c80250fee 0x1bea012c2490036 0xae00d80190e52)))))) (q (q (q (q (w 0x18bc02581370121 0x15d41f5833f173e 0x148c12482a108f2 0x1cc401582db0192) (w 0x43aa87570032 0x472015c01b004a 0x146c1b180ed0aea 0x1d5400c82490542)) (q (w 0x6c01585b50ea6 0x58c04a402b8002 0x259c5da89770f52 0xfe401580c9165a) (w 0x1d4c28d84e10542 0x177423c82490b6a 0x43aa87570032 0x97a00cc01b004a))) (q (q (w 0xc3a7835914be 0x6e40580010032 0x74406682970c61 0x16ec23c82c30e4a) (w 0x174c23687570526 0x16ec3a082930202 0x6c00c80030eba 0x1d743aa88e50002)) (q (w 0x6c00080190006 0x97c1b5875c804b 0x1d0400180250066 0x96000801b0032) (w 0xc00d87290eb9 0x1d72015c0010032 0x43aa8003090e 0x6c01580250192)))) (q (q (w 0x2a8406f40038032 0xc21480e10b62 0x19140b0860c8033 0x15fc45d80d112ce) (w 0x1ea44aa8b4f0086 0xb3c24e896112ee 0x1c0c12482a1025a 0x6400084790e02)) (w 0x6e00c84790092 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15502581800),(1,14361731112),(2,459419944321720360),(3,1581108),(4,76775091548753152718127144),(5,2089175),(6,2089172),(7,1405117105972922713366865235401512440796921900),(8,16912449588),(9,7932775561465181298750),(10,1144030862041161821),(11,68723839246377),(12,959372282202333224),(13,959372280256176168),(14,118211728703585),(15,20771337627075121854693708975929704453),(16,38387305919408949328101429),(17,963840145755914305),(19,4630945797),(20,68723033874473),(23,954832946501156929),(26,32040371439821719932796934),(31,3911178174616077434921),(35,9335016318900585799721),(39,8523620417),(40,1040449724912550020),(42,4612163457169406468137),(44,68009973429049893304582197),(45,4612163456068686880809),(47,117106377793589),(50,262471701295323825551874269201),(51,77378373619172491760377897),(61,9731907624),(65,139103322169537),(69,10134478901),(75,1144030862040899637),(77,53332018634793),(78,477434892520005685),(84,105561505751093),(86,9408852904619508506784),(88,9408852904619776942225),(91,32038969428723673919160326),(97,5839167529),(98,126458199507046),(100,963838496421363776),(105,5838954549),(108,1144038008866963543),(111,138546921832534),(112,105561572687936),(113,123153758814294),(115,968343745853186101),(116,105561438453824),(120,68726255525941),(124,549473243426676786),(129,567521729212760128),(131,9372081023002708713513),(132,262469584605138265085242023954),(135,7858875982535073374249),(137,125352782102614),(138,3355779079),(140,14362312811),(144,139646299103328),(145,1139528361791193152),(148,1876020),(151,1044931881580167208),(163,1157548813655277761),(175,128108608430120),(221,1144041314314805449),(222,959335446885081129),(258,1153045206041075745),(267,4612154448318535475241),(284,9445881510652964077758),(290,6308945939),(303,15034138720),(355,1040449725382860996),(363,9798992004),(386,572025879267156034),(387,118210990178356),(388,14647138180724011745284),(394,127008023060615),(398,17046528094),(410,1031448024021835924),(428,1144038014773264510),(434,2072628),(486,70126220901794977823129734),(497,1744948),(506,123709689569481),(520,69822545518633),(572,67),(606,1144037465621504206),(638,127008023060503),(650,1040453574143320214),(664,17614380569794185001388763292597895172),(711,563005484463366196),(751,532521),(790,1783483730447679532),(793,38387232150447051724275748),(817,139652271947876),(837,139654889193537),(846,127008023060627),(911,8523538485),(925,8523595835),(940,2576128482901506729126833940480006),(955,3837197511650619736100),(966,69827377741886),(976,8523849825),(980,8523595798),(982,4161183766),(983,5838979125),(985,69827377725500),(997,10000244789),(1014,69823350833184),(1025,1153045210403151953),(1029,1040471),(1030,69827377766453),(1038,4026966052),(1048,53332018872373),(1144,1153045214564819104),(1173,532533),(1206,47832111587335),(1212,7181500496),(1221,8389484636),(1231,127008492937417),(1266,56628405936150),(1280,56630687735849),(1283,69826370871318),(1315,125359358812256),(1343,8389304373),(1353,8389402711),(1388,532497),(1390,8389042196),(1414,6510329941),(1415,8523620437),(1441,1040455223679312073),(1471,120960574890117),(1507,262469584605138265085242023957),(1513,126456722956352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6c012c0e70009 0x6600c80030852 0xc00587810139 0xc005804f0e9e) (w 0x1274010401b8032 0x6437c870308f2 0xc005801b0e12 0xc21480248037)) (q (w 0x25a00dc01b0043 0x6c00580e10032 0x1200cc0030852 0xc214804f0a3e) (w 0x640008bd30032 0x6c28f877a8037 0xc00580010032 0x6e07380028033))) (q (q (w 0x1274012cb0d0e8d 0x400d87790b62 0x1de42d880248037 0x6c000849d0a3e) (w 0xe8c298401b8f42 0x126c21185a7004e 0x2c3405f8831099a 0x1dec124874f002a)) (q (w 0xc000800b0f02 0x44c07880de802b 0x4b400a85b50b62 0x147c001801b0852) (w 0x2c000801b0ef6 0x147c01040018006 0x160018429000a 0x38c0048a7f0e9d)))) (q (q (q (w 0x10a400080050206 0x6416d80030016 0xdfc1e884bc8003 0xd4c4cf833116fe) (w 0x170c14480f88007 0x9a401a80d10eb2 0x11e412482cf022a 0x1c2438180058002)) (q (w 0x2004c92b0016 0x142004c0090a6a 0x1ddc40e401580ee 0x1e0401f818702ae) (w 0x66000800b01ce 0x1dec00dc7750009 0x1ea200cc00b0032 0x18ca010c49d09fa))) (q (q (w 0x57416785150916 0x6ec010875f0116 0x64005800108f2 0x1d3c04d87688043) (w 0x5416b80030042 0x2c00c869d062a 0x39c00d40038002 0x1e0402a877a802b)) (q (w 0x40058107002a 0x5600480030106 0x5416784fd0f59 0x44c18982168037) (w 0x6c08181bb058e 0x12fc00a8b4307ea 0x2c21480010006 0x429a800905b6))))) (q (q (q (q (w 0xc740024003803a 0x22c005843b0916 0x542d880de802b 0x6f4089401b8852) (w 0x5421480010b6a 0x1d24002401b8036 0xe00d8002803b 0xc21480050205)) (q (w 0xc090800905b6 0x743a740038016 0x16a004c00b0036 0x400480150f02) (w 0xc00c84f90016 0x3a2001c0010a6a 0x2da004c4151256 0xb2c005c2450212))) (q (q (w 0x11e43d780d3092e 0x92400181190002 0x54023875a802b 0x9240008003022a) (w 0x1cec005401585b6 0x46423c896d092a 0x420882490006 0x5600a80088017)) (q (w 0xc16d871f0191 0x1a0c24580648033 0x31411c80b111e2 0x1ebc0698a010562) (w 0x17f400181190002 0x3640a080ad0e7a 0x97c06481230032 0xc00482db002a)))) (q (q (q (w 0xc00b86fa8013 0x2f1c01a40158002 0x1ebc06982cb15ba 0x54124896d08f2) (w 0x5600480010152 0xc02f85b50ea5 0x16412f40179526 0x1c7c00cc003002e)) (q (w 0x91400f83088037 0xb2c069862d01b6 0x7600080290f5e 0x1cdc11c87cb0669) (w 0x198c2fe80ad0e6a 0x129c007401f8282 0xd8c0a38067003a 0xac416589e5003e))) (q (q (w 0x11e43d780db01a6 0x6c00c81410052 0x5c12f8001021e 0x3e0048003002a) (w 0x262c4bc85fd1005 0x50400d800f0f02 0x24001801704be 0x1d5c0024009802a)) (q (w 0xc004800d0eba 0x1d3c406800a800b 0x412f80050186 0x2e0018009001a) (w 0x2c1ac871f0009 0xe0048003001a 0xa002c02304bd 0xf8c000c0010a6a)))))) (q (q (q (w 0x2600081288007 0x4a005c0010021 0x15d415e8a07019e 0x1e0008006801f) (w 0x163a008c00106c9 0x418340138002 0x56001802e8003 0x5600a80030e85)) (q (w 0x5600a80030df1 0x57c10c83cd025d 0x49c3b087ed062a 0x19f403d8001001e) (w 0x60048a4715b2 0x4c005c0110015 0x243af80010e66 0x600a804f0bbe))) (q (q (w 0x540008b0f0df9 0x400286fa8003 0x1c0c1824001800e 0x64058000800b) (w 0x1e343d9820505bd 0x171c30182990002 0x2c15e85dd05b6 0x400286fe8003)) (q (w 0x1c004800b08f2 0x4008868a8003 0xe001800c800b 0x1c3844005800a) (w 0x18001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h44 h56 h60 h64 h76 h78 h91 h92 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2055,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u76 Z187 76),Z1500,Z2372,Z3913⟩,⟨(R u14 Z680 14),(R Z1657 u92 92),Z2613,Z4072⟩,⟨Z936,Z1867,Z2824,Z4160⟩⟩,⟨⟨(R u1 Z38 1),(R u56 Z1191 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3495⟩,⟨Z405,(R u14 Z1520 14),(R u15 Z2395 15),Z3997⟩,⟨(R u15 Z743 15),Z1732,(R u56 Z2654 56),Z4092⟩,⟨Z1001,Z1905,(R u57 Z2923 57),Z1001⟩⟩,⟨⟨(R u1 Z92 1),Z1225,Z2276,Z3661⟩,⟨Z479,Z1562,Z2437,Z4020⟩,⟨(R u76 Z822 76),Z1773,Z2689,Z4114⟩,⟨(R Z1041 u92 92),(R u37 Z1960 37),(R u57 Z3117 57),(R Z1041 u92 92)⟩⟩,⟨⟨Z154,(R (R Z1335 u89 89) u92 92),(R u14 Z2339 14),Z3866⟩,⟨(R u76 Z547 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z4039⟩,⟨Z900,Z1817,(R u56 Z2767 56),Z4134⟩,⟨(R u21 Z1080 21),(R u56 Z2017 56),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),(R u57 Z2067 57),Z3318⟩,⟨(R (R Z297 u69 69) u78 78),(R u14 Z1506 14),(R Z2381 u78 78),Z3982⟩,⟨(R u14 Z687 14),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z4078⟩,⟨Z946,(R u37 Z1873 37),Z2852,Z946⟩⟩,⟨⟨(R u1 Z45 1),(R u56 Z1195 56),Z2170,Z3517⟩,⟨(R Z429 u137 137),Z1539,(R u15 Z2401 15),Z4001⟩,⟨(R u15 (R u14 Z779 14) 15),Z1749,(R u56 Z2659 56),Z4100⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2927 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3670⟩,⟨(R u76 Z500 76),(R u15 Z1569 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4024⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R (R Z2699 u120 120) u124 124),Z4118⟩,⟨(R u85 Z1061 85),(R u37 Z1971 37),Z3167,(R u85 Z1061 85)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3872⟩,⟨(R u76 Z596 76),Z1636,Z2548,Z4043⟩,⟨Z906,Z1825,Z2778,Z4140⟩,⟨(R u85 Z1103 85),(R u56 Z2025 56),(R (R Z3237 u59 59) u191 191),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u57 Z2080 57),Z3323⟩,⟨Z353,(R u14 Z1512 14),(R u15 Z2386 15),Z3988⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z4082⟩,⟨Z969,(R u101 Z1891 101),(R u56 Z2862 56),Z969⟩⟩,⟨⟨(R u65 Z66 65),(R u56 Z1200 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3525⟩,⟨(R (R Z455 u89 89) u105 105),Z1553,Z2413,Z4006⟩,⟨(R u15 Z786 15),Z1753,Z2663,Z4104⟩,⟨Z1027,(R u101 Z1932 101),(R u122 (R u121 Z2978 121) 122),Z1027⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2317 101),Z3769⟩,⟨(R u27 (R u15 Z524 15) 27),(R u15 Z1573 15),Z2475,Z4028⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,(R u37 (R u21 Z2719 21) 37),Z4124⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1447,(R u14 Z2348 14),Z3901⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1646,(R (R Z2563 u58 58) u178 178),Z4049⟩,⟨Z924,(R (R Z1843 u44 44) u164 164),(R Z2803 u120 120),Z4146⟩,⟨(R u85 Z1109 85),(R u56 Z2031 56),(R (R Z3259 u123 123) u125 125),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2126,Z3351⟩,⟨(R Z377 u136 136),(R u14 Z1516 14),Z2390,Z3993⟩,⟨(R u15 Z730 15),Z1726,(R u56 Z2648 56),Z4086⟩,⟨Z989,(R u101 Z1896 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z989⟩⟩,⟨⟨Z87,Z1213,(R (R Z2218 u105 105) u108 108),Z3639⟩,⟨Z469,(R u27 Z1558 27),Z2425,Z4014⟩,⟨(R u14 Z793 14),Z1763,(R u60 Z2667 60),Z4108⟩,⟨(R Z1037 u92 92),(R u101 Z1936 101),(R u122 (R u121 Z2982 121) 122),(R Z1037 u92 92)⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3823⟩,⟨(R u15 Z530 15),(R (R Z1605 u79 79) u91 91),(R Z2484 u108 108),Z4035⟩,⟨Z896,Z1808,Z2753,Z4128⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R u122 Z3203 122),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z183,(R u21 Z1462 21),Z2361,Z3907⟩,⟨(R u15 (R u14 Z621 14) 15),(R Z1653 u92 92),Z2594,Z4068⟩,⟨Z928,Z1851,(R u56 Z2813 56),Z4152⟩,⟨(R u21 Z1130 21),Z2046,Z3293,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),(R Z2058 u120 120),(R (R Z3312 u120 120) u124 124)⟩,⟨Z190,Z1501,(R Z2378 u78 78),Z3916⟩,⟨(R u14 Z681 14),(R Z1658 u92 92),(R (R Z2615 u59 59) u179 179),Z4073⟩,⟨(R u27 Z941 27),(R Z1868 u108 108),Z2832,Z4161⟩⟩,⟨⟨(R u1 Z39 1),(R u56 Z1192 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500⟩,⟨Z406,Z1527,(R u15 Z2398 15),Z3998⟩,⟨(R u15 Z744 15),Z1734,(R u60 Z2655 60),Z4093⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),(R u57 Z2924 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u120 120),(R u37 Z2278 37),Z3663⟩,⟨(R u76 Z488 76),(R u15 Z1563 15),Z2444,Z4021⟩,⟨Z823,Z1774,(R (R Z2694 u120 120) u124 124),Z4115⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R u57 Z3118 57),(R u21 Z1046 21)⟩⟩,⟨⟨Z157,(R u27 Z1353 27),Z2340,Z3868⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2511,Z4040⟩,⟨Z901,Z1818,(R u56 Z2768 56),Z4135⟩,⟨(R u21 Z1081 21),Z2018,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u57 Z2070 57),Z3319⟩,⟨(R (R Z298 u69 69) u78 78),Z1507,Z2382,Z3983⟩,⟨(R u14 Z688 14),(R u37 (R u1 Z1677 1) 37),Z2626,Z4079⟩,⟨(R u27 Z954 27),(R u37 (R Z1888 u5 5) 37),(R Z2853 u120 120),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1197 56),Z2183,Z3519⟩,⟨(R u65 Z434 65),Z1541,(R u15 Z2402 15),Z4002⟩,⟨(R u15 (R u14 Z780 14) 15),Z1750,(R u56 Z2660 56),Z4101⟩,⟨Z1016,(R u37 Z1911 37),(R u57 Z2928 57),Z1016⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R u37 Z2290 37),Z3690⟩,⟨(R u76 Z501 76),(R u27 (R u15 Z1570 15) 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025⟩,⟨(R u21 (R u1 Z842 1) 21),Z1787,Z2700,Z4119⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),Z3168,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u14 Z2345 14),Z3898⟩,⟨(R (R u76 Z612 76) u92 92),Z1640,Z2551,Z4044⟩,⟨Z908,(R (R Z1839 u44 44) u164 164),Z2796,Z4141⟩,⟨(R u85 Z1104 85),(R u56 Z2028 56),Z3247,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1168 85),Z2086,Z3325⟩,⟨Z370,Z1513,Z2387,Z3990⟩,⟨(R u15 Z725 15),Z1712,(R (R Z2644 u113 113) u123 123),Z4083⟩,⟨Z972,(R u101 Z1892 101),(R u56 Z2863 56),Z972⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1201 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z459,(R u27 Z1554 27),Z2414,Z4007⟩,⟨(R u15 Z787 15),Z1754,(R u60 (R u56 Z2664 56) 60),Z4105⟩,⟨Z1028,(R u101 Z1933 101),(R u122 (R u121 Z2979 121) 122),Z1028⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R (R Z2325 u105 105) u125 125),Z3773⟩,⟨(R u15 Z525 15),Z1583,Z2476,Z4029⟩,⟨(R u85 (R u65 Z868 65) 85),Z1799,(R u37 (R u21 Z2720 21) 37),Z4125⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1068 85)⟩⟩,⟨⟨Z180,(R u21 Z1449 21),(R u14 Z2349 14),Z3903⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1647,(R (R Z2565 u58 58) u178 178),Z4065⟩,⟨Z925,(R (R Z1844 u44 44) u164 164),Z2806,Z4147⟩,⟨(R u85 Z1110 85),Z2033,(R (R Z3260 u123 123) u125 125),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1188,Z2135,Z3488⟩,⟨Z398,(R u14 Z1517 14),(R u15 Z2391 15),Z3994⟩,⟨(R u15 Z731 15),Z1727,(R u60 Z2649 60),Z4087⟩,⟨Z990,(R u101 Z1898 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z990⟩⟩,⟨⟨Z88,Z1216,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3644⟩,⟨(R u14 Z476 14),(R u27 (R u15 Z1559 15) 27),(R Z2430 u79 79),Z4016⟩,⟨Z797,Z1765,Z2676,Z4109⟩,⟨Z1038,(R u101 Z1940 101),(R u57 Z3106 57),Z1038⟩⟩,⟨⟨Z148,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3824⟩,⟨(R u27 (R u15 Z531 15) 27),Z1606,Z2485,Z4036⟩,⟨Z897,Z1811,(R u56 Z2764 56),Z4131⟩,⟨Z1076,(R u101 Z1998 101),(R Z3208 u125 125),Z1076⟩⟩,⟨⟨(R u76 Z184 76),(R Z1470 u157 157),Z2366,Z3908⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1654 u92 92),Z2606,Z4069⟩,⟨Z930,Z1854,(R u56 Z2814 56),Z4153⟩,⟨(R u21 Z1131 21),Z2048,Z3294,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),(R Z2060 u120 120),(R (R Z3316 u120 120) u124 124)⟩,⟨Z247,(R u14 Z1503 14),(R Z2379 u78 78),Z3917⟩,⟨(R u14 Z683 14),Z1659,(R (R Z2616 u59 59) u179 179),Z4074⟩,⟨(R u27 Z944 27),(R Z1869 u108 108),Z2849,Z4167⟩⟩,⟨⟨(R u1 Z43 1),Z1193,Z2161,Z3501⟩,⟨(R u1 Z408 1),Z1530,Z2399,Z3999⟩,⟨(R (R u15 Z748 15) u143 143),Z1735,(R u60 Z2656 60),Z4094⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),(R u57 Z2925 57),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1231 u120 120),(R u37 Z2281 37),Z3665⟩,⟨(R u76 Z489 76),(R u27 (R u15 Z1565 15) 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4022⟩,⟨(R (R Z827 u78 78) u79 79),Z1775,(R (R Z2695 u120 120) u124 124),Z4116⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),Z3129,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z160,(R u27 Z1358 27),Z2341,Z3870⟩,⟨(R u76 Z592 76),Z1634,Z2541,Z4041⟩,⟨Z903,Z1819,Z2770,Z4136⟩,⟨(R u21 Z1083 21),(R u56 Z2019 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R u57 Z2074 57),Z3321⟩,⟨(R u15 Z305 15),(R u14 Z1510 14),Z2383,Z3984⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z4080⟩,⟨(R u27 Z956 27),(R u101 Z1889 101),(R Z2855 u120 120),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1198 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u65 Z437 65),(R Z1550 u78 78),Z2409,Z4003⟩,⟨(R u15 (R u14 Z781 14) 15),Z1751,(R u60 Z2661 60),Z4102⟩,⟨Z1021,(R u37 Z1912 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1021⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R Z2299 u173 173),Z3703⟩,⟨(R Z510 u78 78),(R u27 Z1571 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026⟩,⟨(R u21 (R u1 Z847 1) 21),Z1788,(R u37 (R u21 Z2710 21) 37),Z4122⟩,⟨(R u85 Z1064 85),(R u37 Z1973 37),Z3178,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2346,Z3899⟩,⟨(R (R u76 Z613 76) u108 108),Z1641,Z2560,Z4045⟩,⟨Z920,(R Z1841 u164 164),Z2799,Z4142⟩,⟨(R u85 Z1106 85),Z2029,Z3257,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),Z2117,Z3327⟩,⟨(R Z375 u136 136),(R u14 Z1514 14),Z2388,Z3991⟩,⟨(R u15 Z727 15),Z1723,(R (R Z2646 u113 113) u123 123),Z4084⟩,⟨(R Z983 u91 91),(R u101 Z1894 101),(R u56 Z2869 56),(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1202 56),Z2214,Z3632⟩,⟨(R u14 Z465 14),(R u15 Z1556 15),Z2416,Z4008⟩,⟨(R u14 Z791 14),Z1755,(R u60 (R u56 Z2665 56) 60),Z4106⟩,⟨Z1034,(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122),Z1034⟩⟩,⟨⟨(R u65 Z130 65),Z1305,Z2329,Z3774⟩,⟨(R u27 Z528 27),Z1588,(R Z2482 u108 108),Z4032⟩,⟨Z883,Z1800,(R u101 (R u85 Z2736 85) 101),Z4126⟩,⟨(R u85 Z1069 85),(R u101 Z1988 101),(R (R Z3183 u58 58) u190 190),(R u85 Z1069 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1452 21),Z2356,Z3905⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1648,(R (R Z2567 u58 58) u178 178),Z4066⟩,⟨Z926,Z1845,(R u56 Z2811 56),Z4148⟩,⟨(R u85 Z1112 85),Z2042,(R Z3261 u125 125),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1189 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3489⟩,⟨Z400,Z1518,(R u15 Z2392 15),Z3995⟩,⟨(R u15 Z734 15),Z1728,Z2651,Z4088⟩,⟨Z992,(R u101 Z1901 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z992⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3645⟩,⟨(R u14 Z477 14),(R u27 Z1560 27),(R Z2432 u79 79),Z4017⟩,⟨(R u76 Z820 76),Z1770,Z2677,Z4112⟩,⟨(R Z1039 u92 92),Z1958,(R u57 Z3111 57),(R Z1039 u92 92)⟩⟩,⟨⟨Z151,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,Z3825⟩,⟨(R u27 Z532 27),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2486 u108 108),Z4037⟩,⟨Z898,Z1813,(R u56 Z2765 56),Z4132⟩,⟨(R u21 Z1077 21),Z2011,Z3211,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1475 85),Z2367,Z3909⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1655 u92 92),Z2607,Z4070⟩,⟨Z932,(R Z1865 u108 108),(R u56 Z2815 56),Z4158⟩,⟨(R u21 Z1133 21),Z2050,Z3300,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),(R Z2061 u120 120),Z3317⟩,⟨Z285,Z1504,(R Z2380 u78 78),Z3981⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z4077⟩,⟨(R u27 Z945 27),(R Z1870 u108 108),Z2850,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z44 1),Z1194,(R (R Z2165 u105 105) u108 108),Z3505⟩,⟨(R u1 Z414 1),Z1537,(R u15 Z2400 15),Z4000⟩,⟨Z777,Z1737,(R u60 (R u56 Z2658 56) 60),Z4099⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),(R u57 Z2926 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1232 u120 120),(R u37 Z2284 37),Z3668⟩,⟨(R u76 Z499 76),(R u27 Z1566 27),(R (R Z2457 u44 44) u176 176),Z4023⟩,⟨Z830,Z1782,(R (R Z2698 u120 120) u124 124),Z4117⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),Z3158,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3871⟩,⟨(R u76 Z593 76),Z1635,Z2547,Z4042⟩,⟨Z904,Z1822,Z2771,Z4139⟩,⟨(R u21 Z1085 21),Z2022,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R u57 Z2076 57),Z3322⟩,⟨(R (R Z352 u69 69) u79 79),Z1511,Z2385,Z3987⟩,⟨(R (R u14 Z693 14) u142 142),(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z4081⟩,⟨Z959,(R u101 Z1890 101),(R Z2856 u120 120),Z959⟩⟩,⟨⟨(R u65 Z65 65),Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3524⟩,⟨(R u65 Z443 65),(R Z1551 u78 78),Z2411,Z4004⟩,⟨(R u15 Z785 15),Z1752,(R u60 Z2662 60),Z4103⟩,⟨Z1022,(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122),Z1022⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3756⟩,⟨Z512,(R u27 (R u15 Z1572 15) 27),Z2463,Z4027⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,(R u37 (R u21 Z2716 21) 37),Z4123⟩,⟨(R u85 Z1065 85),(R u101 Z1985 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1065 85)⟩⟩,⟨⟨Z177,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u14 Z2347 14),Z3900⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1642,(R (R Z2562 u58 58) u178 178),Z4048⟩,⟨Z923,(R (R Z1842 u44 44) u164 164),(R Z2802 u120 120),Z4143⟩,⟨(R u85 Z1107 85),(R u56 Z2030 56),(R (R Z3258 u123 123) u125 125),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2124,Z3328⟩,⟨(R Z376 u136 136),Z1515,(R u15 Z2389 15),Z3992⟩,⟨(R u15 Z728 15),Z1724,Z2647,Z4085⟩,⟨(R Z988 u91 91),(R u101 Z1895 101),(R u56 Z2875 56),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),Z1203,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3635⟩,⟨(R u14 Z466 14),Z1557,Z2420,Z4013⟩,⟨(R u14 Z792 14),Z1759,(R u56 Z2666 56),Z4107⟩,⟨(R Z1036 u92 92),(R u101 Z1935 101),(R u122 (R u121 Z2981 121) 122),(R Z1036 u92 92)⟩⟩,⟨⟨Z139,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3816⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z1600 u79 79) u91 91),(R Z2483 u108 108),Z4033⟩,⟨Z894,Z1801,(R u101 (R u85 Z2742 85) 101),Z4127⟩,⟨(R u85 Z1073 85),(R u101 Z1995 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u21 Z1461 21),Z2358,Z3906⟩,⟨(R u15 (R u14 Z619 14) 15),Z1652,(R Z2590 u113 113),Z4067⟩,⟨Z927,Z1847,(R u56 Z2812 56),Z4149⟩,⟨Z1129,Z2044,(R (R Z3263 u123 123) u125 125),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1190,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3491⟩,⟨Z404,(R u14 Z1519 14),Z2394,Z3996⟩,⟨(R u15 Z737 15),Z1729,(R u60 (R u56 Z2652 56) 60),Z4090⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z995⟩⟩,⟨⟨(R u1 Z91 1),Z1222,(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨(R u14 Z478 14),(R u15 Z1561 15),Z2435,Z4019⟩,⟨(R u76 Z821 76),Z1771,Z2683,Z4113⟩,⟨(R Z1040 u92 92),(R u37 Z1959 37),(R u57 Z3112 57),(R Z1040 u92 92)⟩⟩,⟨⟨Z153,(R u122 Z1333 122),(R u14 Z2336 14),Z3854⟩,⟨(R u76 Z542 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z4038⟩,⟨Z899,Z1814,(R u56 Z2766 56),Z4133⟩,⟨(R u21 Z1078 21),Z2016,Z3231,(R u21 Z1078 21)⟩⟩,⟨⟨Z186,(R u85 Z1481 85),Z2369,Z3910⟩,⟨(R u14 Z678 14),Z1656,Z2610,Z4071⟩,⟨Z934,(R Z1866 u108 108),Z2823,Z4159⟩,⟨(R u21 Z1140 21),Z2052,Z3306,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454307012636) (lf 57349) (lf 57349)) (lf 94569275629730) (lf 128107668906121) (lf 1007723)) (node (node (lf 40133852274697) (lf 13423370312) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609442) (lf 62128917192783) (lf 811059)) (node (lf 5570207763) (lf 132503030800529) (lf 15101272279) (lf 3211553)) (node (lf 84122774184073) (lf 140200551833775) (lf 17114587351) (lf 3211615))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 1794253) (lf 1957999)) (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 892973) (lf 114912858284177) (lf 69827176546398)) (node (lf 10182728842672787832836) (lf 34638307581975) (lf 8255168603) (lf 3244331)) (node (lf 14698111123) (lf 42336097181701) (lf 141302345474265) (lf 3309935))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 14832771277) (lf 140203907735759)) (node (node (lf 918828891648401540) (lf 1925220) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 8855378520966094717072) (lf 3195139)) (node (lf 47832446984211) (lf 516155) (lf 123709890977949) (lf 3277119)) (node (lf 12819062927) (lf 56630687883271) (lf 55531914428452) (lf 9664495632))) (node (node (node (lf 13355901063) (lf 819252) (lf 13355901063) (lf 13355901063)) (lf 128105521160329) (lf 4058707078566841466894) (lf 62129789599792)) (node (lf 44533509529617) (lf 11216124826914795126800) (lf 52232641470535) (lf 3178773)) (node (lf 118209782145171) (lf 69823216672815) (lf 12913288357932669026382) (lf 3195211)) (node (lf 303139) (lf 1646665) (lf 127558852591782) (lf 10201366552)))) (node (node (node (node (lf 286727) (lf 139648446742556) (lf 286727) (lf 286727)) (lf 1368103) (lf 8560262138234951729288) (lf 7584194661)) (node (node (lf 79791760533807327459983364) (lf 15436636262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925293) (lf 44535388905489) (lf 1007707)) (node (lf 10134659219) (lf 3959857203) (lf 123709622509721) (lf 3326241)) (node (lf 972878684850667668) (lf 17248542897) (lf 53332690051153) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1335396) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 1925327) (lf 69826572574799)) (node (node (lf 110512261177481) (lf 14362173526) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 123709085556937) (lf 140754603065566)) (node (lf 10537312403) (lf 34088551759894) (lf 14967070875) (lf 3178801)) (node (lf 2214830101) (lf 1459221259950268420) (lf 1013431976714764496) (lf 3219847))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 26391030841352) (lf 13758931085) (lf 131407143362735)) (node (node (lf 1216014783430647814) (lf 15772467302) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452263) (lf 6107619411) (lf 3293443)) (node (lf 10256777044238822162438) (lf 12819325083) (lf 123709890863261) (lf 3178821)) (node (lf 104463940632718) (lf 118211393167559) (lf 61029808365639) (lf 131951059927056))) (node (node (node (lf 13745036271623) (lf 16107044916) (lf 13745036271623) (lf 13745036271623)) (lf 8560118005452542083208) (lf 14027448463) (lf 141303419314385)) (node (lf 2951695242168969052172) (lf 132503030849705) (lf 51682885648454) (lf 3326229)) (node (lf 118209782145159) (lf 1564859) (lf 15101321435) (lf 3342667)) (node (lf 1351843) (lf 44535120437257) (lf 132506789404841) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 1335348) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 745549) (lf 62129722466349)) (node (node (lf 110510650499207) (lf 17047249022) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 53331750363153) (lf 8255283293)) (node (lf 1220629) (lf 92484965266054652776169490) (lf 14564270233) (lf 3309861)) (node (lf 1269787) (lf 17181425848) (lf 53332622934096) (lf 3342691))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 1679437) (lf 69826438291503)) (node (node (lf 1155085) (lf 15033204832) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 123709085556881) (lf 140203706269886)) (node (lf 10537312389) (lf 101167352037526) (lf 53332555816989) (lf 3309873)) (node (lf 121506572230797) (lf 918844288368394372) (lf 1153045214430691536) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 5436465223) (lf 1974385)) (node (node (lf 11745239183) (lf 16108052592) (lf 11745239183) (lf 11745239183)) (lf 26941189333009) (lf 14832836805) (lf 3178761)) (node (lf 10268893319) (lf 483357) (lf 53332690034775) (lf 3293509)) (node (lf 122058542596238) (lf 118210990497927) (lf 60480052543558) (lf 10939990040))) (node (node (node (lf 40134925950983) (lf 117659958689846) (lf 40134925950983) (lf 40134925950983)) (lf 368675) (lf 16040845519) (lf 8892402629997261095088)) (node (lf 792713258540826760) (lf 11879686313) (lf 122610110881943) (lf 3277079)) (node (lf 13745439023113) (lf 17114325175) (lf 140202833862863) (lf 3293521)) (node (lf 55528357437477) (lf 43985364631560) (lf 131957033582760) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 876635) (lf 110016382146554406048989228)) (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 401453) (lf 101553901283135817486237712) (lf 8188166236)) (node (lf 15944596496389) (lf 1499191) (lf 6376104027) (lf 3309863)) (node (lf 12550643867) (lf 1614019) (lf 53332488618016) (lf 3342701))) (node (node (node (lf 10000375941) (lf 16107462768) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 6241755205) (lf 110621361578709332567638062)) (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 132505178546321) (lf 17248952545)) (node (lf 47830433718291) (lf 101717107875993) (lf 6510321693) (lf 3326269)) (node (lf 120956816408724) (lf 56630687899719) (lf 55531981545509) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 1597492) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 7449731143) (lf 62129722499121)) (node (lf 13892968591) (lf 62125695672361) (lf 1810629) (lf 3326217)) (node (lf 118207768879239) (lf 368669) (lf 69825498701903) (lf 3227975)) (node (lf 53328528744465) (lf 127008023044231) (lf 131407143297191) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 12214689846) (lf 22541666164741) (lf 22541666164741)) (lf 483375) (lf 1712209) (lf 1007715)) (node (lf 936845489248239752) (lf 16174686381) (lf 122060287959190) (lf 3244315)) (node (lf 17593863946260) (lf 12819325111) (lf 14967070935) (lf 3178845)) (node (lf 55528894341157) (lf 128107668906183) (lf 1925227) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 10469859356) (lf 155653) (lf 155653)) (lf 774711505958748292) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 53331750412305) (lf 679987)) (node (lf 3422740499) (lf 16174686353) (lf 14564384969) (lf 3244321)) (node (lf 119307280507017) (lf 17114325175) (lf 17114587343) (lf 3244383))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1925325) (lf 69826572574823)) (node (node (lf 110512261111941) (lf 123159664394326) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 132506252353743) (lf 69827176546366)) (node (lf 10182836931262867980292) (lf 34088551858214) (lf 4501428942933745877018) (lf 3260715)) (node (lf 981886983818403986) (lf 55530236715013) (lf 141302345474257) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 216195324652584968) (lf 15906513101) (lf 132507191861423)) (node (node (lf 918828892453707908) (lf 16107044964) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 8855446076609906966672) (lf 3227907)) (node (lf 47832446984199) (lf 483379) (lf 14832853149) (lf 3309887)) (node (lf 14966546575) (lf 12027664488512367419398) (lf 486444291670442020) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 15435874356) (lf 13356032135) (lf 13356032135)) (lf 6789194545579406164104) (lf 14027448519) (lf 62129655382064)) (node (lf 1771031555610981269512) (lf 11216124826914660876304) (lf 52232641470487) (lf 3227925)) (node (lf 12282159239) (lf 1432179320012849198) (lf 12913288357382577635406) (lf 3244363)) (node (lf 319523) (lf 44535120453701) (lf 1071984270166769830) (lf 126454038577176)))) (node (node (node (node (lf 286739) (lf 11274616867) (lf 286739) (lf 286739)) (lf 30239724216359) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 79791760605864921497911300) (lf 1597547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433763) (lf 62128917192781) (lf 1007675)) (node (lf 10403094675) (lf 3557187603) (lf 119311441666201) (lf 3178789)) (node (lf 7969822186296669536392) (lf 17248493745) (lf 53332690051105) (lf 3162467))) (node (node (node (lf 2483200005) (lf 15435874339) (lf 2483200005) (lf 2483200005)) (lf 100617059360903) (lf 1794243) (lf 69826572574767)) (node (node (lf 110512261243017) (lf 15772336214) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693858444) (lf 132505178579145) (lf 140754603065534)) (node (lf 86321931657349) (lf 855785096552431766) (lf 122060556427418) (lf 3211569)) (node (lf 6241394717) (lf 13758963909) (lf 1153045214564942040) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 11275108392) (lf 4764803079) (lf 4764803079)) (lf 26391030824968) (lf 14832738445) (lf 8855513644349823500462)) (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 16040452239) (lf 5839151123) (lf 3318163)) (node (lf 10268893331) (lf 12752216218) (lf 14832738461) (lf 3195205)) (node (lf 122056126677134) (lf 127007486189767) (lf 61029808365607) (lf 139647641436176))) (node (node (node (lf 40133315338247) (lf 17046683700) (lf 40133315338247) (lf 40133315338247)) (lf 8560118009301034123400) (lf 14966972615) (lf 141303419314353)) (node (lf 79724190736521) (lf 11879702673) (lf 51682885648406) (lf 3162391)) (node (lf 7896026202252887867526) (lf 17114325179) (lf 123710025162959) (lf 3178833)) (node (lf 1368227) (lf 43985364631620) (lf 128108608430249) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 12214255651) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 876621) (lf 7315693645)) (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 62127843385361) (lf 1007725)) (node (lf 15944596496403) (lf 3557187621) (lf 123709622395033) (lf 3211559)) (node (lf 1270046982634954770) (lf 17181425840) (lf 436900847076114464) (lf 3178861))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447522) (lf 5436448837) (lf 61029808201775)) (node (node (lf 9887797121271134789636) (lf 126458870415456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 132505178579089) (lf 141304358904033)) (node (lf 702645114753925252) (lf 104465886920854) (lf 6241869853) (lf 3309875)) (node (lf 121506572181645) (lf 1630279) (lf 6913040483) (lf 92368640737296))) (node (node (node (lf 9597689991) (lf 131952670539816) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 6376005711) (lf 62129856946257)) (node (node (lf 13892722831) (lf 17046683755) (lf 13892722831) (lf 13892722831)) (lf 62125695688745) (lf 1810649) (lf 3211529)) (node (lf 12282175639) (lf 3557138461) (lf 69825498701915) (lf 3342661)) (node (lf 18143888220177) (lf 127007083520135) (lf 60480052543526) (lf 92369177608216))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 14966972559) (lf 9445818464107209818288)) (node (lf 936828446616682632) (lf 97318390276241) (lf 119311441649815) (lf 3293463)) (node (lf 18143619768329) (lf 1564847) (lf 15101321423) (lf 3227987)) (node (lf 29139809902597) (lf 43985364615176) (lf 128108541313192) (lf 10469408796)))) (node (node (node (node (lf 1597587) (lf 13422362659) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1486246157188972620) (lf 132507057627309)) (node (node (lf 92918464454789) (lf 13422649416) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 101553901350691461298487312) (lf 2089087)) (node (lf 29139004497941) (lf 34638307680295) (lf 6241869907) (lf 3326247)) (node (lf 14698127515) (lf 1630403) (lf 123710025212121) (lf 3211631))) (node (node (node (lf 11074117765) (lf 17046683683) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 4228243471) (lf 132506252353681) (lf 141304291786976)) (node (lf 30238247673863) (lf 12416524441) (lf 6241755165) (lf 3162431)) (node (lf 120956816408716) (lf 47833655336967) (lf 59930162274341) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 13422362676) (lf 11208351879) (lf 11208351879)) (lf 101716168319113) (lf 5302181903) (lf 62129789829200)) (node (lf 927837190414786694) (lf 62125695672337) (lf 1810581) (lf 3244301)) (node (lf 118209782161559) (lf 1423169371576303644) (lf 69825364451415) (lf 3293511)) (node (lf 1297054836503805968) (lf 7896134315035445444742) (lf 130857454854342) (lf 109961363914776))) (node (node (node (lf 40133852209157) (lf 15772074038) (lf 40133852209157) (lf 40133852209157)) (lf 876591) (lf 53331750412361) (lf 1007699)) (node (lf 1204243) (lf 132503030833297) (lf 118761685827734) (lf 3277083)) (node (lf 13745371906056) (lf 140200551866551) (lf 17114587355) (lf 3244381)) (node (lf 55528894275589) (lf 128106595147913) (lf 893035) (lf 117658213859356))))) (node (node (node (node (node (lf 286725) (lf 15771861020) (lf 286725) (lf 286725)) (lf 92370051022980) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 1417379) (lf 53331750395977) (lf 67076786634802)) (node (lf 5570224147) (lf 8855234388183685070992) (lf 14564384921) (lf 3277089)) (node (lf 828746454143238280) (lf 12819308721) (lf 9371954918371161194702) (lf 3277151))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 1695939) (lf 62129856897103)) (node (node (lf 92919001391241) (lf 14362116182) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 123709085573265) (lf 69827176415294)) (node (lf 86321931657363) (lf 34088551858198) (lf 14967087323) (lf 3309867)) (node (lf 1286173) (lf 1459208065542299652) (lf 141302345441489) (lf 3252619))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 26391030841380) (lf 14027432077) (lf 140203773452495)) (node (node (lf 1171471) (lf 17046683748) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 8855446076609906933904) (lf 3252619)) (node (lf 10256632912558071889926) (lf 483355) (lf 15101305037) (lf 3326271)) (node (lf 14966841499) (lf 12027736546106405347334) (lf 59380406452260) (lf 9664552976))) (node (node (node (lf 7305658333200028598407) (lf 876596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123428) (lf 14966989007) (lf 141303419363537)) (node (lf 2951623176328392572936) (lf 11879702697) (lf 47834326425623) (lf 3277077)) (node (lf 14429642887) (lf 1432213954964701230) (lf 123710025195735) (lf 3260747)) (node (lf 417827) (lf 40136939708425) (lf 130857387475110) (lf 10201423896)))) (node (node (node (node (lf 1161947396767268868) (lf 11275624488) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 56628003282983) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 53331750395921) (lf 8523833435)) (node (lf 10403111059) (lf 3959873587) (lf 15101272265) (lf 3195173)) (node (lf 972878684850667656) (lf 12752191664) (lf 53332689952801) (lf 3228003))) (node (node (node (lf 4630683653) (lf 15436374118) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 1925339) (lf 62129856700463)) (node (node (lf 6198790635083801870468) (lf 131955757547606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 114912724066449) (lf 140754602934462)) (node (lf 10537345173) (lf 104465954168998) (lf 1810525) (lf 3244337)) (node (lf 6241361941) (lf 13490495621) (lf 1153045214564942032) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 8707854109071898083468) (lf 9372026984762365821102)) (node (node (lf 96216999387271) (lf 139653412798566) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 6107586579) (lf 3326211)) (node (lf 100615582834835) (lf 3959857181) (lf 1008927827197264028) (lf 3227973)) (node (lf 122058542629014) (lf 113812943986823) (lf 56631493189671) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 13087719478) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 16040714439) (lf 9445818464107210014928)) (node (lf 97316511015053) (lf 16174686383) (lf 47834259308566) (lf 3211543)) (node (lf 1253401) (lf 12819292335) (lf 140202833862871) (lf 3211601)) (node (lf 1351717) (lf 360328107062231048) (lf 132506789159081) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 745551) (lf 7315693613)) (node (node (lf 110511187370119) (lf 123158724870216) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 62128917192721) (lf 1007709)) (node (lf 29138736029715) (lf 3557072917) (lf 1008925627905540248) (lf 3227943)) (node (lf 1270064576834273307) (lf 140750240546992) (lf 53332622934048) (lf 3244397))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 6241787981) (lf 110621361578709332567834702)) (node (node (lf 86321394720901) (lf 15033262176) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 132506252353737) (lf 17249067249)) (node (lf 1237015) (lf 12416639145) (lf 6510321741) (lf 3178813)) (node (lf 86321998758028) (lf 47834058006599) (lf 13060772241828668530722) (lf 9664102416))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 101716168335497) (lf 7449747535) (lf 62129856946225)) (node (node (lf 11745222791) (lf 17047576702) (lf 11745222791) (lf 11745222791)) (lf 62125695688721) (lf 14832836757) (lf 3227913)) (node (lf 14429659287) (lf 434221) (lf 53332690001999) (lf 3162439)) (node (lf 53328528777241) (lf 127008023109831) (lf 56631426072614) (lf 10200973336))) (node (node (node (lf 22541129293829) (lf 12214632502) (lf 22541129293829) (lf 22541129293829)) (lf 876589) (lf 16040714383) (lf 9445818464106941382832)) (node (lf 936845489248256140) (lf 132503030833321) (lf 122060287959238) (lf 3326231)) (node (lf 18143619751945) (lf 17114325167) (lf 17114603743) (lf 3277139)) (node (lf 55528894308389) (lf 114912455614661) (lf 1080992019110232232) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 13423108168) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 1695949) (lf 131957302050988)) (node (node (lf 110510650499205) (lf 15772221512) (lf 110510650499205) (lf 110510650499205)) (lf 368677) (lf 123709085573321) (lf 69827243532351)) (node (lf 29138736029701) (lf 34638307680279) (lf 8255152219) (lf 3162411)) (node (lf 120407060603027) (lf 1613893) (lf 123710025179345) (lf 3244399))) (node (node (node (lf 13221601413) (lf 17046986878) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 7315628109) (lf 140203907735783)) (node (node (lf 112710479093893) (lf 15435874404) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 8855446076609906966728) (lf 3162371)) (node (lf 47830433718279) (lf 101717040758936) (lf 12839366271999406604316) (lf 3211583)) (node (lf 120956816359564) (lf 56629748359175) (lf 59380406698052) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 14362001460) (lf 13355835527) (lf 13355835527)) (lf 128104447385737) (lf 7449862223) (lf 62129789829168)) (node (lf 1187857) (lf 62125695639569) (lf 120960776175764) (lf 3244303)) (node (lf 12282159251) (lf 1564735) (lf 69825364418639) (lf 3342663)) (node (lf 1297089471455658000) (lf 8486430125394151096454) (lf 130857454854310) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 131953610063926) (lf 40134925950981) (lf 40134925950981)) (lf 483363) (lf 62127843434569) (lf 1007667)) (node (lf 1543675923) (lf 11879653521) (lf 999917878962077846) (lf 3293467)) (node (lf 17593863946248) (lf 17114325179) (lf 140202699579599) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 114912455598217) (lf 909419) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 94569074278532) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 79790579942186610048679940) (lf 1597540) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532077) (lf 62127843418185) (lf 1040507)) (node (lf 3025491222364862709779) (lf 3691421747) (lf 123709622509769) (lf 3293473)) (node (lf 972861642219094152) (lf 17248542905) (lf 1843297) (lf 3293535))) (node (node (node (lf 1409392645) (lf 819235) (lf 1409392645) (lf 1409392645)) (lf 127005875314855) (lf 1794255) (lf 62129856897071)) (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 132505178595473) (lf 141304358887647)) (node (lf 10268876947) (lf 30239925518358) (lf 14832853147) (lf 3326251)) (node (lf 2214830107) (lf 11953940561512800755716) (lf 9445746397716005191888) (lf 3187075))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 22542538801160) (lf 14832738501) (lf 140203773452463)) (node (node (lf 1216014781417381894) (lf 15435915366) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11745419407) (lf 8855446076609772716176) (lf 3260675)) (node (lf 10256777027746147745798) (lf 1007675) (lf 15101304989) (lf 3350935)) (node (lf 14966513807) (lf 12027736550504854511622) (lf 1892455) (lf 15771762704))) (node (node (node (lf 1122313) (lf 1925172) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 16040730831) (lf 132507191877809)) (node (lf 2951695233922430500872) (lf 97318524493969) (lf 52232641372183) (lf 3293461)) (node (lf 14429905047) (lf 12819325111) (lf 140202833862875) (lf 3293515)) (node (lf 811043) (lf 44535120453641) (lf 132506789404873) (lf 15771828248)))) (node (node (node (node (lf 1106053) (lf 426019) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 647245) (lf 7584194605)) (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (lf 1532067) (lf 62128917192777) (lf 8523833403)) (node (lf 84672462880915) (lf 3691405331) (lf 15101272217) (lf 3227941)) (node (lf 972878684850651272) (lf 140750240546992) (lf 53332555735073) (lf 3309923))) (node (node (node (lf 4630814725) (lf 876579) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 7379454317793297612932) (lf 139652339056726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719399) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 10268876933) (lf 104465954168982) (lf 6510321755) (lf 3260721)) (node (lf 86322065875085) (lf 13758931077) (lf 1153045214564909264) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 16107044971) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1522266157846519826) (lf 3350935)) (node (lf 118207768879251) (lf 483381) (lf 1826911) (lf 3260741)) (node (lf 122058542629006) (lf 127008023060679) (lf 61029808136231) (lf 10200834072))) (node (node (node (lf 40133852209159) (lf 109963377180726) (lf 40133852209159) (lf 40133852209159)) (lf 385069) (lf 13893165199) (lf 9445818464107210014896)) (node (lf 114908697059465) (lf 132503030849681) (lf 51682885550102) (lf 3227927)) (node (lf 18143619768341) (lf 1564855) (lf 15101321431) (lf 3244369)) (node (lf 29140078370853) (lf 40136872591368) (lf 131957033582792) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 876623) (lf 7315497005)) (node (node (lf 110512261111943) (lf 13422592072) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 101553310987325458780586000) (lf 893021)) (node (lf 29139004465171) (lf 29140413874196) (lf 1794139) (lf 3260711)) (node (lf 10537361555) (lf 17181376688) (lf 53332622835744) (lf 3309933))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 95118293082253) (lf 15772418144) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 123709085524113) (lf 17249067233)) (node (lf 30238247673875) (lf 12416639129) (lf 53332555702301) (lf 3309885)) (node (lf 990878240020267148) (lf 56630151028807) (lf 59930162520133) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 12214255668) (lf 11208302727) (lf 11208302727)) (lf 128105521160359) (lf 6375989319) (lf 62129856716849)) (node (node (lf 13892706439) (lf 139654083887216) (lf 13892706439) (lf 13892706439)) (lf 26941055115281) (lf 14564237461) (lf 3293449)) (node (lf 100615582834823) (lf 434205) (lf 69825498701911) (lf 3211591)) (node (lf 53328528777233) (lf 118211393151111) (lf 60480052314150) (lf 100065759117336))) (node (node (node (lf 40133315338245) (lf 126456051843126) (lf 40133315338245) (lf 40133315338245)) (lf 385059) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (lf 936845489248256136) (lf 11879686289) (lf 999917878962077846) (lf 3195163)) (node (lf 144128933447761928) (lf 2089151) (lf 140202699612375) (lf 3342675)) (node (lf 55528088969221) (lf 128107132035271) (lf 131957033337000) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 1679555) (lf 130307833036972)) (node (node (lf 92919001325701) (lf 131954818023496) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 132505178595529) (lf 69826438225983)) (node (lf 29139004465157) (lf 30239992635415) (lf 6376087635) (lf 3195179)) (node (lf 12550627475) (lf 55530505183301) (lf 123709890961617) (lf 3285391))) (node (node (node (lf 11074183301) (lf 11274715176) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 14027432133) (lf 132507192058063)) (node (node (lf 112711552966797) (lf 876644) (lf 112711552966797) (lf 112711552966797)) (lf 4058562945784431820814) (lf 8265082710607389065360) (lf 3187075)) (node (lf 47832447000599) (lf 1531963) (lf 15101305051) (lf 3244351)) (node (lf 10403111055) (lf 56630687948871) (lf 59380406698020) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 15033172020) (lf 11208417415) (lf 11208417415)) (lf 128105521225897) (lf 7449731087) (lf 508967238280806448)) (node (lf 26940249612297) (lf 11215841098488869093392) (lf 1761367) (lf 3293455)) (node (lf 14429642899) (lf 69823216705591) (lf 12913153249393756520526) (lf 3162443)) (node (lf 1335331) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 139650191573046) (lf 22541666230281) (lf 22541666230281)) (lf 876603) (lf 44535523123217) (lf 811091)) (node (lf 3422724115) (lf 16174686377) (lf 122060220711062) (lf 3178785)) (node (lf 17593863929864) (lf 12819292335) (lf 14967038159) (lf 3342685)) (node (lf 95119098552453) (lf 128107668971721) (lf 876643) (lf 10469802012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a246cc3ff0979 0x155427448db8772 0x1a9246fc3bf11bb 0xaa40da48e18d0e) (w 0xdac1ba829291c7 0xdd633d86a486d7 0x16c2472c5eb080d 0x112406048e78d6e)) (q (w 0x23ae2be84f491d3 0x23b62ea8681064d 0xc8a477c3b909dd 0xa041b088f18416) (w 0x1b14385872103fa 0x3435e86c30d7e 0x23d631186a291e7 0x23de2b98569085d))) (q (q (w 0xc9247cc68309d5 0x55427c48fb860e 0x52c0a8801c91fb 0x15ac1e484f691ff) (w 0x1c5e3cf87169203 0xdce1b483730525 0x632481c5b30ba1 0x144442d49058676)) (q (w 0x24263d48760920f 0x16aa485c50f1091 0x243e2ba890d8d6e 0x244628785111129) (w 0x2174435858109f1 0x24561bb86ac9227 0x72248bc3830655 0xe0c19749198706)))) (q (q (q (w 0xcdc19d88409237 0x1f5c19a87d2923b 0xf3c27d491f923a 0x248e2b784f89243) (w 0x13a4492c67b0d41 0x13f61e884fc924f 0x144443749298b02 0x1bde3d486f69257)) (q (w 0xa4a496c6ed0289 0xadc191492f85e2 0xeac26e42b78576 0x24ce18383169263) (w 0x20fa365c6cb0de5 0x1e243b346f38676 0x24d6140841b0e4a 0x249a49bc2250661))) (q (q (w 0x7222dc45b08be 0xd74197445f87a2 0x24e61bb8394924f 0x1c9e14086cf0e4d) (w 0x170249dc37703a1 0x160447e493d8d02 0x1bbe3d286ee927f 0x1bd24a0c12d0fe5)) (q (w 0xf4427d46f58d9e 0x152c09484dc9287 0x87c19549458756 0x25261bd8292928f) (w 0x117a4a5c6090fc1 0x7ac134445f8736 0x1a34352494d83d2 0x254608581c8929f))))) (q (q (q (q (w 0x16ba392c7250501 0x149c2d549538aea 0x17ac114826a92ab 0x6760ce852a92af) (w 0x24ea4acc2ff0729 0x220c47f495b8aea 0x205247fc1551042 0x9aa4aec1eb0662)) (q (w 0x24c24afc5ed05fe 0x29c0c349618a96 0x2596053818c92c7 0x16124b3c12b031d) (w 0x7440e4846b0a52 0x106c484879a92d3 0x20c3d5496b8c6e 0x1c843d286c292db))) (q (q (w 0xbc123496f801a 0x25ce3d2876292e3 0xc8a4bac55709d1 0x7d42e04977860e) (w 0x1b3636786cc92f3 0x912367c10d02d5 0xd9c1c8497b83ea 0x25fe247859892fb)) (q (w 0x187c33a82a70cd9 0x4fc27742a78cda 0x260e09a817c9303 0x324c2c4950b2d) (w 0xe3a361c6c50d86 0x732362c2c50582 0x182444f49878332 0x1fc0be4989912e)))) (q (q (q (w 0x263604283ee9317 0x19c24c7c43b0d31 0x88c149499188f2 0x265624783f09327) (w 0x6640dd4997810a 0x25be4b782809333 0xfaa4cdc48f10a5 0x1c84140499d891e)) (q (w 0x267e34083228e43 0x2686422822710dd 0x106a4d1c6790b79 0x153c35847638ec6) (w 0x269e0cd852a934b 0x12543dd49a98af6 0x2043d949ab891e 0x1af400649ad810a))) (q (q (w 0x65c0e646bd8d7e 0x26be1b7838c8d7f 0x1aaa4d8c1d50b29 0x4d427749b386e2) (w 0x26de03f87bc936b 0x91a4dcc13b02f9 0x4440bc49bb83e6 0x26fe1838326937b)) (q (w 0x27062768683064d 0x1ac24e1c08502f9 0x4740bf49c58706 0x27260fa8246938f) (w 0x3d24e5c1970371 0xdbc0e849cd816e 0x274604289c8939f 0x274e423855710a9)))))) (q (q (q (q (q (w 0x4a44eac197021d 0x73c36781d093af 0x27661be86b08d9f 0x12f24edc1350309) (w 0x277607b80f1088a 0x72a4efc19b0371 0x182434c49e18216 0x106c484878093c7)) (q (w 0xb1c06d49098ac6 0x27960a9891a858f 0x16a24f3c39d09b9 0x54c19749e988c6) (w 0x27b634085be93d7 0x110c33749ef862e 0x21412449f18cea 0x27d633f85d093e7))) (q (q (w 0x124c1f849f789da 0x27ee06880f693f3 0x17c24fec6230d41 0x141c2028409096a) (w 0x2806323829293ff 0x13d2501c56b09e9 0x58427d4a058aca 0x21403f87ba940f)) (q (w 0x282e2ba86ac9413 0x1d2a506c5b30ba5 0x18c198474b8f52 0x18c449a4a0f80c2) (w 0x19fc2ea4a118c5e 0x285616282349427 0x285250bc0570319 0x13ec198832f141e)))) (q (q (q (w 0x25f41494a0f82b6 0x25f61cb82f905da 0x16c250ac6790ba1 0x153c2d74a198952) (w 0x287634386a09437 0x23de42c886711ed 0xe441cb82f906e5 0x28862b785ae943f)) (q (w 0x283c511c15b12b9 0x128c2b585ae941f 0xb040ab8234944b 0x289e196832f03d6) (w 0x1792514c0a112cd 0xcc0c44a2b8766 0x14b426e4a2d831a 0x28c601b84dc945f))) (q (q (w 0xe441cb82f706e5 0x28d606882cc9467 0x82451bc3b30bc1 0x28ee50984ec9473) (w 0xd2a51ec3670525 0xdc41964a3f8332 0x290e28084f89483 0x632522c1990371)) (q (w 0x291e02f80570a1e 0x292645683b9113d 0xfca525c0590bc1 0x1b340064a4d8926) (w 0x293e04183f28d9b 0x175a528c22f0661 0x3440e84a538772 0x295e06580f694ab))))) (q (q (q (q (w 0x19721c0c3811291 0x188435849498c46 0x296e249866294b3 0xee452ec5b30ba9) (w 0x1eac16e87e894bf 0x298e069847694c3 0x299602b805b01e1 0x299e44f82dd0f75)) (q (w 0x29a646182dd0f81 0xcaa511c3191445 0x1a1c3514a6b86de 0x29be1ae86ac94db) (w 0x1d32538c67d064a 0x1ab24b9c41b12e6 0x80a539c29306fa 0x23a253ac03b0552))) (q (q (w 0x16c16348e9807a 0x29d60f48a74858f 0x193a119c1eb0465 0xe6c1ef464f8c0a) (w 0x192e302864a87bf 0xf6a1eec39b07b9 0xe641d843db8736 0x240628389008763)) (q (w 0x8da118c1eb0461 0x7ac11a423783d6 0x1936302864c846b 0x187a30ec6030c39) (w 0x7a4101461f8c06 0x8160f482048407 0x802103c1e9040d 0x17ec30c420183d2)))) (q (q (q (w 0x8660f182188c33 0x86a10ec1e30439 0x794188421b83c6 0x18e62fe86388623) (w 0x18d231dc5fd0c75 0x17f431b46358bfa 0x16d62ff85b48c6f 0x24da0fec1e103f9)) (q (w 0x5944944a7782c6 0x255e04b89569253 0x284222dc55d08b5 0xc645074a118bfa) (w 0x29e643d8372941f 0x32479c1e111e5 0x1b0400646c98d92 0x36363800c8d83))) (q (q (w 0xa02363c71d0501 0x1c8c140471d8e3e 0xc4639983108503 0x106a38fc75f0835) (w 0x1d9420d47238ec2 0x1d7e3b3841a8e67 0x133a20dc7690835 0x1dd426747618ee6)) (q (w 0x133e3bb84ce8ecb 0x16d23b3c78d0b69 0x1e3c2da47698f22 0x16d63c585b48ee7) (w 0x1baa39dc7a70e75 0x1e9c3aa46eb8f4e 0x1b1e3d386c68eab 0x16d238fc7a70e3d))))))) (q (q (q (q (q (q (w 0x1ea438645b58f4e 0x1b063d486c08e1b 0x1c8a38ec7a90e39 0x1e9436a47238f52) (w 0x1b8e3d286e28dab 0x1c52387c7a50e1d 0x1e943a647158f4a 0x1d663d287588e9b)) (q (w 0x1d9a3b0c7a50ec1 0x1e7c3a747678f4a 0x1cbe3cf872e8e9f 0xa02006c79f0019) (w 0x1e7c39942818f3e 0x1b5e3c486d68e67 0x1b9a36fc7890dbd 0x1e2437e46e78f12))) (q (q (w 0x1c1e3c487068dfb 0x1d6a3a8c7890ea1 0x1e243b8475b8f12 0x1dd63c4877c8ee3) (w 0x1b223bbc7890f0d 0x1e243af46c98f12 0x1d163a387448ebf 0x1b6238dc7470e35)) (q (w 0x1d1c37446d98e8e 0x1ce63a387388dd3 0x72384c7470e11 0x109400e4747911a) (w 0xe661cc801c884b 0x723bec8170039 0xe6c00e47879116 0x107e20f801c8737)))) (q (q (q (w 0x72215c42b0039 0x221c00e47899086 0x1e36440801c8f17 0x723c7c8910039) (w 0x220c00e4791911e 0x1e96436801c8f3f 0x723d3c8890039 0x221400e47a98fb2)) (q (w 0x205e42c801c8fb3 0x723dcc7b90039 0x6c217401d8fee 0x1fde40c842e8037) (w 0x10ba009c013085d 0x20d43fb4017802e 0x1d1e41a8746885f 0x1e1a3bec1df0ef9))) (q (q (w 0xcd453b47879066 0x1da60f387688fef 0x16d23b9c1e70ee5 0x79c3b345b583ce) (w 0x1e2640687888ecf 0x1e323c5c8290f15 0x20f43c7478d903a 0x1e4641c87908f1f)) (q (w 0x1e923cfc8210f3d 0x20b43d347a5902a 0x1ea63e887a88f4f 0x205a3ecc8250fb1) (w 0x1ec43dc48179022 0x763f7801c8f63 0x27ba3dcc81514f1 0x7d42e2481983ea))))) (q (q (q (q (w 0x55c0a683989087 0x21b611385e090b3 0x22062b38571002d 0x220e13482a3040d) (w 0x221611485eb12ae 0x221e093812f0f11 0x102a444c60914b5 0x218a445c4b50bda)) (q (w 0x1b0a446c85b0772 0x13ac27784cb0776 0x21a43118862911f 0x55c0a688169123) (w 0x29de11385dc92af 0xb7453cc07f0495 0xbac17b8a3c94f7 0x1a6251ec3970722))) (q (q (w 0xfca53ec5bf0cf2 0x84c4b74a7f891e 0xbac1494a81841a 0x4dc3614a8385ee) (w 0x2a1e1ae838c950b 0x106a4a7c553129d 0x2832544c4810916 0x17f432e4a8b8422)) (q (w 0x7841224a8d8bf6 0x57c0874a8f83c6 0x52400686f09523 0x2a4e1e785e48de3) (w 0xc9254ac6290835 0x2a6609b8a97861e 0x106a54dc5b70d09 0x154c2ca4a9d88ba)))) (q (q (q (w 0xdbc1bb887e953f 0x2a8e34183249543 0x1b92552c0cb03a1 0x14c454f4aa7801a) (w 0x2aa61bb86ae953f 0x1742555c3c911d5 0x3e2556c5b30c46 0x19f41914aaf816a)) (q (w 0x2ace10783269563 0x235400980170f1d 0x2d404e80f8956b 0x2ae60488a56956f) (w 0x3e255dc3770725 0x2d404e80130942 0x32c05b80f0957b 0x2b062458598957f))) (q (q (w 0x2b0e2fd85fd0cb5 0x7840f385bf104d 0x2a1609d8a84958b 0x2b1e3fc83cf1001) (w 0x16f227ec16509f9 0x1cd41ad4ac98c12 0xd1e1a386c71597 0xe5c1c683710d75)) (q (w 0x2b3e0df81b4959b 0x1c7c5654ad181e2 0xd94140874095a7 0x18041a34ad58682) (w 0xf41d843478d32 0x180434c4ad78892 0x2b6e0b2894295b3 0x1ac256ec57f09ed)))))) (q (q (q (q (q (w 0xacc3514adf86ee 0x59c27d4ae18562 0x2b961d983f095c7 0xac41578ab115c1) (w 0x2b9e35a8aba9563 0x2ba617086c70e51 0x1daa575c02d0b89 0x2bbe24c8aed8e3e)) (q (w 0x1d4a578c3cf09e9 0x2bce01683a50d9a 0x59c57ac50309f1 0x2be62ff85be95ef) (w 0x2bee15882af0651 0x2b6257ec2b10645 0x7841234ad98bf6 0x268c34c4aff83c6))) (q (q (w 0x48a580c6130866 0x13c2ea4aa7954e 0xacc1578a0c9607 0x2c1e2d985be960b) (w 0x115c584c45d0ba1 0x2c0e0268b029617 0xe92586c02d0b81 0xf3c2f04b0f8866)) (q (w 0x18f433a4b118bce 0x2c562d985bc9627 0x2baa58bc085048d 0x11ec3b14aeb83ee) (w 0x2c6e39582e09633 0x2c7620a84110931 0x2c7e21c843d0b89 0x2c8630085fd0d41)))) (q (q (q (w 0x1aba591c43d0b79 0xf3c2ed4b258c7a 0x2ca62d98b02964f 0x101a595c5810d61) (w 0x2141f84b2d8972 0x165c22a86a0965f 0x17ec57c4b318ab2 0x2cce23d83f095f3)) (q (w 0xe6259ac0fd154d 0x12441f94b378082 0x2cee01582469673 0x4c00d80170f15) (w 0x7dc03c824a967b 0x2d062818920967f 0x178a5a1c58115ed 0xc0c52b45e38c7a))) (q (q (w 0x2d162a788e094af 0x13da59bc1e9166d 0x1ad43564b478a9e 0x4d41d98b469693) (w 0x2d2e3ce8636968f 0x2d225a6c5590d49 0x1a3c3514b4986ee 0x2d4635a8808969f)) (q (w 0x2d4e06984a701e9 0x129c31f83d508ed 0xe6a23bc57f01a6 0x1e5c30c4b558036) (w 0x1e8c31b4b578ebe 0x2d6e1b586aa96b3 0x179c5aec63d0bb9 0x4c00b879e96bf))))) (q (q (q (q (w 0x13ea5b0c8ab0036 0x2d961e88b6382d2 0x2d6a5b3c3b309fd 0xfba5adc6b505f2) (w 0x8441234b698746 0x2db6181839296d7 0x16cc54584590ba9 0x18f44f84b6f8422)) (q (w 0x1ad431e8b5b0bce 0x2bc62818af093e3 0x2dc609a83b309ed 0x2dce2f383cf0815) (w 0x2dd62ac85530ebd 0x2dde2ac85530ec5 0x2ad646a801b1569 0x198a5bcc63b0cb9))) (q (q (w 0x11b43584b7b8c12 0x2dfe23184bc96fb 0x16525c0c48d0b31 0xbb41494b838a72) (w 0x12442cb42ed85f2 0x2e1609a8b6685f3 0x2d561e483d116a9 0x234400d80170f21)) (q (w 0x2e2621985bc970f 0x13d25c5c6890d31 0x2e3e1e48b8d8afe 0x17842ed82c90461) (w 0x283411d865c9723 0x5943c74b938b7e 0x2e5e05c81bc972b 0x2e6617780d101e9)))) (q (q (q (w 0x2e4a5cdc0cb01e1 0x19325c9c5b30c46 0x20459c4b9d88ce 0x2e7e037817c9673) (w 0x16f2584c3b71611 0x165a5d0c39f0c26 0x1441e14b0b9616 0x2e963a887969747)) (q (w 0x2a145d3c217064d 0x2ea639287210d92 0x2eae22a84510ba1 0x1e6c31c4b0b9616) (w 0x3dc01880f4975b 0x2ebe2bb84f48063 0x2ec631e85e70bb5 0xbe25d9c46d07b9))) (q (q (w 0x4d419542f983b2 0x2ede24e85ae976b 0x188c32d4bb98ae6 0x2ef609381889777) (w 0xe422581b30185 0x30e07980f7054a 0x1e220d9c46b07bd 0x2d6a5dfc14b02a2)) (q (w 0x1641ee4b5b8c7a 0x14240aa89229783 0x292e02b8a4a8a13 0x165a5e1c15b09f1) (w 0x56c27d4bc5891e 0x2f2624a8662978f 0x13ec27c846b07b9 0x2f360a8818c9797)))))))) (q (q (q (q (q (q (q (w 0x18945e7c3b70ba1 0x62402a818e97a3 0x2f5623c840697a7 0xe9e35e8749074d) (w 0x8245ebca1311b5 0x23bc1ae81350656 0x1e225ecc3b911c2 0x192a5edc15d02c6)) (q (w 0x17c11a4bdd88e2 0x2f86247866297bf 0x1b325f1c6290d41 0x106c4478139027a) (w 0x116c2304be58ec6 0x118631483b508b7 0xe425f3c5b31591 0x2a0c1c64be986ee))) (q (q (w 0x2fb60408a4c97d7 0x19da5f7c4790cc1 0x2044fc4bf1896a 0x14bc2a8859493f3) (w 0x2fd625a85ae97e7 0x2fde0f181e50645 0x5e25fcc13f09d9 0x2ff60ea8bfb8236)) (q (w 0x169a5ffc3070d09 0x1372600c4b50a0e 0x16a2601c131075a 0x12ec2d64c058a1e) (w 0x30261e585da980f 0x18f43544c0b8c8a 0x24fe282893e981b 0x27a2607c4790b51)))) (q (q (q (w 0x15c435749e98ad6 0x24e2609c6411823 0xcec0c44c1585fe 0x3066055818a982f) (w 0x1aba60dc5750d5d 0x248a320c6410b06 0x12942d74c1d826a 0x13e423584fa983f)) (q (w 0x308e05281849843 0x16aa612c6210ba1 0x18427c4c278a8e 0x1a4c2de4c2989ea) (w 0x19c18082669857 0x30be0b284fe985b 0x5f2618c05f09f5 0x7644c24c338102))) (q (q (w 0x30d633e8324930b 0x164261bc3d709fd 0x15bc27e4c3988f2 0x255629489549877) (w 0x16b261ec4a90b51 0x15d42d64c3f8a8e 0x310e2b985ae9883 0x14aa622c5730b51)) (q (w 0x119c3574c478ace 0x2e407c4c4988ca 0x165a626c4b31897 0x153c61c4c4f8a9e) (w 0x13d25b9caf116e6 0x14440c74c3987ba 0x8241244c518156 0x62e097818a98a7))))) (q (q (q (q (w 0x63262ac4b50819 0xcca62bc157012a 0xae431c4c598706 0x3176113833098b7) (w 0x63262fc54f09f1 0x15b43544c618156 0x319638a821c98c7 0x1932633c8f9064d)) (q (w 0xb9449742c38586 0x11b402c83de925f 0x106a634c403081a 0x24d221ec43d0a32) (w 0x862635c35f06c2 0x31b62e885d50572 0x121c34c843907d5 0x12845314c6f8c1a))) (q (q (w 0xfc40b9859694c7 0x5c00d87a898e3 0x2782639c7e70026 0xd240d149e18212) (w 0x4fc47c83248693 0x23440098b8698eb 0xcdc0a9832a970f 0x2e1a63cc2c718ef)) (q (w 0x61a63dc54b0a86 0xd240e54c7d82a2 0x11543938b588693 0x1a94350836106be) (w 0xf5423984fe98ff 0xbcc1334c8181b6 0x7f2641c09b03fe 0x1b2438781431566)))) (q (q (q (w 0x192a642c7250e42 0x13b2325c2cb08ea 0x321e0a1832700a2 0x202a644c6090b7d) (w 0xecc2774c8b8486 0x78c1dc85d4991b 0x78c58b4c8f83ce 0x13241e14b1783c2)) (q (w 0x174c2ea862f0e3e 0x1d242f387551056 0x184c30483a5106e 0x1a144138ac50b82) (w 0x2400281e503c6 0x1a1c41781e703c2 0x5a449b4c9187c2 0x32563048a7c9927))) (q (q (w 0x325e2ab81d90b2d 0x20aa492c92509d5 0x78c1d983cf14ba 0x1fc0bf4c998816) (w 0x7940f183269937 0x5c00d877c993b 0x4fc64e4c9f8026 0x328e21d83ea9943)) (q (w 0x1884652c54f0d5d 0x1a1c2ab89fc994f 0x1a1c2ab86a09953 0x32b629c85989957) (w 0x13d2657c5811485 0x18245624cb18a0a 0x74c0bf4cb3904e 0x32de1f18590996b)))))) (q (q (q (q (q (w 0x203c09683570fd9 0x16fc30983a49973 0x79c0f080050b82 0x32f619d8c509977) (w 0x484372874f1975 0x140f28357062e 0x5b440781e10016 0xdc44ac474f904e)) (q (w 0x177423683da92b3 0xbfc2f4826a997f 0xb3c17f8c8a9983 0xe441c6869b0d76) (w 0x19c5fb835d06ca 0x4d40c481850a1e 0x9dc0f081e3193a 0x194435d4c8b84fa))) (q (q (w 0x61c17083930a1e 0x19c04182cf0d36 0x2bfc547835d06ca 0x202c64e813517ee) (w 0x9dc1388c8b0676 0x91c405427d84fa 0x78c0c28c5d00ce 0x323c415815303c2)) (q (w 0x1cbc13e8813066e 0x48437086e50e76 0x32e43a7831706ae 0x784005800502da) (w 0x196a002c1e5101e 0x182441b427d8c42 0x209a170c827158a 0x16523a7c74b1976)))) (q (q (q (w 0x150c64f4c8b83b2 0x13ba64ec8310a96 0x16542288c9f82de 0x143441185550b22) (w 0x1c7c2278c9d09ba 0x32ec34b839d0e92 0x209c56285c10c26 0x79c34284c9105e)) (q (w 0xc5c08d87ed0222 0x206c40781e103ca 0x21b265cc0050f9e 0x9ac525886d997e) (w 0xf84659883705fe 0x17a41704a4b844e 0x20dc31f85dc997f 0x32fc5254cc39966))) (q (q (w 0x2c5c647880b1056 0x143e784df1972 0x32cc3a78b1a9497 0x2a3c58b827704e2) (w 0x7840f1824700fe 0x1f3c52583351016 0x32844094271800a 0x1600287cf04e2)) (q (w 0x2b12138cc9d13cd 0xf12002c0050d26 0x79418b42778eae 0x279a3a7c80f03c2) (w 0xcec1c849e78222 0x2c6e23285b09497 0x323e25a850d0b61 0x2cc4228867b12e9))))) (q (q (q (q (w 0x32863a68b76993b 0x32ce19d809f031d 0x4d40ad83271025 0x1440f81e503c6) (w 0xd7416783929973 0x331e2858920998b 0x2b5e0de8ad709b9 0xd7419a8bf71025)) (q (w 0x332617f8393072e 0x1440f8c99104d 0x1ebc64884b90a06 0x2c5c033807f1036) (w 0x1ebe002881f15fe 0x1ebe3d78cc91015 0x20c40ef833712f9 0x2fdc6628a8e83bf))) (q (q (w 0x332440581df1026 0x20aa0efc7af0f9e 0x1aac310863d0ba6 0x77c41d81e703c6) (w 0xb840ef883b06ee 0x154c3b08b7683bf 0x2e002882f0016 0x1a842c886211321)) (q (w 0x2e8430386970016 0x208c65f8827158a 0x1440f850105fe 0x79c0f286870d0a) (w 0x1ebe41d8b171016 0x17040058697196d 0x79c0f08ba1160e 0x20ac2ea8827105f)))) (q (q (q (w 0x1a1c34287af1063 0x208c0f281e703c6 0x20ec002881f0a02 0x1ebe17081df0d6a) (w 0x207c3d785050f9d 0x140c40d47af800a 0x1ebe002881f0f5e 0x11641e187550e91)) (q (w 0x78c5068a5d1976 0x1df2004c0050012 0x89c0b0895f0146 0x209c004882b1682) (w 0xcd43d7881b16ca 0x17023aac005103e 0x79c0f08cc304e2 0x20c411388270f5e))) (q (q (w 0x1fb408886850eaa 0x1ae441183570e9e 0x77c0f381e503c6 0x9c61708687101e) (w 0x1d3e407811b0e9d 0x209c342882f0ba9 0x17b42f4881b1056 0x7940f185870d76)) (q (w 0x1a1c34d81df03ce 0x77c35c82e08eab 0x9c43aa88230efb 0x78c60e832684e3) (w 0x1440f87af03ca 0x1ae434d81df0d76 0x1d56138881303be 0x9c440981e11265))))))) (q (q (q (q (q (q (w 0x24415482f901e 0x207c1f08b41104e 0x12140054831800a 0x2b5c29685950b32) (w 0x1a1c34288311036 0x1f3c3a7816f0fda 0x78c1938135182e 0x204c3d781e703ca)) (q (w 0x4443aa882304e2 0x1ad4170400b905e 0x2e005883b03be 0x2c5c3e78cb9030d) (w 0x44457f80670f5e 0x794005880b062e 0x20da0efc1e1101e 0x182434b882b16e6))) (q (q (w 0x206c4138ac50012 0x207c57f806703be 0x2c40587af000a 0x30ea002c77d1046) (w 0xc0c57340098a0e 0x77e2fd843c8017 0x11820f0c00f1109 0x140c5b941e38aba)) (q (w 0x131c20e84c483cb 0x78604b81e083cf 0x2c02138c42313e1 0x11f40f142e1886a) (w 0x10f60fa893283c7 0x2ba2230c5b312f1 0x1316002834f06aa 0x131e504896d0fb5)))) (q (q (q (w 0xd0407e8b0312dd 0xc9c12283170562 0x14108830712ee 0x1d3c14c82448e9f) (w 0x8418b474f8422 0x91c3a7c3070e9e 0x7d42d982110eab 0x1ebe54585fd0efb)) (q (w 0x1d8c3e7c74d0749 0x2a2c2fe874e8fdb 0x1d3e2d98211048e 0xc5a405c7690d09) (w 0x1b4123480f83f6 0x141d348138426 0x206e3598c06874f 0xfc23cbc7710f2d))) (q (q (w 0x12dc2d8481f88f2 0x132c09c84ec9047 0x2ea2415c3b9104f 0xc9c19282150682) (w 0x1b3454a482f800a 0x19ec26484cb0d42 0x267c2e94831800a 0x174241bc2b30562)) (q (w 0x22162d9883b8772 0x2cf24b6c13f02f5 0x14342d3496f9182 0x12410c4979896a) (w 0x5f407e8af29323 0x13aa4cfc00502fe 0x154426489f18272 0xe943a4871f0d7a))))) (q (q (q (q (w 0x151c2d84a09800a 0x2a3e35c84b50a1a 0x2a5639187810ac1 0x16f2562c3b909d9) (w 0x2bfe33f839f0c16 0x2c060a0830f064d 0x126a58bc2b90c75 0x319a59ec2d905ae)) (q (w 0x143c0c74b73827e 0x12440eb859897ef 0x5440c24c3b8a72 0x17943028a009923) (w 0x227454187ba9403 0x227a64cc48f092a 0x1ec265bc4950922 0x1f1c00b80130036))) (q (q (w 0x2c6e58d85aa9973 0x32ee25785490b59 0x32fe1b783350655 0x330e28d851f0b21) (w 0x332615782b90cc1 0x282a5f1c67b17c5 0x89c5204a0b86ee 0x147c3b24ccb866a)) (q (w 0x17c03184f68a3f 0x15bc0af84f8999b 0x198c14c8934999f 0x1824247852f0a6a) (w 0xf3c5024cd1800a 0x1a342ad86a099a7 0x30d661a86a299ab 0x24d266bc75d0789)))) (q (q (q (w 0x3366002855b0aba 0x336e2cb84350b29 0x2a02508c0051421 0x1435e4a81800a) (w 0x36002800c8d7b 0x1b32360c0050d81 0x1436146cd800a 0x1b2600286c88d87)) (q (w 0x1c9a392c0050e49 0x143904727800a 0x1b1e00286c68e43 0xa0238ec0050e39) (w 0x144474281800a 0xd1e0028346911f 0x24d2378c0050de1 0x145744935800a))) (q (q (w 0x2bce0028af295d3 0x2cd2553c005154d 0x1456a4b35800a 0x2a160028a8495ab) (w 0x2f925d4c0051751 0x1463f4be5800a 0x31ae0028c6a98ff 0x24d2002c0051909)) (q (w 0x4a43c44c8588f6 0x1b2438c821a99bb 0x3386364872499bf 0x81a671c6c30f39) (w 0x1af43684ce58506 0x862674c08b19cf 0x198210cc7210e2a 0x5c3ec4ceb891e)))))) (q (q (q (q (q (w 0x33b645b801b0026 0xfaa677c6cd0835 0x174a678c47b076a 0x25da679c3270d02) (w 0x13e267ac21506c2 0x7d418b4cf782c2 0x264e0f5899299f3 0x33ee38f87790a79)) (q (w 0x18a435084530cb5 0x33fe18a85c499fb 0x34062ae83b509d1 0x1d8a496c6c11259) (w 0x1372681c5550aa2 0x34161d6812f0a22 0xeb426e80330809 0xc1c09f83249a0f))) (q (q (w 0x342e11385e49a13 0x180c30284b50cd9 0x343e1a789349a1b 0x2382688c37111a9) (w 0xddc46a8d138aae 0xc0c4684d1586ba 0x12442478d178f8e 0x13e444e854f0b22)) (q (w 0xc1c19281351682 0x4c409487469a33 0x17945a083d915ae 0x25dc1928209026a) (w 0x34642968539100a 0x2d841b7887b060e 0x33b41ae86051a2a 0x346621684230852)))) (q (q (q (w 0x21ec1838c1d0649 0x201260ec36f06ba 0x1641ed4d1b86ae 0x6342ee85e507f6) (w 0xc9410487e7026a 0x21ec18389771a12 0x181460e88ab06de 0xe1468c835d0852)) (q (w 0x30760fa88c087f7 0x177468cc209048a 0x1b1c3a44d1d8c0a 0x19740128b0f0572) (w 0x25ec12585c50cc6 0x7d43048355069e 0x179c4b788d1161f 0x10a421188511a3a))) (q (q (w 0x34761f085f9085a 0x345468fc50d116d 0x34742f58b271156 0x34761fd8605059e) (w 0x296c690c6091181 0x10a417e8cb9059e 0x347444e8423085a 0x33b2691c2ff11a2)) (q (w 0x141428788ab1a2a 0x345621684290846 0x31cc0428c1d0495 0x10b421484231a2a) (w 0x349e0fa824a9a4b 0x22746918d2510a1 0x219c16783fb1a3a 0x3476129823087f7))))) (q (q (q (q (w 0x348e3b187590789 0x24ca617c3d9185d 0x2f4c692c111183a 0x34a41b7887a9a53) (w 0x34ae47d887a9a53 0x24c0c6813502ae 0xe141ae8d2910a2 0x49468d4d2990ce)) (q (w 0xc1c19281350312 0x21ec0a68bbc9a5b 0x219c1c2835d1a5a 0x63a5decd290e8e) (w 0x34aa694c18d0212 0x2ef4516813506de 0xe16433838506ba 0xe125dec21112ed))) (q (q (w 0x1fc68b43859a2a 0x84453682490c46 0xdbc1bb887b11aa 0xe14639835d059e) (w 0x23242118429085a 0x23d21c2c85107f6 0xbfc1c24d158d0e 0x23241ae8d1511a2)) (q (w 0xe161bb88d507f6 0x824108832d10f5 0x6340ac874687f7 0x2bb424b4d2b9a52) (w 0x34be30789349a5b 0x1aaa698c1270e8d 0x2dca699c605070a 0x7d44334d358422)))) (q (q (q (w 0x23443048b071a6f 0x21444608d330d6a 0x63c0978d2a9a67 0x34e610882489a57) (w 0x91269dc11515e5 0xb3c43381f507f6 0xfee4608851070a 0x2f5269ecd370495)) (q (w 0x188c55686610766 0x227418188d10be2 0x19c03f80850f8e 0x7d4230839d0496) (w 0x21442e382cf10ce 0x2f564608d3311aa 0x21ec433821112f5 0xfec5ea87e7066e))) (q (q (w 0xfee42888c1059e 0x2f561968bdf065d 0x2fda5efc69f0651 0x34fe0508d33825e) (w 0x22dc6a0c6b71835 0x18143048663092a 0x10a417e8cb9059e 0xbfc4688423085a)) (q (w 0x2caa6a1c38507f6 0x350c4604d458c0a 0x351e0ec85989a87 0x25226a4c3b907d5) (w 0x23446a188d51a42 0xfee16783fb05fe 0x16ba6a1c2090659 0x153c192869f17de))))))))) (q (q (q (q (q (q (q (q (w 0x4fc5fc84ef0d06 0xbf406d86ce97df 0xe14214828d0462 0x16c02f81d08d9f) (w 0x319c2a786cf1a97 0x2fbc1d985df0412 0x22ac167887b027e 0x232435588d5164e)) (q (w 0x2344302838507f6 0x10a42168c731a1a 0x2b244b746cf8846 0x19fc033840d073a) (w 0x16bc2a784e90492 0xecc4288305096e 0x17742ed8209044e 0xb3c68688d10d9e))) (q (q (w 0x2c9c455828d0512 0x10b41fd88c90c0a 0x25ba182c4230852 0x2144367c86712f6) (w 0x177410482271a1b 0x10b42148423059e 0x35361fd88c90c0a 0x8246a7c3b30bbd)) (q (w 0x21ec09f8c6709de 0xc1467685571a9a 0x10b46398b271156 0x1aac46a84230852) (w 0x18141c283fb1192 0x354630285da860b 0x214404082fd0f8d 0x176a6a9cb2f07e2)))) (q (q (q (w 0x23226aacd530766 0x355e30283fb0bb6 0x21444f982090bb9 0x124c3e382fd1ab3) (w 0x354c23c866d11a2 0xfec4648603059e 0x356e1d9889d0c0a 0x82411389f310a1)) (q (w 0x356c6ab4d5d8bba 0x10a42168c73060a 0x18146ae43058846 0x13bc2ab8d1e9aaf) (w 0x353443d4d1f827e 0x356c59388ab1a3e 0xe1435588d50766 0x176c1fd88c90c0a))) (q (q (w 0x18141fd88c9060a 0x108c214842d18e6 0x8c42a78d4a860b 0xa34104825318ce) (w 0x179443d813f070a 0x347e30283fb1192 0x34326a5c97b10cd 0xb3c686c20904a6)) (q (w 0x353621684290846 0x179266bc6cd19ad 0x18141fd88c91a9a 0x124468b4d5b860a) (w 0x227414888351932 0x132c0e98aa69933 0x4fc5fc896d02fa 0x83c0fa85011156))))) (q (q (q (q (w 0x20459f82490496 0xbfc65c885112de 0x10a421182cf0606 0xbf42fb4d17885a) (w 0x357646884930f8e 0x354c64c88b71a2e 0x356c1d983f9113a 0x10b4639830510f6)) (q (w 0x354a68bc4230852 0x31cc182889d1aba 0x356e2118429085a 0x14b46aec6870d31) (w 0x25bc0408d3c9abf 0xc0c17f8cb910a2 0x31cc167889d1ab6 0x356e2118429085a))) (q (q (w 0x179c4558bef11a1 0xb3c1d98d5b079e 0x108c214842d18e6 0xfec46486ab11aa) (w 0x21ec1828605070a 0x18345ac4bef9a2e 0x333468e4d5b8e4e 0x347c5b0856f0bca)) (q (w 0xfec464828d17de 0x10b463983050c0a 0x2fbe68b84230852 0xf3c44e8c991aa5) (w 0x232430285e50766 0x28ac2774ccd87f6 0x3334455813f0aae 0x21ec5f78ced1a9a)))) (q (q (q (w 0xfec46486ab11aa 0x10b46398605070a 0x2fbe18284230852 0x345e19983b31369) (w 0x8246a54d1d8bca 0x17ac428896f1a3a 0x10b42148423059e 0x232435588d50aae)) (q (w 0x3476302838507f6 0x1794428820913e5 0x354c3e383b305fa 0x347444e8c9905f2) (w 0x1aac46a82cf0aae 0x18141c283fb1192 0x2d846868ccc9933 0x10a421182cf1932))) (q (q (w 0x182c6af4c99885a 0x13bc274813d1062 0x16bc2d88b3f0a9e 0xfe41fb88ab12de) (w 0x10b42148423079e 0x23442fb83b30bf2 0x179464c88b7059e 0x232435588d51a9a)) (q (w 0x2144302838507f6 0x25bc2638d3c87f3 0x21441fc83030bce 0x31cc1fd88c9059e) (w 0xc142118429085a 0x124c6a943f997de 0x32e44688831913a 0xfe417e82ff0bd6)))))) (q (q (q (q (q (w 0xc146a685e50766 0x108c214842d18e6 0xc161fd88c90c0a 0xbf42f588311971) (w 0x232421684290846 0x2c3c43343f987f6 0xf8442885f9059e 0x10a4211842d12de)) (q (w 0x17dc182866b11a2 0xfe2418c3050cd6 0x234441882531456 0x31cc18286050cd6) (w 0x23242118429085a 0x124c6aa430587f6 0xbf417f8cb911a2 0xfec46483050c0a))) (q (q (w 0x108c214842d18e6 0x31cc30282cf1ab2 0x23242118429085a 0x19721fcc30507f6) (w 0xc142ee466b8c12 0x20c61fd88c90c0a 0x214441882090d9d 0x108c214842d059e)) (q (w 0xc9c3418bf88d9f 0x21ec515c13f1063 0x176c10482270766 0x181459388ab0bba) (w 0xfe444e86cf164f 0x31cc1fd88c9060a 0xc162118429085a 0x22744b780831a4d)))) (q (q (q (w 0x10b421484230bce 0x232430285dc87f3 0x21441678d1907f6 0x222444e46cf85fe) (w 0xb3c17e8cb91113 0x10b436788d112de 0x3142367c4290846 0xa241348207007e)) (q (w 0x1d1a5f7c0ab0676 0x61408581a30256 0xc1c19381350392 0x2fbc104822710f6) (w 0x1b3c05581e101b6 0xa4414682fd0676 0xfec4648305070a 0x2142085c429085a))) (q (q (w 0xb3c08585dd1a32 0x42e1fd88c90c0a 0x7862fb83e1161d 0xc1632888510bf2) (w 0x1a121c2c4cb0d09 0xc1446046cf8ece 0xfe465c4305859e 0xb3c18288d10606)) (q (w 0x232421684290846 0xc16428810b07f6 0x13aa1fcc12b0309 0x17ac4444bef8282) (w 0x234416782fd1972 0x42c182896f05fe 0x23242148423085a 0x1740e8410b87f6))))) (q (q (q (q (w 0x42c433430580c2 0xfee02f8a168217 0x22262a785470b51 0x29da47ec50511f9) (w 0x2a8c5fc4a178c0a 0x1ac446a4a77827e 0x32e63028d0a9933 0x2352666c12f1a61)) (q (w 0x15b43584b2b9656 0xa842df4d0b8c0a 0x18146314d0d853a 0x6ec01c81b89a33) (w 0xc241858a809a3b 0x34c66148c389a3f 0x2225ebc3b917ad 0x50c51d408999ce))) (q (q (w 0xa743904a3b8782 0x34f6387872099cf 0x61a6a5c0850495 0x2ed25e0c4fb1782) (w 0x94411a4bb586ba 0x18c5b1425180ae 0x30c2119c2350466 0x1c9c3d14c3180c6)) (q (w 0x24d26a9c6391a9b 0x31c42774d558c4e 0x28226acc48f0772 0x1b2438c4a09805e) (w 0x14bc5084d6198da 0x3596085838e9ac7 0x359e46d867f1075 0x123c6b4c5570b21)))) (q (q (q (w 0x35b634489349ad7 0xf726b7c12d0311 0x7d46444d7180ba 0xddc3554c898b66) (w 0x18146bac6b51ae7 0x35e630289b29aef 0x91a6bdc13f11dd 0x1f1c03f8d379a6e)) (q (w 0x34da6bec4b91182 0x21446085e50412 0x19cc23c8b2f0766 0x179c44e85e910a2) (w 0x180c302810b0cde 0x140427b4d3791a2 0x4d409f88ab0ade 0x34de69b87e69aff))) (q (q (w 0x17b442882111af9 0xfc403d8a849afb 0xdd419285cf16ee 0xc1c2fc897714da) (w 0x47408a8ba89b03 0x36161ae83929b07 0x1a1c5d086851b02 0x23042d98867060e)) (q (w 0x23546be889d08f2 0x19bc46488b71aee 0x42c30186050ce6 0x13dc4554d7d91a2) (w 0x165c09a854f0aae 0x1f1c03f81d902fa 0xfdc1ff84b910a2 0x19cc23c866f0bda))))))) (q (q (q (q (q (q (w 0xfde08586030c0a 0xffe19a836f0729 0xfdc2f9810b10f6 0x35dc46a88b71afa) (w 0x180c46886050cde 0x147c35043f78216 0x4542e78685001a 0x35fc0bd83270d0e)) (q (w 0xef41d985b30746 0x1c826bec3070772 0x35f44604d7f950a 0x23541f883f310ce) (w 0x20446484791aee 0x12d444e84bb0f8e 0x42c30186050ce6 0x13d41ae8b449afb))) (q (q (w 0x17cc19a85011aca 0xfc41d983b91156 0x1f1c0408d7d10f6 0xfdc25a84bb113a) (w 0x19cc23c8d371192 0x42c30186050cde 0x1f9c4688d7711aa 0x22ac64b87c687ef)) (q (w 0x19be23c83cf0972 0x24ca4c0c5571301 0x1ec0b88a8519ce 0xd7c1f88c978bf2) (w 0x8244bb832706c2 0x181443383070bba 0x19bc44e83b308f2 0x181408586711aa2)))) (q (q (q (w 0x19be6bb88d50c06 0x1642673c5571af5 0x2ddc3b18d378a5e 0x4dc0bc4d518bf2) (w 0x16cc34287610202 0x14d42ab8b771182 0x7642cc85970a5e 0x1a1c2fc84b90f8e)) (q (w 0x1814085867108f2 0x28445e74d658c06 0x36041af8355126a 0x16cc3428ba11986) (w 0x1a1c67a83070bf2 0x325e1a78c96979f 0x359444e8bcf1181 0x19c423c8867060e))) (q (q (w 0x235430186050216 0x19be33788c91aee 0x22aa6b2c30710cd 0x165c2a7855715ee) (w 0x11e425c87c703b2 0x180c302810b0ce2 0x176c0428ae495ef 0x35ee3028a1710a2)) (q (w 0xe325ecc55717b1 0xdbc6bec10b066a 0x92c10684c49b03 0x2142fc81f51392) (w 0x214406e88671182 0x108c21484bf1b02 0x19c423c8d7b1192 0x227430186050216))))) (q (q (q (q (w 0x21ec6bb88d515ee 0x234435c88b70cde 0xdbc085838c8847 0x19be43d833510f6) (w 0xe3449a835d129d 0x2e8408585f9069e 0xd545e7847b19ea 0x4744074af78b66)) (q (w 0x153c470835f1752 0x3ec0af8197039a 0x3dc05a80cb0e8e 0x2bdc130838701f2) (w 0x22ac24883550f8e 0x339c5e7830719ea 0x17e41ab88050cde 0x19be46488d50216))) (q (q (w 0x2bde07d80cb0e8d 0x17a4460866f10cd 0x1ae445b8d770cd2 0x2f3e08a8cee8cdf) (w 0x19bc1f085c70be5 0x1d641e34ce791a2 0xe7c2ab8b77009e 0xbe45978b3102fa)) (q (w 0x131424881d91672 0x23040fa824b15c2 0x1a1c2fc886719ce 0x1ae445b8d7711aa) (w 0x108c3378851010a 0x18bc35044c591a2 0x4741d2466f8ab2 0x2b845744ce7862e)))) (q (q (q (w 0x1e44e38b3f03b2 0x339c184830b0d86 0x35dc46a85f90e9a 0x322a673c1f511a2) (w 0x2ddc3b184990a5e 0x1854673876f1aa2 0x118458388130c26 0x1a1c33785f903ea)) (q (w 0x219c4688d7711aa 0x179c46088511192 0x108c262889d0bda 0x1f9c1fb86b9116e) (w 0xd7435843f791a2 0x13160168b348847 0x339e36687530751 0x35462b785010b51))) (q (q (w 0x35426bdc29919c1 0x156c6774d878a8e 0x13242ad84e89b13 0x1b1c3c94d8b8772) (w 0x126e576849a9b1b 0x1b407b8af70d99 0x2bb6085806700f2 0x297257bc15d13ad)) (q (w 0x16626c7c2130782 0x364624283f30872 0x12141cf8b230b31 0x364e28685a89647) (w 0xcf26cac2b90e4d 0x17e40f08b0f1aae 0xfdc42886510fce 0x2c3e38381dc83c3)))))) (q (q (q (q (q (w 0x8ec5834d578e4a 0x18a43304d97941a 0x34841fb4d9988a6 0xd6c0f0838c9b37) (w 0x24d436385330e6a 0x219a0f0c10b0bf2 0x10d446081e106aa 0x366c34c86630682)) (q (w 0xd74464862b0c52 0x1a1c47089fd0d42 0xd6449a41e187ee 0x18ac21a8cfb06a2) (w 0x1a6432e86630a32 0x17e40f08d991b36 0xd8a0f0c3f70d0e 0x1c7439e833d0632))) (q (q (w 0xfca39ac5f90682 0x1cd41c64d99810a 0xb4c08588e106ba 0x1cd642883f705b2) (w 0x367649a835119f5 0x12dc2d44d9f8bf2 0x10d46cc889d0a1a 0x153c28c8d9f0872)) (q (w 0x33f434c8d5f0e6a 0xb4c16c87c71b36 0x214434381e105ba 0x78645b83f70fce) (w 0x1b0a39ac2b50491 0x23826cfc721041e 0x1a6c35d810b1b0a 0x36861fb86510b0e)))) (q (q (q (w 0x368e49a834f10cd 0x162433182d305b2 0x33f429785351b42 0x7843438d9b0d32) (w 0x78642883f70bf2 0x1aaa6a0c3831a81 0x21ec3028c7506ba 0x1adc68c8d791156)) (q (w 0x1f9c0f088d5116e 0x1a2428c86989a33 0x181435b86a89af3 0x34642a781e111aa) (w 0x23e418b4d19916e 0x3074125817302ea 0x30763f3885110ce 0x16542cb852f1511))) (q (q (w 0x4e409e86cc9b37 0x219c0be89c71b43 0x20143e38ab715da 0x11e424a8a89113a) (w 0x165c5e2852f0a72 0x42c2fc8c1d0b2a 0x1f9c4288d1907ee 0x30761bb8d4495db)) (q (w 0x23545768d459156 0x153c56f4aed83c2 0x23543028aed1b4b 0x17e456a4aed83c2) (w 0x2bb416c82d303c2 0x343a6d3c3f710a2 0x34842fc865b08b2 0x14bc16c82d309de))))) (q (q (q (q (w 0x214457685910a6a 0x26ea6d4cd1907ee 0x1c4c3618625043a 0x196c38e8721126a) (w 0x4f40b98697069e 0x14bc29a8da90272 0xb6416985f90b22 0x369c63a8aed10ce)) (q (w 0xfdc68c88510fce 0x1a643458d6c9377 0x122c24086590b1e 0xb4c68c85f91376) (w 0xfdc4288aed05b2 0x14bc2408da28cb3 0x19642ca859719b6 0xb641698d190bf2))) (q (q (w 0x35141fb885115da 0x23546d281e111aa 0x1c820f0c60503c2 0x15bc52146598c56) (w 0x24d2576c1671377 0x18146a04d198532 0xcac03083da9a8b 0x285c1138cb90bd6)) (q (w 0x1a1c4fe4a178852 0x35b66a288d49973 0xcd450b88c91972 0x137c1fb88b703c2) (w 0x230457f889c942f 0x177c38985eb0e46 0x27f45f188c90436 0x8e41fb85f90c0a)))) (q (q (q (w 0x2f8e33d820903c2 0x197414c802f105d 0x23043048ac90b7e 0x235450088c90b9e) (w 0x19fc26484cb17c6 0x82415a80510766 0x319c27784eb11f2 0xd7450b887b027e)) (q (w 0x17e414888350512 0x3442417c7e707ee 0x285e4178a1711c2 0x20bc50b8c7510f5) (w 0x35f40f0482f8fce 0x23846b64a1786ba 0x2b5a50bca17116e 0x20142a38d118262))) (q (q (w 0x30a43a3886706ae 0x15bc2808af1199e 0x22dc34389fd1192 0x23541fb882f1156) (w 0x22ac45b835d1a16 0x17ac5934d6d905e 0x4d46b28324964f 0x35f62b68d659486)) (q (w 0x35f446a4da390f6 0x20bc45588b711c2 0x20be6b68a1710f6 0x285e330829b0cb5) (w 0x16f42e880511411 0x17e458385b3141a 0x1a641a08cd09413 0x2c9c460889d0c12)))))))) (q (q (q (q (q (q (q (w 0x1a84464862b0c52 0x7842fc86871972 0x33461fb882f0fce 0x161c328810b1599) (w 0x78419a882f07ee 0x1a6429a8a089adb 0x173c1df88c10c12 0x235450088c91ab2)) (q (w 0x14433d84c917c6 0x13ac10482b50766 0x31d409f8c6709de 0x1f9c14888350512) (w 0x35b443d83f7105e 0xd746688b2a905f 0x282641788ab0c0a 0x28244708c1d11a9))) (q (q (w 0x26c2417c82f1156 0xcd41ca4a098a72 0x2f8e1dd86c29657 0x4fc02580491061) (w 0x307638e87129063 0x183434c84350cb5 0x33441aa8c6a99a3 0x1a1c2ae855b0d3e)) (q (w 0x34241fb882f0bf2 0x36040f04d6d8fce 0x235435b86ae9afb 0x21ec6848d6d06ba) (w 0x181445588671afa 0x22dc417854f0fce 0x307660e821a9adb 0x153c6bec1671485)))) (q (q (q (w 0x196a6c0c8b7105e 0xfdc417869f1a42 0x151c2d48d6508f2 0x360443d8357100a) (w 0x22dc417854f0a02 0x368a690c8671ada 0x2354685835d1a8a 0x342e45b8d6d1a42)) (q (w 0x3486544860d0cb5 0x33446358b2b10f5 0x156434f86bb06aa 0x17e434d86870aa6) (w 0x20bc0f086510216 0x32641ae858707ee 0x20bc2a7860506ba 0x1792595c8671a16))) (q (q (w 0xc941048c9715ca 0xffc43d830712ee 0x2324593889d091e 0x1a8c68a86bb0c56) (w 0x42c302869b0d0e 0x2cac2c381e10ca2 0x1f9c68583f710ce 0x78456f88d483c3)) (q (w 0x786417854f0c0a 0x124c66443f78a1e 0x1d1c0468c7c8fcf 0x6f40cb803d11d2) (w 0x151c09684dd0372 0x20141fb81e10512 0x7821fbc86706ae 0xfdc45b482f82aa))))) (q (q (q (q (w 0x22de104832887ef 0x174a593c3771835 0x188c4fe8b2b8cf2 0xcdc1b789ea9837) (w 0xe4a63ec1e113d7 0x161c0858c978d76 0x3266328835d07ee 0x36c16383050bbd)) (q (w 0x18142f386710972 0x42c3018429051a 0x342e3d788c0860b 0xc1422c89b503a1) (w 0x161468588c90c6e 0x137c21684290b0e 0x1e8c1fb8cab0aae 0x326446883550e4e))) (q (q (w 0xd842fc886706ba 0xfc2182c8d506be 0xed40ed84298106 0x17e463f86370b2e) (w 0xfdc2ab81e102da 0x26d61088bd6885b 0x1e8c182889d085a 0xd5439287270e0e)) (q (w 0x32643438cab06ae 0x155c2fc835f06c2 0x238443383f711aa 0x23542ab8c7d10f6) (w 0x2a1a182c85107ee 0x23542ab88e10216 0x784182833b07ee 0xfe604f83f8860b)))) (q (q (q (w 0x784216c33713c9 0x323450048d5860a 0x20d414482090642 0x14b40dc42898522) (w 0x20d629a8b808523 0x23224f2c2bd0cc1 0x106a144c2110512 0x50c3614a018aa2)) (q (w 0x198424a80889703 0xfdc0f0816d19d6 0x50c124824503e6 0x2c0463382d3057a) (w 0x1a6c2fc828915aa 0xc1446a887b10ce 0xb7403a824a8513 0x1c0436481db03e6))) (q (q (w 0x504105871d0e4a 0xa2419283230286 0x17e41a7835506ae 0x219c18381e102da) (w 0x18144d288d510f6 0x23c43934075860a 0x106c1a783550512 0x165c66d852f0902)) (q (w 0x21ec18385f90b2a 0x26941fb886711aa 0x1814468837700ea 0xc1203ac30510a2) (w 0x48203ac0751aee 0xe32144c6bd0dc2 0x78408583770676 0x28ea03ac075060a)))))) (q (q (q (q (q (w 0xaf42e94305842e 0x14140c446e1856a 0x23c61d98a5c91ab 0x23224d2c1ed04c5) (w 0x181410482111526 0x2a4e15086629477 0x31f60f0833714d5 0x31fe4288d2510cd)) (q (w 0x23040fa85b30ea9 0x8cc63e887b1476 0x17e41468cc71192 0x78403a88ab0a0a) (w 0x782119c86710a2 0x31f46188189199a 0xa360f08505066e 0x6d22fcc48f0b21))) (q (q (w 0x1d1c0cb81c901d6 0x19cc0468099070e 0x123c24888d10f8e 0x61c296859108f2) (w 0xd5c4028ad70312 0x2274146887b18fe 0x42c30186050466 0x22ac282886707ee)) (q (w 0x22ac41781e100ea 0x142c63040eb80ea 0x14146b78d1a8217 0xcec43380751156) (w 0x34aa119c1e101d6 0x53c3a3809f0a0a 0x3ac19d823302b2 0x3ae03a88ab03c2)))) (q (q (q (w 0x784119c50509f1 0x3ac2a780751156 0x78403a88ab02aa 0x1b409e817a80eb) (w 0x1174229866081d7 0x1b341e084ec83c3 0x1474342428d9b42 0xfde22c8a1c870f)) (q (w 0x206a28ec55d09d2 0xabc10e46038aea 0x29b2302c2470496 0x144123474786ba) (w 0x1f1e39e83648eab 0x233a402c71b0c09 0xa64331481b8cb6 0x21460cc81c8905f))) (q (q (w 0x1cdc1ad826f06c9 0x9be36086c90e7a 0x36841d383b50835 0x100a1d3c13d0272) (w 0x245a39bc5e7096a 0x31943904867866e 0x227619b891a90f7 0xd9c1b681eb0525)) (q (w 0xdb603a832f0662 0xc84455c0211675 0x84015824a9183 0x18042ff86849193) (w 0x28ee389860491a3 0x2cee22884590cb5 0x3572618c2d10e41 0x1a3420d4c618bf6))))) (q (q (q (q (w 0xc1c0f788f298cb 0x32c03248f383ea 0x1a3c1a086a498fb 0x92415c865e98ff) (w 0x5c06d465f85a6 0x74425184bb095e 0x1dca646c0750b5a 0xcdc0c447738ebe)) (q (w 0xb6416987209933 0x30c616b8c30999b 0x30c41578089048d 0x2a0412286c30e42) (w 0x106c38d821c9a17 0x32268dc3b50772 0xafc39040c98576 0xaee186831d063e))) (q (q (w 0x3102692c67d0d31 0x11d43584c418d6e 0x12c3aa447583a2 0x34ae05f81bc8eab) (w 0x13b40268047048d 0x50427647558eaa 0x84434e880a9a8b 0x1aaa405c327064a)) (q (w 0xdc43564d658c7a 0xeec03883ee9adb 0x360610885d69aef 0xdaa54bc141152d) (w 0x1d4149436b80ea 0xdce03a83728527 0x287a153c075054d 0x1d41c04a1f80ea)))) (q (q (q (w 0x25f603a897c8703 0x4a539c07514e5 0x1d451e401380ea 0x2a0e03a8a82947b) (w 0x6a00bc075002d 0x1d4440401b80ea 0x2af603a8abc9103 0x2d6a176c07505d9)) (q (w 0x1d45aa4b5b80ea 0x2fae03a8bea96ab 0x24ba519c0751465 0x1d44c9492f80ea) (w 0x264e186868480eb 0x61218dc31b0d09 0x1fac43f8da382a6 0x24b607e892c9b4f))) (q (q (w 0x196c31d82d30cc5 0x264e34589929b53 0x205a6d5c2cf0719 0x58c1954dad8026) (w 0xae415a8a6c9b5f 0x2b2e3638aca9b63 0x1e926d9cc6b1529 0x1e9a6dac0130036)) (q (w 0x36de009801b002e 0x100a6dcc0a90809 0xbfc1ff4dbb8bd6 0x1adc35a88b887ff) (w 0x178e2f485e29b7b 0x21a2643c307190d 0x1a2c5654c15982a 0x370617f8ae69b7f))))))) (q (q (q (q (q (q (w 0x370e00d80171b59 0x76a6e2c06b07e1 0x11c1f84dc785aa 0x1c0c6e387209b93) (w 0x372e497838c9b8f 0x6c3c44dcd86e6 0xd9c4974dcf8026 0x7421b3c3970722)) (q (w 0x2c0c63643498692 0x144c055888a9ba3 0x374e1dd84ec9117 0x1e926eac5b30b81) (w 0x1e926ebc0190022 0x6640cb82930176 0x375e6eb81bd0372 0x374a6ecc6210d5d))) (q (q (w 0x17b45f84dd38286 0x376e34b865c97e3 0xe526eec6090b89 0x3440784ddf86d6) (w 0x3786034817c81a3 0x378e092812b0fb1 0xa4a6f2c1990525 0x31b21bfc37f06f2)) (q (w 0x6646e54de78b66 0x37a63898de69b97 0x19611080d500c9 0x4c00d80170039) (w 0x12d42f686748443 0x37b634486849bd7 0x36d26e7c0171b9d 0x189c3304db5802e)))) (q (q (q (w 0x37c615a821a9bdf 0x37326f9cb01152e 0x37d60dc8dcd8332 0x3026fbc38d05e2) (w 0x6d41c6844b05fa 0x37d66e683731bea 0xbfc2f68c691bd5 0x32460498c9098d3)) (q (w 0xe5c6f5c2f106e5 0x144c62b4a4b9496 0x5740b187d89bf3 0x37f631586a29bf7) (w 0xa4a6ffc2a9040d 0x1972700c37f130e 0x7ac65f4e038c56 0x381e0fe83169c0b))) (q (q (w 0x231a21ac43507d5 0x17f410482270ba6 0xc1c4684e098bfe 0x38360a981889c17) (w 0xaf4707c2a11595 0x29662a78a589c23 0x2182709c64b039d 0x4fc0bc4e158c12)) (q (w 0x386621b83ea9c2f 0x285255fc08f157d 0x52c3d24e1b8c46 0x268e4d189e29c3b) (w 0x340a70fc14b0f15 0x2b847014e218d86 0x2afe1798abe9c47 0x189c712c2150ba5))))) (q (q (q (q (w 0x34be3068d2e9c4f 0x205a714c1d90f95 0x332466f4e2b8296 0x38be05d80429c5b) (w 0x97e130825f01ed 0xf7a718c06f02f5 0x38ce204840d08c6 0x2ab271ac6210bbd)) (q (w 0x192c3584e378772 0xeec6774e3983a2 0x38760a88e1c9c77 0x38f60a8814b0f1d) (w 0xc9a71fc0490ba9 0x15cc1634e418412 0xe340e681c905fa 0xcd41b78cbf1b96))) (q (q (w 0x391615a8ad49c87 0x39266848e47864e 0x16626c6cd8d0c31 0xcb2725c1d9092a) (w 0xdf44c343898712 0x261e25785b086fb 0x6da1b3c33506cd 0xd547224e4d8336)) (q (w 0x394638a8d029c9f 0x35b44d9821f17b9 0x7ac13249b39482 0xd5456a4bdd83d2) (w 0x395614e8ad49ca7 0x395e1e083bf19dd 0x38d272cc21719c1 0x34c07b4e358766)))) (q (q (q (w 0x34f669e81fc9cb7 0xcca72ec0731b41 0x12441f84e5f86fe 0x15ec2c18db49cc3) (w 0xe5c6f583909b6b 0x23ce0f988f29bd7 0x293a731c05d07b5 0x7d42df4a4f8922)) (q (w 0x399e04189949ccb 0x326a4c5c1d91315 0x1b145ea4c9b83b2 0x65c47146c5865a) (w 0x39ae31f85de9cd3 0x39b61c98a3f05d9 0x9aa737c05f0bc1 0x2ac03a894d125e))) (q (q (w 0x2a0c06040758676 0x4c00b878c925f 0xcd4520494d8036 0xf2c7354815902a) (w 0x18f431f8ab48797 0x27ee17789fa9cd7 0x38d2604c63f1811 0x8244e44e358412)) (q (w 0x21fc3a788cc9ce3 0x1284079474f83ea 0x39d61bf832e9ce7 0x63273bc4830b2d) (w 0x258c3e04e7982a6 0x39ee036817c92c7 0xa4a73ec0711329 0x19144e24e7f86fa)))))) (q (q (q (q (q (w 0x35563128d549d03 0x334a128c2c104a1 0x14145e142c18a0e 0x334e0a98e1c9787) (w 0x2bca1e5c5e70795 0x1adc5054e1d8872 0x30262f38c089417 0x1d24acc6b512b1)) (q (w 0xcd44d940758bd6 0xe261c583889367 0x3552697c5fb1a5d 0x85441b4d558bfa) (w 0x305619d8c14906f 0x346a6f9c0071be5 0xd041374d1b8776 0x256619a895884df))) (q (q (w 0x292a741c1251395 0x2144b64a4b8676 0x121c03e8cee9d0b 0x3a26040817e9d0f) (w 0x3802745c2a10cb9 0xfba52ac37f14aa 0x9da743c3eb1d0e 0x353431d42778e3a)) (q (w 0x3a3e0cd81cc9d1b 0x39ca748c1f3062d 0x6c6d64e7381a6 0x22062b885671102) (w 0x25d2622c49d1889 0x58c3c74a37946e 0x7ac5ae883c9b5b 0xe061c0832c96bb)))) (q (q (q (w 0x2e1a715c1511c55 0x11646914e938ace 0x3a5e042817e9d2b 0x13aa74cc30b062d) (w 0x12942d44e9b827a 0x58c0488c7c9d3b 0x137274fc22f07a6 0x32742cb4ea1807e)) (q (w 0x3a8e0f98604993b 0x6f2411c50d1045 0x742752c0b50262 0x89c4364ea781a6) (w 0x188468b85de90db 0x19ec1ba86a106ba 0x148a51bc557146e 0x345e2ad84c90d1a))) (q (q (w 0xd361a683530e49 0x7ec40783a31279 0x132457f8762927b 0xec257fc4eb111e) (w 0x942e04ea9887e 0x3ab637b81949d57 0x29da757c08f18f9 0x4fc61a86211a9e)) (q (w 0x337a45bc13f116e 0x234438e4d4f8996 0x86c66f87130996 0x8c418829d0682) (w 0x3424193896d056a 0x3ac609f83071266 0x319c759ce351249 0x4a440b4eb59302))))) (q (q (q (q (w 0x272e09489ca9d6f 0x319c27583611a9d 0x3ad26a7c13f18ea 0x73a75ac557027e) (w 0x119c23282cd1bca 0x3aee02884ee9d73 0x179275ec143064e 0x7d46a54ebf88ce)) (q (w 0xfc41cf8e3a9d83 0x11645a54e3b87e6 0x2d2e2778925111e 0x28ea761c1f50c09) (w 0x5d41f94a3b8d82 0x3b1e3a483a89d8b 0x39ea764c43307dd 0x4f45cf4e7b827a))) (q (q (w 0x13ac15e8374973f 0x2a9a5a5cb4b124a 0x7bc0024ecb841e 0x3aec6a7400583ea) (w 0xe6a6a7c13f18ce 0xc1c0024ebb885e 0x3b360ce801a800b 0x3712720c3071c81)) (q (w 0x13242754dc58926 0x1962768c55b1d9f 0x121c33186610c22 0x1f82308c763199a) (w 0x132c5f7465983ea 0x165c54f8b1897df 0x132c2754b1999b6 0x25da496c289125a)))) (q (q (q (w 0x3172769c3610416 0x63262ec339029a 0x4bc3ec4ed5866e 0x32c0794ed7824e) (w 0x10fc23380169db3 0x202c15a87269db7 0x5045808a9717de 0xc1c21e88f30996)) (q (w 0x2aca405c933053a 0xc1c4058ab38286 0x2d663938b589017 0xd3408b811f0d91) (w 0xd360938790823f 0xc1c76ec211064d 0x179c23583da9dbf 0x540f58b5d0bca))) (q (q (w 0xcec055895e9dc3 0xbfc19d838e92bf 0x3b9633f84e89dc7 0x106a773c13f1dbd) (w 0xabc5744ee98992 0x3bb60408e609dd7 0x3032777c39d1085 0xe8c2e04ef18ace)) (q (w 0xddc3204ef383ee 0x3bd60e98c328c83 0x359a77bccdf064d 0x27da77cc54f0c42) (w 0xee45154ca7994e 0x7ac40a4a2b8422 0x27dc1ae8dd8902b 0x4ca6ecc13f14ee)))))))))) (q (q (q (q (q (q (w 0x128c62141098212 0x37642a784ee9887 0xd7c3924dd9827e 0x3bf615c89349df7) (w 0x14de24285370b31 0xa4a77fc5b31615 0x2fbc14442ef85de 0x29ae0a98a6a9e03)) (q (w 0x3c0e4fe867b11b5 0x33ca782c2111835 0x3c263118f078422 0x3c2e55b8ab90f11) (w 0x3c3603e83a314fd 0x271a787c0791b41 0xefc4814f1180f2 0x2c844694f138c4a))) (q (q (w 0x1a8415e86369e2b 0xdd633d83751e2f 0x13a4275804f1a45 0x3c6e09684dc9e33) (w 0x1c0a78ec36f065d 0x1af43a44f1f8d86 0x12b42508dce9e43 0x16542988a889e47)) (q (w 0x188c66a45318b2e 0x3c9e09788169e4b 0x2bfa1a6c12f0699 0x144460c4aff876a) (w 0x2e060a08b809833 0x3ca62fe8885118d 0x206e2fd85fd1035 0x297c39182b91759)))) (q (q (q (w 0xea25d6cf29110a 0x3ca61f883eb004a 0x3cae794874d1a05 0x1b4c36084cb1a89) (w 0xfac1f88025010e 0x3762043c3b9060a 0x4543664d458772 0x128472d4f2d823a)) (q (w 0x3cbe3ad87189cb7 0x3cc633f84e10ba1 0x3aae4e381fb1d55 0x1752799c0cb0f1d) (w 0x36b279acf3118b6 0x942e24dad82ba 0xee44c64f378046 0x3cee2888f1a9e73))) (q (q (w 0x339a79ecda10ea5 0x92c2438213005e 0x21479c8b2f13e6 0xcca109c3b91056) (w 0x22346ec4f3f82c6 0x30d434e831a9e83 0x1a765518ac48637 0x4a551c54f11dd)) (q (w 0x2da27a1c49f0956 0xf042774b6980f6 0x132c4f84f45827a 0xee44158d6093e3) (w 0x4f41e089f69ac3 0x27dc19085d69e8f 0x3d2e1048cbe9e93 0x27dc7a6c69f09dd))))) (q (q (q (q (w 0x3a4a7a7c13f14ee 0x15cc61f4e938ae2 0x3d4e17e838c9ea3 0x176c2ee806307b5) (w 0x2bfe57f84ee80c7 0x3cfa7aac2b90439 0x3f41444f3f845e 0x47e08f8cf89eaf)) (q (w 0x1ca2781c5571e05 0xd7c3524f598d8e 0x1ad46b2468f8d1e 0x7d44324d6586e2) (w 0x22fc2ff85fb0b7e 0x21e44698ccb109e 0x399445f4f5b918e 0xf3c2f585e09ccb))) (q (q (w 0x233c247881a9ebb 0x62e050818a9ebf 0x3d86454816710f1 0x7d44278e09122d) (w 0x219443c85fb160e 0x234c7ad8f61117e 0x3d861d984fa922f 0x21940fa8335109d)) (q (w 0x245c45f85fb160e 0x13d248bcf5b10f2 0x153c5e14f5b8a02 0x3d8e43c869b1e2a) (w 0x3d962ff85fd0ba5 0x15bc43c8d7d1151 0x153c57a4d7d9152 0x245c34d8f1502ce)))) (q (q (q (w 0x17427b3c8791152 0xcca7b4c5ff0bfa 0x1804351835d1c12 0x3182704c1670bfa) (w 0x1a6c78a8b2f0b12 0x226c704884f16ce 0x3c542a781671ece 0x35f445a87e50d36)) (q (w 0x21e448b88a91ec6 0x318608e86c2922f 0x16a26bec20b1b3d 0x3a726cfc5690a7e) (w 0x10ec30c4e098ae6 0x2eac2298ee49d3b 0x3d8e17d82929dcb 0xf721ffc6b907fd))) (q (q (w 0xc9a7b3c4fb0afe 0x45408e8d7d150a 0x8545064f6b860e 0x11cc02980da9edb) (w 0x60e0c181cd0392 0x5f47b7cb8507e1 0x3dce2b38d6c9ee3 0x92a7bac3c909e9)) (q (w 0x7d404289c9055e 0x98c033817a9eef 0x3dd27bcc1eb03d2 0x3027bac56b0a0e) (w 0xe60dd81b90072 0x3064d684c71089 0x36dc1cc8b550e6d 0x5c00d8013170e)))))) (q (w 0x5c1ee4db78a0e 0x15ac60f4f7b88c6 0x119c33284bc983f 0x26a27bec6b10d5a) (w 0x5841cc49a98a86 0x840bc4f7f82d2 0xbec07c4f8182fa 0xf838972))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,123709488177287),(5,17114734737),(6,220453289377796),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,936845489248256133),(28,8117486221324723634320),(49,8781695141207252517064),(50,7305698876042572267655),(58,8523301087845039808665),(67,255041945181172799619350069264),(68,21761550277852453192908804),(96,7379454317793766481929),(97,8154397711225463095432),(100,1216014784571498502),(104,792729751416569992),(117,391835709247488007),(132,702645114888167556),(133,7933005276386621071510),(143,262473815661025964751375802374),(193,65591236260552650184065161),(197,7969898764532966408325),(206,999920078253432979),(217,1035950524204638342),(239,1837528577726980174),(240,62128782958640),(241,572019280922140745),(242,72846303995927891519742044),(243,1080987069898621072),(254,10773348923201055662084),(256,11544101029),(257,94569275629700),(258,11275640964),(259,11544076420),(265,279805582408091686873338290201),(268,262460819745340580137078677510),(269,10847144907794660253702),(270,10847144912193109417990),(272,981897982155915292),(280,819750800968704134),(281,122060220342422),(282,1035923583082487942),(283,1035927981531652230),(296,126455716831369),(303,8597119588787312271502),(311,38083487841816681400811524),(312,9408924972109419585698),(315,2150187981331801415933833607741446),(318,131399223705680),(320,1806001728584532012),(324,1033125766064871882756),(326,123616465476733266517180420),(328,86321998757981),(329,102266259734690),(339,9445818464106941382860),(347,30239925592079),(349,8032106581893267862889342724923406),(352,1040455223679312073),(353,1144046262788145329),(355,113260906021007),(368,6778658893),(374,132503634845858),(375,8892168410377017901201),(380,436900845800595473),(386,56630687752199),(392,14905230450026009223186),(397,314470019054515717622022332438),(419,3984911079677370925084),(420,8191336239217782177934),(422,1080948033208762480),(435,140749770662050),(437,140200551743650),(438,101167352086678),(441,12819202210),(442,110621398472192531379150926),(446,1148539963320803478),(447,105015642783906),(448,9408668240540165521570),(450,549493036447842323),(451,441403896880578610),(452,141299526541478),(460,887298196832829572),(461,896305396087570564),(467,17614299407966004495187798652459606020),(472,112163609419908),(485,1085494517682479270),(493,963883583378350214),(494,1035941177416278150),(495,1035945575865442438),(507,69825297244231),(508,6789163013784072274053),(509,972878685790216327),(511,132506252140713),(525,1837526928123871308),(527,923326993851793540),(529,140203706269759),(530,932334193106534532),(532,360328107062009873),(533,986377388634980484),(534,17114259609),(535,119860593524899),(538,418877101442646084),(542,454893802491289620),(557,38387453479846891496267846),(559,7933005284632488460420),(560,463926291520200745),(570,1148539964663251094),(571,1085494518219399313),(589,277330608876325199904686833680),(610,2545884884747247853574),(611,900803498021822473),(615,1837518131762454546),(638,999917878962102407),(644,15101255833),(654,69824827506767),(655,1801492083522560018),(664,123314603042287727302410269),(667,436891499951816733),(730,213861857525859),(753,9408924972108949561510),(764,508960090515800137),(769,1148550411231920273),(770,88859811120683203371794438),(776,8032148673972105493696688813457449),(780,13429734148748914294828),(782,16108069036),(783,15906472108),(794,13503584177088541540430),(795,13503521126143398363182),(796,13503584177088541343790),(797,13503584176538181550126),(800,140754603090127),(805,131957436235919),(806,1144046262788145326),(807,1144045712428351662),(812,684576283170218008),(815,4169450593401734242312),(821,62129789771824),(823,572024229798355023),(839,69825297080375),(846,3800421132488084480022),(862,213856219611140),(863,999903581418209427),(864,216055242866692),(865,218254266122244),(866,9445768898119539810472),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,14647264289761727758386),(874,3252489),(875,3318025),(876,3350793),(879,3318031),(880,56631426015279),(881,3252501),(883,3318037),(884,3350805),(885,3186967),(887,3252503),(888,3173083187703512612868),(889,101715093651496),(890,3350807),(891,3219739),(894,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(906,3252519),(907,3285287),(909,3350823),(910,1769972931565568044),(911,1751958535203831884),(912,1783483730447679532),(913,1769972933713313868),(914,1819512527466643500),(915,1842030525603495980),(919,3285297),(921,1806001730732277836),(922,283753167957860360),(923,72846304040972138493558980),(924,3350845),(925,3187007),(930,3350847),(931,12818833518),(933,3219781),(934,3252549),(935,76775275867527267179995177),(936,3318085),(938,391858250309730311),(940,3252551),(941,3318087),(943,1824016129241759820),(944,1787978535861379090),(945,1783483732595425356),(946,1801489334743490578),(947,218259904036963),(948,224307217989731),(952,3318097),(953,32040297805993104481304652),(954,3318109),(955,3318111),(958,3911173669917072728105),(963,80273342496875),(964,756685010740740136),(965,80273342496868),(966,900800198816596040),(967,1143994578694602878),(968,1080944183911415920),(971,2990417),(975,963850593599782998),(978,819735405523927094),(979,1035908187637710950),(980,684627416702812184),(983,463926290647785513),(984,657604719426961424),(988,105015575674934),(995,1765480327390117934),(999,1787970838340345860),(1004,1008886589873487968),(1011,508946893221715985),(1014,32039854985043498058162180),(1019,12282306695),(1026,123616428434603792144596998),(1029,314468809722701085341483606036),(1031,454892702778163205),(1033,463893304023654407),(1034,140199075274806),(1035,80273342496820),(1036,486444288650321940),(1037,16107003984),(1039,114903864623112),(1041,1153045214430568593),(1043,47833453633555),(1045,463918595274121235),(1047,62129655382061),(1048,391843405828792327),(1050,53331481591825),(1051,56628540219439),(1053,495452590436966473),(1057,486444289657053225),(1064,855786744074911886),(1068,7268841412844082880644),(1075,1148518521434742934),(1078,70126220897290829648175238),(1085,262474118076966323544475885574),(1088,1148541615004549172),(1089,70124486736697671166263428),(1090,495452590638293065),(1091,756688860038086696),(1092,1013428677374091359),(1093,8892344063958369771673),(1094,1035937871297044532),(1095,14647138180724011745284),(1096,1080990362929848372),(1102,140200014717078),(1109,22542538678277),(1115,70126220505415531538866201),(1120,2324537473808440926213),(1124,26391030702085),(1128,7181320242),(1130,968375085223297172),(1132,72544146368541726703468748),(1133,463922444504809545),(1134,436896998114320454),(1135,463924093772251215),(1136,8523595838),(1137,779213455781740692),(1138,69823140833611887920095368),(1139,1148541614803321040),(1140,108313439240333),(1141,1148536666665377990),(1142,463909248217432086),(1143,463922444504735766),(1144,109408320004134),(1145,2576128480483544409433133333757958),(1146,572024230469492798),(1147,123710025072692),(1148,51682885394454),(1149,34088551882774),(1150,14899929241),(1151,84122774044758),(1152,1013428127551529110),(1153,60480052568134),(1154,972870438513459336),(1155,119307279859764),(1156,38085074455495893823635532),(1157,977373488384573480),(1158,1148541614937571544),(1159,140202833838296),(1160,119307280056392),(1161,972859991340531764),(1162,17181958366),(1163,7181353014),(1164,1148518520629411982),(1165,140200082071702),(1166,101715093667880),(1167,101708449775640),(1168,1040450275608436886),(1169,123709555400854),(1170,572017632124526614),(1171,101167351906367),(1172,1148536666665328775),(1173,977381184965771318),(1174,232759023514602583811332030468),(1175,61662079786373210780573828),(1176,990910679036272788),(1177,30240126828564),(1178,32039854985043497118449708),(1179,828762948092739719),(1180,140754602623152),(1181,140202631938190),(1182,454903698095767557),(1183,17114521753),(1184,84122639171612),(1185,972895730502123655),(1186,972890232944042131),(1187,7010591510958125162646),(1188,572019282331623472),(1189,83570467905560),(1190,981897982156275784),(1191,69825498669118),(1192,855766402572902542),(1193,1153061707440652496),(1194,1153045214363582619),(1195,824242854582845492),(1196,140203907276969),(1197,140202833264782),(1198,101166009729078),(1199,1085478022457639065),(1200,972890232944042132),(1201,65289410539440822966583312),(1202,7969898764532966408337),(1203,7969822188495894020229),(1204,76775054650753708889129102),(1205,277332120402588647808677019694),(1206,391843405828882440),(1207,119860593524836),(1208,310770916827136005),(1209,1463728159052120140),(1210,572010484829143110),(1211,34088551882790),(1212,9445818456959444811977),(1213,454892702644117542),(1214,1153054008107524258),(1215,508960090381426720),(1216,4685909891719534927897),(1217,83015275585544),(1218,508960090515251217),(1219,9445818456959310561485),(1220,131954817998920),(1221,436871705521209361),(1222,328801260268757017),(1223,67076383940677),(1224,10846928735012546469897),(1225,53881573171255),(1226,508960089106333704),(1227,4169401049959085973529),(1228,120958829699212),(1229,8855193813449733382184),(1230,508960089106333764),(1231,22972247214590536647245830),(1232,8523296573793340145704),(1233,508966138299514948),(1234,6789194545579405934629),(1235,122060556427421),(1236,17114554525),(1237,900799097895395409),(1238,756683907134595081),(1239,12349530288),(1240,436900847075696665),(1241,9445881515601101775017),(1242,3800452665382795665449),(1243,7895855029175781105673),(1244,247715573369208839),(1245,15101255830),(1246,81915763957782),(1247,30240126844950),(1248,391851654179504150),(1249,328785314934104086),(1250,140203706269879),(1251,238708374114467845),(1252,454892702174330888),(1253,14765236371),(1254,7674638263315883761806),(1255,122058072834190),(1256,3726571094801937383449),(1257,9371909852130196578344),(1258,86321730322579),(1259,10537320595),(1260,140203706269883),(1261,828746454008922135),(1262,594278926303840326245927731336),(1263,120960977182868),(1264,122055791108238),(1265,67077793423452),(1266,508950742586228783),(1267,120960775135253),(1268,8302025743849005637831),(1269,1499289),(1270,59380406312996),(1271,486444288650280980),(1272,51682885181459),(1273,328789163828887577),(1274,60480052420678),(1275,495452589698629654),(1276,508946894765105169),(1277,1085481871150817416),(1278,572024230469492830),(1279,569520428081633533429688893576),(1280,123314344747337198741340236),(1281,1013428677844263110),(1282,1013430327178879174),(1283,972895730301067411),(1284,53332622417945),(1285,2089185),(1286,60480052568102),(1287,69521204589656107308613785),(1288,38387490413869084560539692),(1289,56630419439654),(1290,67627347927110),(1291,62129789599789),(1292,9445746396616225038537),(1293,1153045214162190431),(1294,8523726942),(1295,140753663099042),(1296,1153045214162247888),(1297,968375087236669593),(1298,9445818456959042117839),(1299,69520245219352135804977305),(1300,7969898764533234868357),(1301,3800421132487614603289),(1302,972878684850667653),(1303,118760410349661),(1304,990910675210543237),(1305,140749837713553),(1306,8781505959783715618961),(1307,70126220757660545743331415),(1308,127558851551271),(1309,252556090025577527100190015492),(1310,1153022671958851729),(1311,12752216221),(1312,140200082071718),(1313,123709958054038),(1314,120958829699220),(1315,1013411082436550791),(1316,8855401035659521876039),(1317,140748831080601),(1318,508946894630821896),(1319,436889300593090577),(1320,1040432681274491015),(1321,495452589698654246),(1322,67102135271651103778979985),(1323,1085481869137477767),(1324,140200484135007),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,8855121781692070961176),(1329,8781650092015966797969),(1330,792725353370058887),(1331,8855337954475728314409),(1332,1080943082117406761),(1333,101167352037529),(1334,8523726910),(1335,140754602934335),(1336,9445881505698315427862),(1337,9445881505701738938530),(1338,11275640973),(1339,391851654649405465),(1340,216195324518277137),(1341,508929300297359377),(1342,59380406648868),(1343,508960089106317320),(1344,262474420308376188456381071364),(1345,102266460979345),(1346,1787959290313760772),(1347,12349472831),(1348,15053052129185513554001),(1349,495452590638030889),(1350,7584178224),(1351,132506252288157),(1352,118207835963539),(1353,62127776071725),(1354,38085074460002242498510924),(1355,47832917008403),(1356,34088551653395),(1357,4501496501875354673202),(1358,15053043121986124595276),(1359,572010485097168925),(1360,12818825270),(1361,1004359347591520278),(1362,999903580948406407),(1363,1918587496001439842308),(1364,140754603065566),(1365,1148536666665377993),(1366,572019281996062790),(1367,7674638254518985359493),(1368,69822679752751),(1369,391843407506776071),(1370,1144034165945630846),(1371,7674750854955835465861),(1372,936859235224002695),(1373,17181958320),(1374,65893984345899656180539525),(1375,779215654804922503),(1376,508960090381459488),(1377,7584178256),(1378,463918595878494230),(1379,7932996253789706584092),(1380,62129185767492),(1381,3910970980995202121756),(1382,1080987068220760240),(1383,707148164558348428),(1384,53198529020807745811611784),(1385,262470492037476328394742661148),(1386,567511831393189932),(1387,990910678700368020),(1388,876636),(1389,118761685852295),(1390,972895730905170070),(1391,17114710238),(1392,69827176046639),(1393,118761685827767),(1394,109406776270856),(1395,17114734768),(1396,33853833920188962826453008),(1397,486444287844851717),(1398,15101255863),(1399,277330608654923736974124187664),(1400,127008492937417),(1401,2804229396311583113222),(1402,122060220735638),(1403,12282208403),(1404,7181475876),(1405,30239858483222),(1406,247725470584791078),(1407,279806489139381418888288976900),(1408,47832447107091),(1409,56631425687559),(1410,56631627227183),(1411,59380540940324),(1412,463924644064911433),(1413,463924644199129120),(1414,454917440850272261),(1415,1824010627858006032),(1416,1085494518219350182),(1417,77380661380308928101482672),(1418,59380540940356),(1419,13503584176538181550119),(1420,980486898419940586668628901917),(1421,1153045214430691535),(1422,12396716470724299653136),(1423,55531578957860),(1424,8523702366),(1425,3726683708984293662752),(1426,9445881516150925017278),(1427,140754603065569),(1428,56631627014151),(1429,67627347927078),(1430,72846340826363998915141768),(1431,360328107062009881),(1432,572024229395554336),(1433,436892599463755784),(1434,1918587497101152796676),(1435,108312969494662),(1436,436889300592959505),(1437,62129655373895),(1438,831924723608170158329017245737),(1439,454889953395154949),(1440,127008023060630),(1441,140202162593975),(1442,14966317118),(1443,972895723387936791),(1444,17114734814),(1445,314470623664994976676645617668),(1446,572024229395554366),(1447,69826370846779),(1448,1157557605855379484),(1449,1085481321462112396),(1450,65894390187793823386845316),(1451,277331515939669833294834925612),(1452,277332120402588641210264829996),(1453,1148550411634221218),(1454,1085495069048594558),(1455,1148550411634417830),(1456,981902380337037398),(1457,972895730301067399),(1458,972895730502393991),(1459,122060220317767),(1460,454903699236659205),(1461,463901000940683272),(1462,140753663148177),(1463,463926292258414633),(1464,999917878961037335),(1465,423386197419933721),(1466,14942434715138039472204),(1467,14610393321811267543116),(1468,906210194089666827543604756526),(1469,62129185620016),(1470,1148539964663324862),(1471,8855446076609772716231),(1472,1787976884513071108),(1473,53332622442525),(1474,122060219670551),(1475,1080983771162443888),(1476,486444291670548557),(1477,7248511067),(1478,118761685901510),(1479,118761685901513),(1480,8560329690579020873862),(1481,4685981960860659916841),(1482,9371914346387263750270),(1483,990904628500660369),(1484,1085481871150817420),(1485,792713258406576263),(1486,1144046262788169902),(1487,391853301903335431),(1488,55531914502217),(1489,12027664488512367419431),(1490,2990405),(1491,463901001544548359),(1492,17614360175956980570034520299795529732),(1493,56631426162767),(1494,38217860739756093822885803305158148169),(1495,1148538315999994054),(1496,1148550411634417862),(1497,1076486768202145926),(1498,828762947890700311),(1499,9445746397715736682697),(1500,1153045214162182345),(1501,572019282331623504),(1502,463904850171043881),(1503,756688860172288040),(1504,569517707998561919608808456340),(1505,122060220588185),(1506,508960090515644448),(1507,972895730301067417),(1508,508966138030718993),(1509,8486475169636828758150),(1510,972878684850552967),(1511,2150158270771006059676888792612868),(1512,508963389319012425),(1513,972878684850651271),(1514,8486358059002946240680),(1515,463922444504735782),(1516,55617339782617703767531593),(1517,824251100920053800),(1518,1044936280432255139),(1519,4685972946511357853718),(1520,508966138030923824),(1521,14647106647829904506884),(1522,2150168177918503742550628840448004),(1523,62129320009796),(1524,17181958328),(1525,855786196131135633),(1526,508946894630887441),(1527,51682885427219),(1528,77380144848953015792959657),(1529,53332421566496),(1530,9445818456959444779209),(1531,1013411081496985736),(1532,391858252256043033),(1533,238708374383042582),(1534,436878302859436054),(1535,549493036112338997),(1536,77380144799411771899830473),(1537,990910678767476869),(1538,1013431976714698905),(1539,9445818456959444811921),(1540,132506654990537),(1541,1148545463832142025),(1542,1153061708514517214),(1543,1013431976714764369),(1544,9445881514501254799550),(1545,9445881516150522241214),(1546,9445881476563271024692),(1547,972870438513459348),(1548,7416419872881677353108),(1549,572019281996005414),(1550,262474118076930293647676858374),(1551,9445746394417134690449),(1552,118761685901462),(1553,6789163011584847675537),(1554,131398552535110),(1555,1153045214564909213),(1556,122060287959175),(1557,67626743906372),(1558,72846340682231216505757705),(1559,127008492937351),(1560,14610298719827592028177),(1561,328780366661992465),(1562,572017629976780822),(1563,999917328668999815),(1564,69521425955105635424600198),(1565,53331213131793),(1566,8302034753247350726857),(1567,1153045214564843677),(1568,140202833838288),(1569,1153054010859258063),(1570,1013430876934627529),(1571,1148541614803345562),(1572,1153061706366836926),(1573,7674768869354344947848),(1574,8892253978219175354504),(1575,122602056712224),(1576,905324691513876628),(1577,91812442480648),(1578,72846340934460285912645768),(1579,7969898764534979698823),(1580,140200014823574),(1581,13503584177088541343783),(1582,1040432130579177619),(1583,118761685434463),(1584,14646953499050939400198),(1585,1153061708313141463),(1586,15053115188926749458508),(1587,423386197419933718),(1588,42540184495352216104079571086688682153),(1589,314468809833471633321831620652),(1590,88859848212345678522023942),(1591,549501282114150470),(1592,29319919473868721944207383),(1593,981897982155882520),(1594,423386197889835033),(1595,104465886920857),(1596,7600914342913118437519),(1597,1080985420429500528),(1598,7305658333200229924999),(1599,8523595835),(1600,69823398966405338145874054),(1601,8560068465856640852101),(1602,2150175605558518084894544191930412),(1603,391858251249393671),(1604,508963389520125993),(1605,436900847075663889),(1606,5192893613644031880426393366282390),(1607,1153054010859290825),(1608,828755250437587079),(1609,968375087236718727),(1610,62129185718308),(1611,1144046261781381296),(1612,972878135094853780),(1613,436871705521192977),(1614,4685909895568966672416),(1615,3468379737510098706453),(1616,11990955663344511213644),(1617,490936345016475718),(1618,1153061708312854623),(1619,633902376145341804362129260566),(1620,572019281996030039),(1621,69826371133527),(1622,53331682918429),(1623,140202833797270),(1624,122060220711065),(1625,972870438513442949),(1626,130618134431408136),(1627,1080973868241920017),(1628,69826572509278),(1629,9445818456959444689053),(1630,110512261243028),(1631,100616656699542),(1632,8892371076208338976904),(1633,53332421533776),(1634,17180385329),(1635,1040449724912705686),(1636,62127776063527),(1637,140203236188329),(1638,14610330271413866733609),(1639,123709555400851),(1640,67077793497165),(1641,84122774044726),(1642,69826371084375),(1643,30830486416546749686530052),(1644,314468810017979606455237853228),(1645,53332622811168),(1646,6198813155830516449320),(1647,30829305680793252013326340),(1648,32038674249289996760563716),(1649,201761591705604),(1650,11745403012),(1651,3689691126247949647876),(1652,21762140573662811898560516),(1653,508967237542551600),(1654,1008926177124515936),(1655,32039854985043494433767428),(1656,436896997912944708),(1657,495452587550883862),(1658,572013781216305199),(1659,999917878961954963),(1660,454892702778335252),(1661,32040076413534073967443996),(1662,572024230469533775),(1663,486444289657053205),(1664,572004986935435337),(1665,14610298741271156154444),(1666,120959769190533),(1667,8117540284314414530693),(1668,391847256133115929),(1669,144296838845400745107508655620808259977220),(1670,6778798125),(1671,32039854985043496782905388),(1672,990910678700368005),(1673,69825498636350),(1674,69826572509246),(1675,572007736318550042),(1676,32039854985043497118474286),(1677,2150158273491089243907087965470759),(1678,120956816408709),(1679,262474420123940274566078980100),(1680,123314603060307073816019021),(1681,262474119257666047147497807878),(1682,7248511027),(1683,454892702644117512),(1684,972878684850643080),(1685,990904629574475924),(1686,262472305868950137102397931536),(1687,4169455102501000265774),(1688,8486502191785355886792),(1689,1013411081496887429),(1690,3800452665381587591193),(1691,53332622925904),(1692,463901001410486280),(1693,22972247214602081519443974),(1694,262473513614020486333089488900),(1695,1013420429426237573),(1696,140203706294455),(1697,104465954168871),(1698,77380660758732454326886425),(1699,436899746758729745),(1700,463918595744276548),(1701,328789163828871193),(1702,1652879341253935148),(1703,314467601055266492132563820548),(1704,123709823836368),(1705,311994743918519647700338982956),(1706,34156250045217882449068076),(1707,262472304688200871703444946960),(1708,34155954870293305093595161),(1709,2251617368974197336859888805330988),(1710,8523710556),(1711,14832099436),(1712,2089330851720652032669765043535876),(1713,314470321470447075264389660716),(1714,140203907670199),(1715,495452590168531017),(1716,572010485164728400),(1717,4685981954812607651913),(1718,140754602934455),(1719,972878685119127702),(1720,1035941177416278159),(1721,17181958382),(1722,17114734830),(1723,391853304319385607),(1724,7248535643),(1725,32038674262801895154302980),(1726,262460819782225059435908317188),(1727,262460819782234068283491016708),(1728,495452588557656105),(1729,17614360175956980680733000241349074965),(1730,17181311039),(1731,123709488234653),(1732,2576128491667288945098401473675268),(1733,572013783632502857),(1734,277331515939669825596911108140),(1735,463926292795170823),(1736,436891499951816712),(1737,1013431976714698953),(1738,15089936610131060293671),(1739,4058770141607484596265),(1740,360328106927792153),(1741,15053052129185513586720),(1742,262472305979671133941301362732),(1743,123709756735696),(1744,1842020078028251140),(1745,828762947018981512),(1746,17114710111),(1747,76773578613955597806518296),(1748,906210194089666827543739220009),(1749,12752191537),(1750,1144014920800567422),(1751,855785096552431751),(1752,8523210791),(1753,2150173131189928839054456491794476),(1754,1148540514217672758),(1755,4564081967666118052877509807964262),(1756,65289669010057028514947217),(1757,69823436013043914066395305),(1758,141304357847136),(1759,4538376452283440660508),(1760,17114734761),(1761,119860593524788),(1762,508946894765039623),(1763,8032114009533614246626035360825368),(1764,360328107061862407),(1765,7010591503260671254683),(1766,6789176531180628189339),(1767,981897982156013608),(1768,88859848212345678522023959),(1769,391858252457369607),(1770,56631627382820),(1771,66497635477360091644084278),(1772,77380660758732454125559833),(1773,62129789706288),(1774,62129185521700),(1775,9445881484811152228514),(1776,144128933447737351),(1777,8264848494286016135264),(1778,783720904035377307),(1779,88859848225856477404135430),(1780,118478530806414892184436742),(1781,140749837770914),(1782,53882177339442),(1783,508963388110798895),(1784,10847144917140509089798),(1785,10847144930335655264275),(1786,55616934143431706127007876),(1787,66497930670307865280094356),(1788,8301940157861751627911),(1789,1008906931979452512),(1790,572024230469156911),(1791,11074117764),(1792,67102135280663800927461526),(1793,572019282331172911),(1794,100616656674966),(1795,722987208043732522256977526788),(1796,1013430876934627473),(1797,58829375463477),(1798,972878686863958164),(1799,4021867621518510768156),(1800,33551713361930227290636316),(1801,8855513642150263242906),(1802,7584194612),(1803,391843406298685460),(1804,490934695480574020),(1805,572024780225306694),(1806,3431418694817707868166),(1807,689133765109252196),(1808,262472608284899501991146864644),(1809,572024230469533743),(1810,495452590436704303),(1811,508963389318815791),(1812,9371594577066535952409),(1813,84122774044724),(1814,279805279438555332391464910852),(1815,59243748473242993550229637),(1816,328776518169952263),(1817,574473699433001609407595872390),(1818,1044962114592628775),(1819,4685981958111746515017),(1820,9408920467961177161878),(1821,17614319690375608294463702585332269060),(1822,1143998428126150782),(1823,463924642386616327),(1824,91812912341014),(1825,8301859084820712497302),(1826,567511831393173543),(1827,38085074311361461878095894),(1828,2555846079644604931220195871236118),(1829,508960090381033489),(1830,990912325082054796),(1831,567511831393247271),(1832,10884056438381826728012),(1833,567511831393247278),(1834,567511831393189925),(1835,262474421489161483201370275844),(1836,2150190451166623586725043672072196),(1837,932355635596632200),(1838,15089828479207433445385),(1839,824253300950188182),(1840,436889300727111688),(1841,963883583378350223),(1842,486447590205202473),(1843,4169401049959085973521),(1844,779213455781691539),(1845,8892407130847169839230),(1846,1153054008510005405),(1847,1044962120431755399),(1848,752156666665181192),(1849,932355633516216456),(1850,828762948294164630),(1851,436900846203306001),(1852,972878686863958152),(1853,391835709717291015),(1854,4169401049959085973511),(1855,77077212138522240963813526),(1856,1148544913472348343),(1857,120956816400531),(1858,3210062261837581459476),(1859,18777495598732707600222072007502741510),(1860,328780366661976081),(1861,62129789337645),(1862,311994441502579288907440308268),(1863,999919526551462038),(1864,238718270792957957),(1865,9408920465212465315952),(1866,274854729019115365490221441030),(1867,328785314934104084),(1868,29139474219027),(1869,423386199231766535),(1870,13429734148748914237484),(1871,1040442027123286151),(1872,990910678431998085),(1873,727939572700690847966047551493),(1874,120956816334981),(1875,999912929481638033),(1876,114912388489348),(1877,3726683684792017559557),(1878,1769964135472398363),(1879,7305671852795540676743),(1880,30830818381368988665061396),(1881,574473998380395573308752715798),(1882,70126220505421030774726681),(1883,707147064107106356),(1884,4239536171769933726358021562671246),(1885,65894058146399393546289284),(1886,423386197420032007),(1887,1040446426780844198),(1888,3726571094802407170073),(1889,727939574434689301093657149446),(1890,2951807851951936446485),(1891,1747451636101980164),(1892,364833905914200072),(1893,136189121869855490242397749252),(1894,8191345273908451582099),(1895,51683154124822),(1896,69825095983126),(1897,571987392802971689),(1898,972878135094853768),(1899,1008890439170834528),(1900,936828446482432135),(1901,1076480171736342663),(1902,463901001544704022),(1903,463901001746030614),(1904,72846562322414617354330238),(1905,1153054008510062745),(1906,463918595811434566),(1907,3800421122591875735577),(1908,15053020593541821874252),(1909,33853833920188962692194320),(1910,436889300727177233),(1911,887268506998317097),(1912,9445881516150925041883),(1913,454917443333464069),(1914,328778717394550801),(1915,2068941968090061800866585428148228),(1916,1076482913400971337),(1917,122106193731488467680346156),(1918,274854728576339464524724011047),(1919,463926293466570784),(1920,232759023551496071958751133700),(1921,4685981958111478079561),(1922,4685981958111276490793),(1923,495452587550908438),(1924,4685981958108659130390),(1925,515043811359164434478686937128),(1926,4169419077551936315397),(1927,15089828488003660734473),(1928,238713322386694149),(1929,508963389520404559),(1930,17046528094),(1931,906210496653181138927253831743),(1932,2150187986168168849249794175631432),(1933,990910678431932569),(1934,12349530262),(1935,158880638222340),(1936,178671847522308),(1937,8043721778971679006760),(1938,572019281995980887),(1939,689132666402947124),(1940,11953940563712092479558),(1941,2150183035314890539879303909810246),(1942,1842001386330562566),(1943,2679079),(1944,495452590235639891),(1945,9371603594714238976126),(1946,60814736668099663551592576886139109446),(1947,59380405968901),(1948,3800421132488487018521),(1949,990902432094724249),(1950,1463717709329129476),(1951,127006345191559),(1952,5192928277475476961859950315208729),(1953,1085487370991116421),(1954,463922444504342535),(1955,495452589698260999),(1956,4058747614811174461495),(1957,100616656568359),(1958,4685972942114318180374),(1959,4685936913317299150873),(1960,1153045213625311389),(1961,104465954054289),(1962,10847185470978571689990),(1963,1033125767164584837124),(1964,1373656164356964396),(1965,123709958054086),(1966,1040449724912836774),(1967,131948576776265),(1968,118761685434439),(1969,8892168410377152118929),(1970,7181492262),(1971,69521462848593782440640646),(1972,7181492294),(1973,8052379073469495423900540716916757),(1974,495452590638030895),(1975,8191322686632289820680),(1976,67103315448891718815129608),(1977,1153061707440677047),(1978,123709488226505),(1979,3726571094802340061209),(1980,55617081717384836699832340),(1981,8486484173537817460935),(1982,77077286141691661699842238),(1983,7932987261437885997188),(1984,17593863946245),(1985,8892235962170593083528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e163da80a710b5 0x24b27c3c1d71705 0x14bc20d492d9e02 0x12402585d49e03) (w 0x13d27c4cb2902fa 0x36fc34c4f8b8736 0x1a2c3448d2e9b7f 0x3e3e6aa865a9f1b)) (q (w 0x17827c8cba11269 0x3e4e41083cf03d6 0x9125eec2ff17b9 0x3e560f88b070536) (w 0x1884357854f17ad 0x10e421a4f978bae 0x196c3048828886b 0x3e6e19088ee9f33))) (q (q (w 0x14140ad8f671785 0x3e761db83ea9ecf 0x152461e4f9f9756 0x30f622b89348a93) (w 0x3e8610b83bd0bad 0x203419d810b1795 0x171c282878b0f5e 0x5400c80110fa2)) (q (w 0x4400c879f11fe 0x72085c7d1002a 0x646b78fa386ae 0x1f4419d80150022) (w 0x1ec40338e609f4b 0x1fbc0968c23030a 0x20943c683b906ae 0xcec7d2850f0a22)))) (q (q (q (w 0x4400c87af101a 0x3e8a611c7d1002a 0x4400c8fa5825a 0x308c4144fa7802a) (w 0x13bc34f8e529847 0x31443c683b913ee 0x3e9c1088215101a 0x4400c8325064e)) (q (w 0x4d41838833002a 0x3ea63e8810b1846 0x3ea419d8edd0f11 0xc1c00a80110032) (w 0x1f440858c23026a 0x308e23183dc8217 0x14fc2a2849d085d 0x286276ec5ab0b5e))) (q (q (w 0x159c2178a198a8a 0x3b7635b8edd0ae2 0x188c68a8bb513ed 0xdbc669832a976b) (w 0x6408587a5066e 0x1f440f580150022 0x157450e410b9022 0x288e19b8a229f53)) (q (w 0xb7a7d5c3b509dd 0xfc42fb80df0472 0x20b422c872b0bba 0xd3c6aa89350e3a) (w 0x196c14c82b30c42 0x14d429786090cc6 0x20cc0f58651102e 0x643c5848f07c2))))) (q (q (q (q (w 0xb7a7d6c0150022 0x3ebe1598f599eb2 0x18241a786630cb6 0x2f147d685909f63) (w 0x18846d24fad891e 0x1824247865b1f5a 0x24d41a788109b4b 0x35e44198d5d0a6a)) (q (w 0x4400c878b0c12 0x369441e4fb3802a 0xa6422e82b31f66 0x1e2c30486630cb6) (w 0x123c00a80110032 0xd7c5a74da59f5a 0x3ece2a58f3a9f5b 0x2e8e2e98ba30ba1))) (q (q (w 0x29f41ce852d1e75 0x1d43c481f51086 0x1f44142810b105a 0x6400a8011051e) (w 0x205c1ab87ef0c12 0x646d2881d0f16 0x13aa7dac0150022 0x1d344108da11a06)) (q (w 0x13741d285030ea6 0x14b429a839d0cfe 0x20cc53e85c50b7e 0x204408e8315103a) (w 0x3ed40888da50c12 0x3ede2978b8a9f6b 0x20427dacfb51051 0x1d47dcc7891032)))) (q (q (q (w 0xa143e8810b105a 0xa3c00a80110032 0x20a43048fb880eb 0x5400c80111f6a) (w 0xd3c7138724851f 0x1e9c49985b303f2 0x17ac40b87a51f73 0x1b5c1318267066a)) (q (w 0x7a43d8808b05fa 0x369440e883303d6 0x6400888291f6a 0x19c1478239002a) (w 0x4dc70287a48daf 0x540088019026a 0x1b5c0ec81789f77 0x1d41478fbb000e))) (q (q (w 0x20747da88290c12 0x1d47dd817b1b4a 0x20747da88290c12 0x20b2003c28f1b4a) (w 0x12c1338a5d0bd6 0x1ec467482fd0092 0x5e40bd81d900ce 0x7a400a80110032)) (q (w 0x3eee11c881d03d6 0x165c32d852f1539 0x1b5c24a88351c96 0x20cc02381730d9a) (w 0x1d414780071f76 0x3ed4414881d0c12 0x3ee440b46d79b4a 0x4ec13386c90bd6)))))) (q (q (q (q (q (w 0x1ec43d280a905fa 0x1b5c0bf81d91c0a 0x7ac0f48fbb026a 0x20a430480751066) (w 0x5400c80111f6a 0x1c1478da5103a 0x205c183880e800f 0x5ec09a8e050f4a)) (q (w 0x1d414780071e6e 0x647da88290c12 0x369440e80150022 0x7ec4f6880e800f) (w 0x47408a8ce080eb 0x33e41aa820f069e 0x2144198f771392 0x151c26e428f860e))) (q (q (w 0x13d46118a208daf 0x27b622085aa9393 0x3a6a54ec53f0b55 0x14f436484c90ab6) (w 0x1dd408e811b022a 0x29ec1698d568eeb 0x5f40bd83150496 0x5440b80071066)) (q (w 0x3da6d2c0190022 0x208c2d4838b038e 0x1ec440e84b70a1a 0x3694033807f010a) (w 0xcd409a87a90f12 0xdbc1968333066e 0x151c1a7835503d6 0x4440b83570fde)))) (q (q (q (w 0x1c41280150032 0x23a4704842e9047 0x66c28784dd0892 0x3dac0de81b90fa2) (w 0x3b4c40587210222 0x36962a38833050a 0x6f426e80a511d1 0xcec7d3850f17ee)) (q (w 0x3342474c547050a 0x4746a78cd90d3e 0x1ea46848eb106c2 0x1e946d2880d11d2) (w 0x20f434388331046 0xd5c3f7834f06aa 0x4400c8015102e 0x2072411c007104a))) (q (q (w 0x11e41dc85a90a1a 0x2b8415a86610bae 0x32e4668854f19b2 0x151c41186231a2a) (w 0xd541ab834f0fde 0x2094419883d0d0e 0x640088817000e 0x143476e4823802a)) (q (w 0x2cbc32b89f691d3 0x1e2409a8c890426 0x37643d2881518b2 0x205c0f5810b0772) (w 0x1adc0088019002a 0x84e00388251046 0x195e2a2853f085d 0x195c2b884d30b5d))))) (q (q (q (q (w 0x3afa40ac6b71882 0x3e626d2c1eb08c6 0x36941ed85e50c42 0x84c416881508f2) (w 0x20940f588e90f1a 0x6400884df000e 0x2722109c823002a 0x243a40ac6b70ada)) (q (w 0x23a440a83d50cae 0x1e7c2b68f5b0a02 0x5400c80110426 0x1f4240ac007104a) (w 0x1e7c00388250a12 0x5400c80110426 0xfc40408fb09047 0x17943c683b3051e))) (q (q (w 0x196c311882d15e2 0x20cc0f5878b0c12 0x2e7423c83550ade 0x20941ab87ef1b0e) (w 0x205c41e8823000e 0x6400882130f3e 0x2054328828b002a 0x59c1b78332800f)) (q (w 0x203419a895c851f 0x1e940bc8e97026a 0x1fbe00c80150022 0x7ac003828f0f49) (w 0x6400882130f3e 0x59c52a4007802a 0x8242f287a68427 0x30d419486210c46)))) (q (q (q (w 0x13fc09a81670f4a 0x3d6a40ac0070736 0x208e2b780070736 0x2532419c58109fd) (w 0x183434c48e98a06 0x272625b8db892bb 0x13ea52ac4df11fd 0x141452a80070736)) (q (w 0x392c2ac81de94ab 0x25c45424b9d85f2 0x3c2410880851b32 0x1c9c3958b9d05be) (w 0x196c14d87210e3a 0x25c6311848f19d6 0xe6c676856f1eb5 0x1c20f842b084a))) (q (q (w 0x176c164864c986b 0x3dac66642c98bc2 0x7d421e824505b2 0x1e943c4835f102e) (w 0x1ea43c3822d0446 0x88e104878b14aa 0x8c412b82530719 0x109434d82c906ba)) (q (w 0x88c32880070736 0x94e0b38b408447 0x109434d82c90bee 0x89c32880070736) (w 0x100407b42238446 0x1ec4571850711b2 0x1e240fa85f714f6 0xb0c52a87a9083e))))))) (q (q (q (q (q (q (w 0x88c2f2864d0596 0x109434d82c90f16 0x95e32880070736 0x95c19a8167128d) (w 0x88c2f2864d06ba 0x1c212869b0736 0x2e7416f42578ca2 0xa6c38e87270e56)) (q (w 0x30d42478ceb0cb6 0x1e1c11c85eb0f1a 0x179432682ad0c42 0x29543d4835f0446) (w 0xe6c212869b0592 0x95c3d28651000e 0xa6c19e838c8537 0x88c2f282c306ba))) (q (q (w 0x1c1cd84250d36 0x205c12b8a550ca2 0x31ac0b387a48447 0x19bc2a7855309fe) (w 0x1a1c1aa8a1d19a2 0x188c003839b0f0e 0x95e11187a7102e 0x33b450e854f1eb5)) (q (w 0x10ac212839b04ae 0x1e9c3118007083e 0x20545a282238446 0x16043c742238446) (w 0x188456f42578446 0x33b4247829b8cb6 0x1e3c12b86091046 0x107c21584250446)))) (q (q (q (w 0x1094474878b000e 0x95c27a841f0856 0x28ba111c0070736 0x7d440c8a7d0222) (w 0x1c1cc878b0c12 0x182440c42578a22 0x19fc3aa8af28587 0x29f42df8439022a)) (q (w 0x2d843c58ddd0586 0x253412b87a90446 0x1c20f84250856 0x10940fa896e84af) (w 0xb2e003842b083e 0xb2c12b860912dd 0x1c20f84250856 0x101c033817e84af))) (q (q (w 0xb2e3d884c303b2 0x196c33182991f5d 0x374054840708f2 0xe643c386510596) (w 0xd3c67687890736 0x10ac20f84250c12 0x4e467442cb800e 0x16cc0bf81791f12)) (q (w 0x34247138ad48803 0xcd435d87a50d36 0x2dc1b98f530726 0x1e1c32882fd01f2) (w 0x1e9c58381f90b66 0x1e244a682cb0bd6 0x88c5b0860904ae 0x1c215841f084a))))) (q (q (q (q (w 0x101e2aa89348597 0x165c29782d505b6 0x125472588350cc6 0x14bc20344c383b2) (w 0x16642cb82b30a6a 0x1002203c65b0cc6 0x3aac4cf8ce9022a 0x1e9c2d98b151f12)) (q (w 0xe6423c848b11ca 0x130c3d880a90736 0x88c5b08609069e 0x1094215894d0f0e) (w 0x95c3c48007083e 0x198c14c84068803 0x18241a787870802 0x107c212822316c2))) (q (q (w 0x3ec2200c0070856 0xd543048a7d0b1e 0xb2e23c82ca8e57 0xd543958fb1062a) (w 0x2a420081d50442 0x18241a784c30f62 0x14342888ced0f52 0x25341118b610f0e)) (q (w 0x1c20f84250856 0xb2a200c2570f12 0x130c3d88fb10152 0x1e244a6878719da) (w 0xd54304834f04ae 0x107c212822316c2 0x1e9a165c0070856 0x11e40708dbb1292)))) (q (q (q (w 0x386003839b0732 0x188c3d385eb0591 0x282c3c780e10cb6 0x27243d884250ca2) (w 0x38600383990736 0x385c09a8e430f49 0x253416580e102f2 0x2d8430482570f12)) (q (w 0x10ac20f84250446 0x4440b68133000e 0x4ce35b89b281c3 0x3846398f3b1f45) (w 0xe643c5840109ba 0x107c212842b129a 0x151c7d140e1800e 0xb2c65e8c728803))) (q (q (w 0x10042a68a7d062a 0x253426d878b0c12 0x1c20f84250856 0x38429682570f12) (w 0x95e1bb8f5281c3 0x24d2070c0e1102d 0x14cc1a883591c46 0x3ba464342cb8a76)) (q (w 0x196c10d848708fa 0x17942fb86210472 0x1e1c32887a70bc2 0x182440b83e10736) (w 0x88c5b080e10f16 0x1c215841f084a 0x2da45d444c38412 0x1c5426183b91056)))))) (q (q (q (q (q (w 0xc9c15a87210e4e 0x1e1c09f83071a12 0x1e2c1a787a906aa 0x88c5b080e1102e) (w 0x1c215841f084a 0x35546bc8f448987 0x16cc5b4839f1ac2 0xee46448b15110a)) (q (w 0x17da26dc609069e 0x1cae2f285db044e 0x82411389d10f11 0x13246bc84e88eab) (w 0xab4665864c902b 0x17dc11c8f590ca2 0x197424987550bc2 0x1e9c39586210cb6))) (q (q (w 0xd3c26187a509b6 0x205c3c5860906aa 0xe6c3c386510f52 0x10941118b6107c2) (w 0x384003842b083e 0x8842878f1a8987 0x14b4297853319da 0x123c2a885908443)) (q (w 0x14ce4f1896e89b7 0x10941cc86890442 0x130c003842b083e 0x107c21285328443) (w 0x1e92299c0070856 0x1cac27783a31702 0x1e9c2c583b519e2 0x35542038721126a)))) (q (q (q (w 0x198c1a786210566 0xd543c586090cb6 0x123c2998535102e 0xf841cd87870ca2) (w 0x107c212822316c2 0x88407080070856 0x205c7d284dc8443 0x130c1108ced0a1e)) (q (w 0xe64215841f084a 0x33b440b8401000e 0x10ac20f84250442 0x1a4c14d4221800e) (w 0x38424785910a9e 0x88e11086870f1e 0x33b4200c50f0dad 0xe647d1812d0446))) (q (q (w 0x1c215841f084a 0xacc6df42238986 0x1a4c32d86630532 0x1a541118816880f) (w 0x15ac61442218442 0x130e2b28c288447 0x13b2299c6b31819 0x13140bf464d8cf6)) (q (w 0xd6439344c582fa 0x1ae425d85b08d2b 0x357467e82ca8daf 0x1e7a165c6090d0e) (w 0x1e7a395c14d02ae 0x1e7a3aac099011a 0x1b02411c093013e 0x342455348d9822a))))) (q (q (q (q (w 0x24476c48e5952e 0x12942588ab491d3 0x37cc7288bee928f 0x1ec0378d609293) (w 0x27261da875e9367 0x1214517c5350b31 0x2b8e0208ea094ab 0x2d1607c846901e1)) (q (w 0x61c07881271e65 0x30362bc84f8973b 0x39a261ac55509dd 0x321e55f878f0252) (w 0x2e52665c609160d 0x2145b54b9582be 0xc046a5885496d7 0x1340be4d61859e))) (q (q (w 0x4546304da580de 0x36e60428f7098c3 0x2e460b38e6f1721 0x152c2a18b450025) (w 0x152c2a180129b77 0x5f40ea88091b7f 0x1fac042820515c6 0xf3c1ea88a102aa)) (q (w 0x4d442a8b9109e6 0x3ddc1a78ae89723 0x17dc328898b1a96 0x7b446983cf1142) (w 0x21ac5c88135118a 0x2e4642a8201052a 0x38164c580f10f95 0xd409a84f5038e)))) (q (q (q (w 0x3c45678808838f 0x12447b84acf83aa 0x394604281d91c87 0x39443e58acf02f9) (w 0x13c4567c8a1010a 0xa8c5c881c70a06 0x8141008035007e 0x71e09a8a7510aa)) (q (w 0x71e0e381550fd5 0x4a5c8c3d51405 0x2e5457185450a7e 0x71c45d85011722) (w 0x20241ab886a838f 0x14045ca8ae30a8e 0x262c5a287ca9ca3 0x152c2a187eb156a))) (q (q (w 0xd5c3a7880902b6 0x21ac10082a3026a 0x71c53a8855118a 0x71e01a8e511176) (w 0x140c2788acf0fd5 0x71c1518ae30a0a 0x29d401a803f0402 0x394445d8855026a)) (q (w 0x375446641c7840a 0x20223a7c92109e3 0x2ad42a58acf86ae 0x13ec27c852508d6) (w 0x6f4567446b95c6 0x5fa571c86b09a6 0x2b8c2354e5183aa 0x29d4102803f10d6)))))))) (q (q (q (q (q (q (q (w 0x159427c41c7838e 0x23140f6874e88d7 0x2945ce474f873a 0x3e1c0ea87cb0fd6) (w 0xa8c0de88091706 0x112427c82070a9e 0x22ec3a783b109b2 0x1045ca80411246)) (q (w 0x235c6b080f889b3 0xfbc1f58067091e 0x1fac59c87cb0766 0x96418082c88e9f) (w 0x97412785e084b3 0x23343a7825901f2 0x170459c85b30f96 0x22ec3f5839d03da))) (q (q (w 0xec420e8449087e 0x141428185011142 0x93e02088c509b2 0x49c3c780931209) (w 0x10412784d70fd6 0x13c44624259838e 0x153c50488ba84bb 0x4a440484f9199e)) (q (w 0x97427d83d90f1e 0x1041ce81ed04b2 0x2e540e3824f09ae 0x14b464a40418082) (w 0x27ba127c8d709ba 0x21ac304824f0222 0x1e3a127c1ed11ae 0x202409483351926)))) (q (q (q (w 0x444499835710fe 0x71c0f6803f10d6 0x240c15c8d5284b3 0x233426cc5b30baa) (w 0x113c46983b307aa 0x152c2a18ab5171a 0x18541ab834f1012 0x13742968a7d10d6)) (q (w 0x93c32881ed04b2 0x261a020c8c50082 0x59c65f424f8a8a 0x14bc2c94259844e) (w 0x1b0c27f87630a9e 0x3ec1d983e3076e 0x324c104878f0baa 0xcd44698f890662))) (q (q (w 0x13c61d1839f0b66 0x20243e58c87040d 0x231427881d503b2 0x13c40ff836c89e3) (w 0x233412e8167066a 0x14143f581ed04b2 0x140445d85031142 0xf8c6278f7084b3)) (q (w 0x9640e343e587ca 0x146c2ca42598082 0x14bc2ca44f18a3e 0x5f418f85d48b27) (w 0x166434283e907c6 0x13c42c981df0a42 0x1b0c00686cd0ec6 0x45443541df9616))))) (q (q (q (q (w 0x77c09b8179063f 0x3e2412e8b230746 0x234c2e385b3160e 0x14143f584df03da) (w 0x140445d85031142 0x96443f88c50082 0xc9c183886a83bf 0x13c62788dec84bb)) (q (w 0x11ec34286910b31 0x3427887630eca 0x97409b8a85063a 0x1c6411c88d31be2) (w 0x148603789b884bb 0x17041f486970b31 0xc7c66f46918b7e 0x1a042d98327056a))) (q (q (w 0x3e040bc817d0d22 0x21aa18fc5210472 0x1d3e0f68171062e 0x3e43b2c03b1bfd) (w 0x96c12685dd0cca 0xbfc3e58393071a 0x2cc46b80e30bd2 0xaf415886db19d6)) (q (w 0x271c56a8a85056e 0x5fc6c8886b0236 0x234c2d988cd0e9e 0x228418f831d06ba) (w 0x972059c1ed118a 0x2c8c1d186c903be 0x4dc05985bf0b82 0x22ec26f81ed063e)))) (q (q (q (w 0x96443f85210a02 0x14143f585031142 0x2ce46281c70082 0xb8c31a82bb09e1) (w 0x12442478763018e 0x1e7439686dd08f6 0x38e499886a818f 0xf94063869107e1)) (q (w 0x137c0f688d30b82 0x2a1428088bb0472 0x2cc54c81df001a 0x228412c887f0a42) (w 0x10428287eb0a06 0xfba006c8c5038e 0xecc34085b70e9e 0x38a063c5e90bc2))) (q (q (w 0x14bc53e40e382e2 0x38c1f8847b0ec6 0x17a42f083b3018e 0xabc15c8ceb11ae) (w 0x1a04191820919be 0x8e40f688d3001a 0x233454285011176 0x14840598a9903be)) (q (w 0x140c450825910fe 0x71c02085050fd6 0x158c66d400d918a 0x1e0c006840f0822) (w 0x140445d84df150a 0x21fc02085050fd6 0x271c435400d84b2 0x14143f5800d00f6)))))) (q (q (q (q (q (w 0x3602085031142 0xc940be86810d21 0x1fac0f680b3001a 0x22ec28188a10a0a) (w 0x21fc46280410a02 0xd54435400d84b2 0x3912006c00d0167 0x2ce19283270166)) (q (w 0x21ac499830702de 0x1fac0f688d3001a 0x96443f80410a0a 0x1061ae88fa801b) (w 0x1fc4048ad10f95 0x31e09a817d17f6 0x1f2c1618f8311ad 0x21403f81751142))) (q (q (w 0x6fc70288ba81c7 0x20240de81b50a8e 0x31c071817b0236 0x4d442a82010546) (w 0xb32063c8c510d6 0x8b432487cb1506 0x22ec55a82931316 0x152c2a18199037e)) (q (w 0x4d40de81b50a8e 0x31a071c83d06fe 0xab414980c783fe 0x1b240da87250332) (w 0x20f400f803b007e 0xc2c1ab880911a6 0x12c03383550612 0x7b418b868309da)))) (q (q (q (w 0x22bc435813502f6 0xd406341c79b5a 0x204c46640c78076 0xcd46e640e381c6) (w 0x1c8436180e310aa 0xd3c0638293055a 0xec0da819906aa 0x44408a811d1b5a)) (q (w 0x20f41ab8809038e 0x3443581ed11a6 0xbfc550838c818f 0x37aa071c3350632) (w 0xcd441e85870d76 0x77e3b281bc838f 0xfc09489370f1d 0x71c45d854703be))) (q (q (w 0x21ac1ab880901c6 0x3cc71440e3866a 0x7442a784650b2a 0x2ad40cc829301b2) (w 0x14b42a3854b1176 0xfc0da81bd0a4e 0x20f41bf8203006a 0x28042ca41c794ea)) (q (w 0x20d44e38da103bf 0x1f2c03f898b03b2 0x2a841c986bb16a6 0x152c45d8ab5089e) (w 0x6f4293852d0a8e 0xd5c40488d311c6 0x29ec46b42018546 0x22ec55083930d72))))) (q (q (q (q (w 0x1612101c8551936 0x3d42948465128e 0x2a8406581d10392 0x4a43c782030f96) (w 0xa8c1008111007e 0x38c42a8a75038e 0x7b443583571012 0x340638319115e)) (q (w 0x38e7278326818f 0x234c43583071a12 0x21fc00688af027e 0xd3c6be40c7818e) (w 0xd5408a811d038f 0x80618383271266 0x1262101cce30c71 0x8b62cc859508a6))) (q (q (w 0xc9201fc03f1965 0xc1c059424d9c8e 0x234c09a815310fe 0x238c6fa40b390d6) (w 0x24c3c7883d032e 0x4b405983f9030a 0xcec43583571012 0x814059c0c70fd6)) (q (w 0x2a5c1058ad484b3 0xd5455982891602 0x21fc1ab8933060e 0xd40c2833710d6) (w 0x7b44698259003e 0x2cc42a80c70fd6 0x2b3a006c00d115e 0x31c3f5886b025a)))) (q (q (q (w 0x31c71e87ea8167 0xc1c1aa824c84b3 0xcdc6d3425d826a 0x96401a825d10fe) (w 0x2cc06387eb11a6 0x36059800d10d6 0x2022059c4330751 0x19e461540c7825a)) (q (w 0xa8e096840084b3 0x205a15dc5471b25 0x53c27d42e3812a 0x1074213854c8613) (w 0x2d541e48012863b 0x11942208dc2863f 0x28e427743e58a4a 0x370a1fcc13f16e6))) (q (q (w 0x12946e144018a7e 0x4ac0c344f18962 0x17762a28dc28257 0x53c40b46358ad6) (w 0x1a344fe464982b2 0x1d5c3ac872316ee 0x5940af8f8a8d1b 0x59c42b469189f2)) (q (w 0x128c2578dc28db7 0x16ac2d885650dbb 0x1cb451285dc8e5b 0xa9a396c72d0a7e) (w 0x28344468621096a 0x1d3e430886314ba 0x287442d854f17e9 0x10a43da47659076))))))) (q (q (q (q (q (q (w 0x12d425d885b0853 0x18842e782a708f2 0x20fc127874f0eca 0x1d3e43188610b66) (w 0x19b43b186071029 0x188431784790d86 0x2e844428b2f1de6 0x1f5442d888d1056)) (q (w 0x16cc432850f0a1a 0x21846c7874f10c6 0x2e4a336c863107e 0x19b4434874f8c12) (w 0x19b6431883f10c2 0x12ec42d888d0851 0x29b2214c479096a 0xbfc33a86211b0a))) (q (q (w 0xfec40b47658cda 0x143c694826b025e 0x2043ea86f317ee 0x22343da83f100ce) (w 0x11e425a84bb10b6 0x19b417f82390eca 0x13842e6831a8ecb 0x3d3c492831b99e6)) (q (w 0xcd43ea8857027e 0xe443c1c2390de6 0x1d944488a6d06ba 0x1972336c66d10c6) (w 0xd741c682cf1c2a 0x1a1c43187830d46 0x19b435c889110d2 0x20fc3a788608ecb)))) (q (q (q (w 0x19b435c88690eca 0x1404396466d90c6 0x1d961ec8b628e5b 0x62404a812701c1) (w 0x38642d818d145a 0x2f923c1c5811691 0xd8456548e38d12 0x66c0e7490586be)) (q (w 0x2db40ec87b4926f 0x26e60cd8dc2930f 0x6124f7c2d90cc5 0x7640bf4a019282) (w 0x29d60ec817c9473 0x205a324cd050c91 0x59c27f4ab582be 0x2b8e03786c295a3))) (q (q (w 0x2d567b88b2380f6 0x137421f83fd0761 0x6840cb854c96c7 0x23440b8e2b0396) (w 0x11041f280ef0132 0x155c56f886a81df 0x119c24e885f0b22 0x110429684791b86)) (q (w 0x2b7e1f28af110ba 0x1ac43108e150cb5 0x16442ab886b06ee 0x217456f853f10be) (w 0xf94296847915e2 0x26c5a24adf90d2 0x2dfc26984f49707 0x2e3656f844107ca))))) (q (q (q (q (w 0xc9c19287131be1 0x167c5c884009727 0x215a5c6c441171a 0x4d409f81d106de) (w 0x13c423487b51dea 0x151c29f87f31b86 0x2e3442e844107ca 0x2e5656f885b0faa)) (q (w 0x35ac43583771ef9 0x2e3442e8b9510be 0x21a422083e50a5a 0x10025c6cadf10b6) (w 0xb6c7c84b958882 0x19e4344868b05aa 0x218430489e30cc6 0x113c23c82db90ca))) (q (q (w 0x14b45ca84a50f6a 0x2e5656f885b10d2 0x2d40d88e2b0395 0x2fd654180f0973b) (w 0x35ac43589d9173a 0x217c42d852d1022 0x79c077846908ce 0x2b7c5ca84bd063a)) (q (w 0x21a41f28b8d0882 0x3bc658885c81df 0x11041f28b9516fe 0x1b72077cb8d15be) (w 0x2e360778adf8a7e 0x1fcc0ea88fd0fa9 0x351c3ea48fd8a86 0x118c2538cb10f6a)))) (q (q (q (w 0x217c1f2852d08f2 0x16625cac0ef171a 0x11e45ca8dc311fa 0x217c22083e50a5a) (w 0x2d2443548fd971a 0x16445cec557172b 0x14b423c88fd10ba 0x2e3442f80ef07ca)) (q (w 0x55428584f881df 0x384c35848fd87ca 0x2fee2a18dc2971b 0x7543da87f30942) (w 0x14b423c85991c96 0x21a447e87d50882 0x217c24e84009857 0x217a200c4411856))) (q (q (w 0x12e425a87b51a8e 0x11e447e87d50802 0x32c0e544018a5a 0x2fea47ecc2300c2) (w 0x7643f987b5094e 0x11e42cc844103aa 0x23f427b4bfb8a5a 0x3bc1f2850502aa)) (q (w 0x129c6e185270802 0x23f65fd87d50882 0x23f425f84631961 0xf942c38bfb0faa) (w 0x1cb225fc4010882 0x12fe25f885f0b46 0x224468a8cc50cc1 0x370c7bd88eb10d6)))))) (q (q (q (q (q (w 0x110423c85a30a7e 0x218c20084bf10d2 0x2dfc27a472d81de 0x12fc22083e50e5a) (w 0xa84482472d8802 0x1092475cbbb1a2a 0x59419e81b11706 0x2a0c5f581cf02be)) (q (w 0x21ac4ec837709fe 0x1414568885711d6 0x119c234831d034a 0x167c0f384bd16fe) (w 0x100425f88690e5a 0xf9423c881110ca 0xc7607788630882 0x5ac3da805517e9))) (q (q (w 0x1006408816d03b2 0x8441948b0104dd 0x1444514426f8de6 0x7c1378beb03ce) (w 0xc1420087d51c56 0x69442e881110ae 0x6c44e2813510be 0x7440e7810d0332)) (q (w 0x1664233846906ee 0x151c2a1885f1b86 0x11041f2852d08f2 0x218c328869b063a) (w 0xddc62441e781de 0x11042d1853f1b86 0x149c1bb8b8c84df 0xf940f3826f0a9a)))) (q (q (q (w 0x79e32880ef0882 0x215c09a8f070de5 0x261c6b681cd0faa 0x18843338527072a) (w 0x1ad462486af1b86 0x2b7c42f859906ee 0x14b423c81e710d2 0x3bc431844107ca)) (q (w 0x198416a8cd883cf 0xd443da89fd0c1a 0x1fcc27888691122 0x217c2a3853f15be) (w 0x1a1c6ae82a11ad2 0xc7442e81e710d6 0x11e443280ef10c6 0x9c0bf40ef8a5a))) (q (q (w 0x742013c07301ca 0x1d3479440e588d2 0x9be5818ba683cf 0x370a18ec19b0fe5) (w 0x17421f2c5790afe 0x100633f84f50766 0x254a25fc1351681 0x2a0c55b4527896e)) (q (w 0x167e05a8e728a9b 0x49c40b45a3813a 0x1cb678b86a48ccf 0x11ec350845907d5) (w 0x12c1e344598ab2 0x16421e3c3eb07e6 0x2872475c55908f6 0x23841a086991c22))))) (q (q (q (q (w 0x26c55748fd8d0e 0xcec523885e920b 0x3dc23c8086930f 0x217461d87b505fa) (w 0x5b411c8505120e 0x215c114886300b6 0xfec0498987044a 0xcec500405b8676)) (q (w 0x16e02d805f0126 0xfee19d89411921 0xcec007888304d5 0x29f2441c05b0126) (w 0x182429c82fd134a 0x218442d8c3b0f6a 0x330443488830bd6 0xfec02d80930676))) (q (q (w 0xe5c33480f89107 0xf842f782070552 0x1ed417e826b04c6 0x24c19d800f1876) (w 0x16e44183fb00b6 0x241c154ce2b0319 0x24c19d800f00b6 0x16bc07785aa80b7)) (q (w 0x217c28782a887f7 0x24c19d800f00b6 0x19dc35a864e80b7 0xddc55242a98ce2) (w 0x7643da858102ca 0x193e1ec84fa8bdf 0x3c1414b8ab115d1 0x193c4318b6b1a72)))) (q (q (q (w 0x13dc2a7868f05f2 0xa5e042886502ca 0x21a417e84b301ed 0x23c75782091836) (w 0x218c17c87b50196 0x13dc327854f07ca 0xa5e14b883f02ca 0xf940ea831d0395)) (q (w 0x11e425985971b86 0xc7617c87b501ee 0x1fcc20d81d50a6d 0x2a6405b807b0d9a) (w 0x11e41ae837307e2 0x219407880f703a2 0x3bb43da46699022 0x15643fb88570cd2))) (q (q (w 0xecc022854f0aa6 0xc74030805900ba 0x16402e83d705fe 0x33244b8431d80c2) (w 0x1fdc42b85d71f5a 0xc744348891091e 0xf6443183b310ca 0x1ed418180f6863b)) (q (w 0x265c23c849110d2 0xc7441f808507e2 0xc7602c805d0766 0xc7a334c1610661) (w 0xc2457a810f0a52 0x13741d588110c92 0x140c4a146498a06 0x28c2441c85b02ca))))))))) (q (q (q (q (q (q (q (q (w 0xf9427c4943825e 0xbb407a49718a0a 0x43c434819f0386 0x49c50e85910ca6) (w 0x26427c88170a9e 0x1fcc61d87b5011a 0x35744b8854b0896 0x244c077852d1022)) (q (w 0x26628284df02aa 0x16cc2ea83b30611 0x205c431821110c2 0x2ac0508cc7107e) (w 0x141404c885b1106 0x283a184c85702aa 0x49c3248309066e 0x2ac0508cc7102e))) (q (q (w 0xc26282885b1106 0xe7427d83b307dd 0x16427d444b89ba 0x250c2258127102e) (w 0x142442f83090132 0x2660aa80670a0a 0x15b4184c6b707f5 0x137c34d89128c93)) (q (w 0x295a489c1550a0a 0x30ec2c887b508f2 0x49c79385391106 0x15bc42f81871282) (w 0x55404c85050a9e 0x250e0aa850509f2 0x61a4b8c12d030d 0xb2c43049879282)))) (q (q (q (w 0x2642828865130e 0x21ac4a1886902aa 0x4c475b40999226 0x250e0b2864e9227) (w 0x14b42a589b10fe5 0x2643ea83e5134b 0x18d442f49b18a9e 0x2ad2292c5251362)) (q (w 0x67c548463582ca 0x123c1808868833f 0xfac4d8c0f9107e 0x112c1d98067010a) (w 0x2ce43da863509f6 0x11241d783ab10b6 0x217c26e839d087e 0x15bc1f280990faa))) (q (q (w 0xc0c07c444b8a4a 0x1ed423c89b08a4b 0x216c59c83eb131a 0x18d401b803d075a) (w 0xe7427a84f90766 0x112c04c87d510be 0x16540ea88fc807b 0xca41868efc9363)) (q (w 0x154c6358a6d064a 0x26c42ac89d99362 0xa84309816710ae 0x13e44308d5d026a) (w 0x217c01e84dd0a5a 0x112c04c87d510ca 0x283e4f18860807b 0x1a1c51086b910d2))))) (q (q (q (q (w 0x291e37086a29463 0xf429680ef1461 0x14ac086842a9463 0xfaa52bc31f075a) (w 0xecc52b885b181e 0x13d41ce84f91852 0x204401e8a3109ba 0xebc31a403d8896)) (q (w 0xf422584f909ba 0x1b6e4ec86da9463 0x1fcc4d2855906b2 0x14b42a2854b10be) (w 0x10c427c81351462 0x1f54432844b007a 0x4d436d403d8132 0x2cc42a784f910ca))) (q (q (w 0x1a1c0ea83590b2a 0x15142a5885f0fe6 0x10c404c87d50a5a 0x219462f89b08897) (w 0xa5a36dc0990faa 0x1fcc4898883063a 0x2643ea803d0a72 0x31fc1b142978db6)) (q (w 0x1a9450e82bd063b 0x1b6e3af87430d0e 0x13e42a789b10a5e 0x1f542188865052e) (w 0x244a14bc85f0132 0x75443187f30c9e 0x1a1c14b8b310cde 0x217c04c87d5007a)))) (q (q (q (w 0x82452e42979246 0x269635c824e9247 0x35424ecc1651225 0xb2c4348a31895e) (w 0x1fcc430844b10ca 0x112e01e829713b2 0x1f540ea89d90fe5 0x14e44d849d98132)) (q (w 0x217c4ec8178955f 0x1f5414b81350896 0xa5e01e81110132 0x370c225c543134d) (w 0x59427b83d7134f 0xa5c01e891307ca 0x2ad609a84f893b3 0x1f543f981d502f2))) (q (q (w 0x26401e89d90222 0x370a4ecc29707ca 0x35422b5c5650ad6 0x1ed427880d30186) (w 0x5e40bd81d300ce 0x30e08880990faa 0x13dc23789e10691 0x370c0d280c3026a)) (q (w 0x276442f856b007a 0x341c08440c3852e 0x2ab4434434989ee 0xd241d986b910c6) (w 0xa5c2b5803d0b4e 0x2640d288610a7e 0x276442f80c30582 0xd2616588688583)))))) (q (q (q (q (q (w 0x218443282c1096a 0xfc2160c9d910be 0x74c040817716e2 0x5de23c84bb0f6a) (w 0x5dc2d3c6b90b4d 0xb0442d82cb10d2 0x2194061853f10c2 0xf408880990faa)) (q (w 0xa5c4ec885f0ad6 0x1fcc61489128187 0x276442f856b0186 0x72a01ec03d052e) (w 0x32c55f80651bca 0x6fc078406582ca 0x18d405a81b705fa 0x2044032891309fe))) (q (q (w 0x17a4113826680cb 0x1f540ea8cac8187 0xf4280885f0132 0x205c0ff804282ef) (w 0x275c55f80b71226 0xa5e408821302ce 0x192160c5431c99 0x34c07980ef08c6)) (q (w 0x1ed403382c11b86 0x1f54281885b0102 0x5dc3f9803d0132 0x205c1eb80648ad7) (w 0x34c0e581970362 0x1ed405a863500ce 0xf4281885b0102 0x15ac4d380990faa)))) (q (q (q (w 0x72a2b5c1770fe6 0x59406583d71372 0x15ac26a891300ca 0x216c03380810f6a) (w 0xf404c87d50a06 0x5ea032c1770fe6 0x140c42d80651ede 0x19601e80990faa)) (q (w 0x2145978b8502f5 0x2643ea8065107e 0x19601e850310b6 0x5ec05a806701e5) (w 0x3d8a0bbc1350c6a 0x205c05a80311732 0x13fc0cb819907ae 0x204406981770396))) (q (q (w 0x11e44d380990faa 0x12443da848f10d2 0x216c280885f00ca 0x30a0bbc03d0a06) (w 0x34c40b83dd0076 0xc0407c80f70196 0x17a46418e5e8077 0xec56840c3844e)) (q (w 0x1b0c54280fb10ae 0x20fc023806700f6 0x3a5c0bc817f0ec6 0x5dc3f981d5153e) (w 0x11e404c87d510ca 0x123c434847b090a 0x217c03284910f6a 0xf4281885b0a02))))) (q (q (q (q (w 0x5f457187628077 0x1fcc0ea8113153e 0x11e4242847b120a 0x2dda032c01f10ca) (w 0x44c29b859716aa 0x2d146e1417783aa 0x5dc3f980b50582 0x44443282fd00ca)) (q (w 0xec31a809b026a 0x140c42d850110be 0x19604c87d5007a 0x3b2a0bbc1d91865) (w 0x1aea26ac3291532 0x73c0cc8a8316a6 0x370c06984d506ba 0x1fcc05a82c11466))) (q (q (w 0x20fc19e89c303aa 0x7c0bb87b500ca 0x13cc568863510ae 0x2643ea8811026a) (w 0x444281885b0d36 0xf4280885f0076 0x73406989b880cb 0x3bc07a44d583a2)) (q (w 0x2dc0da81bd0382 0x13541b483731506 0x70640881d50fe6 0x84c26880b70379) (w 0xd7454c8857052e 0x270c41f881109aa 0x1bc55387f300ce 0x1ed40e08f8102fa)))) (q (q (q (w 0x194281885b02ee 0xf4280885f0222 0xa5e01d80990faa 0x1b0c268cb771631) (w 0x1bc14b81130a6e 0x1ed40e08f8102fa 0x2643ea886502ee 0xec088850310b6)) (q (w 0x19401e850110be 0x6860d08a90852f 0x20fc12385bb1ab9 0x370c0d088170186) (w 0x21a452e886307aa 0x2b4424785890166 0x13c42b83f107de 0x1b0c54280451b4a))) (q (q (w 0x20444328b770e9a 0x364407e80650222 0x1f5414b816f02e2 0x140442f803b0132) (w 0x68601e850310b6 0x2643ea8865155d 0x15ae01e850110be 0x1b0c3da804f1cc1)) (q (w 0x4642b58b770342 0x5c46c880fd10ca 0x2643ea829702de 0x216c280885f0076) (w 0x13120d0c03d0a06 0x124459c83f1009e 0xd744a78762920b 0xfc437184d508f6))))))) (q (q (q (q (q (q (w 0x2194000804f0246 0x1b8e3f980fd02e2 0x1b8c2628b6707dd 0x36440d089050f6a) (w 0x19414b817102de 0x216c04c87d50076 0xf4280885f0a06 0x152c08881bc8077)) (q (w 0x19601d87f30172 0x2a6a0d0c54b172d 0x1a1c1a88d5d0622 0xfc41f785890752) (w 0x15ac542804f16ea 0x1d84361806f02fa 0x46454f84d10e9a 0x219403281d50226))) (q (q (w 0x216c04c87d509be 0xf4280885f0a06 0x1f52032c03b0862 0x2c8c08cc09902fe) (w 0x2643ea886516ee 0x140442f850310b6 0xa5e01d8431007a 0x219414b8b231631)) (q (w 0x75408c850310b6 0x1f5401e850110be 0x134214bc0650132 0x10c4281885b10ca) (w 0x140442f81d50076 0xc4604c87d5007a 0x2182262c3351e39 0x13461d988631bce)))) (q (q (q (w 0x218440b80c30691 0x215c56884d107b2 0x1c540bc8135026e 0x1bc14b80fb0622) (w 0x75474b883f0232 0x2643ea881110ca 0x140442f850310b6 0x682032c065007a)) (q (w 0x1fcc1ec80c39226 0x2a0a08cc03b00ca 0x16407881cb0332 0x13cc08c83dd00ba) (w 0x107401e85031022 0xec03287f30172 0x13fc0b280c28233 0xec03287f30232))) (q (q (w 0x7640408e428077 0x2643ea803b0f6a 0x140442f850310b6 0x244c5cb403b807a) (w 0x30e06580f480cb 0x1fcc05c811980ca 0x21942968303155e 0x153c3ea82f90f6a)) (q (w 0x11e401d83e50132 0x140442f848f10d2 0x26c401e850310b6 0x217c04c87d510ca) (w 0xec2a7803d0a02 0x12cc1818118852f 0x266454141198172 0x6ec0e28c968623))))) (q (q (q (q (w 0x2e408c88110622 0x16440ea852d0fe6 0x1ed41f282970b2e 0x217c01d854f05f2) (w 0xf4281850110b6 0xee04c87d50d36 0x192201ec9130379 0xec43581198a02)) (q (w 0x21ac2f7803c8377 0x1f540dd885f0076 0x18d40e0403d8132 0x160401e80b9016a) (w 0x6ec42f85ef1226 0xec43580990faa 0x7643da81d50fe6 0x2643ea81bb10be))) (q (q (w 0x70629c87f2807b 0x244c26e83ab14ad 0x140c57a888309ea 0xa6a0e2c81107c2) (w 0x1ad4434848f0c12 0xec435891510c2 0x71442d81bb10be 0xa5e35a8b24838b)) (q (w 0x217c0e085810389 0x14b401d886b0376 0x7160b28c368383 0x17721a4cb230ec5) (w 0x95c35d43e58a7e 0x3e2467042579496 0x2362268c5b3160a 0x5540c644f3823a)))) (q (q (q (w 0x11462288ee48ad7 0x3a1a2eec5571939 0x24ca2f7c4c90996 0x1b8e4e3811d0046) (w 0x2142441c4ad11d1 0x7221b4ca8306d2 0x66419982c7858e 0x306060817a90a3)) (q (w 0x23663ee811b0ff5 0x24166ae88151b39 0x16ec74e8ba50165 0x2eb214fc02f053e) (w 0xaf46a645bb8b8e 0x3354470872d18fe 0x13e2489c6870ab6 0x941d2491582ce))) (q (q (w 0x13a433f8dd0934f 0x162c0be49b989de 0x1e424ebc13913e2 0x1c41c47918442) (w 0x292e1b7832c93b3 0xe32528c16914a1 0x109252bc33706e2 0x373a548c127025e)) (q (w 0x161254dc53f0a8a 0x68c39b81cb1232 0xe6c215839901b6 0x4b454880a70f22) (w 0x6240c68a2d024e 0xa0c2888c571682 0x62a053ce75050e 0xd0470740db8a22)))))) (q (q (q (q (q (w 0xad433d86990317 0x4fc63a8b7309d6 0x12c02489c08347 0xf147978df08397) (w 0x218456488688507 0x161608d8cb4850f 0x24661d18f3707e5 0x2d724e0c6831ba5)) (q (w 0x1e00388390bce 0x20e652e8c5b1205 0xca47c0805111c9 0x239609f8a771c2e) (w 0x16542cb852f1909 0x37c41934a9f99b6 0x30943584aad864a 0xe8470c4aaf8cf2))) (q (q (w 0x1c9421a86c91aba 0xc8a1d0c6311422 0x138c18689930b96 0x2a5c34e855b0742) (w 0xc141dc85fd11c2 0x236c26483a08d3b 0x1a741af869f17de 0xc162fe83b9060a)) (q (w 0x115430c83a307d5 0x1a762fe875f03c6 0x1c9434e840f1ab5 0x264e2fe87270f32) (w 0x1d7c22a89191e51 0x1b244c98d5d086a 0x23841b087250ea2 0x17f40a184e30742)))) (q (q (q (w 0x10dc65143a18996 0x1b0a48cc4351aba 0x24d434e84551b92 0x13bc27484c90996) (w 0x1c8466c8799143a 0x287234ec7250e4e 0x73a4c9c8e1057a 0x54c76a4abf8332)) (q (w 0x2b8e18880f895bf 0x190258ccb5d13b1 0x2f744ec46418d6a 0x1cae0ad872a964b) (w 0x25c25aac1671e39 0x3b844ec49718a1e 0x11d62c1847496bb 0xa0a0c5c5fb0315))) (q (q (w 0x17f45ac428380a2 0x2d9e2178db696b3 0x3925b5c3b51869 0x45474c40e588ca) (w 0x3060b680c096e3 0x3ae25bfcc211781 0x2144d9446988d2 0x1b6e59086da9367)) (q (w 0x24c2203cac3080d 0xcd41324b838252 0x1ae42d64b8585fe 0x2e663598ef0971b) (w 0x65c5d2c0130f21 0x1dcc3424ba78336 0x156c396477391a2 0x234663287a30836))))) (q (q (q (q (w 0x34bc34a853d1ab9 0x1a5638f87790836 0x2eb66ae835919f5 0x2f061cd8bc70f49) (w 0x2fe05f861b0899 0x9125e3c68713c5 0x11545ac4afd95fa 0x164450882bd0ca6)) (q (w 0xc925eec8e1143a 0x220a5fac3430682 0x15b461448838172 0x15bc4f68a2097f7) (w 0xfde22b83f693db 0x28724aec43912b9 0x2b4a60dc45508a6 0x1a645fa82a10c1a))) (q (q (w 0xad415e85d695a7 0xfc405983ee984b 0x30ce2bd8e8e9857 0x4aa54ec5691539) (w 0x151c601412b8142 0x66c2a0852a986b 0x24962e789248a83 0x30de09f8f4f0aae)) (q (w 0xe4261dc8ef1695 0x15ec3564c4f86e2 0x317e2f383de98b7 0x2c4a0e5c0470395) (w 0x340c2984b138d6a 0x14c655386c30d9a 0x31960bc8f0f02fd 0x154420d8a89145d)))) (q (q (q (w 0x24e2517cd9b0aaa 0x63443380a704a2 0x215c0a986b5066e 0x29e42d89071022) (w 0x3bc2068c5f0809 0x38ac1d680a11a0a 0x218262fc09902a2 0x320e20283b314ba)) (q (w 0x2d7a642c0ef16c5 0x34e412488630412 0x7dc1014b5f80ce 0x91c6c78a8b16de) (w 0x179c58942038422 0xb3c168820310c6 0x1a6c328809910ba 0x218464280a716be))) (q (q (w 0x20fc40b80fb024e 0x2ac05080951f0a 0x80e42d890700ce 0x23da5afc12d031d) (w 0x14345b7c3fb134a 0x69c47e4c858d72 0x155c2978d170b2a 0x321e2ab8992834f)) (q (w 0x32462d98a11148d 0xc2649c09910b9 0x34c31a8abf1506 0x16041bb8dc309aa) (w 0x3bc2a585430f6a 0x1f54408803d03b2 0x1fcc01d886b0132 0xf604c87d503aa)))))))) (q (q (q (q (q (w 0x25fc434803b1729 0xf401d886b0b02 0x36543d144d58382 0x240c52e82a117ea) (w 0x215c4f186991072 0xddc0b38aaf10c2 0x2bd409a81c110ca 0x21ac28184f50766)) (q (w 0x216c57888630076 0x16542cc845309aa 0xec43581c10b02 0x2964330403d807a) (w 0x75409144538b22 0x1b3437480eb1cf6 0x3edc59f86631512 0xa1a26ac8650c12))) (q (q (w 0x3c6479d867f073a 0x14b429c852f0fe6 0x216c240848b10ca 0x3c62143c869091e) (w 0xa1c34c867b0d12 0x198c247848b0902 0x3cd2143c86910ca 0x221443046358cfe)) (q (w 0x2fe442b89c50c42 0x21ac2a787d50772 0x12141f84b958aae 0x1e6c3ce87231646) (w 0x15542a88b950c6a 0x20ac1dc88650aae 0x163c4d846358faa 0xb44dc86391d2e)))) (q (q (q (w 0x2f941f787150f42 0x26cc15c87630ebe 0x4fc2e88451090a 0x2f5c33f84c918e2) (w 0x219431a88db09de 0x1b6a31ac3b90faa 0x132448c8f4f0c5e 0x26c633f83b90ba2)) (q (w 0x1c8c5918ec907e1 0x18e631c879b0f3a 0x1b043898dd91321 0xfc4597802500de) (w 0x1acc31c84551f3e 0x21a443289b110d6 0xae426584c910be 0x19fc1dc85d50ba2))) (q (q (w 0x93c44083fa9363 0xc2442f43fb8d66 0x1a243f682588613 0x182453e89e303ee) (w 0xf9c62985de9103 0x18b43354b958766 0x1d243a686c7199a 0x7dc3458259074a)) (q (w 0x182453e89e303e2 0x6b4553462d881e 0x6b60fb824102fe 0x267c6328753134d) (w 0x13a2579ce7b15e6 0x377433f81ad03c2 0x39ec4138af30b7a 0x2cec31681c110ba))))) (q (q (q (q (w 0x7063048865081e 0x198c6d481ad1ab9 0x1b343d1841b05c2 0x18244328827102a) (w 0x198a0d6ce7b03ee 0x35e4120872305c2 0x1d5c09c89f102fa 0x39ec0d683c519ae)) (q (w 0x7dc0e0860910ca 0x21ac2b6885e835b 0x103e01d8af1007a 0x209c4f88d791a45) (w 0x29f46ee8b1f15e6 0x21940e08e7b035a 0x103c42e83e10c12 0x282c43541ad90c6))) (q (q (w 0x28bc165885f0383 0x219473d8da1166a 0x2140be860915d6 0x103e0d6885b1d2e) (w 0xf44358caf10bd 0x4d4207885d0076 0x6b442d808502fa 0x103e0dd885e835b)) (q (w 0x275c71d45bd807a 0x27bc32f83b5068e 0x21424789971e1a 0x18b63048fb710ca) (w 0x1e4463a8e9f10ad 0x2b2c4e58ea50682 0x1fcc2de885d10ca 0x2cd659d84e893af)))) (q (w 0xd1c296858b13ad 0x218c32882d305b2 0x216c0ec87b50c12 0x16f442e81d50c5a) (w 0x16344f8462d835a 0x1824316866309aa 0x13560d685bd10ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,127007083225214),(4,123709488177287),(5,17114734737),(6,17047003262),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,2951623180726640427013),(24,936845489248256133),(28,8117486221324723634320),(29,14429446196),(30,14429200436),(31,972870439318790277),(32,105007051874326),(45,92919001309236),(49,8781695141207252517064),(50,8117490716677208326196),(58,486444288650149893),(67,255041945181172799619350069264),(68,21761550277852453192908804),(76,14429659188),(83,9408924929219539419188),(89,1459221260285812740),(95,72845898136035275568423069),(96,7379454313387733991444),(97,936845489248239751),(99,1143998427991883804),(100,1216014784571498502),(104,792729751416569992),(109,905324690440110213),(112,65288783350142314492788788),(113,38085074311361462079471638),(114,114912858194070),(117,391835709247488007),(119,14832771124),(132,702645114888167556),(133,10939588632),(140,140202833797172),(143,262473815661025964751375802374),(149,7969898749689559433349),(153,9408920467961378431145),(187,436889297707253777),(193,65591236260552650184065161),(197,490926997489696796),(206,999920078253432979),(207,118210050556051),(208,112710479151249),(209,262471701479854315034418315289),(211,4685950429615148949556),(214,34155917994796463352447001),(217,1035950524204638342),(221,15101255732),(224,15100526644),(226,122060220784775),(227,262459913014073372169189081092),(229,47832446869511),(239,1010191112170172821290177101856),(240,62128782958640),(241,572019280922140745),(242,72846303995927891519742044),(243,14647165198473687015494),(254,10773348923201055662084),(256,32038563600349103835521046),(257,9408924929223901642804),(258,11275640964),(259,11544076420),(265,67103315912816914985099409),(268,262460819745340580137078677510),(269,10847144907794660253702),(270,10847144912193109417990),(272,80273342496881),(273,1013428677844263047),(278,831929559901807477600748306448),(280,819750800968704134),(281,122060220342422),(282,1035923583082487942),(283,1035927981531652230),(294,4649056918375233847318),(295,1153054010859258061),(296,126455716831369),(297,127008023060663),(299,72543814146978023403102353),(300,8255217732),(302,680112820079484981),(303,8597119588787312271502),(311,463924641380319239),(312,9408924972109419585698),(315,2150187981331801415933833607741446),(318,131399223705680),(320,1806001728584532012),(321,30830486416546752706707495),(323,4868157147173182930398330646593584),(324,1033125766064871882756),(326,123616465476733266517180420),(327,14429905062),(328,86321998757981),(329,102266259734690),(331,1148550411634589886),(333,1148539958354346064),(335,504463087085592613),(337,123708212748441),(339,9445818464106941382860),(340,596758434119235748101247860910),(347,30239925592079),(349,1013431975909335197),(352,120407060545676),(353,508962286787174420),(355,7600914334117092573328),(356,9372026980913873797318),(357,572019282197389341),(365,34155548965353692785442833),(368,6778658893),(369,7416280248647771258932),(374,132503634845858),(375,8892168410377017901201),(380,436900845800595473),(386,38387490413867435091746860),(388,1148539965266460724),(392,8117364618637226418316),(397,314470019238983161108970790934),(398,11732701239713225687086),(399,8043748802220925706402),(419,3984911079677370925084),(420,262470492037476336639267717129),(422,1080948033208762480),(435,140749770662050),(436,6530877071554545590414),(437,140200551743650),(438,101167352086678),(441,12819202210),(442,110621398472192531379150926),(446,1148539963320803478),(447,105015642783906),(448,9408668240540165521570),(450,549493036447842323),(451,441403896880578610),(452,141299526541478),(460,887298196832829572),(461,896305396087570564),(464,172881887259910546130521132143565118734359),(467,17614299407966004495187798652459606020),(472,112163609419908),(483,98531217821736868141146180),(485,1085494517682479270),(493,963883583378350214),(494,1035941177416278150),(495,1035945575865442438),(498,123709890871348),(507,8523472967),(508,8560329633398039961625),(509,1148550411231887412),(511,132506252140713),(512,8191327264451435749459),(515,4538407999473346576412),(519,14429192244),(525,1837526928123871308),(527,923326993851793540),(529,140203706269759),(530,932334193106534532),(532,72846267147480135132151849),(533,986377388634980484),(534,17114259609),(535,119860593524899),(538,51132458672198),(542,454893802491289620),(549,14899962013),(552,56630687965263),(553,77076031272140709898616880),(556,4686022487208381456452),(557,38387453479846891496267846),(559,7933005284632488460420),(560,463926291520200745),(564,517521505343009488080813179037),(565,1013430327178879126),(570,140201625632918),(571,1085494518219399313),(589,277330608876325199904686833680),(607,127008023060503),(609,1013430327178879111),(610,12282306710),(611,900803498021822473),(615,1837518131762454546),(616,17614360282420730606039432969257631748),(618,34155917994821203102343193),(620,2555860940669245102572236379209772),(621,4169401060405856100425),(632,1013429776952729652),(633,1769943792292634630),(638,999917878962102407),(644,15101255833),(654,69824827506767),(655,1801492083522560018),(656,328793011515498503),(658,1085481869137510536),(659,9445881507353825190033),(664,153825244086817491713318163481778037243908),(665,1148550411634614494),(667,436891499951816733),(672,123709958086813),(676,8302034751047589240989),(678,62871559048836949994512517),(693,972895729361297544),(706,238706724847099912),(713,53332622925856),(719,7637857356362250518661),(721,932355634321563781),(723,8892344075504718643408),(730,213861857525859),(733,2555860939762476901350322098241609),(734,1761332),(750,572010484829118496),(753,9408924972108949561510),(759,18777495591306578706265261281877762054),(764,508960090515800137),(769,1148550411231920273),(770,88859811120683203371794438),(776,8032148673972105493696688813457449),(780,13429734148748914294828),(782,16108069036),(783,15906472108),(794,45943313679952513350574132),(795,13503521126143398363182),(796,171520924371703910905134335326792523653138),(797,13503584176538181550126),(800,17114734799),(804,1148541614534877236),(805,131957436235919),(806,67625804152854),(807,1040450275608019079),(811,123709890871459),(812,684576283170218008),(815,4169450593401734242312),(819,689132665597624372),(820,968375087236694163),(821,62129789771824),(822,8560325201819108827188),(823,572024229798355023),(838,809651173256853063110543130700),(839,69825297080375),(840,999917878961782916),(842,2576145826152717039800105996599342),(846,21103705478201922783735284258954395692),(862,213856219611140),(863,999903581418209427),(864,216055242866692),(865,218254266122244),(866,9445768898119539810472),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,14647264289761727758386),(874,3252489),(875,1085491220020134033),(876,3350793),(877,4685896382570457301046),(878,1085491219885858868),(879,3318031),(880,56631426015279),(881,247727118711201797),(883,3318037),(884,3350805),(885,3186967),(887,3252503),(888,3173083187703512612868),(889,101715093651496),(890,3350807),(891,3219739),(894,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(906,3252519),(907,3285287),(909,3350823),(910,1769972931565568044),(911,1751958535203831884),(912,1783483730447679532),(913,1769972933713313868),(914,1819512527466643500),(915,1842030525603495980),(917,824242854582845526),(918,110621398517234025747955790),(919,3285297),(921,1806001730732277836),(922,283753167957860360),(923,72846304040972138493558980),(924,3350845),(925,3187007),(930,3350847),(931,12818833518),(933,3219781),(934,3252549),(935,572019281996062761),(936,3318085),(938,7895895594564756512854),(940,3252551),(941,3318087),(943,1824016129241759820),(944,1787978535861379090),(945,1783483732595425356),(946,1040450275608289415),(947,218259904036963),(948,224307217989731),(952,3318097),(953,302088200883787143912926838834),(954,8214690355266556165292223898001429),(955,3318111),(958,3911173669917072728105),(961,17114734807),(963,80273342496875),(964,756685010740740136),(965,80273342496868),(966,900800198816596040),(967,1143994578694602878),(968,131951194325124),(971,2990417),(975,963850593599782998),(978,819735405523927094),(979,1035908187637710950),(980,684627416702812184),(983,463926290647785513),(984,657604719426961424),(988,105015575674934),(995,1765480327390117934),(999,1787970838340345860),(1004,1008886589873487968),(1011,508946893221715985),(1014,32039854985043498058162180),(1015,6013967360491073511444),(1019,12282306695),(1026,123616428434603792144596998),(1029,314468809722701085341483606036),(1031,454892702778163205),(1033,463893304023654407),(1034,59379735519302),(1035,80273342496820),(1036,486444288650321940),(1037,16107003984),(1039,114903864623112),(1041,7895967656007152246870),(1043,47833453633555),(1045,463918595274121235),(1047,62129655382061),(1048,391843405828792327),(1049,140202162569366),(1050,53331481591825),(1051,56628540219439),(1052,110621361578704934185582662),(1053,495452590436966473),(1057,486444289657053225),(1064,62266690315175158296526992),(1068,7268841412844082880644),(1075,1148518521434742934),(1078,70126220897290829648175238),(1085,262474118076966323544475885574),(1088,279806489139372406741433647145),(1089,923348435066822791),(1090,495452590638293065),(1091,756688860038086696),(1092,1013428677374091359),(1093,8892344063958369771673),(1094,1035937871297044532),(1095,14647138180724011745284),(1096,1080990362929848372),(1102,140200014717078),(1109,22542538678277),(1115,70126220505415531538866201),(1120,2324537473808440926213),(1124,26391030702085),(1128,1010197459584191178946355249228),(1130,968375085223297172),(1132,7895909108658213396501),(1133,463922444504809545),(1134,436896998114320454),(1135,463924093772251215),(1136,8523595838),(1137,2494998852950450808498958865997828),(1138,3210012722241076428825),(1139,1148541614803321040),(1140,936859233143586951),(1141,572010485164662857),(1142,463909248217432086),(1143,463922444504735766),(1144,109408320004134),(1145,2576128480483544409433133333757958),(1146,572024230469492798),(1147,123710025072692),(1148,51682885394454),(1149,34088551882774),(1150,4685950427965948330012),(1151,84122774044758),(1152,1013428127551529110),(1153,60480052568134),(1154,21103685195795039621009884146433376300),(1155,119307279859764),(1156,38085074455495893823635532),(1157,977373488384573480),(1158,1148541614937571544),(1159,140202833838296),(1160,119307280056392),(1161,314470623812604960263304233004),(1162,122060287959223),(1163,7181353014),(1164,69824156344390),(1165,140200082071702),(1166,101715093667880),(1167,101708449775640),(1168,1040450275608436886),(1169,91816133959750),(1170,38387195225429858958237718),(1171,101167351906367),(1172,1148536666665328775),(1173,977381184965771318),(1174,28412966620526596182818820),(1175,61662079786373210780573828),(1176,990910679036272788),(1177,30240126828564),(1178,32039854985043497118449708),(1179,999919526551462030),(1180,140754602623152),(1181,140202631938190),(1182,454903698095767557),(1183,17114521753),(1184,84122639171612),(1185,127008090284167),(1186,972890232944042131),(1187,9371959419221404950654),(1188,262474119515960996574936760339),(1189,83570467905560),(1190,981897982156275784),(1191,69825498669118),(1192,855766402572902542),(1193,1153061707440652496),(1194,1153045214363582619),(1195,824242854582845492),(1196,140203907276969),(1197,140202833264782),(1198,67077793226821),(1199,1085478022457639065),(1200,972890232944042132),(1201,65289410539440822966583312),(1202,7969898764532966408337),(1203,7969822188495894020229),(1204,76775054650753708889129102),(1205,277332120402588647808677019694),(1206,391843405828882440),(1207,119860593524836),(1208,1013396238090027144),(1209,1463728159052120140),(1210,572010484829143110),(1211,34088551882790),(1212,9445818456959444811977),(1213,454892702644117542),(1214,1153054008107524258),(1215,508960090381426720),(1216,4685909891719534927897),(1217,83015275585544),(1218,508960090515251217),(1219,7969682573058013298716),(1220,131954817998920),(1221,436871705521209361),(1222,328801260268757017),(1223,67076383940677),(1224,10846928735012546469897),(1225,8523595823),(1226,508960089106333704),(1227,4169401049959085973529),(1228,120958829699212),(1229,8855193813449733382184),(1230,508960089106333764),(1231,22972247214590536647245830),(1232,8523296573793340145704),(1233,508966138299514948),(1234,132506252411085),(1235,1459208065542299657),(1236,17114554525),(1237,900799097895395409),(1238,756683907134595081),(1239,12349530288),(1240,2271884920274767926314481165434905),(1241,31133455808768451700531209),(1242,3800452665382795665449),(1243,7895855029175781105673),(1244,88859848194340626935234600),(1245,15101255830),(1246,81915763957782),(1247,30240126844950),(1248,391853303447052295),(1249,328785314934104086),(1250,140203706269879),(1251,238708374114467845),(1252,122407650351096630683967559),(1253,14765236371),(1254,7674638263315883761806),(1255,122058072834190),(1256,3726571094801937383449),(1257,9371909852130196578344),(1258,86321730322579),(1260,1966243),(1261,828746454008922135),(1262,594278926303840326245927731336),(1263,120960977182868),(1264,122055791108238),(1265,67077793423452),(1266,508950742586228783),(1267,120960775135253),(1268,8302025743849005637831),(1269,1499289),(1270,1153045214162247885),(1271,508966136889843753),(1272,51682885181459),(1273,328789163828887577),(1274,60480052420678),(1275,495452589698629654),(1276,508946894765105169),(1277,1085481871150817416),(1278,572024230469492830),(1279,569520428081633533429688893576),(1280,6789090952340601995292),(1281,1013428677844263110),(1282,1013430327178879174),(1283,972895730301067411),(1284,53332622417945),(1285,2089185),(1286,60480052568102),(1287,67077793349684),(1288,38387490413869084560539692),(1289,56630419439654),(1290,67627347927110),(1291,62129789599789),(1292,1153045214162165961),(1293,1153045214162190431),(1294,8523726942),(1295,140753663099042),(1296,1153045214162247888),(1297,118209782243481),(1298,9445818456959042117839),(1299,69520245219352135804977305),(1300,7969898764533234868357),(1301,3800421132487614603289),(1302,972878684850667653),(1303,15053052129185513529376),(1304,1085491220020125901),(1305,140749837713553),(1306,8781505959783715618961),(1307,70126220757660545743331415),(1308,436862909092601864),(1309,252556090025577527100190015492),(1310,1153022671958851729),(1311,12752216221),(1312,140200082071718),(1313,123709958054038),(1314,120958829699220),(1315,4686022494356817854511),(1316,8855401035659521876039),(1317,12349530278),(1318,508946894630821896),(1319,436889300593090577),(1320,1040449723772100743),(1321,495452589698654246),(1322,53331481927712),(1323,140200014905497),(1324,140200484135007),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,8855121781692070961176),(1329,8781650092015966797969),(1330,792725353370058887),(1331,8855337954475728314409),(1332,1080943082117406761),(1333,101167352037529),(1334,8523726910),(1335,140754602934335),(1336,9445881505698315427862),(1337,9445881505701738938530),(1338,436862909226819592),(1339,391851654649405465),(1340,216195324518277137),(1341,508929300297359377),(1342,59380406648868),(1343,508960089106317320),(1344,262474420308376188456381071364),(1345,102266460979345),(1346,1787959290313760772),(1347,12349472831),(1348,15053052129185513554001),(1349,495452590638030889),(1350,7584178224),(1351,132506252288157),(1352,932334193576419462),(1353,62127776071725),(1354,38085074460002242498510924),(1355,47832917008403),(1356,34088551653395),(1357,1013431426019033128),(1358,140752589643992),(1359,262472608247942953555219284000),(1360,12818825270),(1361,1004359347591520278),(1362,999903580948406407),(1363,1918587496001439842308),(1364,140754603065566),(1365,1148536666665377993),(1366,88859811125191751070040070),(1367,9408839381171007447110),(1368,69822679752751),(1369,391843407506776071),(1370,122060287959063),(1371,7674750854955835465861),(1372,936859235224002695),(1373,17181958320),(1374,65893984345899656180539525),(1375,999903583431532686),(1376,508960090381459488),(1377,7584178256),(1378,463918595878494230),(1379,7932996253789706584092),(1380,62129185767492),(1381,3910970980995202121756),(1382,1080987068220760240),(1383,139648446742581),(1384,122060220711095),(1385,20273019110476276643657962737016995862),(1386,567511831393189932),(1387,990910678700368020),(1388,876636),(1389,118761685852295),(1390,972895730905170070),(1391,118759537975432),(1392,69827176046639),(1393,66498594654008728811045000),(1394,109406776270856),(1395,17114734768),(1396,33853833920188962826453008),(1397,486444287844851717),(1398,15101255863),(1399,277330608654923736974124187664),(1400,127008492937417),(1401,215424539082870763317367087122),(1402,122060220735638),(1403,12282208403),(1404,7181475876),(1405,30239858483222),(1406,2029367053930694230052),(1407,279806489139381418888288976900),(1408,47832447107091),(1409,56631425687559),(1410,56631627227183),(1411,59380540940324),(1412,463924644064911433),(1413,463924644199129120),(1414,454917440850272261),(1415,1824010627858006032),(1416,1085494518219350182),(1417,9408924972660920287408),(1418,59380540940356),(1419,13503584176538181550119),(1420,127558852305022),(1421,1153045214430691535),(1422,12396716470724299653136),(1423,55531578957860),(1424,8523702366),(1425,1787969185918369801),(1426,127555698237603),(1427,140754603065569),(1428,56631627014151),(1429,67627347927078),(1430,72846340826363998915141768),(1431,360328107062009881),(1432,572024229395554336),(1433,436892599463755784),(1434,4169450601101000327247),(1435,108312969494662),(1436,436889300592959505),(1437,62129655373895),(1438,831924723608170158329017245737),(1439,454889953395154949),(1440,127008023060630),(1441,140202162593975),(1442,932341889620869256),(1443,972895723387936791),(1444,17114734814),(1445,314470623664994976676645617668),(1446,572024229395554366),(1447,69826370846779),(1448,1157557605855379484),(1449,1085481321462112396),(1450,14429913271),(1451,277331515939669833294834925612),(1452,33854018585804027250196524),(1453,1148550411634221218),(1454,8781690633209578283134),(1455,972878685119127688),(1456,981902380337037398),(1457,8117540284860613075076),(1458,972895730502393991),(1459,557138912068617926376648736870),(1460,454903699236659205),(1461,436896997912944662),(1462,140753663148177),(1463,1153054010859257908),(1464,29139474259987),(1465,423386197419933721),(1466,14942434715138039472204),(1467,14610393321811267543116),(1468,906210194089666827543604756526),(1469,62129185620016),(1470,1148539964663324862),(1471,69521204589664901388222612),(1472,1787976884513071108),(1473,8117540282665146753171),(1474,8892375579258210533540),(1475,1080983771162443888),(1476,486444291670548557),(1477,7248511067),(1478,1085491220154384592),(1479,118761685901513),(1480,1040455223477985487),(1481,118478493705750165850341382),(1482,589329584920139253104685482025),(1483,990904628500660369),(1484,1148550411634614491),(1485,792713258406576263),(1486,8892330495977970130996),(1487,391853301903335431),(1488,55531914502217),(1489,98531513046213137300832328),(1490,8855419053362740609158),(1491,8855365009064546492550),(1492,17614360175956980570034520299795529732),(1493,56631426162767),(1494,314469414886758323486005493805),(1495,1148538315999994054),(1496,1148550411634417862),(1497,1076486768202145926),(1498,455617248938158362201187606598),(1499,9445746397715736682697),(1500,1153045214162182345),(1501,572019282331623504),(1502,463904850171043881),(1503,756688860172288040),(1504,534855082711522775972787028022),(1505,122060220588185),(1506,508960090515644448),(1507,69826572492892),(1508,508966138030718993),(1509,8486475169636828758150),(1510,972878684850552967),(1511,2150158270771006059676888792612868),(1512,508963389319012425),(1513,972878684850651271),(1514,8486358059002946240680),(1515,463922444504735782),(1516,55617339782617703767531593),(1517,824251100920053800),(1518,2576135919912245884662492646817836),(1519,4685972946511357853718),(1520,508966138030923824),(1521,14647106647829904506884),(1522,2150168177918503742550628840448004),(1523,62129320009796),(1524,17181958328),(1525,855786196131135633),(1526,508946894630887441),(1527,51682885427219),(1528,77380144848953015792959657),(1529,53332421566496),(1530,3959873558),(1531,1013411081496985736),(1532,391858252256043033),(1533,1148541614534877319),(1534,436878302859436054),(1535,549493036112338997),(1536,77380144799411771899830473),(1537,990910678767476869),(1538,1013431976714698905),(1539,9445818456959444811921),(1540,132506654990537),(1541,1148545463832142025),(1542,120411020517526),(1543,1013431976714764369),(1544,9445881514501254799550),(1545,9445881516150522241214),(1546,9445881476563271024692),(1547,972870438513459348),(1548,7416419872881677353108),(1549,8523489359),(1550,262474118076930293647676858374),(1551,9445746394417134690449),(1552,118761685901462),(1553,1035942826683719814),(1554,56629546967087),(1555,1153045214564909213),(1556,122060287959175),(1557,11953940559863398596612),(1558,72846340682231216505757705),(1559,127008492937351),(1560,14610298719827592028177),(1561,1148538314254688406),(1562,1013428676904329349),(1563,38387195238940656766607385),(1564,69521425955105635424600198),(1565,38387527266823185864245252),(1566,262472003637472711597468532780),(1567,1153045214564843677),(1568,140202833838288),(1569,1153054010859258063),(1570,1013430876934627529),(1571,1148541614803345562),(1572,1153061706366836926),(1573,7674768869354344947848),(1574,8892253978219175354504),(1575,140754602623159),(1576,905324691513876628),(1578,72846340934460285912645768),(1579,7969898764534979698823),(1580,140200014823574),(1581,140754602909886),(1582,1040432130579177619),(1583,72845750553073284728152116),(1584,1787958190802116614),(1585,1153061708313141463),(1586,15089828488004130512916),(1587,423386197419933718),(1588,42540184495352216104079571086688682153),(1589,314468809833471633321831620652),(1590,88859848212345678522023942),(1591,549501282114150470),(1592,29319919473868721944207383),(1593,981897982155882520),(1594,423386197889835033),(1595,104465886920857),(1596,7600914342913118437519),(1597,1080985420429500528),(1598,7305658333200229924999),(1599,8523595835),(1600,69823398966405338145874054),(1601,534852968530378137405414080550),(1602,132506252288052),(1603,69825498636335),(1604,508963389520125993),(1605,436900847075663889),(1606,5192893613644031880426393366282390),(1607,1153054010859290825),(1608,2576168108166914279373718675644460),(1609,10268360756),(1610,62129185718308),(1611,1144046261781381296),(1612,972878135094853780),(1613,436871705521192977),(1615,3468379737510098706453),(1616,11990955663344511213644),(1618,1153061708312854623),(1619,633902376145341804362129260566),(1620,572019281996030039),(1621,69826371133527),(1622,53331682918429),(1623,140202833797270),(1624,122060220711065),(1627,1080973868241920017),(1628,69826572509278),(1629,9445818456959444689053),(1630,110512261243028),(1633,53332421533776),(1636,62127776063527),(1637,62129320009764),(1638,14610330271413866733609),(1640,67077793497165),(1641,84122774044726),(1642,69826371084375),(1644,314468810017979606455237853228),(1645,53332622811168),(1646,6198813155830516449320),(1647,30829305680793252013326340),(1650,11745403012),(1651,3689691126247949647876),(1652,21762140573662811898560516),(1653,508967237542551600),(1654,1008926177124515936),(1655,32039854985043494433767428),(1656,436896997912944708),(1657,495452587550883862),(1658,572013781216305199),(1659,999917878961954963),(1660,454892702778335252),(1661,32040076413534073967443996),(1662,572024230469533775),(1663,486444289657053205),(1664,572004986935435337),(1665,14610298741271156154444),(1666,120959769190533),(1667,8117540284314414530693),(1668,391847256133115929),(1669,144296838845400745107508655620808259977220),(1670,6778798125),(1671,32039854985043496782905388),(1672,990910678700368005),(1673,69825498636350),(1674,69826572509246),(1675,572007736318550042),(1676,32039854985043497118474286),(1677,2150158273491089243907087965470759),(1678,120956816408709),(1679,262474420123940274566078980100),(1680,123314603060307073816019021),(1681,262474119257666047147497807878),(1682,7248511027),(1683,454892702644117512),(1684,972878684850643080),(1685,990904629574475924),(1686,262472305868950137102397931536),(1687,4169455102501000265774),(1688,8486502191785355886792),(1689,1013411081496887429),(1690,3800452665381587591193),(1691,53332622925904),(1692,463901001410486280),(1693,22972247214602081519443974),(1694,262473513614020486333089488900),(1695,1013420429426237573),(1696,140203706294455),(1697,104465954168871),(1698,77380660758732454326886425),(1700,463918595744276548),(1701,328789163828871193),(1702,1652879341253935148),(1703,314467601055266492132563820548),(1704,123709823836368),(1706,34156250045217882449068076),(1707,262472304688200871703444946960),(1708,34155954870293305093595161),(1710,8523710556),(1711,14832099436),(1713,314470321470447075264389660716),(1714,140203907670199),(1715,495452590168531017),(1716,572010485164728400),(1717,4685981954812607651913),(1718,140754602934455),(1719,972878685119127702),(1720,1035941177416278159),(1721,17181958382),(1722,17114734830),(1723,391853304319385607),(1724,7248535643),(1725,32038674262801895154302980),(1727,262460819782234068283491016708),(1728,495452588557656105),(1729,17614360175956980680733000241349074965),(1730,17181311039),(1731,123709488234653),(1732,2576128491667288945098401473675268),(1733,572013783632502857),(1734,277331515939669825596911108140),(1735,463926292795170823),(1736,436891499951816712),(1739,4058770141607484596265),(1740,360328106927792153),(1743,123709756735696),(1744,1842020078028251140),(1745,828762947018981512),(1746,328784215422476295),(1748,906210194089666827543739220009),(1749,12752191537),(1750,1144014920800567422),(1751,855785096552431751),(1752,8523210791),(1753,2150173131189928839054456491794476),(1754,1148540514217672758),(1756,67103315448891719419166745),(1757,66799645494767073151221893),(1758,141304357847136),(1759,121509860581509),(1760,17114734761),(1761,119860593524788),(1762,508946894765039623),(1763,8032114009533614246626035360825368),(1765,7010591503260671254683),(1767,981897982156013608),(1770,56631627382820),(1771,66497635477360091644084278),(1772,77380660758732454125559833),(1773,62129789706288),(1774,62129185521700),(1775,9445881484811152228514),(1776,144128933447737351),(1777,8264848494286016135264),(1778,783720904035377307),(1780,118478530806414892184436742),(1783,508963388110798895),(1784,10847144917140509089798),(1785,10847144930335655264275),(1787,66497930670307865280094356),(1788,8301940157861751627911),(1789,1008906931979452512),(1790,572024230469156911),(1792,67102135280663800927461526),(1793,572019282331172911),(1795,722987208043732522256977526788),(1796,1013430876934627473),(1797,58829375463477),(1798,972878686863958164),(1803,391843406298685460),(1805,572024780225306694),(1806,3431418694817707868166),(1807,689133765109252196),(1808,262472608284899501991146864644),(1809,572024230469533743),(1810,495452590436704303),(1811,508963389318815791),(1813,84122774044724),(1814,279805279438555332391464910852),(1815,59243748473242993550229637),(1816,328776518169952263),(1817,574473699433001609407595872390),(1818,1044962114592628775),(1819,4685981958111746515017),(1820,9408920467961177161878),(1821,17614319690375608294463702585332269060),(1823,463924642386616327),(1824,91812912341014),(1826,567511831393173543),(1827,38085074311361461878095894),(1828,2555846079644604931220195871236118),(1829,508960090381033489),(1832,436865108451426312),(1833,567511831393247278),(1834,567511831393189925),(1835,262474421489161483201370275844),(1836,2150190451166623586725043672072196),(1837,932355635596632200),(1838,15089828479207433445385),(1840,436889300727111688),(1841,963883583378350223),(1842,486447590205202473),(1843,4169401049959085973521),(1845,8892407130847169839230),(1846,1153054008510005405),(1848,752156666665181192),(1849,932355633516216456),(1851,436900846203306001),(1852,972878686863958152),(1853,391835709717291015),(1854,4169401049959085973511),(1855,77077212138522240963813526),(1856,1148544913472348343),(1857,120956816400531),(1858,3210062261837581459476),(1859,18777495598732707600222072007502741510),(1860,328780366661976081),(1861,62129789337645),(1862,311994441502579288907440308268),(1864,238718270792957957),(1865,9408920465212465315952),(1866,274854729019115365490221441030),(1867,328785314934104084),(1870,13429734148748914237484),(1871,1040442027123286151),(1873,727939572700690847966047551493),(1874,120956816334981),(1875,999912929481638033),(1876,114912388489348),(1877,3726683684792017559557),(1878,1769964135472398363),(1880,30830818381368988665061396),(1881,574473998380395573308752715798),(1882,70126220505421030774726681),(1885,65894058146399393546289284),(1886,423386197420032007),(1888,3726571094802407170073),(1889,727939574434689301093657149446),(1890,2951807851951936446485),(1891,1747451636101980164),(1894,8191345273908451582099),(1895,51683154124822),(1896,69825095983126),(1897,571987392802971689),(1899,1008890439170834528),(1901,1076480171736342663),(1903,463901001746030614),(1905,1153054008510062745),(1907,3800421122591875735577),(1909,33853833920188962692194320),(1910,436889300727177233),(1911,887268506998317097),(1913,454917443333464069),(1914,328778717394550801),(1915,2068941968090061800866585428148228),(1916,1076482913400971337),(1917,122106193731488467680346156),(1919,463926293466570784),(1920,15053020599040051101772),(1921,4685981958111478079561),(1922,4685981958111276490793),(1925,515043811359164434478686937128),(1928,238713322386694149),(1929,508963389520404559),(1930,17046528094),(1932,2150187986168168849249794175631432),(1935,158880638222340),(1936,178671847522308),(1937,8043721778971679006760),(1938,572019281995980887),(1940,11953940563712092479558),(1941,2150183035314890539879303909810246),(1942,1842001386330562566),(1944,495452590235639891),(1948,3800421132488487018521),(1949,990902432094724249),(1950,1463717709329129476),(1951,127006345191559),(1952,5192928277475476961859950315208729),(1953,1085487370991116421),(1954,463922444504342535),(1955,495452589698260999),(1956,4058747614811174461495),(1957,100616656568359),(1958,4685972942114318180374),(1959,4685936913317299150873),(1960,1153045213625311389),(1961,104465954054289),(1962,10847185470978571689990),(1963,1033125767164584837124),(1965,123709958054086),(1966,1040449724912836774),(1967,131948576776265),(1968,118761685434439),(1970,7181492262),(1971,8486470657789723353222),(1972,7181492294),(1973,8052379073469495423900540716916757),(1974,495452590638030895),(1976,67103315448891718815129608),(1977,1153061707440677047),(1978,123709488226505),(1979,3726571094802340061209),(1980,55617081717384836699832340),(1981,8486484173537817460935),(1983,7932987261437885997188),(1984,17593863946245),(1986,689126064366452752),(1989,67103352950414751847989380),(1990,554004883889045550),(1991,279807093676060184251115978796),(1993,1044962120633180246),(1994,463926289976598566),(1995,633902376145341799963143225382),(1997,31133308234815862628343847),(1998,463914747386470468),(2000,495452588758982663),(2001,702641815212294197),(2004,69826371051599),(2005,423386199030833174),(2006,69826370822199),(2009,923348437684166809),(2011,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b64f188e31101 0x1b2412487191ea9 0x13ac0278173027e 0x6ac67d851b102a) (w 0x198c17084550c5a 0x18244328b3f0cd6 0x16f442e89f109aa 0x31fc56541ab835a)) (q (w 0x282c435862d8596 0x21940d582d305b2 0x6ae3ea84d510be 0xfcc42d84b70575) (w 0x2c7c170895d0482 0xb2c2ae87f319f6 0x217c43286871aba 0x1ed43048d790a9e))) (q (q (w 0x21740e0824185ba 0x1f5426a885f0b7a 0x2e5448241c18356 0x17dc0f882b9162e) (w 0x8e41f08d4b13e6 0xb8433586210ca2 0x33ea25bc6090cc6 0x12dc440849703a6)) (q (w 0x1d7c38f87a10ed6 0x70433181e105c2 0x217426a81ab1af2 0x21943ea81ad0b7a) (w 0x21aa0d5c8630c12 0x143c18485a91abe 0x162444041ad90be 0x21942a781ad091e)))) (q (q (q (w 0xb8423c81ab0c12 0x9641f184e8835b 0xb844f188810cf6 0x7c41ce8ddc8383) (w 0x31fc3f98acb0546 0x239c43582cb1c06 0x217c28781c10a5a 0x115423c81ad050e)) (q (w 0x1944432866b0cc6 0x6ac64981ab0c12 0x215c5c08326835b 0x21ac3458a57199a) (w 0x278c69281f70476 0x18244328a7d1aba 0x26442e81ad059e 0x82451a41c18356))) (q (q (w 0x215c1b583230c8e 0x31fa0e9c81114ae 0xa4c0e9886b0aae 0xcfc1a08343016e) (w 0x1fcc4a08acb037a 0x218c43288110a72 0x1ed416c82d3059e 0x26442e81ad05ba)) (q (w 0x74e0e0852d0356 0x239c486856709e1 0x21ac120862c84b3 0x74c42f850f04b2) (w 0x26442e81c10a5a 0xb7416982d90f6a 0x6b643281ab035a 0x26520e0c50f04b1))))) (q (q (q (q (w 0x216c1dc8a5f047a 0x1fcc04c8f3b10ba 0x14b40e0885f0a72 0x1d3c4358b15073a) (w 0x7060d68609160e 0x74e3048d970cd5 0x3e1411d88f10811 0xe7c331885b120e)) (q (w 0x1a243458d5505c2 0x17c406e81c113c6 0xe7432885c70472 0x182458381f1162a) (w 0x6ca0e0c1ad03a6 0x100c206864900b2 0x124c287885b0612 0x2f24331885f08f2))) (q (q (w 0x21ac0e087b505ba 0x17c458a874f073a 0x171c30486510472 0x8342e941b3835a) (w 0x7541a341c18c4e 0x90621985350b32 0x20ac12cc81519dd 0x318a16ccd8f0772)) (q (w 0xf442f83098d6e 0x21941cf82d910ba 0x21ac58a81b30faa 0x182458381f70e9e) (w 0x6b40e986250c42 0x18247db87ec85b3 0x90630488650482 0x21741bb8ca51a69)))) (q (q (q (w 0x1adc6a0830910ae 0x189416c824110be 0x74c0f881f70c42 0x1d3c4358b070382) (w 0x6b42d98609162a 0x21720d6c1b30faa 0xfec43541b38076 0x218a0e0c03b0a02)) (q (w 0x74e310863d110a 0x21740e986b3164d 0x21ac0d688690382 0x2da46868a8083e3) (w 0x22342d9882b14be 0x7de1f0886510c6 0x5ec0be81a90245 0x209c46886e91b42))) (q (q (w 0x38ea091c8651232 0x1b34468841105c2 0xe7c17083f28353 0x1a142db8d5c8483) (w 0x156c08980ff19f6 0x36844f884cb02f6 0x36641dd83a30352 0x9044688687165e)) (q (w 0xe8c09140ff810a 0x18541ad412387c6 0x44c2ad8cfb1aba 0x36840d4817b1696) (w 0x219412088d10e72 0x2b8414c87268227 0x48c6bb8113167e 0x7dc2e388d101fe)))))) (q (q (q (q (q (w 0x161c43281f10d0e 0x21a40e0885d0482 0x21aa089c085035a 0x11fc60d87b50c06) (w 0x113c1da83e507e2 0x21a40e0885d0226 0x2cca089c085035a 0xebc26e4123876a)) (q (w 0x70617d82ee8353 0x1b6a0f8cb9f0d99 0x2cc429a852f0aae 0x155c2ca86870632) (w 0x62e0c58d5c83ef 0x5cc10e8243107d 0x13bc02287f70e2e 0x205c14c829d0e82))) (q (q (w 0x3a94565836307ee 0xc6443283410db6 0x14d43f98af711c2 0x23840c5852d0a5e) (w 0x7540ec87b5190e 0x21ac0fb85c70aae 0x87635c8c8e83ef 0x90e41f8b2f10b6)) (q (w 0x4d412182270665 0xfdc60d835d09de 0x113c1f2855d11c2 0xb661ff88688487) (w 0x1d14177c34106c5 0x1a1c39689930f46 0x11e407f88608613 0x3fe41f85c710ca)))) (q (q (q (w 0x16b42a7830911c1 0x1ae4647885b01fe 0xb6442f88690b8e 0x217c43482430632) (w 0xd44089886081ff 0xa9a089c7f3107e 0x216c08985e90d72 0xf942a3863f1812)) (q (w 0x21a407f80ef0a8a 0xe244d740ff90be 0x89c408833506ce 0x20fc0d588608227) (w 0x3fc0b685c70226 0x21ac0d9886b03ee 0x6ae25d85a881ff 0xcac093822f102d))) (q (q (w 0x54c1b78e0d145a 0x3fc3ea83370a1e 0x306c24d41b390be 0x23ac63f8b5883ef) (w 0x155c49388e0845f 0x21ac04c81b310ba 0x54c07f87d5066e 0x21a204cc0ff0faa)) (q (w 0x20fc04c81ad1aca 0x1adc7b940998226 0x26604c886081ff 0x1ac2089c03d10bd) (w 0x165a0d9c4ff0bb2 0x32c40b424388f6 0xb664488caa854f 0x14444c3812b05c5))))) (q (q (q (q (w 0x1fcc57b82e38fe6 0x13426581448613 0x106c5eb88db0dea 0x175a0a2c4850b1a) (w 0x1f521a1c2af0566 0x21ac09a820910ce 0x164421b8698868f 0x36c33343678a6a)) (q (w 0x255c6b740db9832 0x21aa1c4c5111a0a 0x23bc5ec8135113a 0x14e43f9838910b6) (w 0xe2604c88630a5a 0x35b20adc15b1139 0xf442e43af8d6a 0x155c1d7886a87f7))) (q (q (w 0x297c15c8990875f 0x3ca443481ad110a 0x21ac38a874d1692 0x16242ab8d0307e2) (w 0x10d418c88650a9e 0x26443183e1111a 0x18d419b838888ff 0x217423f8bc50713)) (q (w 0x11fe01e809910c6 0x155c31a842d10d5 0xfec24bc09910c6 0x11fc2ca8599091e) (w 0x5140b6863488ff 0x23bc228848f0992 0xc64432859111b6 0x217423f809910c6)))) (q (q (q (w 0x25747954145807a 0xfac4358aaf13c6 0x153c2c68557092e 0xf442e888d028a) (w 0x218c1f0836f10ca 0x13ba0a2c47f0132 0x2f5c7818d59068e 0x26443183e1111a)) (q (w 0xfec23f81450b16 0xf41c4885c868f 0x11fc0a2858b068e 0xc220a2c09910c6) (w 0x12e455c430982a6 0x375443043478606 0x76464d8af30056 0x1fdc41f83470f6a))) (q (q (w 0x264431801f102e 0x1f543f98af70a6a 0xe2642d85390612 0x1ed4032c88300c9) (w 0x26a441f8dc31936 0x19ec337886b12b2 0x2a9c20d84e9089e 0x27c41c486cd1cae)) (q (w 0x26443188651e8a 0x1fcc29785350a5a 0x216c29c83090faa 0x153c5ce4309828a) (w 0x153c1d743098612 0xd9c0d386da8713 0xc644328c1b0d0e 0x152c03243af8b22))))))) (q (q (q (q (q (q (w 0x7540ec87f30f6a 0x316c6e180a70faa 0xebc43586b50c82 0xc6418483890b2a) (w 0xfec0a2885b06de 0x262c41f406590d2 0x26432589c4814f 0x2bdc15343098ca2)) (q (w 0x12543f9801f0f6a 0x27c42cb85390d9a 0xc242a785951e8a 0x217416c8a2f10d6) (w 0x1943288865007a 0x3d2153c09910c6 0x1ed46e180b90622 0x12543f9857b0b06))) (q (q (w 0x14b429c886b08f2 0x153c2ca8cb90b2e 0x19404c88631022 0x11e465687f28613) (w 0xe2607880f7016a 0xbf4539838b17a9 0x2741c482f705d6 0x5740b188171022)) (q (w 0x59c42e82d910d6 0x19441b7830903a2 0x2640a2885b00ca 0x29c19a8dca85d7) (w 0x1ed472585390fe6 0x7440e7813505d6 0xdbc40882a70612 0xcd47a940a780ca)))) (q (q (q (w 0x6b443042a786de 0x7643da82a7107e 0x382053c065014e 0x1940a2885b0a22) (w 0x29c3ea8153066e 0xe54128832a80cb 0xcdc2878153031a 0xffc42f40a786de)) (q (w 0xf942d640e180ca 0x10a435c85750c82 0x20fc032885f0132 0xb3c6a5414581c2) (w 0x14b434c8393053e 0x236a128c6870b5a 0x2cbc128854f1362 0x10a432883b91e72))) (q (q (w 0x1f541b7814510d6 0x38441f8863014e 0x264032885f0d72 0x19442f8c8510b6) (w 0x3840dd885c81c3 0x17d2070c06510be 0x19b42eb81351e96 0x224442e888d13ee)) (q (w 0x26443180e10076 0x35b20a2c06510be 0x51443585750d6e 0x313a0a2c06510be) (w 0x19420741bb8d6e 0x335466887ec84a3 0xbc43586871122 0x2b245838f130266))))) (q (q (q (q (w 0x94442e83e110ca 0x182404c88630b66 0x51443081ad107e 0x384434806510be) (w 0x2665ba8a1c80cb 0x3c82070c60f13dd 0x3ca40e5807d17de 0x4ce1da81230aaa)) (q (w 0x20441388c5b1b85 0x5161bb86410d6a 0xeac48382031905 0x34d46e187d50956) (w 0x1884357854f0af6 0x51443182111516 0x215c1f0864106ee 0x1ad401e885d00ca))) (q (q (w 0x35d20a2c1ad10d2 0x21a40a2885b03a6 0xf442e8861035a 0xf6435883f10be) (w 0x34d40a2c3f712d5 0x32ac64385571302 0x25ac1088f9483a7 0x2754171420398d6)) (q (w 0x35a429c87f31282 0x80c227845518be 0x21a40e987d5120e 0x32ac6438865035a) (w 0x21742ab836711c2 0x1a1c03288570076 0x21740d3886107c2 0x74e432883f0076)))) (q (q (q (w 0x123c31480e118d5 0xe8468681328407 0xed423d867f09de 0x80c4da896b1a02) (w 0x1a3c1b381d310b6 0x321c65581a711c2 0xec343885d0aae 0x217c42b8865007a)) (q (w 0x1f5201ec065107e 0x4ce03288571d6a 0x634136803f1c55 0x4cc19d89070156) (w 0xec42e83e1007a 0x17b417f803f90be 0xeb467241d3807a 0x257c1368e33046e))) (q (q (w 0x19417f833b00b6 0x2ac1f089070bda 0x4fc61b8c668407 0x218c10187d5046f) (w 0x21742ab803d03a6 0x19442b885f0076 0x2184304828683a7 0x155c099803f059e)) (q (w 0xb642f585c710d2 0xec42e885f03a6 0x154c697403f807a 0x34bc4178c6a83a7) (w 0xd7c1b081e306ce 0x21a424788e1034e 0x1a1c2ab885b10ca 0x2f5a101c06510ae)))))) (q (q (q (q (q (w 0x14e450042519f36 0x1bcc09180671ad2 0x8e443185e90266 0xed42778135007a) (w 0x80c328825112d6 0x32ac3438367034e 0x216c43288e106c2 0x155c0328857007e)) (q (w 0x11ec42f803b10ba 0xd9c655825112d6 0x219447081a706c2 0x215c343855710b6) (w 0x2174101865100ca 0xfe42f803f0076 0x3052099c6b51dc5 0x21ac32882038d6a))) (q (q (w 0x1642136c03d007e 0x21a424082878aaa 0x19c09142a790be 0xed42778135030a) (w 0x2504628885b05b3 0xcec13682a70a72 0x9b642f8555007a 0x216c43185eb07f1)) (q (w 0x4fc27783b5077e 0x215c2aa826d0faa 0x9b642f803d00ca 0x9cc2c782df0cc1) (w 0x7640ea83650346 0x1b346f88f810b9e 0x106c39487190e86 0x13241b3871f0ebe)))) (q (q (q (w 0x13ac15a80510cf6 0x319c63a8bef09de 0xfc01e823910ca 0x217c3ea813f04da) (w 0x1a120d1c06510ae 0x173415a865b1f1a 0x2c0418788270b9e 0x72c29884cb1be6)) (q (w 0x5f40bc8f810e32 0x162c2c4875f11ca 0x8e443285350a72 0x1f5409f826d007a) (w 0x68c2a8806510ae 0x101c569427390be 0x9b4432859903aa 0x19442b87d5027e))) (q (q (w 0x9cc42f81a30aa2 0x1b640e5808a854f 0x1634544817d1f02 0x9cc72582a7091e) (w 0x8e443281a30aa2 0x217c3ea813f007a 0xf20d1c06510ae 0x21a401f886b1b82)) (q (w 0x2b144a441a38346 0x9ce5c086cd0996 0x9cc1dd81cb07e1 0x1bcc1bb8df6854f) (w 0x21ac01e82391022 0x25043f9852d007e 0xb8e42f81a30a72 0xfc43582030079))))) (q (q (q (q (w 0x36a01fc6510346 0xf402d82390de6 0x4bc628405b8346 0x8e4379805b1c56) (w 0xb6a02dc1a3007a 0x21a424782e304da 0x1ed206dc85f007e 0xfc40880db04ae)) (q (w 0x68c01e82390de6 0xf402d885a807b 0xf4089885c807b 0xbfc2f48b12807b) (w 0x16e287803c807f 0x14ca06dc3b31eb5 0x3d0442b41138aea 0xf20d1c86300ca))) (q (q (w 0xf9208cc86b0232 0x16b2101c03d0c82 0x95e35c84a30ae2 0xcf46ef426d807a) (w 0x370c339803f0c36 0x2d6c5cc863d0dba 0x1ae44088c8f0346 0x80c136816d007a)) (q (w 0x21ac032811910ba 0x512101c03b007f 0x23bc4c984310992 0x23dc27584ef143a) (w 0x217409f85ad0a9e 0x1ae432888650406 0xfc0328857007a 0x80e47b803c828b)))) (q (q (q (w 0x4fc77a85410fe5 0x1ed4101803b10ba 0x51425d84af0dba 0x19442b803d10b6) (w 0x51601e821d007e 0x1ae42868bb907c9 0x38c2101c145007a 0x18843a3426d8276)) (q (w 0x34c12f867685b7 0x1ed4303833d0602 0x4fc77a8d5d143e 0xf942a3885d0fe6) (w 0x3bc101885b0076 0x5b401f81450a5a 0x1ae403288571022 0x16c5b7403f807a))) (q (q (w 0xfc3ea803d0d72 0x516487803c807f 0x15d415d40ef81de 0xf942b885ae8407) (w 0xf407786b7028a 0x68c32286a881df 0x14342d083e50b36 0x217401e850f0faa)) (q (w 0x1464507414581de 0xf40a28c4084bf 0x29bc63a414590d6 0x353215dc06510ae) (w 0x196c3318b170532 0xc94664830d1a5e 0x11e44328a6f0652 0x21a40d185c7027e)))))))) (q (q (q (q (q (q (q (w 0x16942ce806510ae 0x1f54286803f028a 0x2174077803d0a1e 0x1ec77b42e390d6) (w 0xfc457d86830396 0x7842768827165e 0xb8a175c13f076a 0x29c415d82eb04be)) (q (w 0x16942ce81a30b8e 0x216c09f814508f2 0x3bc287850d0faa 0xf4032885710ba) (w 0x464435803f10d2 0x20fc4a08c1681df 0x21a443281ad0596 0x16e02d80ef007e))) (q (q (w 0x4d409f87d510c2 0x10c434a84c909d6 0x21942a788f70d1e 0xf4314862b0b0e) (w 0x16f442e806510ae 0x466077803f10d2 0x51609f8bdf16e5 0x198c2e283e317f1)) (q (w 0x343414c829d0cfe 0x216c09f8bf51596 0xf4287850d0faa 0x3bc43282cb0c12) (w 0x19442b803f10d2 0x4fc02d87d48347 0xa645658bf5026a 0x68c2d484790cc6)))) (q (q (q (w 0x18244f182cb0a5a 0x215c432811910c2 0x3bc315868700ca 0x16f442e803f10d2) (w 0x183c5d6405b807a 0x217466c8cd50aba 0xd7c1b08a1d0076 0x219402d8a6d19a2)) (q (w 0xf42c3806510ae 0x3bc343803f10d2 0xf62378d708077 0xfe0da819917d5) (w 0xe5202dc20b15f9 0x34e2032c337144e 0x3be1678303136e 0x263a08cc4b518d1))) (q (q (w 0x88c00b41a38872 0x270455941ad8986 0x97e0a88e1e8447 0xaee57b81630f15) (w 0xb8e4d4858312dd 0xbae2b4857312dd 0xc262bf857912dd 0x1f82186c54313bd)) (q (w 0x21d40e4825f16e6 0x15c3c58af7032e 0x2a0c07b82cd0412 0x11944528a3f0526) (w 0x2d42a7830908e2 0x2e4186896f01a6 0x97e41480b706e6 0x15402f846901ed))))) (q (q (q (q (w 0x74454181970f16 0xdcc12f8abf039e 0x20a4186896f01a6 0x97e05a80b9016e) (w 0xb8c17586650d75 0xb3451f829285d7 0x20a407b839305d6 0x72402f8055016e)) (q (w 0x4a43c580cb039e 0x2e412f81af016a 0xcfc405884a85d7 0x21d41758a8305fa) (w 0xc2415d88c5114a 0x22fc0e781c905c6 0x6bc08880b91052 0x4a43c580cb0076))) (q (q (w 0x20a41b980b504be 0x3b41b441af816e 0x97e0d18934839f 0x6bc0cb81290369) (w 0xbdc1b98abe836b 0x386c4fe42bb9506 0xbae2a281a885c7 0x3c62184c1590c9d)) (q (w 0x2f32194c5570a3a 0x52c3c84389812a 0x2edc5c3438b8712 0x4a43c843a19d26) (w 0x123430c43af8262 0x1b1c3cc86ff03b6 0x5c412343e38e4e 0x4dc09d88f31266)))) (q (q (q (w 0x8444bb8edf06be 0x1e4400488ac87cb 0xd3c5d489cb0996 0x143461a88cf101e) (w 0xc1c1ab88070a8e 0xfee2b4854087f3 0x4444b08407970e 0x230c2d9868507f2)) (q (w 0x201c2868547188a 0x31aa1fcc30706ae 0x1a1c1aa88e106ce 0x10a60af8af4881f) (w 0x1e446018b8f1b7d 0x115628184fd0852 0x2c7211bc557046d 0x1dc42c8859503b2))) (q (q (w 0x1a3c20787250a5e 0x8dc45684550a9e 0x227c1fc88b90cde 0x1a1c67a8355119e) (w 0x235c4658357100e 0x85441b82be87f3 0x11961b082b70c62 0xafa234c6e31509)) (q (w 0x24a43c844719562 0x2aac63d8c031706 0x67422f447f8a06 0x2e1c5d7819d8aee) (w 0x201c63d8c0308fe 0x27642818aab06ae 0x12361a783648903 0xefc1b3875f0e86)))))) (q (q (q (q (q (w 0x13ac277867b0992 0x4fc19382151a12 0x1cf42464497860e 0x3954499448d89e6) (w 0xc9c10a8217091a 0x22b4246c13f1a12 0x232c1fc869b0902 0xfe618388cf113e)) (q (w 0x3424183813f01c5 0x802240c8cf01c7 0x15dc5c3420183ea 0x177c3228af108fe) (w 0x230c10088530bd6 0x201c46783270412 0x227c1e7830706ae 0x227c24088ad097e))) (q (q (w 0x201a23fc3f90d36 0xfdc277448186ae 0xd841af872711a2 0x4fc470843106aa) (w 0x15cc2b488ad170e 0x12de2a788cf0ade 0x151c2a48c45080d 0x143425b8357100e)) (q (w 0x22b2203c8d70b8e 0x12de09a813f1682 0x17ac75a8f5d1159 0x5b418c8391067a) (w 0xc941ae83270412 0x22e435d8307096e 0xfe423f88d7080e 0x3bbc26e43f9913e)))) (q (q (q (w 0x2e1a203c52d0d2e 0x2dd4396830d089e 0x160c358447f919e 0xddc4d48b870c8a) (w 0x1a4c309847f11ae 0x1e8c465840714fa 0x16c39287270efa 0xd3c18388cf03ea)) (q (w 0x214c288896106aa 0xd5c403812d197a 0x230c44f83f90fd2 0xc9c15a8e5888ff) (w 0x13e225bc30711f6 0x367c5c344bf8aee 0xa8c4b08c4507ea 0x1204289812d0a8e))) (q (q (w 0x4b424043f59172 0x4340a8879089ab 0x13545b181870a56 0x144c29f85a91a0a) (w 0xe8226ac7e90ad2 0xe8645c8dbd1432 0x144c62285470901 0x137404a834c8903)) (q (w 0x12a42a283ab080a 0xfd426a8481170e 0x1fa423f88b90a26 0x24c21fac89f07f2) (w 0x14fc62343f98a8a 0x161c6de83a112aa 0xfd61fa803a8743 0xd2e14983770695))))) (q (q (q (q (w 0x11fe3c88c7b1805 0x144462b834d1931 0xe42240c153069b 0x21f41b7891b0d76) (w 0xfe05a803e89ab 0x1b0c20d8d031ced 0x5f408a80690d9a 0x76441a8bf302f2)) (q (w 0x201c098803f0f92 0x233c4ec803b06ae 0x13c600f87e906de 0x1e42289c3570075) (w 0x58c0ae88ad09e2 0x120426a813502ce 0x11fa240c8b910fa 0x30841ab880715ee))) (q (q (w 0x22b40b3850316ca 0x227c1fa887d0076 0x135675287c888ff 0x7d4104824700fe) (w 0x13c642988c30666 0x220c0e4819b170d 0x1a5c42145318196 0x1b0c68188c30b2a)) (q (w 0x326c07e89c7133e 0x7644c5807f106a 0x227c02285310f92 0xd5c4038853119e) (w 0x14cc27887908a67 0x31ec57b833506de 0x1fa401d8357100e 0x227c240833708fe)))) (q (q (q (w 0x13c645c83f510fa 0x58c4c584d50f21 0x31ec2788af7026a 0xd5c403833510a6) (w 0x120419b87e90076 0x22e41fa887d113e 0xe4c152892e89ab 0x35c0e885830d76)) (q (w 0xa9620e89d90f22 0x14bc34484c90a45 0x36840e8841b0a9e 0x7644c5883501b2) (w 0x3a9405d87c90526 0x6440cc82a5003e 0x113c45c88cf13b2 0x73423981c881b3))) (q (q (w 0x31f41888a64854b 0x1e443e483cd0122 0x6f408881311936 0xa9445c89d901b2) (w 0x165407e8e2081b3 0x262c41a8c9b1cf6 0x15343e4447383b2 0x233c4ec801f08e6)) (q (w 0x1f242a78c8a88e7 0x1e4406b88e903a2 0x14b40d880e508e6 0xdbc152819901b2) (w 0x201c57b833510a6 0xcdc3f4803b06ae 0x168c3e440d99172 0x4d40b1898b0f22))))))) (q (q (q (q (q (q (w 0x201c57b84d501b2 0x214c3f4847f06ae 0x120419a83370076 0xfd443e889f1172) (w 0x30d4289880681b3 0xe12239c50d01cb 0x336447043858616 0x1cf423083630346)) (q (w 0xb4438a871d0c0a 0xd3c1258c3105ae 0x1f2403f88c303ea 0x1e4402281630a62) (w 0x233c1b78af7188a 0x235c34385470076 0x143428988070742 0x230a16bc47310fa))) (q (q (w 0x23841ae83331246 0x153c1d988d71196 0x33dc5038caf1242 0x10321d0c50702c2) (w 0x141c072447f8be2 0x141c5b283a10f22 0x5a40b0879081cb 0xb5c07288ac8743)) (q (w 0x5743c840e590fa 0x11cc42984c502c6 0x1e42072c87d01ca 0x37e41a68d3f029a) (w 0x3943f442d7866e 0xfd443e80d905ae 0x1ae451040d9913e 0xb5e28380e5896a)))) (q (q (q (w 0x8721a6c3570f99 0x179c62a43f58a8a 0x341c26e83df0066 0x3c25a80130a7e) (w 0x14345dc83ad0a1a 0x36416b83f50d72 0x29e35c80a68067 0x29c056836f16d9)) (q (w 0xe6c39b84050232 0x10bc00b801b0732 0x29e28684b50d72 0x46628686b91771) (w 0x15e02b80550655 0x872053c119014d 0xcc06c80a70a7e 0x3dfc1cd8402814f))) (q (q (w 0x100a08cc16902c2 0xc7c00b801b0732 0x141c7ba811908d6 0x281c235831e8233) (w 0x5a10ec50702c2 0x141c0b484c31202 0x23841818d8487bf 0x15b44ff878f015a)) (q (w 0x2f047c5839b0a9e 0x8741cc85ed0bce 0x141c25a86b90232 0x3002056c3df0632) (w 0x3dd421786570aca 0x36435c80a7015a 0x179c7c940338066 0xcd42f68b24814f))))) (q (q (q (q (w 0x46628683f8815b 0xce06c83f50065 0x1fe457b8f3f0f19 0xdbc3dd84c70b0a) (w 0x2db21efc7db0076 0x17cc33a43f58d72 0x11ae42882ec87f3 0x2bdc3c6816307f2)) (q (w 0x131c1ef85850ff2 0x287431083f50f76 0x153c2ba87db1142 0x93c2d6850f0076) (w 0x1ae41ff836f108a 0x1514257841d103a 0xfd605e81bc87bf 0x144c3fc83f98262))) (q (q (w 0x36401983df0a8a 0x11ce1ab87f887bf 0x131c2c2844b0ff1 0x21142d684bb0f76) (w 0x1ae401d83ff0ad2 0x128c7a844818fb6 0x1ae42a38481129a 0x3641ef803b08e6)) (q (w 0xcdc4be43df8066 0x36435c83df08e7 0xb32019c033103a 0xd8a066c22b019a) (w 0x2914176422b8e7a 0x12643cb861887bf 0xd9c5ee4481886e 0xd641a881a71aba)))) (q (q (q (w 0x23821a8c5390d0e 0x10ec69d44bb950e 0x131629a8d628987 0x2384115c71d0455) (w 0x13c62ab8c8709ab 0x2f3a298c06103a1 0x119c25e4533823a 0x15062b386ac897b)) (q (w 0x152675289cb0441 0x7c608e811503e1 0x29f440c8111080d 0x111425e440783ea) (w 0x153658f8cfa888b 0x11ec20d81f118c9 0x16542cb8cdb0a5e 0x15de1b78dae83e3))) (q (q (w 0x15ee6ee81a30749 0x1a722cdc1e317c9 0xf542ef45a1876a 0x154476745a38c7e) (w 0x16f630489a28b4b 0x6a22eccfab17c9 0x34aa0d4c0131b7e 0xeec1f845f18a96)) (q (w 0x50c1dd84ee8be7 0x177c76d840a8beb 0xd54687440b8812 0x186e0ac87908c0b) (w 0x13e2316c6451821 0x2acc08f461b8c36 0x47e0fa830700b6 0x13e20e3c355038d)))))) (q (q (q (q (q (w 0x88230dc61b029e 0x55456e4635824e 0x622323c3d50c7f 0x5544a18a2d0c6a) (w 0x15402f840a8c6b 0x6c00b8ba480ab 0x6dc05a84c080bf 0x106a007c00f174e)) (q (w 0xe8c2e2440b8912 0x192665b87c88747 0x17a327c6291a5d 0x71c19346578952) (w 0x2a1447d4665860e 0x3a12336cc6b0ccf 0xc9c10587211ed6 0x3b1a339c307027e))) (q (q (w 0xd54339469d8e3e 0x1aa67b587208ce7 0x373a36cc56f1149 0x2e46e746dd8946) (w 0x1ecc4d68e608dd3 0x1d0e2a78b488e6f 0x2a744d28c431b9d 0x18243068f288e8f)) (q (w 0x212c1ce8be68e9f 0x1e5e0aa81888ee3 0x25823d0cb4910a5 0xc0c62547b5825a) (w 0x1e862c087a08fab 0x152c1d5861d0899 0x113605c80f905ee 0x194423c84950f66)))) (q (q (q (w 0x215428987f10f42 0x1136328844c8c3b 0xeac2818af108fd 0x1ecc0ec85970a9e) (w 0x1e22226c651089a 0x140c6018b831852 0x1ecc0ec85970a9e 0x18742268441095a)) (q (w 0x215428987f10f42 0xeac28184dc889b 0x764296817f0222 0x140c5c1447f9c96) (w 0x57c35f461d8a96 0x1e2435fc3770b02 0x11fc3d98091013a 0x1fc43d0844d00ce))) (q (q (w 0x9f2226c8550a26 0x9f642586b10c12 0x9f223fc54b1d49 0x211424783770b02) (w 0x113642a87a1089a 0xaec07a84670d61 0x5dc3d980d3016a 0x1e2409a857d101a)) (q (w 0xddc23a81650d7e 0x119c22a884488cf 0x1e846e7857d0ca2 0x1fc422689a90fe2) (w 0x2152226c8550a26 0x113622687d3127e 0x373c1d58f3b0679 0x203435a8641143e))))) (q (q (q (q (w 0xefc55644679352 0x1cf43a087230e2e 0x19ec1b38bf506ca 0x23e42758051056a) (w 0x213c2d284ef18ce 0xa922bec44d108e 0x2546e78789032e 0x14440c389610256)) (q (w 0x30cc3e9812b825a 0xc9238bc135027e 0xddc38b88f90afa 0x1fc442a844d108e) (w 0x23ec01d457d8a26 0x197432088528f43 0x10c430b82991b9e 0x173c39e87230e3a))) (q (q (w 0xc9c15a828306ca 0x1e8433e868b0c9a 0x15f42aa85511352 0x1134423884f07c2) (w 0xa0e28987f110aa 0x2134569829710a5 0xaf41938cf3060e 0x1a641508ad5056a)) (q (w 0x185e42a8377109e 0xd9233ecafb13c9 0x214a3f9c67d17ea 0x1c8c39e87f308ce) (w 0x185c29685350b12 0x15443d0854f0632 0x1134423857d0aaa 0x213c42a85130fe2)))) (q (q (q (w 0x211c1bb87170506 0x144c3f88855089a 0x7f42dc8ba08507 0x24cc681871106aa) (w 0xa245c086c90de6 0x4b40338025030a 0x139c3e983eb07e2 0x4d409f81430282)) (q (w 0x2b52233c7f1109e 0x185c7c686630532 0x123c23387a10cfa 0x2114289884f10a6) (w 0x15442aa854f0506 0x153c5a4844d108e 0x2c3d9446790aa 0x1644247849110a6))) (q (q (w 0xa0c422885508ce 0xbe409687d288cf 0x2c57387b307be 0x25da2bec7f1101a) (w 0xacc60e861795aa 0xd5432d86631aaa 0x123c01d8697069e 0x213c2fa857d10a6)) (q (w 0xa0c422844d108e 0x119c29a852f0a5a 0x9ca2bec8550a26 0x4fc7c0817d0396) (w 0xa9e00082a68e2f 0x35c1498d2b1b9d 0x2efc0e8837d01aa 0xa9c139801f0f12))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c3e9812d1d06 0x16242c58d030836 0x26a42be854f0aaa 0x119c296852f0a6a) (w 0x211c1bb8283108a 0x213c28987f1089a 0x1f4a06ac855101a 0x35c3d98c79004e)) (q (w 0x2f6c0e880c50196 0x214a013c01f0f12 0x3161b88b4904fa 0x35e420854f0b12) (w 0xc42139c6b516d9 0x152455d8163039e 0x1ba20e7c841101a 0x7441b480f50b06))) (q (q (w 0x20342a481630196 0xaaa13ec9a906e2 0x2e42218293040a 0x1a9c0cc8dcf019a) (w 0x7440e483690b06 0x152475281630196 0x9f44d48371101a 0x1f4c00f85d8819b)) (q (w 0x213c09a815317b6 0x214c06681ce840b 0x14e43f8852d0016 0x22743e940cd9082) (w 0x81406687b305f2 0x14bc422884101ae 0x266c06240cd8a6a 0x33442385811692)))) (q (q (q (w 0x6e2062c8451082 0x3364b08dcf0a52 0x3c8c05c83111e15 0x20344d48af71b9e) (w 0x14b406285390fe2 0x4b406640d79082 0x1ecc4c287d30a22 0x214c29c87f101ae)) (q (w 0x160c29680c50a9e 0x140c60183a0819b 0x26143d940d795ea 0x7443c487d30196) (w 0xdc44d48af70256 0x1fc40668bdb10a6 0x73e42080c50a72 0x132c1858115020d))) (q (q (w 0x64402286cd1b42 0x7343c480270fa6 0x28bc4d48af70256 0x2f6c0e785890b16) (w 0x214c01d8371109e 0x1fc406680d7108e 0x210429680c50a72 0x73e05a8ae2804f)) (q (w 0x1b3403487b31e46 0x5f40bc8067022a 0x162c5178da11352 0x14e43f8880d109e) (w 0x14b468287d3003e 0x3c8c04e81ce80d3 0x1a44c287b31352 0x211c0138d050fa6))))) (q (q (q (q (w 0x203442980cd01ae 0x31429c87f10076 0x33ba013c8410a5a 0x16cc0ec8eab1616) (w 0x27c43d9884b1e8a 0x9c448f8273109a 0x19044d48dcf143e 0x14bc1b8880d109e)) (q (w 0x14e43f8803b0a6a 0x210406280270d6a 0xc7a013c0270e86 0x584503861d097e) (w 0x140c5b28c030f12 0x14e43f88027108e 0x2104406852d018a 0x1a609688d4804f))) (q (q (w 0x32c062c47f0f11 0x1f4c6e78e4b0f66 0x11d40ad8c3310a6 0x59c5a486bf03a2) (w 0x9c42083710b02 0x35e28987f0819b 0x10b43e940cd819a 0xbb4573415b9082)) (q (w 0x73e2c18ea682c3 0x16540ec8b6d0f65 0x81635a8b490a9e 0x11e42478f0b1089) (w 0x9f62a5827c84e7 0x4c43c48bdb1549 0x12b421f851509ba 0x9cc2c8854f04fa)))) (q (q (q (w 0x20342a580b90622 0x9ce57b83710b0e 0x2af401884bd0d61 0x34c0e782bb17b6) (w 0x1ecc1398dcf0b06 0x26a410288531c96 0x144c3f8815b02da 0x21041b88027019a)) (q (w 0x2154406858701aa 0x1ec08e817a804f 0x16bc26985ac819b 0x21242ba885481ab) (w 0x215435b80d5004e 0x2a6a06ac0271092 0x56e2d785b10ae2 0x188432d86091095))) (q (q (w 0x11e442a86b70d5e 0x9c42480d50b3a 0x243a102c85506ee 0x1adc1bb8c491536) (w 0x81406a80271092 0xee440f40d590aa 0xa5c54d884d0b5a 0x1adc2ba83770c82)) (q (w 0x211c06a885310aa 0x1f4c4d688490a02 0x35ca102c0271216 0x44c42942738c7a) (w 0x9c424885501aa 0x304c54d860284fb 0xee46ec884106e2 0x1f4c102827d109a)))))) (q (q (q (q (q (w 0x1adc280890b108e 0x214c42a80271092 0x1adc3a3884501aa 0x214c42a80271092) (w 0x14340ad420581aa 0x3544298205096a 0x215401388490d6e 0x1ae42868746804f)) (q (w 0x27840cf829281ab 0x298c78589cd0c86 0x1fc43d9830301a6 0x212440681d503b2) (w 0x56e1e4849f01aa 0x2ffa0cfc3c90c7d 0x16cc0d382058992 0x18545ac893509e2))) (q (q (w 0x32ac3438d5d06ce 0xf8a13ecc7f190e 0x321c63f827d06ae 0x35741508d690b2a) (w 0x9f41a888fc84fb 0x1fc45df812a84fb 0x9f429685391a0a 0x211c4e988e106ba)) (q (w 0x213c0b68511033e 0x35442486510d36 0x9f62278427004e 0x25ac39e82370639) (w 0xd9c470884f0e46 0x321c65585570d0e 0xd142784237804e 0x169468b8355027e)))) (q (q (q (w 0x213c11b81a70a5e 0x2bc442641a7804e 0x154c5ab89351922 0x56c2cc8595086e) (w 0x211c2bf884f069e 0x1a1c328844f034e 0x1f4c0138d5d0542 0xec06a884904fa)) (q (w 0x4d428184f682b7 0x13f43c4423797fa 0x1fc428184291806 0x15fc1e4803b046e) (w 0x9f43e981a7108e 0x194406a8849089e 0x24d20adc15b0a5a 0x274c643836718fe))) (q (q (w 0xa8434d884f108e 0x8de01386870d32 0x9f64708c6b0db5 0x2e8c508834f0075) (w 0x153c578884d0b66 0x2d5c391875704fa 0x9c32883e1109e 0x212a141c4df0542)) (q (w 0x1a6411b82830c26 0x9c34380d51092 0x1f4c7d987f08507 0x1db458e81d903ae) (w 0x31fc15e83ab0e3a 0x373c50e85950b22 0x213c28b8553129e 0xa840ad865107c2))))) (q (q (q (q (w 0x1a1c06a88490d32 0x15642c841d7804e 0x21240eb82831836 0x3c2a0ebc02701aa) (w 0x1f4c0ec87b30606 0x212425583ab1e76 0xd1c3d9428381aa 0x4c43e9878903b2)) (q (w 0xa0c6e7830d025a 0x56c06a88491396 0x14b401386871662 0x21240eb85390fe2) (w 0x43c3c442a781aa 0x61c6e780950336 0x3cec0968bbf0756 0x43a155c5111a0a))) (q (q (w 0x2d94423410f8252 0x1cc5428da11082 0xc34088817f02f2 0x1e241a387b303b2) (w 0x106c3b1819b021e 0x213c29a852f054e 0x14e43f882ab0fa6 0x75c29680d51092)) (q (w 0xf444b4410f82b6 0x5fc033840500ba 0xa0c3c4811106e6 0xeac5c18961017e) (w 0x20340878dcf0956 0xaac3e980270d36 0x35442485390fe2 0x2fe0ad81d70a5a)))) (q (q (q (w 0x2e0c4b082831379 0x14e43f882ab0fa6 0x75c29680d51092 0x153c207410f82b6) (w 0x43c6e7844b0076 0x2fc09a8bdb1082 0xa9c2978027109e 0x35442485390fe2)) (q (w 0x211a05fc15b03ae 0x300c05f410f834e 0xaac3e9810f0a06 0x14b429c87f1054e) (w 0x354424865103ae 0x150c15540bf82b6 0x144409689611b9e 0x210475e8d2281ab))) (q (q (w 0x54c2d284ef11f2 0xd9c1ae812b026a 0x211c4e98cb911c2 0x354213844f033e) (w 0x214c1f0869b109e 0x14440138687017e 0x2f1c42540d581ae 0x2fc095c853021f)) (q (w 0x33f4207415b804e 0x1154304854f0076 0x14bc29c87f11096 0x2104343884f02b6) (w 0x56e01380bf10a6 0xd9c2d280511d29 0x2dcc4c08cab1972 0x213c42389d3027e))))))) (q (q (q (q (q (q (w 0x2fc42983e10d36 0x21040ad80270d0e 0x24520adc0d50fa6 0x94c42689fd0a9e) (w 0x69e01380bf10a6 0x274601859f1b7d 0x213457b8e9f0f12 0x282465c87b30fe2)) (q (w 0x1a6c0d389d3130a 0x1f4c34380bf10a6 0x69e0ad802701aa 0x2b8c07980d31b7d) (w 0x4c405a82c11e46 0x2bdc74f8789013a 0x32e43d987f1109a 0x140c4e989851412))) (q (q (w 0x3543e9815b034e 0x2fc429869b101a 0xb2c42540d5804e 0x2bdc0adc7f101e7) (w 0x214c013884f0f12 0x30d40ad41a7817e 0x2fc4298027109e 0x354424850d02b7)) (q (w 0xdbc79f81a683af 0x33ec5e341a783ae 0x212c129c2cb03af 0x188c2ae855b19a2) (w 0x213c0d3884d13fa 0x9c34380bf10a6 0x187410e41a781aa 0xb2c3f88c350f12)))) (q (q (q (w 0x69c4238b651096 0x2fc429880d109e 0x354424850d004e 0x14b44e587f0834f) (w 0x212c3048d5d0596 0x1e240138853109e 0xd5c3f8421d817e 0x14340ad821c8507)) (q (w 0x21220adc0d51092 0x56e0ad80d50012 0xec1ab83fb0fe1 0x212444381191b9e) (w 0x151c622421d81aa 0x143410e85130fe2 0x311210ec0d51092 0xe7442585bd0a5a))) (q (q (w 0x214c24e83cd080a 0x354424850d017e 0x1bca153c21d012a 0xaac1c487f106ae) (w 0x143410e82a71536 0x3d3a10ec0d51092 0x4fc31189fd0636 0x15741b08694854f)) (q (w 0x28745368fad19a2 0x29da155c68719aa 0x1c643ad83c51e9a 0x18ac31481450436) (w 0x4fc34382a70556 0x353c34f8a768637 0xc6c0a2800100a2 0x8743e982a70556))))) (q (q (q (q (w 0x69c420815b108e 0x9c427868701aa 0x35605f885307c2 0xc5c01d415b908a) (w 0xecc1f58f290b72 0x123c343868515a2 0x40c082874d0a9e 0x1ec54288411646)) (q (w 0x5e44278b7702fe 0xb020d3c69b13a6 0x32c6e787890262 0x2d4c07c80f10966) (w 0x2dc0d3885305f6 0x2a1407d88410426 0x19c03d8b23135a 0x153c406817f02f2))) (q (q (w 0x213c5bb869b13a6 0x2b4423789ce834f 0x2ba109c57f02ce 0x118c10ec0f70062) (w 0x2fc01e816d07ae 0x12cc7bd42a78606 0x1840e880f70af2 0xc0c15383dd00b2)) (q (w 0x2fc422803d0e6e 0x274c504431b8766 0x2c8c40f431d8d36 0xdbc4208a9901ee) (w 0xf7402c8a0916ee 0x14dc18d82a706ba 0x213c3f881d5063a 0x211439b8303007a)))) (q (q (q (w 0x7561d98027017e 0x273407880591845 0x872078c03d016e 0x72210ec03d1846) (w 0x12cc7bd83730336 0x87402c806101ee 0x1cdc18181d501e2 0x203405f8845007a)) (q (w 0x87202cc3b302da 0xf416781d100c2 0x5b41f0873719d6 0x1a8c1ae82e30a9e) (w 0x188c1d985d10cf2 0x9c426805910a6 0xaf4117405982b6 0x2fe2a9894f143a))) (q (q (w 0x66c57b80c51b9d 0x73401d83570fe2 0xd74635884102ce 0x3a92062c027109e) (w 0x210457b87891b7e 0x144c3f8835b12ee 0x29b44b582790572 0x1ce439b83d9018a)) (q (w 0x2fc13e854f0836 0x3574150884f0b8e 0xecc01388eb1232 0xf5402c80d5108a) (w 0x23ac2e380bf046e 0xa8402c80d5108a 0x164205fc0271aba 0x2fc247874f1942)))))) (q (q (q (q (q (w 0xecc42789191aba 0x2fe06a8845004e 0x166a062c3d90a91 0x1ec062884713a6) (w 0x1a6c427848f07e2 0xecc21a852d0e6e 0x16406a8845004e 0x2fc29c87f10a5e)) (q (w 0x25ac60d8c70818b 0x274c6558c8709de 0x3c634d884f108e 0x56e75289cb0f11) (w 0x1fc406280f107b2 0x14b421a85390a5e 0x3544228737017e 0xecc01380590b8e))) (q (q (w 0x2fe0988cdc80b3 0x1bc1f3882704b1 0xee44dc40c580f6 0x3c6391896b0e26) (w 0xd220e4c68b0709 0x155412141d59056 0x8be2bc8dce843b 0x32c07a89990381)) (q (w 0x2e5c09881290f12 0x316a0e0c0b9101a 0x32ec36e42378706 0x94a121c6b9171a) (w 0x9660f18aff0ab6 0x214c121854f1875 0x3544228547004e 0xeec12c8ce684f3)))) (q (q (q (w 0x124c5f683f112ba 0x94c61542598d0e 0x223c1dd855b1232 0x1c04381874b09e6) (w 0x9e40f1825903ba 0x213c0bd811d022a 0x211401381a50b0e 0x334420d41a581aa)) (q (w 0x264c315855b04b3 0x3684364834f0e4a 0x1a1c1aa813d0272 0xc6e1ab81dc854f) (w 0x198439184930e02 0x18ac570855b19a2 0xc7634381e31326 0x2384273891919b1))) (q (q (w 0xd3c140874106c6 0xa9c03d817f063a 0x47409f81e306aa 0x78c427803b054e) (w 0x209c6c442a7804e 0x198218ec91909de 0x6521a4c62b15c2 0xc2c08a810706ae)) (q (w 0x1b0c37e855b09c2 0xd3c3908725111e 0xd5418e83e70692 0xc760f1806f0d0e) (w 0x1b4a1adc3b91e9d 0x123c070437d9d5a 0xfca1d0c9350d2a 0x13b21e6c1a3090e))))) (q (q (q (q (w 0x30942f787730206 0x19ac1f383e90d86 0x37f41a4861119a2 0x1a1c13d862b15c2) (w 0x40e03e807103c6 0x11e42a78c051169 0x1f945618f151ebe 0xe121e8c0850ca2)) (q (w 0x2b2c39388430ed2 0x121c29d862313de 0xe8436181a319a2 0x357429683d10c22) (w 0x1a1c34d81031a5e 0x1c603e807103c6 0xa045c0874106c5 0x13ac1f380e10e42))) (q (q (w 0x156c27488e11326 0x1f403884190992 0x40e16e824a80e3 0xe8660d83f707e1) (w 0x1e7a1e8ca8502f5 0x39b21ebc16302ba 0x22b435c882106de 0x10a6040858487c7)) (q (w 0xf8c21ac3570ff5 0x1ddc2af43e38076 0xd3c5b087250a2e 0x117465d8c3f0946) (w 0x23843fd82b90a9e 0xdcc14a835714da 0xd741bb8323115e 0x1ae441088a90b0e)))) (q (q (q (w 0x21c401d8307115a 0xbfc35c839307c6 0x287a14ac847115a 0x1ae44108443867a) (w 0xa5411c83e3115a 0x150c2a5805e8897 0x118e5f088a2889b 0xc1c1938ed31afd)) (q (w 0x11fe08e8e9088cf 0x7bc4bb835f08cd 0x3eb45d4446783e6 0x2fdc09687fa897b) (w 0x317445288230596 0x188c45383371152 0x101c01d44bf87c6 0x12fc42388a50c12))) (q (q (w 0xf8e451850f07c6 0x182467e8d7904a5 0x2b8468c44bf8d0e 0x33f432e8d790682) (w 0x1a1c6688a1d14da 0x49c029879e89a7 0x2b7c70681d1145a 0x153c287833702a6)) (q (w 0xf8c5368a1d06ba 0xcdc0dd40539146 0xf8c02988ae87c7 0x46c01d40539146) (w 0x127624e865687c7 0x307a278c1f91995 0x140c55545298d72 0x300c094841e8a6f)))))))) (q (q (q (q (q (w 0x2d9c328805e8a73 0x159435c89788a77 0xd5c22a8ac68afb 0x281401d857d07c2) (w 0x26ea2bec5650a0e 0x12a46a8459b826a 0x3dd42be853a8953 0xb8c567453b8952)) (q (w 0x49c085839a85c7 0x41a2bec16d1a0a 0x391434f84b70802 0x23ec4998bf5053a) (w 0x10062a7830711da 0x21fc43a82cb0fe9 0x206c50580d90802 0x11e425a852b0322))) (q (q (w 0x4242d4801f0026 0x3d6c52183b3026a 0x2bb428383e11eea 0x153c08884a90a76) (w 0xb8c06c41918076 0xec2d484b51416 0x6442b78f5b0766 0x64629d850707c2)) (q (w 0x13ec445818113fd 0x6b42be87910732 0x341425485c70a0e 0x14ec0b6810b024e) (w 0x1e4425a8d868303 0x141c601800905c7 0x260c081910252 0xb8c76685650035)))) (q (q (q (w 0x6b47ba84dd075a 0x4a628384a90012 0xec26e83ad1f45 0x141c2548009035a) (w 0x43429540098252 0x2400d856509f2 0x2628384a91eea 0x43635c82ff17e1)) (q (w 0x276402f831f1405 0x242a2853f0a0e 0x13ba004c50701ca 0x1a7c072cc671d66) (w 0xaaa094c13f116e 0x31ac53641819956 0x6b6514872a8323 0x74a171cb75153d))) (q (q (w 0x357447585910692 0x74e343848f069e 0x25da200c6091149 0x2f22254c2b9057a) (w 0x228c3de88ad0802 0xe3435b82cf05fa 0x22bc1bb81330722 0xb4c25486608803)) (q (w 0x14ee09684348a57 0x1adc16784630af5 0x19e41c8838d0ea2 0xd3c2df8aeb0e4a) (w 0x7d467c860900b6 0xddc4548355114a 0xc1c2008847115e 0xddc35a83908803))))) (q (w 0x118c20088ac88c7 0x2752200c03b115e 0x2d6c573446391fe 0x1ebc452457b9042) (w 0x4cc423857b114e 0x2bdc03b06ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,127007083225214),(4,15101255881),(5,17114734737),(6,17047003262),(7,4868323061667661521335324320628869),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,11275321384),(24,936845489248256133),(25,123707339964488),(28,8117486221324723634320),(29,52),(30,126457260597391),(31,57430765563183472143638661),(32,105007051874326),(41,963870935839670358),(42,574474001738252496559116836999),(43,855785096552194183),(44,896308691333349401),(45,247725470450524196),(47,131956026753228),(49,8781695141207252517064),(50,9445768898119472578713),(52,968375085491757206),(56,38387564128778438303883273),(58,486444288650149893),(67,255041945181172799619350069264),(68,21761550277852453192908804),(76,14942434717337666723916),(83,1085494517279514710),(86,1085478023397187747),(89,1459221260285812740),(95,756691059061342248),(96,7379454313387733991444),(97,936845489248239751),(98,2190762706779834206885264526352393),(99,1143998427991883804),(100,1216014784571498502),(102,328791911534084101),(104,792729751416569992),(106,13490257960),(107,11275567144),(108,16107044936),(109,123709958053959),(112,62127776047145),(113,4649056935967755509785),(114,70126220505419381507285014),(117,391835709247488007),(119,596751782997513995299716407321),(120,1248992834102805506112160620568759412317339688),(121,6198678028048606232605),(127,140202833830071),(129,508929300297293832),(132,702645114888167556),(133,10939588632),(134,1085497267669508265),(135,756674563970662440),(137,140203907670241),(140,123708817088660),(143,32040260853933970167242781),(145,436896997912944648),(148,70126220505428727356121113),(149,1080956278069231656),(153,1148550408882692249),(162,4685972942113311342617),(173,8117324083490995617832),(176,140203907301538),(187,436889297707253777),(192,4685981961960372756535),(193,65591236260552650184065161),(197,4685887360526050508828),(200,314470019349641102605624467500),(206,5172559208745083154613084496306308),(207,972895730905194649),(208,112710479151249),(209,8187912261),(210,306290355099563308956482127712567047667720),(211,228695839246394135167569430753749512691732),(212,8043753306917111496837),(213,8892344075504718643345),(214,534850852282945978051306119254),(215,86321394720868),(217,77077544396111991228653718),(218,86321528971364),(221,140202833543351),(224,596753597530400962062285152296),(226,122060220784775),(227,32038563600349104036790276),(228,441400596197974035),(229,47832446869511),(231,1148531717184864401),(233,4685981954812607537205),(234,2150190460839210879395577024684041),(235,2576145826152901534269038060470300),(239,1010191112170172821290177101856),(240,62128782958640),(241,572019280922140745),(242,72846303995927891519742044),(243,14647165198473687015494),(248,2150175606767665251916262741901337),(251,314470623812577938115381526544),(254,10773348923201055662084),(256,32040260709817681774321686),(257,1148541613997891741),(258,4501446956782230888501),(259,11544076420),(265,14430101687),(268,262460819745340580137078677510),(269,10847144907794660253702),(270,436896997912944672),(272,80273342496881),(273,391853303446970375),(277,3910993502292410744876),(278,831929559901807477600748306448),(279,8228216244057733922856),(280,819750800968704134),(281,122060220342422),(282,1035923583082487942),(283,140754602909879),(288,55530505183240),(289,596755109204251895895560527912),(294,4649056918375233847318),(295,1153054010859258061),(296,3800452665382795730999),(297,314470926044055363069950935116),(299,1148550411231920335),(300,123314935115213399097294926),(302,680112820079484981),(303,302089409440617826724214063148),(310,328793011045695495),(311,463924641380319239),(312,9408924972109419585698),(313,140754603090151),(315,2150187981331801415933833607741446),(316,4564081953459431477092547400220676),(318,38387305905895950953054252),(320,1806001728584532012),(321,92369446150184),(323,436899747228942415),(324,1033125766064871882756),(326,123616465476733266517180420),(327,14429905062),(328,86321998757981),(329,102266259734690),(330,1013427571419430952),(331,1148550411634589886),(333,1148539958354346064),(335,504463087085592613),(337,123708212748441),(338,113812205420694),(339,415982008896458601094965305367),(340,596758434119235748101247860910),(341,38387564232379374225776695),(347,30239925592079),(349,8191151594932064624782),(352,120407060545676),(353,508962286787174420),(355,7600914334117092573328),(356,9372026980913873797318),(357,572019282197389341),(363,132506252402889),(364,455608181330293347393578065993),(365,16040583295),(368,6778658893),(369,67294743415103637411759240629281194016),(373,1013428677172691077),(374,132503634845858),(375,174826577117230),(380,436900845800595473),(386,38387490413867435091746860),(388,1040450275608043655),(390,14698127508),(392,8117364618637226418316),(397,1297089472797876240),(398,21103786607840337279646418871726972932),(399,8043748802220925706402),(404,2576128493783278118354723858382920),(417,56629546852399),(419,132504641216647),(420,572024230469304367),(421,1148513574035144858),(422,85772107948056),(424,38387305919408949462204445),(429,4685936913317500477465),(435,67076719624269),(436,6530877071554545590414),(437,140200551743650),(438,101167352086678),(441,12819202210),(442,110621398472192531379150926),(446,1193503383168974875),(447,105015642783906),(448,9408668240540165521570),(450,549493036447866899),(451,441403896880578610),(452,972888032779903111),(453,72543519075642283448787076),(460,887298196832829572),(461,896305396087570564),(464,69824290562056),(465,486444289992458245),(467,17614299407966004495187798652459606020),(471,131951932645510),(472,112163609419908),(483,98531217821736868141146180),(485,1085494517682479270),(486,549501282114150408),(488,14646962506250126950404),(491,963870935705747542),(493,963883583378350214),(494,1035941177416278150),(495,8892321532763677368468),(497,1946361877),(498,38387305946409104467894297),(506,990904628500660357),(507,8523472967),(508,120960037658757),(509,15101288605),(511,132506252140713),(512,7896035210000220209207),(515,972836899918356521),(517,123314344715804304164331537),(519,314468810091798115645391298613),(525,1837526928123871308),(527,923326993851793540),(529,140203706269759),(530,932334193106534532),(532,328791911802544145),(533,986377388634980484),(534,17114259609),(535,119860593524899),(538,117658213859381),(542,454893802491289620),(545,9445818433316320460952),(546,8855513638850856026253),(549,1013427574103998550),(550,131956228079773),(552,56630687965263),(553,77076031272140709898616880),(554,1080985970789654685),(556,4686022487208381456452),(557,38387453479846891496267846),(559,7933005284632488460420),(560,463926291520200745),(561,5792966771261513433174),(562,572013781216280623),(563,314468808542086938928347389977),(564,14646962521644095184919),(565,4888570803206966886096614517293200),(568,38387453335714109019439118),(569,1153054008040243353),(570,140201625632918),(571,1085494518219399313),(575,238718270792998917),(576,277331515718223329419927584784),(582,311992930234556739539584827417),(587,2555846084481857920848830598127641),(589,277330608876325199904686833680),(590,1080987620258488521),(596,61026586763311),(603,2150190451166623618250239922814980),(605,101166881955934),(606,172881721430969232292391482495750862159876),(607,38387564214362226937290828),(609,32945885226422772210769926),(610,38387490413872933992087596),(611,900803498021822473),(615,1837518131762454546),(616,17614360282420730606039432969257631748),(617,572019282465882218),(618,38387305905878357156151340),(620,2555860940669245102572236379209772),(621,4169401060405856100425),(632,508963389520125997),(633,1769943792292634630),(638,999917878962102407),(644,15101255833),(649,29),(654,69824827506767),(655,1801492083522560018),(656,328793011515498503),(658,1085481869137510536),(659,9445881507353825190033),(660,8892344072205848141969),(661,4169324478868675223593),(664,999908531435061383),(665,262470492037476325644151463942),(667,140202162643145),(668,544758906843896893748045586566),(669,963854442896736309),(672,1153061707440677054),(676,990878239416172657),(678,262473817247639634066113069084),(693,972895729361297544),(699,101167352037511),(701,9408924962760080146487),(706,238706724847099912),(713,53332622925856),(717,15101255703),(720,21103705478201922894429261149361258540),(721,8892375605649576943782),(722,53332421566486),(723,8892344075504718643408),(730,213861857525859),(733,2555860939762476901350322098241609),(750,572010484829118496),(753,9408924972108949561510),(760,112711552966804),(761,391857152945356807),(762,423386198628032519),(764,508960090515800137),(769,1148550411231920273),(770,3911115110478942478382),(779,38085074275331565079068710),(780,13429734148748914294828),(781,8855437073259546484868),(783,15906472108),(790,9445881510652964102334),(794,8523368657783174144113),(795,13503521126143398363182),(796,171520924371703910905134335326792523653138),(797,13503584176538181550126),(800,17114734799),(803,1040450275608486041),(804,8855337954478413062225),(805,131957436235919),(806,67625804152854),(807,38387564236884622717698094),(812,684576283170218008),(815,4169450593401734242312),(818,32038563600349102895939588),(819,14646994047942407692292),(820,968375087236694163),(821,62129789771824),(822,540389502315041636290327293238212624064516),(823,572024229798355023),(825,262469585158563110243273089049),(830,4169324483266855952406),(838,809651173256853063110543130700),(839,69825297080375),(840,999917878961782916),(846,32040223973969267557703684),(852,2150079035656319750813036165931029),(862,213856219611140),(863,140202162233491),(864,216055242866692),(865,218254266122244),(866,9445768898119539810472),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,14647264289761727758386),(874,3252489),(875,1085491220020134033),(876,123710024220758),(877,4685896382570457301046),(879,3318031),(880,56631426015279),(881,247727118711201797),(883,3318037),(885,3186967),(887,3252503),(888,3173083187703512612868),(890,3350807),(891,3219739),(894,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(906,3252519),(909,3350823),(910,1769972931565568044),(911,1751958535203831884),(912,1783483730447679532),(913,1769972933713313868),(914,1819512527466643500),(915,1842030525603495980),(918,110621398517234025747955790),(919,3285297),(921,1806001730732277836),(922,283753167957860360),(925,3187007),(930,3350847),(931,9445818456959041732648),(934,3252549),(935,11953999126450435334214),(936,3318085),(938,7895895594564756512854),(940,3252551),(941,3318087),(943,1824016129241759820),(944,1787978535861379090),(945,1783483732595425356),(946,1040450275608289415),(947,218259904036963),(948,224307217989731),(952,887301493152866344),(953,302088200883787143912926838834),(954,8214690355266556165292223898001429),(955,3318111),(958,3911173669917072728105),(961,17114734807),(963,80273342496875),(965,80273342496868),(966,900800198816596040),(967,1143994578694602878),(968,131951194325124),(971,972895729361297556),(975,963850593599782998),(978,819735405523927094),(979,1035908187637710950),(980,684627416702812184),(983,463926290647785513),(984,657604719426961424),(986,972890232944042137),(988,105015575674934),(995,1765480327390117934),(999,1787970838340345860),(1002,8892267504960976068744),(1004,1008886589873487968),(1011,508946893221715985),(1014,32039854985043498058162180),(1015,6013967360491073511444),(1026,123616428434603792144596998),(1031,454892702778163205),(1033,463893304023654407),(1034,59379735519302),(1036,486444288650321940),(1037,16107003984),(1045,463918595274121235),(1048,391843405828792327),(1049,140202162569366),(1050,53331481591825),(1051,56628540219439),(1052,110621361578704934185582662),(1053,495452590436966473),(1057,486444289657053225),(1064,62266690315175158296526992),(1068,7268841412844082880644),(1075,1148518521434742934),(1078,70126220897290829648175238),(1085,262474118076966323544475885574),(1092,1013428677374091359),(1102,140200014717078),(1109,22542538678277),(1115,70126220505415531538866201),(1120,2324537473808440926213),(1124,26391030702085),(1128,1010197459584191178946355249228),(1132,7895909108658213396501),(1133,463922444504809545),(1134,436896998114320454),(1135,463924093772251215),(1136,8523595838),(1140,936859233143586951),(1141,572010485164662857),(1143,463922444504735766),(1146,572024230469492798),(1149,34088551882774),(1151,84122774044758),(1153,60480052568134),(1156,38085074455495893823635532),(1159,140202833838296),(1160,119307280056392),(1161,314470623812604960263304233004),(1163,7181353014),(1164,69824156344390),(1166,101715093667880),(1167,101708449775640),(1168,1040450275608436886),(1170,38387195225429858958237718),(1173,977381184965771318),(1174,28412966620526596182818820),(1177,30240126828564),(1178,32039854985043497118449708),(1179,999919526551462030),(1180,140754602623152),(1181,140202631938190),(1182,454903698095767557),(1183,17114521753),(1185,127008090284167),(1186,972890232944042131),(1187,9371959419221404950654),(1189,83570467905560),(1191,69825498669118),(1192,855766402572902542),(1193,1153061707440652496),(1196,140203907276969),(1197,140202833264782),(1200,972890232944042132),(1201,65289410539440822966583312),(1202,7969898764532966408337),(1203,7969822188495894020229),(1204,76775054650753708889129102),(1205,277332120402588647808677019694),(1206,391843405828882440),(1208,1013396238090027144),(1209,1463728159052120140),(1210,572010484829143110),(1211,34088551882790),(1213,454892702644117542),(1214,1153054008107524258),(1215,508960090381426720),(1216,4685909891719534927897),(1217,83015275585544),(1218,508960090515251217),(1220,131954817998920),(1222,328801260268757017),(1225,8523595823),(1227,4169401049959085973529),(1230,508960089106333764),(1231,22972247214590536647245830),(1232,8523296573793340145704),(1234,132506252411085),(1235,1459208065542299657),(1236,17114554525),(1237,900799097895395409),(1238,756683907134595081),(1239,12349530288),(1241,31133455808768451700531209),(1244,88859848194340626935234600),(1247,30240126844950),(1249,328785314934104086),(1250,140203706269879),(1251,238708374114467845),(1252,122407650351096630683967559),(1253,14765236371),(1256,3726571094801937383449),(1257,9371909852130196578344),(1261,828746454008922135),(1262,594278926303840326245927731336),(1265,67077793423452),(1267,120960775135253),(1268,8302025743849005637831),(1269,1499289),(1270,1153045214162247885),(1272,51682885181459),(1273,328789163828887577),(1274,60480052420678),(1275,495452589698629654),(1276,508946894765105169),(1277,1085481871150817416),(1278,572024230469492830),(1282,1013430327178879174),(1284,53332622417945),(1285,2089185),(1286,60480052568102),(1288,38387490413869084560539692),(1289,56630419439654),(1290,67627347927110),(1291,62129789599789),(1292,1153045214162165961),(1293,1153045214162190431),(1294,8523726942),(1295,140753663099042),(1297,118209782243481),(1298,9445818456959042117839),(1300,7969898764533234868357),(1301,3800421132487614603289),(1302,972878684850667653),(1303,15053052129185513529376),(1304,1085491220020125901),(1305,140749837713553),(1307,70126220757660545743331415),(1308,436862909092601864),(1309,252556090025577527100190015492),(1310,1153022671958851729),(1311,12752216221),(1312,140200082071718),(1313,123709958054038),(1315,4686022494356817854511),(1316,8855401035659521876039),(1317,12349530278),(1318,508946894630821896),(1319,436889300593090577),(1320,1040449723772100743),(1321,495452589698654246),(1322,53331481927712),(1323,140200014905497),(1324,140200484135007),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,8855121781692070961176),(1331,8855337954475728314409),(1332,1080943082117406761),(1333,101167352037529),(1334,8523726910),(1338,436862909226819592),(1339,391851654649405465),(1340,216195324518277137),(1341,508929300297359377),(1342,59380406648868),(1343,508960089106317320),(1344,262474420308376188456381071364),(1345,102266460979345),(1346,1787959290313760772),(1347,12349472831),(1348,15053052129185513554001),(1350,7584178224),(1351,132506252288157),(1352,932334193576419462),(1353,62127776071725),(1354,38085074460002242498510924),(1355,47832917008403),(1356,34088551653395),(1357,1013431426019033128),(1358,140752589643992),(1359,262472608247942953555219284000),(1360,12818825270),(1361,1004359347591520278),(1364,140754603065566),(1366,88859811125191751070040070),(1369,391843407506776071),(1370,122060287959063),(1371,7674750854955835465861),(1375,999903583431532686),(1376,508960090381459488),(1377,7584178256),(1378,463918595878494230),(1379,7932996253789706584092),(1382,1080987068220760240),(1383,139648446742581),(1384,122060220711095),(1386,567511831393189932),(1387,990910678700368020),(1388,876636),(1389,118761685852295),(1391,118759537975432),(1392,69827176046639),(1393,66498594654008728811045000),(1394,109406776270856),(1395,17114734768),(1396,33853833920188962826453008),(1397,486444287844851717),(1398,15101255863),(1399,277330608654923736974124187664),(1400,127008492937417),(1402,122060220735638),(1403,12282208403),(1404,7181475876),(1407,279806489139381418888288976900),(1408,47832447107091),(1409,56631425687559),(1410,56631627227183),(1411,59380540940324),(1412,463924644064911433),(1413,463924644199129120),(1414,454917440850272261),(1415,1824010627858006032),(1416,1085494518219350182),(1418,59380540940356),(1420,127558852305022),(1421,1153045214430691535),(1423,55531578957860),(1424,8523702366),(1425,1787969185918369801),(1426,127555698237603),(1427,140754603065569),(1428,56631627014151),(1429,67627347927078),(1430,72846340826363998915141768),(1431,360328107062009881),(1432,572024229395554336),(1434,4169450601101000327247),(1435,108312969494662),(1436,436889300592959505),(1437,62129655373895),(1438,831924723608170158329017245737),(1440,127008023060630),(1441,140202162593975),(1442,932341889620869256),(1443,972895723387936791),(1444,17114734814),(1445,314470623664994976676645617668),(1446,572024229395554366),(1447,69826370846779),(1448,1157557605855379484),(1450,14429913271),(1452,33854018585804027250196524),(1453,1148550411634221218),(1454,8781690633209578283134),(1455,972878685119127688),(1456,981902380337037398),(1457,8117540284860613075076),(1458,972895730502393991),(1460,454903699236659205),(1461,436896997912944662),(1462,140753663148177),(1464,29139474259987),(1465,423386197419933721),(1466,14942434715138039472204),(1467,14610393321811267543116),(1468,906210194089666827543604756526),(1469,62129185620016),(1470,1148539964663324862),(1471,69521204589664901388222612),(1472,1787976884513071108),(1474,8892375579258210533540),(1476,486444291670548557),(1477,7248511067),(1479,118761685901513),(1480,1040455223477985487),(1481,118478493705750165850341382),(1484,1148550411634614491),(1485,792713258406576263),(1488,55531914502217),(1489,98531513046213137300832328),(1492,17614360175956980570034520299795529732),(1493,56631426162767),(1494,314469414886758323486005493805),(1495,1148538315999994054),(1496,1148550411634417862),(1497,1076486768202145926),(1498,455617248938158362201187606598),(1501,572019282331623504),(1502,463904850171043881),(1504,534855082711522775972787028022),(1505,122060220588185),(1506,508960090515644448),(1507,69826572492892),(1508,508966138030718993),(1509,8486475169636828758150),(1512,508963389319012425),(1513,972878684850651271),(1516,55617339782617703767531593),(1517,824251100920053800),(1521,14647106647829904506884),(1522,2150168177918503742550628840448004),(1523,62129320009796),(1524,17181958328),(1526,508946894630887441),(1527,51682885427219),(1530,3959873558),(1531,1013411081496985736),(1532,391858252256043033),(1533,1148541614534877319),(1534,436878302859436054),(1537,990910678767476869),(1539,9445818456959444811921),(1541,1148545463832142025),(1542,120411020517526),(1543,1013431976714764369),(1545,9445881516150522241214),(1549,8523489359),(1550,262474118076930293647676858374),(1552,118761685901462),(1554,56629546967087),(1555,1153045214564909213),(1556,122060287959175),(1557,11953940559863398596612),(1558,72846340682231216505757705),(1559,127008492937351),(1561,1148538314254688406),(1562,1013428676904329349),(1564,69521425955105635424600198),(1566,262472003637472711597468532780),(1568,140202833838288),(1570,1013430876934627529),(1572,1153061706366836926),(1573,7674768869354344947848),(1574,8892253978219175354504),(1579,7969898764534979698823),(1580,140200014823574),(1581,140754602909886),(1584,1787958190802116614),(1586,15089828488004130512916),(1589,314468809833471633321831620652),(1590,88859848212345678522023942),(1591,549501282114150470),(1592,29319919473868721944207383),(1593,981897982155882520),(1595,104465886920857),(1596,7600914342913118437519),(1598,7305658333200229924999),(1599,8523595835),(1600,69823398966405338145874054),(1603,69825498636335),(1604,508963389520125993),(1606,5192893613644031880426393366282390),(1608,2576168108166914279373718675644460),(1610,62129185718308),(1611,1144046261781381296),(1612,972878135094853780),(1613,436871705521192977),(1615,3468379737510098706453),(1619,633902376145341804362129260566),(1620,572019281996030039),(1621,69826371133527),(1623,140202833797270),(1624,122060220711065),(1628,69826572509278),(1629,9445818456959444689053),(1633,53332421533776),(1636,62127776063527),(1638,14610330271413866733609),(1640,67077793497165),(1641,84122774044726),(1644,314468810017979606455237853228),(1647,30829305680793252013326340),(1652,21762140573662811898560516),(1653,508967237542551600),(1654,1008926177124515936),(1656,436896997912944708),(1658,572013781216305199),(1660,454892702778335252),(1661,32040076413534073967443996),(1662,572024230469533775),(1663,486444289657053205),(1664,572004986935435337),(1665,14610298741271156154444),(1666,120959769190533),(1668,391847256133115929),(1669,144296838845400745107508655620808259977220),(1670,6778798125),(1671,32039854985043496782905388),(1672,990910678700368005),(1673,69825498636350),(1674,69826572509246),(1675,572007736318550042),(1677,2150158273491089243907087965470759),(1678,120956816408709),(1679,262474420123940274566078980100),(1680,123314603060307073816019021),(1682,7248511027),(1683,454892702644117512),(1684,972878684850643080),(1686,262472305868950137102397931536),(1687,4169455102501000265774),(1688,8486502191785355886792),(1689,1013411081496887429),(1691,53332622925904),(1692,463901001410486280),(1694,262473513614020486333089488900),(1697,104465954168871),(1698,77380660758732454326886425),(1700,463918595744276548),(1701,328789163828871193),(1703,314467601055266492132563820548),(1707,262472304688200871703444946960),(1708,34155954870293305093595161),(1710,8523710556),(1714,140203907670199),(1715,495452590168531017),(1716,572010485164728400),(1717,4685981954812607651913),(1718,140754602934455),(1719,972878685119127702),(1723,391853304319385607),(1724,7248535643),(1725,32038674262801895154302980),(1728,495452588557656105),(1729,17614360175956980680733000241349074965),(1731,123709488234653),(1733,572013783632502857),(1734,277331515939669825596911108140),(1735,463926292795170823),(1736,436891499951816712),(1740,360328106927792153),(1743,123709756735696),(1744,1842020078028251140),(1745,828762947018981512),(1746,328784215422476295),(1748,906210194089666827543739220009),(1749,12752191537),(1750,1144014920800567422),(1752,8523210791),(1753,2150173131189928839054456491794476),(1754,1148540514217672758),(1756,67103315448891719419166745),(1757,66799645494767073151221893),(1758,141304357847136),(1759,121509860581509),(1760,17114734761),(1762,508946894765039623),(1763,8032114009533614246626035360825368),(1767,981897982156013608),(1770,56631627382820),(1771,66497635477360091644084278),(1773,62129789706288),(1774,62129185521700),(1776,144128933447737351),(1777,8264848494286016135264),(1778,783720904035377307),(1780,118478530806414892184436742),(1783,508963388110798895),(1784,10847144917140509089798),(1785,10847144930335655264275),(1789,1008906931979452512),(1790,572024230469156911),(1792,67102135280663800927461526),(1793,572019282331172911),(1795,722987208043732522256977526788),(1796,1013430876934627473),(1797,58829375463477),(1803,391843406298685460),(1806,3431418694817707868166),(1808,262472608284899501991146864644),(1809,572024230469533743),(1810,495452590436704303),(1811,508963389318815791),(1814,279805279438555332391464910852),(1815,59243748473242993550229637),(1818,1044962114592628775),(1819,4685981958111746515017),(1820,9408920467961177161878),(1823,463924642386616327),(1824,91812912341014),(1826,567511831393173543),(1827,38085074311361461878095894),(1828,2555846079644604931220195871236118),(1829,508960090381033489),(1832,436865108451426312),(1833,567511831393247278),(1835,262474421489161483201370275844),(1837,932355635596632200),(1838,15089828479207433445385),(1840,436889300727111688),(1841,963883583378350223),(1842,486447590205202473),(1843,4169401049959085973521),(1845,8892407130847169839230),(1848,752156666665181192),(1849,932355633516216456),(1852,972878686863958152),(1853,391835709717291015),(1854,4169401049959085973511),(1855,77077212138522240963813526),(1856,1148544913472348343),(1858,3210062261837581459476),(1859,18777495598732707600222072007502741510),(1860,328780366661976081),(1861,62129789337645),(1862,311994441502579288907440308268),(1867,328785314934104084),(1870,13429734148748914237484),(1871,1040442027123286151),(1873,727939572700690847966047551493),(1874,120956816334981),(1876,114912388489348),(1880,30830818381368988665061396),(1882,70126220505421030774726681),(1885,65894058146399393546289284),(1886,423386197420032007),(1888,3726571094802407170073),(1889,727939574434689301093657149446),(1890,2951807851951936446485),(1896,69825095983126),(1897,571987392802971689),(1899,1008890439170834528),(1903,463901001746030614),(1905,1153054008510062745),(1907,3800421122591875735577),(1909,33853833920188962692194320),(1910,436889300727177233),(1913,454917443333464069),(1916,1076482913400971337),(1917,122106193731488467680346156),(1919,463926293466570784),(1920,15053020599040051101772),(1922,4685981958111276490793),(1928,238713322386694149),(1929,508963389520404559),(1930,17046528094),(1935,158880638222340),(1938,572019281995980887),(1940,11953940563712092479558),(1942,1842001386330562566),(1944,495452590235639891),(1948,3800421132488487018521),(1949,990902432094724249),(1950,1463717709329129476),(1953,1085487370991116421),(1954,463922444504342535),(1955,495452589698260999),(1956,4058747614811174461495),(1963,1033125767164584837124),(1965,123709958054086),(1967,131948576776265),(1968,118761685434439),(1970,7181492262),(1971,8486470657789723353222),(1972,7181492294),(1973,8052379073469495423900540716916757),(1974,495452590638030895),(1976,67103315448891718815129608),(1979,3726571094802340061209),(1980,55617081717384836699832340),(1990,554004883889045550),(1991,279807093676060184251115978796),(1993,1044962120633180246),(1995,633902376145341799963143225382),(1998,463914747386470468),(2000,495452588758982663),(2001,702641815212294197),(2004,69826371051599),(2006,69826370822199),(2011,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec4388d6500c9 0x22b435a83770266 0xcdc77186c480cb 0x15ee6e088ac8267) (w 0x16fc49984c31ba9 0xcf41c744c38b66 0x229a2bec3770d6a 0x21c44108b5b01de)) (q (w 0x15ec3ee857d108e 0x1fea077c065115a 0x1ef403f8585147e 0x2b9c17683030076) (w 0x1f7442383711042 0x25640778065115a 0x1fd2032c8ad01de 0xb4c6f740ef86ae))) (q (q (w 0x100c04a839a8af7 0x1b8c3364095881a 0x10362ac8b770b16 0x2dcc4c089251a9d) (w 0x4742bec557027e 0x1ea451c87b08b3b 0x165c41a8d028b3f 0x319473d8f2c8b5b)) (q (w 0x13a22ecca2f0b7b 0x155431283bf13ea 0x184634d80268bdf 0x2db43d984290075) (w 0x9c35c88e106ba 0x1d1a30eca091092 0x1f4c287863f8d72 0x187642287f10c3a)))) (q (q (q (w 0x1874424835706a1 0xd463f8884f004e 0x7da0d5c1ab0181 0xe741f783eb0102) (w 0x24640d5811109ba 0x159450288550766 0x161c42785171732 0x2442285090fa6)) (q (w 0x14045c88a9b0ca2 0x12bc28085a683ef 0x7dc5188dce8b4f 0x4d42808b911536) (w 0x6ac2948a9a83ef 0x30628080090182 0x6ae28483e30fa5 0x128c0d58d870fe1))) (q (q (w 0x14243e981350182 0x2a6c2d38dce8183 0x34c2060c56f0182 0x7dc06084270aca) (w 0x15bc52180090a02 0xec05f82828183 0x2fe2b785011852 0xec1ab8ad70fe1)) (q (w 0x242808a9b017e 0x7de3b884dc8357 0x7dc296810f004d 0x2e4442680c110a6) (w 0x2fe05f85010356 0x14b401386b90255 0x12942b98e090b5e 0x43e3598c128183))))) (q (q (q (q (w 0x128c35c8a1b06a1 0x4ae06a80bf108e 0x9c09580f310a5 0x3072079c84f0fe2) (w 0x26fc1aa88fb06be 0x2fdc01d8135123a 0x2934033806b12e2 0x4b4151839d1a92)) (q (w 0x279c0bd412b8926 0x1f4c4d682a717da 0x214c24983490256 0x21143438b1b0d72) (w 0x161c42780d5004e 0x3043d980bf108e 0xea060c0f30a8e 0xa9c0bd807b063a))) (q (q (w 0x3544228587109e 0x211c013863f10a6 0x35a079c111017e 0x3ce07987d3025a) (w 0xecc42685f70591 0x13741ce83eb1a92 0x11e4013869b01e6 0x211431f80c11536)) (q (w 0x3ce05f884701aa 0x1824031862109a5 0x7dc426884b0bee 0x30454d8853109e) (w 0x9c06a80bf0c7e 0x4b415387d280c7 0x12fc3f884c909d6 0x161c42782cb04a6)))) (q (q (q (w 0x18fc429802703c6 0x35442280bf108e 0x18e218884b00c6 0x18c02f80f31b3d) (w 0x5f2031c63f0182 0x198c0ee8487018a 0x183c1ac870714b6 0x86c60e87190532)) (q (w 0x78c155862b028a 0x30609f8bf506b6 0x30442986b90885 0x21042c3880d109e) (w 0x143442280bf108e 0x18c28787d3004e 0x31ac1508bac8183 0x246453b855b0aba))) (q (q (w 0x210406083bb0bea 0x143c3e98587109e 0x211c031850d108a 0x5f2060c027017e) (w 0x213c13c831d034a 0x732062c0cd004e 0xc340cd813117b6 0x15cc23540f38ad2)) (q (w 0x1ae41218b6d0726 0x31409a82a710a6 0x20342a3803b01e6 0x1f4c05f88470b0e) (w 0x18c28688450a1e 0x18e06080d706de 0x1d14275813f06c5 0x2fe4b588d10992)))))) (q (q (q (q (q (w 0x3061b1873b0ef1 0x1cf46f88b7305dd 0x14bc3b187230e2a 0x2384643884f1ad6) (w 0x21242ab868706ce 0x31606a884500c6 0x14bc05f834f0315 0xee41dd80c512d6)) (q (w 0x32ac42780d5108a 0x1a1c1b388e1190e 0x21241fb85571412 0x11ec63840bf80c6) (w 0x132406a88450db6 0x2fc4c0897509de 0x2124343855706ce 0x70205fc02700c6))) (q (q (w 0xe42062c54b0966 0x78c35d840f123e 0x23841ae884f0ca2 0x215442484df13a6) (w 0x25ac12880f081af 0x1b24347872481e3 0xb640238077123a 0x132c27783550246)) (q (w 0x35c0788d01076a 0x21142488d690a5e 0x4b401d884f01aa 0x321c65580bf0fa6) (w 0x2154343836711c2 0x18c42484df13a6 0x113c1868dce81e7 0x4ae05f87d3025a)))) (q (q (q (w 0x236c1aa834516b1 0x3c4264852f1a2e 0x213c42980c50256 0xd9c6438cab0076) (w 0x18c42488e10d0e 0x35a078c0d5108a 0x21140788d6b0a5e 0x215401d80bf01aa)) (q (w 0x18c42484df13a6 0x1fc430880f30f66 0x320205fc03b06ae 0x6f402e803d016e) (w 0x13fc700811103a2 0x28740b3854f034e 0xd7463582bd1082 0x14d42968845109e))) (q (q (w 0x17640682ad0a5e 0x1034420805915a1 0x213c02e88e10a9e 0xd543438b31108e) (w 0x31423b8dce80bb 0x1ecc088830d109a 0x186424881a71922 0x35742cc859510a6)) (q (w 0x24d43c9805d12fe 0x2fc423884f0e3e 0x1a1c59880d5108a 0x1761aa80631092) (w 0x17206bc5530b25 0xd5c3f880d714aa 0x212401380d5108a 0x2a1c47d405d80c6))))) (q (q (q (q (w 0x2b440b98841067a 0x214c181805907e6 0x12140d1854f03a6 0x2fc42383670a6a) (w 0x354422816d0d0e 0x21240ec87b3004e 0x8bc0e840f180c6 0x594065835d089e)) (q (w 0x162c0ad88e104fa 0x2124427852d0a5e 0x3ce05f884700c6 0x145c19e82131b9d) (w 0x211c427827d0976 0xc0c1aa816d017e 0x212447581d90f66 0x4ae06a884500c6))) (q (q (w 0x31ac0a2c4a90d45 0x154c56889351082 0x3cc475812b0a9e 0x2fc423884f018a) (w 0x1ecc06a88450d0e 0x212402c835503b2 0x33f449a405980c6 0x123c1a4852f0d2e)) (q (w 0x213c02c885303a6 0x211434380631092 0x1fc4078835501aa 0xd3c02e802706ae) (w 0x373c0aa8c20804f 0x35456b854b0a86 0x9c3e98505025a 0xd5c3f880bf108e)))) (q (q (q (w 0x153c7b840278076 0x2a2432d405985f2 0x18e34683c280bb 0x51a05fc0510431) (w 0x11f432d40c581fa 0xd246648b2a81ab 0xabc59540f18c46 0x13447d40f395c2)) (q (w 0x1446e2412b92ee 0x62e19d802682b7 0x79a0a2c3610289 0x116a0cdc7630936) (w 0x69660d862f0aba 0x69e1b083551df5 0xb1a0d5c34f0e49 0x100443841c1854a))) (q (q (w 0x79e7a1840483a7 0x19220fbc10b1059 0x2ecc35842139356 0x90e00381f6845f) (w 0x9a128c6091161 0x15746d940938126 0x1e945118bc084a7 0x9a6134802684f3)) (q (w 0x11f405984e51d0d 0x71c2958749137e 0x7cc0fa80050d7a 0x132426583071566) (w 0x27241f740b3869e 0x1c9403e802d079a 0x2cc499805b0512 0x19ec26584c9069e))))))) (q (q (q (q (q (q (w 0x2ce18383551566 0x121c34286890ebd 0xfcc6ee8769076a 0x22ac016821107de) (w 0x121c6d441c780fa 0x1a1c34486930ebe 0x278c6bc854c84fb 0x9f434287690c12)) (q (w 0x2fbc2768ac508ae 0x1e8c0e386c31702 0xd3c39087250e4e 0xd54559893300b6) (w 0x3e345bc41c7860e 0x1e8c11d86850d0e 0x1c843938b010ece 0x7d40f98307000a))) (q (q (w 0x9ce35a827284fb 0x2d62141c341169d 0x18345dd42a788ba 0xb1e0158f568557) (w 0xa8a164c50d1869 0x5340ab801d10b2 0x184c0d18b1485b3 0xc761cd8ad085df)) (q (w 0x235c4628be71199 0x22ec00488a0868b 0x1e2c100803a86a3 0x1e7c09f80270f0e) (w 0x1e4435c89ec86b3 0xf8e00483b10a02 0xd742a786b91919 0x20b42f488b701ca)))) (q (q (q (w 0x5b409f835b02d6 0x1e7c3d2828b0f22 0x143c35c85b086b7 0xd6c1ac44058fa2) (w 0x111c21087a5080a 0xf8c1d5878d087e 0x1f421acc7910732 0xea1adc1eb18ee)) (q (w 0xed4468871b1d86 0xd6c042898d1e72 0x9c6bb831906de 0x1e1c110835907fe) (w 0x1e343c58431073a 0xe641f1879f0756 0x310441e43598f22 0xe64223843f06b2))) (q (q (w 0x1e9408f803a86b3 0x43400e80270066 0xec430f83e1151e 0x1e1c11087910f16) (w 0xf8c3cf8399050a 0x118401d410d86b2 0x9c61683ee850b 0x2ce41d987b1131a)) (q (w 0x2cdc1ce87910bc2 0x4343ec839903d6 0x3ddc1508ae886b3 0x7d46a585c5069e) (w 0x17a4013803b1672 0x1e44053878d06b2 0x1e2c1ce87870442 0xd661cc810d0fb2))))) (q (q (q (q (w 0x135c7bc81351795 0x6fc27f435b8222 0x3d41ad81b70386 0xd5c00e87d504c2) (w 0x112422383990076 0x1e44180841d07ba 0x4dc01586cc81eb 0x35c0be817f0836)) (q (w 0xec475480f48057 0xe743c68b390f62 0xaa4013810d0fb2 0x2ce420e87b10602) (w 0x1e443c683b11d52 0x181c01383990516 0xe7408687d9162a 0x1e3a06bc78b0f4e))) (q (q (w 0x76435a844f0056 0x9bc3d886770552 0xc1c03380a907fa 0x2e1417f87a504ce) (w 0x7ac59b87870076 0x4343ec87a70516 0x35c1cc87910bda 0x2c5401386070c26)) (q (w 0x1e9c2d98dd5050a 0x1e7c3c5839d06b2 0x17a419d8b2481af 0x7207ac1f70fa2) (w 0x33e408881bd0a26 0x111c22480f5004e 0x9e405383070762 0x1f440fb88110a0a)))) (q (q (q (w 0xe643c8879f01ae 0x6843d840a78f16 0x4b43c683b1149e 0x4343ec8357003a) (w 0xe743c880f5004e 0x35e1cc87d11022 0x6de194851d1225 0x19fc06b83e10486)) (q (w 0x210c2e082a10c26 0x3d4408802703ea 0x1e1c11087910216 0x4343ec8399073a) (w 0x1a06bc0a70f16 0xa84309867f036e 0x118442185c1105a 0x88401d83e103ea))) (q (q (w 0x1e2c1cc839d0f0e 0x1e053810d0fb2 0x112459c85250f61 0x1e341d88ea9015e) (w 0xe743c88239000e 0x35c0b6810d0fb2 0x1e3c75a87a4800f 0x20b42f185e910da)) (q (w 0x3e403383ef0772 0x9c17f839903d6 0x11247548791000e 0xe743c68b390f62) (w 0xf6c08687d901ae 0x29c26f83b1083a 0x4fc53a87b081eb 0x99c3d280670152)))))) (q (q (q (q (q (w 0xbfc07a85ed015a 0xe640f58b370f22 0x29c003802701ae 0x9a003c10d0fb2) (w 0x12d424e40a78bda 0x35e285819e815b 0x6a207ac16707ad 0x143450c40f98262)) (q (w 0x67e35b8be8821b 0x36320d4c5fd1d19 0x18c47b641b78bf6 0x70e2fe896a837f) (w 0x18d20fbc0b51b75 0xacc07942438a0a 0x986315864e81e7 0x692142c37910a1))) (q (q (w 0x7cc00241a5877e 0xa2e20a8912800b 0x9a150c2f1004d 0xbd401342a985e6) (w 0x7fe0ff802685e3 0x9a172c2e5004d 0xbfc01342f385fa 0xbf62f4802685eb)) (q (w 0x9a17fc5eb004d 0xc040134329866a 0xba617480268603 0x9a173c2e7004d) (w 0x2a401340a5814a 0x2ae05580268153 0x9a04fc09f004d 0x23c013409b8136)))) (q (q (q (w 0x25e04b8026811f 0x9a19ac339004d 0x8a4013421f843e 0x89e11380268453) (w 0x9a051c0a3004d 0x96c013425584aa 0x896112802684b7 0x9a132c265004d)) (q (w 0x9ac013426384c6 0x9e133802684d7 0x8d2118c2390461 0x8e42fb42358472) (w 0x2be11c80ae84cf 0x18e211cc2390679 0x2b420143398bfa 0xbd4135433b8a0e))) (q (q (w 0x142c0558408867b 0xe6c4c184fa86b3 0x29c0548b2c86b7 0x1024033835a86f3) (w 0xde43d881d90a06 0xcec67683590f52 0x1e44003878d014e 0x1094215841f0736)) (q (w 0xd663188a468677 0x1cf42668ba906c5 0xc4c0ed871d0d0a 0x23842978595069e) (w 0xd5c3838b750ebe 0x1022189c68706b2 0x4ca1adc0ab014e 0x1ebc3d283710d6a))))) (q (q (q (q (w 0x14443c5803b06b6 0x1c3c88bb10f4e 0x1a4c1c241338736 0x3d9c3cf8a5f1502) (w 0x2c1c1a787a50c2a 0x1e1c0fa8ef30f5e 0xd6e2d985c70f1a 0x1ad417a818b072d)) (q (w 0x38921ccc79106f3 0xd6c1cc43b18952 0x42c3c5803b0266 0x20c4d3410b82da) (w 0xb3c181824b0f62 0x253c3a8835d071a 0x11841ac89350e4a 0x1e1c2d982ef03ea))) (q (q (w 0x1e2c343866f0f22 0x1e3c1aa834f066e 0x23fc034410b8216 0xbd425d85570f3e) (w 0xe6400e878f0316 0x3e8a034c79106ae 0x1a43ec835b8546 0x24fc3cf4069800e)) (q (w 0xf5e5ba872c8733 0x1e8c15187d911d6 0x184c3928727003a 0xd3c3d783570d2e) (w 0x1a1c1aa805b080e 0x1e1c0fa83990f1e 0xc1c03480070442 0x1e2c3cf850504f2)))) (q (q (q (w 0x1e9c0aa89208733 0xe643c6878b0f5e 0x1e7c282827900d2 0xd6e003835a84f3) (w 0x1e2c3d7810b0f49 0x42e034835b0fb2 0xe660f583cb085d 0x2543c784791ad1)) (q (w 0x150c2f383990266 0x144479d89610a5a 0x25609680070f22 0xe4c52b82c50461) (w 0x39ac35a8b5b0bca 0x107c1cd87910f1e 0x23ac0e141338856 0x16fa118ca7d0c26))) (q (q (w 0x2d6434b8d010cfe 0x321c655828b0462 0x18f45ae8aa88463 0x8c43c781330d6a) (w 0x42c3d380950f1a 0xd3c1ab8355003a 0x8843c3835b0fb2 0x7d413c84df0f22)) (q (w 0x1a601d80690f16 0x18f458c839b0bb5 0x35ea04ac78f0f22 0x3ddc693834f009a) (w 0x1e2c085c08513a2 0x1e1c74b89c3022a 0x4ce03487a91e22 0x1d3403f876f0459)))))))) (q (q (q (q (q (q (q (w 0x118440983a5133e 0x16542a78af10f4e 0x101c0fa86130d2e 0x4cc3c685030f16) (w 0x1a43d482211e22 0xac1e188388267 0x2c2c26187570f36 0x1ec409d84f3106a)) (q (w 0x16cc3d2817f02fa 0x1e9c19480670152 0x3e4c3c58265004e 0xcec05381e903d6) (w 0x137c11087870f1a 0x4cc17a80690f52 0xca4195402b8f22 0x7ae1b781e9844e))) (q (q (w 0x2a1459487a50f4e 0x1e1c20d87630d9a 0x8b609a80690f52 0x1a43d4831502fd) (w 0x9e65a4878e8463 0x1564162cae70f1d 0x4cc17a847b0b2e 0xc721adc02b0f22)) (q (w 0x1ea409b87a50fde 0x2ddc162431d80d2 0x1e1c2a7831d1646 0x1e4417a80690f52) (w 0x25617e8094863b 0x2c5409b87a70db6 0x14bc34b83e9045a 0x1e4418e85950b2e)))) (q (q (q (w 0xc7603487a902f2 0xac099831506b6 0x16fa118c23103f6 0xd6e18b86810d2e) (w 0x3dc45918b7704f1 0x165c2a7835b022a 0x8c43c887870b32 0xac03487a914aa)) (q (w 0x2c8c116817c84f3 0x1d8c116c11d022a 0x4cc3c3852f06b6 0x1a43d48a550462) (w 0x8c6015827908f6 0xb163c885530589 0x1d8c034822d0f51 0x24f418e422d8f0e))) (q (q (w 0x1654162822d02fe 0x295413c847b0462 0x4cc17a80690f52 0xae3c5802b0f22) (w 0x4ce21e816f0401 0x92c12382991dd5 0xa3c4fd8234845b 0xd6c3c681e50972)) (q (w 0x8b40338175010a 0x7d41a781330f4a 0x1ec43c882210f0e 0x1a43d4802b03b2) (w 0xca45aa41e58f16 0x8d649987a50463 0xc4a13cc329135d 0x307417785b30cde))))) (q (q (q (q (w 0x1241a787250d0e 0x23ec4df82b51c8a 0x1e1c0b982790f4a 0x1e440ec87b10606) (w 0x79411a81f903f6 0x1e2c03487a90056 0x1e3c0d38a6c851f 0xd3c3908ae70952)) (q (w 0x4ec09b8a850d92 0x7643d883030f0e 0x8d40fc81fb0f22 0x794147817b0056) (w 0x8d603487a90f16 0xc0c11a82790f49 0x1e4401581d90f62 0x8d603487a903ca))) (q (q (w 0xbf42d18ebb0bc1 0xc340d084b70f4e 0x26fc1048355069e 0x4540b782790f4a) (w 0x79411a8111023a 0xac0ec87b10606 0xd5c00e87910f0e 0x1e4200ec0690f52)) (q (w 0x15bc613402b812a 0x1f6428086b91f46 0x1cb200ec791003a 0xee41da86870f46) (w 0x24f41f8878f1b42 0x2043c58a0b02f6 0x1e343d8811108f2 0x2a3c36b84dd0b62)))) (q (q (q (w 0x1ea400382210a8e 0x1ae400e879f00d2 0x1e2a78fa30f22 0x1ae40038c271f45) (w 0xca41ca40078f22 0x34243d2409585ea 0x1a43d4835d06de 0xbd20f2c01d0f3e)) (q (w 0x1e441c982cf1d82 0x1e2c0f280690f52 0x14343c687910d72 0x1fc2cf4007800e) (w 0xe4c5b682f50f62 0x1a43d481e50f22 0xbd453c87b08443 0xc541c98b6d059e))) (q (q (w 0x1a43d481e50f22 0x79600387d90442 0x792110c2f515cd 0x24ca0f2c7910d6a) (w 0x1c7439e83631ed6 0x238464383550e42 0x1ea40f2878f0aae 0x1e7c1a7878700d2)) (q (w 0x8d600387d9003a 0xd8c39e83550e39 0x321c08e857d051f 0xa3a162c55711c2) (w 0xd3c11a82c51266 0x1e3c2ab88e1190e 0x1e7c00387d903ca 0x1e1c03487a9003a)))))) (q (q (q (q (q (w 0x1e94194838c846b 0xbd43c581fb0afa 0x155c470835d0f22 0x743cf81e50f1e) (w 0x1a43d480070fb2 0x1c0fa878a800f 0x7601d8007846a 0x20e4264828d0f45)) (q (w 0x79641583b90b76 0x6d63ff81b50f81 0x1441dc80cd19bd 0x5ec0118316846b) (w 0x19a400e42c5823a 0xcf212dc03504b6 0x7fc1bf42ef8652 0x7fe1948269065a))) (q (q (w 0x15642c483491269 0xa4a189c6870a6a 0x2902174c2f105d2 0x30a178c2270652) (w 0x189406a431d8622 0x1d4c23e8f2881ab 0x1bc59186cd0ec6 0xc7400e433d80f6)) (q (w 0x17344df436395ee 0xe5633f813f17f2 0x34ca1ccc1271931 0x55c00e439b813e) (w 0xe620abcd29031a 0x15c00e4399829a 0xdc16c405782ae 0xa8c0968d6f031e)))) (q (q (q (w 0x2b1201bc50f066e 0x2312151c3b91426 0x24c00e42d99912 0xd3c38e415782ae) (w 0x14fc2a28c72874b 0xf8e304840687b7 0xcaa1f4c0930ad5 0x22e20b4c22502d2)) (q (w 0xffe28183fd87c6 0xc2c68f804d1475 0x7d467c893d02f6 0x2382202c9d1010a) (w 0x33f4302835d1af2 0x1a1c30483cd0726 0x3ddc6a582cf0d76 0x22e434d88b5010a))) (q (q (w 0x1dd4392440d83ea 0xd3c1618e23163e 0x1a1c3048355178e 0x103444a83ff1146) (w 0xffe45c81f5116a 0x1036025804f02f5 0x67220ecdbf1805 0x14dc20e8baf0a86)) (q (w 0x107e0c5818e833b 0x10860a8814b0039 0x107e09680ab083d 0x21ca1fec27307f9) (w 0x22e441287af08e6 0x22cc1f18dbd07c6 0xff6458841f07fa 0xf4e1e982290bbd))))) (q (q (q (q (w 0xec20fc3570ff9 0x10ae17a8938884b 0x10be049818b0319 0x110e0c580ab0319) (w 0x13dc223c03d03a1 0xfa60c583e88893 0x1ff445983cb1b7d 0x1ebc1048d051172)) (q (w 0x26fc00e83e3023e 0x4d40a581510316 0x22c445a8187031e 0x7fc103411f8076) (w 0x89c13582690542 0x24c6f1415185fe 0x47a0ffc189031a 0x244405583891dae))) (q (q (w 0x29b208fc18b112a 0x47c1dc83051e92 0x81e01d887306aa 0xcac1048a5d1161) (w 0x62c1dc836f02a6 0x2ac56f445b840e 0x81c22d88951222 0x315c1cc801c840f)) (q (w 0xe141a78d0b003e 0x16cc6c781f51a1a 0x22d444a89111162 0xec103868702da) (w 0x2974615445b866e 0x61419580670412 0x1d3419b836f02a6 0xee448c8d8b0ec6)))) (q (q (q (w 0x11ae45a81a508b6 0x92c1068b3d1269 0x1f41a7824707e2 0x22d438f876b03e6) (w 0x1276096841e8937 0x362c48c849b08d6 0x81c0d2845b0772 0x1ebc458445b8076)) (q (w 0x116c24dc87308d7 0xe8a103c03b040e 0x47c6f986c903f6 0x1c5439282071162) (w 0x22d434381450e42 0x47e4f5887306aa 0x2bac58f8cd91259 0xd5c08f843d03ea))) (q (q (w 0x1a1c0a2816d0d32 0x21cc4588355116a 0x3364396411f93d6 0x1e8c34386130c12) (w 0xb9414943a38e4e 0x62c0cc80bb071a 0x6e40de87d906ba 0x4ac559812d1396)) (q (w 0xd5c08f87fd008a 0x20941d186990a5a 0xc1c1aa88b1116a 0x21cc1038687028a) (w 0x7ec58640bb93d6 0x19fc2778b81101e 0x2ec28e855d07ee 0xd5445888b50e42))))))) (q (q (q (q (q (q (w 0x21cc3438145060e 0x2ee01d834f13d6 0x47e11382fd04d5 0x19720dcca0d1161) (w 0x22ec13988b904a2 0x81e15e82b10176 0xad410381b91165 0xff42124207857a)) (q (w 0x25ea128c03b0a22 0xaf6169866b0572 0xec13988b91162 0x1aaa1d1c0bb1176) (w 0x188431383fd9b7a 0x21cc1b881b9084b 0xe8c459820d12ee 0x81c01d80bb1176))) (q (q (w 0x10946a181b88747 0xe8c05d88bb0316 0x8544bb44259166 0x109222dc8b30076) (w 0x22ec22d887306e2 0x612212c2070176 0x1f9c3df445b893a 0x116c05580a5112a)) (q (w 0x21cc4bb88fb026a 0x109413988b905e2 0xec10383a30316 0x24ca103c0bb1176) (w 0x2b521d1c02f005a 0x1e6c4bb863b142e 0xeec1d186c119be 0x293407d83f1076a)))) (q (q (q (w 0x22543ec87bf0926 0x24c055809f014a 0x171c10388b500ce 0x2ec45d82731172) (w 0x4d422d44258076 0x1096212818b0076 0x394a22dc71d0f8d 0x1094192803b116a)) (q (w 0xec05d8307040e 0x127605981c6884b 0x61c4888357058e 0x2acc0b688b50222) (w 0x120c3c135060e 0x1522002c933069e 0x1efc0e7808d089a 0x1ff416380670206))) (q (q (w 0xddc0028357030e 0x5b445a81350282 0xec1838ab3040e 0x22ec13988b9084a) (w 0x3774458408d8176 0xb645a8665005a 0xb40c3c1f51161 0xd3c0e38276805b)) (q (w 0x132c2768457030e 0x22d4016811717de 0xc1c1aa8ab3040e 0x132c0f0827c805b) (w 0x1411d834f17de 0x2344df802d1266 0x81c45a842506aa 0x9cc45c85c70076))))) (q (q (q (q (w 0x21ca016c0bb1176 0x2ec45d802d085a 0x2361f188b0805b 0x6a432d41179222) (w 0x1d341d4418781c2 0x2ec44e88ba8353 0x22cc01d81350936 0xa8c08b41c7805a)) (q (w 0x71c01688b30076 0xdc40dc862107fa 0x3b7c43980bb1176 0xec01688b3038e) (w 0x21cc19b83711a86 0x2ec45d81c71dbe 0x45e01688b30076 0x27da0e3caa30d61))) (q (q (w 0x22541dc81c70c42 0xdc44338251026a 0xb445980bb1176 0xd546378db2838f) (w 0x11743578dbd03c3 0x193426486210a9e 0xd745628f4909de 0x2ec45d88b5064a)) (q (w 0x22cc1dc803b060e 0xd541d2423b805a 0x1a1434485610f02 0x81c05d88b509c6) (w 0x31bc30242778076 0x9dc46d867b0992 0xec10388b50c4a 0x9de01688b30772)))) (q (q (q (w 0x62c45c8dbd0855 0xc1c2e582768547 0x8ec151803b1166 0x21cc0168251112a) (w 0x22ec08b8209038e 0xb9473f42778176 0xd5c1c687fd0542 0xddc13b8d670a9e)) (q (w 0x94444a823b026a 0x22ec41281c710e6 0xb4459803b0176 0x45e10481170316) (w 0x2ec45d82511129 0x8ee0a6889c838f 0x81c05d88b50c2d 0x81e08b803b06aa))) (q (q (w 0x153c10389c510e5 0x1754310867f11b6 0x45c05d88bb0372 0xb445981c70772) (w 0x2ee1138330805b 0x2e6a08bcb8115fd 0xaa405b81b9811e 0x81e4158b22838f)) (q (w 0x240c50e86e11879 0x1a1c2d98a110d46 0x18540fc85be84a3 0xdc4194816883f3) (w 0x15b45fd8c3882d3 0xfc422881e484ef 0xee44d98ba116d2 0x11b413b42a38b66)))))) (q (q (q (q (q (w 0x15b42808f5b0d5e 0xe6c11d805684ef 0xaa619483710a1e 0x4c00d8017000d) (w 0xff61ab8800858f 0x6c00b80130039 0x16ba00bc4a30027 0x14fc009401b8a1e)) (q (w 0x6c12785ab0946 0x2894009401b8a1e 0x109628089ed153a 0xe6419b839b02ad) (w 0x11fc5f241578a1e 0x10ae46d86830992 0x115e54e85730025 0x6e287801b049e))) (q (q (w 0x9a127c36f0725 0x14fc05640279c82 0x11b628685af0b56 0x11b42b885670025) (w 0x115c2d7449b821a 0x27c00344bf934a 0xe0c71c40078126 0x3d7c44d40938b02)) (q (w 0x132e01688a28987 0x4a26bc2991525 0xe1a271c4751866 0x33c02f43878a36) (w 0x30e06180f70172 0x30c25884a500bd 0x13ae1048a52819f 0x1acc0878c5b0025)))) (q (q (q (w 0x13b60698012821f 0x6400880150039 0x5615c82188023 0x6ea00cc20904c9) (w 0x1dc52641bb8652 0x8c01089328a0f 0x3e3a289c3a314fe 0x147629785350d2e)) (q (w 0x7520cfc18b033d 0x17bc6a483f10346 0x5e20eac3b9091e 0x73c009446988d2) (w 0x3752294cc330a4b 0xbcc1c6453f804a 0x5e472e817e8a9b 0xd3c1aa8d3c8ac3))) (q (q (w 0xba408f45659266 0xcb40a6837b000e 0x47e11383350662 0xba6289848f1c59) (w 0x63c0a5c14b000d 0x25c051802a8663 0x23c0b28c7c8057 0xb7a1bdc3d90452)) (q (w 0x2dec1aa865b0566 0x1cc41e383a90c12 0x1d8c3af874d0eb2 0xeec6e242b3891e) (w 0x1c546f986c28acf 0x29546818bc48ad7 0x7f46e38b7a8adb 0x24cc1a78711053a))))) (q (q (q (q (w 0xd5c5f7892d0d92 0x23ec33e8e528ae3 0x276a2becb810ae7 0x164e10489bf025a) (w 0x24a2cfc3bd1cf9 0x2ad476f409382ce 0x6ce0d983328b47 0x2b52199c23d1265)) (q (w 0xb3c56645a789ae 0xb744a58a5a8b57 0x19841338e348b5f 0xb7424989f3165e) (w 0x14a609a852884cf 0x18122d8c5351581 0x16ee15e86091676 0x34da02bca2d00ad))) (q (q (w 0x123c6648d1b0aa2 0x16d40e486bc8b83 0x7cc1d487490d8e 0x27444f9824705a6) (w 0x123c07080850b82 0x61a0e4c3bb0772 0x724306834f0cbe 0x265c6cc81230772)) (q (w 0x120e4c48f010a 0x16d61838ab30512 0x1a62044c1f30111 0xc9a2edcb3b19f6) (w 0x1c8207ec30f01fa 0x48c215430f87a2 0x30a411743d1810a 0x102117c5051962)))) (q (q (q (w 0x10635684f9026a 0x23e047809b0f21 0x23ea04dc0b90371 0xfa41ee44238846) (w 0xf722f0c5051962 0x394a298c03d0a62 0x26fc47d85e3842a 0x14c42f2c833026a)) (q (w 0x1f5c3f187e506ee 0x63a2f0c69b0bc2 0x13e4548814f000e 0x1f5c48f850507d2) (w 0xd7411743e98022 0x141427c813511f6 0x17941bb8b7c845f 0xfa411787e30fca))) (q (q (w 0x2b42117c69b0bc2 0x5a6117816907ba 0x2b421f4c0b51689 0x8bc1b8816916fa) (w 0xf449d41698076 0x1522030c3dd00c2 0x21cc0bb87b702ca 0x17a117c44d026a)) (q (w 0xf764d4879107f2 0x13fc226815f02ca 0x200c2f1416580c2 0xd5c1fe88fb137e) (w 0x13fc09a816501de 0xfa2030c69b00c2 0x1edc0b2c2f3011e 0x11d43c8813502ee))))))))) (q (q (q (q (q (q (q (q (w 0x3bc55081c50d7e 0x15ca1f4c69b10e6 0x11d21fcc48f0d36 0xddc26183f9026a) (w 0x97612e847487f3 0xfa41bb83f9116a 0xfe603081690d36 0x4d40bb81650f91)) (q (w 0xddc0e284750f22 0x22e41ab88070d7e 0x596030816907f2 0x226c437837704b9) (w 0x18634d806102ca 0x1adc35680411541 0x10634d80610a02 0x1861948167065d))) (q (q (w 0xec020816586e2 0x200c6128e528083 0x2ff407788fb158e 0xecc1f0869b069a) (w 0x13d449f8455083e 0x2457a81350a06 0xec0208b430082 0x25dc09582e88083)) (q (w 0x27c0c741699532 0x141430d812f0316 0x2042a487b6838b 0x13fc1d983d907e2) (w 0xfa4077822f089a 0x21f443787d7091e 0x8be0e2804115e2 0x1f6c247894b0535)))) (q (q (q (w 0x9763f4804115e2 0xf5427f81350845 0xac42d3429b8c8a 0x1a6c35886210cc2) (w 0xba60b4835d091e 0x1042e38af10986 0x1afc22683dc865f 0x1fe41eccc2f07ab)) (q (w 0xa6c5788357065e 0xf54403432f8082 0xcbc1eac357185e 0x104117829b04ba) (w 0xd5449a41c5838a 0xd5c1ec87fc845f 0x71443980410536 0x1adc61380ee8083))) (q (q (w 0x1ab20e2c0410a02 0x23ec1ae825d8d6e 0x1046578135038a 0xc7a020c03b02ca) (w 0x10740ce845f128a 0x59600885370a06 0x26fa020c7830081 0x322443a419d950a)) (q (w 0x169a0e2c87d10ee 0x1f6c5de848f0a56 0xc7e26187e90fc6 0x4d41ae844709fd) (w 0xcbe0208edf177a 0x123c6dc81331179 0xcbe020832f1132 0x4dc41b834f1751))))) (q (q (q (q (w 0x84476f80850492 0x11fc19788cb113e 0x7141838355063e 0x716020869b0986) (w 0xd7427f84750a61 0x22cc76f8bbd026a 0x24fc02081c510e6 0x3bc2d183fc838b)) (q (w 0x71428184f502ca 0x4c401f41658082 0x1afc0ec87910f6e 0x123c5508db9185e) (w 0x21f443787d701de 0x10449f82390d36 0xfe008816515e2 0x11340e2cc2f0a91))) (q (q (w 0x16bc3d587cd063f 0xcbe02083570536 0x1a2c3a483cd0751 0x45422d820f0d7a) (w 0x4d40bd88fb137e 0x36e41d9813309fe 0xcbc04289971b32 0x1a6c24785130a56)) (q (w 0x10457883550986 0x299c5bd8896841f 0x1fe422681c50426 0xfc14d820f06ae) (w 0x5940208af1127e 0x59401f829b07aa 0xd5c18f87fc807f 0x1f7c13387bf0536)))) (q (q (q (w 0xfc45c889510e6 0x1040b28af1127e 0x265c1d98ad0807f 0x71664487e082cb) (w 0x83e0208bc30fc6 0xdc410781670365 0x1e442a583f4841f 0x30bc57b84e3075e)) (q (w 0x24c0b287f902ce 0xfc1b8820f06ae 0xebc0d041658082 0x24c5978c2f0426) (w 0x59c56884e30766 0x1fa41ab880706e2 0x2f0c0208165113e 0x24e01f8b43007e))) (q (q (w 0x22e44598c891161 0x6ca049c0930082 0x59c049803f06e2 0xfe01d8783007e) (w 0x309a049c67d08b5 0xf8c43e80ef0d66 0x17a0b2c50110ea 0x1504316829713da)) (q (w 0x23ec1ae86b704ee 0x4d4280800902ca 0xec020803f195e 0x1a201fc03f15da) (w 0x160401f4041825e 0x2d8c29c8108807f 0x100c02a80a30882 0x140c1e78b410812)))))) (q (q (q (q (q (w 0x4a02ac0110756 0x13b407b405f8a2e 0x129c0094069989a 0x1a61808c4d00d2) (w 0x3eb41af862302d1 0x4be0cc81c08213 0x28520b2c18b0719 0x6ce337862f076e)) (q (w 0x70631582d319d5 0x1f8a107cb030291 0x1ffa13bc801025a 0x1faa14bc7e1025a) (w 0x5540ff40c7818e 0x1294258801283ff 0x1acc65d80128537 0xb9c068425784ae))) (q (q (w 0xc0616a866081a3 0x14ca18fc64b0d5d 0xea2197c3b7077a 0x2e418e4371805e) (w 0x8b218ec0110966 0x47418b43ab869e 0x13d21b8c3a906e2 0x24098800f13d2)) (q (w 0x10921e7c5010b52 0xa841bf43d58d72 0x11c21ecc011072e 0xf761b082b71992) (w 0x721b6c2a106d9 0x294412d43e99396 0x150c009425b84ca 0x379401c43f58a96)))) (q (q (q (w 0xd5439040398022 0xff654283f9869e 0xeb421383c903cd 0xc420f3c41d0146) (w 0xda407680d3089a 0x107400e40ed8022 0x140c57b8b65171e 0xda602883f08623)) (q (w 0x1374754843f079d 0xf601e8ad08793 0xdca149c0110525 0x444be43738022) (w 0x10260088a828807 0xbb2138c01104e1 0x445ad42ed8022 0x108e0088a32883b))) (q (q (w 0x28f21bfc01106fd 0x4434844258022 0xdae008836a884f 0x287a21fc01115c5) (w 0x441ef44418022 0xaee00882ba87bf 0x5821a5c0110695 0x4408f41618022)) (q (w 0xde0088036823f 0x542223c01108e5 0x4419d41518022 0xd8e00883628677) (w 0x4a008c0110701 0xf40e8438187f6 0x7460938006807b 0x117e0aa818d0f2e))))) (q (q (q (q (w 0x3e7205dc3350175 0xdcc1c8447188f6 0x624092800688e7 0xa842394125831a) (w 0x59c01e4473872e 0x8340798248807b 0x4dc7238a9881e7 0x22cc5768876841b)) (q (w 0x11ee576887c88eb 0xaaa252c43b1269 0x129e2a98b751512 0x1b22258c6310455) (w 0x13ac5da44b39026 0x292a271c3b90c46 0x13b611384eb8652 0x3ea205cc0b906c5))) (q (q (w 0x66414943638c52 0xc6e18d85bc89eb 0x8aa27cc4e702f5 0x13fe2ad88e11326) (w 0x145e343822b11e9 0x4547968b230be5 0x2dac6818e170836 0x14c609f848f0b16)) (q (w 0x14ce09f83071c91 0x14de22686450d61 0x542025c04b02f9 0x126a015c3290056) (w 0x2b4101449b8d6e 0x80e1c28ba8815b 0x14e6042811b1ca1 0xbb40cc82a50509)))) (q (q (q (w 0x12fa142c36f0606 0xa9635c84b50a1a 0xe4a25fc1d91bc1 0x89c13245418d72) (w 0x89c51b454b8652 0x151c4d482568ae7 0xe0c65d810e84af 0x1cc364410f8d66)) (q (w 0xb2457b801c8707 0x168e1138a6a8b03 0x11be4b4846f1cc5 0x19843a7862512e5) (w 0x14445af45bd8cc6 0x178e00381848bc3 0xf6635d83d90721 0xe34181812f05d9))) (q (q (w 0x4be1b781530656 0x2b9c32083f507bd 0x49c02042ed825a 0x54c57b85e28083) (w 0x63a093c12d066a 0x1040c4418f8082 0x15d40874041885e 0x31e44a88056821f)) (q (w 0x54c19b836f1932 0x15d41bb831e80af 0x345218fc13512b6 0x1302195c6231e92) (w 0x1114166442f8536 0xa4c17380d10186 0x71c065836b157e 0x71e250801281a3))))))) (q (q (q (q (q (q (w 0x1812166c3310249 0x123c15585530ab2 0xe32155ccb919ea 0x15da173c36f06da) (w 0x89657b801d044a 0xbcc752808f03ed 0xb142d28e5683ef 0x27c4183813f1302)) (q (w 0x3a9411243318aae 0x2bdc0fb822486d7 0x28c04b801c83ef 0x162c4f88e56812f) (w 0xc5453e436d8a6a 0xae615c85d4888b 0x34f2166c12d0599 0xda419344a186c2))) (q (q (w 0x1c845428b230d86 0x424247816906c2 0x4242504369860e 0xda2084c1690a26) (w 0x45408e848f09ae 0x135c084831686d3 0x3ac2084c48f06d2 0x14461544a18b3a)) (q (w 0x2a1459183270983 0x130c390874d0d86 0x22fc084457787c2 0x42618388c3118a) (w 0x6022cec2f30725 0x42445845e38d3e 0xfe460e819c8213 0x17961a78145033b)))) (q (q (q (w 0xc5c407829d0d0e 0x1f222f4c30704da 0x4ac25f835d0b3a 0x5141fc86c3150a) (w 0x4541b486bb0d0e 0xf8426185e9023a 0xac467543698212 0x123c0b485a70952)) (q (w 0xf84261836911ae 0xc9c0ad81dc86d3 0x67454287050a42 0xd3c0a283f90502) (w 0x47408d83550d0e 0x22e445d88b50bd2 0x426183810906d2 0x56e18384a907b9))) (q (q (w 0x14d42978cfd0ebd 0xd3c5e386090e4a 0x1f840ad83278d0e 0x1f7c3f5848f09ae) (w 0x42608487e90fca 0x2dd20adc5210339 0x29b42e783699232 0xe4c1ae897711c2)) (q (w 0x76435d87c905e6 0x1194390872508d2 0xd3c18383e10986 0xf761f084c30556) (w 0x16765428d9116ed 0x2fd463f817102de 0xf7408e81151752 0xc1c23283e10986))))) (q (q (q (q (w 0x20dc67543dd86aa 0xff412645a78952 0x123c28985a709ae 0x130c18383dd11ae) (w 0xdc45f643dd87c2 0x134c0ee8cd10c12 0x1d3423483570d0e 0x3eb439287070e42)) (q (w 0x318418384650c46 0x3e8418384650e42 0x3a2a1b8c6231f5a 0x22d431183710532) (w 0x4241ee88b91176 0x129e2538cb887bb 0x1f943ef82ab0fd5 0x42608483dd0fd2))) (q (q (w 0xaae31485590d41 0x253c689825f078d 0xd3c1fc822b0eb2 0x135c31586290d0e) (w 0xd24115425f891e 0x97c141868714da 0x11ca12fc48f09ae 0x7aa1eec3290d76)) (q (w 0xf7443e41eb82ce 0x130c084825f09af 0xf7443f425f87c2 0x97e12f81090ab3) (w 0x17ae1de806f07e1 0x3c450b82830a2d 0x130c26b848f0c46 0x42412f855907c2)))) (q (q (q (w 0x4241ee887284bf 0x247c525410984be 0x2f1212fc7d7044e 0xa0e04289c30b3a) (w 0xf3409981a907f1 0x130c28982830d0e 0x7040428a7f07c2 0x99c3db41338212)) (q (w 0x4cc43b86bb0846 0x4ce08483e10472 0xdbc0b380ed0725 0xa0e1a7822a8353) (w 0x3840e083dd91c2 0x154c68744d7891e 0x3841e683f709ae 0x130c09983190d0e))) (q (q (w 0x214247899707c2 0x2312099c1090382 0x1aec1cb82cf1a4e 0x4cc08480850472) (w 0xbe40d487ca89af 0x265c1d98ad10a9e 0x72445743b38212 0xd5c35d88090766)) (q (w 0x130c09984d70632 0x326a099c10907c2 0xd3c1fc87c91ed6 0x8e476983550846) (w 0x42c46143b390fa 0x3c4474b89c3022a 0x2d2a26bc3e10986 0x59c0f988ad0aae)))))) (q (q (q (q (q (w 0xb3c0768d4b026a 0x135c0ec87c9049e 0xd5c35d88070766 0xf84261813311ae) (w 0xd0411541338212 0x3842bd83e51a2a 0x130c64488c5091e 0xd0608483e10266)) (q (w 0x10aa0d4c1a910f9 0x22b452485571232 0x135c0ec87c90352 0xf9429c88070d76) (w 0x4cc1a088d70366 0x4ce08483e10986 0x5f408a810b1161 0x22c20d4cf111d2e))) (q (q (w 0x130412341b387fe 0x1c9418a87510d92 0x1cd46fe4341869e 0x4541a043b385a6) (w 0x4cc0d988ba87ff 0x154c30241338212 0x1f82260ca55178a 0x1fa42478a6116f6)) (q (w 0x108e11c842289af 0x1c04204833f0e39 0x108c06e81db049e 0x1aec15584c109ae) (w 0x1f94343835706aa 0x4243ef87eb0382 0x21c2084c1330fd2 0xf84261803f05d2)))) (q (q (q (w 0x14c2099cbc50a9e 0x25fc2978bc514aa 0x5dc2738eec8383 0x23c11480d082ef) (w 0x1edc068c9cb0a92 0x3bc43b89a902ee 0xf8426181330382 0x14b45e2854f0212)) (q (w 0x153c174413392fe 0x32c22789dc8383 0x272c2a482b3011e 0x17e429685350a5e) (w 0x1ef428982f30382 0x130c01f88710ff6 0x7060ec835707c2 0x5a409f83550125))) (q (q (w 0x342049c34f091e 0xddc29b80d19352 0x24c07788770f6e 0xf84261869b0a9e) (w 0x42409981c103b2 0x152404d8db48127 0x21dc3db82f301a2 0x17e429680e301de)) (q (w 0x130c34d81c10126 0x4cc0ec810907c2 0x3e407a8c588127 0x242411389a9089e) (w 0xfc34d88a70ff6 0x1f0c194836a8137 0x26c0bb82f11002 0x130c084803f0a2a))))) (q (q (q (q (w 0x2954049835707c2 0x25fc297852d178a 0x34619481f68137 0xbc407ac8010f86) (w 0x76404983570212 0xbc408440938136 0x233c45680e310fa 0xfc34d80931196)) (q (w 0x3a0422640938212 0x130c10685768137 0x14ac289830707c2 0x21c2099c48f01c2) (w 0xf8426181330392 0xc640e488a482d3 0x1a6c1f1834f02d2 0x130c084803f0a2a))) (q (q (w 0x38820b4c09307c2 0x295473d81f1022a 0x19ca0bbcf111d2e 0x7cc40241c1869e) (w 0xfc45f2841b0776 0x162c2c785350a5e 0x7260bb80850246 0x5ec088809b09b9)) (q (w 0x36641f8839d09ce 0x26e042854f0b1a 0xaec01880af01ed 0x160c0e780d302c6) (w 0x2e4009403186ee 0x11e401883f501f2 0x21f40e4809b0b22 0x5dc0ec87c90382)))) (q (q (q (w 0x232c45688071352 0x24c29c84c302d2 0xf84084803f0a2a 0x242434b80d48063) (w 0x29545e2897f0a5e 0x199a049c3e10986 0xd3c1aa872108b6 0x21c42d385130137)) (q (w 0x24c0ec87bd01a2 0xf8426188ad0ff6 0x5cc326409386ae 0x154410381d50ada) (w 0xee42478d5907e2 0x1b842aa8338815f 0x125c1ca85a513ee 0x34443e813f1a12))) (q (q (w 0x3bb405788070f92 0xd5c04983b91056 0x130c084803f0d36 0x332049c03107c2) (w 0x17e2057c0030292 0xea420885350ac6 0x1bb43c08753015e 0xd3c099871d0e4e)) (q (w 0x167c53f857b076e 0x123c4cb80e107c6 0xf842618085115a 0x12142c683d08173) (w 0x2e41dc8177165e 0x1a6c01884c30126 0xf84084803f0a2a 0x14842798b928063)))))))) (q (q (q (q (q (q (w 0x24e1838eb1027e 0x24c05cc2f110e5 0x34e459803f1146 0x11f424384c91529) (w 0x8d41f88bf909de 0x4540ba89bf056a 0x356758813f1a12 0x22e434d80d30172)) (q (w 0x42401f88a3116a 0x772069c0311166 0x11f459740f79e3e 0x2340694133876a) (w 0x42401f83e10a2a 0x782069c0311172 0x23bc3268bd10992 0x4fc684839517f2))) (q (q (w 0xca456641638772 0x27e43df816985e6 0x228c0b188730772 0x72645c88b5007e) (w 0x73e1dc8ca711dd 0xc408481c901a5 0x2b14264869c81a7 0x23406941c9819a)) (q (w 0xfc28a80311172 0x15f2018c3e10212 0x1a6c17887d70a26 0x1f9452a8d030fc6) (w 0x1f743f4848f178a 0xc43ef8109007e 0x18346e38662811b 0x15c4681834f06aa)))) (q (q (q (w 0x15f438181db0ace 0x34e247851306ae 0x1a6c06982f10fad 0x1f743ef87e90fca) (w 0x2343f18109007e 0x504126408d8062 0x144c29583570b6a 0x38624780e1060e)) (q (w 0x1f820eac52f09b5 0x145404681e187c6 0xc4084803f0fd2 0xa640d5408d87c2) (w 0x1d7c2de869d160a 0x8620f8c3f1004a 0x13411f8087810e 0x189c14c80df0baa))) (q (q (w 0x196c33186790c9a 0x18342d88c6f069e 0xee46a483f103e2 0x123c0ea808d0bde) (w 0x1fa43f287df0fba 0xc6084803f0062 0xd5429086e30bc9 0x166c0bc408d8d0e)) (q (w 0x182444487fe8213 0xd247018a1d08f2 0x7de3438ae10c56 0x2b5a103caed0fe9) (w 0x444103820d8a8e 0x14041f0808d0212 0xbac007410986ae 0x361c21383af001f))))) (q (q (q (q (w 0x2e442a3856f1286 0xd5c08488cd1012 0x772084c50107c2 0x67438383a30a0e) (w 0xd5c1a7826d0e4a 0x81e343814506aa 0x69c0288dc5161d 0x5bc4df832519be)) (q (w 0x514103811d022a 0x81e1ab83070d0e 0x109c1d782eb079d 0x20242a3856f1286) (w 0x161c1ab8207119a 0x36c4fc42198a02 0x1c1c47081dd0a9e 0xd3c2c387250456))) (q (q (w 0x8641aa835703ee 0x21fa06dc5010212 0x86423a80db03d6 0x67206dc1090b0e) (w 0x296a084c26d06aa 0xdbc30487bd1b56 0x21c4452832901a2 0x7de45282cb0ff6)) (q (w 0x23606d88af011a 0x234457820703ed 0x1fd2046c58701b6 0x21da06dc80103d6) (w 0x23401841eb8462 0xe747b0898c811b 0xd3c18741f789ba 0x4540b786648433)))) (q (q (q (w 0x8fe183847f0432 0x21406683ff02f5 0x4d436c8a428567 0x1a1c1d983550566) (w 0xc428083e3010a 0x14041f188c5011a 0x2292159c031011a 0x3a5c0be81150216)) (q (w 0x355a15dc0851e22 0xaec1338355069e 0x21434383b306ae 0xacc45783e1114e) (w 0x2360188587011a 0xe34397823905bd 0xb3c2af835d0f0a 0x287453683190926))) (q (q (w 0x245c4698ac3151a 0x9d413d84190bfa 0xc42c3808d082e 0x174405f85d2811b) (w 0x99e4a38d86817f 0x8ac07883e71849 0x34541a7817f06e2 0x1bc40be427586aa)) (q (w 0x3c461283bd07ce 0x4541b8834f0456 0xd5468a8275023a 0x2be05781fc84eb) (w 0x1c0437f870d0dd6 0x1a041de81dd062e 0x3c43708c250926 0x34541b8822b06ae)))))) (q (q (q (q (w 0x188c269860906aa 0x3da159c34f04ea 0x3c46128493077a 0x47408a834f0456) (w 0x9d41b882b306ae 0x99a07bcd1506aa 0x22bc74487cb07f6 0xf22133c3571012)) (q (w 0x4442808d870a8e 0xd5c2b7880904ce 0xd12133c8af07c2 0x14042a384dd073a) (w 0x9d6088811b1012 0x99e2c380f704cd 0x361c27b847915c9 0x5cc159c56f0a02))) (q (q (w 0x20241aa824d026a 0x18215dc30706ae 0x99c15d887f1542 0xc42c380f7115e) (w 0x4741ff4061811a 0xd541d9828281ef 0x21468a83e50d0e 0x15bc01e887e84cf)) (q (w 0x3a5c2e382bb1542 0x99c457827507c2 0x2342e3803100c2 0x11e46c3880280c3) (w 0x1844548ac306ae 0x282c01840618062 0x1b0a030c061011b 0xe9a133c7151d46)))) (q (q (w 0x7c0bd83cd0c12 0x2045f689f914b6 0x200407a82cf044a 0xdbc27f8357071a) (w 0x21dc34383550652 0xa0e758834f119a 0xd241e68d2f0bb5 0x1a1c249808113f2)) (q (w 0x15a43dc89368577 0x32c0dc80cf016e 0x1edc1798549011e 0x13b43fa85471396) (w 0xd5427f83570576 0x23e1a7858703c6 0x23c065c4ed10fd 0x47ceb10506)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,262469584494457800642984574994),(3,689131016530862120),(4,15101255881),(5,17114734737),(6,17047003262),(7,39881403960467204804452985166529462405),(8,1148519072331563174),(9,14631420108),(10,274854727395639739822861770758),(11,1085491219885859020),(12,8560118009300697546791),(13,140753663434905),(14,9798992004),(19,574457377015624067203062890518),(21,8523301086194027184168),(22,123155570753623),(24,1080987066072375349),(25,123707339964488),(27,1013410532009648156),(28,8117486222425241919632),(29,52),(30,8486502191234593308855),(31,2089175),(32,972878684850667560),(37,319773167407251463),(41,963870935839670358),(42,574474001738247995158714056744),(43,972890781491863696),(44,532343536295647005124300251144),(45,247725470450524196),(46,123314603060308173931683930),(47,13826097243),(48,72541157496030199978303513),(49,172882219891467664330893237083095305871366),(50,140202094755926),(52,8892312514568165326888),(56,38387564128778438303883273),(58,486444288650149893),(67,9683596954126513609395151565619282124883026378758),(68,1460464725499939339041032682676230),(70,1148549856575954997),(71,2832521348672462796110051771390008079094587412),(73,252566064844266556144813867033),(74,1153054008510177320),(75,110510717607976),(76,14942434717337666723916),(77,38085074275331565078913028),(79,84121834528808),(81,110510113595432),(82,84122371432488),(83,132506789158952),(84,110510650499112),(85,110511187370024),(86,1148541614668980381),(87,3256287209594581477528516785107542441902415878),(89,18777495591306578521716746403828695064),(92,9408879932257539113000),(93,1040432129505411112),(95,2231327530823467925406092865404968),(96,1571790908461334574),(97,594277112988789783760586473607),(98,10256777027746147770374),(99,1143996227424321560),(100,1216014784571498502),(101,1144041307401273384),(102,328791911534084101),(104,1080964526420140072),(105,171521090423769052173774046112142097391640),(106,1405100772751617509742727855700084948478468121),(107,118211393167513),(108,16107044936),(109,7932802569315694215196),(112,20937633108370245626681402113298604056),(113,4649056935967755509785),(114,70126220505419381507285014),(117,391835709247488007),(118,1080961227885297809),(119,100066027552821),(120,572019281995890735),(121,572013780679335944),(122,72544035503366466462515216),(123,17614299365865766183091887952229474312),(124,981903479848280197),(126,30239120072723),(127,140202833830071),(129,508929300297293832),(132,144296672712183684921664983911665072504836),(133,2150185503939864459254064071458820),(134,140752589529289),(135,1148550411231617181),(137,140203907670241),(139,8052396419138852539725947049795588),(140,123708817088660),(143,77077913371508267396014120),(145,436896997912944648),(146,65288783368158364752584744),(147,824245053739671592),(148,70126220505428727356121113),(149,34088551882759),(151,1085468677548253337),(153,4169356017261548478489),(162,572024226576769071),(165,689133765309931560),(168,8523301086746266107944),(171,123707340300328),(173,1182078342858208746878279548222382919611785220),(176,17114734778),(177,2292174759634349280316474939318297),(178,104465417052200),(180,1080987068153339944),(187,262472607989688533774170849305),(192,4685981961960372756535),(193,65591236260552650184065161),(195,2555863417153749595076360365522985),(197,12416393256),(199,972878684850552966),(200,314470019349641102605624467500),(205,18611342124023834695230299157574500368),(206,144296672407940112621933042039261132537860),(207,140202833289256),(208,112710479151249),(209,8187912261),(210,69825901289551),(211,14905541226988338339893),(212,4543522223523215809681647076581384),(213,1819512527131099180),(214,534850852282945978051306119254),(215,86321394720868),(217,72543813890232705152786457),(218,80820815757328),(219,33853944789819433645621292),(221,140202833535016),(223,572013784303329327),(224,32039744282049511516610585),(225,33854018585810625662386222),(226,5608319161794002493464),(227,981899631423725713),(228,144296839413380024809194885014710672105494),(229,47832446869511),(231,77380661150554418940813334),(232,689132665798303784),(233,7896035225944951078998),(234,508960090314432585),(235,2576145826152901534269038060470300),(239,1010191112170172821290177101856),(240,7969678049111850688536),(241,572019280922140745),(242,20937612818534210665140840690178269188),(243,72845750593605681642774568),(244,1040435979809374248),(245,1035946118640746536),(248,153825244208519378185349146800547407896629),(251,544758907212602083939021299737),(252,55531914305581),(254,10773348923201055662084),(255,554662427527038253478716375080),(256,32040260709817681774321686),(257,11145132064356276853417863595821549059949853876228),(258,4501446956782230888501),(259,172882219891465188148103492477533804568601),(262,1013428676837220500),(263,84024144933895957916082194),(265,1080973871396167761),(268,2150071607411362865289394225479684),(269,10847144907794660253702),(270,436896997912944672),(271,100617059360808),(272,17114734632),(273,391853303446970375),(274,828762947287285800),(275,127005875298344),(276,127004801294376),(277,3910993502292410744876),(278,33853833920184564108623880),(279,32039854985043497118507054),(280,14429904936),(281,122060220342422),(282,14456835245865532232684363010661335058),(283,140754602909879),(284,101717040627753),(285,140200014717075),(287,2150071607411362865298191191056392),(288,55530505183240),(289,1040449723771854961),(294,4649056918375233847318),(295,17181368496),(296,314468810313190569727163318316),(297,21103644606216729411227523935088599084),(298,101716033871912),(299,1148550411231936669),(300,123314935115213399097294926),(301,4706091021331889414403708922437672),(302,140202833854654),(303,1040415080430501912),(304,4685981962510329921594),(305,6789194543930004275240),(306,8560118009300832780328),(307,982955220793479184595938246662),(308,8560118003803140194344),(309,8560118009300832550952),(310,328793011045695495),(311,463924641380319239),(312,1148550411634450633),(313,17114734823),(314,5152326320067917901232092924289045),(315,1035909834756816920),(316,12282363944),(318,10323037391994686704387803254321126986283743518757),(320,1806001728584532012),(322,1085468127389786262),(323,436899747228942415),(324,1033125766064871882756),(325,38387527320874628938391596),(326,123616465476733266517180420),(327,3910993502292410802222),(328,86321998757981),(329,12483674284),(330,1013427571419430952),(331,81920327385112),(333,123709689569425),(335,504463087085592613),(336,11879686184),(337,311994743623349229471658328089),(338,16175079625),(339,33854018585813373099032620),(340,1148541612319776808),(341,572024230469443663),(345,8302003193410912591880),(347,30239925592079),(348,499956190064197679),(350,508962286787223593),(352,120407060545676),(353,508962286787174420),(354,238718269719232517),(355,119860593524789),(356,123708548292741),(358,7969822188495893340200),(363,132506252402889),(364,9371513505126820519977),(365,16040583295),(368,6778658893),(369,67294743415103637411759240629281194016),(370,11879702568),(371,101167351906344),(374,140203907063961),(375,8892375579258008961064),(376,140203236188200),(377,11879456808),(378,16174686248),(380,436900845800595473),(382,132506789404712),(383,128108608430120),(384,508967236401487889),(386,38387490413867435091746860),(388,1040450275608043655),(390,14698127508),(392,118210990366877),(393,2576145826152753955814498829287468),(397,1012721998336620022627687407632),(398,8892321548156504514695),(399,9445881515601102118935),(403,314470926044055363617223458860),(404,12416639016),(405,4685981958110806851639),(407,2150190460838805028505207156449301),(408,2576128494085509559741533143867417),(409,2029380561430907093001),(410,101717107744808),(412,20937612838337926415639070233078210578),(413,7932757550916841308200),(414,18777495623495135274082497732586651657),(416,144296340405172356571888746102464628981764),(417,56629546852399),(419,132504641216647),(420,572024230469304367),(421,140199410892954),(422,85772107948056),(424,1144032511308595272),(428,572024229798363183),(429,454914693212176404),(433,69826572378191),(435,67076719624269),(436,122408425186410819356270662),(438,17614360272527789905504709044517150724),(441,1564844),(442,110621398472192531379150926),(444,140203907031080),(445,1040449721154461736),(446,1193503383168974875),(447,12819292332),(448,123708884222109),(449,14941975299592166645766),(450,549493036447866899),(451,53882311630898),(452,972888032779903111),(453,72543519075642283448787076),(458,3800475183379724541977),(460,118759537975443),(461,1013411081496862760),(464,69824290562056),(465,37936842579973),(466,1769972931230023724),(469,33853833897666565971771400),(471,131951932645510),(472,463924641380343855),(473,4686022496002326732808),(483,98531217821736868141146180),(485,1085494517682479270),(486,549501282114150408),(489,8781695141206379520040),(490,16175079639),(491,67299590962999948925663343287913267276),(492,9372026976512672981032),(493,1013431426018902040),(494,38387305905876158065786924),(495,1085488468354900116),(497,972839648697425961),(498,38387305946409104467894297),(500,120956816244868),(506,14832746653),(507,8523472967),(508,217710416273454),(510,32038563600351851876376580),(512,7896035210000220209207),(513,140753663099063),(514,2150185503939901406795853587488788),(515,972836899918356521),(516,12483698833),(517,123314344715804304164331537),(518,39034340671495),(519,314468810091798115645391298613),(525,1837526928123871308),(526,140203907670193),(527,123155772080181),(528,10268893316),(530,140749837885585),(531,122060287959172),(532,328791911802544145),(533,17614360265098335838291609187283968025),(534,17114259609),(535,72543851193610551338565832),(538,117658213859381),(542,454893802491289620),(543,8117504227476090486920),(544,17181843640),(545,972888030699503656),(546,486444291267665941),(547,140753663090841),(548,69521425955105635021865110),(549,1013427574103998550),(552,56630687965263),(553,77076031272140709898616880),(554,1080985970789654685),(555,1153045214632018124),(556,4686022487208381456452),(557,4649056922773817245740),(559,7969961814927748800552),(560,463926291520200745),(561,5792966771261513433174),(562,572013781216280623),(563,314468808542086938928347389977),(564,14646962521644095184916),(565,8264605268563747840041),(566,140752589668553),(567,76775054650754259249250454),(568,463924093235306564),(569,17181376552),(571,1085494518219399313),(573,1080987620056367158),(575,238718270792998917),(576,277331515718223329419927584784),(582,311992930234556739539584827417),(589,17114603721),(590,153825244066535081203082903397889661435928),(592,314467601165946956575693668377),(594,269902968419197939576836833324),(595,123325376035411162754244705),(596,61026586763311),(600,314470321581154544810528784428),(601,122407539449927765715992580),(603,2150190451166623618250239922814980),(605,101166881955934),(606,172881721430969232292391482495750862159876),(607,436862909226819591),(610,38387490413872933992087596),(611,900803498021822473),(613,123159664861280),(615,1837518131762454546),(616,17614360282420730606039432969257631748),(617,572019282465882218),(618,38387305905878357156151340),(620,2555860940669245102572236379209772),(625,55617339782623201728323657),(629,12282282024),(630,15503646760),(632,508963389520125997),(633,1769943792292634630),(634,95669055627419),(636,3505273226206736711688),(638,999917878962102407),(639,38387305892383501461143596),(644,15101255833),(649,4169401049958079438853),(654,34155954870292754867896364),(655,1801492083522560018),(656,328793011515498503),(658,9408821374473576038545),(659,9445881507353825190033),(660,9408758316379996823575),(661,4169324478868675223593),(665,38085074419447853136314393),(668,3578997142212260896793),(669,963854442896736309),(671,463926289372356613),(672,132506252198064),(676,990878239416172657),(677,8560329682332280979496),(678,104465953857576),(688,15089828483055858384913),(690,262473513503371548187735261188),(693,119989651124386389173518340),(694,119687825583443839308865568),(697,70126220757639103253241896),(702,8052428607695678579850385688010756),(704,1013420429359161478),(706,238706724847099912),(713,55616749621942824290672693),(720,21103705478201922894429261149361258540),(721,1040432681274515496),(722,53332421566486),(725,1080987068220760113),(726,119687567288488912700571665),(727,5608319145300522631185),(730,17614035649975077297089168795819458564),(733,279806489139363398442331578409),(736,2292174757820628459961609578004519),(748,279806488991775922407375896601),(750,572010484829118496),(752,905324690708570248),(753,38387564214358927798165559),(756,21103644621073822644048082837512069140),(757,463914746983424007),(759,508963389251969103),(760,112711552966804),(762,423386198628032519),(769,1148550411231920273),(770,3911115110478942478382),(780,13429734148748914294828),(795,13503521126143398363182),(800,17114734799),(803,1040450275608486041),(806,67625804152854),(812,684576283170218008),(818,32038563600349102895939588),(820,968375087236694163),(823,572024229798355023),(839,69825297080375),(846,32040223973969267557703684),(852,2150079035656319750813036165931029),(862,213856219611140),(865,218254266122244),(867,1751958533056086060),(868,222652312633348),(869,3318039),(870,224851335888900),(871,14647264289761727758386),(874,3252489),(879,3318031),(880,56631426015279),(881,247727118711201797),(883,3318037),(887,3252503),(888,3173083187703512612868),(890,3350807),(891,3219739),(894,3318043),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(906,3252519),(909,3350823),(910,1769972931565568044),(911,1751958535203831884),(912,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(918,110621398517234025747955790),(921,1806001730732277836),(936,3318085),(938,7895895594564756512854),(940,3252551),(941,3318087),(943,1824016129241759820),(944,1787978535861379090),(945,1783483732595425356),(946,1040450275608289415),(947,218259904036963),(948,224307217989731),(953,302088200883787143912926838834),(955,3318111),(958,3911173669917072728105),(963,80273342496875),(983,463926290647785513),(986,972890232944042137),(995,1765480327390117934),(999,1787970838340345860),(1011,508946893221715985),(1014,32039854985043498058162180),(1031,454892702778163205),(1034,59379735519302),(1036,486444288650321940),(1037,16107003984),(1045,463918595274121235),(1048,391843405828792327),(1050,53331481591825),(1051,56628540219439),(1053,495452590436966473),(1085,262474118076966323544475885574),(1102,140200014717078),(1109,22542538678277),(1120,2324537473808440926213),(1124,26391030702085),(1132,7895909108658213396501),(1134,436896998114320454),(1135,463924093772251215),(1136,8523595838),(1140,936859233143586951),(1143,463922444504735766),(1149,34088551882774),(1151,84122774044758),(1156,38085074455495893823635532),(1159,140202833838296),(1163,7181353014),(1164,69824156344390),(1167,101708449775640),(1173,977381184965771318),(1174,28412966620526596182818820),(1177,30240126828564),(1178,32039854985043497118449708),(1182,454903698095767557),(1189,83570467905560),(1191,69825498669118),(1193,1153061707440652496),(1200,972890232944042132),(1201,65289410539440822966583312),(1202,7969898764532966408337),(1203,7969822188495894020229),(1206,391843405828882440),(1211,34088551882790),(1213,454892702644117542),(1218,508960090515251217),(1220,131954817998920),(1225,8523595823),(1230,508960089106333764),(1232,8523296573793340145704),(1236,17114554525),(1244,88859848194340626935234600),(1247,30240126844950),(1251,238708374114467845),(1253,14765236371),(1256,3726571094801937383449),(1265,67077793423452),(1272,51682885181459),(1273,328789163828887577),(1275,495452589698629654),(1276,508946894765105169),(1278,572024230469492830),(1285,2089185),(1286,60480052568102),(1288,38387490413869084560539692),(1294,8523726942),(1300,7969898764533234868357),(1301,3800421132487614603289),(1303,15053052129185513529376),(1308,436862909092601864),(1311,12752216221),(1316,8855401035659521876039),(1322,53331481927712),(1324,140200484135007),(1326,56631627399206),(1331,8855337954475728314409),(1332,1080943082117406761),(1333,101167352037529),(1334,8523726910),(1341,508929300297359377),(1342,59380406648868),(1344,262474420308376188456381071364),(1346,1787959290313760772),(1348,15053052129185513554001),(1354,38085074460002242498510924),(1355,47832917008403),(1358,140752589643992),(1359,262472608247942953555219284000),(1360,12818825270),(1366,88859811125191751070040070),(1369,391843407506776071),(1371,7674750854955835465861),(1377,7584178256),(1378,463918595878494230),(1379,7932996253789706584092),(1382,1080987068220760240),(1383,139648446742581),(1386,567511831393189932),(1387,990910678700368020),(1388,876636),(1389,118761685852295),(1392,69827176046639),(1395,17114734768),(1396,33853833920188962826453008),(1397,486444287844851717),(1399,277330608654923736974124187664),(1400,127008492937417),(1402,122060220735638),(1403,12282208403),(1404,7181475876),(1407,279806489139381418888288976900),(1408,47832447107091),(1409,56631425687559),(1411,59380540940324),(1412,463924644064911433),(1416,1085494518219350182),(1423,55531578957860),(1424,8523702366),(1425,1787969185918369801),(1427,140754603065569),(1428,56631627014151),(1429,67627347927078),(1431,360328107062009881),(1432,572024229395554336),(1434,4169450601101000327247),(1440,127008023060630),(1442,932341889620869256),(1443,972895723387936791),(1445,314470623664994976676645617668),(1446,572024229395554366),(1448,1157557605855379484),(1450,14429913271),(1452,33854018585804027250196524),(1456,981902380337037398),(1464,29139474259987),(1466,14942434715138039472204),(1467,14610393321811267543116),(1469,62129185620016),(1471,69521204589664901388222612),(1472,1787976884513071108),(1476,486444291670548557),(1477,7248511067),(1479,118761685901513),(1480,1040455223477985487),(1488,55531914502217),(1489,98531513046213137300832328),(1492,17614360175956980570034520299795529732),(1493,56631426162767),(1502,463904850171043881),(1507,69826572492892),(1508,508966138030718993),(1513,972878684850651271),(1516,55617339782617703767531593),(1521,14647106647829904506884),(1523,62129320009796),(1527,51682885427219),(1531,1013411081496985736),(1532,391858252256043033),(1537,990910678767476869),(1539,9445818456959444811921),(1541,1148545463832142025),(1542,120411020517526),(1543,1013431976714764369),(1549,8523489359),(1550,262474118076930293647676858374),(1552,118761685901462),(1554,56629546967087),(1557,11953940559863398596612),(1559,127008492937351),(1568,140202833838288),(1570,1013430876934627529),(1572,1153061706366836926),(1573,7674768869354344947848),(1579,7969898764534979698823),(1581,140754602909886),(1590,88859848212345678522023942),(1591,549501282114150470),(1603,69825498636335),(1604,508963389520125993),(1610,62129185718308),(1611,1144046261781381296),(1612,972878135094853780),(1613,436871705521192977),(1615,3468379737510098706453),(1620,572019281996030039),(1621,69826371133527),(1628,69826572509278),(1633,53332421533776),(1636,62127776063527),(1638,14610330271413866733609),(1640,67077793497165),(1641,84122774044726),(1644,314468810017979606455237853228),(1647,30829305680793252013326340),(1652,21762140573662811898560516),(1656,436896997912944708),(1658,572013781216305199),(1661,32040076413534073967443996),(1662,572024230469533775),(1663,486444289657053205),(1668,391847256133115929),(1672,990910678700368005),(1673,69825498636350),(1674,69826572509246),(1678,120956816408709),(1680,123314603060307073816019021),(1682,7248511027),(1686,262472305868950137102397931536),(1687,4169455102501000265774),(1692,463901001410486280),(1698,77380660758732454326886425),(1701,328789163828871193),(1703,314467601055266492132563820548),(1710,8523710556),(1716,572010485164728400),(1718,140754602934455),(1724,7248535643),(1728,495452588557656105),(1729,17614360175956980680733000241349074965),(1731,123709488234653),(1733,572013783632502857),(1735,463926292795170823),(1744,1842020078028251140),(1745,828762947018981512),(1746,328784215422476295),(1750,1144014920800567422),(1752,8523210791),(1753,2150173131189928839054456491794476),(1756,67103315448891719419166745),(1758,141304357847136),(1771,66497635477360091644084278),(1773,62129789706288),(1774,62129185521700),(1780,118478530806414892184436742),(1789,1008906931979452512),(1795,722987208043732522256977526788),(1797,58829375463477),(1806,3431418694817707868166),(1809,572024230469533743),(1811,508963389318815791),(1815,59243748473242993550229637),(1819,4685981958111746515017),(1823,463924642386616327),(1824,91812912341014),(1829,508960090381033489),(1833,567511831393247278),(1835,262474421489161483201370275844),(1837,932355635596632200),(1840,436889300727111688),(1842,486447590205202473),(1843,4169401049959085973521),(1848,752156666665181192),(1849,932355633516216456),(1852,972878686863958152),(1853,391835709717291015),(1858,3210062261837581459476),(1867,328785314934104084),(1870,13429734148748914237484),(1871,1040442027123286151),(1874,120956816334981),(1880,30830818381368988665061396),(1886,423386197420032007),(1890,2951807851951936446485),(1896,69825095983126),(1897,571987392802971689),(1903,463901001746030614),(1907,3800421122591875735577),(1910,436889300727177233),(1916,1076482913400971337),(1919,463926293466570784),(1920,15053020599040051101772),(1922,4685981958111276490793),(1929,508963389520404559),(1930,17046528094),(1938,572019281995980887),(1942,1842001386330562566),(1944,495452590235639891),(1948,3800421132488487018521),(1950,1463717709329129476),(1954,463922444504342535),(1955,495452589698260999),(1967,131948576776265),(1970,7181492262),(1972,7181492294),(1979,3726571094802340061209),(1995,633902376145341799963143225382),(2000,495452588758982663),(2011,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2508842 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c46384ed10f1 0x1f9c4f9408f9d62 0xd5c3908ccd03ba 0xd5c29e40cf8e06) (w 0x6e6209841915b2 0x4e4133877b019e 0xd5474280eb02f6 0x161c04780851d2e)) (q (w 0x3da40b1408f869e 0x309411540cf8772 0x58e1a78d1506aa 0x21fc3e580d1159d) (w 0xee44fc8f6902c6 0xa0e2c3808f019e 0x33c141816305b1 0x161c04783b91ed2))) (q (q (w 0x24a047c0610062 0x2f8c1f740cf840e 0x13fa103c69d0ec6 0x81a141c355069e) (w 0x18347114207879a 0x2c8c1a787630e42 0x81a15dc68706aa 0xa0c15d83cd03ae)) (q (w 0x33e0f18687019e 0x2141d9835501ed 0x35e430240f78d0e 0x3dc304810b15fe) (w 0x33c04283b3079a 0x1a1c08a811b023a 0x11435e40cf83c6 0x14b43bc87c50a92)))) (q (q (q (w 0x2b640dc88030926 0x46c08e80cf1586 0x35404940cf822a 0x33c46688d30196) (w 0x23c06788c48127 0x356018858700c2 0x29f449a851915fd 0xd540858241069e)) (q (w 0x3540fa86091eee 0x47404980850266 0x18406788d3022a 0x24e04780310b0e) (w 0x362c48c833d040d 0x3da434381e31c6e 0x33ea067c8c50772 0x3c4c5d08445102a))) (q (q (w 0xee47b485b30c12 0x3de79e8c2a81ab 0x45404980d5019d 0x161c047811d0236) (w 0x2c9a030c0610062 0x10a43e1408f8d6e 0x23403040939002 0x23618a8d4a80c3)) (q (w 0x72067c17101ed 0xd740e68197185e 0x7c0668977026a 0x5140ce8c1d0ade) (w 0x235c46588cf04da 0xebc56b40d5807e 0x21f428085470eca 0x3de1ab880707c2))))) (q (q (q (q (w 0x201c343834f01a9 0x232c07b835506ae 0x109a06ac03f11ae 0x151c6c38b91001e) (w 0x15bc06a81110a02 0x232c1f08357100e 0x8fa007c0610062 0xa9c53640d59da6)) (q (w 0x230a07bc22b11c2 0xd5406a8133880a 0xfc46b88cf1d2e 0x14041064171810a) (w 0x44408d880703af 0x5c61f08171040f 0x8360bd81350565 0x1840188171001d))) (q (q (w 0x5c6276887c801f 0xfb211fc8cb1d62 0x9b60d181dd0912 0x69c1af8cd90e0e) (w 0x153c1aa825d11ae 0x13bc326806f1b4a 0xd7415a823519be 0x161c09f8d09137e)) (q (w 0x46c08a811d119e 0x22b44658171047e 0x5c60188061001e 0x233c0e083550265) (w 0x1a1c570808c847f 0x9761a780f6811b 0x45408e80850681 0x33645a54283811a)))) (q (q (q (w 0xa0c0858241069e 0x474042808d06aa 0x282c46b408d822a 0x5c4467823f011a) (w 0x184018800f115a 0x774040820c801f 0x1c8439284690e0e 0xc1c1ab8465100e)) (q (w 0xd541a788cf0b0e 0x23623d803f11ae 0xc445683e1040e 0x29b2085c00f00c2) (w 0xd545088935184a 0xee40d28d8b1232 0x6ec43e4171869e 0x5c446b86b71a8a))) (q (q (w 0x18446780310216 0x3b9c099410b801e 0x233c1aa808d115a 0x7dc0b3887c811b) (w 0xfc13a850107ca 0x151c08885c7119e 0x4ce046811b100e 0x114421980cf0391)) (q (w 0x3ce40b88b2f0546 0x4cc4568a491dce 0x233c1f0808d023a 0xc4030800f0216) (w 0x14046888426801f 0xf84018856f0a8e 0x3c1ab87cd0fba 0x236113832c80c3)))))) (q (q (q (q (q (w 0x1a1455684e507dd 0x1d9c00083a30046 0x1c5449983070aca 0x1a7c192410b87f2) (w 0x42c49e8b8115fe 0xc1c0c0814507f2 0x18412f81338d0e 0x3c3f187e50fd2)) (q (w 0x7de50587ea8393 0x72600780310392 0x45a103c00f0fc1 0x171458f83a319b2) (w 0x2f1c1a7831507f2 0x1f940a282070c12 0x18434383550392 0x1f8c12f800f0fd2))) (q (q (w 0x3c01881f7001e 0x1f944a584d2822f 0xfc3f581c98c46 0x45c00787e90fba) (w 0x1f5c48f84e2840f 0x45c3f483b90656 0x73a106c207001e 0xc435b8377063e)) (q (w 0x1fac10381170b8e 0x9f208bc00f041a 0xd5c499834f0166 0x2ce76981e306aa) (w 0x2cc1ab83150939 0x161c3eb81f70167 0xc408b87e50fd2 0x13520e7c00f00c2)))) (q (q (q (w 0x1c41e683b319b2 0x1fa41a7868706aa 0xc6403081170fca 0x3102030c00f039e) (w 0x3fc322829b07b6 0x1eac03087eb011e 0x45c3f481cf0b5e 0x71400780310fc6)) (q (w 0x3e00787e9022e 0xc60ec849100b1 0x229a02cc0811471 0x22ba030c8cd007e) (w 0xfc43f406580ca 0x96c177407190e2 0x89c17e82f50652 0x17ec2ff8e64811f))) (q (q (w 0x46c1a98404822f 0x73e0668b4a838b 0x1cb431b85530321 0x78e3438a551662) (w 0x1d8428f841506e9 0xc08a810883ef 0xa043b3868503ee 0xe943cd834f07f2)) (q (w 0x1a1c0a28355060e 0x1e742798468840f 0xd540f185210f36 0x17a2106c687028a) (w 0x306c396423f82de 0x14448c83f116ea 0x4240ce87a302ea 0x26fc1af81a70e4e))))) (q (q (q (q (w 0x83411f80cd11f6 0xd540a2820702eb 0x1a1c46388b310ee 0x81e45f8206847f) (w 0x1643c38ea50f89 0x153c18a8c2f1396 0x2c844018af90a5a 0x5d41ab88a915b2)) (q (w 0x1a1c0a28355040e 0x1b8c0ad4175847e 0x42649e810882b7 0x357420d85190e59) (w 0xfc41f785b71836 0x26fc02886851232 0x4540b7819d03ee 0x7740408109023a))) (q (q (w 0x1c843d1870102b6 0xd3c393871d0502 0x5141aa83071162 0x5d41ab88b50d0e) (w 0x72028c00f0ca2 0x1bc41fa80fb1d4a 0x1edc023837b08ee 0x1640bc817f127a)) (q (w 0x1cb207dc87110ea 0x1eda084c79d16ee 0x375c77683f508ee 0x1b0c0be8045009e) (w 0x47408a81091646 0x3dc15680fb0222 0x1a1c52a8b31069e 0x21c43288355122e)))) (q (q (q (w 0x56e75283e881f7 0x5d61bd847707ea 0x21cc07d81d90f6e 0x8fc028887101de) (w 0x229a028c00f0ca2 0xd411240fb83d6 0xbd419482ef04ca 0x89c17e808f0ff6)) (q (w 0x1441ab831901f6 0x3541064035801e 0x36e2028c08506aa 0x2c842a7858b0b12) (w 0x14602888a915b2 0x21d41aa8f7704b9 0x3c3288051122e 0x3540d44051806a))) (q (q (w 0xd5402888b510e6 0x922028c035010a 0x3563438ae11b62 0x3540d4c35504b9) (w 0x81e32881eb810a 0xc6448b800f0632 0x112a01ac03500a2 0x1461ea800f0ca2)) (q (w 0x150201ac035001e 0x83635c867505b6 0x9b211fc6b90881 0x15746d9870700de) (w 0x69c3648da5046a 0x45476889bf039e 0x34240a288b5023a 0xd5c7588355027e))))))) (q (q (q (q (q (q (w 0x56a11ac6870942 0xe3412a80690a86 0x4d423785df0452 0x73c31087b706ba) (w 0x32ac17a82f911c2 0x3bc43982fd0aae 0x19441f0823510ee 0xd426f869b001e)) (q (w 0x1ae417a839282b7 0x8a6684835d039f 0x12bc11ac30d0025 0x46c3fa820d0946) (w 0x95617a82fd0222 0x1edc04084f907e1 0x151c1068c0708f2 0x264c2a783570fea))) (q (q (w 0x1ae417a82550352 0x8a443b887905fa 0xd4007865102b6 0x321c04688b282b7) (w 0x22d2046c36f0652 0x6a2114c5fd1956 0x8a418c8651011a 0x9560ad800f006a)) (q (w 0x1ae417a8329072d 0x56e007815b04aa 0x81e11481c1040d 0x3a14796877f0371) (w 0x7ac12ac2230382 0x6e40608a6c83d7 0x9540f5827f0bfa 0x21406a82070b0e)))) (q (q (q (w 0x3c328803502b6 0x2b5460e8322806b 0x20240ba87ca8183 0x56e17a8ae7115e) (w 0x56c018c0810061 0x2061ab865100ca 0x2040adc3d51175 0x2063288065007e)) (q (w 0x5d646281f50755 0xfc46980318062 0x204042865100ca 0x6e61ea800e8103) (w 0x19401f80811176 0xd4030800f0ca2 0x21fc006854a8103 0xbd446988cd01c6))) (q (q (w 0x3a071c8cd05fa 0x3c07181eb8442 0x72071c081006a 0x3e457b87c3063a) (w 0x76411b801307ea 0x1ad432088771002 0x22cc0e0853902ee 0x8b2103c8c7119a)) (q (w 0x5d211bc8c503ea 0x234c45d817703b2 0x1f1a0bac0850ca2 0x3424279827f04f6) (w 0x5de11181c11d0a 0x1454103827302e9 0xd404084df07c2 0x180a0bac00f01c6))))) (q (q (q (q (w 0x43c00980930a8a 0x233443b864101fe 0x234c0e288c48127 0xa140988dac81ff) (w 0x20242a3824f07be 0x44c43f86b901fe 0x3c0bb81750126 0xd604080e3006a)) (q (w 0x942040c3071b05 0x2e843428093899a 0x33425b85650b66 0x11941aa86870102) (w 0x6dc6ae40e3860e 0x203c1f984850b1e 0x38c54281730746 0x1194390808108d2))) (q (q (w 0x3fe1a78355060e 0x5e408a8f2d099d 0x3e842e9858b0642 0x2b645908e0b14da) (w 0x3fc20c85fd0bfe 0x28742e4838681ff 0x1d7c0db8d791aba 0xfbc1f983b70912)) (q (w 0x5cc0ee83a3101e 0x38c3838469150a 0x11941a787250e42 0x38e1ab8355060e) (w 0x38c087c34f0101 0x11941aa80ff116a 0x17ac05740e3860e 0x2dd46ae84850c26)))) (q (q (q (w 0x1c3c53688e1098a 0x1c94390822b0d96 0x2be1aa834f122e 0x2bc1ac85b310e9) (w 0x83c0bd40ff8d0e 0x1c9439086cb1646 0x2dc418b868106b2 0xca407f4113922e)) (q (w 0x18c4536835d071a 0xbd43438113015e 0xd3c007865101c6 0xda2057c03506aa) (w 0x8ac36488e1077a 0x68c76240ff8e4a 0xcba089c48514aa 0x29b450e8c250aa6))) (q (q (w 0x44e34381130c62 0x44c1a7835501fd 0x2bc08a811d122e 0x3c328803501c6) (w 0x3fe1188872815f 0x194407180af1146 0x3c028800f006a 0x181430c8b8a80a3)) (q (w 0x11c41f984850b1e 0xe8c03d880f0f32 0xd3c5d487270dc6 0x2be499829d060e) (w 0x8542548a0d1189 0x234c1268137015e 0x1944032803f060e 0xfc0ad8933053a)))))) (q (q (q (q (q (w 0x1c2057c65100ca 0x19405780e38462 0x14bc34c40af8ca2 0x29543ca832f0c32) (w 0x2a1459585d7141a 0x12dc10a84a902de 0xc1c08a811d1752 0x22ec0718355069e)) (q (w 0xfc46980af07aa 0x3c328805100ca 0xef46154051806a 0x234a057c7510d92) (w 0x5c2071c8a9007e 0x30aa089c3b91ed2 0x1c4435e875100de 0x13400a406f8e16))) (q (q (w 0x1a0c41d85d5158a 0x3da40fe83170d02 0xa7425b404d8772 0x20ac09f8933019a) (w 0x3361a783b91ed2 0x1a0441d80150ba9 0xfbc017831706aa 0xee47b4800100f6)) (q (w 0xd540264015869e 0x334151801500de 0x194441583b9069e 0x2c2419c40158226) (w 0x23bc4fb8c250992 0x4fc684839517f2 0xce2017c82b0772 0x19fc264845d0572)))) (q (q (q (w 0xee44778ac513ee 0x13cc6f4404d9056 0xbc026813d019e 0x19440898015023a) (w 0xd400780510772 0x8447b283e4802b 0x9242e78a6c805f 0xd3c1aa8ae90456)) (q (w 0x214079802f122e 0xa646a5405180b2 0x16341ee406f83de 0x1bc74b8051165e) (w 0x214079802f122e 0x10440db8d7880a3 0x1a8c3bb862f0abe 0x1a1c392822b0d4a))) (q (q (w 0x3cc2028051069e 0x1bc042802f122e 0x21402c823680a3 0xd3c032803f01c6) (w 0xfc0ad865100a2 0x3c328805100ca 0x2ba028c015006a 0x214540872513a2)) (q (w 0x3cc1a78115023a 0x1bc0178917010a 0xf5401888ba805f 0x2143288065007e) (w 0x3c028802f01c6 0xc6a017c015006a 0xd3c0db870905a2 0x3a7414f87991a96))))) (q (q (q (q (w 0x1bc2198651102a 0x1bc2c68405152a 0x10cc2158a2b1d2e 0x3da459784511e72) (w 0x33a018c1130772 0x134018811d03ca 0x2cbc22884330226 0x5401783b91e72)) (q (w 0x560078651006a 0xfcc1fb839f07ad 0xbe24886871cc2 0x1a142dc8459078d) (w 0x1ac55686c3020a 0x24f40ed8491005e 0x1c1c3d187e103c6 0x1c9439387150eb2))) (q (q (w 0x1a1c1ab814507f2 0xc1c3f28651069e 0x1f5c01f87eb1266 0x3c3f187dd011e) (w 0xf543ef4031802a 0x543ee8031006b 0xa744994031801e 0x23c3eb8031009b)) (q (w 0x543ee87e3001e 0x48460e80fc8063 0x76c017802100d6 0x1b9c38387a303c6) (w 0x1f841a787250e4e 0xc43f2865106ae 0xfc3f58687028a 0x1f8c3ee808f0fae)))) (q (q (q (w 0x1f7401a8015001e 0xc61aa8015001e 0x9042ae85571b65 0x15ac0e585f50256) (w 0x42c0fd87210516 0x1a1c0a28933069e 0xa241d18cf0806b 0x2fbc3478ebd16b2)) (q (w 0xc1c2ab83571956 0x5a028c687028a 0xdcc106830d0be2 0x1ae41ab83930f9a) (w 0xd408880510fbe 0x1f8c17e87e50ca2 0x54018800f05ea 0x5e00a87e304be))) (q (q (w 0x3c00a82730fc5 0x1fac1aa80168063 0x26200bc0150062 0xfcc4df85cf090a) (w 0x8c018c14707de 0x14600180010746 0x2e8434280930d91 0x1442b285b304de)) (q (w 0xd3c38e87250dda 0x1a1c67a83071266 0xe8c010803080a3 0xda450e40318006) (w 0x40434285cb0b9a 0x166183868701fa 0x16409080010061 0x33d414087250dca)))))))) (q (q (q (q (q (q (q (w 0xd3c38e86ed06ae 0x33d43f2803180a2 0x543ee803f0fd6 0x6e43ef4051802e) (w 0x543ee805100b3 0x1ae17a827880a3 0x14400a87d7001e 0x1be2d981f880a3)) (q (w 0x14400a80170fc2 0x694182819080a3 0x1ee6c583b91232 0x2f643ef86b90129) (w 0x1ec3eb891f06de 0x5c02887e5001e 0x7ac3f54017802a 0x5e1aa8015002e))) (q (q (w 0xba028c0150fc1 0x1e6c0f181db0106 0x3b4c38e87250e02 0x25ea017c34f06ae) (w 0x2163438ae11b62 0x1f841a7802f01ee 0x1fac3f2800f0ca2 0x16400a8017007e)) (q (w 0x131c69c4059802a 0xd741c682cf0606 0xf8418c8bbd0472 0x1f7400b8059001e) (w 0x12c44704093802a 0x1f9401e854f143a 0xdbc2e3803f0fd6 0xf84049834f0fae)))) (q (q (q (w 0xd5400a87dd00b2 0x1c0404181da807b 0x2a7c5ac871d0246 0xd5c2ab8cab069e) (w 0x8e42204059990e 0x24e00b800f0632 0x24c028808504b9 0xf402c87df0d72)) (q (w 0x3c32887e5002e 0x9cc0074051802a 0x1fac1aa80508127 0x14600a87e30126) (w 0x24d2049cc870355 0x66c1a7808301e6 0xd3c12840999232 0x24643af80930132))) (q (q (w 0x24e1dc8d8b034a 0x1aaa04cc3b91f2d 0x8443eb8d6d1df2 0x3c35a83770132) (w 0x14400b803d002a 0x24e1aa80928133 0x14404980990fd5 0x543f28017007a)) (q (w 0xb12007c00f0ca2 0x2a2433140158292 0x194c32a80e6802f 0x5e4023817e807b) (w 0x26624a830080a3 0x22a057c0030291 0x163436a817f00a2 0x2e2432d40cd96ee))))) (q (q (q (q (w 0x19a401540cf8c16 0x5fc3718ce88057 0x231401f88a481cf 0x56001801481e7) (w 0x4a07ec08f10dd 0x4062bf857912c2 0x22ca034c0a900d1 0x21ca085c89905ae)) (q (w 0x154009408f811e 0x156578857f0af2 0x152056c9a90159 0x12b40e3411385fe) (w 0x4841fa843e8243 0x2d404e82c11ce6 0x3a7c57b83af003a 0x26fc199896c813b))) (q (q (w 0x1fc2c240b5827e 0x51e72d80128247 0x2fc636862f0785 0x1c7438987250eb6) (w 0x5ec0248a5c8293 0x5260a48b29081a 0x5fc02881390705 0xfc1a8415b82f2)) (q (w 0x5ce55b801c82e3 0x115a0bac3290449 0x436286846d021a 0x5ce181834702e5) (w 0x2adc00e80910185 0x226c19388968123 0x3a944e5833a8187 0x5de06c847707ea)))) (q (q (q (w 0x7643dd837b0186 0x5141fc835508d2 0xd5c3fc823110de 0x224c44c889b0d0e) (w 0x200408987fa8187 0x28743298d5c8323 0x1d8428f852f1986 0x7f43b380030d0a)) (q (w 0xfe414083270e1e 0x24cc1838355069e 0x22a20cdc687028a 0x26fa0d1c8c70226) (w 0x67410c8a850092 0x1b3a024c3f9069e 0x124001880f03ee 0x1c74140819b0f36))) (q (q (w 0xc1c1aa834f07f2 0x66e0d18687028a 0x154438832908e5 0x1ac35d41ab85fe) (w 0x161c02a81ab10e2 0x66c07d82ff0d36 0x3572061c00f0186 0x23844a782610626)) (q (w 0x1bbc057419b94da 0x2ddc066805102f2 0x334450e80990b1a 0x66c115862b0692) (w 0x245c1aa834f0d0e 0x33606d87fa815f 0x1a6c2c38651192d 0x1eec179817701b7)))))) (q (q (q (q (q (w 0x4ac09d84bf06ba 0x226c3fc819d008a 0xd541ab88931132 0x5de3438145069e) (w 0x406281810108a9 0x12fc3de82f301b5 0x40409d812b06ba 0x15e40e640db8ca2)) (q (w 0xcec034819702be 0x140c58881e70f86 0x1ef4186806882bf 0x64406d80d902be) (w 0x12fc1ae89bf0412 0x674022812b0276 0xd3c1aa83570346 0x4740bb8687028a))) (q (q (w 0x11600780c30222 0x1a6449823110dd 0x1a407d86bb0355 0x1ac43840c3801e) (w 0x30c06dc2ff00aa 0x3c02280fb00d2 0xa3a022c69b0b0e 0x155c470815f869e)) (q (w 0x17720c8cc8702ef 0x68e2ab83f7193e 0x11411484a10321 0xfc45040458b0e) (w 0xfc3fd41919126 0x1b3402e41ab9012 0x18244078fb70952 0xc1c02280e3114a)))) (q (q (q (w 0x4dc060811300ca 0xd3c026824d0276 0x3c0c880e300c2 0x67202ec045060e) (w 0x3a20dcc45b0256 0x2c40ec849505aa 0xadc0d081bd0f7a 0x38c1a783550372)) (q (w 0xc1c605801307ea 0x26a4030819105fe 0x1941ab81ab115e 0x174088811d0226) (w 0x3c022819100c2 0xca4113802a80bb 0xac17888ae8057 0x644030805d00e2))) (q (q (w 0x26a015c045001e 0x3af40be858b15b2 0x26fc15a8cdf1062 0x342409f811d022a) (w 0x21ba02ec3071d62 0x18644c88a105e2 0x2c62b084bf1e59 0x3d40ec8a2f1b42)) (q (w 0x7c23986b501b2 0x21dc46681750652 0x1741ab88c71002 0x202417880ee81d3) (w 0x2a40908c4a81eb 0x158451741b985e6 0x3640dc87b703b2 0x26a4605801304e2))))) (q (q (q (q (w 0x9a20e0c2ff10fe 0x25c178800d0652 0x7040e2c22715ee 0x12fc36641c185fe) (w 0x1edc0ec8a2f1b42 0x4c13881b901b2 0xbfc43f89a91816 0x70408e8115038a)) (q (w 0xbc446941c185fe 0x18407a81c110f2 0xac074835700ba 0x4a015c00f008a) (w 0x862022cc0b1352 0x16cc407826f0116 0x11a40ec889700bb 0x1b1c36887210102))) (q (q (w 0xd3c18384651136 0x119402e40e986aa 0x5ca02ec355060e 0x1f043ff80f58972) (w 0x36402e8173836a 0x1b4423484a703b2 0x1b1c39087270e4a 0xc1c23283570102)) (q (w 0x1e1a02ec34f06aa 0x153c60189cb09fa 0x2c8440185030a5a 0x3a402e88a915b2) (w 0x6e43e5405d86ae 0x15fc2bc89850026 0x194401f84550a9e 0x2ea425480988103)))) (q (q (q (w 0x13418386e301ce 0x1ef40dc852481cf 0xddc4d480e703b2 0x6440718081115e) (w 0x203c1d88ba88103 0x19401f88c50b66 0x4d409d81370102 0xc1c026834f049a)) (q (w 0x1741ab81ab01c6 0xec42d980f2809b 0x13408e80e30136 0x176057804d80ba) (w 0x21d42d983590291 0x17406c806b122e 0x1a1c0268355069e 0x12a02ec00f0056))) (q (q (w 0x3c4612858d009e 0x2ddc361834f0456 0x34544fe835519a2 0x1112025c6870c46) (w 0x13144a7841b0c26 0xd6405f822b0e4e 0x1a1c33788750b66 0x3640358355069e)) (q (w 0x17408e81150096 0x3c015804d122e 0x14bc77f89088097 0x20d4725898501e6) (w 0x1ad406887bd03b2 0x8c423988af00ca 0x12c0d580710652 0xd5c007804d122e))))))) (q (q (q (q (q (q (w 0xcc40af404b8056 0x321c2ab88e106ce 0x1362c386870452 0xe141b286c30e7d) (w 0x342404d860104fe 0x85c18382c5072a 0x13409f89bf042a 0x28bc09a80b0809f)) (q (w 0xca43dd81d905ce 0xd5c3fc886f01a2 0x3c015804b009e 0xabc6ed405d8ca2) (w 0x189c27385d30b2a 0xd54340872718da 0x1c6c6d08023062e 0x28bc0bc817f00a2))) (q (q (w 0x14d47804051869e 0x148c4f881928103 0x2be2a884c90d12 0x2040578d2f002d) (w 0x1b1c37e872905be 0x147200bc7270e4a 0x1eb2058c34f0b1e 0x33a205fc0ef02d2)) (q (w 0x1a04162817b020e 0x33242eb85d309ce 0x3d1c0ec858d1e62 0x6e40a340e78c4e) (w 0x1edc4d482f30152 0x1b0c00f817510fe 0x65407389f10153 0x17bc39987630df6)))) (q (q (q (w 0x39e3138f4703b2 0x2bc4f880a90df1 0x3d1c02680e70aa2 0x76400b80b10c4e) (w 0x1441ab85ef069e 0x122c32d40a9809e 0x189c05f80a90c1a 0x19441ab8587002e)) (q (w 0x7641a7805d0bde 0x12c007804f00a2 0x38fa028c3550056 0xa340be83c10cfe) (w 0x4745178da11e5a 0xdb4277405d822a 0x395a054c5a50b16 0x3d1c4fb8f2d1a42))) (q (q (w 0x5bc2d28115023a 0xd5400b40b180ba 0x7641a780b10c4e 0x17bc1ab805100ba) (w 0x165a00bc02b0096 0x31b2028c55508a2 0x165c18b84e70d02 0x36843b584990046)) (q (w 0x20438f871b0ac2 0x4f40bf85350a5e 0xc5a02ec05102f2 0x1cc01184811a4a) (w 0x33a441a841a8163 0x139c26c80b11b42 0x1742ca85990aa2 0x5fc1a7804d00a2))))) (q (q (q (q (w 0x13c0bc8139027a 0x2c611088c480bb 0x7ec1ad40bf81b2 0x2fe04086cd017e) (w 0x1c4c2e886330e39 0xefc46f89b90cfe 0x162c7a289f1017e 0x1741a7804f009a)) (q (w 0x7ec29f40bf86aa 0xc2c1be810681cf 0x5ec0738ce90116 0xf042a884e709c2) (w 0x2bc37b876c8117 0x16441708aef0932 0x1341ab84d90116 0xa1a045c355069e))) (q (q (w 0x16cc04580af9756 0x36402680bf0162 0x1761aa805d03b2 0x4747968da1097d) (w 0x2fe04081de8117 0x5f2045c8350116 0xa346d0867f1c7e 0x14bc0408e571e5a)) (q (w 0x14408a811d0a6a 0x2bbc17080b081cf 0x39c2ca85990aa2 0x36402680510116) (w 0x184c72b405180ba 0x36405884d9088a 0x2bc1a78115023a 0x2a41aa80b10b66)))) (q (q (q (w 0x474028816f0b4a 0x5c06c804d00ba 0x5e015804b001e 0x87c68e82a109e9) (w 0x14b42758175071a 0x21e44018aa10652 0x1341ab801715b2 0x5e015804b009e)) (q (w 0x30c5a0858110e1 0x3c066806901f6 0x3ec03482ff07a6 0x388c269819d0c42) (w 0x1a6c32883570d2e 0xd3c09a83550d0e 0x122015c00f008e 0xd543438047828a))) (q (q (w 0x3ec5a088a48093 0x13e007804b80d2 0xae0bf802b02f1 0x1a5c34085c3009d) (w 0x1b8c0118025062e 0x5fc0bc81350056 0x4d4024804a804b 0x21c406887bc8057)) (q (w 0x33407d80691682 0xd5c01586e300e6 0x5fc09a8025178e 0x96328800f02f2) (w 0x5c4451849b115d 0x36c034402b8322 0x11a025c00f01f6 0x12c1aa86870dc6)))))) (q (q (q (q (q (w 0x5c015802501b2 0xf46ae4025801e 0x105428d8a1d0192 0x7744bb87610a3e) (w 0x1c1c38a821b0d0a 0x8c01487690dbe 0x1c8414080030002 0x12440787270e4a)) (q (w 0x1a1c1838933028a 0x21c2011c34f06aa 0x1a400482c902ea 0x1a6c01180cd0186) (w 0x941ab86510056 0x2262011c00f002e 0x229a012c89301fa 0xa5445140298216))) (q (q (w 0x1da40fb8684807b 0x1c8414080030f46 0x514024880f0e4e 0xd3c1aa8687060e) (w 0xbd410640038056 0xc012808f096a 0x364014803d05fa 0x3c00b802b0046)) (q (w 0x22cc08988a28007 0x46462283808047 0x1fec012c5470a1a 0x2252011c0230012) (w 0x8c44987f903ae 0x44408d8017001e 0xfdc1e140038006 0xb143ad83210bae)))) (q (q (q (w 0x11942b281a70002 0x540fe4001860e 0x1d7418b870d0dea 0x1b841e186810eae) (w 0x58c0af83f7081a 0x182468a83550002 0x6015862309a6 0x8645428067004d)) (q (w 0x29c17a88b1101e 0xd3c3908307112a 0xc1c232893303da 0xd541ea823110e6) (w 0x5600080d9007a 0xfc0c882d71175 0x406c803d002a 0xc1c67a84bc8003))) (q (q (w 0x8e00488b0802b 0x2364013c2c902e9 0x1a401188a310e2 0xd542698609002a) (w 0x408a811d0c46 0x56001800f002e 0x3fc03781bf021d 0x36401e83d51162)) (q (w 0xc000802b002a 0x37ea000c017001e 0xca40f481510146 0x22cc44a887306de) (w 0x2684275886e8007 0x9c40040159132 0x13b443a402390ee 0x1b0a014ceb10046))))) (q (q (q (q (w 0x37c0bd813d0272 0x1ca433182df02b6 0x1c9439086c705c2 0x1d467e8e2319f6) (w 0xd3c1aa8609178e 0x3ac427f80290d0e 0x541ab8355069e 0x22ea014ceb10006)) (q (w 0x32a015c8b30172 0x1841ab80230936 0xa675880290056 0x21ba01ec08d10e5) (w 0x1ae423640478066 0x264c2a7803d008e 0xa406c8eb10352 0x1261528046807b))) (q (q (w 0xa406c803d0056 0x4a40c040299d62 0x22cc44a800305fe 0x34242f18d4e8007) (w 0x5440ae8096807b 0x1fd41b7832903d2 0x54011c023004a 0x4740888003007a)) (q (w 0x5c00080290236 0xad404d4003801e 0x342409f8015937e 0xac0118060807b) (w 0x4740888003007a 0x5c00080290236 0xf2c11a4003801e 0x10c445988950ffa)))) (q (q (q (w 0x26fc66c8209039e 0xd7c1b08d4f06ba 0x444684813f06aa 0x8e014811b023a) (w 0x362015c06b10e5 0x3640158047054a 0x4fc0118014807b 0xc06c803d1a12)) (q (w 0x5c0078029023a 0xb1410140038002 0xe5467a835506be 0x1a1c1838d09027e) (w 0x1a041628e06802b 0x1c9c0b186e109ce 0x106c1a7870f1e5a 0x33447a386090ec6))) (q (q (w 0x188c65c835509a6 0x6943438d151e4a 0xac06c4023802a 0x5402480150046) (w 0x123200ac02301b2 0x6c41a54023860e 0x13ac05e821f0072 0x2c1c0f680431c5e)) (q (w 0xeb409888b10c12 0x1ff40ba80d10146 0x225445d887306ae 0xa600a86510046) (w 0xae45081bb10dd 0xe643f80ad0fe9 0xe424d80271011 0x8c01483570056))))))))) (q (q (q (q (q (q (q (q (w 0x11c44a4027802a 0x2a846de80948053 0xa415288bb10e6 0x54011802701b2) (w 0x5c00780010006 0x16a423c881a8003 0x2b64590852d0a9e 0x126c08688d30d72)) (q (w 0x444d88b50a1a 0x224a000c017001e 0xe7467f400387aa 0x56304811109ba) (w 0xe200bcf2d04b1 0x4f41e240238066 0x156c2648ed109d2 0x15d412b4027882a))) (q (q (w 0xf8c45240298ff2 0x43435c80d90057 0x24000850d001e 0x3641f188968073) (w 0xe444985010006 0x119a001c001001e 0x1ef201cc219047a 0x10d464d8af701ea)) (q (w 0x107a01ec8a310e2 0x1b0a021c8730622 0x8b41fc807900da 0x5cc0fa808516e2) (w 0xf402183571936 0xf61a7891701b2 0x1b466880630bad 0x35431582b5114e)))) (q (q (q (w 0x66c3de822b013a 0x21c421a8c9b0556 0xd5448b86871146 0x11e01e8651069e) (w 0xc2c08281630ee5 0x1d6436181790786 0x33442a98b770b1a 0xd2403c806d143a)) (q (w 0x66c11580d50c56 0xb0c1a78355122e 0x11c02186870556 0x12cc07b403d807a) (w 0x2141aa834f0e4a 0x11e48b88a503ea 0x1ffc2a7808507b9 0x1260b3831115ea))) (q (q (w 0x184c4a78b4d0ebd 0x101c1a7822b0e4a 0x1a1c0248875010a 0x12e1aa80498a06) (w 0x47448b80470086 0x11e01e81150236 0x13e1aa82bd064d 0x245c4518051914a)) (q (w 0x174024804280bb 0xf408d804706aa 0xff4100403d922e 0x1aa2021c30708fe) (w 0x22c464d8047869e 0x3b4c1ab804302e6 0x24ca02ec11706aa 0x11fc1aa8ed30072))))) (q (q (q (q (w 0xd547698047060e 0xf601e81170073 0x1184583894f0949 0xd3c07b822b0cde) (w 0x1a1c0fa808506aa 0x4007803c808f 0x11c44b403d8006 0x13c44b40619136)) (q (w 0xe444d889500c2 0x3c001803d1136 0x184c12840038002 0x101c1a780f709fe) (w 0x21d201ec08506aa 0xf6286803d0066 0xe14364807904cd 0x1c9c3908d150ed2))) (q (q (w 0x3ac1a7815f0e4a 0x34b2030c68706aa 0xd242ae807f19a2 0x1844c983b30c56) (w 0x1a1c1aa834f09fe 0x18e01287fe80c3 0xf8c03081110236 0xf62868587007a)) (q (w 0x3b4c1aa835f0d51 0x45c01e8d09016a 0x1861618060807b 0x227c0198239047d) (w 0x3c0008003007a 0x161c05a80608067 0x772030c03d1136 0x1b0c73d831514f6)))) (q (q (q (w 0xd5436387210dfe 0x1a608a811b023a 0xecc315806d002d 0xd541a784ff00d2) (w 0x5e2c383630d0e 0x45400b813f0cc9 0x226c0198061023a 0x3c0008003007a)) (q (w 0x184c12880f6802f 0xd3c1aa80851032 0x321c02681a88067 0xd3c27f80331162) (w 0xce11480b506aa 0x3dc3908d8f0d85 0x22c40428355069e 0xf608a811d0452))) (q (q (w 0x4240e18759004d 0x155c02681a306ce 0x9e3438c871956 0x9c45c805d0079) (w 0x6ca013c2290066 0x5da013c0270ca2 0x9c019cc870072 0xcc44a40278452)) (q (w 0xc00b8229004e 0x10a001c001001e 0xc44038830700b6 0x38c07981f500ca) (w 0x5e0c883570356 0x474013c4390f9d 0xb0c6ee83f9088a 0xce0fa82bd0c12)))))) (q (q (q (q (q (w 0x3c00b80e301e6 0x8a00bc0030002 0x2be41ab83550a66 0x48c3e0402383ea) (w 0x1acc05685270ffe 0x8c28688c51186 0x22841ab80288047 0xc00b8023113e)) (q (w 0x1ffa011c00f0002 0x2314056802986ae 0xc000850d07c6 0xcc44b40398046) (w 0x4011803d9136 0x21ea011c00f0072 0x91c73d82d109a2 0x1fc0ec89c70496))) (q (q (w 0x21fc57b80f50f96 0x22ec40483550a66 0x7d41a78b7106ae 0x92c26888008073) (w 0x1fc0ec8271138e 0x2c62d87ad0026 0x1ff432083770d6a 0x28fc0b0400b83ea)) (q (w 0x14cc0058aa10087 0x2dc41a7803906aa 0xc00081f506ae 0x3c06c8023002e) (w 0x1b0c24185ac8017 0x271c08a808b1cf6 0x5cc03f8c9b03b2 0x36400588b106ae)))) (q (q (q (w 0x8c00b8001001e 0xddc02188028017 0x2c46988cf06ae 0xddc021400b8006) (w 0x228444f83570ff2 0x2e001800f0016 0x102201cc1210121 0xddc57b8039147e)) (q (w 0xcc462404d9352 0x23a40b580ec80bb 0x1340d781210072 0x7640da87c11352) (w 0xd5c32884df0bb2 0xcc458802900ba 0xc011800b001e 0x408b8001002e))) (q (q (w 0x3c000800b007a 0x400487da8003 0x127c02f4003801e 0x184c33882510956) (w 0x2e8c34c86210c0e 0x1c9c33787590102 0x1f8c0df85b307f2 0x1f9411880550fae)) (q (w 0xfc3f58687014e 0xbd41a783550fba 0x3c00087db0fc2 0x1f7400180010fbe) (w 0xd32001c0010fd2 0x2b6c1d7400b8002 0x194400585030202 0x3c3ed87dd0006))))) (q (q (q (q (w 0xa943ef40038002 0x2e00780010fb6 0x35a400e852d1395 0x2d643648c1b003e) (w 0xd5475e868f034e 0x15cc3eb830717de 0x32ac352862107a6 0x155c1ab87cd190e)) (q (w 0x19443f286870016 0x171c00787db014e 0x1faa00bc0010006 0x5e000801704e6) (w 0x16cc3eb8205081d 0x1f840358687034a 0x5c3f187e50aae 0x5e001800b0002))) (q (q (w 0x400b82210fd5 0xc6448f832c802f 0x7e113800106de 0x7c3f181c90fd1) (w 0x1faa011c001002e 0x8e00080230376 0x188401283d3075d 0x1f3424d87eb09a6)) (q (w 0xbfc3f0860906ae 0x1f6c00b87e90fca 0x94a012c001001e 0x32e4792835519a2) (w 0x1f9468a86870c46 0x126c3ed40338002 0x1f8c01987eb001e 0x1f7c01187d7004a)))) (q (q (q (w 0x400180170fd2 0x155c1b1840e8047 0x1eaa012c0010fca 0x3040dc84a90132) (w 0x1fa43f280451352 0xc1c00787db05fe 0x8c3f580170b8e 0x1f9412681430002)) (q (w 0x940008003060e 0x3edc3e6801f0fae 0x18241aa8357069e 0x400b87e90fc2) (w 0x164200fc0030046 0x14d424580cf14b2 0x16fc7db81fb0fda 0x3c2d9860917ce))) (q (q (w 0x1f84000836f0fca 0x1f8c65487eb0bde 0x5c3f48023003e 0x932012c0010006) (w 0x389c1d183f91702 0x1f942d984f117ce 0xc1c00087e91952 0x1f8c01287d70fc2)) (q (w 0xc00b8023003e 0x2d1c6c040038002 0x1fa200bcf051dbe 0x1f7c286800b03c2) (w 0xc00780010fb6 0x3c02487da8017 0xd543f2800b06ae 0x401f87eb0006))))))) (q (q (q (q (q (q (w 0x2e3c009401f8632 0x4442818961061a 0x1f3400f87d71266 0x7d400787db06ae) (w 0x43ee80030fc2 0x2c3f280468027 0x1faa00fc0010006 0xc641b7801f0086)) (q (w 0x41ab87cd0fd2 0x394460892c803f 0xe3a011c5571a26 0x1fac1bb86b5083a) (w 0x10f43f185e70046 0x8e41838ab30efa 0x1f941ab801f0fae 0x43f4800f0fb6))) (q (q (w 0x1f8400180130016 0x2bac013400b8002 0xaf464a83f91032 0x1f9400786091bba) (w 0x1f84001800b0002 0x600080030cb2 0x56400389670039 0x6a001c125029e)) (q (w 0x132c456800b8d72 0x1424000400f8002 0x200dc00f0027 0xd5c3fe850503fe) (w 0x3c00d80010316 0x2fdc0558ad6801f 0x14b40c5850f025a 0x1a1c1ab89e30ff6)))) (q (q (q (w 0x229400084cb0002 0xaa40c581d28037 0x4265801b115e 0x4e009801b801e) (w 0x90a001c18b0005 0x4c45980010316 0x2007c00f0036 0x2c01640038006)) (q (w 0x55c43e40138002 0x3c000802d0026 0x7e00580008037 0x622009c013001d) (w 0xd40888bf70296 0x233c06c818b06aa 0x3c016850f0026 0x102009c01b0002))) (q (q (w 0x247c287839b19a6 0x4016800102da 0x62c1c584428037 0x14b400a81328047) (w 0xd5c4f187f91006 0xb3401180290d0e 0x143c328818b0736 0x6c000800f005a)) (q (w 0x9a2009c013001e 0x2ec006814d000e 0x419a8227023e 0xb34404401585fa) (w 0xb4287818b06ae 0xb40098a0b0002 0x632007c00f0002 0x4e000818903a2))))) (q (q (q (q (w 0xa00dc39b0842 0x40c584010a0a 0x8e1ab81aa8007 0x4d472040038006) (w 0x294179818504c6 0x15b2012c0010316 0x5b424780d30afa 0x3c289800f0002)) (q (w 0x124403b83f2804f 0x3400c83228053 0xe5c1c686b506ba 0x60a00cc2fd05ea) (w 0x1c156802d832e 0xb340c280c10a9a 0x93409a814306ee 0x4b446b818b060e))) (q (q (w 0x1a019c8070002 0xddc0c2854d005a 0x9c45087f9025a 0x4c06082ad0066) (w 0x93400c81350286 0xd3c1aa8357060e 0x40c585c70006 0x234c1bc8f5e8007)) (q (w 0x3c00080031136 0x4d40c640038b8e 0x661838001049a 0x62c00c85e11005) (w 0x2ac288835706aa 0x21fa001c0030002 0x56000801506f2 0x21f40cc829108a5)))) (q (q (q (w 0x1aec10982f10526 0x153416782e50542 0x161c55081650722 0x6600085c7001e) (w 0x62016c3d910fd 0xc48f812d002a 0x202200ac00102da 0x541ab87f505e2)) (q (w 0x178407740158006 0x247c00a80ab02a2 0xe000816d0006 0xe341c882f50d75) (w 0x1a6c2c388e106ba 0x56000818b0aae 0xa00cc389031d 0xce2e3800f002a))) (q (q (w 0x1a01ac5570975 0x4b4019809f08c6 0x164c13540078002 0xbf4000818b000e) (w 0x141422f400785ea 0xcc00387fb0073 0x11ca003c0010316 0x1c35d80010316)) (q (w 0x1a6c2e3800f0b0e 0x62001c3570006 0x3e05580078a22 0x5b448f85a310e1) (w 0xe400080330006 0x4001816d123e 0x12a461282be8007 0xc1c10a82b7106e)))))) (q (q (q (q (q (w 0x9c1bc88ca8033 0x446388cd1132 0x84c1f540278006 0x2e0435a82f30746) (w 0xfe41268391071a 0xddc000818b060e 0x9401487ca8067 0x2e0400680c70746)) (q (w 0xd541fc824d0066 0x5b41dc8f690032 0xd5c01383070002 0xa4c0cc8182801b) (w 0x4d417282a1030a 0x62c126838d0a9a 0x62c1838377059a 0x22843fc812d1136))) (q (q (w 0xd5400683570002 0x132c287801a801b 0x40c5800d0033 0x340c58400801b) (w 0x62c003400d8002 0x1e000800d0156 0x2006c1270001 0x2c0c043401b86f2)) (q (w 0x193406f83430baa 0xd3c33182990cf2 0xfc421d8a5518de 0x123c2f7899d03e2) (w 0x5b400d887d03aa 0x21dc1dc88790002 0x67c26540258006 0x1c43f886f004a)))) (q (q (q (w 0x3456740258002 0x2006c0250036 0xb4000889d02a6 0x55c0c58007001a) (w 0x62c0078001004a 0x49c438400d8002 0x10d40068001000e 0x5400c4007801a)) (q (w 0x36000818b000e 0xc200ac1270ff5 0x33d4454800102da 0x229c449800706aa) (w 0x4a001c003001a 0x228c287839b11fe 0x4006818b0006 0xe000818b001e))) (q (q (w 0xc43883570029 0x62c01c800d0002 0x188c00b80038002 0x1ed40968234800f) (w 0x20043d787fe801b 0x142c001800d06ae 0x12a007c00101ae 0xc08b800f06ae)) (q (w 0x21cc23588b2801f 0x3ca007c003001e 0x233403880138f5e 0xfc00184df001e) (w 0x2400081551682 0xcdc4b280568013 0x142c0aa80d70012 0x10c40db40098002))))) (q (q (q (q (w 0x15e404082c71aba 0xd7c22487270afe 0x1ebc3378f6506ba 0xd540048211177a) (w 0x55434380031da6 0x9dc5bf400f8002 0x240b68357001e 0x22c2007c00102aa)) (q (w 0x1ebc1ae84490ade 0x5540018009177a 0x22ca00ac00f0002 0x1944007801507aa) (w 0x2332007c0010a0a 0x137c00780138026 0x52007c003007e 0xf8c45e4007800e))) (q (q (w 0x3c00388cb0006 0x137c00980010a0a 0x2dfa003c003007e 0x1c1ab87f5025a) (w 0x141400081550012 0xf8c01740078002 0x3e41fa83e88013 0x1ffc0048ac6801f)) (q (w 0x1414001816d06ae 0x3c5400780230002 0x308411984fb0a9e 0x137c1aa8155181a) (w 0x1c18485c7007e 0x107a004c0010a0a 0x30342848c21001e 0x1414184800902aa)))) (q (q (q (w 0x21d2004c0070002 0xc24007401387c6 0x14143fa8c0d0c8e 0x554004800706ae) (w 0xcdc5aa40078002 0x10ba003c001000e 0x254c54e85451892 0x126c487800b06ee)) (q (w 0x10dc1f940098d6e 0x2046ae86191d3a 0x2954171400f8742 0x1e4c007808303b6) (w 0x1c9436387270e0e 0xc000816d069e 0x113c396400f86ae 0x184c1868b7516c2))) (q (q (w 0x22943d783e3080e 0x429d85110f6a 0x1e6c39287fb0d0e 0x3b4c1ab834f0e3a) (w 0xc1aa80071152 0x3c3d7802e802b 0x3b4c1aa800102da 0x5444980510006)) (q (w 0x3e00388a90006 0xc00085110055 0x6842944015800e 0x31200bc307049a) (w 0xfe4126812b0dde 0x14ac452843d1ca6 0x19400a8893091e 0x40b688a9001e)))))))) (q (q (q (q (w 0xc1aa8307000e 0x13bc1fb840e801f 0x1b0c45583210b4a 0xd3c5f78721000a) (w 0x3b4c68985570452 0xc1c559858706aa 0x1ed416340158006 0x225c32089a90a22)) (q (w 0x6600088c50ffe 0x233428883cb0019 0xb3c57388a11012 0x2e044bb88c90412) (w 0x16c1fc824d15aa 0x640fa87af087a 0xc1aa83070002 0x3641ab800f002a))) (q (q (w 0x23240148ae8801b 0x5045c080050746 0xc1c1a783f9049a 0x6600a800306aa) (w 0x76c52a821d017d 0xac437f82490106 0x25dc0f986cd0d7a 0x64105805b1602)) (q (w 0xc1c559800102da 0x3c00683570006 0x662888962801b 0x22845338377002d) (w 0x232408180190ff2 0x7cc00281110042 0x9345c081350282 0x19441aa830707f2)))) (q (q (q (w 0x5b4001800d01c2 0x5e0078001002a 0x92424a8b010111 0xb4c295820b00b6) (w 0xc1c559800102da 0x2a5c70e40198006 0x10f46ee8c951ca6 0x641ab801703ea)) (q (w 0x40b6800d01c2 0x5400183071566 0x360018117001e 0x143c00f802b1159) (w 0x4001800d0996 0x2c06c400f800e 0x102c57440158002 0x1f446483a107e6))) (q (q (w 0x142da84c90746 0x1c9c3b383850d0a 0x3b4c183834f0e42 0xc1aa807b0d0e) (w 0x161ab800102da 0xa2c30985a1045d 0x1ec0028407069e 0x132c2878355002a)) (w 0x3b4c0008007001a 0x2c00f0006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1245237),(1,434216),(2,572018732441198645),(3,1761333),(4,140202833805465),(5,16175079577),(6,6510010421),(7,5771812917),(8,1148519072331563174),(9,7969813157100739010601),(14,9798992004),(15,16175079477),(26,828759096983035991),(27,1013410532009648156),(29,52),(35,314470623812600459959996948521),(39,38387564214362227004055593),(41,963870935839670358),(44,172882053737965715336367424304165991817240),(49,1013420427009884188),(50,117656200806486),(61,38387305946426697996230700),(73,314470623812609461662968619049),(89,172882219891465188148620082377491348791320),(108,16107044936),(119,100066027552821),(139,7181082665),(151,1085468677548253337),(195,2555863417153749595076360365522985),(214,534850852282945978051306119254),(278,33853833920184564108623880),(285,140200014717075),(331,81920327385112),(350,508962286787223593),(374,140203907063961),(447,12819292332),(460,118759537975443),(497,972839648697425961),(506,14832746653),(508,217710416273454),(513,140753663099063),(530,140749837885585),(534,17114259609),(547,140753663090841),(613,123159664861280),(725,1080987068220760113),(733,279806489139363398442331578409),(736,2292174757820628459961609578004519),(938,7895895594564756512854),(999,1787970838340345860),(1036,486444288650321940),(1134,436896998114320454),(1173,977381184965771318),(1178,32039854985043497118449708),(1220,131954817998920),(1300,7969898764533234868357),(1332,1080943082117406761),(1333,101167352037529),(1377,7584178256),(1382,1080987068220760240),(1388,876636),(1397,486444287844851717),(1424,8523702366),(1434,4169450601101000327247),(1442,932341889620869256),(1448,1157557605855379484),(1469,62129185620016),(1508,508966138030718993),(1513,972878684850651271),(1543,1013431976714764369),(1579,7969898764534979698823),(1604,508963389520125993),(1610,62129185718308),(1612,972878135094853780),(1745,828762947018981512),(1774,62129185521700),(1843,4169401049959085973521),(1848,752156666665181192),(1852,972878686863958152),(2011,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2508842 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x132c002800b119d 0x160008007001a 0x225c0b6829700c5 0x5403d80b2802b) (w 0xf8c1aa816d06ae 0x1c265850f0006 0x153c60740158002 0x2b645908ac30a5a)) (q (w 0x132c2878005002a 0x3c0008007001a 0x7c00488d6800b 0x3426580010a1e) (w 0x3e00380050002 0x428780091189 0xc00783e3000a 0x1c00684cb0a1e))) (q (q (w 0xd5402c40058002 0xc000816d0126 0x132c02388748013 0x1443c80030002) (w 0x21f4000800b000e 0x1443a400d800a 0x21f417680ee801f 0x14000800d10fe)) (q (w 0x19fc46e8934801b 0x3edc2df839f0b76 0xaf46ee834f1256 0x3c0fa83e30c12) (w 0x21c443c80010996 0x1c0068355000a 0x143c009400f8006 0x4002800d001e)))) (q (q (q (w 0x6b464c40058006 0x3609683370a22 0x22a418c80471149 0xc003800500ca) (w 0x3e00080070996 0x1aec11d87551b45 0xcdc0968651084a 0x4e0008007000a)) (q (w 0x1ef416e8b7b1149 0x34449848f0026 0x132c3fd80050006 0x360078001000e) (w 0x14006858700a5 0x361ab80070002 0x28a400e40098012 0x4b4288839917a6))) (q (q (w 0x11c450400f866e 0x111c00786b5112e 0x1418c800101b2 0x4ba009c003022e) (w 0x560008005066e 0x1f240418e7114d5 0x4c19b80151186 0x4e00180050002)) (q (w 0x3c35a80351141 0x36419b84250606 0x56000800d000a 0xbec0de8b4507e9) (w 0xe34033837f016e 0x23140fa834f045a 0x45c09683030d6a 0xcdc21280dd0006))))) (q (q (q (q (w 0x4200bc0050002 0xb3c17b82450412 0x230c46b81f5159a 0x5419b8009002e) (w 0x1c26580050026 0x4600181170002 0x2bac1fc85350f9d 0xaf46ee8c951032)) (q (w 0x3c44b898903ea 0xc08b80050002 0x1704124400f8ca2 0x2f2473380830c1a) (w 0x1418c87c114d2 0xc0068651022e 0x4c2d58b7a8027 0x123c3288005066e))) (q (q (w 0x4e00080070996 0x61c33f85551669 0xaf4644834f0b7e 0xc0fa804f0c12) (w 0x1aea006c48f001a 0x4c19b8425085a 0x140088651001e 0x3e00080070996)) (q (w 0x39e462b80a10039 0x1fe428883370732 0x460078001000a 0x201c0048b510805) (w 0xcdc00887ff001a 0x4265800f1006 0x2003c005000e 0x160038005006e)))) (q (w 0x4003800b100d 0xf8c3ff4009800a 0x1c28780050012 0xec1ab80030002) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h33 h44 h52 h58 h59 h62 h64 h79 h80 h96 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3954,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z931 u90 90) u114 114),Z1864,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z159,Z4080,Z159,Z159⟩,(R u21 (R Z1059 u5 5) 21),Z2019,(R u57 Z2927 57)⟩,⟨(R u1 Z415 1),Z1227,(R u106 Z2250 106),Z3470⟩,⟨Z593,Z1597,(R u79 Z2427 79),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u101 Z1891 101),Z2806⟩,⟨⟨Z182,Z4113,Z182,Z182⟩,(R u30 (R u21 Z1085 21) 30),Z2044,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u42 42),Z1358,(R u37 Z2290 37),Z3521⟩,⟨(R u79 Z657 79),Z1725,Z2473,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R u101 Z1933 101),Z2840⟩,⟨⟨(R Z296 u69 69),(R Z4143 u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),Z2060,Z3319⟩,⟨Z528,(R u30 (R u21 Z1449 21) 30),Z2359,Z3610⟩,⟨(R u79 Z764 79),Z1785,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4042 u90 90) u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1035,(R Z1983 u167 167),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z373,(R Z1206 u32 32),Z2181,Z3412⟩,⟨Z554,Z1571,(R Z2406 u15 15),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R (R Z2644 u113 113) u123 123),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3960,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,Z1868,(R u62 Z2764 62)⟩,⟨⟨Z163,Z4090,Z163,Z163⟩,(R u85 Z1064 85),Z2024,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),Z2256,Z3475⟩,⟨(R Z614 u80 80),(R u96 Z1641 96),Z2437,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,(R u101 Z1896 101),Z2814⟩,⟨⟨Z186,Z4127,Z186,Z186⟩,(R u85 Z1108 85),Z2048,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u106 Z492 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3545⟩,⟨(R u30 Z683 30),(R (R Z1737 u33 33) u42 42),(R Z2483 u80 80),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2851⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4149,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3325⟩,⟨(R Z538 u15 15),(R u85 Z1487 85),Z2370,Z3632⟩,⟨(R (R u79 Z771 79) u80 80),Z1796,Z2606,Z3914⟩⟩,⟨⟨⟨Z146,(R Z4046 u90 90),Z146,Z146⟩,Z1039,(R u101 Z1988 101),Z2902⟩,⟨(R Z377 u136 136),Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420⟩,⟨Z558,(R u96 (R u79 Z1582 79) 96),(R u79 Z2412 79),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,Z2680,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R u37 Z1875 37),Z2769⟩,⟨⟨Z174,Z4102,Z174,Z174⟩,(R u85 Z1073 85),Z2029,(R u62 Z3166 62)⟩,⟨Z459,Z1256,(R u106 Z2264 106),Z3495⟩,⟨Z618,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,Z1905,Z2824⟩,⟨⟨Z247,(R Z4133 u114 114),Z247,Z247⟩,(R u21 Z1131 21),Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z503 106),(R (R Z1391 u89 89) u123 123),Z2333,Z3550⟩,⟨Z706,(R Z1761 u114 114),(R Z2487 u80 80),Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u37 Z1959 37),Z2859⟩,⟨⟨(R u79 Z334 79),Z4155,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1188,(R u106 Z2154 106),Z3351⟩,⟨(R u79 Z543 79),(R u62 (R u30 Z1510 30) 62),Z2383,Z3639⟩,⟨(R (R u79 Z775 79) u80 80),Z1800,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3921⟩⟩,⟨⟨⟨Z151,Z4055,Z151,Z151⟩,(R u21 Z1045 21),(R u101 Z1998 101),Z2908⟩,⟨(R Z400 u80 80),(R u96 Z1219 96),Z2203,Z3427⟩,⟨Z567,(R u96 Z1586 96),Z2416,Z3694⟩,⟨Z896,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2695 u114 114) u124 124),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R u37 Z1885 37),Z2776⟩,⟨⟨Z178,Z4107,Z178,Z178⟩,(R u30 (R u21 Z1078 21) 30),Z2034,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z470,Z1341,(R u37 Z2278 37),Z3505⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,(R u37 Z1910 37),Z2830⟩,⟨⟨Z288,Z4137,Z288,Z288⟩,(R u21 Z1142 21),Z2056,(R u96 Z3310 96)⟩,⟨Z516,Z1428,(R u62 Z2345 62),Z3604⟩,⟨(R (R Z720 u80 80) u94 94),Z1773,Z2551,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4037 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u37 Z1970 37),Z2875⟩,⟨(R u79 Z346 79),Z1195,(R u122 (R u106 Z2160 106) 122),Z3359⟩,⟨Z547,(R u62 (R u30 Z1520 30) 62),Z2390,Z3645⟩,⟨Z795,Z1811,Z2639,Z3927⟩⟩,⟨⟨⟨Z155,Z4059,Z155,Z155⟩,(R u21 Z1050 21),Z2011,(R u57 Z2923 57)⟩,⟨(R Z405 u80 80),(R u96 Z1223 96),(R (R Z2219 u105 105) u123 123),Z3445⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1591 79),(R u79 Z2421 79),Z3742⟩,⟨Z901,Z1852,Z2700,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z932 u114 114),Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z160,Z4084,Z160,Z160⟩,(R u85 Z1060 85),Z2020,(R u57 Z2928 57)⟩,⟨(R u1 Z420 1),(R u96 Z1228 96),(R u106 Z2251 106),Z3471⟩,⟨Z600,(R u79 Z1598 79),(R u79 Z2428 79),Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1892 101),Z2811⟩,⟨⟨Z183,Z4124,Z183,Z183⟩,(R u85 Z1103 85),Z2045,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3522⟩,⟨(R Z669 u69 69),Z1728,Z2475,Z3825⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1934 101),Z2842⟩,⟨⟨(R Z298 u69 69),(R Z4144 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),Z2061,Z3321⟩,⟨Z532,(R u30 (R u21 Z1452 21) 30),(R u106 Z2362 106),Z3611⟩,⟨(R u79 Z765 79),(R Z1787 u33 33),(R (R Z2566 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4043 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1036,(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z374 u136 136),(R Z1208 u32 32),Z2183,Z3415⟩,⟨(R u79 Z555 79),(R (R Z1574 u15 15) u32 32),(R Z2408 u15 15),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,(R Z2645 u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,Z941,Z1869,Z2765⟩,⟨⟨Z164,Z4093,Z164,Z164⟩,(R u85 Z1065 85),Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z437 65),(R u57 Z1245 57),Z2258,Z3488⟩,⟨Z615,(R u96 Z1650 96),Z2439,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z979,(R u101 Z1898 101),Z2815⟩,⟨⟨Z187,Z4128,Z187,Z187⟩,(R Z1128 u94 94),Z2049,(R (R Z3259 u123 123) u125 125)⟩,⟨Z496,(R Z1388 u89 89),(R (R Z2325 u105 105) u125 125),Z3546⟩,⟨(R u30 Z687 30),(R u106 Z1749 106),(R Z2484 u80 80),Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4026 u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2855⟩,⟨⟨(R u79 Z331 79),Z4150,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3326⟩,⟨(R u79 Z539 79),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u106 Z2373 106),Z3633⟩,⟨(R (R u79 Z772 79) u80 80),Z1797,Z2607,Z3917⟩⟩,⟨⟨⟨Z148,(R Z4049 u90 90),Z148,Z148⟩,Z1040,(R u101 Z1995 101),Z2903⟩,⟨Z380,(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3422⟩,⟨Z562,(R u96 Z1583 96),Z2413,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2683,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R u37 Z1876 37),(R u62 Z2770 62)⟩,⟨⟨Z175,Z4104,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),Z2030,(R u62 (R u30 Z3167 30) 62)⟩,⟨Z460,(R u30 Z1293 30),Z2267,Z3500⟩,⟨(R (R Z639 u5 5) u15 15),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z2457 u44 44) u176 176),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z984,(R u37 Z1906 37),Z2825⟩,⟨⟨(R Z272 u5 5),Z4134,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),Z2053,Z3298⟩,⟨(R Z506 u90 90),(R (R Z1393 u89 89) u123 123),(R u62 Z2339 62),Z3560⟩,⟨Z715,Z1765,(R u57 Z2490 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,(R u37 Z1960 37),Z2862⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1189,(R u122 (R u106 Z2155 106) 122),Z3352⟩,⟨(R u79 Z544 79),(R u30 Z1517 30),Z2385,Z3641⟩,⟨Z788,Z1801,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,(R u21 Z1046 21),(R u101 Z1999 101),Z2909⟩,⟨(R Z401 u80 80),Z1220,Z2205,Z3428⟩,⟨Z570,(R u96 (R u79 Z1587 79) 96),(R u79 Z2417 79),Z3701⟩,⟨Z897,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2697 u114 114) u124 124),(R Z3944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2795⟩,⟨⟨Z179,Z4108,Z179,Z179⟩,(R u21 Z1080 21),Z2035,Z3211⟩,⟨Z471,Z1352,(R u37 Z2281 37),Z3506⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1698 65) 101),Z2462,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u37 Z1911 37),Z2832⟩,⟨⟨Z290,Z4140,Z290,Z290⟩,(R u21 Z1143 21),Z2057,(R (R Z3311 u124 124) u126 126)⟩,⟨Z520,(R u96 Z1437 96),(R u62 Z2349 62),Z3606⟩,⟨(R (R Z721 u80 80) u94 94),Z1774,Z2560,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4038 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1029,(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z349 u69 69),Z1198,(R u122 (R u106 Z2162 106) 122),Z3375⟩,⟨Z548,(R (R u30 Z1521 30) u32 32),Z2394,Z3649⟩,⟨(R (R Z798 u15 15) u32 32),Z1813,(R (R Z2641 u113 113) u123 123),Z3928⟩⟩,⟨⟨⟨Z156,Z4060,Z156,Z156⟩,(R u21 Z1052 21),Z2016,(R u57 Z2924 57)⟩,⟨Z406,Z1224,(R (R Z2220 u105 105) u123 123),Z3446⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1592,(R u79 Z2424 79),Z3745⟩,⟨Z903,Z1854,(R u37 (R u21 Z2710 21) 37),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z933 u90 90) u114 114),Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z161,Z4086,Z161,Z161⟩,(R u85 Z1061 85),Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z421 1),Z1231,(R u106 Z2253 106),Z3472⟩,⟨(R Z612 u80 80),(R u96 Z1637 96),Z2429,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1894 101),Z2812⟩,⟨⟨Z184,(R Z4125 u114 114),Z184,Z184⟩,(R u85 Z1105 85),Z2046,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z486,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3524⟩,⟨Z671,(R (R Z1734 u33 33) u42 42),Z2478,Z3854⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2849⟩,⟨⟨Z300,(R Z4147 u114 114),Z300,Z300⟩,(R u85 Z1166 85),Z2062,Z3322⟩,⟨(R Z533 u15 15),(R u30 (R u21 Z1455 21) 30),(R u106 Z2366 106),Z3612⟩,⟨(R u79 Z766 79),(R Z1788 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨Z139,(R Z4044 u90 90),Z139,Z139⟩,Z1037,(R u101 Z1986 101),Z2893⟩,⟨(R Z375 u136 136),(R u96 Z1213 96),Z2185,Z3417⟩,⟨(R u79 Z556 79),(R (R Z1577 u15 15) u32 32),Z2409,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),Z1822,(R (R Z2646 u113 113) u123 123),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3982,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z943,Z1870,(R u62 Z2767 62)⟩,⟨⟨Z172,Z4094,Z172,Z172⟩,(R u85 Z1068 85),Z2026,(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),(R u106 Z2260 106),Z3489⟩,⟨(R Z616 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2444,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u101 Z1901 101),Z2816⟩,⟨⟨Z188,Z4129,Z188,Z188⟩,Z1129,Z2050,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u106 Z498 106),(R (R Z1389 u89 89) u123 123),Z2329,Z3547⟩,⟨(R u30 Z690 30),(R u106 Z1753 106),(R Z2485 u80 80),Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,Z1957,Z2856⟩,⟨⟨Z332,Z4153,Z332,Z332⟩,Z1180,(R u57 Z2083 57),Z3327⟩,⟨Z541,(R u30 Z1506 30),(R Z2379 u126 126),Z3635⟩,⟨(R (R u79 Z773 79) u80 80),Z1798,Z2610,Z3918⟩⟩,⟨⟨⟨Z149,Z4052,Z149,Z149⟩,Z1041,(R u101 Z1996 101),Z2906⟩,⟨Z382,(R u96 Z1217 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨Z565,(R u96 Z1584 96),Z2414,Z3690⟩,⟨Z883,(R (R Z1840 u44 44) u164 164),Z2692,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,(R u37 Z1879 37),(R u62 Z2771 62)⟩,⟨⟨Z176,Z4105,Z176,Z176⟩,Z1076,Z2031,(R u62 (R u30 Z3168 30) 62)⟩,⟨Z462,(R u30 Z1305 30),(R Z2274 u124 124),Z3501⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 (R Z1657 u80 80) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u37 Z1907 37),Z2827⟩,⟨⟨Z284,Z4135,Z284,Z284⟩,(R u21 Z1140 21),Z2054,(R u96 Z3299 96)⟩,⟨Z512,(R u96 Z1425 96),(R u62 Z2343 62),Z3598⟩,⟨(R (R Z718 u80 80) u94 94),Z1770,(R Z2511 u33 33),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u37 Z1961 37),Z2863⟩,⟨⟨(R u79 Z343 79),Z4161,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1192,(R u106 Z2156 106),Z3353⟩,⟨(R u79 Z545 79),(R u62 (R u30 Z1518 30) 62),Z2387,Z3642⟩,⟨Z790,Z1808,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3923 u90 90)⟩⟩,⟨⟨⟨Z153,(R Z4057 u114 114),Z153,Z153⟩,(R u21 Z1048 21),(R u101 Z2000 101),Z2910⟩,⟨(R Z403 u80 80),Z1221,(R (R Z2217 u105 105) u123 123),Z3430⟩,⟨Z576,(R u96 Z1588 96),(R u79 Z2418 79),Z3703⟩,⟨Z898,Z1845,(R Z2698 u124 124),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,(R u101 Z1889 101),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z180,Z4109,Z180,Z180⟩,(R u30 (R u21 Z1081 21) 30),Z2042,Z3227⟩,⟨Z473,Z1353,(R u37 Z2284 37),Z3517⟩,⟨Z651,Z1712,Z2466,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,(R u37 Z1913 37),Z2837⟩,⟨⟨Z291,(R Z4141 u114 114),Z291,Z291⟩,(R u21 Z1144 21),Z2058,Z3317⟩,⟨Z521,(R (R Z1444 u90 90) u124 124),(R Z2351 u42 42),Z3608⟩,⟨(R (R Z723 u80 80) u94 94),Z1775,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1031,(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z353,Z1201,(R u106 (R Z2165 u105 105) 106),Z3385⟩,⟨(R u79 Z550 79),Z1553,Z2399,Z3651⟩,⟨(R (R Z801 u15 15) u32 32),Z1814,(R (R Z2642 u113 113) u123 123),Z3930⟩⟩,⟨⟨⟨Z157,Z4061,Z157,Z157⟩,(R u21 Z1053 21),Z2017,(R u57 Z2925 57)⟩,⟨(R u1 Z408 1),(R u96 Z1225 96),(R Z2221 u123 123),Z3447⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2425,Z3747⟩,⟨Z906,Z1857,(R u37 (R u21 Z2716 21) 37),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z934 u90 90) u114 114),Z1867,Z2753⟩,⟨⟨Z162,(R Z4088 u114 114),Z162,Z162⟩,(R u85 Z1062 85),Z2023,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z429 u137 137),(R u57 Z1239 57),Z2254,Z3473⟩,⟨(R Z613 u80 80),(R u96 Z1639 96),Z2435,Z3755⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4001 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,Z971,(R u101 Z1895 101),Z2813⟩,⟨⟨Z185,Z4126,Z185,Z185⟩,(R u85 Z1106 85),Z2047,Z3245⟩,⟨(R u106 Z489 106),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3525⟩,⟨(R u30 Z674 30),(R Z1735 u33 33),Z2482,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2850⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4148,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1167 85),Z2063,Z3323⟩,⟨(R Z534 u15 15),(R u30 (R u21 Z1456 21) 30),(R u106 Z2368 106),Z3613⟩,⟨(R u79 Z768 79),(R Z1791 u33 33),Z2594,Z3913⟩⟩,⟨⟨⟨Z141,(R Z4045 u90 90),Z141,Z141⟩,Z1038,(R u101 Z1987 101),Z2895⟩,⟨(R Z376 u136 136),Z1214,Z2188,Z3418⟩,⟨(R u79 Z557 79),(R u96 Z1580 96),Z2411,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1825,Z2679,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u37 Z1873 37),(R u62 Z2768 62)⟩,⟨⟨Z173,Z4096,Z173,Z173⟩,(R u85 Z1069 85),Z2028,(R u57 Z3118 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1251 57),(R u106 Z2262 106),Z3491⟩,⟨(R Z617 u80 80),(R u96 (R Z1654 u94 94) 96),Z2450,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z191,Z4132,Z191,Z191⟩,(R u21 Z1130 21),Z2051,(R Z3261 u125 125)⟩,⟨(R u106 Z500 106),(R (R Z1390 u89 89) u123 123),(R u62 Z2332 62),Z3548⟩,⟨Z702,(R u106 Z1756 106),(R Z2486 u80 80),Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,Z1958,Z2858⟩,⟨⟨Z333,Z4154,Z333,Z333⟩,Z1182,(R (R Z2086 u33 33) u42 42),Z3328⟩,⟨Z542,(R u62 (R u30 Z1507 30) 62),Z2382,Z3637⟩,⟨(R (R u79 Z774 79) u80 80),Z1799,Z2613,Z3920⟩⟩,⟨⟨⟨Z150,Z4053,Z150,Z150⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z2907⟩,⟨Z386,Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨Z566,(R u96 (R u79 Z1585 79) 96),(R u79 Z2415 79),Z3691⟩,⟨Z894,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2694 u114 114) u124 124),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R u37 Z1880 37),(R u62 Z2773 62)⟩,⟨⟨Z177,(R Z4106 u114 114),Z177,Z177⟩,(R u21 Z1077 21),Z2033,(R u62 (R u30 Z3178 30) 62)⟩,⟨Z465,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3503⟩,⟨(R u79 Z645 79),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u37 Z1908 37),Z2829⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,(R u21 Z1141 21),Z2055,(R u96 Z3300 96)⟩,⟨Z515,(R u96 Z1426 96),Z2344,Z3603⟩,⟨(R Z719 u80 80),Z1771,Z2547,Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1024,(R u37 Z1969 37),Z2869⟩,⟨⟨(R u79 Z344 79),Z4164,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1194,(R u106 Z2158 106),Z3357⟩,⟨Z546,(R u62 (R u30 Z1519 30) 62),Z2388,Z3644⟩,⟨Z792,Z1809,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨⟨Z154,Z4058,Z154,Z154⟩,(R u21 Z1049 21),Z2009,Z2911⟩,⟨(R Z404 u80 80),(R u96 Z1222 96),(R Z2218 u105 105),Z3443⟩,⟨(R (R Z587 u44 44) u140 140),(R u96 (R u79 Z1589 79) 96),Z2420,Z3706⟩,⟨Z899,Z1850,(R (R Z2699 u114 114) u124 124),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z967,(R u101 Z1890 101),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z181,Z4110,Z181,Z181⟩,(R u21 Z1083 21),Z2043,Z3231⟩,⟨Z476,Z1355,(R u37 Z2287 37),Z3519⟩,⟨(R u79 Z656 79),Z1724,Z2472,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4017 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u101 Z1932 101),Z2838⟩,⟨⟨Z293,(R Z4142 u114 114),Z293,Z293⟩,(R Z1154 u151 151),Z2059,Z3318⟩,⟨Z522,Z1447,(R u106 Z2356 106),Z3609⟩,⟨(R u79 Z761 79),Z1782,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1033,(R u37 Z1974 37),(R (R Z2882 u52 52) u184 184)⟩,⟨Z370,(R Z1203 u32 32),Z2170,Z3388⟩,⟨(R u79 Z551 79),Z1566,(R Z2404 u15 15),Z3661⟩,⟨Z830,Z1817,(R Z2643 u113 113),Z3931⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,(R u21 Z1057 21),Z2018,(R u57 Z2926 57)⟩,⟨(R u1 Z414 1),(R u96 Z1226 96),(R (R Z2222 u105 105) u123 123),Z3469⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1596 79),(R u79 Z2426 79),Z3749⟩,⟨Z921,Z1861,(R u37 (R u21 Z2719 21) 37),(R Z3953 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

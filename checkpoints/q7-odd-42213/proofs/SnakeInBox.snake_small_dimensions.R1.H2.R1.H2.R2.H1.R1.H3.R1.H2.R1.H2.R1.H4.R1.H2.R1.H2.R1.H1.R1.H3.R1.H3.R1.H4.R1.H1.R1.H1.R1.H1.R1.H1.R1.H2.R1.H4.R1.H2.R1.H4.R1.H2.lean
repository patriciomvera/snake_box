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
private def s2508842 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114587343) (lf 57349) (lf 57349)) (node (lf 811043) (lf 679987) (lf 811043) (lf 811043)) (node (lf 30239925518358) (lf 3318163) (lf 30239925518358) (lf 30239925518358)) (node (lf 7315529805) (lf 131953610063926) (lf 7315529805) (lf 7315529805))) (node (node (lf 2617319431) (lf 60480052543526) (lf 2617319431) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 1153061708313116862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 819216) (lf 69823216705591) (lf 69823216705591)) (node (lf 53331750412361) (lf 876644) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1543675923) (lf 7584194661) (lf 1543675923) (lf 1543675923)) (node (lf 876603) (lf 3227941) (lf 876603) (lf 876603)) (node (lf 13758963909) (lf 426012) (lf 13758963909) (lf 13758963909)) (lf 52232641372183)) (node (node (lf 47832446984211) (lf 110621361574202983892762670) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 3350935) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535120453641) (lf 12214255668) (lf 44535120453641) (lf 44535120453641)) (lf 6510321741))) (node (node (node (lf 1335431) (lf 6510329936) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1007675) (lf 55528894308389) (lf 55528894308389)) (node (lf 104465954168982) (lf 3211631) (lf 104465954168982) (lf 104465954168982)) (node (lf 14027432133) (lf 13422649416) (lf 14027432133) (lf 14027432133))) (node (node (lf 4765048839) (lf 130857454854342) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 3187075) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325179) (lf 12214255640) (lf 17114325179) (lf 17114325179)) (node (lf 62127843418185) (lf 131956831289446) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 15944596496403) (lf 110016382146554406048989228) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315267629) (lf 3309863) (lf 7315267629) (lf 7315267629)) (node (lf 47834058006599) (lf 14362001436) (lf 47834058006599) (lf 47834058006599)) (lf 51682885550102)) (node (node (lf 14429642887) (lf 62129789829200) (lf 14429642887) (lf 14429642887)) (node (lf 16174686381) (lf 3342661) (lf 16174686381) (lf 16174686381)) (node (lf 43985364615176) (lf 786484) (lf 43985364615176) (lf 43985364615176)) (lf 1826911))) (node (node (node (lf 873787397950718084) (lf 59380406698052) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 893021) (lf 1368103) (lf 1368103)) (node (lf 516155) (lf 3252619) (lf 516155) (lf 516155)) (node (lf 6376005711) (lf 126458199326806) (lf 6376005711) (lf 6376005711))) (node (node (lf 13745036271621) (lf 132506789404873) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786647049) (lf 3260675) (lf 26940786647049) (lf 26940786647049)) (node (lf 2089151) (lf 819224) (lf 2089151) (lf 2089151)) (node (lf 53331750363153) (lf 139654083887216) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 10182836931262867980292) (lf 62129856897071) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228259887) (lf 3244331) (lf 4228259887) (lf 4228259887)) (node (lf 56629748359175) (lf 876572) (lf 56629748359175) (lf 56629748359175)) (lf 122060220711062)) (node (node (lf 1677901844) (lf 62129655382064) (lf 1677901844) (lf 1677901844)) (node (lf 3959873587) (lf 3162443) (lf 3959873587) (lf 3959873587)) (node (lf 647245) (lf 1925172) (lf 647245) (lf 647245)) (lf 69825498701911))) (node (node (node (lf 4630683653) (lf 1892455) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 69827176546366) (lf 56628540153895) (lf 56628540153895)) (node (lf 434221) (lf 229392) (lf 434221) (lf 434221)) (node (lf 5302181903) (lf 15435874400) (lf 5302181903) (lf 5302181903))) (node (node (lf 40133852274697) (lf 893035) (lf 40133852274697) (lf 40133852274697)) (node (lf 26391030824968) (lf 3178761) (lf 26391030824968) (lf 26391030824968)) (node (lf 55530505183301) (lf 17046683672) (lf 55530505183301) (lf 55530505183301)) (lf 6107619411)) (node (node (lf 47830433718291) (lf 69826438291535) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 3178801) (lf 7449468967) (lf 7449468967)) (node (lf 12027736546106405347334) (lf 426019) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1810525)) (node (node (lf 6241361941) (lf 1007699) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 3342667) (lf 1499191) (lf 1499191)) (node (lf 1925325) (lf 12214599734) (lf 1925325) (lf 1925325)) (lf 14967070935)))) (node (node (node (node (lf 1161947396767268868) (lf 53332690051153) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 29140078370853) (lf 67076786634802) (lf 29140078370853) (lf 29140078370853)) (node (lf 34088551759894) (lf 3162467) (lf 34088551759894) (lf 34088551759894)) (node (lf 6241755205) (lf 117661166649416) (lf 6241755205) (lf 6241755205))) (node (node (lf 4764803079) (lf 56631426072614) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 140203706269886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 229400) (lf 69823216672815) (lf 69823216672815)) (node (lf 62128917192783) (lf 16107044964) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 5570224147) (lf 7584194637) (lf 5570224147) (lf 5570224147)) (node (lf 10994736881380318609442) (lf 3309861) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 13490495621) (lf 12214255644) (lf 13490495621) (lf 13490495621)) (lf 51682885648454)) (node (node (lf 47832446984199) (lf 140203907735783) (lf 47832446984199) (lf 47832446984199)) (node (lf 62125695672361) (lf 3178821) (lf 62125695672361) (lf 62125695672361)) (node (lf 43985364631620) (lf 1597492) (lf 43985364631620) (lf 43985364631620)) (lf 53332555702301))) (node (node (node (lf 1597575) (lf 6510313552) (lf 1597575) (lf 1597575)) (node (lf 55528088969221) (lf 8523833435) (lf 55528088969221) (lf 55528088969221)) (node (lf 101167352037526) (lf 3244399) (lf 101167352037526) (lf 101167352037526)) (node (lf 14832771277) (lf 139651399532616) (lf 14832771277) (lf 14832771277))) (node (node (lf 13745036271623) (lf 130857454854310) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 3195139) (lf 1384489) (lf 1384489)) (node (lf 1564855) (lf 13422362648) (lf 1564855) (lf 1564855)) (node (lf 62128917192781) (lf 139653412798566) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 29138736029715) (lf 1957999) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 3326247) (lf 368677) (lf 368677)) (node (lf 56630151028807) (lf 786460) (lf 56630151028807) (lf 56630151028807)) (lf 122060287959238)) (node (node (lf 14429905047) (lf 62129789829168) (lf 14429905047) (lf 14429905047)) (node (lf 16174686377) (lf 3211591) (lf 16174686377) (lf 16174686377)) (node (lf 114912455598217) (lf 819252) (lf 114912455598217) (lf 114912455598217)) (lf 53332690034775))) (node (node (node (lf 1409359877) (lf 59380406698020) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 8188166236) (lf 30239724216359) (lf 30239724216359)) (node (lf 483379) (lf 3187075) (lf 483379) (lf 483379)) (node (lf 7449747535) (lf 14362173526) (lf 7449747535) (lf 7449747535))) (node (node (lf 22541666164741) (lf 132506789404841) (lf 22541666164741) (lf 22541666164741)) (node (lf 26391030841380) (lf 3293443) (lf 26391030841380) (lf 26391030841380)) (node (lf 17114325175) (lf 15435874328) (lf 17114325175) (lf 17114325175)) (lf 62127843385361)) (node (node (lf 10000416900) (lf 69826572574799) (lf 10000416900) (lf 10000416900)) (node (lf 7449485359) (lf 3260715) (lf 7449485359) (lf 7449485359)) (node (lf 56630687948871) (lf 1925148) (lf 56630687948871) (lf 56630687948871)) (lf 14564384969)) (node (node (lf 13745371906056) (lf 9445818464107210014896) (lf 13745371906056) (lf 13745371906056)) (node (lf 3691405331) (lf 3195211) (lf 3691405331) (lf 3691405331)) (node (lf 745551) (lf 16107044916) (lf 745551) (lf 745551)) (lf 69825498701903))) (node (node (node (lf 4630814725) (lf 56631493189671) (lf 4630814725) (lf 4630814725)) (node (lf 56627600613383) (lf 69827176415294) (lf 56627600613383) (lf 56627600613383)) (node (lf 434205) (lf 426000) (lf 434205) (lf 434205)) (node (lf 7449862223) (lf 876640) (lf 7449862223) (lf 7449862223))) (node (node (lf 40134926082057) (lf 909419) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 3326217) (lf 101716168319113) (lf 101716168319113)) (node (lf 55530236715013) (lf 286748) (lf 55530236715013) (lf 55530236715013)) (lf 5839151123)) (node (node (lf 30238247673863) (lf 69826438291503) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228243471) (lf 3211583) (lf 4228243471) (lf 4228243471)) (node (lf 12027736550504854511622) (lf 1335348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 6510321755)) (node (node (lf 303139) (lf 1007667) (lf 303139) (lf 303139)) (node (lf 34638307581975) (lf 3178833) (lf 34638307581975) (lf 34638307581975)) (node (lf 1053962173398220994) (lf 12214632502) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 17114587355)))) (node (node (node (node (lf 1335429) (lf 53332622934096) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1040507) (lf 55528357437477) (lf 55528357437477)) (node (lf 855785096552431766) (lf 3309923) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7315497029) (lf 13422559304) (lf 7315497029) (lf 7315497029))) (node (node (lf 2617434119) (lf 60480052314150) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 17249067249) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1432179320012849198) (lf 286744) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53331750412305) (lf 17046683748) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 10134659219) (lf 7584194605) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430754) (lf 3211559) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 918844288368394372) (lf 1597468) (lf 918844288368394372) (lf 918844288368394372)) (lf 51682885648406)) (node (node (lf 14429642899) (lf 140203907735759) (lf 14429642899) (lf 14429642899)) (node (lf 62125695639569) (lf 3227973) (lf 62125695639569) (lf 62125695639569)) (node (lf 40136872591368) (lf 13422362676) (lf 40136872591368) (lf 40136872591368)) (lf 6510321693))) (node (node (node (lf 1335443) (lf 6913040483) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 8523833403) (lf 55528894275589) (lf 55528894275589)) (node (lf 104465886920854) (lf 3285391) (lf 104465886920854) (lf 104465886920854)) (node (lf 15906513101) (lf 14362083414) (lf 15906513101) (lf 15906513101))) (node (node (lf 22541666164743) (lf 1071984270166769830) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663461) (lf 3227907) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325175) (lf 14362001432) (lf 17114325175) (lf 17114325175)) (node (lf 53331750395921) (lf 16107044971) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 29139004497941) (lf 69826572574823) (lf 29139004497941) (lf 29139004497941)) (node (lf 892973) (lf 3162411) (lf 892973) (lf 892973)) (node (lf 56630687899719) (lf 819228) (lf 56630687899719) (lf 56630687899719)) (lf 122060287959190)) (node (node (lf 118209782145159) (lf 508967238280806448) (lf 118209782145159) (lf 118209782145159)) (node (lf 3691421747) (lf 3227975) (lf 3691421747) (lf 3691421747)) (node (lf 8560262142083443769540) (lf 15435874356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69825498701915))) (node (node (node (lf 2483101701) (lf 55531914428452) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 2089087) (lf 56628003282983) (lf 56628003282983)) (node (lf 483381) (lf 3219847) (lf 483381) (lf 483381)) (node (lf 6375989319) (lf 131955757547606) (lf 6375989319) (lf 6375989319))) (node (node (lf 40133852209157) (lf 128108608430249) (lf 40133852209157) (lf 40133852209157)) (node (lf 22542538801160) (lf 3326211) (lf 22542538801160) (lf 22542538801160)) (node (lf 1614019) (lf 876568) (lf 1614019) (lf 1614019)) (lf 62128917192721)) (node (node (lf 1237015) (lf 69826572574767) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 3309867) (lf 4228243495) (lf 4228243495)) (node (lf 56630687883271) (lf 16107044892) (lf 56630687883271) (lf 56630687883271)) (lf 14564376776)) (node (node (lf 1677901832) (lf 9445818464106941382832) (lf 1677901832) (lf 1677901832)) (node (lf 3557072917) (lf 3244363) (lf 3557072917) (lf 3557072917)) (node (lf 876635) (lf 17046683700) (lf 876635) (lf 876635)) (lf 69825364451415))) (node (node (node (lf 11074084997) (lf 61029808136231) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 140754603065534) (lf 56628540203047) (lf 56628540203047)) (node (lf 368669) (lf 12214255632) (lf 368669) (lf 368669)) (node (lf 7449731087) (lf 16107044960) (lf 7449731087) (lf 7449731087))) (node (node (lf 79791760605864921497911300) (lf 876643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 3277077) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1459208065542299652) (lf 1335324) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1522266157846519826)) (node (node (lf 47830433718279) (lf 110620845065368920025317422) (lf 47830433718279) (lf 47830433718279)) (node (lf 7449600047) (lf 3244351) (lf 7449600047) (lf 7449600047)) (node (lf 127008023060679) (lf 11274715176) (lf 127008023060679) (lf 127008023060679)) (lf 53332555816989)) (node (node (lf 319523) (lf 811091) (lf 319523) (lf 319523)) (node (lf 34088551858214) (lf 3293521) (lf 34088551858214) (lf 34088551858214)) (node (lf 5436448837) (lf 126456051843126) (lf 5436448837) (lf 5436448837)) (lf 14967038159)))) (node (node (node (node (lf 1597573) (lf 6510329948) (lf 1597573) (lf 1597573)) (node (lf 29139809902597) (lf 1007707) (lf 29139809902597) (lf 29139809902597)) (node (lf 104465954168998) (lf 3309933) (lf 104465954168998) (lf 104465954168998)) (node (lf 7315628109) (lf 13422592072) (lf 7315628109) (lf 7315628109))) (node (node (lf 4764917767) (lf 131407143297191) (lf 4764917767) (lf 4764917767)) (node (lf 127005875314855) (lf 3162371) (lf 127005875314855) (lf 127005875314855)) (node (lf 1432213954964701230) (lf 426008) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53331750395977) (lf 15435915366) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 1220629) (lf 7315693645) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 3227943) (lf 401453) (lf 401453)) (node (lf 1630279) (lf 13422362652) (lf 1630279) (lf 1630279)) (lf 47834259308566)) (node (node (lf 118209782145171) (lf 1974385) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795126800) (lf 3293509) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 43985364631560) (lf 14362001460) (lf 43985364631560) (lf 43985364631560)) (lf 6241755165))) (node (node (node (lf 1597587) (lf 13060772241828668530722) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1007725) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416639145) (lf 3342703) (lf 12416639145) (lf 12416639145)) (node (lf 5436465223) (lf 14362116182) (lf 5436465223) (lf 5436465223))) (node (node (lf 40133852209159) (lf 127558852591782) (lf 40133852209159) (lf 40133852209159)) (node (lf 22542605918217) (lf 3252619) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 786456) (lf 17114325167) (lf 17114325167)) (node (lf 62128917192777) (lf 17046683755) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 29138736029701) (lf 62129856897103) (lf 29138736029701) (lf 29138736029701)) (node (lf 3288719399) (lf 3195179) (lf 3288719399) (lf 3288719399)) (node (lf 47833655336967) (lf 15435874332) (lf 47833655336967) (lf 47833655336967)) (lf 118761685827734)) (node (node (lf 13745439023113) (lf 62129789599792) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 3342663) (lf 3557187603) (lf 3557187603)) (node (lf 8560262138234951729288) (lf 876596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 53332690001999))) (node (node (node (lf 4630585349) (lf 59380406452260) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546759) (lf 69827176546398) (lf 30239321546759) (lf 30239321546759)) (node (lf 483357) (lf 196624) (lf 483357) (lf 483357)) (node (lf 7449731143) (lf 819296) (lf 7449731143) (lf 7449731143))) (node (node (lf 22541666230281) (lf 131957033337000) (lf 22541666230281) (lf 22541666230281)) (node (lf 26391030841352) (lf 3350935) (lf 26391030841352) (lf 26391030841352)) (node (lf 1613893) (lf 16107044888) (lf 1613893) (lf 1613893)) (lf 101553901283135817486237712)) (node (node (lf 30238247673875) (lf 62129856700463) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154436111) (lf 3326251) (lf 3154436111) (lf 3154436111)) (node (lf 12027664488512367419398) (lf 17046683676) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 6376104027)) (node (node (lf 1677885448) (lf 1007715) (lf 1677885448) (lf 1677885448)) (node (lf 29140413874196) (lf 3293515) (lf 29140413874196) (lf 29140413874196)) (node (lf 1486246157188972620) (lf 117659958689846) (lf 1486246157188972620) (lf 1486246157188972620)) (lf 69825364418639))) (node (node (node (lf 1543577607) (lf 60480052543558) (lf 1543577607) (lf 1543577607)) (node (lf 56628540137479) (lf 140754602934462) (lf 56628540137479) (lf 56628540137479)) (node (lf 1564735) (lf 786448) (lf 1564735) (lf 1564735)) (node (lf 4058707078566841466894) (lf 17046683744) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 110512261111941) (lf 1007723) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 3178789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1459221259950268420) (lf 11274616860) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 120960776175764)) (node (node (lf 47832447000599) (lf 110621361578709332567638062) (lf 47832447000599) (lf 47832447000599)) (node (lf 4058562945784431820814) (lf 3277119) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1646665) (lf 11275165736) (lf 1646665) (lf 1646665)) (lf 6241869853)) (node (node (lf 417827) (lf 811059) (lf 417827) (lf 417827)) (node (lf 34088551858198) (lf 3342675) (lf 34088551858198) (lf 34088551858198)) (node (lf 6241787981) (lf 12214689846) (lf 6241787981) (lf 6241787981)) (lf 17114587351)))))
set_option maxRecDepth 65536 in
private def p2508842 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3121d9c2850535 0x722062c129025e 0x24c07e4129829a 0xb4404780c30246) (w 0xab415482af057e 0xa62097c003054e 0xa040e243b5849a 0xee607680fe876f)) (q (w 0xbca1ddc20d043d 0x4cc08243bd862a 0xefe0ae81ce8267 0x70c1e0c279052d) (w 0x36c06b80fc8787 0x36e07680f681af 0x5dc16a830105ed 0x6741e143c58186))) (q (q (w 0xadc16b41998332 0x904198419d8186 0xa2e145829a85af 0xc2216ac2d50185) (w 0xef612e8177077a 0xc16883110559 0xf1e18882f48787 0x3f21e4c1f10385)) (q (w 0x22410a43cb81da 0xad615b82b4842b 0x82a059c0890165 0x17c0e442b7835e) (w 0xabc1568002879b 0xabe01d8164855b 0x59a1e7c1850525 0x30a1e8c03b035e)))) (q (q (q (w 0xb4406143c38786 0xf4e13f80fc85a3 0x5da1eac2770421 0xa9c00142f585ea) (w 0x16c03a42a78552 0xf5e07681008553 0xf660e382810201 0x1da1edc03b00e9)) (q (w 0x22405a43dd809e 0xa4a1f0c03b07bf 0x9fc10943e38482 0x63413943e581ee) (w 0xec05b418d84ea 0x9d613e821e84e7 0x6cc0b343e7838e 0xfae126829687d3))) (q (q (w 0xf121f6c20d0441 0xa5a1f7c25904b6 0x51c11743f1850a 0x51c111422f8122) (w 0xfd6096810687e7 0x42a15ac2b50005 0x6cc13840a98152 0xfe6106822287ef)) (q (w 0xa1414c43fb829a 0x5dc1e382e487fb 0x4d609a8144878f 0x2820a2c2390491) (w 0x1f405240a180fa 0x1f603e80a2814b 0x982051c23b04bd 0x8ec12e42498476))))) (q (q (q (q (w 0x83e11e820e84bb 0x662047c07b011d 0x8ec1f7419983ee 0x4be03d812e84bf) (w 0xa130c2b30005 0xac400142ab8556 0xac616680c28007 0x30a159c2cf0185)) (q (w 0xbc40bb40c385a6 0xb3e1798176859b 0x5da169c2f702ed 0xbfc0de417785f2) (w 0xbc6182820e837b 0xac2107c303041d 0xc4c16642b18626 0x83e189820e859b))) (q (q (w 0xaca155c3150555 0xc5416742b3862a 0xb0618882c0859f 0xb92163c311058d) (w 0xc4417642e58622 0xe186800285db 0xb9a061c30d0185 0xc0417e42e78602)) (q (w 0x986180826085e7 0xb2a169c30105a5 0xb8415d42cb85c2 0xb861b180108577) (w 0x5ea008c3450021 0x1c0bd400f801e 0x2e005817a800f 0x83a0bdc08105e1)))) (q (q (q (w 0xd6c17040818102 0x4619e8010841f 0x85a170c08907c9 0xdc05c42f18112) (w 0x9dc14942f781ca 0x6bc0b442f98426 0x25404d83c285fb 0xc0602b82ac85ff)) (q (w 0x5da145c1ed0515 0xfb20d1c1a30356 0x3cc07f43038132 0x7b410340f380ae) (w 0xe00182bc860b 0x3f20eec1dd0609 0x6ac10540fd84f6 0xaf602d83008357))) (q (q (w 0xc061a3815d069d 0x44409380c305bd 0xb7e11f82928187 0xa62182c1310545) (w 0x3f4186c0d101a6 0xb6207ec0d1019e 0x85a073c0e70562 0xb3417d42d98032)) (q (w 0x5740e54311836e 0x4f415a82e88627 0x74c0e643158032 0x40a1b1c06b068b) (w 0xb7a1e1c0d1019e 0xf5414942df8472 0x1421eac24702fa 0x9c11140038006)))))) (q (q (q (q (q (w 0x34c06783ec804f 0xf96106821280a3 0x9a1f7c19b043d 0x8341084027804a) (w 0xb6604582d887ff 0x85a200c1a105e9 0xa5a0c3c183030e 0x9a201c23f0476)) (q (w 0xec0b34027841a 0x8240c98296880b 0x6840b3440783e6 0x102e0d881688813) (w 0xd8a1dfc1d3077d 0xa9414f436383fe 0x103e0f9829a881b 0xa62206c1310819))) (q (q (w 0xc3c12e428d851a 0x316062829c8823 0x312209c14703a1 0x592062c2a501d2) (w 0x98c0c640e98276 0xa9413180c50462 0x4ee0e98312818b 0x6360f981ed05a5)) (q (w 0x8c60f981ed05e9 0x822189c1ad0415 0x15420944158362 0x10661438292882f) (w 0x1d2205c0390815 0x52c1f7441b805e 0x4e4123821087df 0xaf404f8100883b)))) (q (q (q (w 0x107e16a82d104c2 0x10860c9818f043d 0x9a2211c3090145 0x6bc1044425849a) (w 0x6660cc819e884f 0x81a0cfc03907d1 0x71a1f4c1db03d6 0x134038442980be)) (q (w 0x99410082a08857 0x996125821e8403 0x28a108c28f0421 0x7a40e6428f81b2) (w 0x10be1db8100885b 0x10c609081230789 0x87c11180d90141 0x17c1db80fe8867))) (q (q (w 0x10d61208212876f 0x1da1e0c3c10389 0x6140b14437806e 0xa140f882968873) (w 0x3dc026833a8877 0xc941ac807b00fe 0x63c13c83c880f7 0x5e4062407f880e)) (q (w 0x5e60bf83d4818b 0x4f210ac20d0429 0xc9617a827985ca 0x2d2046c08d01ed) (w 0xc1a19dc09b005a 0x1640e342f385e6 0xd660a683078376 0x34c06883d30441))))) (q (q (q (q (w 0xf4e0a6821e8793 0x17c03943d5841a 0x1d40208314887b 0x712020c07b00ee) (w 0x5340e3443f80b2 0x110e02f842e8883 0x111606780d904dd 0x111e08780a707e9)) (q (w 0x81a177c2ef02b1 0x97a224c20902fe 0x1ec17f425f80f6 0xa9e03d82a685ff) (w 0xad2155c07b0555 0x1ec15642b580f6 0x98603d8260855b 0x67216ac07b05a9))) (q (q (w 0x1ec168419d80f6 0xac603d82b085a3 0xf12159c07b0565 0x1ec07343c580f6) (w 0xc5603d831481cf 0x30a001c07b0005 0x1ec15e40c380f6 0x107e03d841e857b)) (q (w 0x1f203dc07b0861 0xb52218c2610592 0xa9c15c444b84c2 0xb1c05042b9807a) (w 0x6bc13740a185a2 0x113615a8176858f 0x113e04e81230795 0x94c14b819104d1)))) (q (q (q (w 0x7bc0f582f488a3 0x3b402f80fe88a7 0x115e08a83c488ab 0x2e222cc1f10765) (w 0xbb40ac445b8112 0xa141da42f585ea 0x117e12283c488bb 0x58a230c0990885)) (q (w 0xad41774463829a 0x1196142829285df 0x10a2233c24104d5 0xa0a234c1010502) (w 0xb04168446b8376 0x11b601d80b88583 0x28c237c19d061d 0x11ce12883c488e3))) (q (q (w 0xb2621982610591 0x10d610680890869 0xa9414ec1310539 0x13c025841e88eb) (w 0xf360f883cc883f 0xd4a23bc1db0409 0x11321a9c3710236 0x96414b43718096)) (q (w 0xcc1ee447983e6 0x11f60ed820688f7 0x70a23fc0c70895 0x12060a681b903ea) (w 0x26e04d815507f1 0x69c0b481830415 0x121606c819c8907 0x2b61f680ad07c9))))))) (q (q (q (q (q (q (w 0xab21f6c03b02d1 0xa4a04bc2d1012e 0x68a0ebc28703ae 0xa1e103820903b6) (w 0x121e02c805d0569 0x9a21f5c28507d5 0x11a2064c26f0192 0x122602f80230042)) (q (w 0x9a2245c2b30589 0x1236121829302fe 0x882245c48b00f9 0x784189448f84ee) (w 0x124606e826e8627 0xab2249c1eb02ed 0x374110406380c6 0x334138449581aa))) (q (q (w 0xad40aa81c6892f 0x65c1f841c7890e 0x126616d8126832f 0xa0a24dc2690759) (w 0x119224ec23f047a 0x20c097449f8472 0x9b2097c08901da 0x9b607080b701b2)) (q (w 0xb420bdc2d302f5 0x292250c0e301c2 0x5240a681770596 0x9ee13d8292814b) (w 0x1a251c12d053d 0xd4c005400786a6 0x3e1a9800e8017 0x9a412480e104e1)))) (q (q (q (w 0x1296003820e86a7 0x129e06c80d507f9 0x1296007800b0949 0x85a254c29104d5) (w 0xac03a42178482 0xb1410684328057 0x12b6128826e8957 0x9aa257c0d500f9)) (q (w 0x5fc0b144b184aa 0x29c11083a682ff 0x12ce11e823b0122 0x1c225ac0ed0939) (w 0xab422944b780be 0x12c618684b08973 0x10c222fc24308bd 0xbc03944bb888a))) (q (q (w 0x8b6125822c897b 0x30a25fc0210445 0x130e08084c181aa 0x13020dac1b50415) (w 0x46406144c18232 0x5540a9844c898b 0x132604f844a898f 0x23a116c1470459)) (q (w 0xc424342c18582 0x13360d881668997 0x84a097c087025d 0x24411644cf8112) (w 0x13460168074845b 0x117a239c24f08e5 0x8ec239445f8472 0xf2604e83c888e7))))) (q (q (q (q (w 0x10f2052c14f0149 0xe403b44d38076 0x9ae066826a89ab 0x3da124c46f0491) (w 0xec03b446f810e 0x136607780f689af 0x10c203fc07f0411 0x127415944db8376)) (q (w 0x1f421882c50376 0x5424480cb0222 0x1154080843d01aa 0x1f602f80ed01b6) (w 0x10bc0e2812309b5 0x7221dbc05f076e 0xb8c09f44db8052 0x137e0be816489bb))) (q (q (w 0x106a268c05d09a1 0x136c1db441b80ba 0x7121dbc05f085e 0x10be0fa81c58372) (w 0x112410481dd0801 0x48c04983ca83bb 0x10460ce84108803 0x136e07680990201)) (q (w 0x39a270c27d0385 0xe426640e7819e 0xbc609b82f0899b 0x14a100c1310401) (w 0x3641e24045808a 0x69c0f1820a80a7 0x138e019848683c7 0x972272c403075d)))) (q (q (q (w 0x422273c29701ba 0x18403144e98256 0x8ec1ea83a680c3 0x8e411d849a80c7) (w 0xb3c06c84228937 0x18e03183d507f6 0x59c0b18017027d 0x13c02582b487f7)) (q (w 0xabe0a682ae8847 0xfca275c48705d1 0xd407443f38122 0x6ee0dd843e81d3) (w 0xb260a683590591 0x8e4109808906dd 0x111c1af83a1047a 0x84e1d3837f075e))) (q (q (w 0x126a21fc4cf0741 0xdfa223c3ad035e 0x4ca24dc39300d6 0xf94044835f0966) (w 0xe841b7837f0472 0x4ce1d782130936 0xdbc044810f06bd 0x4cc1d0823907ca)) (q (w 0x882099c21306fe 0xd12109c23d0476 0xa54272806b03d2 0x126e1bf83930266) (w 0x87e11e823b043d 0xa6408f84b30219 0x12ce035823b047e 0x13942028203093d)))))) (q (q (q (q (q (w 0x12cc1af8413052a 0x7a4035849b0712 0xe6c19a829509ca 0x4ce1bf81330726) (w 0x25a1afc04f0559 0x64427040978126 0xaf4080437f8842 0x3b4025804f012e)) (q (w 0x1d420b81668827 0xf7c06780b8882f 0x1c21efc0890076 0x5da210c0750026) (w 0x8c111449b83b6 0x9e01380750042 0x5fa239c47304d1 0x6541e2417f8306))) (q (q (w 0x27c0a88224893f 0x133e090828c8967 0x34107811b0679 0x1062002c009000a) (w 0x92c182400983b6 0x904170400d84d2 0x47425883c4860b 0x45e0f381df022e)) (q (w 0x4760dc81d70385 0x77e0d781eb0409 0xa142328451022d 0x12c15541178482) (w 0xd401782c883cf 0xb260f0820a8557 0x7bc0e4433d834e 0xd7e025835e8833)))) (q (q (q (w 0x81a258c03b082d 0x105a270c1e903b2 0x46c1ab41b18362 0x11c2272c375082f) (w 0x83411183bb01b2 0xaa601782a888e3 0x402249c493040d 0x45404b44c18982)) (q (w 0x36c08c804b009e 0x3fa04bc0ed0202 0x5f409f44ed8986 0x84613b821089df) (w 0x17c221822f0391 0x13c60ff840c845f 0x83a071c0e304e1 0x1ac0e8406580ca))) (q (q (w 0xd401782ac841f 0x6240b5813489e7 0xb142574135837e 0xdd20b5c10101fe) (w 0x7f42524189881a 0x139c14d42c583f2 0x5a4011815a8537 0x19c085415b82c6)) (q (w 0x42e270836880cf 0xc6a032c06900c9 0x504034c3650816 0xc9c1b481bf026e) (w 0x1a2085c10b058a 0x4dc0e680650286 0x196085832706d2 0x3fc08180f100a5))))) (q (q (q (q (w 0x81c0f6807b07fa 0x1ac1b0820703e6 0x119402a80cd048e 0x6fc0ec81cd06d6) (w 0x42c1b7836900ca 0x196216820680a7 0x194034c1e50681 0x154038406586d2)) (q (w 0x14c023832700ca 0x19602a81cc80a7 0x6c2078c23103b9 0xd94193831b0072) (w 0xe6029836903a6 0xe40f484150635 0x14c0e9836506d2 0x14e03483688073))) (q (q (w 0x83402880270895 0x40e02781e6804f 0x1fa085c18f06fd 0x5406d407f83e2) (w 0x18a09bc3dd009e 0x5c09e40638432 0x1b603680a88287 0x86011802107b1)) (q (w 0x1da011c1610415 0xa3c1dd40a9809a 0x994151416187f2 0x60421c416384ee) (w 0xfc20bfc17f08ca 0x8020c7c3b301ba 0x1ac27441b1854a 0x77611d8410839b)))) (q (q (q (w 0x13620f3c1490831 0xec15542018096 0x12740bd828284cb 0x9de14283e282f7) (w 0x3fe089811101fd 0xfc2089c195032d 0x8920c9c1930322 0x5920cac0d501ba)) (q (w 0xf020cbc16709de 0x7ec14f421d843a 0x8600f802083f7 0x89603884e300ed) (w 0x7ac0bb81a30591 0x11f20d1c28703de 0x7c40c7428383e2 0xdcc01c8188850f))) (q (q (w 0xe41ba81ff056e 0x1214187418980a6 0xeec1fc80cd01fe 0xd841f1829302c2) (w 0x4c4035816306d6 0xd1402a805306de 0xdd40e981cb028e 0xd9409d836d0072)) (q (w 0x81c10581910312 0xe41ba805303fe 0x13cc26f8166819b 0x28c184830b059e) (w 0x128412b84668147 0x4f417182e50562 0x21404582890422 0x5c412082f907c6)))))))) (q (q (q (q (q (q (q (w 0x1dc03c8002810b 0x50a001c08b0162 0xc54020822505d2 0x14c042404189a2) (w 0xc232405386de 0x5dc0bc827106a6 0xc1c08e82b5061e 0x1344045824106de)) (q (w 0xb3c0bc82708007 0x6ec03a81d70162 0x56417782eb00b2 0x9041b784d10006) (w 0xda2001c08b00a6 0x75c17a4079819a 0x61c02083070376 0x134400182f9042e))) (q (q (w 0x57c120836f00a6 0xda2001c07906ce 0xb641b784870346 0x135c01d80750482) (w 0xd9a001c00306ca 0xc9c001804180f2 0x90405684668007 0x1e60be82c880a7)) (q (w 0x5341ac811d0899 0xdbc09c80410136 0xf9404583ff064e 0xc029824f0482) (w 0x9040048324810b 0x2141b4836f00f2 0xf94029808b049e 0xe001824107fe)))) (q (q (q (w 0x92c13183d506d9 0x14e0a484088013 0xa8a03cc41b0569 0xa4a042c1d1044e) (w 0x22e0f082050302 0x7c41ba82a50945 0x81c0f480cd06ce 0xd040f281b506e6)) (q (w 0x38a056c3690636 0x7ec25240b1848a 0x6c4152835b018a 0x118419340e38262) (w 0xc0c12582a103d2 0xd8409880e306da 0xa940668367015a 0x11d2071c00306e6))) (q (q (w 0xdcc07183650012 0x3341b3836b0006 0x261ba835d06d2 0xf3423081130779) (w 0xc9c21d828703e2 0x7c4045836f0006 0x2b41b0803906ce 0xd9c141836b050a)) (q (w 0xda4004835d0072 0xdb411a822e8007 0x7240a4815306ca 0xd840f7832700be) (w 0x261b48003015a 0xad401e8023060d 0x1d401084210576 0x1241a0402380be))))) (q (q (q (q (w 0x5dc0d382b90073 0xc055836f0046 0x108403883e90012 0xc9c02f80750042) (w 0xe056836106d2 0x6b40bb80390569 0x1c421080210006 0x241b783e900ea)) (q (w 0xd841b4832700be 0x1a41b4820b015a 0x12f2001c04106d2 0x60c1e7400980b6) (w 0x2d2011c3c50043 0x16c09780db00de 0xf2c26d812100ae 0x46c1aa40398132))) (q (q (w 0x2741e480de807b 0x10609180d704b6 0x37a024c1370579 0x17c260405b81fa) (w 0x25a034c45501da 0xbc40df40978112 0x1322056c1d90522 0x3b41dc810101aa)) (q (w 0x37e01e8002819b 0xc8a071c0ef08d5 0xb6c09240fd8236 0x6dc179814481ff) (w 0xacc07f411d8302 0x4be027837081ff 0x1e6027804b00f1 0xbe417080470159)))) (q (q (q (w 0x1e411240478112 0x11240ed81a102ee 0x71203cc2070412 0x53c0b340ad83d6) (w 0x4f608c84568273 0xee20a1c25308bd 0x104c2694145857a 0x17c080809305a2)) (q (w 0xb3426e409381da 0x24e08c80928293 0xfea0b1c41305a1 0x12420b8c2410486) (w 0x13c03941818786 0x98c14e4187806a 0x64614480e28313 0x68612a830d04dd))) (q (q (w 0x8601081a902d1 0x11ba0b4c11b0691 0x1ec1fe41a7809e 0x36406e83ca80f7) (w 0x6a6070826f01bb 0xd0a0d6c1690005 0x38425641b58236 0xf3410e83b6837f)) (q (w 0x13c0f8805f0886 0x8241898452838b 0x54c13a81c28393 0xa620ebc1ef049e) (w 0x46c19f41d981ba 0x111424741e58006 0x123a102c24d0342 0xee2108c30d019e)))))) (q (q (q (q (q (w 0x76210ec3cb004a 0x7dc0cc41d98246 0xb520c9c19304b2 0xaf40784199822a) (w 0x1dc03881e3006a 0x626152818881e3 0x8ac0a3809108d1 0xa32048c05f0452)) (q (w 0x66c0ee41e38222 0x7de121842483bb 0xef2112c23b0491 0x34c10842278476) (w 0x50e12a814281a7 0x7920a9c1530325 0x8cc0f240eb81d6 0x84611a81e48327))) (q (q (w 0x792087c10f03c9 0xfc0f240a7814e 0x2ee05d81e4807f 0x79205ec0bd03c9) (w 0x2ac11b40bf817e 0x28e11d80a28157 0x11fa05fc0eb017d 0xf7c22d8115004a)) (q (w 0x39a0f2c03b07c2 0x39e05c80b5018e 0x420e6c10f0399 0x46415940118236) (w 0xa092c12505b6 0x71c18740118022 0x53403181610372 0x5407b406386b2)))) (q (q (q (w 0x42039c04f00e6 0x7600e80bb00ce 0xf12033c10f017d 0x7840f982030342) (w 0x43c1fa40bb850a 0x86c1eb40bf814e 0x58613e805f0852 0xc7a10dc241008d)) (q (w 0x8a6044839d05ee 0x2ca117c11b0695 0x8ce070846701b2 0x6600d801901b5) (w 0xe5a11ac2b30931 0x89413442378436 0xd6427942258162 0xfc424a849e848b))) (q (q (w 0x83412f82990776 0x42c0314249850a 0x99420e80e902ce 0xd3a074c20d029a) (w 0x1c00842578236 0xe22003c00f0016 0x31c24b400b888e 0x4606c80a0801f)) (q (w 0xbf400a801301b5 0xa4423940138032 0x1c200cc1db03c2 0x132c03b40498092) (w 0x29c11540a180e2 0x4c0d784ba8457 0xcf4229842684b3 0xee40c084c484cb))))) (q (q (q (q (w 0x19426d406180c2 0x216042810c80cb 0x30a057c0af01b5 0xb5c1fb40c3801e) (w 0x2ac116410d81ca 0x6cc139840504de 0x7840d540ab81ca 0x2940f5847681cb)) (q (w 0xa9a052c1af088a 0xb8c15880810322 0x2d40708087027e 0xec05283e104e6) (w 0x53c0a681af0162 0x45413682248103 0x14c0a680810486 0x6bc01d83d107da))) (q (q (w 0x46408a801880a7 0x6bc199820b035e 0x27426240198656 0xcdc00c832e8103) (w 0x133418c40198006 0x21e0a3811b0696 0xee41eb83510101 0x1540da811b04ae)) (q (w 0x6414a808703a2 0x20608d83468033 0x1ac08440198032 0x64043c12d021e) (w 0x65426240a58006 0x6d41dc830106a2 0x57c14a80fd0856 0x1540e981cb028e)))) (q (q (q (w 0x2941b180a5068a 0x87412c40558006 0x32052c0f30796 0x4ec19581af05ae) (w 0x30a006c33700aa 0xa8c125826f01a2 0x29408f81af052a 0x86409d800b016b)) (q (w 0x4ec08d834700aa 0x6d4006803d00aa 0x13c40018087045e 0x15615e83d6801b) (w 0x74c0da806504ad 0xc5a00cc00d0032 0x6bc258800d021a 0x6409d8081001a))) (q (q (w 0x2ac18f4065807a 0x1941ce8385065e 0x6600680190276 0x1961e88147041d) (w 0x3419984350661 0x21c0358084810f 0x1941a34087825a 0x3400c80870236)) (q (w 0x19600c8363007a 0xe741cc8435072d 0x212006c065001a 0x1ac0068019025a) (w 0x7fc00184f10032 0x62c0228134801b 0xefc0b7816d007e 0x660a081d302ba))))))) (q (q (q (q (q (q (w 0x133c090824d0149 0x95407082c6807f 0x52c0a8812e808b 0x35c222805a80cb) (w 0x1b400e405b8246 0x464168401d817a 0x21615e806d822a 0x312043c02902cd)) (q (w 0x34c05b4005800a 0x130c0794095812a 0x6141e2405780ae 0x31619d8260817b) (w 0x7d41d9818f01fd 0xa1407f83b481a7 0x108c279813881af 0x114c25b81770096))) (q (q (w 0x38602f81af03ce 0xf1a054c03b0151 0x9c41378171049e 0x7b40f9813c81e7) (w 0xfac22781af03ee 0x1cc05684c68213 0x6ec076805f079a 0x3d417c40ad83e2)) (q (w 0x36606c822281eb 0x402086c1230581 0xaf427982ad010e 0x6bc052812305a2) (w 0x432043c0ed007e 0xfe0528013007e 0x13c0d7800f010d 0xfc07b40878096)))) (q (q (q (w 0xfe0d78087001e 0x65a086c1c500f9 0xaf427981010052 0x2c16882e5055a) (w 0xe8401f402982be 0xe5c07683a3074a 0x1b42458054807f 0xa1408a81d900ab)) (q (w 0x2407b808d0196 0x21c1aa400981da 0x57c0058009009a 0x3441634087807e) (w 0x6bc05280c301ba 0x57c00580870762 0x1561548054810f 0x464142811503b2))) (q (q (w 0xe7c1cd8009009e 0x16a004c03f010e 0xb4a01fc0ed01ba 0xb540f081db08a2) (w 0xa1408a82770482 0x3c198803f00b7 0xcd41978339035e 0x3c2004c009066e)) (q (w 0x5fc0c6403f809a 0x2c01f8354810f 0x57c005810902be 0xaf42418230807f) (w 0x3741e482c6811b 0x3c04284ec814b 0xec40d78013014a 0x57c00580ed007e))))) (q (q (q (q (w 0x133c02482d0807f 0xd7c0768041049a 0x12cc076804105a2 0x9aa052c24d099e) (w 0xe6c12680a5018e 0x2401f839d073e 0xcbc0848338807f 0x2401f8337066a)) (q (w 0x94c0f982968013 0x1164011815a807f 0x1b407f82ed0516 0x9541298285022a) (w 0x3fa011c1af001e 0x78c14283fd0342 0xf40d7800f0046 0x105c0af800b0012))) (q (q (w 0x3240f180d6801f 0xf40d7824d040a 0x3c20b815f0016 0x45c1a540098012) (w 0xe741cf839b072e 0x23421340098012 0x2c009803b07b6 0xc72007c00902be)) (q (w 0x57c007837d0156 0x45407f400f8012 0x2c402280238766 0x7b422b408d835e) (w 0x2c40108113011a 0x2c00780f9050a 0xec0d783d102be 0xf420b8009008a)))) (q (q (q (w 0x117408880fe801f 0x6bc05881bf0072 0x3c0058435074a 0xd52007c00902be) (w 0x3e004800f0152 0x1d402581e5072d 0xe5a010c47b09ae 0x24007803d8452)) (q (w 0x109c0f6813c801f 0xcd4142803f067a 0x241978339008a 0xdda004c00f066e) (w 0x57c005800d016a 0x382007c42703d2 0xadc0ed8427067a 0x57c005800f036a))) (q (q (w 0x2fc1a7400f8012 0x3e007811b0012 0x1a41c080bf0011 0x3c1d483ad072a) (w 0x3e004800d052a 0x57c00580570051 0x2c40d4801301da 0x14c1bb4029835e)) (q (w 0xa60af800b0052 0xa407c8053071d 0x75414a821b022a 0x57c0058009001a) (w 0x12c25c4029801e 0x135c19e84d100f2 0x454049404588f6 0x2a4014835480a7)))))) (q (q (q (q (q (w 0x8d40a2400f801e 0xa608a811905a2 0x6bc0b3824504c9 0x46c0b48355029a) (w 0x57c0058009001a 0x40c0b5400b801e 0x3b403e805f0552 0x3c05f8378801f)) (q (w 0x241cc800d071a 0x57c0ea82370016 0x2c1ce8009001a 0x5340cf831e801f) (w 0x3c1ce800d071a 0x182005c00b0012 0xa5405f83290026 0xcd419e84530666))) (q (q (w 0xcb419b81af084e 0x2c1978009001a 0x4e0ed81de801f 0x754007821b0661) (w 0x2c004800d066e 0x31c0cc400f82be 0xb4c079814900a2 0x118c0728167002e)) (q (w 0x4c00781d7029a 0xcd4197832d035e 0x24006800b066e 0x4640ca80fe8013) (w 0x65a005c11508ba 0xff2007c06f09d6 0x4e07f83b303ba 0x6541fe4017822a)))) (q (q (q (w 0x5fc08c825f078a 0x4540a681530902 0x15e053810680a3 0x1861d5800d0721) (w 0x3ac087801d00cd 0x24200ec0a70326 0x10fa033c2630326 0x1ea034c239047a)) (q (w 0x101c14d825d03da 0x122037c285067a 0xaa4184830b0206 0xa140ec811900de) (w 0x1e608d835080df 0x4dc02a407b80de 0xa140ec8119022a 0x24133807b0736))) (q (q (w 0xc2c118829a80ab 0x15602a81b480f7 0x46c1a7801d0691 0x12c200ec00900aa) (w 0xb7c20181e90406 0x5a037c06f0726 0x4cc1bd811907be 0x74004826700de)) (q (w 0x1bc1cd802080df 0x2da010c01d0076 0x1be142830d094e 0x1bc00bc119002d) (w 0x3e4046c2670076 0x8407c81330012 0x15c1cc401d803a 0x86095810f050e))))) (q (q (q (q (w 0x15e11d843b0735 0x3e41338021002d 0x154004801d00ae 0x15c029808c8043) (w 0x76004801d0042 0x860d6800d082d 0x8ac0da4053803a 0x95c0c9826300ce)) (q (w 0x7427280530012 0xe9c022839880ab 0xebc022839e80cf 0x7402980670312) (w 0x107a00ec00900aa 0x104168804901da 0x10608a811901da 0x1c402584230379))) (q (q (w 0xff4259822101f6 0x5d411d823d096a 0x46c18c40458082 0x544043404989aa) (w 0xb5407f82610766 0x6540f6806480a7 0xcf412d83fd07e2 0x45408c805280ab)) (q (w 0x12c027813300aa 0x14e00e80450092 0x14c1c681cd06f1 0x116010801d008a) (w 0xb9c1308151032d 0x53410f805080a7 0xb9c017819680a3 0xbe15f82c3054e)))) (q (q (q (w 0x88c22080250021 0x3dc13f828107a6 0x960a6821f011e 0x36c0c380cb0199) (w 0x53410f835900be 0x441114055822a 0x3dc08c827f07a6 0x401a81650036)) (q (w 0x608a814d043e 0x401781190049 0x53408a805501d2 0x6028826706b2) (w 0x6540dc83ef0145 0x584214812907ce 0xd640a6805f08aa 0x66c06c80a28023))) (q (q (w 0x11041f3827d0372 0x6e1ac814d0252 0x17400781030955 0x402780110036) (w 0x1140a6826700a2 0xe2000c01d0012 0x11b2008c0990426 0x14a012c083018e)) (q (w 0xec17f82d507c2 0x25408a804b009e 0x9400881330076 0x6b400683568023) (w 0x740248011009a 0x18c00740118002 0x14400d84d7009e 0xabc202810b02fa))))))))) (q (q (q (q (q (q (w 0x740008011029a 0x607e800904ce 0xa1418684a70165 0x1c400f80768013) (w 0x7e400c8006801f 0x46108813b03fa 0x17c1eb80af0879 0xd3c00883488033)) (q (w 0x6e00080810236 0xa2c0a180bb08c9 0x49200ec3fd0766 0x7c41d9801f822a) (w 0x15c0868287004b 0x341c5401b8036 0x440d6400d8706 0x6c000800d00c2))) (q (q (w 0x10c42448074801b 0x13c02583d701aa 0x4603e845500be 0x441ab80bf0369) (w 0x6c00682570236 0x46c1a88040801b 0xfcc0e740118042 0x4ac087820d020a)) (q (w 0x6d41a6806b03a6 0x204008811b0692 0x7a008c001001a 0x7c41d9808b015a) (w 0x6e1428057050e 0x38c09382ad05b9 0x1154014823f0182 0x27c076807302c2)))) (q (q (q (w 0x6c02f83d7013a 0x81c06784a8803f 0x10cc12881c10442 0x3dc08c827f033a) (w 0x3c1658487002a 0x4540d1807100ee 0xa60f0849a801f 0x34008801f001d)) (q (w 0x55413e84be801f 0x121c21181c700ea 0x3c025804f0346 0x822007c00d0022) (w 0x10ca017c1ef0216 0x82407b81c104fe 0x121c17d81b7002a 0xa416682cb0142))) (q (q (w 0x17403b81e103b6 0x3da01ac02f00e2 0xc400a811d04f6 0xae41898176802b) (w 0x7042388015090e 0xd4103820b03d6 0x1dc08a801b005e 0x7c038805900ba)) (q (w 0x121c01540158232 0x124a00fc04f0846 0x7e189801f0052 0x121c13e84bf00e9) (w 0xa42638423038e 0x12c02781e103b6 0x5e41904029805e 0x81c10581eb0622))))) (q (q (q (q (w 0x54017801f0052 0x340088001001e 0x36117811b06a2 0x10bc0e1805d02b1) (w 0x3e0b981f50372 0x1b4019802d0559 0x224004820101ce 0x45409984370642)) (q (w 0x10c005817a8023 0xab4038815701de 0x12340f6823105da 0x954019802d07e2) (w 0x4cc00e80ff00de 0xfc18281150232 0x2e008822f050a 0x45416a80c50025))) (q (q (w 0xe3c04480090232 0x2401140118266 0x1ac1a2834d03d2 0xa2c20782d2802b) (w 0x45407f82d5048e 0x541bd8009008e 0x46400ac1d3050a 0x13c0998011045e)) (q (w 0x46005804b009a 0x7608c823300b5 0x8e099838d071e 0x4640118015045d) (w 0x4cc005804d0022 0x69c04280968017 0x4540b1401181da 0x10040088321086e)))) (q (q (q (w 0x5603480118232 0xa2c05e400b8016 0x3fc23c821507ca 0x2408c81150026) (w 0x2a011c2850112 0xe1a005c00d0002 0xe1a011c3890046 0xe241c28023003a)) (q (w 0x400583890022 0x924009400b801a 0x46400482e1048e 0x6c00b401d822a) (w 0x34c00e8397050e 0x15c00c8119022a 0xb4404d82ac802f 0x2408c81150026))) (q (q (w 0x12c0278057072e 0x89c176800e8013 0x6c03f808b00f6 0xa14143843b03e2) (w 0x3c00a8008801f 0xf2004c057002e 0x92004c00904ce 0x15c00482870022)) (q (w 0x2600680010016 0x3d4027818304f1 0x904182821700da 0x82005c0890466) (w 0x46c1a6400f8012 0x2e4013834e8023 0x1c01b800507ba 0x4c415281fb0632)))))) (q (q (w 0x105c08c80890362 0x22408d8201022a 0x1606f8009001a 0x134415681a50391) (w 0x10dc1ee804b003e 0x141cb8321006e 0x20403c800f001a 0x2c00840058002)) (w 0x1a400680050002 0x180fd001a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2508842 : (runProg 5 (evenMask 217) (s2508842,get4 s2508842 0) p2508842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u79 Z2428 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2928 57),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3756,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1908 37),Z4061,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z957,(R Z3261 u125 125),Z957,Z957⟩,⟨Z1566,(R (R Z3910 u72 72) u114 114),Z1566,Z1566⟩,⟨Z2016,(R Z4142 u114 114),Z2016,Z2016⟩⟩,⟨⟨(R u1 Z408 1),(R u62 Z2764 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1057 21),Z3491,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u106 Z1749 106),(R (R Z3944 u78 78) u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2188⟩,⟨⟨Z528,Z2832,Z528,Z528⟩,⟨Z1189,Z3613,Z1189,Z1189⟩,⟨Z1825,(R Z4034 u90 90),Z1825,Z1825⟩,(R u62 Z2343 62)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,(R u62 (R u57 Z3112 57) 62),Z898,Z898⟩,⟨(R (R Z1390 u89 89) u123 123),Z3820,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u101 Z1932 101),Z4108,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2641 u113 113) u123 123),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,Z3318,Z982,Z982⟩,⟨(R u96 Z1583 96),(R Z3924 u76 76),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2023,Z4150,Z2023,Z2023⟩⟩,⟨⟨Z460,Z2776,Z460,Z460⟩,⟨(R u21 Z1080 21),Z3505,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1770,(R Z3951 u78 78),Z1770,Z1770⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1223 96),Z3641,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z4041 u90 90) u112 112),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,Z2382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,(R u62 (R u30 Z3178 30) 62),Z936,Z936⟩,⟨(R u30 (R u21 Z1449 21) 30),Z3854,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u37 Z1960 37),Z4126,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z152,Z2679,Z152,Z152⟩,⟨Z1001,Z3323,Z1001,Z1001⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z3932 u76 76) u114 114),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2029,Z4164,Z2029,Z2029⟩⟩,⟨⟨(R Z484 u42 42),Z2813,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u21 Z1131 21),Z3521,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1775,(R Z3955 u78 78),Z1775,Z1775⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1248 57),Z3661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u37 Z1873 37),(R Z4045 u90 90),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z945,(R (R (R Z3233 u59 59) u64 64) u191 191),Z945,Z945⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z3896 u72 72) u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u37 Z1971 37),(R Z4134 u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨Z159,(R u37 (R u21 Z2710 21) 37),Z159,Z159⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z3351,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1724,(R Z3939 u76 76),Z1724,Z1724⟩,(R u57 Z2076 57)⟩,⟨⟨Z516,Z2823,Z516,Z516⟩,⟨(R u21 Z1142 21),Z3545,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R Z1788 u33 33),(R Z3983 u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2329⟩,⟨⟨(R u30 Z690 30),(R u57 Z2924 57),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1341,Z3670,Z1341,Z1341⟩,⟨(R u101 Z1892 101),(R Z4056 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u79 Z2421 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z2437,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z894,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z894,Z894⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3765,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1910 37),Z4104,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,(R (R Z3263 u123 123) u125 125),Z959,Z959⟩,⟨Z1571,(R (R Z3918 u76 76) u78 78),Z1571,Z1571⟩,⟨Z2019,(R Z4144 u114 114),Z2019,Z2019⟩⟩,⟨⟨(R u1 Z421 1),(R u62 Z2767 62),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3495,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u106 Z1753 106),(R Z3945 u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z532,Z2837,Z532,Z532⟩,⟨Z1195,Z3632,Z1195,Z1195⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z4037 u90 90),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,Z2344⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R u57 Z3117 57),Z899,Z899⟩,⟨(R (R Z1391 u89 89) u123 123),Z3821,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u101 Z1933 101),Z4113,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z146,(R (R Z2642 u113 113) u123 123),Z146,Z146⟩,⟨Z989,Z3319,Z989,Z989⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z3928 u76 76),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2025,Z4153,Z2025,Z2025⟩⟩,⟨⟨Z462,Z2806,Z462,Z462⟩,⟨(R u30 (R u21 Z1081 21) 30),Z3506,(R u30 (R u21 Z1081 21) 30),(R u30 (R u21 Z1081 21) 30)⟩,⟨Z1771,(R (R Z3952 u78 78) u112 112),Z1771,Z1771⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1226 96),Z3644,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1857,(R (R Z4042 u90 90) u114 114),Z1857,Z1857⟩,Z2383⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z941,Z941⟩,⟨(R u30 (R u21 Z1452 21) 30),Z3866,(R u30 (R u21 Z1452 21) 30),(R u30 (R u21 Z1452 21) 30)⟩,⟨(R u37 Z1961 37),Z4127,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z155,Z2680,Z155,Z155⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z3325,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u79 Z1598 79),(R Z3933 u76 76),(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2030⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z2814,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u21 Z1133 21),Z3522,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1782,(R Z3956 u78 78),Z1782,Z1782⟩,(R u106 Z2251 106)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2907,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1251 57),Z3663,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u37 Z1879 37),(R Z4046 u90 90),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z946,(R (R (R Z3234 u59 59) u64 64) u191 191),Z946,Z946⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z3901 u72 72) u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u37 Z1972 37),(R Z4135 u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z161,(R u37 (R u21 Z2716 21) 37),Z161,Z161⟩,⟨Z1029,Z3359,Z1029,Z1029⟩,⟨Z1728,(R Z3941 u78 78),Z1728,Z1728⟩,(R u57 Z2080 57)⟩,⟨⟨Z520,Z2824,Z520,Z520⟩,⟨(R u21 Z1143 21),Z3608,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1791 u33 33),(R Z3984 u90 90),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u62 Z2332 62)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2925 57),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1358,Z3689,Z1358,Z1358⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4057 u114 114),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u79 Z2424 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,(R u62 (R u57 Z3106 57) 62),Z896,Z896⟩,⟨(R Z1388 u89 89),Z3773,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u37 Z1911 37),(R Z4105 u112 112),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,(R u96 Z3299 96),Z962,Z962⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z3920 u76 76),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2020,(R Z4147 u114 114),Z2020,Z2020⟩⟩,⟨⟨(R u65 Z434 65),(R u62 Z2768 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3500,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1761 u114 114),(R Z3948 u78 78),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u79 Z551 79),Z2840,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1201,Z3635,Z1201,Z1201⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z4038 u90 90),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩,(R u62 Z2345 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2490 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,(R u57 Z3118 57),Z903,Z903⟩,⟨(R (R Z1393 u89 89) u123 123),Z3823,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u101 Z1934 101),(R Z4124 u112 112),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z149,(R Z2643 u113 113),Z149,Z149⟩,⟨Z990,Z3321,Z990,Z990⟩,⟨(R u96 Z1586 96),(R Z3930 u76 76),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2026,Z4154,Z2026,Z2026⟩⟩,⟨⟨Z471,Z2811,Z471,Z471⟩,⟨(R u30 (R u21 Z1085 21) 30),Z3517,(R u30 (R u21 Z1085 21) 30),(R u30 (R u21 Z1085 21) 30)⟩,⟨Z1773,(R (R Z3953 u78 78) u114 114),Z1773,Z1773⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z558,(R (R Z2882 u52 52) u184 184),Z558,Z558⟩,⟨(R u57 Z1239 57),Z3645,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1865,(R Z4043 u90 90),Z1865,Z1865⟩,Z2385⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z3211,Z943,Z943⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3868,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u37 Z1969 37),Z4129,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z156,Z2683,Z156,Z156⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z3327,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3934 u76 76),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2031⟩,⟨⟨Z512,Z2815,Z512,Z512⟩,⟨(R u21 Z1140 21),Z3524,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1785,(R Z3957 u78 78),Z1785,Z1785⟩,(R (R (R Z2274 u76 76) u112 112) u124 124)⟩,⟨⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2910,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u30 Z1305 30),Z3665,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u37 Z1885 37),(R Z4049 u90 90),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z3259 u123 123) u125 125),Z954,Z954⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z3902 u72 72),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u37 Z1974 37),(R Z4137 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z164,(R u37 (R u21 Z2719 21) 37),Z164,Z164⟩,⟨Z1037,Z3417,Z1037,Z1037⟩,⟨(R (R Z1734 u33 33) u42 42),(R Z3942 u78 78),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R (R Z2086 u33 33) u42 42)⟩,⟨⟨Z521,Z2829,Z521,Z521⟩,⟨(R u21 Z1144 21),Z3609,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1799,(R Z4017 u90 90),Z1799,Z1799⟩,Z2333⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2926 57),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3694,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1906 37),Z4058,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u79 Z2426 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R u62 (R u57 Z3111 57) 62),Z897,Z897⟩,⟨(R (R Z1389 u89 89) u123 123),Z3816,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u37 Z1913 37),(R Z4106 u114 114),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u1 Z103 1),Z2639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z971,Z3317,Z971,Z971⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z3923 u76 76) u90 90),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2022,Z4148,Z2022,Z2022⟩⟩,⟨⟨Z459,(R u62 Z2770 62),Z459,Z459⟩,⟨(R u30 (R u21 Z1078 21) 30),Z3501,(R u30 (R u21 Z1078 21) 30),(R u30 (R u21 Z1078 21) 30)⟩,⟨Z1765,(R Z3949 u78 78),Z1765,Z1765⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z554,Z2859,Z554,Z554⟩,⟨(R Z1206 u32 32),Z3639,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z4040 u90 90),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,(R u62 Z2349 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2511 u33 33),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,(R u62 (R u30 Z3167 30) 62),Z906,Z906⟩,⟨(R u96 Z1425 96),Z3825,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u37 Z1959 37),(R Z4125 u114 114),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z150,(R (R Z2644 u113 113) u123 123),Z150,Z150⟩,⟨Z992,Z3322,Z992,Z992⟩,⟨(R u96 Z1588 96),(R (R Z3931 u76 76) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2028,Z4160,Z2028,Z2028⟩⟩,⟨⟨Z473,Z2812,Z473,Z473⟩,⟨(R u21 Z1130 21),Z3519,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1774,(R Z3954 u78 78),Z1774,Z1774⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z567,(R (R (R Z2884 u52 52) u64 64) u184 184),Z567,Z567⟩,⟨(R u57 Z1245 57),Z3651,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1868,(R Z4044 u90 90),Z1868,Z1868⟩,Z2387⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z944,(R (R (R Z3232 u59 59) u64 64) u191 191),Z944,Z944⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z3895 u72 72) u76 76),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u37 Z1970 37),(R (R Z4133 u112 112) u114 114),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z158,(R (R Z2699 u114 114) u124 124),Z158,Z158⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z3328,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1712,(R Z3936 u76 76),Z1712,Z1712⟩,Z2034⟩,⟨⟨Z515,Z2816,Z515,Z515⟩,⟨(R u21 Z1141 21),Z3525,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R Z1787 u33 33),(R Z3960 u78 78),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u37 Z2278 37)⟩,⟨⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u57 Z2923 57),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3668,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R (R Z1888 u5 5) u33 33) 37),Z4055,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 (R (R Z1888 u5 5) u33 33) 37)⟩,Z2399⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z956,(R (R Z3260 u123 123) u125 125),Z956,Z956⟩,⟨Z1553,(R (R Z3909 u72 72) u112 112),Z1553,Z1553⟩,⟨(R Z1983 u167 167),(R Z4140 u112 112),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z183,(R u37 (R u21 Z2720 21) 37),Z183,Z183⟩,⟨Z1040,Z3488,Z1040,Z1040⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z3943 u78 78),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨Z522,Z2830,Z522,Z522⟩,⟨(R Z1154 u151 151),Z3610,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1818,Z4028,Z1818,Z1818⟩,(R u62 Z2339 62)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2927 57),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3706,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1907 37),Z4059,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u79 Z2427 79)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2508842 ok2508842)

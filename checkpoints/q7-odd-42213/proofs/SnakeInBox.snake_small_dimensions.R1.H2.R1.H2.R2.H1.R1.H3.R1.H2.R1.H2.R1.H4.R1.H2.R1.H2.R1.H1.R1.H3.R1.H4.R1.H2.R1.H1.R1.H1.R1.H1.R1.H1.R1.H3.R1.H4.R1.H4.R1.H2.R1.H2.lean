import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (lf 57349) (lf 123709085556881) (lf 3490133) (lf 57349)) (node (lf 117110136348821) (lf 6510338127) (lf 138549069316126) (lf 117110136348821)) (node (lf 4094042157) (lf 1941613) (lf 15772336214) (lf 4094042157)) (node (lf 21475328048) (lf 141304157634784) (lf 21475328048) (lf 21475328048))) (node (node (lf 4764803079) (lf 990910679573102740) (lf 3309923) (lf 4764803079)) (node (lf 18790662164) (lf 1585320401457348688) (lf 11274838056) (lf 18790662164)) (node (lf 3288702993) (lf 7449731119) (lf 15435915366) (lf 3288702993)) (node (lf 127008023109831) (lf 3408153) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 86321394720901) (lf 1810525) (lf 3187075) (lf 86321394720901)) (node (lf 8191210140627843072142) (lf 6778560549) (lf 15772057652) (lf 8191210140627843072142)) (node (lf 1387137825643986964) (lf 2072825) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1925339) (lf 3244337) (lf 1925339) (lf 1925339))) (node (node (lf 3422740499) (lf 123709890977949) (lf 15771762704) (lf 3422740499)) (node (lf 6912532487) (lf 7584145449) (lf 16644595832) (lf 6912532487)) (node (lf 8389107771) (lf 8389615675) (lf 8389107771) (lf 8389107771)) (node (lf 16040714439) (lf 3309885) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 1597573) (lf 1008921229322190992) (lf 3424599) (lf 1597573)) (node (lf 5838659603) (lf 6376087583) (lf 548899) (lf 5838659603)) (node (lf 15906218125) (lf 68726792429645) (lf 125359358771296) (lf 15906218125)) (node (lf 1630403) (lf 3227907) (lf 1630403) (lf 1630403))) (node (node (lf 13356032135) (lf 1540278906820018198) (lf 3285391) (lf 13356032135)) (node (lf 87421711769747) (lf 123709890961617) (lf 15771959336) (lf 87421711769747)) (node (lf 91882494582086001678942224) (lf 1080995317913600174) (lf 138553901154406) (lf 91882494582086001678942224)) (node (lf 4765294601) (lf 3309861) (lf 4765294601) (lf 4765294601))) (node (node (lf 113809185431687) (lf 68725718605853) (lf 3416479) (lf 113809185431687)) (node (lf 123705863938193) (lf 7449927719) (lf 14227767363) (lf 123705863938193)) (node (lf 170427658059798) (lf 2072805) (lf 170427658059798) (lf 170427658059798)) (node (lf 7315497029) (lf 3391797) (lf 7315497029) (lf 7315497029))) (node (node (lf 3556941843) (lf 139103322218701) (lf 123155772080156) (lf 3556941843)) (node (lf 783718705347707014) (lf 991333) (lf 123159530176596) (lf 783718705347707014)) (node (lf 4094009373) (lf 1711436586065690716) (lf 4094009373) (lf 4094009373)) (node (lf 6510223439) (lf 3440961) (lf 6510223439) (lf 6510223439)))) (node (node (node (lf 1597587) (lf 6107619411) (lf 3211615) (lf 1597587)) (node (lf 5838659591) (lf 105784551419033653416149022) (lf 15302156388) (lf 5838659591)) (node (lf 7449468967) (lf 139104396091597) (lf 131956428636256) (lf 7449468967)) (node (lf 5704818693) (lf 3350935) (lf 5704818693) (lf 5704818693))) (node (node (lf 73735) (lf 136903762043093) (lf 3391859) (lf 73735)) (node (lf 1286173) (lf 9445746397716005191840) (lf 12080144436) (lf 1286173)) (node (lf 1080961229026328744) (lf 1153054011731837136) (lf 16644923512) (lf 1080961229026328744)) (node (lf 12175328519692063703106) (lf 3162411) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 927837190414786694) (lf 68725987057741) (lf 3383707) (lf 927837190414786694)) (node (lf 811043) (lf 15973802182) (lf 15301640259) (lf 811043)) (node (lf 2031796) (lf 1876149) (lf 2031796) (lf 2031796)) (node (lf 15906480269) (lf 3359031) (lf 15906480269) (lf 15906480269))) (node (node (lf 3556941829) (lf 139103053717661) (lf 138548935098396) (lf 3556941829)) (node (lf 792726454291169416) (lf 991273) (lf 15772319828) (lf 792726454291169416)) (node (lf 103916399665309) (lf 1153060608667254972) (lf 103916399665309) (lf 103916399665309)) (node (lf 62128917192781) (lf 3162443) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 2483200005) (lf 1531274456545771588) (lf 3440993) (lf 2483200005)) (node (lf 5838659591) (lf 122610245099679) (lf 16644333688) (lf 5838659591)) (node (lf 1450033) (lf 7584211047) (lf 15772450916) (lf 1450033)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279))) (node (node (lf 139273) (lf 6376087579) (lf 3424633) (lf 139273)) (node (lf 8117414157133615890572) (lf 6913040483) (lf 123157382692916) (lf 8117414157133615890572)) (node (lf 417811) (lf 1007699) (lf 138554572243056) (lf 417811)) (node (lf 1695939) (lf 3309867) (lf 1695939) (lf 1695939))) (node (node (lf 7674566190327676371080) (lf 68725718556701) (lf 3539327) (lf 7674566190327676371080)) (node (lf 88255274378863047984037892) (lf 8121016421) (lf 876611) (lf 88255274378863047984037892)) (node (lf 12819325083) (lf 2105593) (lf 12819325083) (lf 12819325083)) (node (lf 7449731143) (lf 3522871) (lf 7449731143) (lf 7449731143))) (node (node (lf 83418980840616371454885892) (lf 1826911) (lf 125354929586206) (lf 83418980840616371454885892)) (node (lf 1925293) (lf 876643) (lf 123159664394326) (lf 1925293)) (node (lf 12819316910) (lf 25636487262) (lf 12819316910) (lf 12819316910)) (node (lf 132506252353743) (lf 3342667) (lf 132506252353743) (lf 132506252353743))))) (node (node (node (node (lf 155655) (lf 132505178579089) (lf 3539285) (lf 155655)) (node (lf 1237015) (lf 53332689936415) (lf 11274616867) (lf 1237015)) (node (lf 7315267629) (lf 68727060930661) (lf 131955757547606) (lf 7315267629)) (node (lf 565315) (lf 141304157569248) (lf 565315) (lf 565315))) (node (node (lf 2617434119) (lf 1761367) (lf 3309929) (lf 2617434119)) (node (lf 153933104447496) (lf 193520556818512) (lf 117659019165736) (lf 153933104447496)) (node (lf 7583703085) (lf 110620845065368920025317422) (lf 15772467302) (lf 7583703085)) (node (lf 127008023044231) (lf 3424537) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 95118293082253) (lf 53332555817045) (lf 3219847) (lf 95118293082253)) (node (lf 88521357631633) (lf 129757741613220) (lf 131953475846196) (lf 88521357631633)) (node (lf 1387141674136010772) (lf 2040037) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1053962173398220994) (lf 3309873) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 10403111059) (lf 121510733455517) (lf 136349106503696) (lf 10403111059)) (node (lf 88859811084653856798556166) (lf 991335) (lf 16912449603) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 1007707) (lf 4094074925) (lf 4094074925)) (node (lf 16040714383) (lf 3350935) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 1335431) (lf 5839167571) (lf 3490135) (lf 1335431)) (node (lf 2080563207) (lf 6376054863) (lf 14227767331) (lf 2080563207)) (node (lf 1433647) (lf 68726792429613) (lf 126458870415456) (lf 1433647)) (node (lf 1613893) (lf 3252619) (lf 1613893) (lf 1613893))) (node (node (lf 7305658333200028598407) (lf 122060287959238) (lf 3309935) (lf 7305658333200028598407)) (node (lf 102815008792731) (lf 141302345375905) (lf 131952670539816) (lf 102815008792731)) (node (lf 97318390276241) (lf 1974385) (lf 16107044971) (lf 97318390276241)) (node (lf 663623) (lf 3211559) (lf 663623) (lf 663623))) (node (node (lf 96217938927759) (lf 53332555767885) (lf 3441021) (lf 96217938927759)) (node (lf 303139) (lf 6912794663) (lf 14228676692) (lf 303139)) (node (lf 20804059158) (lf 2072789) (lf 20804059158) (lf 20804059158)) (node (lf 7315628109) (lf 3424565) (lf 7315628109) (lf 7315628109))) (node (node (lf 5704425491) (lf 123709890863261) (lf 125354795368476) (lf 5704425491)) (node (lf 1384489) (lf 827433) (lf 125358553464916) (lf 1384489)) (node (lf 8389107757) (lf 1711436586065690684) (lf 8389107757) (lf 8389107757)) (node (lf 62128917192783) (lf 3506497) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 873787397950718084) (lf 5839151123) (lf 3318163) (lf 873787397950718084)) (node (lf 712727) (lf 123710025195735) (lf 15436374118) (lf 712727)) (node (lf 11879702695) (lf 139104396091565) (lf 136354475212896) (lf 11879702695)) (node (lf 55531042086981) (lf 3416479) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1140924421) (lf 136904298930391) (lf 3252619) (lf 1140924421)) (node (lf 6936696433977169445004) (lf 9445746397716005126304) (lf 13087703092) (lf 6936696433977169445004)) (node (lf 434227) (lf 1153054011731837104) (lf 16912449643) (lf 434227)) (node (lf 1679555) (lf 3195179) (lf 1679555) (lf 1679555))) (node (node (lf 927837191354310790) (lf 53332555702301) (lf 3408255) (lf 927837191354310790)) (node (lf 1368227) (lf 15973802150) (lf 15302418532) (lf 1368227)) (node (lf 4094124083) (lf 1745077) (lf 4094124083) (lf 4094124083)) (node (lf 6376005711) (lf 3408183) (lf 6376005711) (lf 6376005711))) (node (node (lf 5704425477) (lf 9298167940976811344076) (lf 98966650126366) (lf 5704425477)) (node (lf 483375) (lf 13282196226605658701864) (lf 131955623329876) (lf 483375)) (node (lf 139100906021021) (lf 210014909087838) (lf 139100906021021) (lf 139100906021021)) (node (lf 53331750395921) (lf 3195211) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 4630814725) (lf 1531274456545771540) (lf 3490145) (lf 4630814725)) (node (lf 118208171532435) (lf 1843297) (lf 16912449571) (lf 118208171532435)) (node (lf 3288719401) (lf 7584210991) (lf 131956697071716) (lf 3288719401)) (node (lf 5839118407) (lf 3383707) (lf 5839118407) (lf 5839118407))) (node (node (lf 335881) (lf 14967087323) (lf 3449251) (lf 335881)) (node (lf 1302559) (lf 106993846205060452603936802) (lf 125356405981236) (lf 1302559)) (node (lf 1482805) (lf 1007667) (lf 138555109113976) (lf 1482805)) (node (lf 1794255) (lf 3326251) (lf 1794255) (lf 1794255))) (node (node (lf 7674638256168252850312) (lf 68725718491165) (lf 98965710602256) (lf 7674638256168252850312)) (node (lf 1368103) (lf 843877) (lf 16107044931) (lf 1368103)) (node (lf 1548349) (lf 17249018073) (lf 1548349) (lf 1548349)) (node (lf 7449862223) (lf 3359035) (lf 7449862223) (lf 7449862223))) (node (node (lf 99516339626131) (lf 6510338139) (lf 15771877406) (lf 99516339626131)) (node (lf 1433763) (lf 1007723) (lf 125358687682646) (lf 1433763)) (node (lf 21475328048) (lf 141304224686305) (lf 21475328048) (lf 21475328048)) (node (lf 123709085573265) (lf 3375445) (lf 123709085573265) (lf 123709085573265))))) (node (node (node (node (lf 9518817198302440767492) (lf 132506252353681) (lf 3359063) (lf 9518817198302440767492)) (node (lf 2080563219) (lf 6510338079) (lf 12080021539) (lf 2080563219)) (node (lf 7315234853) (lf 68727060930637) (lf 136353804124246) (lf 7315234853)) (node (lf 680003) (lf 3162371) (lf 680003) (lf 680003))) (node (node (lf 4765048839) (lf 1540282755446358086) (lf 3309933) (lf 4765048839)) (node (lf 18790662152) (lf 193520556802128) (lf 125355600674856) (lf 18790662152)) (node (lf 7583703081) (lf 132507192058063) (lf 131956831289446) (lf 7583703081)) (node (lf 1035941177349128326) (lf 3490073) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 112710479126669) (lf 53332555816989) (lf 3375485) (lf 112710479126669)) (node (lf 123705863954589) (lf 1892455) (lf 136351522422836) (lf 123705863954589)) (node (lf 20804157478) (lf 2040021) (lf 20804157478) (lf 20804157478)) (node (lf 5436448837) (lf 3326257) (lf 5436448837) (lf 5436448837))) (node (node (lf 84672462880915) (lf 139103053766813) (lf 98966515908636) (lf 84672462880915)) (node (lf 127005338443943) (lf 843817) (lf 16913031292) (lf 127005338443943)) (node (lf 4094074909) (lf 1007675) (lf 4094074909) (lf 4094074909)) (node (lf 8781650092566125265038) (lf 3375425) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 1597575) (lf 6107603027) (lf 3539287) (lf 1597575)) (node (lf 253975) (lf 6376054815) (lf 14228414548) (lf 253975)) (node (lf 3288719399) (lf 110016382146554406048989228) (lf 15033262176) (lf 3288719399)) (node (lf 5704884293) (lf 3293443) (lf 5704884293) (lf 5704884293))) (node (node (lf 1122313) (lf 122060287959190) (lf 3342703) (lf 1122313)) (node (lf 120407194837147) (lf 9445746397716005191888) (lf 136350717116456) (lf 120407194837147)) (node (lf 132503030800529) (lf 62129856946225) (lf 16108052592) (lf 132503030800529)) (node (lf 581641) (lf 3227943) (lf 581641) (lf 581641))) (node (node (lf 113810124972175) (lf 68725987057749) (lf 3539325) (lf 113810124972175)) (node (lf 319523) (lf 61029808136231) (lf 14362001475) (lf 319523)) (node (lf 16711590057) (lf 2072757) (lf 16711590057) (lf 16711590057)) (node (lf 14832771277) (lf 3506485) (lf 14832771277) (lf 14832771277))) (node (node (lf 3557007381) (lf 139103322218653) (lf 126454307012636) (lf 3557007381)) (node (lf 11879653543) (lf 991345) (lf 126458065109076) (lf 11879653543)) (node (lf 8389107741) (lf 1711436586065559612) (lf 8389107741) (lf 8389107741)) (node (lf 53331750412305) (lf 3522881) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1409359877) (lf 1744981) (lf 3375457) (lf 1409359877)) (node (lf 5838659603) (lf 123710025162959) (lf 16107462768) (lf 5838659603)) (node (lf 16040452263) (lf 9298226494919463764140) (lf 138553498501216) (lf 16040452263)) (node (lf 55531042021381) (lf 3449251) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 2751537157) (lf 136904298930389) (lf 3375481) (lf 2751537157)) (node (lf 8117414157133615939732) (lf 9445746397715736690848) (lf 116560312827956) (lf 8117414157133615939732)) (node (lf 3959857203) (lf 1085498367919390896) (lf 16913358972) (lf 3959857203)) (node (lf 1794253) (lf 3244331) (lf 1794253) (lf 1794253))) (node (node (lf 1187857) (lf 68725987057693) (lf 3441023) (lf 1187857)) (node (lf 1351717) (lf 130857387475110) (lf 15435874371) (lf 1351717)) (node (lf 8254890043) (lf 2039929) (lf 8254890043) (lf 8254890043)) (node (lf 7449747535) (lf 3424567) (lf 7449747535) (lf 7449747535))) (node (node (lf 5704687637) (lf 9298167940976811344028) (lf 116558836432926) (lf 5704687637)) (node (lf 10994736881380318609442) (lf 893035) (lf 136353669906516) (lf 10994736881380318609442)) (node (lf 103915996946589) (lf 25636585582) (lf 103915996946589) (lf 103915996946589)) (node (lf 7584096337) (lf 3244363) (lf 7584096337) (lf 7584096337)))) (node (node (node (lf 1543577607) (lf 1531270608053633044) (lf 3514795) (lf 1543577607)) (node (lf 118208171532423) (lf 1585320401457348688) (lf 16912769148) (lf 118208171532423)) (node (lf 3288719377) (lf 7449927759) (lf 136354743648356) (lf 3288719377)) (node (lf 6912925767) (lf 3277077) (lf 6912925767) (lf 6912925767))) (node (node (lf 92918464454791) (lf 14832853147) (lf 3506553) (lf 92918464454791)) (node (lf 88521357615255) (lf 1876069) (lf 126455917625396) (lf 88521357615255)) (node (lf 1387141674136125476) (lf 679987) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1925327) (lf 3178801) (lf 1925327) (lf 1925327))) (node (node (lf 7674638256168252833928) (lf 105180088500219139439820828) (lf 9664225296) (lf 7674638256168252833928)) (node (lf 6912548903) (lf 6913040425) (lf 16107724912) (lf 6912548903)) (node (lf 4094124085) (lf 1024123) (lf 4094124085) (lf 4094124085)) (node (lf 14027448519) (lf 3178813) (lf 14027448519) (lf 14027448519))) (node (node (lf 117108525670547) (lf 53332690034719) (lf 131951999451166) (lf 117108525670547)) (node (lf 1925295) (lf 1941739) (lf 126458199326806) (lf 1925295)) (node (lf 2621500) (lf 141303956250849) (lf 2621500) (lf 2621500)) (node (lf 132505178595473) (lf 3391829) (lf 132505178595473) (lf 132505178595473))))) (node (node (node (node (lf 1335429) (lf 1080987069898670284) (lf 3408215) (lf 1335429)) (node (lf 188435) (lf 6376087639) (lf 12080930868) (lf 188435)) (node (lf 15906250925) (lf 68727060930605) (lf 138552827412566) (lf 15906250925)) (node (lf 811075) (lf 3187075) (lf 811075) (lf 811075))) (node (node (lf 13355901063) (lf 1540282755446358038) (lf 3211631) (lf 13355901063)) (node (lf 18790645768) (lf 141302345490641) (lf 126455112319016) (lf 18790645768)) (node (lf 7583703057) (lf 132507192058031) (lf 136354877866086) (lf 7583703057)) (node (lf 581701) (lf 3522841) (lf 581701) (lf 581701))) (node (node (lf 87420906365063) (lf 68725718605909) (lf 3391869) (lf 87420906365063)) (node (lf 123705863954577) (lf 7449927751) (lf 138550545711156) (lf 123705863954577)) (node (lf 20804157462) (lf 2039989) (lf 20804157462) (lf 20804157462)) (node (lf 6241787981) (lf 3375413) (lf 6241787981) (lf 6241787981))) (node (node (lf 1220629) (lf 123709890928797) (lf 116558702215196) (lf 1220629)) (node (lf 127004935774343) (lf 925797) (lf 117661971955796) (lf 127004935774343)) (node (lf 8389107765) (lf 2072701) (lf 8389107765) (lf 8389107765)) (node (lf 1712209) (lf 3408193) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1335443) (lf 5704933395) (lf 3178845) (lf 1335443)) (node (lf 188423) (lf 6375989279) (lf 14362001443) (lf 188423)) (node (lf 7449485359) (lf 139104396091621) (lf 15772418144) (lf 7449485359)) (node (lf 6778691653) (lf 3326211) (lf 6778691653) (lf 6778691653))) (node (node (lf 2751537159) (lf 123709622509781) (lf 3359091) (lf 2751537159)) (node (lf 120409073885339) (lf 8302034753247350751392) (lf 138549740404776) (lf 120409073885339)) (node (lf 797232803100295312) (lf 62129856716849) (lf 16643981419) (lf 797232803100295312)) (node (lf 663561) (lf 3309863) (lf 663561) (lf 663561))) (node (node (lf 783713206245908614) (lf 53332555767837) (lf 3359103) (lf 783713206245908614)) (node (lf 417827) (lf 131407143297191) (lf 15033172035) (lf 417827)) (node (lf 1474728) (lf 1876181) (lf 1474728) (lf 1474728)) (node (lf 15906513101) (lf 3522869) (lf 15906513101) (lf 15906513101))) (node (node (lf 5704491029) (lf 121510330736797) (lf 136349911810076) (lf 5704491029)) (node (lf 11879653541) (lf 925737) (lf 14227955796) (lf 11879653541)) (node (lf 95509714816837451367415836) (lf 1711436585126035516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510223437) (lf 3547567) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 4630585349) (lf 51132995624981) (lf 3408225) (lf 4630585349)) (node (lf 5838725143) (lf 123710025162911) (lf 16643981347) (lf 5838725143)) (node (lf 16040452239) (lf 1957999) (lf 15301697636) (lf 16040452239)) (node (lf 117111747289221) (lf 3514795) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 73733) (lf 6376104027) (lf 3408249) (lf 73733)) (node (lf 8117414157133615939724) (lf 9445746396616225063072) (lf 117659824472116) (lf 8117414157133615939724)) (node (lf 483379) (lf 1153054011731607728) (lf 136355548954736) (lf 483379)) (node (lf 1925325) (lf 3260715) (lf 1925325) (lf 1925325))) (node (node (lf 44533509398537) (lf 68725718556749) (lf 3506559) (lf 44533509398537)) (node (lf 55528894275589) (lf 15503769766) (lf 15436636262) (lf 55528894275589)) (node (lf 11585104750433446281242) (lf 3080313) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6375989319) (lf 3506487) (lf 6375989319) (lf 6375989319))) (node (node (lf 46732801187861) (lf 9298167940976408625308) (lf 123155906297886) (lf 46732801187861)) (node (lf 1433773) (lf 909419) (lf 138552693194836) (lf 1433773)) (node (lf 139100905906333) (lf 25636585566) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510223377) (lf 3293515) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 2617319431) (lf 1531274456545656852) (lf 3539297) (lf 2617319431)) (node (lf 86871553228934) (lf 193520556818524) (lf 98967321215016) (lf 86871553228934)) (node (lf 7583703087) (lf 7449927727) (lf 138553766936676) (lf 7583703087)) (node (lf 5839052807) (lf 3375385) (lf 5839052807) (lf 5839052807))) (node (node (lf 92918464454789) (lf 122060556427418) (lf 3539321) (lf 92918464454789)) (node (lf 8191075032088930599054) (lf 7315693605) (lf 12080472116) (lf 8191075032088930599054)) (node (lf 1387141674136125460) (lf 1666398938913718322) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1794243) (lf 3211569) (lf 1794243) (lf 1794243))) (node (node (lf 1543675923) (lf 123709890978005) (lf 117657408552976) (lf 1543675923)) (node (lf 6912598055) (lf 925799) (lf 16643981379) (lf 6912598055)) (node (lf 4094124061) (lf 8389615707) (lf 4094124061) (lf 4094124061)) (node (lf 14966989007) (lf 3277117) (lf 14966989007) (lf 14966989007))) (node (node (lf 117108525670533) (lf 6510338135) (lf 136350046027806) (lf 117108525670533)) (node (lf 1053944579064430754) (lf 1958123) (lf 14362173526) (lf 1053944579064430754)) (node (lf 2621488) (lf 141304157634800) (lf 2621488) (lf 2621488)) (node (lf 132506252353741) (lf 3424597) (lf 132506252353741) (lf 132506252353741))))))
set_option maxRecDepth 65536 in
private def p2693017 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f61d1843b0831 0xd741bb453f853e 0x150e10582268a83 0x15161b483390431) (w 0x4fa2a3c33906ed 0x10122a4c13300ea 0x11441e8454b88a2 0x51c2a7c39f0a9b)) (q (w 0x154603a81330142 0x105c2a9c449088d 0xbc01a80048aab 0x156604980a08aaf) (w 0xe7a2adc31906e9 0xcec0a3455d8a96 0x11541eb855f86ee 0x10242058395072e))) (q (q (w 0x158e19e82268ac3 0x86a2b2c133028d 0x114422745678416 0xd1c1a6853a8ad3) (w 0x113c22884348ad7 0x11241f3456d86ae 0xfce22183f28adf 0x15c622784510829)) (q (w 0x10bc19f45738546 0x113c1bb442f8736 0xff22bac3e50736 0x10e41ab45778892) (w 0x107420d4439872a 0xf222bcc3eb0837 0xd741b9457b8ade 0x15fe21d83fe8afb)))) (q (q (q (w 0xa922c0c2970459 0x160e1fe8393082e 0xdd22c2c4390831 0x11441f2458786ba) (w 0xe4c21b83568b13 0x5fc21c83e88b17 0xe6c1f2817e8873 0x15341f2458d889e)) (q (w 0x16460bf81450b1f 0x4cc0a0858b0791 0x164e09981408b17 0x16561a38341098d) (w 0xd042cbc34b09e9 0xee420983f68b33 0xeea2cdc0f50362 0x8921ddc0f50722))) (q (q (w 0x15c42a0459d8a8e 0x11241e442a18542 0x126427080128b3f 0xc46188837089c3) (w 0xde22c4c589089d 0x160c10f458d8b1a 0x168620e84008b07 0xd5c10e8577086d)) (q (w 0xdda2d2c20b0b47 0xcec1bb45a786c6 0x16ae19e821c8b53 0x89a1dcc3b901e9) (w 0x163c0be45ad8a8e 0xe4c1f3817c8b5f 0x16ce09f85b18792 0x15ec09f45b58266))))) (q (q (q (q (w 0x16e61ae836c8b6f 0x5122d8c5b10279 0x15bc22345bb8b5e 0x6022dec17d0adf) (w 0x4cc09f45b78b6e 0x1706075814e8b7f 0xc8c0d883f3084d 0x170e21d83d4884f)) (q (w 0x10cc1c445c588aa 0x172600283b50b8f 0x6c400285c707e9 0x172e2aa836c8b8f) (w 0x99411f45cd854a 0x4cc0a24265815a 0x5cc0bb80fe8b9f 0x5de2b8837682e7))) (q (q (w 0x30405f815902f1 0x5661c8838e8183 0x3a20bcc35b0459 0x106c14e438f81a6) (w 0x1074205439188ae 0x15022e8c3d70817 0x894204839508aa 0x155415244098416)) (q (w 0x15e40be455586d2 0x16f41b64579853e 0x4cc0b385b28b7b 0xf442e745d380ea) (w 0x7d415245d58736 0x172e2e5829e8baf 0x41e19b81070661 0xc52092c12502fd)))) (q (q (q (w 0xdaa083c331020e 0x59c0c0856f8ade 0x4cc0b385ba8bb3 0x1776183836a8bb7) (w 0x12d22efc32d06d5 0x178606d814d0bb6 0x53a1d3c399074d 0x17861a383450bc2)) (q (w 0xc0418183330985 0x17960c782188bc7 0x36c1ea8145067a 0x4640bf45e7849a) (w 0x112c1b485e30bd3 0x11922f1c35d07d2 0xffc2f345eb80de 0xb3c1a385e3072a))) (q (q (w 0xd0c25d45e3849a 0x15fc22545e38bc6 0x176e06d85da8aff 0x10041b683390435) (w 0xf341ca83970896 0x176c2f143978796 0xe2400243cb829a 0xffc10d44018716)) (q (w 0x4fc225833d072a 0x13ea2f1c39706da 0x29a2f3c3030686 0x59c2f1453f8a7e) (w 0x12ea2f6c07506ba 0xc5224fc49f05d6 0x17be1998337039e 0x146e25282ef0a35)))))) (q (q (q (q (q (w 0x146c07b81130bdd 0x146e069851901d2 0x12ac0fa83030aa9 0x3a407b81130bde) (w 0xd9c06984a906ba 0x9341b3851b05d6 0xf2c16780290686 0x179c28140f78bc2)) (q (w 0x12ae19d81488797 0xda40f383010669 0x105c225851b854a 0xff41ff8393072a) (w 0x111428d43ff849a 0x3da225c24d082a 0x7241b4451b86b2 0xf942f4844a8393))) (q (q (w 0xf661cc83d88897 0xf3a2aac0750b25 0x172407a43998732 0xcec1cb813e879f) (w 0x164e1da80f4872f 0x3fa1fac3f50361 0x8fa0b8c17502e2 0x5342574175815a)) (q (w 0x1d401d84c70b93 0x29a2f0c0a1014a 0x7d42c145e7805a 0xf2422483a08bd3) (w 0x17be03a81408793 0x17aa2f8c08d0aa1 0xb9c25d45eb80ea 0x113c2d481448be7)))) (q (q (q (w 0x1054227c39b07a2 0xfa40bf45f58546 0x17e6046814a8bef 0x1d42e7854f014d) (w 0x17f62bb83a08bf7 0x1cc01b80a7043a 0x18060a680e88bff 0x180e1e885cf0b29)) (q (w 0xe14002460581b6 0x17841ee808f070e 0x138c24d806f02de 0xe160998139026e) (w 0x29c1c3c03b0b91 0xe1609984c7070a 0xf760c783430a3d 0xd0c28f82eb0b91))) (q (q (w 0x151c13c81788b93 0x1d42a8821d0106 0x11541ee85c9098e 0x36c0a283d5072a) (w 0xe140c885fe82f3 0x5f40808179067a 0xe7c1f283fb02fe 0x11c20bcc6050736)) (q (w 0x904127848102ea 0xa940e18279050a 0xcdc0f381cf0bea 0x10540bf81190666) (w 0x73e29a818907ca 0x5e40e7839b0c05 0x14e40d082cf01b6 0x57408f83ce82f3))))) (q (q (q (q (w 0xc401b808702c6 0x17ec2a885bb0b22 0x12bc0a684c70266 0x126c29980db05de) (w 0x146c1a0817909c6 0x73e127821a82f3 0x10141cd839f0149 0x6641c380930452)) (q (w 0xe160bc85070416 0x24c2ac855d0451 0x131c03a81990416 0xe160bc8507070a) (w 0x10221c3c24f053d 0x17ba1e7c19904fe 0x112a1eac0cb019e 0xa6c1c181450a9a))) (q (q (w 0x174c0a684b68707 0xf760bc8385079e 0xe4c28183e70249 0xcf410d83fd07fe) (w 0xe0a092c24d0676 0x128c089812506ba 0x36c06983dd01d2 0x3dc1e782cf0052)) (q (w 0x5f2074c179070a 0x34c30040f782da 0xe0e22385b8824b 0x5f41f383dd8726) (w 0xc0419a83ca87fb 0x12ac1b443cb83ce 0xf4420c82a50796 0xe7c1d1839b072a)))) (q (q (q (w 0x155c002808f014a 0x3d41da838b0712 0x111c1c1816b02c2 0x13fc24784cd049a) (w 0xe5604780a48707 0xe2c1c48557000a 0x5ac0b080f5076a 0xe4c1d083e702fa)) (q (w 0x44c07284a30706 0x1ac03981250216 0x13fc2e984b701d2 0x36c1e784cd091e) (w 0xe140bc82cf0052 0x44e21d83a281d3 0x4960bf80a107d2 0xa8a074c34101d1))) (q (q (w 0xcf41144179865e 0xcbe03880a6859f 0x13dc1a385db0969 0x3a61a280e90682) (w 0x13ea1c1c0a90169 0x5b41fe438585d6 0x6c41f984108713 0xe4e2e882288717)) (q (w 0xe6e0bf858f0295 0xe8e2b3857f06d9 0x8aa1dac2950455 0x78419443cb8526) (w 0xc7418f859a879f 0xf4613582b6863f 0xfce14982610561 0x10d21ffc30306d5))))))) (q (q (q (q (q (q (w 0x56400244058a96 0xfb61f783ec82b3 0x5fa1f7c20500b9 0x6240d2440987da) (w 0xca617f8328834b 0xf3a18ac2fd0629 0xbd418643cf85fe 0x38e06680e2861b)) (q (w 0xaea191c2f70645 0x32c06c42bb85f2 0x36617b831e8197 0x3d2002c38d0009) (w 0xecc07a431f8762 0x3d61db80f4871b 0x6c20abc3db02ad 0xfdc0d843b187e2))) (q (q (w 0x6c61fc81b08767 0xcfa15dc4210575 0x11440ab433f8862 0xcfe224833e82af) (w 0xc7a1d2c41d0749 0x11041d8431f8882 0xe36221838c8763 0x3d21d6c4330759)) (q (w 0x104c00240f58852 0xece20983b2800b 0x4a1dbc3e30789 0x62400941b98372) (w 0x6ce0d980128313 0x4a0dfc1bf0025 0x132c00943c589a6 0xf8e272801287b7)))) (q (q (q (w 0x4a1f8c4dd0025 0x12cc00943f789ae 0x4600881c28027 0x70a004c0090385) (w 0x34415d400d801a 0x70e24883c481a3 0xf8a15dc48d07b5 0x12541f843c5893a)) (q (w 0xf8e24983f687b7 0x1382009c4870025 0x14c4004800d0022 0x11641ec814687e3) (w 0xfe617484ea87ef 0x10460b3816d08c9 0x150a209c2e90975 0xc5c1ba441d8ac2))) (q (q (w 0x83c10685c68843 0x10c6037821e8853 0x29c219c5fd043d 0x15dc2d5813e8877) (w 0xe5c2f144418b3e 0x110e0438400872f 0x6c2223c27b0b4d 0xa7a0f5c1eb03e2)) (q (w 0xa6413241f184fa 0x2a404d806484cb 0x15c414f406580f6 0x1ee121827b088e) (w 0x21c09cc139028d 0xa6613d829e84fb 0x90c0f844498486 0x1ac04280a083e3))))) (q (q (q (q (w 0x15a42a3821a8897 0xa7c20b84150aee 0x115619e814688a3 0xe7c2bb854d0436) (w 0x11c604680a10742 0xf7e0b780f507bd 0x172122c2450531 0xcec0a242998082)) (q (w 0x110e0478442891b 0xe7a247c08d028d 0x15a42af44938ad2 0x107c20a83d9092b) (w 0xd861b0836c8937 0x127604d809d09c1 0x862255c10f06e9 0x12aa259c1850306))) (q (q (w 0xef2246c10d091a 0xedc0d844cb863e 0x1336086814a876f 0x10a21b0c16106c1) (w 0x12cc10d821f0326 0xf0620083c08967 0xdda269c1e907e9 0x7541b944d786ca)) (q (w 0x5f21b9c2810546 0xbc1ca44dd82c2 0x4400681c2805f 0xd941ba43958012) (w 0xecc212830c89cb 0x10962168322861b 0x147228dc53d0149 0x5f229cc2f105d6)))) (q (q (q (w 0x15d40be454787da 0x157610682188aaf 0x157e08983e902f9 0xf9424ac54d0929) (w 0x5b42de456782fe 0x15bc0be425584aa 0xa0413d83b28adf 0xa0413d83f48ae3)) (q (w 0x93c03784508aeb 0x14e61a3853888a3 0xa922bfc24d053d 0xa8a2c7c24b03e6) (w 0x51a2d3c0a70a7a 0x17da2d5c3e50a9a 0x64c2a245bb8226 0x15162a985770612))) (q (q (w 0x512265c4cb0251 0x3840a445bd81be 0xee42c980050886 0x172609081808b8f) (w 0xe02141c2830545 0x1cc10f43818536 0x59c1b545db832a 0x9dc0da82748bc3)) (q (w 0x9d60fb82a2836b 0xdd213bc33f08a5 0x129a2f1c40b08ae 0x3a416945ef85c6) (w 0x63c21840e985a2 0x5de0bb829e8863 0x17d61ae856d06e9 0xd5a2fbc0930451)))))) (q (q (q (q (q (w 0x1d42d14405880a 0x10d22d1c183030a 0x17fe1ab85fb8a9a 0x10cc0504601828e) (w 0x282301c06f049e 0x5342584605874e 0x1bc127821e8c0f 0x182e13f85608c13)) (q (w 0x11140bd85df06e9 0xcfc21783e708a6 0x61c0c2813302ce 0xc5c07445df86ba) (w 0x183e17484d08c1b 0x27a308c43506ad 0x814159406380c6 0xf7421b409f86f6))) (q (q (w 0x1de03b813e87bb 0xd5a202c4050451 0xd3c26443dd87ba 0x183c1a884b10b46) (w 0x183e0fd82b48b47 0x234309c49b053d 0x160611985808c2b 0x1822247c133091d)) (q (w 0x185e0be83e70aee 0x5f230cc16707f9 0x4cc19f45ab8b56 0x8ac013822c8c37) (w 0x18760b38548804f 0x187e175834309a1 0x60c0c280750439 0x188e01c80a48c43)))) (q (q (q (w 0x1802312c27f0a81 0x39c16b46018676 0x5ac2ee46278346 0x18a604985648bbb) (w 0xd0425885df09c5 0x15cc1bc462b868e 0x188631086068ae7 0x80e101804500b9)) (q (w 0x100c1d38075014d 0x12841a284c90c42 0x187c25086070c3e 0x3c406d81448c0f) (w 0x12c4099855501aa 0xe422e812d029a 0xf641cc8607005a 0xd1426486210806))) (q (q (w 0x18ac26d861f0942 0x136424484ca81e3 0x2ce02080b288bb 0x3c607885a309bd) (w 0x1012244c16702f9 0x8dc0d844058416 0x158c0a344a18396 0x132e2a5854d0126)) (q (w 0x116426cc27f0b59 0x157e2af80a08aab 0x33c06685ff0289 0x120c1a18538819f) (w 0x33c24b4483829a 0xd1424540cf8906 0x122e0fb82a48907 0xf5606783d50909))))) (q (q (q (q (w 0x3341ea85d5078d 0x173a1eac0cf090a 0xf5424145a387b2 0x120e2ff85ce87ab) (w 0x12141ea8497019a 0x61c06840cd819e 0x34617a84a0819f 0x6c20c3c2570a89)) (q (w 0x17ba1eac2430496 0x35c0a0448585e2 0x84c044822881af 0x11741e04089833a) (w 0x5120a0c0cd0252 0x14641ca414582a6 0x95c0e48218833b 0x14a20e4c5530aee))) (q (q (w 0xba4284421385c6 0x7fc13582b28433 0x31e06380be872b 0x166a1e0c60106e9) (w 0x117606682870516 0x71e15181c7053d 0x10a206cc0cd01b1 0x3340ac4429819a)) (q (w 0x1006066840082b3 0xee2002c0cd0009 0x3341dd43b9819a 0x125e06685928777) (w 0xe3218fc0cd063d 0x33407a438d819a 0x128606684b281eb 0xf7a259c0cd0b35)))) (q (q (q (w 0x33422143df819a 0x33606685c68887 0xebe00283af01c5 0x16ca2a2c0050771) (w 0x151c22c459380ea 0x32c00283a88a8f 0xea60ac81b08197 0x9761d8840f04b9)) (q (w 0x4f409f80190195 0x32e08783228033 0xea203bc16500ed 0xbc4254413d831a) (w 0x103e0cc82d48763 0xbfc169802905a1 0x6dc16c819c8053 0x173a0cec1c1037a))) (q (q (w 0xd742ad40dd81ba 0x150414480d8836f 0x6c0a140d986ea 0x52419e85f68037) (w 0xdf410283308293 0xbf417f80e90a1e 0x7041d885308383 0x3f407c812f0262)) (q (w 0x9fc049856681f3 0x4c60e983a8825f 0x24c0e0c4550bed 0x10d42a5843f07b2) (w 0xbfc07682d283a7 0x1d422040ed81f2 0xb0c1a7818b09e2 0x14d2077c2fd01de)))))))) (q (q (q (q (q (q (q (w 0x10dc07781670692 0x3b4291819d06ae 0xb641a8851881df 0x3b429180ef0982) (w 0x5740b183ba81df 0x15242bd817a81f3 0xd1c29a84c102ce 0x13c208cc1190682)) (q (w 0x14c408c819d868a 0xb9429140ef81de 0x3b607784a901da 0x148a077c3bb0859) (w 0xa41c7411985c2 0xd0429a402985a6 0x3f417f802885b3 0xb862d786288053))) (q (q (w 0x53426085d30339 0xa408c419d85b2 0xccc296819d0952 0xa617e82ff01da) (w 0x182c2b183f706f1 0x6208cc27f0126 0x37409f814700be 0x17741ff80e10266)) (q (w 0xf641ae81670b9e 0x114c2a984590732 0xd640144019836e 0x17e2b183f68053) (w 0x37604985410ac2 0x282070c18f0439 0xd9c1c0419d810e 0xb8c29841b78052)))) (q (q (q (w 0x14406042d98052 0x234280847b0c4e 0x20c16c85230126 0x8142308039014a) (w 0xbfc19a82a70556 0x3b417e81bd01fa 0x1d40c7844080a3 0xa5c11782ae8183)) (q (w 0x91c2ae40fd84ce 0x142153c18f037b 0x143c1ab843f074e 0xec401485310a5a) (w 0xccc0148531036e 0x14b407682fd05fe 0xba41a4851880a3 0x14429a80290a62))) (q (q (w 0x3b608883ba80a3 0x5ea0dbc25706d1 0xa92155c16b0246 0x7c0a442af8496) (w 0xeaa0a4c0930042 0x14216cc0e3071a 0xa6014853105da 0x52a028c20b0391)) (q (w 0x7642be41c981b6 0xdaa0ecc28b044a 0x6a405142fd8616 0x6a6105821d0452) (w 0xbf217fc2cd0295 0x66c1d442fd82d6 0xbe4217419b8322 0xd8c0d842f985f6))))) (q (q (q (q (w 0xae023802a8663 0xb0a067c3b3019d 0x67c0cd42c3861e 0x25409c418d831a) (w 0x3fe01480fe812b 0x5c209cc02902e5 0xa408341718052 0x260148008820f)) (q (w 0x42006c0290019 0x2400940118052 0x4400683e28053 0x15dc2f241738012) (w 0x4400680288337 0xc3e0b3836e8053 0xcf60ae81630771 0x8a21acc0750971))) (q (q (w 0x1d42614363833e 0x26604c836286df 0x2d402180ab01fd 0x4f205cc1390172) (w 0x1cc0ac413d8322 0xc6c1ba436380d6 0xdec0fc82b28637 0xe06255817a8567)) (q (w 0x11ba1c7c3cf05a5 0xc9c16943a980de 0xec613083f08757 0x7ee0fd820107e1) (w 0x82c10e85fd0ab1 0x9fc3058542879f 0x102c0d443f78126 0x4dc13b84e48353)))) (q (q (q (w 0x16ec052427786ca 0xffe049841c86cb 0xec220ec28b0279 0xc405143b184d6) (w 0xb5618b82d4885b 0x12ca217c32d0bc1 0xb5222ac257048e 0x49c0bf42d58332)) (q (w 0x11ee06d82d688c3 0x14da09ec1830279 0x14da254c51d05ce 0xe3c16b44c185be) (w 0x13c61a4851c871f 0xb062c582c10b49 0xb02177c2ef0a6d 0x2bc11f42c180ea))) (q (q (w 0x143e2c485a88a03 0x107216ac0db05a9 0x82c11482250122 0x42c2594091831a) (w 0x1de09980768217 0x16ca0c6c11f0679 0x4cc2db42258a1e 0x3f606280fc883b)) (q (w 0x3820c2c1850851 0xe405344298aee 0x14661b3856a8a1f 0x152c13e8091079d) (w 0xa1c2ac839f0a9a 0xd0426f852f07fe 0x896112817c8123 0x152c08981490149)))))) (q (q (q (q (q (w 0x5261f283e90a9a 0x14221e7c2db0975 0x1d404843ff85ce 0x24628c8341098a) (w 0xbc617882e90949 0x24420982c10121 0x10fc1ec86288583 0x24416084bb06ae)) (q (w 0x35416140918692 0xb0617184bc81ab 0x1242048c34d0121 0xbb426142c385d2) (w 0x146629e80a08923 0x6360be818d02fd 0xe7c1d3854b0aa9 0x14b62c2829e8a47))) (q (q (w 0x14c60af81690771 0xd5c18b840f03a5 0x72404985690782 0x72630880930a9a) (w 0x12d203ec07d0705 0x48c20e4383868a 0x32404f412382c6 0x103e24884c4813f)) (q (w 0x16b2248c09309b1 0x9fc2b2860b0b8a 0x14d61a0815089b3 0x8461438211044d) (w 0x134a05cc0c30171 0x89e0e382a3048a 0x118a122c3bb0849 0x4dc2a243bb8072)))) (q (q (q (w 0x7bc12982a4884b 0x46e08d817e84a7 0x25c2b0805f0b59 0xd4197405f851a) (w 0xa8c0d5859c806b 0x10d42b4854b04fe 0x25e1ab843d0836 0x6ae2b4854b0921)) (q (w 0xef2146c4c10a4d 0x292260c129063e 0x134e049803b0a46 0x15ba1a6c34d0a69) (w 0x10bc1ba452382ce 0xf1c1cc8569089a 0xd74099813f083a 0xe942d081a8827f))) (q (q (w 0x107617484fa8353 0x183a1fcc3f909e9 0x5c10f442f852a 0x107c1d38073014e) (w 0x2822a1c4170aee 0x56400ac0a5002a 0xfa42a6811304fa 0x74250455587ca)) (q (w 0x12862ed80a1014e 0x86c00e80170309 0x7605080a7043e 0x10e41ab85fb0999) (w 0x4dc00f8544830b 0x51c0a58015014a 0xf6413e83a7030a 0x12320c2c357087e))))) (q (q (q (q (w 0x62411545458ada 0x1576306857c8ab3 0x159e048834b09d1 0xa422b6c1cb04b9) (w 0xb7c1f142918716 0x34c195838e85bf 0x1c00782df01f6 0x49c0c040d38016)) (q (w 0x4cc0b385aa81f7 0x51c01884248303 0x170c052801504fa 0x1cc002438b8226) (w 0x454194438f80d6 0x62419582d705a2 0x34e16f80d30372 0x16c2013c293004d))) (q (q (w 0x8c052411582ce 0x98c00440238062 0x6841da418984de 0xb46149822c84df) (w 0xb5e0fc837d0559 0x16ca16fc34109e1 0x5b4194c13300da 0x10962c282a4876b)) (q (w 0x8ec0ef81cd0051 0x8ee20883fc83bf 0x1562029c11700a5 0x45e116809d0136) (w 0x156604783af0289 0x15ee0fc81ff0051 0x161615882b70526 0x372160c2c10989)))) (q (q (q (w 0xd3c209458b84fe 0x146628c82a48b37 0x1002029c1e300a5 0x104a0f1c0370062) (w 0x79c21244138692 0xf72212c4b90482 0x130c2bd82610822 0x104c263824105da)) (q (w 0xa1415043dd884a 0x130c1a185f28543 0xf74262857b084b 0x10442f583a28b3b) (w 0x167412f8261096a 0x13142ca835d0482 0x181422643a387ba 0x10442f5808306da))) (q (q (w 0x97c130822d096a 0x97e2ca835d0482 0x97c01481dd0455 0x7340ef83a3096e) (w 0x12e415483dd098a 0x4b4210833284bf 0xc040a7859506ba 0x10542a9856906d2)) (q (w 0xa941038209082e 0xa6c0e6824103ce 0x97c2ca835d0376 0x8aa103c3dd098a) (w 0x6ac20a42a98462 0x12dc0f38241054a 0x77c01481dd0552 0x97c14d820704e6))))))) (q (q (q (q (q (q (w 0x13142ca8367039a 0xe4431241ab87ba 0x97c0f3824104fe 0x81e1ee84c50b2a) (w 0x6ec0ee82a904e5 0x98c11d41dd839a 0x45a139c5950482 0x11cc03380c30166)) (q (w 0x8b404182a10142 0x107c1d3848706b6 0x5fa059c595054a 0x20c1ba838b021e) (w 0x10641ae84bf0962 0x10542b4841f07da 0x2ca150c595054a 0x8240da85b902b6))) (q (q (w 0xa9420b8553047a 0x79c12081ab04e6 0x97c14d81dd0052 0x7340ef859506ce) (w 0x81c25b83dd098a 0x6ae2cd84c48167 0x93c1c382810941 0x4e04d8012836b)) (q (w 0x26e14081e90539 0xac20e6c03f0531 0x184a0eec2b50166 0x5da0efc473050a) (w 0x274009420784f2 0x826142829e8027 0xa20bac26302e9 0x6aa11ec293052a)))) (q (q (q (w 0x15d411341ab868a 0x97e0f48282844f 0x3ba069c0d307b5 0xdaa065c0cb0a8a) (w 0x3be0b5817b0206 0x82c04983930295 0x27e136809e8207 0x91200cc5df0031)) (q (w 0x5ac0c2424585ee 0x9ce0b585c884c7 0x34a0f2c1f903c9 0x33c19f42838012) (w 0x18409e40cf85f2 0x69c1238405019e 0x15dc10585a50436 0xdda030c2e900a2))) (q (q (w 0x182067c1b1050e 0xd7421b85a50306 0x10d42b4854b03b2 0x33a030c20b06ae) (w 0xd8c03040cf8662 0x14426a80cf0132 0x764290835d086e 0xd5c21a854b0ad2)) (q (w 0x72404882130416 0x8dc1b6406185c6 0x23c1b1409986be 0x78c09ec0a7014a) (w 0x60e14085750362 0x6720d3c1ef055d 0xdc018815906c6 0x54c0a3419d827a))))) (q (q (q (q (w 0x7262a3837482a7 0xb2c16485e30bed 0x31e05480c683b3 0x16541a2855109ed) (w 0x141c2c084808427 0x84c0418093011a 0x84c030853a8427 0x1841fb851480c3)) (q (w 0x86e16d851e80c3 0xc5211bc03b0a7d 0x16aa084c10903a2 0x5220b0c161026e) (w 0x40c03c41498126 0x294050801f0042 0x600080030126 0x52c0a38025059d))) (q (q (w 0x41cf854d0a96 0x47c0b680f5073a 0x524155817f02fa 0x38a000c09302c2) (w 0x47c24b83ad0ab6 0x51c155817f0676 0x15342b483eb0296 0x58425f839f074a)) (q (w 0x6b405240038b2a 0x170425f80010006 0x70200fc5950126 0x252010c54d0a96) (w 0x100407180890ba2 0x5fc08f8497075a 0x12c400f802107ca 0x4001801502c2)))) (q (q (q (w 0x5ac04985c1097e 0xe3c1c1401f8b2a 0x7c1cd811f0772 0x2840b084b102d6) (w 0x170425f80010006 0x6c2001c0930b2a 0x154c18281d70132 0x15542b784cb0042)) (q (w 0x5f419d83e507ce 0x12fc00080030b56 0x604985950962 0x6c2001c1970441) (w 0xff40a4855504b6 0x314232841102fa 0xa2c143847303ba 0x24c06e805f04f2))) (q (q (w 0x165425884bf046a 0x600084c306fa 0xf64163845906e9 0x82c0ec814b0206) (w 0xd8c0d4401f8126 0x14422c80cf033e 0xd741e983d707b2 0x9423d814a804b)) (q (w 0xa2c04984b10332 0xd7400f84bd01ba 0x3b200fc4bf0b2a 0x51c0678375026e) (w 0xf64028845701de 0x101c20583e5088a 0x8a40108103081a 0xd7406e828b003e)))))) (q (q (q (q (q (w 0x12d410585950962 0x604984bf0002 0x41a00fc0c507a1 0x8cc115834303c2) (w 0xd9c130802906fa 0xdf411e82ad0b2a 0x8ec00084b70466 0x165411e82ad0482)) (q (w 0xdf400084b70466 0x13340118140804b 0x9f4311801505fa 0x154c0b0817f0296) (w 0x2341f683d9074e 0x1504239845908a6 0x12dc1958279052e 0x562ca835d0002))) (q (q (w 0xab4120826b0475 0x3ac1a184bb002a 0x425b82330b2a 0x127a00ac02506fa) (w 0x18a00ac0150686 0xb44013823f017a 0x2cc2bd823d0b0a 0x8cc1be801503fe)) (q (w 0x62128001096e 0x934041801303bd 0x12e42ca81ab096a 0x30c0e640138002) (w 0x79c0fb845b025a 0xff4232816b0542 0xa14116847304aa 0x12d4126817704f2)))) (q (q (q (w 0x12e42ca835d0356 0x93410340158002 0x6ac00984b5045a 0x425c859506ba) (w 0xf3a009c425002a 0x53a00ac4bd0686 0x162c2ca40138026 0x12e40098023896e)) (q (w 0x8c25c40138002 0x15a42ae40238002 0x425c857f082a 0x69a012c595096a) (w 0x6740d84029882e 0x9f40d3818280a3 0x115c1ec83a70836 0x12c425f837508b2))) (q (q (w 0x12e413d859506ba 0x9407483170002 0x8c425a80010972 0xa2000c0130046) (w 0x400a4013830e 0xd8a00ac40f0003 0x78c05380a50116 0x97c22581b107ea)) (q (w 0xb02011c1f1034e 0x104c26240258002 0x23413140298002 0x32c0bf406382fa) (w 0x91c213407983b6 0x1e4079836104ae 0x15a4077854103b6 0x10d41f683d90aa6))))) (q (q (q (q (w 0xd5c2fa843f086e 0x131c1ae81ab096a 0xcac25884bf0052 0x941628001098a) (w 0x96047842c8003 0x18a000c0010029 0x561ab843f07da 0x182c13f85630b55)) (q (w 0x12cc18d830c8053 0x18e2a0837503b6 0x17840ed832d0619 0x11342a0837502f6) (w 0x167c1cc856907ce 0x110c2ba4079878e 0x123c2e285408113 0x7140478130812b))) (q (q (w 0x29c107820d002e 0x18241c380a1054a 0xe9c127806f039e 0x106c21b8577087e) (w 0x50a00bc357087a 0xcf40be4099820a 0xd742ec40b38236 0x32e1098514817b)) (q (w 0x15ba067c35d0a45 0x80415b40ed86ba 0x41e29c800081eb 0x1502098c0390b4d) (w 0xa0a0c4890b12 0x1442001c0090312 0x8e40ab414985ce 0x55e0ed8245084e)))) (q (q (q (w 0x5ee008800d0505 0x5ea07ac0c901e9 0x32407a83f3085e 0x5ee04680a481eb) (w 0x20c1c3470001 0x6bc2c1414d829a 0x5e20c4c18f0876 0x46424a812f082a)) (q (w 0x125a0bcc09304fe 0x5941944197823a 0x67e09d85348333 0xdc19783c901ad) (w 0x83c21483d281af 0x3c42218401028e 0x7a419085728357 0x6b62ba83f5092e))) (q (q (w 0xc41eb83a50145 0x3c422181ab0aca 0x35a018c0750266 0x5742d940a380e2) (w 0x53e09d814e81af 0x6b20d5c5d309cd 0x1ec125815d02c6 0x3c401881890b26)) (q (w 0x14cc09980a300ea 0x13dc28f81830682 0xc61a183450682 0x62601885d30305) (w 0x4cc08a82bf01d9 0xd14275818302ce 0xc601881890686 0xe0417e815706e9))))))))) (q (q (q (q (q (q (q (q (w 0x602076c54104ae 0x114a041c22d0106 0x11d40b383770182 0x9e414b809508f2) (w 0x8cc0c1835d0106 0x4560998592812b 0x2561a080950195 0x25209fc167027d)) (q (w 0x11340764095868a 0xe641cb83e708a6 0x1d42a480c1078e 0x524195834509d2) (w 0x4cc07882c506ba 0x60c0b385090a1a 0x25604a83410196 0x1e41f3844d01dd))) (q (q (w 0x95c123859f0732 0xd740b380f10a92 0xc41a1809480f3 0x13fc03c85ec8063) (w 0xaf40c183410a0e 0xcda04ac03109ce 0xdf409682050842 0x38425185030672)) (q (w 0x25427d838505ce 0xe942d0850f08be 0x15241e383cd0ad2 0x60c0b384e700ea) (w 0xd141a080310a0e 0xdd42c48488812b 0x13e4074831706ba 0xd040188507012a)))) (q (q (q (w 0x136406540318306 0xc404983410306 0x24c0c08182812b 0x52a018c031012a) (w 0xc4256409581be 0xd4c00040e1894e 0x206040800081d3 0x2076c29505ad)) (q (w 0x4ec0a8414986a2 0x55e2b5800082a3 0x20b8c1710001 0x4ec1ac400180ca) (w 0x4ee09d836e80cb 0x62627a803109d9 0x15040d6c1db0521 0x16420d7c35d06ea))) (q (q (w 0x36206fc0df023e 0x3141ca40d986ba 0x1860488060823f 0x5f42b2815307bd) (w 0x11fa048c3ed07b2 0xa3c12e405f80be 0x33416c41538512 0xd0c24284ac819b)) (q (w 0x73603a850e8383 0x73e01885f50959 0xb4c06d84830291 0x73a06dc031095a) (w 0xd2425780db062e 0xf2c01381a481b7 0x7020d2c233004f 0x6ec0d240db81b6))))) (q (q (q (q (w 0x71400e41a58062 0xb6c070401d843e 0x36e06d84a505e2 0xc42070c24f0bd1) (w 0xc40b941bb84d2 0xa4c1f8417387e2 0xbac31380da8383 0xd400280b2838b)) (q (w 0xfc01e84e0806b 0x3ac0a740b381b6 0xdc221822681d7 0x106c05380a104a6) (w 0x53406d414f874a 0x64c0ca8088829b 0xa2425941958abe 0xba40e141cf851e))) (q (q (w 0x46c07c817c83a3 0xdd40ed82448237 0x13f20ebc33b0b52 0x15a40d741d98062) (w 0x77e19281e483bb 0x13820ddc37b0375 0xb6c1f141e185d2 0xb0a0f2c4990062)) (q (w 0x70c0f283c50692 0x7420f2c3c50692 0x5ca0e8c3c50692 0x6cc0df81d105b6) (w 0xd240e181e50372 0xd041094173878a 0xe03f80028367 0xc3203fc2f7084d)))) (q (q (q (w 0x4ac06d41b985ea 0x4b609680da8257 0x36a01fc03f01b5 0x39406d403d807a) (w 0x36e07380da81cb 0x18a037c06f0369 0x4040c2406385ea 0x70a073c17f02fa)) (q (w 0x5ca0c2c2e90292 0xd1415d41738ba6 0x70a0dac1e102e6 0x5cc15d81b5069e) (w 0x52416d81c282e7 0x138401883e302e6 0x6d40b98184836b 0x61625584c082e7))) (q (q (w 0x4440eb41b585fa 0xbf40a3814b026e 0xfba0dfc35d06ea 0x1040e1c12d0192) (w 0x75e142861483a3 0x7020f0c1670b7d 0x9e404141c1852a 0x8cc0c181b30a82)) (q (w 0x3b611980ec8107 0x6fa0d9c16705c1 0x10d41ec85530ad2 0xeaa0dfc43f086e) (w 0x440b940e581ca 0x632004c009001a 0x3e40d8400d800a 0x3c413e800c8023)))))) (q (q (q (q (q (w 0x10401f805881f3 0x16602680088083 0x3c003800b02e5 0x4f402b8438800f) (w 0xe9c07881ed0362 0x172005c357087e 0x3e06180430256 0xaa005c1f30015)) (q (w 0x68c06d803d013a 0xf401f80d28057 0x80c02c805a80af 0x7f400440598186) (w 0x166096820300b2 0x17617d82f706e9 0x6c2069c35502a1 0x36e13d81ef0236))) (q (q (w 0x35a029c0530669 0x153c2de40d7826a 0x30c02c411b833a 0x168a095c02d00b3) (w 0xde42c68459021a 0x118a09ac2810642 0x4ae28780a70256 0x50c28e818b01a9)) (q (w 0x167c03a80c10882 0x5460be83e701ab 0xe420f81290811 0x7a41df85a70546) (w 0xcf4259838d0ae2 0xcac06b815102c6 0xe603a84df0a5e 0xa040f4831d0ae5)))) (q (q (q (w 0x62e16d82de82a3 0x56421180a305e5 0x4d40c583d50766 0x154401c8087011e) (w 0x14bc12582430266 0x12a201cc32b09be 0x12ca01cc0390692 0xe2051c3d50236)) (q (w 0xfaa01cc5990682 0x14bc036817d029e 0x1b6237816509be 0x6040a080710111) (w 0x14bc044c1670b6a 0xe429d825109be 0x13bc12880888237 0x46c1a2824d0992))) (q (q (w 0x35c0b180a28113 0x1d4099811502a2 0xd1427b82430496 0xc4294853309c6) (w 0xe601c811b0112 0x2261f683a70069 0x60201cc0eb0071 0x7fc00f8475011a)) (q (w 0x3b41be81a50012 0x7e1a284e90466 0xd140c4801909e5 0x9041a080cb003e) (w 0x7741e3401f8072 0x88c05d81e10147 0x32c03284cf0a1a 0x110400d815881d7))))) (q (q (q (q (w 0x22c04280d10b3e 0x5f42af828f07ce 0x3ac23b80cf044a 0x32c12b824702ce) (w 0x7c1a08065099e 0x9e40a0401b8072 0x69400481ff055a 0x18a032c0ed06fa)) (q (w 0x18e1f283070ad2 0x1522032c23300c9 0x3c40b3852b0146 0x2ec03282230032) (w 0x149403a813e810b 0x2160328031010a 0x15a42cf809901b1 0x5f406b83e507ce))) (q (q (w 0x136c09d847d019e 0x18a00cc01902ce 0x33c0be80d70606 0x6426a852500ea) (w 0x59c018835d010a 0x85c0f0401980ca 0x116422983990c36 0x95c00c801a80c7)) (q (w 0x7c1a080cb048e 0x32a00cc0390482 0xed4233401b8682 0x6a00fc3450036) (w 0x20a032c46904b2 0xd0c23582b900c6 0x9641ae803108da 0xe400f80650036)))) (q (q (q (w 0x72c0a940198032 0x14bc23f80cf0aae 0x6e1ae816709be 0xfc200fc0190b2d) (w 0x3f40ff81f9004e 0x8bc05882c50036 0x14ec01c851309ea 0xa013c019003e)) (q (w 0x6c14b811702ea 0x2c4013852704de 0xe428984f5045e 0x1c00c801f0a76) (w 0xc0c1a7851c8007 0x3d42318127017a 0x904001853706fe 0xe428984f5045e))) (q (q (w 0xe00c801f0a76 0x31408f82b30011 0x13c200dc37b052e 0x179c101401f85d6) (w 0x27c064812d0382 0x9e03a81cd08c6 0x2402781a103bd 0x27c07f85010036)) (q (w 0x70418980e5038a 0xb6c0dd83710a4e 0x9c1d080d502b6 0xdec00f83490a3a) (w 0x7e177801b800e 0x90401c85130006 0xfac230404f8032 0xce42ad4063874a))))))) (q (q (q (q (q (q (w 0xe7c2bb8569043a 0x78c0c880a70742 0x35c24b80870886 0x4cc091855101be) (w 0x31c0b9406580ea 0xa32020c041093a 0x144c12080030036 0x102041c0190072)) (q (w 0x3fa020c0c5052e 0x2a40558057001e 0x4e40048045016e 0x7ec020804b009a) (w 0x1c13280c50056 0x118c03181cc801f 0x11fa007c537001e 0x13c041800f0be2))) (q (q (w 0xe428982410036 0x6ba00dc0190006 0x2ec03c80c108a6 0x137c29780390446) (w 0xc12b824702ce 0xae00c801b0a76 0x50c08280c10371 0x5f414783e70b3e)) (q (w 0xac23f8225019e 0x59c03a84df0656 0x14ec0018257048e 0x1e2015c0190036) (w 0x14ec001852f05ce 0x6400d802b0a6e 0x6e1da846e8007 0xc015c19908dd)))) (q (q (q (w 0x7dc09840038032 0x78c22180a48033 0x10614784b28073 0x9404380370019) (w 0xfb40fa8519014e 0x362eb841f074e 0x1c42b2808f01f1 0x175c20f83ed07b2)) (q (w 0x137c2898537001a 0x144a006c0030a5e 0x7bc008402580da 0x5fc152809b021a) (w 0x107c2e7844702fa 0xe9c2a6856907d6 0xa92008c39f074a 0xfac2ba841b03de))) (q (q (w 0x16ac0be85790886 0x7bc08580b8806f 0xa9404d846304f6 0x137c297848b053e) (w 0x23c0664045800e 0x5fc2b285cf091a 0x10541f683d90ad2 0x58c0ae8045083e)) (q (w 0x19c0388069006e 0x14ec13882650256 0x75c23f80110c32 0x4cc26f852f0006) (w 0x994095404b8a26 0xc2f8801108fe 0x14ec03a84df0a5e 0x144c02584f50ba6))))) (q (q (q (q (w 0x36a006c00d004a 0xfac20f82a503d2 0x8dc05383a5074e 0x14bc001804b8076) (w 0x136006851309be 0x112027c51b0411 0x58c0ae83eb0836 0x4401b802f006a)) (q (w 0x9c426f852f0266 0xfb406d40118006 0x17342e5844d03d2 0x14ec0b3835d0b72) (w 0x137c29780030022 0x107c04580888023 0x4423f8209009e 0x137c29780030076))) (q (q (w 0x134033807100d2 0x460068513004a 0x1d426f852f0095 0x144c00884f50006) (w 0x1c07f400d801a 0x1e00381708023 0x19423f800f0a4d 0x14dc26f852f0be2)) (q (w 0x165c006802b04da 0x962f684f4801f 0x3ec231837f01e9 0xc0c187844d07da) (w 0x8bc133834f0a3a 0x3c29d8167004a 0x3400185370056 0x6e00d853a801f)))) (q (q (q (w 0xe6403b402b8692 0x6a017c4310806 0xac28e802f0b32 0x9200dc00308de) (w 0xc1a4853b069e 0x63c2198026804b 0xc1a584f500ea 0xc30c4027801a)) (q (w 0x1474013802b8a76 0x3e007801b004a 0x6c136801f0b2d 0x36015800f001a) (w 0xc410d86190a51 0x341a183410c32 0x67c29d40038006 0x3e0d483cc801b))) (q (q (w 0x6e311853d04e9 0x7e01680590775 0x1412012c0b300b1 0x3600680030366) (w 0xd742dc856d06d5 0xae03f857c804f 0x3a017c3410a0d 0x3e03a861d0126)) (q (w 0x139c01ac3450019 0x8540d540378006 0xdc0068003005e 0x124401a84e88007) (w 0xf5c1ec840b08b2 0x32a017c0030c52 0xa6c006834d0366 0x182006c003005e)))))) (q (q (q (q (q (w 0xe0068003001e 0xa006c48d075d 0x159c28a400381a6 0xbe0018148801f) (w 0x53201ac00301d1 0x16bc2fc40378006 0xcc18c81288077 0x10041e1813d01c6)) (q (w 0x15d42b883d5075a 0x135c272814506e6 0x93412583df02aa 0x4a2019c0030202) (w 0xd8c1c781eb0786 0xa94140801d0016 0x40404780330a5a 0x5f413e80170a8a))) (q (q (w 0x1740bf844901ce 0x10fc1d383d907da 0x10d42b484370aee 0x2e1ab843d0836) (w 0x8a00bc44900a1 0x23424d8495073e 0xce17280368047 0x44c20d81a7002d)) (q (w 0x20200bc3e907d6 0xc0b740458006 0x13600181568097 0x2003c003000d) (w 0xc1ef40018006 0x15e0018106809f 0x142a001c0030305 0xce28980310066)))) (q (q (q (w 0x17622a828f0929 0x95c12382910055 0xfe01f81d08057 0x1412030c08d06c9) (w 0x74152406383b2 0x761cf83fb082a 0xf405f80ad00b1 0xf6061809d008e)) (q (w 0xfe2023c02f0839 0x6ba02cc02f006a 0x1962bb82a7030e 0xbc07880570015) (w 0x2e01780590432 0xa7c20b83390335 0x340bf406982ee 0xfb41ec8569089e))) (q (q (w 0x1cc035808f05b6 0x6400d841f082a 0x94231400d84ea 0x4132800d0033) (w 0x1474297802308fe 0xb6c191400d805e 0x12c2b480f309ca 0x5f40ce8101073e)) (q (w 0xf541f0842b02fe 0x341408571002e 0x14bc126824b0a76 0xbc29b80b10a3a) (w 0x67424984aa801b 0x4c26e81b10966 0x5f40bf810106ba 0x15640484013802e))))) (q (q (q (q (w 0x107c02782db07b2 0x64080848b023a 0x7c21d807300d6 0x5f4009853b04ca) (w 0xa04000801702fe 0x340eb806908fe 0x1ec29780f10a6e 0xbc28e818f0162)) (q (w 0xbc289851d05ce 0x142a1858e801b 0x93c0af85310966 0x11440ca8616800b) (w 0x23c0c986028027 0x5a40af80050966 0x44c20d806e800b 0xf9c1f483eb0aee))) (q (q (w 0xef40708128802f 0x12cc18f80050326 0x5a400b817f091a 0x15a413e801302be) (w 0x1144140801d0a9a 0x3423783a9049e 0x1474289805700f6 0x3c402c800b0a5e)) (q (w 0x11c2824005805e 0xbc02b8037000a 0x8440ea83b6800b 0x15841518129038e) (w 0x6c080810f0936 0x14bc09781190052 0x25c04980f104fe 0x12005c037000a)))) (q (q (q (w 0x12005c00b09a6 0xda005c00b02f2 0x3c002400d85ba 0xbfc0df400f8016) (w 0x142404983c10042 0x10d42b4843f07b2 0xbc002800b06ae 0x160058033001e)) (q (w 0xbc002800b07fd 0xbc1a6851e800b 0xf642a284388017 0x912007c357087e) (w 0xa6c007802b06c2 0x145c268801505c6 0xfb421b855301de 0xdd42a081db087e))) (q (q (w 0x141ab84350ad2 0x3e017800b06ba 0xbc007803509d5 0x4e001851c801f) (w 0x912007c02f001e 0xa2c08882cd026e 0xdd4077814b028e 0xd7404980dd03a6)) (q (w 0x154c21f83d907da 0xd5c21a8569086e 0xbc009800b001e 0x5ca007c2e90017) (w 0x132009c03f007a 0x15a40c24015801e 0x2842af839f02d6 0x2d200bc35d024a)))))))) (q (q (q (q (q (w 0x1c0088009015e 0x10c19a8327064a 0x8140e182030212 0x1e01780c9025a) (w 0xe7c2a985690369 0x2c0bd83650742 0x102004c08d06ba 0x96c124830b0222)) (q (w 0x15bc01d81c90aae 0x95c0ee839e8023 0xa6c21d80a7048e 0x4a00cc0f1000a) (w 0x192000c001052e 0xa6c1e983d908b2 0x172009c0f1000a 0x1841cf8121023a))) (q (q (w 0x14bc23183bb0c46 0x1a00dc08d09be 0x2400b802d00ce 0xb6c293801b00aa) (w 0x13d429783670016 0x2340b08005006a 0x11fc00582eb0482 0x125200bc00f002a)) (q (w 0xe7c08e8187039e 0xeec31183650742 0x23426f852f08c6 0xec402480528037) (w 0x70c003805b0212 0x4b40648009005a 0x19c00d8055040a 0xd9c16d84710a4e)))) (q (q (q (w 0x1401a84f50a5e 0x5ac23f808d02c2 0xbac017800b07fa 0x3c00a800b002e) (w 0x9cc01c81968013 0xfb41d384dd02fe 0x6e18481b6802f 0x113422c81bd035e)) (q (w 0x9f403980170806 0x118c1dd80130032 0x2ec175818f0002 0xa6c01a84f50012) (w 0x2c00a835d000a 0x600784df0a5e 0x5b41c481610021 0x11bc23f808d06ba))) (q (q (w 0x6b2004c52f09be 0x7242ab825b0492 0x1414d816d07fa 0x11bc26f852f06ba) (w 0x3c00080090176 0x6001800b002a 0x2c00082db00c5 0x342924001801e)) (q (w 0x3c00085370062 0x2602f80018016 0x118c03e80b3000d 0xe7c013862302b6) (w 0x137c297829b088a 0x31405882150a76 0x16002804504ce 0x840a582d50b0d))))) (q (q (q (w 0x11ba003c54d0ad2 0x1c1f2800501ee 0x149c06e828b050e 0x52c1668586800b) (w 0x362a685690042 0x14008c2db0015 0xd3429d80090126 0x40a002c00f0002)) (q (w 0x252004c2c9058e 0x9dc22c845d07b2 0xbf400d800906ea 0x24c15c800d088a) (w 0x374105800b06ba 0x6c02840098002 0x149c0038445073e 0x37414582870012))) (q (q (w 0x14ec1ae800509ea 0x40058093069a 0x600784df0a5e 0x4002c2eb0015) (w 0x14da000c005006e 0x16005800105d2 0x1401880110a49 0x1617680018002)) (w 0x1428e82e70001 0x3005e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2693017 : (runProg 5 (evenMask 217) (s2693017,get4 s2693017 0) p2693017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2052,Z3713,(R u1 Z3 1)⟩,⟨Z504,(R u63 Z2390 63),Z3979,Z504⟩,⟨(R u21 Z1078 21),Z2753,Z4128,(R u21 Z1078 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z3313 u96 96) u127 127),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u1 Z92 1),(R Z2165 u105 105),Z3773,(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z2459 u16 16) u64 64),Z4020,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1196 32),(R u63 Z2826 63),Z4148,(R u32 Z1196 32)⟩,⟨Z1808,Z3433,Z1808,Z1808⟩⟩,⟨⟨Z284,Z2329,Z3866,Z284⟩,⟨Z775,(R u52 Z2557 52),Z4045,Z775⟩,⟨(R (R Z1312 u28 28) u58 58),(R u122 (R u121 Z2973 121) 122),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1901 101),Z3547,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u1 Z420 1),Z2359,Z3913,(R u1 Z420 1)⟩,⟨(R u27 Z956 27),(R u52 Z2654 52),Z4098,(R u27 Z956 27)⟩,⟨(R u32 Z1504 32),(R u57 Z3112 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1996 101),Z3603,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2059 u100 100),Z3719,(R u65 Z23 65)⟩,⟨(R u12 Z516 12),(R u63 Z2398 63),Z3989,(R u12 Z516 12)⟩,⟨(R u85 Z1112 85),Z2770,Z4133,(R u85 Z1112 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3321,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2194 u44 44) u59 59),Z3823,(R u65 Z130 65)⟩,⟨Z645,Z2472,Z4029,Z645⟩,⟨Z1205,(R Z2856 u127 127),Z4152,Z1205⟩,⟨(R u36 Z1822 36),Z3495,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z333,Z2339,Z3875,Z333⟩,⟨Z818,(R u52 Z2601 52),Z4081,Z818⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u122 (R u121 Z2977 121) 122),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u37 Z1911 37),Z3564,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u12 Z462 12),Z2369,Z3952,(R u12 Z462 12)⟩,⟨(R Z983 u91 91),(R u52 (R u36 Z2661 36) 52),Z4115,(R Z983 u91 91)⟩,⟨(R u32 Z1514 32),(R (R Z3179 u58 58) u64 64),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u36 Z2016 36),Z3616,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2076 57),Z3752,(R u65 Z32 65)⟩,⟨(R u12 Z521 12),Z2404,Z4002,(R u12 Z521 12)⟩,⟨(R u21 Z1142 21),Z2793,Z4137,(R u21 Z1142 21)⟩,⟨(R u36 Z1727 36),Z3328,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z2252,Z3835,(R u36 (R u12 Z150 12) 36)⟩,⟨Z671,Z2484,Z4036,Z671⟩,⟨(R Z1230 u96 96),(R Z2906 u116 116),Z4157,(R Z1230 u96 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3517,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R Z349 u69 69),Z2343,Z3881,(R Z349 u69 69)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4087,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u122 (R u121 Z2981 121) 122),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩,⟨(R u101 Z1941 101),Z3572,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u12 Z473 12),Z2374,Z3959,(R u12 Z473 12)⟩,⟨(R Z1038 u116 116),(R u52 (R u36 Z2667 36) 52),Z4119,(R Z1038 u116 116)⟩,⟨Z1532,(R Z3208 u125 125),Z1532,Z1532⟩,⟨Z2025,Z3661,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2138 u44 44) u58 58),Z3760,(R u1 Z43 1)⟩,⟨(R u27 Z532 27),Z2421,Z4012,(R u27 Z532 27)⟩,⟨Z1182,(R u63 Z2811 63),Z4143,Z1182⟩,⟨Z1765,Z3339,Z1765,Z1765⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u37 Z2291 37),Z3860,(R u36 (R u12 Z159 12) 36)⟩,⟨Z723,(R u57 Z2490 57),Z4041,Z723⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2924 57),Z4163,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u101 Z1894 101),Z3524,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z401,Z2348,Z3886,Z401⟩,⟨Z906,(R u52 Z2649 52),Z4091,Z906⟩,⟨(R u85 Z1487 85),(R u122 (R u92 Z3091 92) 122),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z1970 37),Z3579,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z484,Z2382,Z3973,Z484⟩,⟨(R u85 Z1064 85),(R u37 (R u21 Z2719 21) 37),Z4124,(R u85 Z1064 85)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2045,Z3670,Z2045,Z2045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2053,Z3715,(R u1 Z9 1)⟩,⟨Z512,Z2391,Z3981,Z512⟩,⟨(R u21 Z1080 21),Z2764,Z4129,(R u21 Z1080 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z3314 u96 96) u127 127),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u1 Z102 1),Z2170,Z3799,(R u1 Z102 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4024,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u32 Z1197 32),Z2829,Z4149,(R u32 Z1197 32)⟩,⟨Z1811,Z3434,Z1811,Z1811⟩⟩,⟨⟨Z287,Z2330,Z3868,Z287⟩,⟨Z805,(R (R Z2590 u113 113) u116 116),Z4046,Z805⟩,⟨(R (R Z1314 u28 28) u58 58),(R u122 (R u121 Z2974 121) 122),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3550,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z2362,Z3915,(R u65 Z443 65)⟩,⟨Z959,(R u52 (R u36 Z2655 36) 52),Z4099,Z959⟩,⟨(R u32 Z1511 32),(R u63 (R u57 Z3117 57) 63),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u101 Z2000 101),Z3613,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2067 57),Z3722,(R u65 Z26 65)⟩,⟨(R u12 Z517 12),(R u63 Z2399 63),Z3995,(R u12 Z517 12)⟩,⟨Z1129,Z2771,Z4134,Z1129⟩,⟨Z1712,Z3322,Z1712,Z1712⟩⟩,⟨⟨Z139,(R (R Z2217 u105 105) u123 123),Z3824,Z139⟩,⟨Z647,Z2481,Z4030,Z647⟩,⟨Z1220,Z2859,Z4154,Z1220⟩,⟨(R u52 (R u36 Z1824 36) 52),Z3500,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩⟩,⟨⟨Z334,Z2340,Z3876,Z334⟩,⟨(R u21 (R u1 Z836 1) 21),(R u52 Z2604 52),Z4082,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u122 (R u121 Z2978 121) 122),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R u37 Z1913 37),Z3566,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u12 Z463 12),Z2370,Z3953,(R u12 Z463 12)⟩,⟨Z989,(R u52 (R u36 Z2663 36) 52),Z4116,Z989⟩,⟨(R u32 Z1515 32),(R (R Z3180 u58 58) u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2019,Z3618,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2080 57),Z3756,(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2409,Z4004,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u85 Z1156 85),Z2794,Z4138,(R u85 Z1156 85)⟩,⟨Z1729,Z3331,Z1729,Z1729⟩⟩,⟨⟨(R u12 Z152 12),Z2255,Z3854,(R u12 Z152 12)⟩,⟨Z718,Z2485,Z4037,Z718⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2907 u116 116),Z4158,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u101 Z1890 101),Z3519,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R Z352 u69 69),Z2344,Z3882,(R Z352 u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4088,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1452 21),(R u122 (R u121 Z2982 121) 122),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1960 37),Z3574,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u12 Z474 12),Z2376,Z3964,(R u12 Z474 12)⟩,⟨(R u21 Z1050 21),(R u52 Z2669 52),Z4120,(R u21 Z1050 21)⟩,⟨Z1536,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1536,Z1536⟩,⟨Z2026,Z3663,Z2026,Z2026⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2140 u44 44) u58 58),Z3762,(R u1 Z45 1)⟩,⟨Z551,Z2435,Z4013,Z551⟩,⟨(R u32 Z1187 32),(R u63 Z2815 63),Z4144,(R u32 Z1187 32)⟩,⟨(R u36 Z1770 36),Z3341,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u101 Z2304 101),Z3861,(R u36 (R u12 Z161 12) 36)⟩,⟨Z724,Z2511,Z4042,Z724⟩,⟨Z1288,(R u57 Z2925 57),Z4165,Z1288⟩,⟨(R u101 Z1895 101),Z3525,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z404,Z2349,Z3901,Z404⟩,⟨Z936,(R u52 (R u36 Z2650 36) 52),Z4095,Z936⟩,⟨Z1500,(R u92 Z3097 92),Z1500,Z1500⟩,⟨(R u37 Z1972 37),Z3589,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z491,(R u63 Z2385 63),Z3976,Z491⟩,⟨(R u85 Z1065 85),(R u37 (R u21 Z2720 21) 37),Z4125,(R u85 Z1065 85)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z3304,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨Z2046,Z3707,Z2046,Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2057,Z3716,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z513 12),(R u63 Z2392 63),Z3983,(R u12 Z513 12)⟩,⟨(R u21 Z1083 21),Z2767,Z4130,(R u21 Z1083 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3317,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2191 u44 44) u59 59),Z3816,(R u1 Z104 1)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4026,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1200 32),Z2838,Z4150,(R u32 Z1200 32)⟩,⟨(R Z1814 u100 100),Z3437,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z288,Z2333,Z3873,Z288⟩,⟨Z807,Z2594,Z4047,Z807⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u122 (R u121 Z2975 121) 122),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R u37 Z1906 37),Z3551,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2365,Z3944,(R (R Z455 u89 89) u105 105)⟩,⟨Z969,(R u52 (R u36 Z2657 36) 52),Z4100,Z969⟩,⟨(R u32 Z1512 32),(R u63 (R u57 Z3118 57) 63),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2009,Z3614,Z2009,Z2009⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2070 57),Z3724,(R u65 Z27 65)⟩,⟨(R u27 (R u12 Z518 12) 27),(R u63 Z2401 63),Z3996,(R u27 (R u12 Z518 12) 27)⟩,⟨(R u21 Z1130 21),Z2776,Z4135,(R u21 Z1130 21)⟩,⟨(R u36 Z1723 36),Z3325,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨Z141,(R (R Z2219 u105 105) u123 123),Z3825,Z141⟩,⟨Z648,Z2482,Z4031,Z648⟩,⟨Z1227,Z2863,Z4155,Z1227⟩,⟨(R u52 (R u36 Z1828 36) 52),Z3501,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩⟩,⟨⟨Z335,Z2341,Z3879,Z335⟩,⟨(R u21 (R u1 Z842 1) 21),Z2613,Z4083,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u92 Z1435 92),(R u122 (R u121 Z2979 121) 122),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u101 Z1933 101),Z3569,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u12 Z471 12),Z2371,Z3954,(R u12 Z471 12)⟩,⟨(R u92 Z1020 92),(R u52 (R u36 Z2664 36) 52),Z4117,(R u92 Z1020 92)⟩,⟨(R u32 Z1516 32),(R (R Z3181 u58 58) u64 64),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2020,Z3619,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2117,Z3758,(R u1 Z37 1)⟩,⟨(R u27 Z528 27),Z2413,Z4010,(R u27 Z528 27)⟩,⟨(R u85 Z1168 85),Z2804,Z4139,(R u85 Z1168 85)⟩,⟨Z1732,Z3333,Z1732,Z1732⟩⟩,⟨⟨(R u12 Z155 12),Z2261,Z3858,(R u12 Z155 12)⟩,⟨Z720,Z2486,Z4039,Z720⟩,⟨(R u57 Z1242 57),(R Z2908 u116 116),Z4159,(R u57 Z1242 57)⟩,⟨(R u101 Z1891 101),Z3521,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z353,Z2345,Z3883,Z353⟩,⟨Z883,(R (R Z2643 u113 113) u116 116),Z4089,Z883⟩,⟨(R u21 Z1456 21),Z3052,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1961 37),Z3575,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u12 Z475 12),Z2378,Z3970,(R u12 Z475 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2710 21) 37),Z4121,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1543,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z1543,Z1543⟩,⟨(R u36 Z2028 36),Z3665,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z2141 u44 44) u58 58),Z3763,(R u1 Z90 1)⟩,⟨Z556,(R (R Z2456 u44 44) u64 64),Z4014,Z556⟩,⟨(R u32 Z1190 32),(R u63 Z2823 63),Z4145,(R u32 Z1190 32)⟩,⟨(R u36 Z1773 36),Z3417,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨Z173,(R u101 Z2311 101),Z3863,Z173⟩,⟨Z751,Z2541,Z4043,Z751⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2928 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1896 101),Z3545,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z405,Z2351,Z3904,Z405⟩,⟨(R u27 Z945 27),(R u52 Z2651 52),Z4096,(R u27 Z945 27)⟩,⟨(R u32 Z1501 32),(R u63 (R u57 Z3106 57) 63),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u101 Z1985 101),Z3598,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z492,Z2386,Z3977,Z492⟩,⟨(R u85 Z1068 85),(R u101 (R u85 Z2736 85) 101),Z4126,(R u85 Z1068 85)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3307,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨Z2047,Z3708,Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2058 u100 100),Z3718,(R u65 Z22 65)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u63 Z2394 63),Z3984,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u85 Z1106 85),Z2768,Z4131,(R u85 Z1106 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3318,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2193 u44 44) u59 59),Z3820,(R u65 Z129 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2469,Z4027,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1202 32),Z2839,Z4151,(R u32 Z1202 32)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z3439,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩⟩,⟨⟨Z331,Z2335,Z3874,Z331⟩,⟨Z812,(R u52 Z2600 52),Z4048,Z812⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u122 (R u121 Z2976 121) 122),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u37 Z1907 37),Z3563,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z459,Z2368,Z3950,Z459⟩,⟨Z972,(R u52 (R u36 Z2659 36) 52),Z4114,Z972⟩,⟨(R u32 Z1513 32),Z3158,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2011,Z3615,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2074 57),Z3742,(R u65 Z31 65)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u63 Z2402 63),Z3997,(R u27 (R u12 Z520 12) 27)⟩,⟨(R u21 Z1133 21),Z2790,Z4136,(R u21 Z1133 21)⟩,⟨(R u36 Z1726 36),Z3327,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u12 Z149 12),Z2250,Z3833,(R u12 Z149 12)⟩,⟨Z654,Z2483,Z4032,Z654⟩,⟨(R Z1229 u96 96),Z2869,Z4156,(R Z1229 u96 96)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z3505,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩⟩,⟨⟨(R Z347 u69 69),Z2342,Z3880,(R Z347 u69 69)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2639,Z4085,(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u122 (R u121 Z2980 121) 122),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩,⟨(R u101 Z1934 101),Z3570,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u12 Z472 12),Z2373,Z3958,(R u12 Z472 12)⟩,⟨(R u92 Z1026 92),(R u52 (R u36 Z2666 36) 52),Z4118,(R u92 Z1026 92)⟩,⟨Z1525,(R (R Z3184 u58 58) u64 64),Z1525,Z1525⟩,⟨(R u36 Z2022 36),Z3620,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2124,Z3759,(R u1 Z39 1)⟩,⟨(R u27 Z531 27),Z2415,Z4011,(R u27 Z531 27)⟩,⟨(R u85 Z1171 85),Z2806,Z4142,(R u85 Z1171 85)⟩,⟨Z1756,Z3337,Z1756,Z1756⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u37 Z2278 37),Z3859,(R u36 (R u12 Z156 12) 36)⟩,⟨Z721,Z2487,Z4040,Z721⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2910 u116 116),Z4162,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u101 Z1892 101),Z3522,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z372,Z2346,Z3885,Z372⟩,⟨Z903,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4090,Z903⟩,⟨(R Z1470 u31 31),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u37 Z1969 37),Z3578,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z478,Z2381,Z3972,Z478⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2716 21) 37),Z4122,(R u85 Z1060 85)⟩,⟨Z1546,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z1546,Z1546⟩,⟨(R u36 Z2029 36),Z3668,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2143 u44 44) u58 58),Z3764,(R u1 Z91 1)⟩,⟨(R (R Z559 u76 76) u91 91),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4017,(R (R Z559 u76 76) u91 91)⟩,⟨(R u32 Z1191 32),(R u63 Z2824 63),Z4146,(R u32 Z1191 32)⟩,⟨(R u36 Z1774 36),Z3432,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨Z179,(R (R Z2325 u105 105) u125 125),Z3864,Z179⟩,⟨Z772,(R u52 Z2554 52),Z4044,Z772⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1898 101),Z3546,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u1 Z408 1),Z2356,Z3908,(R u1 Z408 1)⟩,⟨(R u27 Z954 27),(R u52 (R u36 Z2653 36) 52),Z4097,(R u27 Z954 27)⟩,⟨(R u32 Z1503 32),(R u57 Z3111 57),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u101 Z1986 101),Z3602,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z503,(R u63 Z2388 63),Z3978,Z503⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R u85 Z2742 85) 101),Z4127,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z3312 u96 96) u127 127),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨Z2051,Z3710,Z2051,Z2051⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2693017 ok2693017)

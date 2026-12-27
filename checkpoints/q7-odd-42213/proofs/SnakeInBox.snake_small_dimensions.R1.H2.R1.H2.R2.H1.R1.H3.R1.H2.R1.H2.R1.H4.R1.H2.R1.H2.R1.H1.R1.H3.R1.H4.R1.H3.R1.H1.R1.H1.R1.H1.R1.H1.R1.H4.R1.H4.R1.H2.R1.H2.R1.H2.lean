import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 1613957) (lf 495453140528414758)) (node (node (lf 11342520455) (lf 139650191573046) (lf 11342520455) (lf 11342520455)) (lf 1532067) (lf 13758931085) (lf 1007699)) (node (lf 10182836931262867980292) (lf 12282405043) (lf 990910679371776148) (lf 1153061709118423230)) (node (lf 14966595727) (lf 9224227824150620029082) (lf 69825498701903) (lf 3260741))) (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 15503777927) (lf 893035)) (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218149) (lf 14966989007) (lf 1126034062429536434)) (node (lf 47832446984199) (lf 103916265447589) (lf 972895731106496662) (lf 3326211)) (node (lf 270365) (lf 4094074909) (lf 17114587355) (lf 3244369))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 118760544960648) (lf 1957999)) (node (node (lf 2951695242168969052172) (lf 15772450916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819243183) (lf 14027448465) (lf 1040507)) (node (lf 1269787) (lf 105015777091751) (lf 8255152219) (lf 3227927)) (node (lf 319523) (lf 11732696719070832541742) (lf 141302345474209) (lf 3342701))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 1794243) (lf 9372022478413690945710)) (node (lf 3025491222364862709779) (lf 97318524493969) (lf 5839151123) (lf 67077457805372)) (node (lf 121506840682651) (lf 136351858458792) (lf 6510321693) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 4161142816) (lf 468429893160960036) (lf 13087408144)))) (node (node (node (node (lf 155655) (lf 15771861020) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 125907840311429) (lf 131407143526599)) (node (node (lf 11342585993) (lf 15033983072) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 8707854109071898083468) (lf 679987)) (node (lf 99516339626117) (lf 12282388627) (lf 1098999269854576788) (lf 141304358969569)) (node (lf 12819030159) (lf 499771) (lf 12913288357382577635406) (lf 3211591))) (node (node (node (lf 872488965) (lf 15033720928) (lf 872488965) (lf 872488965)) (lf 8486322024707362447522) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 9731956871) (lf 14362173526) (lf 9731956871) (lf 9731956871)) (lf 8707709976289488437388) (lf 16040714439) (lf 2007269)) (node (lf 118209782145171) (lf 9002857885867424759972) (lf 1777879) (lf 3293449)) (node (lf 6509830173) (lf 103916332548268) (lf 17114587343) (lf 3162451))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 647235) (lf 13503516619794991923246)) (node (node (lf 114910844559501) (lf 15772467302) (lf 114910844559501) (lf 114910844559501)) (lf 11745419407) (lf 15101206733) (lf 8523833403)) (node (lf 14698127515) (lf 855785096552530086) (lf 14967087323) (lf 3195173)) (node (lf 1368227) (lf 12819292335) (lf 9445746397716005126304) (lf 3309935))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 5436448837) (lf 17248936113)) (node (lf 14161191059) (lf 11879686313) (lf 1728659) (lf 69827243663423)) (node (lf 121508719730843) (lf 8254890043) (lf 123709890977949) (lf 3162419)) (node (lf 125905692598437) (lf 581699) (lf 125909316706469) (lf 126453501706256)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 130857387704486)) (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 7449747535) (lf 2007251)) (node (lf 810733704834072708) (lf 29140480991253) (lf 51682885648454) (lf 3162371)) (node (lf 855771900466610318) (lf 4094074925) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 1409392645) (lf 15436374118) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 14027382921) (lf 1941613)) (node (node (lf 13892706439) (lf 125359358771296) (lf 13892706439) (lf 13892706439)) (lf 7449485359) (lf 8781650092566125265038) (lf 141303956283577)) (node (lf 118209782145159) (lf 9002857885867424645268) (lf 16711885015) (lf 3326221)) (node (lf 6509830161) (lf 1564735) (lf 53332690051105) (lf 3342685))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 97318121824393) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 7674638247921714299016) (lf 16644923512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 123709085556881) (lf 1144052309766652090)) (node (lf 14698111123) (lf 855784546461073558) (lf 14967070875) (lf 3227943)) (node (lf 29140078370853) (lf 1144019321196298414) (lf 6913040483) (lf 3219847))) (node (node (node (lf 1140924423) (lf 13087719478) (lf 1140924423) (lf 1140924423)) (lf 876603) (lf 6241755205) (lf 17248690353)) (node (lf 14161240211) (lf 1466419) (lf 14832836819) (lf 69827176415294)) (node (lf 8117288054694580748428) (lf 12819341499) (lf 123709890863261) (lf 3309875)) (node (lf 99517413499013) (lf 1630403) (lf 1062975421309026468) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 15503843527) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 1925315) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 7449862223) (lf 2056371)) (node (lf 3691175943) (lf 32988905898004) (lf 122610110881991) (lf 3252619)) (node (lf 999903581619536014) (lf 499757) (lf 15101321423) (lf 3293515))) (node (node (node (lf 10000343173) (lf 16643981347) (lf 10000343173) (lf 10000343173)) (lf 57727112241161) (lf 14564335753) (lf 15906676941)) (node (node (lf 26939175837705) (lf 136354475212896) (lf 26939175837705) (lf 26939175837705)) (lf 4228243471) (lf 1513262256791076940) (lf 1153058410180837560)) (node (lf 2147663892) (lf 34088551858198) (lf 16711950553) (lf 3227925)) (node (lf 123705863938193) (lf 8523341879) (lf 53332622835744) (lf 3178861))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (lf 101716168319113) (lf 1925325) (lf 140203773452495)) (node (lf 1204243) (lf 3288703017) (lf 1712273) (lf 7315628093)) (node (lf 3394471143134332141588) (lf 136901614280873) (lf 1810525) (lf 3162411)) (node (lf 55528088969221) (lf 4094042145) (lf 59930162520101) (lf 92368640737296))) (node (node (node (lf 2751602697) (lf 126456051843126) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 14832771277) (lf 1153052362329948336)) (node (lf 3556941843) (lf 3959873587) (lf 14832836757) (lf 141304358887647)) (node (lf 8117414157133615890572) (lf 12819325083) (lf 53332690034775) (lf 3350935)) (node (lf 8412490009117514285188) (lf 1459208065340948484) (lf 57731273252903) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 15369543813) (lf 468430992672604198)) (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 1925307) (lf 15906611405) (lf 1007667)) (node (lf 99516339626131) (lf 12550840499) (lf 1098999269854691476) (lf 1153061708313116862)) (node (lf 10403111055) (lf 1548349) (lf 69825364451415) (lf 3293509))) (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 127008023109831) (lf 909419)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 16040730831) (lf 16712114405)) (node (lf 10256777044238822162438) (lf 134702859493557) (lf 999917878962077846) (lf 3350935)) (node (lf 6509830173) (lf 4094009373) (lf 140202699579599) (lf 3260753))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 118761216065672) (lf 69826438291535)) (node (node (lf 97316511015049) (lf 136354743648356) (lf 97316511015049) (lf 97316511015049)) (lf 11879702671) (lf 15101206735) (lf 1007707)) (node (lf 1270064576834265106) (lf 105015777091735) (lf 6241869851) (lf 3293463)) (node (lf 417827) (lf 12819325111) (lf 9445746397716005191888) (lf 3211631))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 828755251310133384) (lf 1925339) (lf 17248936173)) (node (lf 10134659219) (lf 11879702697) (lf 12470404365078690807826) (lf 7248511036)) (node (lf 86322065875085) (lf 1531963) (lf 6241755165) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 4026925088) (lf 486444291670442020) (lf 117657408552976)))) (node (node (node (node (lf 286727) (lf 136349911810076) (lf 286727) (lf 286727)) (lf 56628540203047) (lf 15369543813) (lf 127008828350631)) (node (node (lf 756683911430455428) (lf 15301640259) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094042157) (lf 1695823) (lf 67076786634802)) (node (lf 10537312389) (lf 12550824083) (lf 1761367) (lf 17249067233)) (node (lf 14966513807) (lf 33539064504349) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14027382981) (lf 1958123)) (node (node (lf 11745239183) (lf 15772336214) (lf 11745239183) (lf 11745239183)) (lf 1433647) (lf 13893165199) (lf 16443547829)) (node (lf 12282159239) (lf 9002857885867424759956) (lf 16711885015) (lf 3326217)) (node (lf 270353) (lf 103916332548252) (lf 9371954918371161194702) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335525) (lf 745551) (lf 13503584176538449985582)) (node (node (lf 97317584773257) (lf 136354877866086) (lf 97317584773257) (lf 97317584773257)) (lf 16040452263) (lf 1712333) (lf 17114816731)) (node (lf 120407060603027) (lf 855785096552530070) (lf 16846135515) (lf 3227941)) (node (lf 1466531) (lf 140200551833775) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 385059) (lf 6241787981) (lf 17248919761)) (node (lf 10403111059) (lf 11879686289) (lf 14698602707) (lf 69826438225983)) (node (lf 103914386137229) (lf 4228341811) (lf 14832853149) (lf 3195187)) (node (lf 99517145063557) (lf 680003) (lf 130307497435301) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 12027664488512300269574) (lf 127008761233574)) (node (node (lf 9887797121271134789636) (lf 876611) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 6375989319) (lf 2007219)) (node (lf 1237015) (lf 32988906012708) (lf 51682885648406) (lf 3187075)) (node (lf 999887088542466190) (lf 4094074909) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 14564253833) (lf 7315693645)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 4228243495) (lf 1712209) (lf 141303956054201)) (node (lf 963870385950048390) (lf 1499191) (lf 1843417) (lf 3293455)) (node (lf 10805813393) (lf 4228341815) (lf 53332689952801) (lf 3162463))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 1695949) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 14027432081) (lf 8255283293)) (node (lf 981886983818403986) (lf 101717107974313) (lf 14698569883) (lf 3260711)) (node (lf 55528357437477) (lf 4228358193) (lf 15504023779) (lf 85771570872336))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 10994736881380318609442) (lf 7315497029) (lf 140753462198480)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 14564352149) (lf 69826371108926)) (node (lf 8117414157133615939732) (lf 12685107379) (lf 14832738461) (lf 3211583)) (node (lf 125906229502117) (lf 1728707) (lf 1099004218327990436) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 13893165191) (lf 66527500754985)) (node (node (lf 112711552868493) (lf 16643981379) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 7449731087) (lf 1859795)) (node (lf 5838659591) (lf 101716973740197) (lf 122609976533143) (lf 3260675)) (node (lf 999903581216882830) (lf 499741) (lf 17114603743) (lf 3342667))) (node (node (node (lf 11074084997) (lf 16644333688) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 118761216065732) (lf 15906676909)) (node (node (lf 44533509398541) (lf 139653010145376) (lf 44533509398541) (lf 44533509398541)) (lf 7449600047) (lf 1513254010252525584) (lf 136905573990584)) (node (lf 1476558856) (lf 30239925518358) (lf 1794139) (lf 3277077)) (node (lf 123156108116112) (lf 8523341871) (lf 53332488618016) (lf 3195245))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (lf 101716705222793) (lf 1695939) (lf 140203773452463)) (node (lf 1543675923) (lf 3288702993) (lf 15101206673) (lf 8188166236)) (node (lf 3394471143134332141580) (lf 101717040857256) (lf 6510321755) (lf 3195179)) (node (lf 55528894341157) (lf 4161241136) (lf 59930430971973) (lf 98965710602256))) (node (node (node (lf 9740061023700435124228) (lf 12214689846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 15906513101) (lf 140753461969072)) (node (lf 1946329093) (lf 3691405331) (lf 14832672917) (lf 141304358887615)) (node (lf 10805797015) (lf 16845889723) (lf 69825498701915) (lf 3178821)) (node (lf 8412526037914533249156) (lf 1679557) (lf 56631493189671) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 126454307012636) (lf 286725) (lf 286725)) (lf 30239321546759) (lf 15369609413) (lf 495453140528185382)) (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430754) (lf 14832738445) (lf 811091)) (node (lf 10537312403) (lf 12148170899) (lf 1098997070428668052) (lf 1148555359906676926)) (node (lf 12819062935) (lf 4094124085) (lf 69825364418639) (lf 3342661))) (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 118211393151111) (lf 876643)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 14027448463) (lf 2040053)) (node (lf 12282159251) (lf 101716973625493) (lf 999917328870719638) (lf 3178761)) (node (lf 2214830097) (lf 103916399665309) (lf 14967038159) (lf 3293521))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 118761216049288) (lf 69826438291503)) (node (node (lf 97316510998665) (lf 139653278580836) (lf 97316510998665) (lf 97316510998665)) (lf 16040468655) (lf 123709085573265) (lf 1007675)) (node (lf 10537361555) (lf 101717107859607) (lf 8255168603) (lf 3293467)) (node (lf 811043) (lf 140200551866551) (lf 8302034753247350751392) (lf 3244399))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 828759099802173576) (lf 1053962173398220994) (lf 16040960209)) (node (lf 10403094675) (lf 11879702673) (lf 1761491) (lf 2089087)) (node (lf 103914386186381) (lf 4228358203) (lf 12839366271999406604316) (lf 3178801)) (node (lf 99517413531813) (lf 1597507) (lf 486445941139210276) (lf 123154966773776)))) (node (node (node (node (lf 548871) (lf 139648446742556) (lf 548871) (lf 548871)) (lf 56628540137479) (lf 1630279) (lf 131407143297191)) (node (node (lf 15944059559941) (lf 15302418532) (lf 15944059559941) (lf 15944059559941)) (lf 7315267629) (lf 5436465223) (lf 2056437)) (node (lf 12147990677) (lf 6863008549520194945170) (lf 52232641470535) (lf 17249018081)) (node (lf 14966841495) (lf 4094124085) (lf 140202833862875) (lf 3293511))) (node (node (node (lf 2483101701) (lf 15302156388) (lf 2483101701) (lf 2483101701)) (lf 8486322021408760414342) (lf 14564253893) (lf 1925347)) (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (lf 3288719399) (lf 16040845519) (lf 2007221)) (node (lf 14429642887) (lf 9002839869819446395028) (lf 15101272279) (lf 3178765)) (node (lf 6509830161) (lf 103916332482716) (lf 1843297) (lf 3178845))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 876623) (lf 17114718439)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 14027432081) (lf 17114816699)) (node (lf 120409073885339) (lf 828762948696850582) (lf 14832853147) (lf 3309861)) (node (lf 1859747) (lf 17114325175) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 7315529805) (lf 17248919729)) (node (lf 12013723795) (lf 11879653521) (lf 14430134419) (lf 69827176546398)) (node (lf 121506572181645) (lf 4228341787) (lf 15101305037) (lf 3227955)) (node (lf 125906229469349) (lf 811075) (lf 1099008066820260036) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 12027736546106338197510) (lf 130857387475110)) (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 7449731143) (lf 2056419)) (node (lf 3691175955) (lf 32988906012692) (lf 47834259308566) (lf 3195139)) (node (lf 999903581619568790) (lf 499765) (lf 15101321431) (lf 3244363))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 14564335813) (lf 7315693613)) (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 53331750412305) (lf 140754200461528)) (node (lf 2214780949) (lf 34638307581975) (lf 16711950553) (lf 3326223)) (node (lf 15100813469) (lf 8523341883) (lf 53332622934096) (lf 3211615))) (node (node (node (lf 2617434119) (lf 136350717116456) (lf 2617434119) (lf 2617434119)) (lf 101716705222821) (lf 1679555) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 1843409) (lf 8255283261)) (node (lf 1286173) (lf 136901614297269) (lf 16846119067) (lf 3309863)) (node (lf 29139809902597) (lf 4228358177) (lf 8634112179769926238370) (lf 9663963152))) (node (node (node (lf 1140924421) (lf 123157516910646) (lf 1140924421) (lf 1140924421)) (lf 1433773) (lf 7315628109) (lf 140753462198448)) (node (lf 1220629) (lf 3959857203) (lf 14832787653) (lf 141304358985967)) (node (lf 8117414157133615939724) (lf 12685107355) (lf 1008927827197264028) (lf 3277119)) (node (lf 125906229436549) (lf 1859779) (lf 1099008066820014244) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 15503909063) (lf 66527500738601)) (node (node (lf 112710479093893) (lf 16644595832) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 4058707078566841466894) (lf 1859763)) (node (lf 5838921751) (lf 101716973740181) (lf 999917878962176198) (lf 3293443)) (node (lf 1318945) (lf 33538661785629) (lf 140202699612375) (lf 3178833))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 57727649128457) (lf 972891882010476680) (lf 15906480301)) (node (node (lf 44533509398537) (lf 126459138850916) (lf 44533509398537) (lf 44533509398537)) (lf 4058562945784431820814) (lf 15101206735) (lf 140754200232120)) (node (lf 2147663880) (lf 34088551759894) (lf 6376104027) (lf 3293461)) (node (lf 1335331) (lf 69823216705591) (lf 141302345490649) (lf 3244397))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 1794255) (lf 131407143362735)) (node (lf 3422724115) (lf 3288670225) (lf 1728595) (lf 8188166204)) (node (lf 3394471143134332092428) (lf 136351858475188) (lf 6241869853) (lf 3244331)) (node (lf 55528894275589) (lf 4161241120) (lf 486445941139456068) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 15772074038) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 14832738501) (lf 140753327751344)) (node (lf 3557007381) (lf 3959840787) (lf 16443285653) (lf 1153061709118554334)) (node (lf 14966595739) (lf 12550824091) (lf 53332690001999) (lf 3195205)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 61029808136231) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 10469859356) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 13758931077) (lf 495452590436827174)) (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 15906480269) (lf 811059)) (node (lf 12147925139) (lf 12550856883) (lf 1098999269451923604) (lf 17249067257)) (node (lf 14966546583) (lf 4094124061) (lf 12913288357932669026382) (lf 3162439))) (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 127008023044231) (lf 1007723)) (node (node (lf 1216014783430647814) (lf 126458199326806) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 15906218125) (lf 14966972615) (lf 16712114357)) (node (lf 14429642899) (lf 6936804533563976614036) (lf 15101272279) (lf 3227913)) (node (lf 53328528777233) (lf 103915996946589) (lf 17114587351) (lf 3342673))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 630851) (lf 69826438094895)) (node (node (lf 114908697043081) (lf 15435915366) (lf 114908697043081) (lf 114908697043081)) (lf 12819226791) (lf 14027448465) (lf 8523833435)) (node (lf 12550643867) (lf 105015642742935) (lf 6376087579) (lf 3178789)) (node (lf 1351843) (lf 17114325179) (lf 9445746397716005191840) (lf 3285391))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 828759099802157192) (lf 1679437) (lf 17248936145)) (node (lf 12013707411) (lf 97318390276241) (lf 1794259) (lf 69827243663455)) (node (lf 121506572230797) (lf 4094124083) (lf 15101305051) (lf 3211569)) (node (lf 95119098552453) (lf 565315) (lf 130307497681061) (lf 125353990062096)))) (node (node (node (node (lf 548883) (lf 11274616867) (lf 548883) (lf 548883)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 130857387704518)) (node (node (lf 42333143965709) (lf 15435874371) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 6376005711) (lf 2007267)) (node (lf 12147925125) (lf 1482805) (lf 52232641372183) (lf 141304291852512)) (node (lf 14966841487) (lf 4094124061) (lf 15101321435) (lf 3342663))) (node (node (node (lf 4630585349) (lf 15435874339) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 13356277897) (lf 2056427)) (node (node (lf 11745222791) (lf 139652339056726) (lf 11745222791) (lf 11745222791)) (lf 4228259887) (lf 16040714383) (lf 2039929)) (node (lf 14429905047) (lf 9002857884217955877012) (lf 136904298930391) (lf 3244301)) (node (lf 794657) (lf 103915929829532) (lf 53332690051153) (lf 3293533))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 745539) (lf 16040911055)) (node (node (lf 7674566190327676371080) (lf 16643981419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 15101206733) (lf 16846119099)) (node (lf 12550627475) (lf 855785096552431766) (lf 16846151899) (lf 3211559)) (node (lf 1351717) (lf 17114325167) (lf 1859683) (lf 3187075))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 876591) (lf 5436448781) (lf 15906513073)) (node (lf 12013756563) (lf 797232803100295312) (lf 14698569875) (lf 69827176546366)) (node (lf 6936696433977169445004) (lf 8254906427) (lf 15101304989) (lf 3277107)) (node (lf 125905424130181) (lf 1614019) (lf 1099008066820260004) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 12214255651) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 14430101703) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 5302181903) (lf 2056403)) (node (lf 5838659603) (lf 29140413874196) (lf 51682885550102) (lf 3227907)) (node (lf 999903581619568782) (lf 4094009373) (lf 140202833862863) (lf 3260747))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 14027366537) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 53331750395921) (lf 140754200461496)) (node (lf 17593662603272) (lf 34088551858214) (lf 2040025) (lf 3178773)) (node (lf 15100813457) (lf 4228309039) (lf 53332622934048) (lf 3318163))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 1794253) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 15101206673) (lf 8255152189)) (node (lf 2213753419977885646860) (lf 136901614297257) (lf 9224371956933029675162) (lf 3326247)) (node (lf 55528894308389) (lf 4228259873) (lf 1876069) (lf 10939924496))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 1417379) (lf 14027432133) (lf 130857723101360)) (node (lf 1946329107) (lf 3557187603) (lf 14161584277) (lf 141304358985919)) (node (lf 8117414155484147122316) (lf 16845873339) (lf 1826911) (lf 3309887)) (node (lf 6641602578041397330052) (lf 1613893) (lf 1892455) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 14430036103) (lf 1925227)) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 14027448519) (lf 1728691)) (node (lf 47832446984211) (lf 99517816152213) (lf 999917878962176150) (lf 3318163)) (node (lf 2214830097) (lf 4094074925) (lf 14967070935) (lf 3211601))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (lf 216195324652584968) (lf 114362498449544) (lf 1067481769849749676)) (node (node (lf 2951623176328392572936) (lf 15301697636) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879702695) (lf 1712335) (lf 2056315)) (node (lf 2147647496) (lf 101717107957927) (lf 6241869907) (lf 3326229)) (node (lf 303139) (lf 69823216672815) (lf 141302345474257) (lf 3309933))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 828759099802173604) (lf 1925327) (lf 140203773255855)) (node (lf 5570207763) (lf 11215841098488869093392) (lf 6107619411) (lf 8188035132)) (node (lf 88521223397525) (lf 136351858475176) (lf 6510321741) (lf 3260715)) (node (lf 88253503491431971867082756) (lf 34088887386144) (lf 486445941139456036) (lf 9664225296))) (node (node (node (lf 9731907719) (lf 136351656640566) (lf 9731907719) (lf 9731907719)) (lf 1925295) (lf 15906480325) (lf 1007715)) (node (lf 3556941829) (lf 92484965266054652776169490) (lf 1098999269854691524) (lf 1153061709118554302)) (node (lf 14966595735) (lf 16845856923) (lf 69825498701911) (lf 3227973)) (node (lf 1368103) (lf 1876165) (lf 495453140528414790) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9e19386930661 0xcc608481f1074e 0x1bc246cc3010695 0xa7c0b748db8d82) (w 0x1a0437848dd853a 0x66403484b091bf 0x238616082c50b32 0x1472051c4810145)) (q (w 0x1a1c19d44818b46 0x157c2db48e38c06 0x1cc03b801091cb 0x17c434785f491cf) (w 0xb3e16780b48be3 0x4e22fac69d0c21 0x1a5c37e48e9823a 0x23b6341833891d7))) (q (q (w 0x23be2cc858f08c9 0x92478c6890a25 0x13fc2818047020a 0x1424348850091e7) (w 0x142634b85028a03 0xcaa47ac2f30671 0x5ba12cc32f04b2 0x148a47bc1450206)) (q (w 0x141247cc591082e 0x23f608788fb8802 0xe4c47fc0fd0629 0x1d4e3e387529203) (w 0x17fa481c3590d75 0x14dc43549058ba2 0x24263e88792920f 0xa12485c6a50d69)))) (q (q (q (w 0x169c28f490d879e 0x24461e6834a921f 0x1482489c41d0c25 0x165428f4915883a) (w 0x246634086ec922f 0xfec27f491b8a22 0x247e20f8522923b 0x230414249218b4e)) (q (w 0x248e0e381e503da 0x22c2492c3b90de1 0xad419b49278c2e 0xfec28042b58572) (w 0x24ae17983169253 0x1e6238fc71f0e85 0x9cc22887610f6e 0x18ac32a82848e87))) (q (q (w 0x24be10c834c925b 0x24c608383050655 0x246a499c1070049 0x9224bc4970936) (w 0x1c8c3b1449b883e 0x1a1c2f0476384e6 0x1d063e687409237 0x24d62b5857308c9)) (q (w 0x24de22084770885 0x9249cc2950509 0x148244ec83b113a 0x414280493b883e) (w 0x16e249ec3fb0ae6 0x86c30a493f8afe 0x250e1e282849283 0xffc197869f0a0d))))) (q (q (q (q (w 0x1ada4a2c6ad03da 0xfc424d494786b2 0x252634f834c8937 0x172a3b0c76104e5) (w 0x12a4330494b8b36 0x13bc0a58556929b 0x253e46f85128297 0x25462b083a10dbd)) (q (w 0x24ca479c93511e5 0xbcc18a4933821e 0x254e10d8873126b 0xc624aac5610dbd) (w 0x254c424895783ae 0x139c241846492a7 0x7dc02285050a02 0x17b42f9824b0542))) (q (q (w 0xe4c4a988a507fe 0x22ac0e4885f01fa 0xcba241c6a50d76 0x11e41d684450076) (w 0x119401283fb0a02 0x254e34f84e709d2 0xc144acc54b0d41 0x10041fd802508ca)) (q (w 0x24cc4a985050a06 0xfec08585009267 0x13a423280250ae6 0x24a24a9c8f309ce) (w 0x139c232895b8ae6 0x12cc037844492bb 0x258636086de92bf 0x16aa4b1c3b9066d)))) (q (q (q (w 0x64425389658aa2 0x1f3c3ac49678332 0x25ae1ff85f292d3 0x24413989690e59) (w 0x25a636786a08e5b 0xfec4b6c4cb0889 0x23cc086895c92df 0x89c13a827d1266)) (q (w 0x257634186de9267 0x7241ac83551265 0x24ce35285370d76 0x25c622889090f85) (w 0x73c12049738c92 0x258c341892492eb 0x25e63e6871692ef 0x1e524bdc0110eba))) (q (q (w 0xbcc189497992f2 0x25fe3e6879492fb 0x177a4bcc97908a1 0x15fc28849818cfe) (w 0x26160d885ba9307 0xcda4c3c3b907c1 0xbcc19b49898d0e 0x26360f685ee9317)) (q (w 0xf424c7c1d70bc1 0xf460cc819306f2 0x3ca390c7230e41 0xa741424723860a) (w 0x2364196832b0786 0xc1c35049918602 0x265604284449327 0xa124cbc1d70481)))))) (q (q (q (q (q (w 0x1b0436d4999860e 0x26761dc898a9337 0xc524cfc1af0b6d 0x18f423249a1872a) (w 0xfc433d8675093e 0x19ec14d86729347 0x1a9429586b4934b 0x26a629b86b4934f)) (q (w 0x269431f49ab8d4a 0x93c11349ad8ce6 0x1b3414249af857e 0x26ce1ca83e29363) (w 0x26d62bf811d0a2d 0x26de3ef81b30ff5 0x147a4dcc2d307c5 0x44c09e49bb8b3e))) (q (q (w 0x26fe25985ba937b 0x1b6a4a3c6a7128d 0xe5436f49c18c62 0x1c5c00849c38d82) (w 0x1a8c2f647178e32 0x19ec23d863e8e33 0x6bc09f447b8cea 0x271e0a38194938b)) (q (w 0x25a24e4c0790279 0x1d8c3e549cb89d6 0x273e23986da939b 0x72411089990695) (w 0x274618083289333 0x9ca4e9c2170509 0x1d74139497b92f6 0x27561d887048ebb)))) (q (q (q (w 0x17724ebc6830db5 0x1e5422849d98cfe 0xe9c1d282848f2b 0x277638388d493b7) (w 0x16844efc1490aad 0x6cc06b49e18d96 0x279614e832a93c7 0x16e2077c0ef0619)) (q (w 0xd544e849e7835e 0x27ae0a3838093d3 0x1bc24f6c35511b1 0x1c4400849ef8d06) (w 0x6bc09e47118e26 0x27c608e85148e27 0x145a4f9c1a30b6d 0xf3438249f58226))) (q (q (w 0x21b24fcc57713ef 0x18bc4d849fb8e0e 0x27f62d087049363 0x15dc2db49ff8d96) (w 0x280e1cd86de9403 0x4e2502c1190279 0x7244d74a0781ea 0x19241da89cc935f)) (q (w 0x273637686f10576 0x4f2504c2f30675 0x15642814a0b80de 0x283e3e78746941b) (w 0x1ac1f884191265 0x14dc35d49338c16 0x284e11383551423 0x285635383591421))))) (q (q (q (q (w 0x285e28a86890675 0x24ca50cc40b0be5 0x72450a8a1304fe 0x16da499c6a700d6) (w 0x1a8c2f74a138afe 0x28761ca86dc9437 0x1fe250fc0ff027d 0x21f41ca88f312aa)) (q (w 0x7241f8899d09ca 0x14ac352806b03fe 0x5ca479c4230d82 0x7fc4ce4955828a) (w 0xfc429b8952933b 0x254e352806b0392 0x51c36880ef0d41 0x117425584a70336))) (q (q (w 0xec44a887f912a6 0x145c46d84dd0226 0x21f4439857f1306 0x1b9447986c1133a) (w 0x24cc30581c9081a 0x257418a40ef8d4a 0x1a84178831491e7 0x22024cec4e70d96)) (q (w 0x254a510c0ef0e0e 0x3be077841913ba 0x1034511c11d142d 0x243e089890e944b) (w 0x7fc512841d0ffd 0xe5447f80ef1442 0x2542077ca2105e6 0xbac06949518d82)))) (q (q (q (w 0x289620585009443 0xfec27f85590dbd 0x200a513c6bf0d2e 0x13fc07a83ff12ae) (w 0x289c232854b0a06 0xfc44a987f50a6e 0x1a5c31783950d4a 0x289e077821b0832)) (q (w 0x28a6424857f10ad 0x28ae27483090d41 0x414516c14501e5 0x28c62748309145f) (w 0x27ea519c3c70e09 0x288c42f49fb8afe 0x10340ff80ef10b2 0x3be20e89ab1266))) (q (q (w 0x1fdc2b089fb0b6d 0x217c4348953035e 0x107420c89ab1266 0x227c4bc88e693f7) (w 0x267451488d3107a 0x15f422283fb08ca 0x45c2a3846f0966 0x5742dd85b700de)) (q (w 0x254409f813902b2 0xfc407e85610906 0xd5c20e89330c16 0x10641ca81af01de) (w 0x27ec35285370d76 0x260c383880c82b3 0x289c3ff86a109ba 0x182c206895302b2))))))) (q (q (q (q (q (q (w 0x26ac077833f083a 0x1a9429b86bb0832 0x260c4ee415993f6 0x18bc45586a109ba) (w 0x26ac305840d02b2 0x1aec077833f083a 0x5ca077c6a50a6e 0x3940c941598292)) (q (w 0x120e272851e88df 0xdf61bf837d0d41 0x162422889090f69 0x182e1ba83a88a8f) (w 0x1b3411383c50e09 0x28ca1e2c1c904fa 0xb2405a48e78d9a 0x24ce08985149213))) (q (q (w 0xeb24a8c2dd07c5 0x9e41d74953853a 0x1b0449243ab8756 0x1ad24bcc57f075f) (w 0x22ea4cec6a50a72 0x27764d580ef0e1a 0x27724fdc3f70a01 0xf8a4eec9ab0e0e)) (q (w 0x177a513c39b0342 0x2842519c3170d0e 0x14ac35d4a358d4a 0x17fa51cc6a5146f) (w 0x65a51dc5150d0a 0x2ac06a4a3d8166 0x1a9429a86b8947f 0x1ae62e986128a6b)))) (q (q (q (w 0x1d62520c5910a39 0x78e13981e3141e 0x283e275858b0a39 0x4a4521c4ed0a41) (w 0x291e07a832a948b 0x1df2524c59b0e01 0xd323bec79f0fa2 0x1d0a525c06900d6)) (q (w 0x180a526c6430c8a 0x174c3084a4f8d0a 0xd2c163822a94a3 0x54a529c69f1292) (w 0x21a44774a558a9a 0x156428048ef90ba 0x296635186ba94af 0xcb4195837112a5))) (q (q (w 0x296e05582d092a7 0x145252ec2210691 0x149c2414a4f949e 0x29861fb85e094bf) (w 0x298e01c803b064d 0xb1c1a38067044d 0x24e6160893894cb 0xcb2533c0610c25)) (q (w 0x19ea534c68f0d3a 0x1c840084a6b89aa 0x29b602f834c8e43 0x352537c0ab0331) (w 0x19341154a718152 0x29ce37f83490caa 0x19f24a1c3cb1285 0x7d41964a7589aa))))) (q (q (q (q (w 0xb2c1a44a778d56 0x2364163834c94f3 0x17443004a7b8602 0x27964f2832c94fb) (w 0x236253fc5930a3d 0x136c06b4a819286 0x2a162e886029507 0x12c24c8ca7b1321)) (q (w 0x13542214a87815a 0x2a2e03383489513 0x2a3631c83fd0bd9 0x1bba547c5d30c1d) (w 0x10845444a918d82 0x2a561cd87f89527 0x1c0c38086551361 0x2a661cd8804952f))) (q (q (w 0x1afc19c83b10e01 0x25fc3bf4a9b8d06 0x243454b497f88a2 0x1c02486c64d11ce) (w 0x2a764d88285078e 0x2a7e020829f03f1 0x28a167c4af059d 0x18c48440a38086)) (q (w 0x29960e48a649213 0x8b254fc1c7153d 0x724114422d8392 0xc360e5830c8453) (w 0x1982368c62f0da1 0xfc421446618c56 0x17561fa85d48853 0x89a47cc52d11f1)))) (q (q (q (w 0x72411742278392 0x8ae0e4822a845f 0x7e231fc6290c7d 0x71c0fb41f9838e) (w 0x7ee0e381fa83ef 0x25320fec1c703f9 0x1a9c4f4494d8c56 0x24e60e3893893d3)) (q (w 0x18da29ac70d0a69 0x70410746378c42 0x84e0e08212841f 0xbfa108c1c10421) (w 0xfac27142ff8386 0x104e1f4841289c7 0x77a20ac3e90829 0x188c32541df837e))) (q (q (w 0xfe61f383f88c97 0x782324c6230c91 0x4b449041e1837e 0x25ae354896a9243) (w 0x268a50cc6a91431 0x161424b49a384f6 0x29363118a4c892f 0x42161c2c311c1)) (q (w 0x1c54008471d8e3a 0x4638d80108e2b 0x9ca38dc75904e5 0x1d7c13947598eb6) (w 0x1d6e3b682fe84e7 0xbfa3afc76f05fd 0x1dc417f476b8ed6 0xbfe3b482fe8edb)))))) (q (q (q (q (q (w 0x11423b4c79108a1 0x1e5c228476f8f26 0x1e463cc84508ee3 0x138a228c79b08a1) (w 0x1ea427147938f56 0x1e1e3e7878689c7 0x1c6a3cbc7cf0f65 0x1f3c17f471b8f9e)) (q (w 0x1da63e7876885ff 0x1d22271c7cf09c5 0x1f443dd47498fa2 0x1c563e887148f33) (w 0x1daa3acc7d10eb1 0x1f443b7476b8fa2 0x1c9e3e687268edf 0x1d2a39cc7cd0e71))) (q (q (w 0x1f343a8474b8f9a 0x1dfe3e6877e8ea3 0x1d6a3c5c7cd0f15 0x1f1c3c0475b8f9a) (w 0x1e6e3e387a28f03 0x9ca008c7c70021 0x1f1c3b842738f8e 0x1ca63db87288ee3)) (q (w 0x1cf2399c7b70e65 0x1edc3a2473d8f6e 0x1e0e3db87828e8b 0x1e923c6c7b70f19) (w 0x1edc3d747a38f6e 0x1c763db871c8f4b 0x1cd23c8c7b70f21 0x1de43ab47358ef2)))) (q (q (q (w 0x1cae3bc872a8eaf 0x1cc239fc7790e7d 0x226401247318ef2 0x116e22d80248ef3) (w 0x921f9c3f30049 0x207401243ef87de 0x1eae44b80248f53 0x921f2c3e50049)) (q (w 0xfd401243f187e2 0x115622a802487eb 0x92230c4610049 0x223401247af908e) (w 0x1ede45080248f67 0x923ddc8850049 0x224401247c790e2 0x1f3e44480248f9b))) (q (q (w 0x923e8c85d0049 0x1ff401247e18fc2 0x8e0118464804b 0x11923fec82108c9) (w 0x7c23240198032 0x119641b87fc803f 0x17523bcc8370ef1 0x6f43d445d5839a)) (q (w 0x1eae41a87aa8f53 0xfd21f2c81f07c9 0x20443d743f5839a 0x1ece41687b28f5f) (w 0x1eea3dbc83f0f6d 0x20643e347bb904a 0x1f3641887cc8f8f 0x1f423e7c8290f9d))))) (q (q (q (q (w 0x1f5c3f047d1902a 0x963f980248faf 0x28ca3f0c999069d 0x75c2f247fd83ae) (w 0x75c48d8312903b 0xbdc17a897a9043 0xc6418a81d5106b 0x13541ff8444908f)) (q (w 0x279401d81f890bb 0x8c44e4871865a 0x22164688019003e 0x7a444c21b0c25) (w 0xcaa446c58d0b2e 0x1a6436689e5075a 0xa3423987429123 0x225e2ef85e10c42))) (q (q (w 0x224244cc1eb0659 0xe6c3fb48918d1a 0x130c2e148a1872a 0x19342fa48e18b2e) (w 0x26661fb85dc9237 0x1934519c21b0c21 0x2a8e2ac85b69543 0x2492552c3f70a0d)) (q (w 0x14a42824aa78d92 0x2aae02283289553 0x1b6a556c77b07f1 0x25ea557c5df0cfe) (w 0x1c5a4bdc2030412 0x3ec09f4ab1822a 0x2ad61038a7c9567 0x91255bc30313d5)))) (q (q (q (w 0x90255cc13d066a 0x3ca55dc1c1037e 0x2afe2768abd824e 0x2b060818145060a) (w 0x454561c2fb0671 0x2b1e3448338958b 0x1cea564c5a70e09 0x14a428140118022)) (q (w 0x180a566c10d1597 0x2b462e88acf840e 0x2b4e083810f07c9 0x120256ac10d0a05) (w 0x43c2814481882e 0x2b6607b871c95af 0x147a56dc683066d 0x81419d4add8226))) (q (q (w 0x6400f87b695bf 0x21406b4ae191aa 0x1fc5384ae3812a 0x2a404b80cc94e3) (w 0x2b9e2ef88c495cb 0x6fc0e285df1055 0x2ac608c8ab095d3 0x70c19d852915b9)) (q (w 0x247a56ec4e50382 0x189c36e4aeb825a 0x3d42814aed8c42 0x2bc631386da95df) (w 0x2bce36f86c30a8d 0x4b449d4af592c2 0x2be603b83f895ef 0x1b7a57dc2470bca)))))))) (q (q (q (q (q (q (q (w 0xe3e1c78afd8d8a 0x2bfe5718a711139 0x221247ec6ad11f9 0x140c240856b0ae6) (w 0x1ab408684e50a52 0x49c096889c9603 0x2b362728acc9607 0x15844058b058d5a)) (q (w 0xac43774b078ab2 0x3d409f4b09855e 0xcbc180835e9617 0x1541214b0d864e) (w 0x2c22587c073027a 0x2b6e15782ad15b6 0x1792588c71b0ec9 0x1da43ce4b13806a))) (q (q (w 0x107428e479d8976 0xfe43908784962b 0x2c5e1f380350f0b 0x2c6627285290a3d) (w 0xcea52dc3c914b5 0x4fa58dc13d046e 0x18942ef4b1d806a 0x2c863ad875c963f)) (q (w 0x19243774b2386d6 0x2c9e3438602964b 0x2ca615782ad0679 0x19e2578c62115e1) (w 0x1c3c595c6ef0c82 0x1b0437282d307a6 0x1b044b086db0c62 0x2cb62dd84b30b5a)))) (q (q (q (w 0x18d4597c28b0dc5 0x1d843d184ba9663 0x2cd61c48afc9667 0x1b6a59bc64d0ced) (w 0x11a6319846913b2 0x11a42478af11665 0x12ea599cb350b76 0x7142f083f90efa)) (q (w 0xb545998005037e 0x16ec234848f1662 0x440804005835e 0x1616e80048023) (w 0x267a3bec1cf1619 0x15c3014005800a 0xac41568a7c80af 0x2ce62e885de9663))) (q (q (w 0x2cee24984990bfd 0x15a58ec0771639 0x193433d405780aa 0x2cfe2e885dc967b) (w 0x1792589c1d91625 0x2b2a5a0c47108ea 0x1f0c5924b4389ca 0x18943a1876f076a)) (q (w 0x2d042ef8b390cfe 0x189c31186ec964b 0x2d0e3568b42968b 0x2d1e1da86c90de1) (w 0x1a1c17d8b170bc1 0x2d045878b1b0272 0x2d2e26c86769693 0x10743074b4d8c9a))))) (q (q (q (q (w 0x15a5a8c64d169f 0x136421f4b538ba2 0x16e424886ec96ab 0x188458f4b578b02) (w 0x18d414586dc963f 0x189417f868a96b3 0x1cdc271876904e2 0x36c00881010232)) (q (w 0x8ec0ec813d027e 0x2d6e1da83dc85ff 0x2c7c59287430db2 0xc3c0d78b5705fe) (w 0x2c242b0855b0abe 0x1fea17fc6c116b2 0x4345524b25960a 0x1784552c6ad09ca))) (q (q (w 0x2d660df81c50fe2 0x176636985d90d15 0x16e24ecc9d90db9 0x276a2c4c5890976) (w 0xdac2ec4b5d8442 0x1c6c1c483dd13b2 0x157c1fc8589089a 0x15642b08b590ab6)) (q (w 0x138c3c0879b0f2e 0x36c08087370e76 0xb7416a813d027e 0xa2411d81d9035e) (w 0x2d6417f855b061e 0x11362ac8561164a 0xfba271c0db0021 0x1b642f245898092)))) (q (q (q (w 0x1dec1e083f907ba 0x2c7c3ac871b0ee6 0x1e062728ad48e77 0x16e438784b30cf9) (w 0x16b458c85770b4e 0xe2436286dd0c62 0x15845ac855f0e76 0x1cee08981af0ab2)) (q (w 0x84c3aa871f0245 0x2c7412185e10ba2 0x2c3c39d800300ee 0x3d45a1471f835e) (w 0x156438f873b8272 0xecc19b471f835e 0x17843b082370d0e 0x138c3c2871d027e))) (q (q (w 0x45416c82d5163e 0xcd436c83dc8f0b 0x1dc58e82430bca 0x2c3c38f8b490f0a) (w 0xc3c0d782d505b2 0x2d6417f855f05a6 0x11342ac8561164a 0x2c144014005800a)) (q (w 0xbfe2ac80050ac2 0x140c20f81070f65 0x1394294852111fa 0x3d456543358226) (w 0xcba226c4e50272 0x2a7c4f1471f81ea 0x1e5e0398a048f0b 0x4a43d9852911f9)))))) (q (q (q (q (q (w 0x1e6e58c84e50262 0x2c624f1c0330485 0x1dc38e4a058226 0x281458d813d05f6) (w 0x222c41588bf0ec2 0xe241ee4a058f2e 0x21dc5028acb8766 0xb6416a81af0f36)) (q (w 0x1e6e0d785b70aee 0x64011801f0f65 0x2c3e1468b2e940b 0x1600282ff0f35) (w 0x1d643b98b570781 0xf841b28abb0e86 0x193438242ff87c6 0x2c6e2bb8b188f37))) (q (q (w 0x2c3258ec5a71631 0x20343568b2f821a 0x9040e78b1d1687 0x44c17f83bb0566) (w 0xf841f183830462 0xbfe1f183990e76 0x18944038aa50bb9 0x158436c86d705fe)) (q (w 0xf8c2ac855f0ab6 0x76403b824685ff 0x158459282fe8e77 0x14a427f42ff8ab2) (w 0x13942948914954b 0x45411a833a9693 0x1dec38e8afb05f6 0x1cec55d871b0ec2)))) (q (q (q (w 0x1ab40e78b2e95f7 0x2c9457d8b1f100e 0x157c2b086d90732 0xedc1c185590462) (w 0xd9417f87971572 0xbfe00283e307c2 0x185257dcb050ff1 0x3d43be4b1f8c9a)) (q (w 0x141a3bec13f048e 0xbfa592c4e5021a 0x71c2c442ff835e 0x2cbe09783508b13) (w 0x2d6608985770a45 0x1bc23bec2310ef9 0x4bc1af4b5f8b02 0x44c09c80f5064e))) (q (q (w 0x9040e78b43163a 0xe643ac83bb0566 0xf8c1f08b350706 0x145788abb0462) (w 0x123c23484bb0f3e 0x1e7e17f85bb0b6e 0x1e7c5a1c39b07c5 0x48a3cfc079000a)) (q (w 0x2ae4159875d0e82 0x2bc455d83e1166a 0x4fc06d824500aa 0x48e12381d3027a) (w 0x74e17f80050f3e 0x15d217fc6c90ddd 0x34a3a0c50508fa 0x74a3cfc0ad098e))))) (q (q (q (q (w 0xcd422641d3835e 0x4b43d943358d5a 0x2d860d78334889b 0x44c5b1c1ff06a1) (w 0x4f412288770d26 0x1df61d88ab90efa 0x7c55cc02307e1 0x15cc47e84810a3a)) (q (w 0x200c27285290ad6 0x15dc460882d1686 0x6bc5b085590b6e 0x78a5b0c1d3000a) (w 0x1dc0ff8241051e 0xc04097877d06a2 0x23141dc83bb10ee 0xf841d8836516c2))) (q (q (w 0xc3c0d783e30706 0x74c41588bf000a 0x1e443df8636800b 0x78e3e5864883a7) (w 0x13645718a710f65 0x1430e83348efb 0x14a4500851c866b 0x6cc3be4a0189ca)) (q (w 0xcd42ac8a008efb 0x187430d88bd083a 0x141a002c1af000a 0xcd634d85cf1332) (w 0x1dec36e83890e35 0x17942ef83f90cfe 0xb6416a80770476 0x2c345ae88729333)))) (q (q (q (w 0x2c4c27181cf0232 0x266409e813f0486 0x18c419a861103fe 0x8c4187864d0cee) (w 0x220c41188251156 0x1ffc08686ad1152 0xb743f184d905a6 0x2c5c0ec85e08233)) (q (w 0x4fc02b80db09c6 0x25fa02bc5d1027a 0x2a1453e83f9092a 0x1dc11d82370bc2) (w 0x46445385d100ae 0x22a44418823061e 0x193430840578c3a 0x90445381ff0233))) (q (q (w 0x2c3419a81cf1672 0x15c1f183830db2 0x157c2ad87ff021a 0x1ab430e82310ac2) (w 0xb5416c8b3280af 0x8de30e85b705ba 0x43415989751619 0xe6403c87ff1666)) (q (w 0xf840918b430706 0x16dc091c23707c6 0x1874411823100ae 0xe245ad40578d5a) (w 0xb5416c8760846f 0xe641dd8742866b 0xcd41f1897f87c2 0x156c5ab8791046e))))))) (q (q (q (q (q (q (w 0x220c41186c10abe 0xeec1f049999152 0x11a4596897e9403 0x220c4118961166a) (w 0x15ec2dd848f1152 0x14452861d0b6e 0x1944110861092ff 0x22bc4cc897e9627)) (q (w 0x15e00288a500ae 0x16dc41182310245 0x15c2ac86ad0c3a 0x1eea002c005114a) (w 0x22ac0118019003e 0x160d7800480af 0x48e0028b071159 0x2b044bfc1b315fd))) (q (q (w 0xb743f682d309b2 0x2bfe31986e29333 0x1dd41e04b2d8736 0x149434d860e8eeb) (w 0x22b2599c41d0c9a 0x202a5adc8d71602 0x1b6a5a1cb5b1686 0x4bc58d4b5b8c66)) (q (w 0x16dc456887f1637 0x202a091c0050246 0x2bca5aec5611602 0xe6c2dd848f165a) (w 0x226c46789991016 0x22b446b8b5d115a 0x145a180051186 0x26645ae85b69333)))) (q (q (q (w 0x266600288ad11ae 0xb5416c8b5b0e85 0x1b042c0857b07c2 0x2494579cb350772) (w 0x48c4cc86c1160e 0x230c44d88cf1072 0x1c12002c005115a 0x183c53281238d2a)) (q (w 0x10743268b1f1666 0x1482532c5a71333 0x2212583c41f0262 0x14842ce805d126e) (w 0x107c27284810a3a 0x2d0e5a38742965b 0xa2c2ef867f0dc1 0x17825a3c28d0512))) (q (q (w 0x139458a4b5b8ba2 0x19043764b158a52 0x2d8620e844296bb 0x2d9625f84cb1109) (w 0x236a002c1af0009 0x16da579c3b915e6 0x194430a4b67891e 0x2dae00f858896d3)) (q (w 0x193437e86950c21 0x1a543074b6d8e0e 0x3bc5b8c6fd16df 0x2db63838b6d0c9a) (w 0x2a5a5b9c64114f9 0x15845014b75879e 0x16042bd87949407 0x193c20c861496ef))))) (q (q (q (q (w 0x23540118ae096f3 0x1394295850295c3 0x2df638389a696f7 0x2b425bfc5a7113d) (w 0x4bc4884ad18c32 0x16ea5c1c3011703 0x15842db44b7896e 0x72c0e38328970b)) (q (w 0x2e262068524970f 0x2e2e086810f0049 0x107c55c4b8d825a 0x1b045014ab9882e) (w 0x2e4617280d2971f 0x1414011801f07dd 0x2064086856b0ae6 0x13943fc887d15f6))) (q (q (w 0x2e561cd83dc9727 0x23f25cbc10707e1 0x1c1c0024b9989ca 0x105c2d2851c9737) (w 0x15441fd8ab8973b 0x3cc2828b190a42 0x13941828107024e 0x2bdc3e34b9f9732)) (q (w 0x21f42728b99173e 0x1fc2214ba19032 0xfec23283ee9747 0x167c0938b8d0a0a) (w 0x2e745cc851d0a42 0x41c5c54b8d89ca 0xfc42b584649717 0x20245cf4ba5804a)))) (q (q (q (w 0x2e925d3c0211582 0x2e2c2828b7b07f6 0x13945ce8b99171a 0x2e363538531174e) (w 0x15d25d3cb8f0f6d 0x2dec58c855108b2 0x41c09380f3173e 0x16b45d38021060a)) (q (w 0x2e340aa8b990d4e 0x2e3629884e515ee 0x2e7e26c80850885 0x184c30782cb044d) (w 0x1fc26c8442974f 0x145cd8b8c9753 0x23242b58022971b 0x18b42ea4b9b900a))) (q (q (w 0x110c01e843a8bab 0x2eb608385049757 0x1ad2555caab0655 0x143538531171a) (w 0x2ebe2a586d0971b 0x26b25d8c6c10dd9 0x2640bc49ad8ca6 0xb9405580d29767)) (q (w 0x19541e786fe976b 0x29761e48a5c976f 0x2ee608689db0655 0x21cc5ddc3551469) (w 0x26a25decb8d000a 0x1435389a98e0e 0xfcc20d8056977f 0x2f0641284e909ce)))))) (q (q (q (q (q (w 0x104c5bc8ad1114d 0x1dbc221878900be 0x2f04026848b097e 0xfec20087bb00ae) (w 0x140c28084e909ce 0x220c2ac855f0ab6 0x14dc0868af31152 0x220c41180050d4e)) (q (w 0x1b0450187ff1152 0x2e345de81af114a 0x165c68bbf115e 0x1fd2568c7070d69) (w 0x123c2a347818f02 0x2e361cc83e295e7 0x2c6c2db4b47968e 0x14a45d04b1b86be))) (q (q (w 0x1c7a5dec3531743 0xec41ee81390706 0x193459987050226 0x2c6e5de8b1a8e3f) (w 0x2bec1a985290f01 0x1458d85590ac2 0x2bee59883e08f03 0x1d2c0ef4b1b876e)) (q (w 0x8741304bbd8066 0x2cee59d85b8977f 0x14745cd80691749 0x2c5458c85730902) (w 0x55427285291732 0x2e6e56685b70aee 0x10343e5864b0bfd 0x14a456e851d0ec6)))) (q (q (q (w 0x1642094add89ca 0x174458d8adc9783 0x2d1c2bb8b3515e2 0x223c54c8af495bb) (w 0x1a7438f4b1b95e2 0x2c7c307824b0d2a 0x2ae238fc41d0c9a 0x2b3428e85730ad6)) (q (w 0x2d1e27285291732 0x2b745e1c82d1182 0x16dc2bb86e51736 0x22f42348b1a9737) (w 0x1b8c2368af49637 0x2b7444588030736 0x2bc43728b9b1636 0x16dc2bb871f0b76))) (q (q (w 0x23244188b4695eb 0x2f0a5a3c5771637 0x2d1e2bb8b470c2e 0x1b8c36186330a8d) (w 0x223c54c8b9b8dbe 0x151a5e2caf1117a 0x1b7c37186c308da 0x185c44588030736)) (q (w 0x1c7c57a8b47178a 0x2bc42dd85b70aee 0x1c7e58085478dca 0x226c46786e51735) (w 0x1c7c405839b1186 0x16b438785b70a8e 0x151e3c0833306be 0xb7a38fcb670b75))))) (q (q (q (q (w 0x1bc13047819622 0xedc105833695eb 0x2ac4106833a9623 0x2f1e3b0875d0e3a) (w 0x17fa2a3c71f0a8d 0x2cec5e4c491091a 0x140c4878a069677 0x151c2ac84e50a52)) (q (w 0x151e0d785ad0e1e 0x210a487c5591599 0x2d1c56e4bcb9706 0x16dc2bb8999109e) (w 0x1442686e50e3e 0x16b43878bcb121e 0x266600288550a8e 0x16ec361863315e5))) (q (q (w 0x15842db86df0dc6 0x21344cc87f50736 0x1b940028851108a 0x29f24ccc5ad0e1e) (w 0xdc0694af38c96 0x276c523403781aa 0x85c34e862d0272 0x2c7c30781130392)) (q (w 0x291e20e864d1666 0x1a45c981291749 0x2c64240851d0ae6 0x13942948b99159a) (w 0x2b362db857702aa 0x2c6a5c9c2db07c5 0x2f0c2db857715ba 0x16dc2bb8a47168e)))) (q (q (q (w 0x243c3728acd0e3e 0x18c4371490f9602 0x2f1430b8adc948f 0x1c7c2db8577162a) (w 0x1c7e3728b831742 0x7c566c59d0a39 0x140c1fd8b8b083e 0x1394294848109fe)) (q (w 0x2b762ac85611012 0x107c580c1270f65 0x14a45cc8b190a3a 0x2b742db857709ca) (w 0x16da38fcadd0e3e 0x233c56e8b671736 0x1c3c372839b1136 0x230c2dd880b0b5a))) (q (q (w 0x26644878add0e3e 0x151e2d6870f0a8e 0x151a38fc29103bd 0x19343074547835e) (w 0x183c4ee8610921f 0xdec36849998dca 0xffc0fc46f78dee 0x2c6e29b86bc95bb)) (q (w 0xfc242816d0149 0x5b606780d50532 0x1412242c4a70851 0x15dc2884b478d4a) (w 0x1b8631986e096cf 0x8aa533c05f14cd 0xb2e03582cb0c1a 0x2b72306c57715d5))))))))) (q (q (q (q (q (q (q (q (w 0x25c06b4add8802 0x2e6e27385069707 0x2e8631d81f30bdd 0x2e9630780ef0c21) (w 0x29e25e1c5d30e31 0x4ac3d74a79859a 0x13942904bc5824a 0x2f3656e85009797)) (q (w 0x41c3d74bcf8a6e 0x89435c4bd1821e 0xc0454589ec97a7 0x2a2e033822a93db) (w 0x10ea24bc4970939 0x13fa24ec531083a 0xffc27f4bd589ca 0x14cc5e64bd78a66))) (q (q (w 0x8aa5ecc32d179b 0x4c45e54bdb857e 0x5fc0c3817097bb 0x156c2bc85b682ff) (w 0xe6458783e297bf 0x7040e18336961f 0xfac1f489f097c3 0x2f962e986a097c7)) (q (w 0x1a2a5f3c1a10271 0x11c2814be98d82 0x2fb63528beb89fe 0xf925f7c1490ff5) (w 0x154428f80eb17da 0x2fc629885530a9a 0x2fce0d180fd0271 0x220a5fac1af0271)))) (q (q (q (w 0x21bc5f88bf797c6 0x2fe61cd896097e3 0x193444786170bfd 0x1b0444f86fd0c82) (w 0xfb41f583e90d16 0x11c0884bfb9116 0x154c28184ff01ca 0x27c44414bfd8a9a)) (q (w 0x30062938bf697ff 0x300e08584010a01 0x2ffa5fec14917f9 0x30161f583e90a52) (w 0x17125f7c1a917dd 0x135c2e24c07836e 0x302e26d85c89813 0x15442aa86a917f5))) (q (q (w 0x227c385886f05e6 0xfac179868b0d82 0x2fc444d886f07da 0x1554356885a8aab) (w 0x300456b8bfc8aab 0x1554437854d0aa6 0x1cb22aac15107ca 0xf8c1db80bb8176)) (q (w 0x56c59a8b0f07ba 0x1fec2b0839b0b76 0x15544438bef0292 0x111c00388931036) (w 0xf8a2aac14110de 0x16ec0ad8b0f0176 0x206c2b081a90736 0x2ee22380071126))))) (q (q (q (q (w 0x192c303879b111d 0x227c1f6844907d2 0x206c16d87630f96 0x1064307415b9126) (w 0x1782396c659088f 0x193437e4ad78c3a 0xfac1f4898297df 0xfac179868a97e3)) (q (w 0x165c3814bfb87da 0x641f24bfd8ca6 0x303e2618c0d8046 0x1412608cbf90ff5) (w 0x12940cc4c1387fe 0xf9c0eb8ad6894b 0xa840fb4ad787da 0xfb41f48ace982b))) (q (q (w 0x303e2678c0e982f 0x110260cc59b0e05 0x16a43814c1b883a 0x61c48a4c1d8ca6) (w 0x185c4478529162a 0x42c1f2418789ca 0xbcc47f4c1f81ca 0x30863fd88ff8736)) (q (w 0x1414075840b07c9 0x13944438c0114fe 0xee41d9889f0176 0x1aac56983dd076e) (w 0x6841cd8c2110b6 0x2f8c44181410ff6 0xf942058aa89847 0x1aa42728c1f028a)))) (q (q (q (w 0x308e5f188831846 0x97a612c5291105 0x2a6c38281ff0cd2 0x147c08981850676) (w 0x73c44f8b7f184a 0xc4c35f86c1108a 0x13940c3868b1042 0x216c1ae82f3072a)) (q (w 0x1abc1f683e707d6 0x308c4458be31106 0x2e64441418790de 0x61e437818717c6) (w 0x220a54dc4d50b89 0x14a40c34c238a5a 0x61e4378be31106 0x220c2ca8c010a3d))) (q (q (w 0x3c607580f117c6 0xf7459a83b70175 0x5143fd839b0ac2 0xf940788887035e) (w 0x2ee4378141030e 0x17c2078c5d312d5 0x3d45fa414187fe 0x30065f18004830f)) (q (w 0x2fda612c3b907b5 0x105c2904c278a5e 0x30ae295851e9853 0xf72616cbf1110d) (w 0x11f42824c2f8772 0x2dec29587409863 0x140a619c6a509ca 0x1d042814c319862)))))) (q (q (q (q (q (w 0x2b4c6198bf68e83 0x30ce3fd88ff10b6 0x23ea61ac1850e01 0x30cc1f28c1f0d4a) (w 0x21bc2aa80bb1136 0x307c2728bfe983f 0x14dc43783eb07d2 0x30cc0a280bb1136)) (q (w 0x2ec44d855510de 0x307e1ca83dc97ff 0x16ea619c39b0ff5 0xb741f04c37835e) (w 0x30ee20e89369873 0x303a61ec6410bfd 0xde43804c0f912a 0x1b045fd437f86fe))) (q (q (w 0x31061d7889e987f 0x1ad2621c5770b36 0x15646084c458d46 0x1c342e585c302c2) (w 0x5866078c430a72 0x220a608c3b90ddd 0x5845ff4c47883a 0x21bc05d889b0aaa)) (q (w 0x29fc2c98c3482c3 0x1ad4346869117ee 0x58444f870910de 0x309c05d889b17fe) (w 0x2ec44d8bff10de 0x5860db85ca8177 0x155628e80690a3d 0x1552384c4250a45)))) (q (q (q (w 0x2dfa5ffc4e50a56 0x7a5bfc577075e 0x148429184a109d6 0x19c2988443126e) (w 0x1c3435a4c2780be 0x184a297c52f186b 0x19c2904c27984e 0x312e1dc83389893)) (q (w 0x47419c4c4d85e6 0x31461ff85ec989f 0x1bca629c2ed0cf5 0x2f8c4374c558772) (w 0x304e3548c1298af 0x140a62cc4bf0889 0x2a922a9c5530a9a 0x15645f1888309ca))) (q (q (w 0x16945754aa58b6e 0x2f8c58c888298b7 0x2f8c441812d16fe 0x35205dc86f0176) (w 0x315c61142c38586 0x317634b85549847 0xf7248fc595123d 0x31861cd8c5f8342)) (q (w 0x318e2ca852d15d5 0x10ec274806107e5 0xffc5eb896b0076 0x319640f84d510ba) (w 0x3192633c079027d 0x3102632c6ab1846 0x17142e685770e16 0x303e00f8c0e9883))))) (q (q (q (q (w 0x1fea634c3ff0a01 0x1a6c5eb4c6b836a 0xa12632c6ab18ca 0xba4171871b06c6) (w 0xadc0ef86770e8e 0x180c31882910c82 0x21142f085dd0bfe 0x2d844478617182e)) (q (w 0x207c1f48be31106 0x1c449881b112a 0x135418783ed07ce 0x31b62748502800f) (w 0x31be1f286ad15a6 0x222c003803d0102 0x31c64378c2318ca 0x44c44184e51229))) (q (q (w 0x305c447813d13e2 0x1bc63888450c3a 0x222c1f583e9000e 0x1354620819d18ca) (w 0x311a003c86f1846 0x305c447843b13e2 0xfac1f488450c3a 0x21c6374c1789aa)) (q (w 0x1c60b84450102 0x222c611886f09aa 0x1afc524400798ca 0x258436f83b1113e) (w 0x17040ce839b07ba 0x1c2ac856f0ff6 0x303600f8c0c982f 0x303a620c1a507c5)))) (q (q (q (w 0x303e23c84c3112a 0x1b0436f856f1865 0x30ce2ac870b113e 0xfa42888b7f1105) (w 0x30cc2e5857707d6 0x308c4378567181e 0x3032003cc17000e 0x13a46094c0d912a)) (q (w 0x305e2e985f2981f 0x28a619c5990b89 0x14040b981710546 0xc542e280f509ae) (w 0x308c05d83951886 0x1c42d886f05e6 0x3032051c1b50ade 0x3082611c5990b1e))) (q (q (w 0x21bc003885b0146 0xfb41f58be8800f 0x15c40da85c48147 0x1c386889a97d3) (w 0x30842b685c29843 0x3132610c86f1886 0x166c0b04c43823a 0x25841cd8c6a82c3)) (q (w 0x311e3538ad1113e 0x2b4461fcc3f113d 0x216c003889b0d4a 0x172c2ac8c4710de) (w 0x226c6108c230b86 0x1c44d870d000e 0x1c44d853909aa 0x30861ca86e2800f))))))) (q (q (q (q (q (q (w 0x2e9a611c3950625 0x174c613c41d184e 0x304c57b8ad2988f 0xd64422800509ca) (w 0x1c44386a70d76 0x30fa632c5310a16 0x319442d89a70e0e 0x315c44149a790de)) (q (w 0x26406b49a7934e 0x30145cc4c3f89a6 0x206c3c04c5790de 0xc1455e47819126) (w 0x2ec5698c5707ca 0x31742ab4abd89ca 0x16e460685590aee 0x110c25984bf0b76))) (q (q (w 0x301420f8081126e 0x21bc00388870176 0x1c44381af09ca 0x15dc2aa40bb957a) (w 0x300460283ff154a 0x6bc43780bb108a 0x13943568007110e 0x2ee4378bf7157a)) (q (w 0x97c3c081ff02b5 0xedc16981cf0512 0xf741f183130762 0xe5436086c516fe) (w 0x2fec35f835d035e 0x1c4438be31106 0x269c05d885b05e6 0x24d2003c23110de)))) (q (q (q (w 0x304c1ca815b81ea 0x211456b888b0a52 0x2f8c44184e5000e 0x226c43780bb10b6) (w 0x257c2dd4007934e 0xffc21d40bb827e 0x21be20b84bf0f03 0x257e1d881a907b9)) (q (w 0x2f524d3c4210c1d 0x13ac4dd4aa587fe 0x2af6275851e9377 0x1a6c2f98c150bd9) (w 0x13542224b7f8d22 0x2fde1e6835097ab 0x1f825fdc3b107b5 0x1c44a881f1286))) (q (q (w 0x1a2c17883509803 0xfb41f583b10dd2 0xadc32546e9800e 0xec416983da980b) (w 0xc04355832c981b 0x315e2c986fc982b 0x7da632c7510425 0xc241f24c6b853e)) (q (w 0x22240f783510842 0xa8460083610496 0x1c2e985f30bda 0x31be1788c229803) (w 0xd2c1a8824b06c1 0xc3c2f981cf18de 0x7fc3034c71800e 0x1a7438283510c82))))) (q (q (q (q (w 0x1c1f683e90d2a 0xf34600888f18e2 0x1c4c1889f07fe 0x14442bb8113061e) (w 0x220c1f483eb0a2a 0x14cc4434c018d52 0x30063578c0118e3 0x227c1e6891b06a1)) (q (w 0x86c29988871306 0xfac28a8113000e 0x31ce56b884507d2 0x1a2c09a836f07b9) (w 0x1d641c282f5062a 0xadc0ed820f0e9e 0x185c54285ff0bc2 0x222c56b8c73111e))) (q (q (w 0xfac1f485151802 0xf9c00688931036 0x220c003833307da 0x1b9c4fb889e9803) (w 0x19042bb80070d7e 0xf741b38b208dcf 0x3c449881b1646 0xf0240dc0070666)) (q (w 0x83c16c83e10dd2 0x1d7c3b587530ee6 0x3c006881b04d2 0xadc0ff80070666) (w 0x1ba40d78c708dd3 0x17fc30186e70d16 0x44c1f683eb07d2 0x227c2bf8c708dcf)))) (q (q (q (w 0x186c42283531222 0x145428881130dce 0xc0444183eb07d2 0x1b9e0038c0110b6) (w 0x1ba64418bf118e1 0x26c41f2814f0701 0x7cc0fa8321050a 0x225440f85d312d6)) (q (w 0x1d4e00383cd0602 0xb4c16e8b4d0fbd 0x18c4586838307c6 0x18742f085dd039e) (w 0x221c0d787531116 0x2114356853315a6 0x2fdc1a98221044a 0x1ba444f83cd0696))) (q (q (w 0x1abc1f683e70226 0x1c600885b0602 0xfa428a86e7111e 0xcaa373c88307d6) (w 0x14a437346e986a6 0xd4c0f68c148dcf 0x114c26189ac8ea7 0x23c419d476b8e16)) (q (w 0x207e1e38ab69037 0xb9414289b113b6 0x18421449ad85d6 0x2ade21d84450952) (w 0x2b4e23a853d08a1 0xef61de83bf0e85 0x83a590c04903ed 0x2d362ff8603056e)))))) (q (q (q (q (q (w 0x1c8a543c4c1150d 0x11ba600c4e9020e 0xde40a9446f81c6 0x12f4264801e86f3) (w 0x4744788338982b 0x39c18e830c98e3 0xc7641a8314861b 0x2b3241ac6a91549)) (q (w 0x15b448e4aa589d6 0x9d413e83a8923b 0xcec02c85148753 0x15fc4a74acd8242) (w 0x47419d494f8772 0x31d64b1883c98e7 0x31de0df81c31845 0x185c40787531055))) (q (q (w 0x14dc2814c798c36 0x31f609587a898f7 0x226263fc55912c1 0x24ba44cc6ad021e) (w 0x14a45cc492f8262 0x3206097834c9733 0x320e3f883b118c1 0x32161a988d90206)) (q (w 0x32143d481091905 0xc041a688d90432 0xe41314c8386a6 0xd4c1a38c7d03d6) (w 0x2f9c3f84c8581c6 0xd2403387a90212 0x320c08980e3190a 0x320e07a83530602)))) (q (q (q (w 0x854642c3c9069d 0x209c2998502990f 0x1a2c2ac856109ba 0x276c3f886c112c2) (w 0x71441981bd0386 0x49463e4c898706 0x322410a83c9069e 0x1ab4195832d03d6)) (q (w 0x31f664183530602 0x49409588990f51 0xc0463e883d1222 0x8845284c7d86a6) (w 0x1bc206806c94a3 0x44c057813f0c06 0x87c0e281c10272 0x41c3f887a90342))) (q (q (w 0x186c07a810f021a 0x31f44078bbb1072 0x20ac31885de815f 0x194426c8a510cee) (w 0x2aec16982dd0faa 0x2942641c1c5037e 0x320c30e882b0ca2 0x20e40578c83905e)) (q (w 0x2be63e880f1776 0x192c209878b0f89 0x1b943018601092a 0x9ac0e2800b0382) (w 0x203c5dd88390c36 0x14b4387400b98fa 0x2e005882e84d7 0x18c459c83ff1055))))) (q (q (q (q (w 0x1f5426c8677087e 0xb74037840d0c82 0x90c301860105a6 0x7140df81c11576) (w 0x31f44078c791913 0x320c5dd8839015e 0x31f44078bbb1072 0x31e60978524815f)) (q (w 0x1a2c37684dd0aee 0x183c41e86410d82 0x7140e1841d16a2 0x20bc30e882b0ba6) (w 0x15644e04c838c36 0xffc5eb8c8b8bda 0x1bb426e857f104e 0x193441e86c10d16))) (q (q (w 0x174c0e281c30c82 0xa143678022991b 0x7d40f986390f52 0x6f41ff896b0bda) (w 0x89435580af1066 0x174c30784190c22 0x186c417861d1056 0x31f44078bbb1072)) (q (w 0x15dc4fb883c8f53 0x137434585110d82 0x183c20687a90d42 0x174c0e281c3191a) (w 0x320c411861b105e 0x203c30e882b0d56 0xc045dd883918fa 0x246648c85128f53)))) (q (q (q (w 0xfdc1ff85e11055 0x7140df8533088a 0x1934387867c9907 0x1f5426c8c8f8cee) (w 0x6fc0e0824300f2 0x32244178abb05a6 0x2eec63e880f0f52 0x1f5403784d91906)) (q (w 0x6fc0e0824300f2 0x324663e880f0f52 0x192425d87a30f91 0x16dc23586ed16ae) (w 0x324e2bf81af0b72 0x320c35089b10e1d 0x20f2641c1bd09ba 0x14443608577078a))) (q (q (w 0x10342108c830d16 0x323433d860f0c22 0x1aac31d85d3050a 0x322441784d915d2) (w 0x6f40e18c910c62 0x2bc18081c51066 0x1f540378abb05a6 0x7045dd824300f2)) (q (w 0x31f440787a9037e 0x2c2e98b50815f 0x2bc41186c1107a 0x2e3d4863115d2) (w 0x15641cd8b050fe1 0x18c400586db0dba 0x9aa005c0af1046 0x6f62e98b6116a2)))))))) (q (q (q (q (q (q (q (w 0x19040de8601105d 0x70426c867d0cee 0x1ea45dd82d3038a 0x135c2968444837b) (w 0x142f0882707ee 0x208c00581bd1056 0x1bc03c87d5015e 0x6fc0e08abb0486)) (q (w 0x1ea463e880f038a 0x70c0e089628017 0x70c0e08c72815f 0xd7a0dec00b102e) (w 0x14a460941bf8462 0x1a6c4b5426b89ca 0x1dc63b88792878b 0x70435a870718e9))) (q (q (w 0x2c40b86a70386 0x19042bb87028f27 0x1e4e29887928f53 0x1f56360857f0dd9) (w 0x208a3f8c57f1249 0x181a3c9c793037a 0x20ce32086971712 0x7140e087031492)) (q (w 0x148a55dc70b0b4e 0x20bc2d3841d0a5a 0x2aee0de88231576 0x6f441185a71665) (w 0x70c0e0833b0226 0x2c40b80af107a 0x1c0c419870095d3 0x2632419c1c50382)))) (q (q (q (w 0x203c41586910d36 0x103430d86170a4a 0x190433186070c02 0x1e4c41c81c50382) (w 0x7b421685f28c0f 0x1034301861b101e 0x1a5c2a3851f0a4a 0x181c382868d0d2a)) (q (w 0x208c2d381c51066 0xec455d8827037a 0x70419d811317c2 0x20e4057883d0386) (w 0x2e00588170f26 0x2e0058ae9105d 0x4fa057c21716d1 0x31dc40941bd833e))) (q (q (w 0xffc283400b8016 0x1a944d441c18d52 0x71632689988387 0x1ada2a3c3570d75) (w 0x1a5c283460786ae 0x1e4e07a89fa8d6f 0x267a407c2e1147d 0x14cc2e648138afe)) (q (w 0x1a044c145cd89aa 0xf8a40bcb57091a 0x128c3304823835e 0x2dea413c6750cfa) (w 0xd544f6482b8d4a 0x20ce2728c2a905f 0x217241ac5291069 0x1c2c47048398a66))))) (q (q (q (q (w 0x21763568b24907b 0x29f2470c6171509 0x185c5a9498d8c2e 0x27ee3548bd693db) (w 0x21ba542c5311875 0x1884569486f8a52 0x2b4e30b8b389577 0x2cb23b5c45f0ed5)) (q (w 0x1ab45dc4ae98a52 0x2cb60d58c38964b 0x2d6a55ac6191569 0x27945ec4b338c32) (w 0x11a623584689673 0x22f2235c6ad1671 0x1fb259cc61b0c3a 0x290a5a8c8550112))) (q (q (w 0x17444c74a4381c6 0x2c07d8ad8931f 0x2d4e0118b6a95b3 0x90a5b4c617131d) (w 0x302a5b5c20900e6 0x17543504b7b8e16 0x138408b85149713 0xabc4c486009773)) (q (w 0x47409d49898562 0x28164608a0497af 0xf8c1ee83b50669 0x3d456c832f0706) (w 0x2f6600581a1027e 0x2f8626a85330b85 0x4fc09e80db162d 0x45c28940db8016)))) (q (q (q (w 0x30ae30e88569817 0x30ee3b787b50b0d 0x2e5a63ac89f11a6 0x10b42814b97821e) (w 0x31f65cb850718ef 0x320e08f82fb0675 0x1a82644c11d1035 0x15843e946f58dea)) (q (w 0x324632082d0991b 0x7c00c80230fad 0x164c2924c958fd6 0x133c2b885c8992f) (w 0x12f42cb85c89933 0x1ba618086e88b93 0x28f264dc1ab1725 0x10745074a3d879e))) (q (q (w 0x1b1c2c186ec941f 0x23b647686ee8d8f 0x1d0a64ec78f0829 0x327e00585830b0a) (w 0x3286347869b0a0d 0x29324e6c00b1399 0x2c4234a4d8016 0x25ee005897a908f)) (q (w 0x1c4244bc00b112d 0x2c38a47118016 0x1c8600587208e2b 0x1c7238bc00b0e2d) (w 0x2c3b0471d8016 0x1d8e00587628ec3 0x1c6a3aec00b0eb9 0x2c3ac471b8016)))))) (q (q (q (q (q (w 0x9ce00582728eb3 0x1d0a5a1c00b1685 0x2c59147438016 0xcd600583349647) (w 0x138a008c00b0021 0x2c58b44e38016 0x2ac60058ab0962f 0xef25e3c00b178d)) (q (w 0x2c18e43bd8016 0xc7608287ae8017 0x842651c4010881 0x21e2652c71d0eaa) (w 0x229a653c8770c2e 0x1d82654c8a501e2 0x1c5c3e24cab8e3a 0x1e7416d87428f8b))) (q (q (w 0x28ce2e98a32995b 0x32be45281d71091 0x32c615082950ced 0x1c9603d87110e49) (w 0x32ce0f0871d0e99 0x32d63ae8751041d 0x8c00c801f0f9d 0x1c842284cb7916e)) (q (w 0xf8c1d983349973 0x6a45c24cbb87ba 0xcec3438600997b 0x13b4094851e997f) (w 0x5dc0be81789983 0x5f60e489d282ef 0x1eb63b487ad0ac9 0xc4c18a80331965)))) (q (q (q (w 0x1dd6139877493a7 0x1e52659c35313a1 0x1922661c57d0af2 0x250c3824cc58562) (w 0x22661a98898998f 0x3326356810f0a0d 0x332e34a869d0701 0x3142666c2f3189d)) (q (w 0x314631686290d52 0x269a667c71b0ef5 0x1de24d3c62d0c56 0x2aac19586a101d2) (w 0x1052074c62d0c5e 0x262a668c7950f16 0x18ac60c4cd3840e 0x335e1038c8899ab))) (q (q (w 0xd2a66cc2070489 0xcf2545c3491516 0x103430a4cdb8dd6 0x32763908c9c99bb) (w 0x27d61a8840d13e9 0x86c2068a2310f9 0x22ac308860f03fe 0x337e315862d169e)) (q (w 0x17b2670cba5196d 0x9ec590c5ef1642 0x1a2a671c62d0c52 0x47c2894ce589c2) (w 0x33a62ac85ba99cf 0x22dc38684db0ce5 0x18b4314862b174a 0x137435686a099d7))))) (q (q (q (q (w 0x1654455851119db 0x6742ac85c50aee 0x18b431783e30dbe 0x33b2677c6c105a6) (w 0x1712676c62d0c5e 0x33b428885770ade 0x33bc1cd88090372 0x19cc38588d5081a)) (q (w 0xbbc315862909b6 0x22aa678c27f04f6 0xd846788cf3883a 0x9ec1778ceb067e) (w 0x184413f89a7044e 0x3a2678c62b0c5a 0xc0467783830d5a 0x1a4c5774cef881a))) (q (q (w 0x1a2426e834b062a 0x15dc28b85110226 0x1b7c1d885590b8a 0x33bc434839507b6) (w 0x33c420e88ab036e 0x18b430889a7044e 0x1c2c46a86c105a6 0x18ac31484db0ce6)) (q (w 0x103413f827b05de 0x18ac316860e95df 0x33bc2998aee99df 0x237c1dd8c9295df) (w 0x22ac2bf89830d02 0x17dc46a841d081a 0xbbc57788b7016e 0x27e2577c27f04f6)))) (q (q (q (w 0x33b24fcc62b0c5e 0x54a649c8690602 0x33b60cc819b0366 0x145a4c3c1af130d) (w 0x2bbc6774cf18afe 0x9040eb8c9295df 0x144462888c10c3a 0x103467588d113f2)) (q (w 0x18ac316861103fe 0x18444d3822719e6 0x18b43158cef15de 0x9ec177885305a6) (w 0x248c2f74aef84fe 0x18a4141827f1182 0x6bc1f049238c5a 0x2b1e56389f09927))) (q (q (w 0xe541ed4ceb823a 0x2bbe66f8aee99df 0xbb4679c1ab0fd5 0xee467bc3e119eb) (w 0x6ac1f04cf985a6 0x33d667a83e299f7 0x3d41958255065d 0xe0c1ea811d0272)) (q (w 0x2986530850699fb 0x235267fc6710889 0x33d2564c3b91592 0x1de267ac2d3072a) (w 0x208c45b4d0183d6 0x18bc38282d30b36 0x2fee1698bfb0c56 0x340e1a983010691))))))) (q (q (q (q (q (q (w 0x23546068c2510fa 0x33d443482d317f6 0x2304355892297f7 0x2384287833c9247) (w 0x30963568868981b 0x292c27984f70881 0x274407486a104ae 0x18bc1a983010dd2)) (q (w 0x33f467b40e98c5a 0xcc0ef44f385a6 0x1d745de813899fb 0x47419c83b307aa) (w 0x2ef6118861f051e 0x15dc2cd85b9116d 0xee41ea88d50e0a 0x3416315862f0762))) (q (q (w 0x21f427982f1189d 0x2fec612838301d2 0x313e67a88691156 0x15dc20684df0a21) (w 0x2f24382843f0f22 0x34143b088d50966 0x313c1d883b30772 0x177c1fb84730526)) (q (w 0x18ac3178bbd0bc2 0x2c442e888950c3e 0x3a443e84f305e2 0x185c5fd8383184a) (w 0x21a457788c91246 0x1de2491c8ab19ea 0x248c12d8a630102 0x3a443e84f3060a)))) (q (q (q (w 0x22ac5fd8c250706 0x2b22074ccf510d2 0x13ce315862f0762 0x248e14782930bbd) (w 0x2b2616984f319ed 0xc044978d0104c5 0xc041a6812906a6 0x21a4564887d06a6)) (q (w 0x3202497c0e919ea 0x1f46794ac98602 0x20225dec1030ef2 0x298c1938bbd0342) (w 0x13cc1ed83e10706 0x96c12b8ac910fa 0x33d443480e9125e 0x314446040e985a6))) (q (q (w 0x18bc62b425b8c2e 0xec4677492f8c56 0x18bc4a386ff10d2 0x234438382d30c56) (w 0x14dc468494781d2 0x5ca564c0e914c7 0x151a01fc175007e 0x1c3445b4bbd8d4a)) (q (w 0x21f2612c98717f7 0x23545648bbd19f2 0x3a607488d1128e 0x1a9c4a3cc250d69) (w 0x2b2619982d306b6 0x265e30c8207132d 0x1aea4f3c57f13cd 0x265c43486a71592))))) (q (q (q (q (w 0x2bbc46482d31182 0x1a8c4a3499790a6 0x26ca4a3c2d3132e 0xb4c38688b7035e) (w 0xd54485899790d2 0x1aea485c94710fa 0x3a448589478d4a 0x2b2626c86729217)) (q (w 0x2302485c5371215 0x2c9c4b14bbd91c2 0x1c843c74b27840e 0xbec28784950826) (w 0xcf4377804f005a 0x33644b18b270482 0x1b0410383b9075e 0x2ea41f749638c36))) (q (q (w 0x2c9e21d8b9f148a 0x1de25cfc5951981 0x1de44ca841f0802 0x14b4593841f173e) (w 0x136c4b1887d106e 0x22dc13f827b05de 0x3a4429890b11a2 0x22541698aef1192)) (q (w 0x10a4200843e906f 0x2bbc22f8013010a 0x2f640a28808964f 0x263c43486ad1802) (w 0x8240e78c511182 0x110c0378245048e 0x225430f83f70a66 0x2bbc464861b05a6)))) (q (q (q (w 0x5146308808973f 0x16f40cc81930762 0x2e7c21f843b0186 0x10a43bc81250612) (w 0xb4c4b1887d08be 0x2bbc46481b7112a 0xe643a140c3964e 0x2c340b281908b7b)) (q (w 0x1bc4356810d0762 0x17144c7857710d2 0x314456e856f1182 0x2942998bd507ee) (w 0x4ac03f80a9019e 0x20dc0db8b270186 0x19cc360896310fa 0x116431588b709b6))) (q (q (w 0xbbc16988950c52 0x214c30d827f04f6 0x234457788c901d2 0x19143ae40c39216) (w 0x1de6387867288b3 0x9fc13d82ef09b2 0x1b942d6862b0c52 0x30e061890b01d2)) (q (w 0xd8241bc3b119d9 0x19ca485c34f0602 0x18a431584db0e16 0xb4c2798c9292c7) (w 0x10440908a4e89e7 0x6bc14783e2949f 0xedc52787170eba 0x22ac6418c930766)))))) (q (q (q (q (q (w 0xb4c44a861f09e6 0x13ce0168aef1192 0x1e74628840f1779 0x16dc2dc88e50ab6) (w 0x232444a861f035e 0x2c144344b2795de 0x22ac40483950ab2 0x2c9c65e83e30b6e)) (q (w 0xf343828577035e 0x90412284f310fa 0x18ac05b82d30c5e 0x2bbc46488530c36) (w 0x30c46a8963116e 0x9fc13d80e905de 0x2f242e888c089e7 0x23942ad879d18a2))) (q (q (w 0x187c0d785b90b6e 0x2c9e57788c9112a 0x21f41e687050aee 0x18bc30d84f3040e) (w 0x214c57788c90c56 0x23544b188b7016e 0x9ec07482ef0186 0x1c1c56444f384fe)) (q (w 0x30c46a84f311a2 0x18ac13d80e905de 0x1d72061c62904fe 0x13ce0ef80e98e96) (w 0x18ac4b1c3b11831 0x81c6068cd6973f 0x2ef41e6887c977b 0x22ac57788c919aa)))) (q (q (q (w 0x23044298b9f125e 0x2e7e04a80ce925f 0x94602f82510455 0x8ac114806b17b9) (w 0x2f660358c48977b 0x18b431482490bdd 0x2ef2606c6a90186 0x9442214c198a52)) (q (w 0x1ac13d82ef09b2 0x2bbc061827f0456 0x6bc41b83e0984b 0x309429988b70b56) (w 0x118c22f82830dca 0x6c13d82ef05a6 0x3064115806300ce 0x117e577827f0186))) (q (q (w 0x24ba231c9f9164d 0x30c12888390e16 0x22da41bc27f15de 0x117c46a883708c6) (w 0x2324429861b0452 0x30c13d82ef016e 0x2a2205bc27f15de 0x7fc29988e1081a)) (q (w 0x2324061827f04a2 0x2dc60688c115de 0x118e3b187ca88bf 0xd9449182bb0c96) (w 0x1fac0d883e307c2 0x12542e882d30c3e 0x117c45b88e114fa 0x2dc60688c104b6))))) (q (q (q (q (w 0x30c0ff8aef1192 0x21f41788c7288bf 0x21a43568cb30652 0x6bc1f18383072a) (w 0x7fc16985291156 0x30c05b8249049e 0x2dc176845e8493 0x29341c483de8653)) (q (w 0xa4429e84750dd6 0x17842ee85bb0b72 0x110422183f70966 0xb4c44a82490362) (w 0x10342e8827f04a2 0x29f417687eb11c2 0x230406181ff04b6 0x2bbc4648329181a))) (q (q (w 0x14cc5444249816e 0x103412488b70653 0x2dc60688c111c2 0x9fc061825103fe) (w 0x298c05bcaef1192 0x2dc35d88d08493 0x1a9412480c3049e 0x2b22124c0b711a2)) (q (w 0x9fc17786290c56 0x2342127c27b0492 0x265a128c0b7146a 0x2dc468825106aa) (w 0x30c13f82490452 0x2ef205bc24f15de 0x18a450d40c38a56 0x1b0436e42298c5a)))) (w 0x18ac05b86748493 0x15fc62a424f8c52 0x9ee383824e84a3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,1491011),(5,2150098844208105591415719610859524),(8,19949194611137382822494212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(27,7674638256168252850309),(31,8117414157133615939717),(43,981902380337037398),(81,8523374642),(87,127006881996969),(91,1925297),(93,7969876198701979140116),(97,9187514494830830223527),(109,342311506978865158),(116,1319612968828518444),(119,1121523314164293729),(120,15504023716),(140,140203236540582),(145,1148548762098712766),(160,15839568036),(165,9224371956933029240979),(172,8117553784115428565140),(173,81917643251765),(176,9445881507353825247377),(182,66800826099900788803485832),(187,8228238752157111845004),(190,8634116660276118233255),(191,8228238735114278961292),(195,10000015382),(222,15944260919304),(223,136351858475049),(224,125908847050900),(225,2089209),(226,140204444541154),(233,269902968788186869195566759980),(239,10773132750418941878276),(240,10773348923201055662084),(241,1837529677708247086),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(263,10846928735012546469894),(264,10847144907794660253702),(265,10847144912193109417990),(275,819750800968704134),(276,136904970117284),(277,1035923583082487942),(278,1035927981128999046),(279,1035927981531652230),(283,8523309088),(292,8523710524),(295,2097387),(296,572017632325853239),(300,73751411787513494880026761),(301,129200737296487),(309,15369691284),(313,1806001728584532012),(317,17114800363),(346,30239925592079),(353,4564057206446336809721012212007047),(357,131404995559591),(359,131401304367238),(383,69826370846779),(390,837771247731761301),(398,6198813155830516449320),(403,846777897163456660),(404,15101116552),(408,828761848849604741),(410,1819512527466668073),(444,981889732597473426),(446,1099002567986733211),(447,1153061707239088283),(455,6174498845),(468,12685050031),(469,12685050012),(471,8523595831),(478,2576128490155799620174094440783916),(482,15369658532),(488,76774980719648480066453646),(498,80273342496835),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,178125984538628),(521,1468220762757849094),(522,1468229558850871302),(532,1035945575865442438),(547,130857387704527),(550,8412683654554367066212),(552,15053020595190753755202),(554,923326993851793540),(556,119688342114800850189107244),(557,932334193106534532),(560,986377388634980484),(561,1652879341253935148),(562,119860593524899),(564,57181383303245),(565,68010194749477172465172628),(567,999887088206897294),(573,9445804951108767318188),(576,1148536666665402575),(577,122060287959190),(578,1035950524204638342),(587,38387453479846891496267846),(589,968383332164452484),(590,1121523315238371524),(594,8191295734861366821014),(603,436899746557460497),(625,19949194611138482535448580),(633,262460819671553603842240454660),(640,120960776175764),(644,1130537661654302868),(663,136905574064343),(666,16711950520),(675,1121530462130856105),(681,1098998720098427028),(682,999917878962176135),(708,108312969494662),(734,262470492037476332793393266734),(740,9445881507354093674656),(742,140752589652128),(746,15436906723),(748,4021845122763840700453),(760,129757741613220),(762,130857387319462),(771,1153058410180567209),(773,103915929829531),(774,118761685311583),(795,1639370194458083372),(799,130307430383788),(804,1648378493358686254),(805,1648386740299874350),(816,1144045712428351662),(859,1130537661654139028),(860,127008962560166),(867,69826371084375),(872,139654822838458),(880,549494686051049532),(883,14563614787),(884,9002857885317668872340),(890,77682892848727232232439986),(891,141304090280127),(900,8191327264457945694343),(904,1751936540138848260),(905,6509740040),(906,1769950938648330244),(907,1787965337157812228),(908,1121526064957112516),(909,1751958533056086060),(910,1823994134176776196),(911,10773389459995748507652),(912,1842008532686258180),(913,7748447747163028619411),(914,19948751844240868136501252),(915,3252489),(916,3318025),(917,3350793),(918,140203236540623),(920,3350797),(921,3318031),(922,3350799),(924,3252501),(925,468429889805295621),(926,3318037),(927,3350805),(928,73752740119740881652908180),(929,262470492037476332793191841836),(930,3318043),(932,3219749),(933,3252517),(936,3252519),(937,1031424932129874068),(939,3350823),(940,1769972931565568044),(941,14646976032994075500562),(942,1783483730447679532),(943,14757656497436332810258),(944,1819512527466643500),(945,1842030525603495980),(948,14352044320389790793794),(949,140203035205839),(950,14905230450026009223186),(951,14499618272979467206722),(952,262470492332655769768214151186),(954,38085074311363111413989420),(956,9372063013009763336400),(958,8412508017467434606692),(959,3252549),(960,125908578599110),(961,3318085),(962,564563528550763975474492350600),(963,3187015),(965,3252551),(966,3318087),(968,14942340130748496445506),(969,120960775135253),(970,14610298737421724516418),(971,30239321489415),(972,3219821),(973,1148555359436914878),(974,32039854998555396720312336),(975,932341890627543180),(977,3318097),(978,3318109),(980,1153061705090981983),(981,80273342496875),(982,262472305979671133941301526556),(983,756685010740740136),(985,1026900988382969956),(987,1143994578694602878),(989,963850593599782998),(994,1652857348336697348),(995,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1000,810728206269186100),(1002,69826371133527),(1003,657604719426961424),(1008,70730683699002957085638806),(1016,572024229395619895),(1022,3984965149811403989012),(1031,7674633757517434462344),(1033,69825498677335),(1035,4685909891720273322016),(1037,423386197419933718),(1038,3984965149812410720297),(1039,9408965480865357799581),(1040,3837377668281373466665),(1041,6510051376),(1043,9445877009802451091630),(1045,136903963369620),(1047,1121500773102297223),(1049,136904097587350),(1050,15369732311),(1052,15369773192),(1054,1148541614803321039),(1059,2150098844208105591415721020260358),(1070,990910128676315293),(1079,15369691343),(1080,604183654732200676539210301577),(1090,1117012568181407864),(1092,1040455772025577641),(1094,9408893443614701092999),(1096,9408969982265559056532),(1099,17282012711237326575327518455906025508),(1100,824258249557876869),(1102,1116972980930379896),(1104,12080873533),(1132,855785096552554646),(1133,8523595838),(1134,6383316631413488566420),(1135,69825297276990),(1136,544992186539229222),(1137,3837386676579804168214),(1138,53332622811168),(1139,140203706269883),(1140,47832447057940),(1141,1153061708313116883),(1142,572017629976780822),(1143,1013432525396541492),(1144,51682885394454),(1145,50581561843732),(1146,34088551882774),(1147,6936791011218812985484),(1148,123709488226454),(1149,1098997070428274821),(1150,118761350144133),(1151,3691421725),(1152,3557179421),(1153,1121530462130839721),(1154,495453140528439366),(1155,119309092192308),(1156,113260906021007),(1157,74960411403112167836532886),(1158,77380661348783180349800610),(1159,140203236540614),(1160,1148519072331612310),(1161,127008761372838),(1162,1040450275608510614),(1163,1013428677844287638),(1164,572017632124526614),(1165,140203236155558),(1166,1099002018633760973),(1167,1013428677843796103),(1168,140202229817479),(1169,468429893160902701),(1170,69827176415287),(1171,8412724170455587283040),(1172,120960776249492),(1173,30240126828564),(1174,1148549309102653602),(1176,1098981675520925843),(1177,83018967040070),(1178,32989040254996),(1179,118761014739080),(1180,1053947328648847525),(1181,972895731106103431),(1182,118761014403219),(1183,572010484829126688),(1184,1071983718196240553),(1185,9408893424920318804130),(1186,8449599681043237249172),(1187,16711876792),(1188,950360688727212182),(1189,9445881507353825247392),(1190,1144045712428294318),(1191,572010484828921878),(1192,32988100558865),(1193,73751522481490385890934932),(1194,8117414157133615890579),(1195,454896551270359060),(1196,9003029042996780351666),(1197,118761014403220),(1198,6174507059),(1199,105009870503965),(1200,8523579452),(1201,1153061708313141311),(1202,9371954918370892693659),(1203,628941247698974383220416757902),(1204,9003029041896664555698),(1205,15369781412),(1206,118761014722696),(1207,14497194120),(1208,13540387581146570522690),(1209,274854729019115366590001463342),(1210,743151116342337574),(1211,69825297047590),(1212,69825498636343),(1213,2150190453584585897409895756611588),(1214,32989040255012),(1215,74961075454361527884324984),(1216,554002134774620196),(1217,572010484829143110),(1218,53332488618001),(1219,69825498374192),(1220,3837386668333064380454),(1221,34088551882790),(1222,544996034964398118),(1223,3837386693623106936873),(1224,604185468120939107331091906708),(1225,9224471039422762541239),(1226,972891881875841157),(1228,1148554810150936802),(1229,8523710556),(1230,17181909217),(1231,6510329948),(1232,3557179412),(1233,9445804942310728138925),(1234,140753461969069),(1235,15772475527),(1236,17114800372),(1237,2097401),(1238,77077654891907956163715217),(1239,833265998501306502),(1240,1148555905367113890),(1241,3557163040),(1242,572010484829044791),(1243,88515182559248),(1244,11878760480),(1245,120411020517526),(1246,10133700616),(1247,114905475416096),(1248,15905800284),(1249,8523579445),(1250,6509723656),(1251,8191210155471317213334),(1252,22542136033297),(1253,9003029041897000100018),(1254,38387896255756103330676780),(1255,67076383940677),(1256,9002857885867559002276),(1257,2028404386586195586886435954900998),(1258,1148555359906676799),(1259,7248511027),(1260,486445941139210300),(1261,8633927506343123763357),(1262,1121523314164293758),(1263,9224371956933029675165),(1264,1148538865957093533),(1265,3837107435808439205893),(1266,9002839869819446468756),(1267,69825498636368),(1268,1121499673590669476),(1269,9224227824150620029085),(1270,544992186538844167),(1271,69825297104947),(1272,47834259308599),(1273,53332622934045),(1274,60151070112832410555760727),(1275,1148555359906676919),(1276,140203504623711),(1277,125909182677202),(1278,1148555359906652350),(1279,140203706245310),(1280,69822209974304),(1281,8188076061),(1282,1026940575633997924),(1283,9999482902),(1284,30240126844950),(1285,9194176534),(1286,1098997070428274781),(1287,1040455223679320279),(1288,16712106168),(1289,572010485164728352),(1290,16711590057),(1291,391851654179504150),(1292,125909249327237),(1294,8188166197),(1295,29139205685253),(1296,7674624745369370738828),(1297,47833453879334),(1298,1031445275443626117),(1299,393245),(1300,9371909852130196578344),(1301,1126034062429315219),(1302,7748434238013413949587),(1303,945853788819996819),(1304,100615851262099),(1305,1071983720276615337),(1306,2039992),(1307,136905573982392),(1308,16711868600),(1309,4058752127208035762198),(1310,9408839390520346411162),(1311,7674638264415596716168),(1312,8302007728900404797638),(1313,972895730300788883),(1314,972895730301067411),(1315,15905554492),(1316,1153061709118447806),(1317,896317493198864519),(1318,314470321470415540720478142508),(1319,3837386685925653004295),(1320,1071983720276615343),(1321,569516195697485668369336287366),(1322,995397782700515474),(1323,118760410349661),(1324,136904567357624),(1325,8781474434586324025489),(1326,1040432681274720431),(1327,123709958054038),(1328,604181237839643479639627415588),(1330,140203236450472),(1331,127008760733831),(1332,1022418282630906004),(1333,140753462108336),(1334,6789226075723526119559),(1335,8191210148874247389329),(1336,936845490254913671),(1337,42540468498593689517227840538143899782),(1338,140753327890608),(1339,8449437547608159715461),(1340,1076461478293684399),(1341,828762948898250902),(1342,495453140528439334),(1343,9408852906269715611798),(1344,631420148985217473379543826582),(1345,8301827554674377588872),(1346,1121523315238346888),(1347,1071978770998018193),(1349,69520245219352135872135336),(1350,134155788370125),(1351,130857387729094),(1352,8523726910),(1353,1040455223477338247),(1354,100066027610166),(1355,9445881505702812680354),(1356,126454307012669),(1357,1013431976714764448),(1358,77380661348778229326250146),(1359,125355601207437),(1360,1148544913740587177),(1361,121502545199136),(1362,1148538315999994054),(1363,69825297080375),(1364,1098996520672854164),(1365,9002857885867424759941),(1366,213310356627460),(1367,486445941139406884),(1368,1787965339640979460),(1369,17594132267013),(1370,495452590638030889),(1371,8818579613909079687364),(1372,70730204196258027511496836),(1373,15053034108739421585474),(1374,999919528296767638),(1375,968371786755506323),(1376,118209647976595),(1377,34088551628819),(1378,4161200147),(1379,391851654649405462),(1380,140753462198417),(1381,3959873568),(1382,391858251249369095),(1383,3837386691973973729321),(1384,140204444647640),(1385,544994935452770340),(1386,9003002018649632841885),(1387,544991084745760809),(1388,1823994134915096582),(1389,69822679752751),(1390,108313439436965),(1391,247725470047715335),(1392,1144034165945630846),(1393,7674638256169058181253),(1394,53199119357155448965890183),(1395,76775201828339497806086180),(1396,1148554258850832504),(1397,122060287959175),(1398,876604),(1400,876636),(1401,906210193757602915668940144678),(1402,792726454291169289),(1403,118761685926023),(1404,1459208065340743689),(1405,3837386693622704234528),(1406,6174507067),(1407,55531511849020),(1408,8412683654553561759844),(1409,1117010915222388856),(1410,120960708944029),(1411,972895731106373767),(1412,69827176046639),(1413,9999482888),(1414,74962403673991226116571284),(1415,6174384160),(1416,56628540227631),(1417,127008761110703),(1418,15503966423),(1419,342311506240749574),(1420,14899929238),(1421,17181909176),(1422,17114521750),(1423,140203236311206),(1424,73753182891143742128226472),(1425,262462330902642123870004674578),(1426,70728949664524332602507421),(1428,30239858483222),(1429,77379960255384546129690686),(1430,4161085457),(1431,968378385771675814),(1432,468430992873758767),(1433,463926291520102436),(1434,753723),(1435,1148547662855405744),(1436,1035953266741813289),(1437,3837386691975785865248),(1438,1153061707843240112),(1439,486445941273698372),(1440,468429892825489444),(1441,2576128491365168170659189658861612),(1442,8523702366),(1443,1121515068565520532),(1444,15503909014),(1445,130857722839185),(1446,727940178971584252433408524294),(1447,130857387704535),(1448,1116968032187777040),(1449,8634058124478226407589),(1450,108864805675144),(1451,572024229395554336),(1452,972895730300346391),(1453,468430992873914404),(1454,131400163344478),(1455,572024229395554366),(1456,1040450275608494216),(1457,855784546460942375),(1458,136354073288824),(1459,122601385640006),(1460,4464575992129231691817),(1461,468430988847120391),(1462,1148554809681100897),(1463,138004683088070),(1464,9445881514501657575622),(1465,1076417492459233318),(1466,9445881505701806047394),(1467,119688342092277903713206338),(1468,15503843494),(1469,9408852909568585629841),(1470,17114800343),(1471,8449559153044570308740),(1472,1148536114828992690),(1473,62870636653085369849487496),(1474,53332622442525),(1475,1098981675520925859),(1476,9224471041622993944754),(1477,99515802632220),(1478,3221594144),(1479,8523620381),(1480,7674633752568625479820),(1481,32988368994321),(1482,4161011741),(1483,896315842521899142),(1484,14429888645),(1485,1098999270055903380),(1486,118761685926095),(1487,62870046285209169761992837),(1488,1099004218327867565),(1489,972891882010058887),(1490,1121527164602957921),(1491,8523413684433464918150),(1492,118760544542855),(1493,118761216065669),(1494,9002984000951648952467),(1495,139654822863034),(1496,8523726942),(1497,66498484090639526938181777),(1498,936844940499099788),(1499,140754603163823),(1500,5839044627),(1501,16711606453),(1503,8523188488507969568903),(1504,1468220762757849127),(1505,1121526065091354820),(1506,824251100920053800),(1507,17614360195764928077450771906454241284),(1508,468430992672694351),(1509,118761685827734),(1510,8302025719656595366036),(1511,9187469435194653843604),(1512,815243901531111464),(1513,1040457421293019271),(1514,123709555245192),(1515,47832446959624),(1516,972895731106242695),(1517,1035925232349929606),(1518,972895730301067399),(1519,53332421566496),(1520,140752589668572),(1521,5839020087),(1522,9224471042172816867506),(1523,1946337300),(1524,8302034751047790600349),(1525,1098999269854691461),(1526,1121517267991543941),(1527,1153061709118496990),(1528,69825498636355),(1529,53329870954518),(1530,6509740052),(1531,1148518522240155798),(1532,8523579421),(1533,141303956201568),(1534,1153061707440578750),(1535,136904097587335),(1536,99516138307731),(1537,120960775856261),(1538,1648386740299874343),(1539,8302034753247350751377),(1540,8302034753247350358161),(1541,51682885648403),(1543,125908578107539),(1544,69827176546359),(1545,125908578615444),(1546,1053966022494265479),(1547,1099005318040944804),(1549,1040450275608395912),(1550,140754602811582),(1551,4161183776),(1552,7248511029),(1553,3557179428),(1555,75264266387692935362035880),(1556,972895731106570390),(1557,9371702663459204046949),(1558,123153825849411),(1559,69823015346208),(1560,1098997070428741780),(1561,8302025743848535875744),(1562,136905574064344),(1563,6510313552),(1564,34087612186641),(1565,311992929976338370547801489474),(1566,1076417492459208774),(1567,7563957791726800871560),(1568,32988570296337),(1569,69824827285557),(1570,140754200338648),(1571,75264266387694584629477544),(1573,69822679760918),(1574,69822679785494),(1576,1925349),(1577,1153052360450580625),(1580,118761148940424),(1581,118761685901447),(1582,1130525566757953671),(1583,4161241117),(1584,507933),(1585,15101255815),(1586,14647174191377277050886),(1587,22542136016913),(1588,125908847100052),(1589,810740302977540228),(1590,1098999269854183571),(1591,12012920868),(1592,51682885484599),(1594,76771438557433324471173196),(1595,9003002015350359892116),(1596,999917328870719671),(1597,1121530462399512724),(1598,73752592509750147162587270),(1599,14832099388),(1601,47832447107091),(1602,828762948495523990),(1603,828762948495548566),(1604,51682885427238),(1605,9003042556544575635578),(1606,702640713217318928),(1607,9150648037080624136368),(1608,7010555477762455486575),(1609,6510067760),(1610,981897982155816976),(1611,9408852905719624155286),(1612,9445746397714998100125),(1613,4026900497),(1614,30830486412040401280090116),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,118760544469125),(1618,252559716987521837668862312452),(1619,8486529194685113376822),(1620,963860487056687190),(1621,262463237744553761983627837444),(1622,2150158271677774314969489413120046),(1623,8412679160296561352741),(1624,130855843766437),(1625,9002857885317668872356),(1626,262460819745340580137078677510),(1627,1008926177124515936),(1628,262470492037476332790507159556),(1629,14905446626106859135008),(1630,6510329885),(1631,4058752127205888016406),(1633,119687567288493311217205314),(1634,1648378493358686257),(1635,631424986680973997978596769954),(1636,990907379897245829),(1637,1022421581635739802),(1638,47832917008437),(1639,1463728156904374316),(1640,262474119257666047147430658054),(1641,463904850171043881),(1643,463922444504588329),(1644,3837386668332997222408),(1645,4685972946511357853718),(1646,130857387212871),(1647,15772475561),(1648,616566079173800146065191190732),(1649,1099007517064069288),(1650,549493036447842323),(1651,423386199232012307),(1652,121502545084448),(1653,47833453936695),(1656,572010484829044758),(1661,4161142801),(1662,10773132750418941878293),(1663,1157543864644804744),(1665,855784546662424742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f442987f10009 0x1b0451a835506b2 0x2352177c27b11aa 0x9ec33b84b313ce) (w 0x117e314862b016e 0xa0c1868a0d12c1 0xc362ad8a4c8507 0x214c41bc1d70625)) (q (w 0x1a84178828306ae 0xe5422f88ab09ca 0x18bc2eb82ef10d2 0x18b451a86b30d62) (w 0xa0e127827b11aa 0x13b42c4860d12ed 0x1a843f882071156 0xd6418d887d10a6))) (q (q (w 0x1acc358862f06aa 0x2324360824f146a 0x9ec46a862b174a 0x8a4314862d0e32) (w 0x21f213dc2831182 0x338c1ca835712fa 0x8a40e7827b10d2 0x28d435882831182)) (q (w 0x8a61278bfb049e 0x16d2127c1cf0631 0x3e45e3427b8afe 0x2ac43ae428381fe) (w 0x178438f85dc85df 0x183617a831288bf 0x1ac62c086430dd9 0x1dd23f8c03509c5)))) (q (q (q (w 0x149c2e2487d85ea 0x24be2b788d58b2a 0x307a4bbc71b0f71 0x2c1438288690762) (w 0x2d32317c62b0c5e 0x17444f6850f023a 0x177407c871e90d3 0x1c41fc87210bc2)) (q (w 0x21a409e81390056 0x1d543bf862f1156 0x1e4422887950e9a 0x314446085d11676) (w 0x15842bb880904b6 0x16e42ac855b0abe 0x6bc44a861f0b76 0x232212dc22911a2))) (q (q (w 0x1c3c3f5825b19be 0x12cc26a84d9116e 0x18a431582310cee 0xf0212dc229016e) (w 0xf8466c83890406 0xb7403c83e3048a 0x2d2c3f545dd8c36 0x15f43c887770bba)) (q (w 0x15dc404862f1156 0x15642ad855f0ac2 0x187c31585bb0b72 0x6bc05b88950c52) (w 0x177611488d10dca 0x18ac2ee84b30ced 0x16e22eec0b70c52 0x19dc11384b313f2))))) (q (q (q (q (w 0x177446489a70c22 0x18ac2d681af0e1e 0x2dc316862904fe 0x8a612d88530452) (w 0x13a41848125145d 0x82420888e084b7 0x22dc26a86768413 0x2dc314862b0452)) (q (w 0x2dc314862b0cea 0x8a61da82fe816f 0xd2213fc2b70ec5 0x14cc60442ff83fe) (w 0x1d7410287168bbb 0x1b0c29e86da8c3f 0x45c08d87208c53 0x1b141c686dc8c57))) (q (q (w 0x18be1a988d88c5b 0x171233ac1af183d 0x14450b471f8a66 0x1ea3aac11d00a6) (w 0xf723bbccc30e4e 0x4bc52f47eb8762 0xeec1da87609013 0x21a60858a2490a7)) (q (w 0x19e244ac6910a3d 0x7fc19e46798e16 0x22de2bc87429157 0x293a25bc55f096d) (w 0xaec30048c1841a 0xbc45b148c98566 0x262c119831291a3 0x28b2119c2f307b6)))) (q (q (q (w 0x12cc21e49978612 0x279e0d88c38934f 0x4ea4fcc0650325 0x912506c0730236) (w 0x91620a805300b2 0x18ac39084110a29 0x18c164822a9437 0x6d45fb83cd0332)) (q (w 0x1fe45fb880c944b 0x1d7e3af868a945b 0x28be47084950c95 0x2892527c5410d15) (w 0x12545d84a258b36 0x298e2c28511092b 0x35425580a90851 0xdac3454a89887e))) (q (q (w 0x2c9e2cd8b7a95df 0x9125a5c70b10ad 0x1c0a122c5150926 0x19342cd83cd0e16) (w 0x2ef631a86dc96f7 0x90c12382ad0425 0x145402c82428427 0x1b725fdc11b00e6)) (q (w 0x17f419e4c0d8d8a 0x161c1dc88ed1833 0x124c38a8c9d0f6a 0x1ed6488886c8b0f) (w 0x189c50e4c2590b2 0xe4c18c4c398c42 0x1db2627c1d71893 0x100c1f7476d8e3a)))))) (q (q (q (q (q (w 0xe440ed831898a3 0x2ef61cc8bbc98ab 0x303262bc4d50875 0x31943ae4c738712) (w 0x3206112861298cb 0x91a4f1c02b13c5 0x1a2a660c02b0066 0x1b266ac6270c4a)) (q (w 0xd943784cd98152 0x193454746c98d92 0x18361c6860c99bf 0x1a2a053c2b9014d) (w 0x18c11542b986de 0x1060208c6a80c7 0x31ae0e581c90691 0x1812671c64d0dfd))) (q (q (w 0x174c08c4ced8406 0x33ce103860499df 0x2b0a048c09102ad 0x81c20a411f823e) (w 0x33d62e985ec9587 0x1f82142c0b70509 0x2dc4c847e1816e 0x11ee05b847a9323)) (q (w 0x24324edc0b713b5 0x2dc49c490d816e 0x250e05b89429273 0x2a0254ec0b71539) (w 0x2dc00c4a81816e 0x7e05b801e8033 0x2232011c0b70045 0x2dc592488d816e)))) (q (q (q (w 0x2ae605b8ab8964b 0x311a613c0b7184d 0x2dc4d64c47816e 0x305605b8c14935b) (w 0x331a5a9c0b716a5 0x2dc0be4cc7816e 0x5f600c87d0816f 0x1d8267bc12b069d)) (q (w 0x8c3e34cf9876e 0x7c0be4d018032 0x18ec2f74d058046 0x17c2684c1e91a0f) (w 0x1eba685c1e90c76 0x2a72686c0190046 0xf3c1424d0f976e 0xc0c49687049a23))) (q (q (w 0x18d43714d138d32 0x345e04a804a9a2b 0x1d8268cc6830625 0x1fd268dc3850722) (w 0x346436f4d1d8736 0x241460288e09a3f 0x34860d587d2980b 0x348e0e581c70659)) (q (w 0x184a692c3cf0e05 0x1c409e4d278d3a 0xb8c17482849a53 0xa12696c2611a57) (w 0xf0c1424d2f828e 0x1bc4d34d318792 0x924d3c13f0b72 0x34ce00c8023003e))))) (q (q (q (q (w 0x32da1efcb3107bd 0xc4a69ac5a10b52 0x343269bc39103b6 0x7c6804d0d803e) (w 0x34e615982109a03 0x33da69dcc83023e 0x4ac3e74d3d8432 0x33141ed4d3f824a)) (q (w 0x271c1424cc58dde 0x2c241ed4d419a62 0x4ac092889c9a87 0x351e38387009a8b) (w 0x18426a4c1ab0279 0x26c440f4d4b8ca2 0x684405481f850a 0x353e2cc88849a9b))) (q (q (w 0x2b926a8c5a11109 0x276c40f4ae580fa 0x354e1cd880c903f 0x236a524c3b11491) (w 0xb9c5724d558776 0x355e207851695cb 0x35662b485710045 0x1c124fcc06913f1)) (q (w 0x2dd454e4d5b8cbe 0x18e41fe85f096eb 0x16342cb88849abb 0x35462d48d508b2f) (w 0x357e14280b71a95 0x350a188c3110bc1 0x127c2144d438776 0x18526b0c441088a)))) (q (q (q (w 0x292c1f84d638c82 0x359e02886029acb 0x23a26b4c2bf045d 0x25dc31b4d6b835e) (w 0x271e1e389c692ef 0x19f26b6c3c906a1 0x103421f4d6f8996 0x67409c4d7180de)) (q (w 0x181e35186069ae7 0x9926bac7511985 0x35de10d88890866 0x35e6208840f1971) (w 0x3526b1c40d1ac5 0x3a40f04d7b815a 0x33e61d98cf881d3 0x1a741838d4b0509))) (q (q (w 0xc626becd3106a2 0x104451d4d7f805a 0x2d745d24d818236 0x360e169824696bb) (w 0xf42669c3b919a5 0x12be32e84ad095e 0x319a32ec1ad1391 0x47450449c9835a)) (q (w 0x100c0fa85f29413 0x361603386128807 0x361e425861d1161 0x1842615cc2b1189) (w 0x18744204d898cb6 0x81c5044d8b90c6 0xa1405b8d889413 0x19343278ae0816f))))))) (q (q (q (q (q (q (w 0x36361728a3e9b13 0x111a0a6c14d0aad 0x15644cf44478c9e 0x364617b83169b1f) (w 0x17bc21a82950cf9 0x200221ac7191642 0x7fc6b14d938342 0x1bb41da8a4c9ac7)) (q (w 0xf1c6884d958de2 0x1a5435f8b5c878f 0x1f8669887e096bb 0x4fa688c4b50b71) (w 0x346a6cbc0790356 0x16846864d998e3a 0x36763c888529b37 0x35b26cfc0730279))) (q (q (w 0x196c5284d6d8442 0x36860e883128cb7 0x2262507c52d141d 0x18644c748998602) (w 0x28f62d48a3c931f 0x24ba593c1b7164d 0x1aac201492f836a 0x32761f48c9c8807)) (q (w 0x31f2691cd231321 0xfa46684c7d8d5a 0x12be32c84ae99a3 0x26226bcc3e91af1) (w 0x2469d49898416 0x10d635184349a77 0x161a4e6cb451399 0x6cc572458787d2)))) (q (q (q (w 0x344e0e58d1295cb 0x19ea525ca4b17a5 0x10fa32bc4bf0cae 0x2546a24bd38836) (w 0x369634c83509b47 0x35026a7c58f1a9d 0x2a1a537cd3114de 0x6526a0c5a90cb2)) (q (w 0x17c21f4da78292 0x282e505843e9b53 0x34926a4c0791a91 0x349641d881f1aa2) (w 0x356e2d483cf1ab5 0x5f26a0c4191a81 0x5f62c6888d0046 0x2ce44268617109d))) (q (q (w 0x212c30d88b2911b 0x215c30d88cc9b57 0x12f625e8c329b5b 0x2da6d7c69d0695) (w 0x23326d8cd2b1346 0x21926d9c8c50c2e 0x22ca6dac8630c2e 0xec43794927924e)) (q (w 0x185434e864106a2 0x144c20681130c26 0x1eda6dbc57f1306 0x185c4184db98256) (w 0x46441f4831905a 0xfd26ddc1c9039a 0x36f600f80230032 0x36fe34e8307016d))))) (q (q (q (q (w 0x2a6e0c1170271 0x370e62a831903ba 0xf726e2c11b0a25 0x13142e24dc790a6) (w 0x4ac03f8cd89b93 0x14026e5c2250842 0x102c50c8dcd808a 0x72c0e4834c9b9f)) (q (w 0x374e16a8a009ba3 0x1f822eec1b50bb9 0x42c0bc47e19ba2 0x124c64e4dd1812a) (w 0x375e05681989bab 0x128406a4dd98b32 0xa126edc0ad0332 0x17d44fa4ddd8582))) (q (q (w 0x1bb41d886410c2a 0x15fc6db868111be 0x32760298c9c91bf 0xe1e1c383970ec1) (w 0xe2e1c5839d0ec1 0x27aa1cec02f0bc1 0x86c46f49eb8762 0x377e17a83149b6f)) (q (w 0x23b43208cdd19d5 0xee408e88ab023a 0x138466a87589157 0xd941088ca50e9e) (w 0xacc0168755051e 0x333419d8bd7126a 0xccc00382f31256 0x358c48c4211823a)))) (q (q (q (w 0x1f4248cc9b51036 0x4144aa4cdd820a 0x358e082889c92ab 0xe4418c828907c5) (w 0x15fc08e89189bc3 0x35ee0448d7a9233 0x3282634c53318d1 0xfba63bc69b18ee)) (q (w 0x1014232801f0046 0x6bc1ee44058816 0x144a6f1c3830817 0x46c6cf4de589ba) (w 0xfc26f3cad91b3f 0xfec27484e708ca 0x140c20c84210802 0x37a629b8443088a))) (q (q (w 0x184c53381c907e5 0xf4217869b09d2 0x14dc6f485030a02 0xf741da8334807b) (w 0x15f464e4de987c6 0x141a64ec5130a2a 0x137c2894deb87f6 0x339a6f7c5831bdb)) (q (w 0x2a40674ce789c2 0x11dc251801e9be3 0x4860908ade88ef 0xc6256fc0f50a01) (w 0x1e4e0eb88210f26 0x2c5a0f1c76303c5 0x13fa6f9c31905ee 0x4745f94df589ce)))))) (q (q (q (q (q (w 0x37e60d188e89bef 0x298626e868514c1 0x376c0c889650331 0x47432e49658156) (w 0x37ee3e4864a9bb7 0x2fba40ec3f71039 0x81c5114dfd8b1a 0x37966f285069bff)) (q (w 0x170a700c0e30221 0xfca701c5330992 0xec43d44e0588ca 0x381e15b87428f53) (w 0xf8265dc3871975 0x32ee65d83b705aa 0x2cea704c38312a1 0x10046644e0b8ba2))) (q (q (w 0x383e17282849c1b 0x17b2708c0ad032d 0x2e1c40a4e138c62 0x4fc0148156970f) (w 0x29c43d7402981f6 0x208207dc1b315c6 0x20860eb88371be6 0x2aca6f9c0770c55)) (q (w 0x1dc50f4ab380ee 0x15fc40b85b89c2b 0xe5c16c83e2902f 0x385e3208676872f) (w 0x192637682bb0c91 0x130626684c11a19 0x1bb6206850f1415 0x702505c2e512c9)))) (q (q (q (w 0x1f4218fc6a1063e 0x3e43904e19804e 0xffc21f4e1b81fe 0x1a1428685fe9c3b) (w 0x387e107898c8a1b 0xe7650f81dd0739 0x2a22710c0a90f6d 0x4946dc4a8987fe)) (q (w 0x388e6988d3c9b73 0x17e640d85f90a2d 0x1a746d7824b06a1 0x1c44449871a9037) (w 0xbdc08d81e10e8e 0x378418c82af05ea 0xf8c1ee83150272 0x4fa712c39301fa))) (q (q (w 0x3f47128d7f9afe 0x370438e4e258726 0xf8c1da833515b2 0xe1a713c1a107ba) (w 0x6dc25e438795b2 0x38ae34388c89c53 0x10ea4f0c4e713c1 0xd42716c44500c2)) (q (w 0x132c00c4e2f8256 0x104428b4e31897e 0x13846054e338236 0x388e71187b69817) (w 0x12f2712c1a11c49 0x1e5c56c4e35836a 0x38de0d08be71976 0x340a717c2251c5d))))) (q (q (q (q (w 0x16a43824d038436 0xb7c38d87649c73 0x38f610f889c9c77 0x164c71fc52d0a39) (w 0x219c58288069c83 0x2bc450e839b0ab2 0x22a4313862115da 0x390e1a187008c4f)) (q (w 0x254271fc4e51c7d 0x15dc3794e458362 0x188c30d86008de7 0x1a4428e4e478c4a) (w 0x806100861e9c93 0x1b0430fc6311439 0x163c2b385c49c97 0x37262cc8dc89c9b))) (q (q (w 0x12962cc84a50b89 0x2f2424786850a21 0x804558833a9793 0x393e17980f901fe) (w 0x6f2728c11d0279 0x7343504e5380f2 0x1ac1a84e558396 0x14b420b851c9caf)) (q (w 0x2ae462b4e598b22 0x7c011801907de 0x15ac4f04e5b8a5a 0x4c409483ee93c3) (w 0x4f401581389cbb 0x8342088a228057 0xe641c48c9e841b 0x15f425b84509447)))) (q (q (q (w 0xe2416b876318e2 0x2f7c1ee83e10732 0x2c3c59a875c9cbf 0x398e1ff86ec9cc3) (w 0x399626c82eb01ad 0x399e66f806b19dd 0xeb26d0c39f1b41 0xdd41d64e69829e)) (q (w 0x9020b4c16906eb 0x156c228428f851e 0x15fc40988e51cd7 0x1dcc1e086c116ae) (w 0x39b60d787630eb2 0x4f402880530c05 0xb5c3ce49ed93da 0xc2409480f29cdf))) (q (q (w 0x2ca41f0412989da 0xbe40288caa9ce3 0xce419e802b027a 0x92028cac51ce2) (w 0x21762ac856110ba 0x37962ac85af1bc9 0x17c2739c1ab12a1 0xc540e786830c3e)) (q (w 0x212273ac3950632 0x7343094e77800a 0x209420e8e798392 0x39ee1ca897c904b) (w 0x1eb273ec8a112c1 0xee44764e7f88ea 0x3a061dc87c691db 0x1192741c5590dc5)))))))) (q (q (q (q (q (q (q (w 0x25aa2d1c59d0b46 0xcb2742c1cd038e 0x71c00e81cb1716 0xee459787c69d0f) (w 0x7400b81cb0042 0xcba597c3b10392 0x17fa744c8151716 0x1f1a5e0c6011782)) (q (w 0x4341d64e8b92f2 0x72c13b8b87065a 0x2e1e40a8281038e 0xe0c1ca839b1d11) (w 0x3a260e3801d0396 0x3712746c6311335 0x159438e84df0b06 0x1e9407f80fd01f2))) (q (q (w 0x3a3e6e484649b8b 0x3a462b6856708c9 0x29ba749c4d711a9 0x14ac5a34e95825e) (w 0x3a6635684fe9d2f 0x141a52bc0f514ad 0x1ab42ac85611716 0x3a7618086a09d37)) (q (w 0x23ca74fc53709fd 0x16442aa4ea181fa 0x3a962c585549d47 0x1b2c3668db10c1d) (w 0x1c2c5f7864d0d2a 0x3a9e34085149b63 0x1fc609e87f1027d 0x2e925cdc6ad1735)))) (q (q (q (w 0xf428186670d36 0x1c52754c6a50a6e 0x23241ef4eab81f2 0x333400843df8ba2) (w 0x47e1998007023e 0x225c11d828909e5 0xf7c1f183dd06de 0x8ee2e88003001e)) (q (w 0x1d1c0ef823515e5 0x1d8c38d86c10f96 0x2bea11ac3690006 0x177a1b4c5d11192) (w 0x248c1b482350daa 0x1a2c66a85450476 0x4f409c80f901ba 0x1fc6f842358ba2))) (q (q (w 0xdbe4ae88368477 0x13ce26284d115c1 0x151669d8d7519cd 0xf8c1ee82af0781) (w 0x2cea1e0c6c50dae 0x21b236ac5d10c32 0x1eda36bc8d7142a 0x101456085a517fe)) (q (w 0x17a4350854b0e82 0x20ac27281f50a0a 0x215c35288af000a 0x106c25845e98b5a) (w 0x198c31c801f0162 0x1c643db85770cd6 0x1a6c27484e70b6e 0x1a942ac8add0a0a))))) (q (q (q (q (w 0x23260f981f5179e 0xfdc7548b331199 0x231442b81cf0a02 0x362425f8cb0942b) (w 0x18242214af396a6 0x1e43f784d91962 0x1a842ea8e5100de 0x13d40fc8279175e)) (q (w 0x1fba57dc8570092 0x1bc03c844509b2 0x232450a8afb027a 0x220408e88570d4a) (w 0xc6c19285e906aa 0xa84413431b9356 0xc6a14ac275052a 0x1b5c508886d0a6e))) (q (q (w 0xc6e0d788d70d4a 0x52420284f31865 0x14040bc8173153e 0x20343f7856f021a) (w 0x13ce0ce81a10356 0x22ec2f4c70d1339 0xc6e46b831b0daf 0x209e1ff8b7f13f5)) (q (w 0x93a464c3ff03f5 0x347a127c0fd0726 0x15640e7899d872a 0x13fc5f588c8942b) (w 0x2bee0248dcc9193 0x2324599c3ff16fd 0x232657d81fb0d4a 0x14dc46b830f142a)))) (q (q (q (w 0x2ccc6094a1591ae 0x2f3e71884449667 0x3a5a619c56b15c1 0x49c4dd4d7589ca) (w 0x49c09687b69377 0x3a5e51887b69b9b 0x2204754c3571469 0xc6c50a81cf1cf6)) (q (w 0x373447c431b91ae 0x139448e856715c2 0x2d6409c4a158a52 0x20324d3c1a3134e) (w 0x2c1c3db81050742 0x139418c892b1102 0x269a5acc0f50a52 0x41c40687b7083e))) (q (q (w 0x22ec5ac886d021a 0x14a435481cf142a 0x11407a883507fe 0x15ac40649a784d6) (w 0x2d666c28ba6942b 0x36162b9856b0031 0x62211c4231481 0x290657d856d0ace)) (q (w 0x13942938dcd1cb2 0x21b42ac899c9d5b 0x142c002499d839e 0x26742948afa9d5f) (w 0x3ab445d88571d5e 0x3ac600281fa933b 0x142c75688bb133a 0x142c758499d90ae)))))) (q (q (q (q (q (w 0x347a756c9a710ae 0x2b842b9880d0742 0x148428f8549094e 0x13940e78afb0ab2) (w 0x3ab4757886d0a52 0x129e4d3899d10ae 0x139452085910a3d 0x16443844a418a4e)) (q (w 0x159c0838ae10f6e 0x1ab474c85050ada 0x149c2728a4103f6 0x41c48f87b68e13) (w 0x1c2402481fb0a4e 0x269c4ce84a71176 0x159c47c8b52923f 0x1ab448f85031862))) (q (q (w 0x149c384804903f6 0x13944ce84a71176 0x152428f44a7934e 0x23346d98b5a8e13) (w 0x13940e78915123f 0x1246e683f7118a 0x3440c080d6933b 0x269c294899c8303)) (q (w 0x247c462499d8636 0x15240718ca0923f 0x93457087b71226 0x12fc265803b00ba) (w 0x107458a843b0882 0x29066d985291692 0x44c07a87090a01 0x22ec0d6813d027e)))) (q (q (q (w 0x12fc26a84cb15c2 0x32c2384c4e50876 0x2eb24a6c275129a 0x25340fe8b538d5a) (w 0x1edc384841d0862 0xec04480810fde 0xa52218c4e500de 0x1edc5a981fd0e1e)) (q (w 0xe2c40642958d5e 0x15642b587831a3e 0x7ac57d83f910da 0x11cc15b8295004e) (w 0x17842ef8603120a 0x132c4668ae10ba2 0x103420b841d083e 0x10c4220844517aa))) (q (q (w 0x231427281cf11a6 0x269c253899d1482 0xf8a14ac5290636 0x31221c5c293051a) (w 0x13a45a9441f81fa 0x3fc1c682008863 0x24ac4be8da101f2 0x21b4253c2f30676)) (q (w 0x4740e7889f11a6 0x159c5cd470990ae 0x108403f843e929b 0x1dc3e2864a933b) (w 0x9041218cbf1652 0x37fc103840f1906 0x13644ce47c5823a 0x269e2998c56933b))))) (q (q (q (q (w 0x26743f7865d1176 0x124c668499d8842 0x48428985151483 0x1a1c34286330a76) (w 0xfec2f085e515e6 0x17dc0e783f715ba 0xfdc2f088c48243 0x137434285051826)) (q (w 0x2c942068d2695e7 0x320c6c6851503fe 0x203400881b309c2 0x73c08e84a7107e) (w 0x22bc38488d3113e 0x1abc118835f052a 0x32ea57dc3330636 0x13644668afb15b2))) (q (q (w 0x1e5c015806f0f8a 0x19740d787ef027a 0x73c14a88af023a 0x231257dc8d3113e) (w 0x233462b83ff0242 0x73c44f88d30f8a 0x10342998231023a 0x14cc579851517f6)) (q (w 0x47407a8afb1176 0x8c438486ad039e 0x13ca090c295115e 0x15bc2998bcd053a) (w 0x203445d810d0f8b 0x4845f38bf50272 0x22bc1188709023a 0xe0c7414121852a)))) (q (q (q (w 0x13a408389310382 0x33d44ce86310f6e 0x36b461581f507fe 0x1abc1af811d0242) (w 0x8c438486ad0666 0x48618d8295115e 0x2b9a384c7631575 0x1b74436867f03da)) (q (w 0x29024cec1cf12fa 0x15047538513159a 0x1b8c36e84710d02 0x19fc2f145418bb6) (w 0x34ec08045db8dba 0x1d5409e8bd70342 0x1cf43a78d390002 0xecc19d8cf90eb2))) (q (q (w 0x1cf608e8339076e 0xe6431a85410bb5 0x185c73d811d0e7a 0x176e0d78e708a83) (w 0x1e443d6874319f2 0x18a423883990736 0x234c4eb86dd0bc6 0x21b40f688c5113e)) (q (w 0x48442b81cf1cf6 0x124c17c86870d06 0x47447886890a2a 0x26fa314c295115e) (w 0xca445d8c8f035e 0x43412c832b04aa 0xe0c36c839b101a 0x956318886d0d5a))))))) (q (q (q (q (q (q (w 0x1d8c61d83b70bb5 0x95436f8abb0a7a 0x124c31486350c66 0xbe44788515081a) (w 0x150417886830d12 0x1abc44f88d31b66 0x21b40f688c5023a 0xc6c14a88af1cf6)) (q (w 0x9560908857039e 0x18a42f08633162d 0x7b4462868705f6 0x4f43aa8bf510da) (w 0x39ec0908857035e 0x22bc12a811d039e 0x15146524259852a 0xca65578ad31682))) (q (q (w 0x18cc39e8e0b0e85 0xecc1db83290c6a 0x1d5412c83390676 0x6bc5ef813d0056) (w 0x231408e889f11a6 0x22bc73d886d03da 0x215c0e7831b052a 0x19da12cc2550242)) (q (w 0xfdc5ea8ab704ae 0x1cf426a85f7123e 0x231446986310c6a 0x22bc73d886d03da) (w 0x215c0e7831b052a 0x96445d85330242 0x2b4c1cc873c84af 0x23144698257133a)))) (q (q (q (w 0x22bc73d886d03da 0x215c0e7831b052a 0x315a12bc2550242 0x178428a83f7081a) (w 0x14cc12b86870d12 0x231412a82591176 0x215c73d886d03da 0x22bc0e7811d0242)) (q (w 0x13a42824121852a 0x10ec0408b970f6e 0x20fc29984d517aa 0x2c946a942558d5a) (w 0x20fc16982e307c6 0x34c469e8e9a84af 0x132c2dd8ae109ce 0x11ec33e84a30966))) (q (q (w 0x22ec38781af04ae 0xd4c357883f04aa 0x41c711425590da 0x264212bc353107e) (w 0x95c1a9883f1b72 0x7940f5886d0d5a 0x34a416f425990da 0x1d6438e87670236)) (q (w 0xf8c1ee82af0ec2 0x124c29e8c748653 0x6bc09a88f10a2a 0x347c07f832908f7) (w 0xe5417b82f50632 0x227c469885704b2 0x96634488af039e 0x128e30e83951041))))) (q (q (q (q (w 0xfe4159836b199d 0x150612083db0e76 0x1dec38d82fd0e21 0x14cc27942fd87f2) (w 0xa7420588bb09e7 0xd40fc8b23027e 0xbf4013800300ee 0x8c4090889f11a6)) (q (w 0x73c14a88af17f6 0x150416a886d0d12 0x1a1c2f085d711a6 0x1a2430e8bfb0946) (w 0x73c18d8295115e 0x1fc43c18af88007 0x91214ec3d9066a 0x80c08b8c0b0f0e))) (q (q (w 0xfe417e876d0ef6 0xe6c14e82410e76 0x2fec25180030712 0x18cc12c861d0bc2) (w 0x73c44f88d30c6a 0x220418d8295115e 0xe34486870242 0xe5445d84f310d9)) (q (w 0xf6c64983e10706 0x9661598774848b 0x234c120824506d6 0x33d214ec231039e) (w 0x8c43548dad07fe 0x376404c8ae085fb 0xf246dc853b176a 0xa14406856509b6)))) (q (q (q (w 0x7d40ce81a11176 0x21b41ee840b03e6 0xbd459a838906d6 0x1efc38d87a506c6) (w 0x234c41f86370f72 0xc46281211102 0x302c37685148947 0x1d6c1ff84d9022e)) (q (w 0x1b7c3ae839507b2 0x1fbc2518475166a 0x234c14e82dd05aa 0x1a0c0908295115e) (w 0xc46282fd0d12 0x22ea251c31b0c62 0x91c0d7806f1072 0xbf425182d90716))) (q (q (w 0x2314318831b039e 0x1a2423d44a38006 0xf74157877488f7 0x11d423d838b07c6) (w 0xe5417a83191a3e 0x128c42b81ed10da 0x73c4698003118a 0xe0908295115e)) (q (w 0x1d6c08b80dd0271 0x11ee16a83d90eba 0x111c31c8b9b15c1 0x174c17e83ff0947) (w 0x11ec14e8dad1856 0x1ab408686e910ae 0xe241cd886d101a 0x28742ac83830732)))))) (q (q (q (q (q (w 0x1a0c00189d70dba 0xc6c14a88af11a6 0x128a001c1211102 0x36b417e85d30bd6) (w 0x39b445d429d90ae 0x9041228bcd0566 0x227c46981f3053a 0x1ba442b83890732)) (q (w 0xe0c1cd880d021a 0x308c43686ad1102 0xacc38d447b839e 0x17941fc82450ef6) (w 0x30ac39d8b410482 0x1b6c2ac847b118a 0x215c1c4839911a6 0xe6c406810d0dd2))) (q (q (w 0x1ab409088810706 0x73c0018c2310da 0x11ee18d8295115e 0x128e4628c2b0bbd) (w 0x234c12082590489 0x30ca12cc857039e 0xa742e984470c72 0x128c12c8dad05fa)) (q (w 0x1ba442b847b0cfe 0xe241cd880d021a 0x48444083830732 0xc611886d0d5a) (w 0x128a12cc31b039e 0x321a14ec1cf18d2 0xd4c0f58b251b72 0x2034086829d08f7)))) (q (q (q (w 0x15640d781a11176 0x1b7437183e30cfe 0x21b4180883f04b2 0xc6c0e780031846) (w 0x3a5a12cc1211102 0xec44068d3d1b72 0xe0c1f183db0342 0x7940f582570dd2)) (q (w 0x22ea14ec6ad06a6 0x3992251c1af0f8a 0x1bc03c87ef0366 0x7cc14f8c2b048e) (w 0x2f32279c1cf10ae 0xbf461545418ade 0xe2473642fd90ae 0x15041c583e31176))) (q (q (w 0xacc44f88d30946 0x91431882fd0482 0x220414e81cf10ae 0x2034440829d09e6) (w 0x203408688af144e 0x21b40908259144e 0xa540e780031846 0x123c25d42458636)) (q (w 0x5e212cc5bb0b6e 0x96445d856f0372 0x7cc14f88c50c66 0x96214ec7ef021a) (w 0x150445d85bb08da 0xcd43d1810d053a 0xf64374885705ba 0x234c1c183890db2))))) (q (q (q (q (w 0x43435681211102 0x73c0018c2310da 0x29c43db429d848a 0x44c0d98a3115c6) (w 0x388406a44bb827a 0x44c0d98a3115c6 0x1454731878489e7 0x4e40088c0b09c2)) (q (w 0x1bc039807709e6 0xb743f784d90976 0x484440889f0462 0xb4c0e780031846) (w 0x55414a88af048a 0x247c1fb825480e7 0x7b40f281eb1a06 0xf741d8807310ae))) (q (q (w 0xc611886d0602 0x484440831b039e 0x2c92039c29d0c62 0x135c1a98089101e) (w 0x434180883f0946 0x1fbc0d788bb033a 0x20fc23d42558356 0x954039429d8602)) (q (w 0x308c43681211102 0x13ca039c1cf0006 0x16e43db8de500fe 0x2b7445d8ae30b6e) (w 0x15dc12a854109b2 0x220441f8a3114de 0x43416986ad0242 0x73c0018c2310da)))) (q (q (q (w 0x1fbc0d98295115e 0x11ee122885705ba 0x30ac251c559155d 0x73c0fa8dd1118a) (w 0x30ac25181788977 0x73c0f9829f118a 0x220425d8db908f6 0x308c436810d0242)) (q (w 0x1cc18d81cf0006 0x215c16e87ef0366 0x9541e0447b848a 0x1b7437187590ee6) (w 0x234c23d8383181a 0x73c0018c2310da 0xb5403981211102 0xa74122885705b2))) (q (q (w 0x73c0018c2310da 0x2fea039c1211102 0x1e6438a863714c2 0x1744037821284ab) (w 0x298454f868b01ae 0x2b643df86370bae 0x73c07a82550e9e 0x24638b872f0122)) (q (w 0x45c27080f701c1 0x6dc26d8d9f0122 0x158431888bb05fa 0x30341b6855908ea) (w 0x1fbc3ba8b350d8a 0x215c16e82d91566 0xb4c356889f11a6 0xe6c0d083dd055e))))))))) (q (q (q (q (q (q (q (q (w 0x2460e78c2310da 0x1edc37483751801 0x7ac69e82571b72 0xec4048835303ca) (w 0x20340d0839b07ba 0x21b4356824500e6 0x48444080031846 0xc6c14a88af039e)) (q (w 0x5c430581788007 0x2461cd8c4080e7 0x305a070c58b1579 0x167c20241218d46) (w 0x91620e8c568427 0x336212ac56b0a05 0x2a44b38965057e 0xa562b7871e84af))) (q (q (w 0x1ab427481070a05 0x11407383f0853b 0xc6e1cd8c2e85fb 0x35ba1b6c70b1679) (w 0x11742ba43758c7a 0x105c00c43c188a6 0x11e4682447b9572 0x3412251c5490942)) (q (w 0x131468244bb8ace 0x1a946fa44d189a2 0x1506568886c89e7 0x4422a2c3cd10b1) (w 0x4bc42c45db8026 0x130c2678d048bc3 0x1ad434781c48987 0x17ae40488588bcb)))) (q (q (q (w 0x2bda305c42717b9 0xfec682462989ca 0x13942118245141e 0x21bc48e84ba848b) (w 0x9146da86a9106a 0x33d2122c52709ca 0x128c21d44238c72 0x20d2251cb15083a)) (q (w 0x15ac3fb81a719d2 0x136426587db1a0a 0x69e41a886f0966 0x2243ed81ad027d) (w 0x3d40d3844500de 0x186c42083ff04d6 0xffc41a84a310ca 0x1f6c0d6813c834f))) (q (q (w 0x44c5b0806f0112 0x3412251c4e5122a 0x128c26584a10b3e 0x69c6da8d8b162a) (w 0x91443041a78a52 0x49c3e841a7834e 0x128e1698676848b 0x25aa25dc4370a01)) (q (w 0x26143ed46e983de 0x156443084b309b2 0x36dc436471589aa 0x4742a2471f9542) (w 0x1cbe0d78e5e8a8b 0x1d405f8031027d 0x14ac272851c8063 0x1cf631d8cf4817f))))) (q (q (q (q (w 0x1db62cf85a51a09 0x5823b9c1af10c1 0x169c436416189ae 0x1e1e26c8c528f0b) (w 0x170a324c6490de1 0x6cc74a45c38986 0x172c38a85c68f33 0x1c5621385208b8f)) (q (w 0x1e96040841b1c39 0x4b427285291275 0x1f160858cdc8f73 0x2ffc41980e307e1) (w 0x27cc3fb47f1817e 0x1db4407c5590ae6 0x15b468248358aee 0x20d4430859110df))) (q (q (w 0x4b412248358a92 0x53e0a78abe848b 0x20d641a89290ed9 0x139420082450a3d) (w 0xbe470348f1906a 0xef45488339067a 0x160448fc3af0af6 0x18cc0978859075e)) (q (w 0x25844cd81130526 0x1aa42ac851f10c6 0x218447885050a02 0x20d4272886710b6) (w 0x15642b78e7c91e3 0x3ac23048f191e2 0x139423d84010aae 0x392428f85551277)))) (q (q (q (w 0x23c428185010d1a 0x23c641a84e5102a 0x147c28084070489 0x91627288f1106a) (w 0xe8c2f0c91f0bc1 0x1fdc40789610b02 0x15642b6857310c2 0x119c28f8113048a)) (q (w 0x219c42d883511e2 0x44c2f0424589ca 0x15dc28f886710b6 0x25841d185b716ae) (w 0x21843fb86c10346 0x13942ac856d0ae6 0x1ee43e243a388ce 0x1b242de45e18fee))) (q (q (w 0x1b043788bb10576 0x6bc1c588528b7b 0x156c3c885bd0dba 0x147c2bb86f1133e) (w 0x119c272886710b6 0x1f12364c8610d82 0x68c43287f70e2a 0x1b043648b570d62)) (q (w 0x245c430824509ca 0x4b43e246c989ca 0xe8c26788d48e2b 0x1b2408980f51ae6) (w 0x1c543fb43a3848a 0xe8c43081390346 0x91407a86c90226 0x1b262b589de8747)))))) (q (q (q (q (q (w 0x148c62e84251a0a 0x13943e2876d025a 0x176a38ac3a3048a 0x44c24145db8036) (w 0x3d43fb81a30272 0xe8c3b682450e2a 0x162c2c88d048907 0x2b40b688d48b23)) (q (w 0x67c03787db09a2 0x3d409c813b033a 0x5b408988f882db 0x120c43082451a0a) (w 0xee42f5416d8746 0x17140ce839b07ba 0x5b42b383a30b22 0x218426a848310c2))) (q (q (w 0x5b612285e10906 0x5b2122c68d0aad 0x206c2f6416d8a52 0x1a341fd893a8747) (w 0x14743e285030a02 0x20542948b190f72 0x1f14280448389ca 0x13463dc852907f6)) (q (w 0x1d0a2c8c6a51d3d 0x178659f83690716 0x1fda2f5c16d0f09 0x1346430856109a2) (w 0x14ac5f687f11055 0x1c2c2e1471589ca 0x15640b6886d0a4e 0x156422b84d10bd6)))) (q (q (q (w 0x170e4968cc689a3 0x120e2ac85eb0905 0x120c3fb856110c1 0x24ec56f81388edb) (w 0x20542ac847b0d96 0x120c3fb81a109a2 0x44c2f585551c7e 0x13940b6886d14fe)) (q (w 0x21ba241c76d0a4e 0x146438244d18ace 0x100472e8b488a33 0x2cc44f68caa8a4f) (w 0x3fc75545eb8ba2 0x1e162468bc88edb 0xdc61b882971bb9 0x24aa08cc68f0231))) (q (q (w 0x1ee650f80ff005a 0x64211dc4cd0475 0xc1c0a383511212 0x203e07e87fe8fe3) (w 0x313a017c02f07f1 0x1084640481b81fa 0x21be2778958906b 0x1c8a46ac4ef12d1)) (q (w 0x1c8e180832b068a 0x88452882cd06a1 0x12a4546802291e3 0x11fc2238022922f) (w 0x184223fc5f30bde 0x1a843678613122e 0x1aac2e9830109d2 0x2364192847e922f))))) (q (q (q (q (w 0xdec48b872301c6 0x1a841be83770d9e 0x1aac18085d309d2 0x8845d0828486f7) (w 0xdec01086ab0ba6 0xa141928d0686fb 0xc0407188f1069a 0xdf41bd80210d56)) (q (w 0xa94197437d8ba6 0x11fe35581f30bde 0x11fc142812511e1 0x174c010837b06fa) (w 0x1f543e7437b8602 0x11c41a83ee86fb 0x174c0f9847f0be6 0x11e1bd86ab0602))) (q (q (w 0x7d42f98a1907dd 0x1844307822507e2 0x3a141bd86ab0ba6 0x10ec299837c88ff) (w 0xfc43dd85ed0cca 0x100c1ff80f10006 0x11fc320864d106a 0xdec35585d31d0a)) (q (w 0x109e2138c8086fb 0xfbc204864f0031 0x1f3c42e899a8813 0x115422d8d891cb6) (w 0x17cc2f681f50c62 0x11c14289cb0812 0x184c3078e790442 0x109c1bd86ab0602)))) (q (q (q (w 0xdf420e85d306fa 0x12e084804a808f 0x17b21bdc2d50ee9 0x12221bec6a9080a) (w 0x15ac2ed40418082 0x1016273850509fe 0x502204c90b06a1 0xe8e1ff86a90746)) (q (w 0xac424c853d12e5 0x2bb41ed86f10dde 0x25843608a1d08ea 0x15b46864427872a) (w 0x1a6c5a3447f8ace 0x199c0458039174a 0x14dc21d844109b2 0x1c8e16e80908de3))) (q (q (w 0x1cf635483ff0e79 0x23c61f883ef0881 0x1b8c157846d0e85 0x2c3c59a83e307ba) (w 0x6f607e81bc9217 0x114e22984570b55 0x245e5598d9f0e2d 0x1b74662847512e1)) (q (w 0x1b7c29e86c112c2 0x2a4446d84990d82 0x1a5436680b6923f 0x24b63568814816f) (w 0x24ee20586751d12 0xec41ee819d1295 0xe54496494b8e16 0x14cc4a5892d9d12))))))) (q (q (q (q (q (q (w 0xec449d882909aa 0xac02c811e9297 0x47467588e9067a 0x2fbc16089b0823f) (w 0x1aa45f2495986da 0x259e09a83dc92cb 0x1afc33f8c3d0e09 0xf6c14686dc92d3)) (q (w 0x15b444243db8732 0xb2411349918ace 0x26760a381968593 0x3a1a4dfc59b1a69) (w 0x1c1c2f249cb8d5a 0x24c635689308bcb 0xbf2404c5951011 0x4343e242fd838e))) (q (q (w 0x53e185814e8f8b 0x380a185c1b71bb1 0x14cc48e49df8ada 0x283e2758ea4923b) (w 0x1e0250fc1b71d25 0x139c36447818a6e 0xf6352803c8d93 0x78a464c5371191)) (q (w 0x6cc53741e38c46 0x294630d8cf29463 0x39c2530c0f91b21 0x9bc7374a6f876e) (w 0xc7e355831e84df 0x3982137c26f1959 0x185c4f646ab95e2 0x16f65a285bc93db)))) (q (q (q (w 0x17aa485caf11215 0x13541b645eb8c2e 0x18e40208d5c94e3 0xff61fe84228083) (w 0x108e38586cb1bf9 0x35ea53fc943152d 0xe6464d4a9f85da 0x2afe2cd8db09573)) (q (w 0x1a544d882bf0c21 0x924148897c95cf 0x1a9c51b4af3873e 0x14f436f4a3786b2) (w 0x18f4244453d8d86 0xa242ef4af9813e 0xd9c1b2833895f7 0x8ee04c823a86cf))) (q (q (w 0x144a58bc10518d9 0x290608e89f11482 0x1252594c4db1721 0x123c5d844958926) (w 0x34241424b318922 0x65a59ec69d060e 0x11bc0a2816f06e2 0xacc15d860488df)) (q (w 0x2d4e12984429683 0x238a5c8c56f1805 0x2b12471c61b040e 0x1c4417c80df0572) (w 0xa4422f87470e36 0x17445ad8b3f0066 0x5242b4855681bf 0x139c2b389fa8573))))) (q (q (q (q (w 0x9a41d980508e23 0x18ec21a405184e2 0x1b2c2d0870084e3 0xb2c6d4822a958b) (w 0x2eb61aa86ba9743 0xd325e4c56b0381 0x45409c4bcd8602 0x2acc65d871d15b2)) (q (w 0x157c36d4bdd8342 0x2fbe30b8b3e97cb 0x4fa165c2cb0a31 0x2b4228cc1391be6) (w 0x305e43589070d4a 0x118a5c6c2d91719 0x9ac4318c0506d2 0x44c206813901ea))) (q (q (w 0x2c5428f851d10ca 0x2cd42db8577091e 0x305c0d38c37161e 0x13940b6852910da) (w 0x69e0d788670906 0x218c6da83f70bc1 0x1ec73186ed096e 0xac08080091772)) (q (w 0x2cd44338139027a 0x15e4485839b0966 0x16ec42d85b7091e 0x1cfc39585f7035e) (w 0x218c6da890488c7 0x1a4c3828b3d0c82 0x1f4410c8bf71b4a 0x2164013825b079a)))) (q (q (q (w 0x44c08e862b0a1e 0x20543b182ab08c6 0x2cd4587884110ce 0x15e448588a10aee) (w 0x16ec42d85b7091e 0x2a7a231c5f7035e 0x12dc68287db0366 0x1a5438f45e188ce)) (q (w 0x21941d888590f36 0x1e442318c9319f2 0x27842f0845104de 0x15e4259890b1142) (w 0x16dc2dd8577091e 0x216c4338b0f166a 0x69c42f8841035e 0x246c4fa8b1e88c7))) (q (q (w 0x8645fb45e18436 0x1aa43e88113167a 0x1c8443180270056 0x17844328e33131a) (w 0xaec1db885904b6 0x324c15583b10566 0x219c40a826f0e86 0xaae60581af10b6)) (q (w 0x2cdc08d8e1f10c9 0x18c40e983b3027a 0xf8c60683dd017a 0x9b41c48d2b0c96) (w 0x1e7455c82ab06c6 0x1d5c0d788150b5e 0x15843fb86e51082 0x216c2ad87910f92)))))) (q (q (q (q (q (w 0x170a136c8670abe 0x36943ed830715ca 0x1f4410c803117ee 0x46c31580a7004e) (w 0xf3440a873510b6 0x11442d885770226 0x216c433855b0afa 0x1fdc42c825b0abe)) (q (w 0xaae241885f0ac2 0x83c606898d03a5 0xf4c16b87630c96 0x1ec55c80930182) (w 0xac0808009014e 0x1b94155813d0272 0x1d4439c87270b62 0x114439887351986))) (q (q (w 0x156c2be87910f92 0x2104433855f10b6 0x120c42f8c170ac2 0x6cc54488628013) (w 0x1f6c4c6808909b2 0x1d0c16b82b1055a 0xf7416983990712 0x216c433800907c2)) (q (w 0x16c42af855b182e 0x2104241885f0afa 0x262fb85610fee 0x35c54f80991a09) (w 0x1f6c04484d90366 0xe641f182d305b6 0x1fdc433811f19f2 0x2a8434a879a8127)))) (q (q (q (w 0x216400483cd10ca 0x15f43c889e10126 0x216c43385770b62 0x1fdc2af855b1082) (w 0x26241885f0ac2 0x216c433826d08a1 0x120c42f855f0ab6 0x44c1d140938966)) (q (w 0x341428b8db50c72 0x24c245840f0f0a 0xf342f085b910ca 0x1fdc42c884113c2) (w 0x305c241885f0ac2 0xa9c243863e8127 0x18d449182488183 0xa9e2bf8d5484db))) (q (q (w 0x74a13fc27f0f95 0xaae3c887c9180a 0x256215dc59b0b8d 0x108c38184c3134a) (w 0xf4e38588150c9a 0x209a243c70b17c1 0x171e299856f1806 0x2ab22f0c5e910d5)) (q (w 0x10845d147038ed2 0xaee0ce82ba8e3f 0xd443f8821f0509 0x2a2a398c12b1a62) (w 0xbac707473594f2 0x178635785e08e73 0x151a39fc6a30a5d 0x5b443647f18d46))))) (q (q (q (q (w 0x17840d38860904f 0x164446483c49237 0x2dfc01d896a878b 0x25e42a048c98d36) (w 0x217c352854710b2 0x248e2f088611236 0x2d5c3c8885311b5 0x216c43388130ab6)) (q (w 0x1b045de857f11ca 0x217c2f08861035e 0x150635285411236 0x6bc1ff8aa30789) (w 0x2b44436885f0afe 0x248c352854110c6 0xf162f088611236 0x15060d485610b75))) (q (q (w 0x19da2f0cbb90021 0x474612463d8c7a 0x241c1e2491b8226 0xe2c12443c58d5e) (w 0x39b42ad85bd120f 0x2d5c46d85b711ca 0x1b040d78237054e 0x216c43389238afe)) (q (w 0x27d643689598666 0xd2c38e83091c31 0x10241b08853044a 0x27ec4318d8b04da) (w 0xf14435885b10ce 0x17d41a84a798762 0x44c08d8a790436 0x190428b84dd0d0a)))) (q (q (q (w 0x2ec424a8a630762 0x13442c28c0b11b6 0x1b244504a798916 0x119c3198d050492) (w 0x218c2bb88530f22 0x2ec436386ef050e 0x19043278285167a 0x1a7418385f51a96)) (q (w 0x219c40a86990d26 0x86c53c86c110b6 0x100426e84fe8beb 0x4943e885150a66) (w 0xec41a88e2f0226 0x184420686410dde 0x178a544c21b1112 0x9c36d81df08e2))) (q (q (w 0x4943e8874b0c66 0xd44717875d193e 0x219c1d883b50776 0x178e3608bbd10b6) (w 0x2a2e3fb88a118bd 0x6d415c84c30529 0x1a6c2e785e31516 0x86c1188a890d2a)) (q (w 0x2ef44e685770bea 0x1b042fb8a7910c6 0xd443428932953f 0x190437783b10bc6) (w 0x1a3c4448611081a 0x218c5de89cd153e 0x8c453c86c10bee 0x2a222f1c5f50436)))))))) (q (q (q (q (q (q (q (w 0x1b042f186a90ba6 0x367c71345e38bea 0x1fdc45081a11566 0x28822fac85b10ce) (w 0x2ef44e64889812e 0x171c2e288630aee 0x135429986c1036a 0xeec38489cc9267)) (q (w 0xe5c12486df076a 0x1fdc4508a8b0342 0x219c2f188411266 0x29e436085f710b6) (w 0x17d4420439790c2 0x15bc32784191282 0x27d4430839709a2 0x5b442f439790da))) (q (q (w 0x2fda1cbc86d072e 0x86c1cb8309024a 0x20d434e8bf68bc7 0x17d609583970436) (w 0x1f440f380871a59 0x205413c85e30bea 0x145c42f45e38436 0x25042bb851b081a)) (q (w 0xd4408980b7198e 0x178c4a1821b1b7e 0xe5c3268397102a 0x4e40158010816f) (w 0x302c0d78cbd1b3e 0x246c385857710c2 0x1a5434e8a730e0a 0x205458f860f044a)))) (q (q (q (w 0xd8432686e510b6 0x21041cb83c510be 0xf4c430451b816e 0x367c28b81af0aee) (w 0x399403945e38236 0x341404a80850ae6 0x96c4f081b30fa2 0x443e28d970fb6)) (q (w 0x2dc420885b0fee 0x18c463945f5872e 0xb4c19a84d90cee 0x17d43918a270fb6) (w 0x193442d88670e3a 0x17d605b8841072e 0x1f44121830905fd 0x17d4013807703b2))) (q (q (w 0x10642108bb90bc6 0xe5c1b0851b081a 0x21ac42f88410c3a 0x1c1217fc0b7078a) (w 0x146e34b84dd16ce 0x1aa414289b11325 0x146c32d85d30e7a 0x20543268cdf081a)) (q (w 0xbfc431885f072e 0x2dc532839685ff 0x2de1cb83cd05fe 0x218217fc0dd0d15) (w 0x156474643979246 0x21041d1c9fb0746 0x2dc432861b1b6a 0x29f22f1c3c510d6))))) (q (q (q (q (w 0x218c2e8826d196a 0x219c1188d810746 0x217c05b88650666 0x1a2a1d1c5e302da) (w 0x17d62e88a7d11a2 0x171c32dc5591cf9 0xe8c2fa886313f6 0x8a442f85e30a1a)) (q (w 0x1bbc1dd83b11762 0x5b436080b710ca 0xa5432d85c48453 0x6d454543a38a66) (w 0xe8e46d85770746 0x27ec5a18bbd10c5 0x25842ac855d0ac6 0x216c43387f71142))) (q (q (w 0x2be4398450d8d82 0x24741fd823b0d26 0xa5425287d111de 0x15bc12d81b51806) (w 0xe8c1d886eb0a1a 0x1914321853309aa 0x2dc43288150452 0x5b44ac885e8453)) (q (w 0x143411488608a1b 0x2f9c52b89608453 0x10045c887f71142 0x4ac09287d10a66) (w 0x217c1cb82290226 0xccc42d886702da 0xe5e0978b1c8453 0x194c4c6837d10c5)))) (q (q (q (w 0x27dc38086410cc6 0x1ed46d781ff0d32 0x118c11883610812 0x30dc48588a113c2) (w 0x2dc43281af10b6 0x15f41e683c510d6 0x21b41cb885f0af2 0x2dcc4fb45c790c2)) (q (w 0x7fc0e0869910c6 0xd8420480f50f6a 0x6bc42d82310a32 0x217c1e683c510ca) (w 0x8a443680b7072e 0x16bc22880090bc7 0x219c2e385590abe 0x217c2bc857d10b6))) (q (q (w 0x2184114886d072e 0x262d780088b8f 0x21942e3861b08c6 0x2184114886d016e) (w 0x11422e3c3c510d6 0x24c30d85e30f0a 0x16dc2dc85590ab6 0x216c43385c711ca)) (q (w 0x21ac43281af0666 0x21841cb885f078a 0x171e114886d016e 0x1e441b48dfb14f9) (w 0x1043c281ff10c6 0x24c118861b0812 0xf34199885b10ce 0x2394436839710be)))))) (q (q (q (q (q (w 0x12cc2db855b0ab2 0x21ac05b88650b72 0x168468283fb078a 0x6bc2e385770b52) (w 0x106114886d10c2 0x398c4318db50469 0x27842708bb91c62 0x4e401587f70202)) (q (w 0x24e1e2886b10ca 0xe6c080c90b0b75 0x6cc5cf42358ac2 0x12dc68287db015a) (w 0x1cdc718876908ce 0x8d43fb809313c2 0x2f7c42d88670afa 0x24e0d7813d00de))) (q (q (w 0x302c7198cbd0021 0xac09c87d10126 0x104089812b024a 0x219442d839710be) (w 0x6bc114886d016e 0xac4302404190c2 0xab65a083e1055a 0xf741d8870b0e01)) (q (w 0x15bc45086df0d7e 0x1c2c24382bb0ab2 0x8a443682b18a66 0xac6bc42bb8082) (w 0x21b42cd82ba8b8f 0x110a020c0410452 0x103429984e70986 0x139442f81130a2a)))) (q (q (q (w 0x1fda114c04109ba 0x4f43e881a11722 0x14cc114806f00ba 0x8a602084e90226) (w 0x4c043836114a5 0x17c1b089488577 0x205415d87d10102 0x10427480b7078a)) (q (w 0x20f468242bb8452 0xe8c27a83fb10da 0xd2c6b283b1087a 0xf1434f881506c2) (w 0x305415d85330452 0x10427384e90fa2 0x144c2bb82b08987 0xec41d1886d0a8a))) (q (q (w 0x3054261821906a2 0x13a426e869f0fa2 0x104272885f09ce 0x10046b042298452) (w 0x14cc15d82290026 0x8a602084e5016e 0x16a421f84cb1a09 0x1004273869713ee)) (q (w 0x13a410c87d1010e 0x2184286886d0082 0x29f420686410452 0x1ba44318db511c2) (w 0x21940ff82190fa2 0x104274869b016e 0x144a158c3c510d6 0x1f44491886d0126))))) (q (q (q (q (w 0x216c43381130256 0x13a426e80b70666 0x218402084e510be 0x2fdc43640938452) (w 0x10434f80930a1a 0x24e158822910c2 0x44c28683610f69 0x217c26e869f0a26)) (q (w 0x2184049804109ca 0x1cd2158c3c50452 0x21b41e689f706c2 0x2dc15885770afe) (w 0x139442f869f0d2e 0x8a443083c50082 0x11b436d40418126 0x702049c55f0b6a))) (q (q (w 0x22470e40b789d2 0x1a64165422989b2 0x103458f88648563 0x320c5dc81ff040e) (w 0x47409c802b0022 0x69c3cb885f17ba 0x216c433886d035e 0x104420885910c2)) (q (w 0x5b44bc885e834f 0x218442c81a702db 0x5b443041a78082 0x25ca0b6c04110b2) (w 0x8c423142bb8ab6 0x21840b6886d034e 0x339a165c3c510d6 0xac3aa80110012)))) (q (q (q (w 0x15843b9813d0272 0x216442d811d0596 0x21b40d382310082 0x8d2004c86102da) (w 0x120c23142cb8352 0x5b443681a70462 0xf14435800910be 0x13541d1400990c2)) (q (w 0x10442c83b90012 0x164c638885e82db 0x2402088590aee 0x5b4436800907a6) (w 0xe8e4b18008834f 0x21b4385864d034e 0x325a0d3c00902da 0x474567885f081a))) (q (q (w 0xcdc19e86870226 0x21ac30d83a311d6 0x2164103859b078a 0x29221e9c0090082) (w 0x217c19b8c970d2e 0x44c08e840d0d0e 0x190465f86050c02 0x2164103800907a6)) (q (w 0xf14435861b0082 0x21b438581a710ca 0x69e004884102da 0x164c38588151539) (w 0x17c11743d38012 0xba40f4825f04ce 0x24142068e3e83d3 0xf4c0f488631b6a))))))) (q (q (q (w 0x1041e2835d10d6 0x164c32a8641034e 0x5f20f4c8650012 0x14cc55b8be107f6) (w 0x194c0f484d109aa 0x1f6a0bec0090e16 0x29ac3c382d319f6 0x2438583a3034e)) (q (w 0x7a6413817d82fa 0x2a4412fcc1919d5 0x10442c885f023a 0x5f443683b903d2) (w 0x106020885910ca 0x1040b68abf10d9 0x260048815034e 0x1a343678d091abd))) (q (q (w 0x6d414a40418ba6 0x32220bec59b02db 0x273a0d3c11d19b6 0x4545e341e988e2) (w 0x283c751801e822b 0xf1664180108747 0x1c0a1e9c9e30021 0x5945da4035806a)) (q (w 0x118e05581b3032e 0x1ecc273837301e5 0x2ac0548a05050a 0xdce4168191015a) (w 0x1b24238c3770509 0x2b40c580ab140a 0x62e04c8097105a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17047003262),(2,1026920227353051177),(3,1491011),(4,1474612),(5,2150098844208105591415719610859524),(8,19949194611137382822494212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,270233571774644229),(21,2147663877),(23,178125984538633),(24,360305563516649477),(26,32039854985043497856811029),(27,7674638256168252850309),(30,1121523315573915796),(31,8117414157133615939717),(32,9261305982424897101986),(35,127008962437301),(37,59244043621148172366184581),(40,297270014690721814),(43,981902380337037398),(49,1035923583082487951),(57,66497561681378247422673036),(72,3221463057),(73,67076719624269),(81,8523374642),(83,1216014784571498502),(87,127006881996969),(91,125908846542995),(93,7969876198701979140116),(95,136904097587398),(96,15906668685),(97,9187514494830830223527),(109,342311506978865158),(111,1182081070102621274382749162847808696671707142),(112,1013430327178879126),(116,262473513614020486333089488900),(119,1121523314164293729),(120,15504023716),(125,62870636630565721706995752),(128,29319845731931171890626592),(138,17614360195764928077450771906454282244),(140,140204176105638),(143,391847256132943900),(144,1121523316177797284),(145,1148548762098712766),(148,968374535534575763),(160,15839568036),(165,9224371956933029240979),(166,75566055071195379099197597),(167,118210050556051),(172,8117553784115428565140),(173,81917643251765),(176,1153061707440652433),(180,121508719853723),(182,123709957996701),(187,8228238752157111845004),(190,140202833739933),(191,8228238735114278961292),(192,8228184702363708260488),(195,10000015382),(197,564557785452067958995228401764),(211,572018181410316326),(222,29139004432392),(223,136351858475049),(224,125908847050900),(225,2089209),(226,140204444541154),(233,269902968788186869195566759980),(239,10773132750418941878276),(240,10773348923201055662084),(241,4095636594410358423596),(244,8187912261),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(256,2150098843603716459575852614696964),(260,4464575992130506661895),(262,56630687752199),(263,10846928735012546469894),(264,3763527634444456624148),(265,1031446924644434117),(275,819750800968704134),(276,125907370320017),(277,1035923583082487942),(278,1035927981128999046),(279,1035927981531652230),(281,279256165937225769),(282,3579073717151499288605),(283,8523309088),(285,923325895078453383),(290,9039904516195934159002),(292,8523710524),(295,11073396765),(296,572017632325853239),(298,9002997515050005274772),(299,42207532655818064186526375102639046791),(300,12396648917279309037584),(301,12282208403),(303,4095641102958056628246),(309,15369691284),(310,572014334059495469),(311,262470492148165809932799000625),(312,633900564196012429998330060968),(313,1806001728584532012),(317,572010485164728400),(319,13540410107939457957927),(321,17614360195764928077464284904494039061),(322,102266259734690),(327,3837197513300155637798),(330,1013431975908999325),(334,120960776052883),(339,69825498636335),(341,1405111662285900627643193701845583060707852332),(342,468430990793367584),(344,631415012194254306317853589671),(346,30239925592079),(348,9224385468831423414429),(349,2251609940124851405077418514858030),(353,4564057206446336809721012212007047),(356,819747502366515334),(357,436898647113220125),(359,131401304367238),(375,262463237744594295481530769412),(382,896314743211597958),(383,549493036112060435),(389,1013423728363749521),(390,2576140873485902440565880637571116),(392,31435797993673398306627605),(397,69822679613469),(398,6198813155830516449320),(399,75566313352634558552907941),(403,846777897163456660),(404,17614035677211874224287235610173915140),(408,828761848849604741),(410,1819512527466668073),(435,33539064520726),(436,468430992873742368),(438,1148544913673683120),(439,454914143926263849),(440,105016045478050),(441,2542562654616897225127836373165316999220330596),(442,140751247114413),(444,981889732597473426),(445,311992928758686608703602655273),(446,1062975421309206734),(447,1153061707239088283),(451,32038969464750270773895174),(453,7315234848),(455,6174498845),(459,17114521783),(462,3837377684773577949189),(465,8302007728900404772999),(468,12685050031),(469,12685050012),(471,8523595831),(478,2576128490155799620174094440783916),(480,123160135065756),(482,1764733060227529649316694904061956),(483,140200551743650),(488,76774980719648480066453646),(489,2109534022582507853443204684857350),(493,8187789357),(495,3837386693622570016800),(498,80273342496835),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,178125984538628),(510,134155922612429),(513,125909249466501),(514,9002997515049065939079),(516,9150440845105727586454),(517,6510067772),(521,1468220762757849094),(522,1468229558850871302),(527,3557064733),(529,140203236532443),(531,572013232198762549),(532,1035945575865442438),(536,118760410620051),(538,633900564454280362779431305384),(547,15503999183),(550,8412683654554367066212),(552,15053020595190753755202),(553,1144037465621446861),(554,923326993851793540),(556,119688342114800850189107244),(557,932334193106534532),(559,722988418740655753939327975428),(560,986377388634980484),(561,67103057689934427164221585),(562,119860593524899),(564,57181383303245),(565,68010194749477172465172628),(567,549698878387692531539994853516),(568,1130507421997170850),(571,1076480171736342663),(573,981902929958592674),(575,1013431426019033128),(576,1148536666665402575),(578,1035950524204638342),(579,140202833854684),(586,8523472967),(587,38387453479846891496267846),(589,968383332164452484),(590,1121523315238371524),(593,130857723101233),(594,68010194893606654997430422),(595,32038969437732522105798678),(599,8818584112558756855958),(603,53331481591825),(605,990910679304274057),(606,1013430876934627488),(608,981899629007347752),(625,19949194611138482535448580),(633,1121517268192919748),(640,120960776175764),(644,1130537661654302868),(652,15089828501748629897236),(653,9408911450314413629510),(659,1040449724644516002),(663,136905574064343),(666,16711950520),(670,6376087612),(672,6510215197),(675,1121530462130856105),(681,1098998720098427028),(682,999917878962176135),(707,1947346557761475209648865485570052),(708,108312969494662),(712,136903963328708),(715,9408956494009484279928),(721,1148540514956050595),(734,38386863166017186210267197),(737,77078245372370848803291298),(739,2150190460839210870385626239385618),(740,9445881507354093674656),(742,140752589652128),(746,15436906723),(748,4021845122763840700453),(749,98966516703367),(750,1013431976714281105),(752,215422725472703844147861176324),(754,140204444541144),(756,2040033),(757,164714279950016639465063052577125869699076),(760,129757741613220),(764,3874280177923510427670),(771,1153058409173934249),(773,1040450275608289415),(774,3959857188),(783,15905800245),(787,876630),(788,14497276039),(789,1842020080779714564),(790,7248240693),(791,855784546662424726),(795,1639370194458083372),(798,1071971074282225837),(799,130307430383788),(804,13503588686185123004494),(805,1648386740299874350),(811,140751381332143),(814,53329065590801),(816,1144045712428351662),(826,6510067765),(828,9408911464060658778288),(853,217709476692000),(856,572024229798355023),(859,1130537661654139028),(860,127008962560166),(867,69826371084375),(872,139654822838458),(874,3800484196078147936288),(875,139654687866976),(880,549494686051049532),(883,14563614787),(884,125909249368197),(886,7674728292422779461664),(888,636376444348244054507722424417),(889,122604070223934),(890,77682892848727232232439986),(891,141304090280127),(897,32039854985043497856811012),(900,2211045118801780238390740591689772),(904,15369773275),(905,6509740040),(906,1121518367771648162),(907,1787965337157812228),(908,1121526064957112516),(909,1751958533056086060),(910,1823994134176776196),(911,1040450275138216071),(912,1842008532686258180),(913,2751701009),(914,19948751844240868136501252),(915,3252489),(916,3318025),(917,3350793),(918,140203236540623),(919,32040113279987428408877073),(921,3318031),(922,72241804080033096134967464),(924,102266460979345),(925,468429889805295621),(927,136904567431383),(928,73752740119740881652908180),(929,262470492037476332793191841836),(930,3318043),(932,3219749),(933,3252517),(936,3252519),(937,1031424932129874068),(938,47832446869511),(939,3350823),(940,1769972931565568044),(941,14646976032994075500562),(942,1783483730447679532),(943,990388907281733631615105925138),(944,1819512527466643500),(945,1842030525603495980),(948,14352044320389790793794),(949,140203035205839),(950,1769950940997263366),(951,14499618272979467206722),(952,262470492332655769768214151186),(954,38085074311363111413989420),(955,144295842390971137499199861702962712723460),(956,9372063013009763336400),(958,8412508017467434606692),(959,3252549),(960,136904567292102),(961,3318085),(962,468430991934496847),(965,3252551),(966,3318087),(968,14942340130748496445506),(969,66498889540674337745838121),(970,14610298737421724516418),(971,30239321489415),(972,67103315912816914985099409),(973,1148555359436914878),(974,32039854998555396720312336),(975,932341890627543180),(977,3318097),(978,1031438677770051719),(980,1153061699789250623),(981,80273342496875),(982,262472305979671133941301526556),(983,756685010740740136),(985,1026900988382969956),(987,1143994578694602878),(988,30240126795781),(989,963850593599782998),(995,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1002,69826371133527),(1003,657604719426961424),(1008,1040432681274671254),(1013,12818284576),(1016,1121522215793647785),(1022,3984965149811403989012),(1028,15101255863),(1031,963856087936049173),(1033,69825498677335),(1035,572010484829118496),(1037,55528894308381),(1038,7268503610982702424105),(1039,9408654724793481052317),(1040,31435797894589808457883654),(1041,6510051376),(1042,15503482966),(1045,136903963369620),(1047,1121500773102297223),(1048,1035953269560516713),(1049,136904097587350),(1050,127008761110663),(1051,454896551270432809),(1052,15369773192),(1054,1148541614803321039),(1059,2150098844208105591415721020260358),(1065,1819524075560099884),(1070,532373460936253588940776022109),(1076,1031445275443699845),(1079,9003029042996780089491),(1080,604183654732200676539210301577),(1086,311992928758668593755471593516),(1090,1117012568181407864),(1092,7674624745370176069774),(1094,1035953269896061033),(1096,9408969982265559056532),(1098,1103503968993730710),(1099,17282012711237326575327518455906025508),(1100,100617462030469),(1102,1116972980930379896),(1109,127002116546615),(1115,17614238573116594006839822205619388460),(1120,468430991934283783),(1124,8449559153044570308745),(1130,9003029041895120978067),(1132,855785096552554646),(1133,8523595838),(1134,6383316631413488566420),(1135,8523220012053610373207),(1136,544992186539229222),(1137,4464575975085928947734),(1138,53332622811168),(1139,140203706269883),(1140,47832447057940),(1142,69826370789398),(1144,7969723103255637049476),(1145,50581561843732),(1146,34088551882774),(1147,6936791011218812985484),(1148,123709488226454),(1149,1098997070428274821),(1150,118761350144133),(1151,3691421725),(1152,3557179421),(1153,1121530462130839721),(1154,495453140528439366),(1155,69823015264288),(1156,113260906021007),(1157,27808614629904193937702944),(1158,9445881510652762488994),(1159,140203236540614),(1160,1148519072331612310),(1161,127008761372838),(1162,1040450275608510614),(1163,119989097627480888594112530),(1164,1040401339421220919),(1167,4685950432362250092604),(1168,140202229817479),(1170,69827176415287),(1171,8486529217774857560160),(1172,120960776249492),(1173,30240126828564),(1174,1335357),(1175,123709488234653),(1176,103366442524819),(1178,32989040254996),(1179,118761014739080),(1180,105015844151461),(1181,10939539518),(1182,118761014403219),(1183,572010484829126688),(1185,1148522920622260386),(1186,8449599681043237249172),(1187,16711876792),(1189,17114325155),(1190,1013430325836423316),(1191,572010484828921878),(1192,32988100558865),(1193,73751522481490385890934932),(1194,990895282853224595),(1195,454896551270359060),(1197,118761014403220),(1198,6174507059),(1199,105009870503965),(1200,8523579452),(1202,1126026915805282482),(1203,34088887181333),(1204,77077212210552893074104390),(1205,15369781412),(1206,118761014722696),(1207,14497194120),(1208,13540387581146570522690),(1209,274854729019115366590001463342),(1210,743151116342337574),(1211,32947139744644019507281964),(1212,69825498636343),(1213,2150190453584585897409895756611588),(1214,32989040255012),(1215,74961075454361527884324984),(1216,554002134774620196),(1217,572010484829143110),(1218,53332488618001),(1219,69825498374192),(1220,468430989786751023),(1221,34088551882790),(1222,544996034964398118),(1223,463926291520200745),(1224,1117016417478754424),(1226,972891881875841157),(1227,7748456756011550802067),(1228,1148554810150936802),(1229,8523710556),(1230,8191210155471317213326),(1231,6510329948),(1232,3557179412),(1233,9445804942310728138925),(1234,140753461969069),(1235,15101116612),(1236,17114800372),(1237,2097401),(1238,9408654726442077364369),(1239,833265998501306502),(1240,1148555905367113890),(1241,3557163040),(1242,572010484829044791),(1243,88515182559248),(1244,11878760480),(1245,120411020517523),(1246,10133700616),(1247,140202699489376),(1248,15905800284),(1249,8523579445),(1250,6509723656),(1251,9408839379524223475862),(1252,53329065574417),(1253,101167217795100),(1254,4686022489958167199788),(1256,9002857885867559002276),(1257,2028404386586195586886435954900998),(1258,1148555359906676799),(1259,7248511027),(1260,486445941139210300),(1261,851279847053607069),(1262,1121523314164293758),(1263,140752589668557),(1264,17114554525),(1266,9002839869819446468756),(1267,53330475032593),(1268,1121499673590669476),(1269,9224218816401005322303),(1270,4464575992131244785671),(1271,69825297104947),(1272,47834259308599),(1273,53332622934045),(1276,999908529421893767),(1278,1148555359906652350),(1279,140203706245310),(1280,69822209974304),(1281,8188076061),(1282,1026940575633997924),(1283,9999482902),(1284,463918594066391081),(1285,5152286701149666038394332898271368),(1286,47831507435527),(1288,16712106168),(1289,572010485164728352),(1290,1144035816084848668),(1291,391851654179504150),(1292,125909249327237),(1293,123616465476733269268643844),(1294,8188166197),(1295,123709823836305),(1297,314468810017979606455774847022),(1298,631418941572030871145016434838),(1299,393245),(1300,9371909852130196578344),(1301,1126034062429315219),(1302,53803323994527483543601180),(1303,906210194384828244073138995238),(1304,67102135271651103778979985),(1305,1071983720276615337),(1306,2039992),(1307,136903627546793),(1308,16711868600),(1309,4058752127208035762198),(1310,1148531716178313370),(1311,7674638264415596716168),(1312,262474119257706582842947330054),(1313,972895730300788883),(1314,972895730301067411),(1315,15905554492),(1317,8523427187535832825991),(1318,314470321470415540720478142508),(1319,441403896880578610),(1320,4464607518426269147177),(1321,569516195697485668369336287366),(1322,995397782700515474),(1324,136904567357624),(1325,8781474434586324025489),(1326,1040432681274720431),(1327,123709958054038),(1328,3557064723),(1329,69824827506767),(1331,127008760733831),(1332,1022418282630906004),(1334,6789226075723526119559),(1335,30239724142614),(1336,140203236532400),(1338,140753327890608),(1339,8449437547608159715461),(1341,828762948898250902),(1343,9445881505702342918306),(1344,77075810226509984157679766),(1345,8301827554674377588872),(1346,1121523315238346888),(1347,1071978770998018193),(1350,134155788370125),(1351,130857387729094),(1352,8523726910),(1353,1040455223477338247),(1354,100066027610166),(1355,9445881505702812680354),(1356,126454307012669),(1357,1013431976714764448),(1358,9445881505701738938530),(1362,1148538315999994054),(1363,69825297080375),(1364,1098996520672854164),(1365,9002857885867424759941),(1367,486445941139406884),(1368,1787965339640979460),(1369,22542136090629),(1370,495452590638030889),(1371,8818579613909079687364),(1372,368657),(1373,15053034108739421585474),(1374,999919528296767638),(1376,118209647976595),(1377,98530332310453589293457414),(1378,140754602909886),(1379,391851654649405462),(1380,140753462198417),(1381,3959873568),(1382,391858251249369095),(1383,3837386691973973729321),(1384,140204444647640),(1385,544994935452770340),(1386,9003002018649632841885),(1387,544991084745760809),(1388,1823994134915096582),(1389,69822679752751),(1390,108313439436965),(1391,120960776175637),(1392,1144034165945630846),(1393,7674638256169058181253),(1395,77078282337941328869294242),(1396,1148554258850832504),(1397,122060287959175),(1398,876604),(1399,549493036112404539),(1400,876636),(1401,69822679785517),(1402,792726454291169289),(1403,118761685926023),(1404,8117504253867792375965),(1405,3984965149814423953453),(1406,6174507067),(1407,55531511849020),(1408,8412683654553561759844),(1409,1117010915222388856),(1410,120960708944029),(1411,972895731106373767),(1412,69827176046639),(1413,9999482888),(1414,74962403673991226116571284),(1415,6174384160),(1416,56628540227631),(1417,127008761110703),(1418,15503966423),(1419,1098999269854257299),(1420,14899929238),(1421,17181909176),(1423,140203236311206),(1424,73753182891143742128226472),(1425,262462330902642123870004674578),(1426,6789217068525882196125),(1427,140202833838225),(1428,8301823051074750234764),(1429,77379960255384546129690686),(1430,4161085457),(1431,118208439771199),(1432,8523489359),(1433,8449581662245808668804),(1434,753723),(1435,1148547662855405744),(1436,1035953266741813289),(1437,3837386691975785865248),(1439,486445941273698372),(1441,2576128491365168170659189658861612),(1442,8523702366),(1443,1121515068565520532),(1444,15503909014),(1445,1157548810567663656),(1446,727940178971584252433408524294),(1447,130857387704535),(1448,1116968032187777040),(1449,7969930297429087035559),(1450,108864805675144),(1451,572024229395554336),(1452,8523413684433464918167),(1453,468430992873914404),(1454,9261387048311526793310),(1455,572024229395554366),(1456,1040450275608494216),(1457,855784546460942375),(1458,136354073288824),(1460,4464575992129231691817),(1461,468430988847120391),(1462,1148554809681100897),(1463,138004683088070),(1464,9445881514501657575622),(1466,1153061707238965410),(1467,119688342092277903713206338),(1468,15503843494),(1469,140203236532407),(1470,17114800343),(1471,8449559153044570308740),(1472,1148536114828992690),(1473,62870636653085369849487496),(1474,53332622442525),(1475,134152767954996),(1476,9224471041622993944754),(1477,99515802632220),(1478,3020234784),(1479,8523620381),(1480,123709554925701),(1481,32988368994321),(1482,4161011741),(1483,896315842521899142),(1484,14429888645),(1485,990912327699570836),(1486,118761685926095),(1488,72241804161104485893341351),(1490,1121527164602957921),(1491,8523413684433464918150),(1492,118760544542855),(1493,118761216065669),(1494,1121530462130856117),(1495,139654822863034),(1496,8523726942),(1497,66498484090639526938181777),(1499,140754603163823),(1500,5839044627),(1501,16711606453),(1502,8188108845),(1503,8523188488507969568903),(1504,98531513050719486512644174),(1505,1121526065091354820),(1506,824251100920053800),(1508,1031444725285232788),(1509,118761685827734),(1510,828762948898177174),(1511,981903479177019525),(1512,815243901531111464),(1513,936862535100989575),(1514,123709555245192),(1515,47832446959624),(1516,972895731106242695),(1517,1035925232349929606),(1518,3911007011441152860166),(1519,53332421566496),(1521,5839020087),(1522,67077457846349),(1523,1946337300),(1524,8302034751047790600349),(1525,1098999269854691461),(1526,1121517267991543941),(1527,544994935452770372),(1528,69825498636355),(1529,53329870954518),(1530,6509740052),(1531,1148518522240155798),(1532,8523579421),(1533,3837314625581896466439),(1534,1153061707440578750),(1535,136904097587335),(1536,99516138307731),(1537,120960775856261),(1538,906210194384796718875747663942),(1539,8302034753247350751377),(1540,8302034753247350358161),(1541,6308945939),(1542,7248248891),(1543,125908578107539),(1544,69827176546359),(1545,125908578615444),(1548,4095641094161963606038),(1549,1040450275608395912),(1550,140754602811582),(1551,4161183776),(1552,7248511029),(1553,3557179428),(1555,9187519004480523124904),(1556,972895731106570390),(1558,123153825849411),(1560,1098997070428741780),(1562,136905574064344),(1563,6510313552),(1564,876597),(1567,7563957791726800871560),(1569,69824827285557),(1570,140754200338648),(1571,9187519006129790566568),(1573,69822679760918),(1574,69822679785494),(1576,1031432627436011654),(1578,55528894341140),(1579,123709555261636),(1580,118761148940424),(1581,118761685901447),(1583,4161241117),(1584,507933),(1585,15101255815),(1586,262474118076966323544475885574),(1587,22542136016913),(1588,125909182677140),(1589,104465954168995),(1591,12012920868),(1593,884795),(1595,1099003118413734036),(1596,999917328870719671),(1597,1121530462399512724),(1598,8117513257767505510534),(1599,14832099388),(1601,47832447107091),(1602,828762948495523990),(1604,51682885427238),(1605,9003042556544575635578),(1606,702640713217318928),(1608,7010555477762455486575),(1609,6510067760),(1610,981897982155816976),(1612,9445746397714998100125),(1613,4026900497),(1614,252569087675446006927650267140),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,118760544469125),(1618,252559716987521837668862312452),(1619,8486529194685113376822),(1620,963860487056687190),(1623,8412679160296561352741),(1624,130855843766437),(1625,9002857885317668872356),(1626,262460819745340580137078677510),(1627,1008926177124515936),(1628,262470492037476332790507159556),(1629,14905446623357140467741),(1630,6510329885),(1631,4058752127205888016406),(1632,468400752277233669),(1633,119687567288493311217205314),(1635,77078245444448234050519202),(1636,990907379897245829),(1637,1022421581635739802),(1638,47832917008437),(1640,32040297760945562395926534),(1641,572013781216305193),(1642,7181320242),(1643,463922444504588329),(1647,140203236565190),(1648,616566079173800146065191190732),(1649,1153061709118496958),(1650,549493036447842323),(1653,47833453936695),(1654,4058752127206894723113),(1655,140203236565158),(1656,572010484829044758),(1658,1099008066954502340),(1659,855785096552431751),(1660,1819512527802261548),(1662,10773132750418941878293),(1663,1157543864644804744),(1664,981897982156128310),(1669,125907236135081),(1670,981897982156013608),(1671,9445881521098122952866),(1672,436900846203306001),(1673,9408839381174900383916),(1674,55531511709741),(1675,59243416400319521383055493),(1676,67623992074276),(1677,1819512527668027438),(1678,92369446215720),(1679,50581561843748),(1680,85771570913308),(1681,9002839870919159234708),(1682,5192928282917045557590630790832248),(1684,17593662578695),(1685,102266461036706),(1687,783720904035377307),(1688,105015642783906),(1689,981897982155915292),(1691,55528894382125),(1693,10847144930335655264275),(1695,1008906931979452512),(1696,140203236384913),(1697,69827176136751),(1698,1116993323036344440),(1699,1148555360644874430),(1700,2751643665),(1701,127008761045158),(1702,136349911810081),(1703,1117016417612955768),(1704,1148554259388268664),(1706,8523595823),(1707,463922444504784918),(1708,1013431426018943123),(1709,140204511453359),(1710,15369609380),(1713,9150292207624044707960),(1715,3837386691973973352455),(1716,1035927981732978822),(1717,53332152868884),(1718,1040432131183337622),(1720,114362363207689),(1722,136903627669652),(1723,69823804988448438048129193),(1724,262474421489161483201370275844),(1726,8523220015354763034774),(1727,270245116848013317),(1729,797194311400980488),(1730,121509860581509),(1731,8412724196295184293984),(1732,1076487319165960318),(1734,936844940499099784),(1735,14831853662),(1737,123155772080161),(1738,314473646016437503046470615084),(1739,2751627281),(1740,262463237855265752722788368388),(1741,9408843893572164190248),(1742,314468809833471633322033012780),(1743,47831507533831),(1744,29140413947945),(1745,74960153031586150884679800),(1747,8191340761509778399382),(1748,936857587298918535),(1749,8486511172590022500448),(1755,8523220013702877814871),(1757,15503483006),(1758,124809201172684),(1760,47830903455763),(1761,262473816140686350512724017158),(1762,8214690355266556165292224770646037),(1763,14905541226988136923168),(1764,8302025743848468381841),(1765,127005875118215),(1766,1144032512986611838),(1767,1031448574247501957),(1769,69822142816288),(1770,3763563672035219521540),(1771,8191286718314249896081),(1773,436896996302069777),(1775,32989308690452),(1776,29140078297108),(1777,12684369982),(1779,122406949266710146943524885),(1780,14905541226988136898592),(1781,1098999269451997332),(1782,51683154124822),(1783,69825095983126),(1784,7674566190327542120583),(1787,436896996302168093),(1788,436896996301971476),(1791,463918595073040425),(1792,810733704968315012),(1794,65894242622850078675615876),(1796,103906600550417),(1798,120960373399685),(1800,8191286718314249928849),(1801,1099004218327990381),(1802,29139809861637),(1803,129756332163183),(1805,1842008535035191302),(1810,450407795049955357),(1811,2576128489248662461534013315137540),(1812,1013430876934627473),(1813,468430990323638319),(1814,118761216049287),(1815,1040435979809603719),(1816,14631444613),(1817,56631157776391),(1818,1013430876934627485),(1819,3911007011441152860182),(1820,1148555359906554046),(1821,32038674262801896899411984),(1822,74960153112659740337406072),(1823,123709958054086),(1824,1148541614467727558),(1825,77380661420835824102465687),(1826,53330340814865),(1827,544994385696464934),(1828,1103503968993730758),(1829,15905841205),(1830,1013430327178821792),(1831,8052379075887457752606388582162453),(1832,47832447057928),(1833,22541934690321),(1834,137455329755299),(1835,7342659925882862485639),(1836,123709488251087),(1838,7932987261437885997188),(1843,140203236565127),(1844,851274898043265171),(1845,123314344747336098625716290),(1849,4026867729),(1850,125907235151892),(1851,8412679167448890220630),(1852,15503769763),(1853,3691421732),(1855,269902968640626434001976442908),(1856,6715272442052011352127),(1858,1876131),(1861,55011511845290076996902999),(1863,557139516642253234127217361041),(1864,123709890871459),(1868,990910679371776181),(1869,7748515315999771992157),(1870,9224471039422762508469),(1872,50581561843741),(1875,67625804152854),(1876,16711606441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120e12d812b0f65 0x2812261c6a518f5 0x14364f084d18b52 0x120c43b8113129d) (w 0x14342dac8c50a8b 0x5ac1b9818b032e 0x5940d98097012a 0x166450245e38132)) (q (w 0x4b458045f58b1e 0x22c42f188a50c0b 0xdcc0c581970bea 0x25404c80970366) (w 0x28120b2c16502d6 0x22920b5c5a50b3e 0x17d4458816b12f2 0x22c426b82948317))) (q (q (w 0x23140c583830816 0xec469883c710ee 0x25c0d9882d02ca 0x31c25841658132) (w 0xb1c166806d018f 0x4b400f8199084a 0x25540b987b30292 0x2ac0b280950366)) (q (w 0x64a0c5c09902d6 0x5ac0c581670c0a 0x2ac04a80990366 0xdce4bc88768317) (w 0x22c40c98a3d0b69 0x15ac2b78167140a 0x9441698c9082cf 0x13141614425930e)))) (q (q (q (w 0xb4406484b08587 0x22c421288c50cbe 0x1a403388770586 0x7c0c2848300ba) (w 0x2ac0b389550f66 0x26404a81650366 0x18406340c98292 0x1b424f80d4818f)) (q (w 0xb1c16682c1018e 0x52400f80c90332 0x59c4aa81730f66 0x59404a80990366) (w 0x1b60c588a50156 0x95c241842510ed 0x2540d982c1057e 0x22c446288a50156))) (q (q (w 0x3262b58158818f 0x31402f8a5b06e5 0x56406380d482b3 0x23140c588a50156) (w 0x12b42fa88b10a1a 0x5940648a050942 0x31e03680990366 0x31c3d9825b06e5)) (q (w 0x14342fa88c51162 0x2640c588a500da 0x16a40cb406d812a 0x53c22640c7878e) (w 0x34c443b8979114a 0x51c416899d0326 0x20b46988372829f 0x5642a2819082b3))))) (q (q (q (q (w 0x23140a7816b114a 0x5cc2b788b1018e 0x20b40368285028e 0x28140568095012e) (w 0x2640d981650192 0x2314626887680db 0x64428681130906 0x58c04c81b3032e)) (q (w 0x1ecc054810d0012 0x31e04a806d020a 0x6cc0c9811311e9 0x2a4086800902c6) (w 0x25403681050f66 0x31c69888770762 0x22920a3c097105a 0x23140a3816b1886))) (q (q (w 0x31c69883c710ee 0x20b4036810d0012 0x2812036c099012e 0x23142b980c793c2) (w 0x5c41c1855912c2 0x6cc056810502de 0x28120a3c14500da 0x152406984790942)) (q (w 0x20b40b7817106e2 0x6cc0a38193020a 0x35620a3c14500da 0x1c4c458414f898a) (w 0x334069806f029e 0x634071846f02e2 0x20b40a381130312 0x51e0a2806d0366)))) (q (q (q (w 0x31a0a7c54909a1 0x6cc0a78197015a 0x378c1dc88c50ae6 0x2b42cc8196818f) (w 0x5c406388b11ab2 0x6cc09280e310ee 0x31e0a3814500da 0x6542a485731409)) (q (w 0x6cc0a28191015a 0x53c0828170829f 0x51403681b3018e 0x4140b740c7828e) (w 0x1b40d98145018e 0x31e373889a80db 0x220a3c5270881 0x42c47d414f9122))) (q (q (w 0x58e2c782b882b3 0x191410589890579 0xaf20b2c3bf056a 0xad4322820b15b6) (w 0x52c24d4167877e 0x2bf20a5c6cb0b3a 0x2074280416b871a 0x1d0a0c4c5590db2)) (q (w 0x24a20b3c1670d62 0x106c21d418b8ada 0x6560428d16831b 0x24041d0856112b9) (w 0x11446618d1084af 0xae617b8ce4856b 0x92215ec41d1755 0x1741a742c18742)))))) (q (q (q (q (q (w 0x9d431f42c380be 0x62e299818a84eb 0xb1e2c086471761 0x702166c2910631) (w 0x11cc01743738ab2 0xc32017cad316b6 0xbc4189430d8abe 0x73c02084e70d42)) (q (w 0x198c32785ef06fa 0x1c3443a8395174a 0x174c35183590012 0x10652c8c451032) (w 0x190438387d51101 0x31142e98875174a 0x311c622870d10e6 0x37a2020c5370082))) (q (q (w 0x35da1becdd31a36 0x174c1ab86070cd2 0x11c6378008884b 0xec433a444d839e) (w 0x292c1f781250696 0x1c642f78049089a 0x2e9435186630d66 0x12602380090ba6)) (q (w 0x2e9402384250869 0x235401144358ba6 0x18ec31c828518a2 0x193c58986a3086a) (w 0x174c41a85d3174a 0x1b0450e44358092 0x2f0c09086310006 0x242e981c5086a)))) (q (q (q (w 0x9c41424121808e 0x2c4c0248121060e 0x11c2e98ba5084a 0xffc38c40499d0a) (w 0x12462286630243 0x274a024c5d3174a 0x306a138c31501f2 0x12402044358a62)) (q (w 0x109621287f08093 0x2872226c5a11b4d 0x187c590446f8d06 0x11ce02380090ba6) (w 0x1b04239863b0241 0x30d42e981c51176 0x12402086a30a6e 0x1242128a328093))) (q (q (w 0x3d40c440418082 0x1260eb8aaf0ffa 0x370a090c30f06b5 0xe643b14189809a) (w 0x10962378314838b 0x11be3c9855906dd 0x6bc237823d07c5 0x140044473872a)) (q (w 0x127e34d89148907 0x39ca268c1ab1365 0x143626c87e5072a 0x1c7c3e784011329) (w 0x151473987e48a8b 0xe5440d880104b6 0x22c443a850d0a6e 0x3aa443a450d8082))))) (q (q (q (q (w 0x22286c50d1096 0x143643a850d1776 0x15162b885690031 0x14322b4c1270f8d) (w 0x276c0bc450d8bd2 0x168665e87f88ae3 0x132c68045b5820a 0x1742b445e3897e)) (q (w 0x13b453387c68ad3 0xaf42b485210d36 0x10742cf85e316c2 0x2d8215ec8730a62) (w 0x2d6448985e304a6 0x147435d869b09d6 0x107415e85231c92 0x340215ec8730a62))) (q (q (w 0x1114221841907f6 0x94c02f82c889d7 0x34043278b790962 0x13ac21d8a3507f6) (w 0x2e5c1ad42c98bc6 0x363c280456980c2 0x16d41f845ef8afe 0x18421785ef0072)) (q (w 0x15fc40c84eb0592 0x143415e8b6d1102 0x199c30a40618bc6 0xd6c040821d0886) (w 0x118408682c98842 0x15ac0ac8b170986 0x26ac51a86a51032 0x1842d0c5a109ce)))) (q (q (q (w 0x2db4440857f0a6e 0x1432030c2bd0a1a 0x14dc03085770b42 0x89c13a86768b43) (w 0x13ac02f8253135e 0x16ac2f1864f16f2 0x14dc38384530b42 0x16b40208a351356)) (q (w 0x18415e850b0a1a 0x1a6c2238d8480c3 0x18213ac1591806 0x149c37842bd9776) (w 0x142c20e860b104a 0xd5c29b89ab0a1a 0x1f8a229c061146a 0x1eec2108ba91ce6))) (q (q (w 0x107c3ff825b04ea 0x1044248caf072a 0xd5c29b82bd0012 0x114e2298061146a) (w 0x114c030822511bd 0x237c03044eb8a1a 0xa122d0c50d08a6 0xeac05083810552)) (q (w 0x3ca050c10501ca 0x19ac01180a10aa6 0x13a425f84d90ce2 0x154c12d87408143) (w 0xfbc27485ad01e6 0x13ac1ab86f10802 0x18451a8345067e 0x168407789ab0392))))))) (q (q (q (q (q (q (w 0x1bc58585370a1a 0xfbc5ae80a10886 0x1bc420083fb03f6 0x3bc1a08345067e) (w 0x13ac2d081c90442 0xaf44d58041035e 0x18451a83570a6e 0x1a94229850d0afe)) (q (w 0x6bc239813e8143 0xd54004854710ae 0x143403086a50d76 0x26ac3838041118a) (w 0x265c3db40ef8142 0x2b845bc8225068a 0x1aec2818c310ad6 0x1c1c05080610d4a))) (q (q (w 0x20d43db40f39356 0x2034079869b09d2 0x2407780f501fa 0x18435286bb06aa) (w 0x3be4d587070142 0x2032079c6a71759 0x151c42b881b04ea 0x10446286a501de)) (q (w 0x28403080f30012 0x10629b89ab0e0e 0x110a030c6a71205 0x2e9c02f80a18cce) (w 0x174c02083330d72 0x3ce17989a081df 0x373213ac53d0469 0xaf65a484350802)))) (q (q (q (w 0x140c618854915c1 0x1edc30a8a43095a 0xaf4040808704a6 0x1a9458a84e5083a) (w 0x65a15ec537146a 0x15ac2a485670376 0x163c0dd8190867f 0x130c58b85571c02)) (q (w 0x13a43528151067e 0x2b84256819a82a3 0x2c5c1fd8e0101ca 0xcfe27484ff0a06) (w 0x36241fd84790875 0x1a541678151067e 0x94c35286130c2a 0xec404380810f6e))) (q (q (w 0xaf44578089199a 0x28d429b80610012 0x3d409b433f8082 0xcfc2178b47068b) (w 0x1edc3f784e90356 0x1bc04080870112 0xaf44578041023a 0xbb43f7433f8a6e)) (q (w 0x277413082d309a2 0x14dc03080090006 0xec40a84381867e 0x333405a8ae116de) (w 0x2bc25f84d90cce 0x6c1c089370886 0x22bc4d58041002a 0x14dc0308009057a))))) (q (q (q (q (w 0x19c45df4015867e 0x110c220840111e2 0x9842008cfe815f 0x2bc21089dd11e2) (w 0x26ac001883f002a 0xd6a00ac33f0a6e 0xd6a057c333053a 0xa9431f40b58666)) (q (w 0x21bc304867682a3 0xaf6221841915c2 0x6bc26c89510fdd 0x203219fc5bf1176) (w 0xb4c570856b144e 0xcfc22182bd0832 0xcbc618838302a2 0x1a9405a8305020e))) (q (q (w 0x5442b80af09d2 0x28d429b800301e2 0x120a8c0411356 0x30d445d81af1ca2) (w 0x215c0a8806f0d4a 0x3c40208537002a 0x2de457041518006 0xeac113856b0ae6)) (q (w 0x6c19981510752 0x28d429b8015015e 0x41c19740af8082 0x2d451a4151860a) (w 0x2bc0a88015016b 0x2be02080030d4a 0x89e042807f0f6d 0xaf6280810f06b5)))) (q (q (q (w 0xcfe25985411175 0xaf46c2880d0b7e 0x1104210841911e2 0x28521c0c83f088a) (w 0x16fc25f8ae1067e 0x108422183fb0753 0x541c0840111e2 0x10419989ab146a)) (q (w 0xeae29b883f015e 0x2034281810d06b5 0x12fc570833f09ce 0x108422183fb0d4a) (w 0x541c0840111e2 0x10419989ab146a 0xeac29b883f015e 0xcfe29b86a5186a))) (q (q (w 0xaf434d8a6707e5 0x28d402083330b22 0x11e41d443818a6e 0x26ac41f84370702) (w 0xe0600a80af067e 0x6ac1d4ce09065d 0x15a45a3869f06b6 0x20fc02083330876)) (q (w 0x14dc51a86a50006 0x89c3f7801510ae 0xeae1c080af067e 0x1a9400184fb0751) (w 0x54199835b10ae 0x6ac533869d146a 0x10043db82270fde 0x10419f80af0756)))))) (q (q (q (q (q (w 0x541a2803c802b 0x2d240d588af023a 0xeac20087b700ba 0x1bc11387ef0702) (w 0x5602080af067e 0x13fa057c5791bd9 0x89e35284e50a56 0x185419fc4770885)) (q (w 0x25e400a43458882 0xee4379851c8703 0x14c430a86410753 0x8ca1d5c041083a) (w 0x179400a4233872a 0x243538c34885f 0x9562738254886f 0xe02229c9a5078d))) (q (q (w 0x260450e43818bca 0x14c424f8c2688e7 0x65a24fc0410666 0x207a1e7c0ab079e) (w 0x130e1e7816f012e 0x2a3a1c0c3810081 0x299c22040ef81de 0x199c67044d18842)) (q (w 0x6470244eb8996 0x6ec16783d089f7 0xb3e0208333010a 0x194416789790f75) (w 0x1041998133174a 0x2fe44004133802a 0x13ec2b98133059f 0x542d584eb088a)))) (q (q (q (w 0x13445d384190e0e 0x139c27284e909ea 0x18402083330d36 0x4ce2ac86a70d6a) (w 0x1f3c3dd89b51b75 0x14142188b9707a3 0xf441f844eb881a 0x33c421743d1881a)) (q (w 0x13d60308e770226 0xe6c282c961085d 0x300427a850d9002 0xf44011856b0a9a) (w 0x108427583fb07fe 0x1042068419083a 0x4cc47e85590d4e 0x15642b5850c89d7))) (q (q (w 0x5446588adc89eb 0x25841c184bf0c9e 0x10c403086a7085e 0xfec27a80230ab2) (w 0x49c24f450d8862 0xffc03080051092 0x284c21745538862 0x14342a98559035e)) (q (w 0x185419f84348a1b 0x2c545ec805d0a92 0x1442487af093e 0x1a9c35a806101de) (w 0x13ac099838111fa 0x3be00484370a1a 0x11e419fc4bf003d 0x10d60dd84ae8703))))) (q (q (q (q (w 0xfec02f8b79003d 0x13d41c0843b0886 0x13ac28680ef0f9e 0x10dc004813311fa) (w 0x541dc8b2c81df 0x2ea402087e50e0e 0x23f41f784211096 0xa7435a84e709e6)) (q (w 0x4ce03086a71052 0x19e02e80670689 0x43400f871f0869 0x3a6428183fb08ee) (w 0xccc30986150d36 0x4cc03386a70082 0x110c49b833e868b 0x4ce099834500be))) (q (q (w 0x2e9c3e7869b11f9 0x18402083330266 0x100415e4133853a 0x1f3c2108132857b) (w 0x1a9c35d82bd053a 0x4ce020833300c2 0xcfe020811d030d 0x1a6c27384770c1d)) (q (w 0x121a2c5030a02 0x37e4020433f867e 0xe0431488488703 0x434078833f0fea) (w 0x1841a280f5064a 0x10ba19fc6a70d76 0xd16020884904a2 0x5437c86fb0331)))) (q (q (q (w 0x1041a2800504a2 0x18540dd864100c2 0x16c02f810d093e 0x1c7c221803d00ba) (w 0x1ad4030833f0f02 0x2e9a002c1330d4e 0xaf414e800507ea 0xccc03086a70d76)) (q (w 0x10841e840058082 0xa7415e8005083a 0xccc35d843701de 0x2403086a70082) (w 0xf61cd87fe800b 0x35406782990149 0x1629b800480c3 0x1ffa052c01f09f5))) (q (q (w 0x14c442440cf971e 0xb3c48c80ce81df 0x95428185590267 0x9462f280150082) (w 0xc6a14ccd6b019d 0xa6415ec8010342 0x107412880f5020a 0x179400a84ef0082)) (q (w 0x184c12980a084a3 0xccc1ad82510c1e 0x1ad4002830f0082 0x41412a40a18d76) (w 0x286050802284a3 0x26645d282cf0029 0x16440ac85590cce 0x64200844509ce)))))))) (q (q (q (q (q (q (q (w 0x107421083d1010e 0xccc1ad80a10d6a 0x1aec002830f0082 0x94c65188f0859f) (w 0xb3c73c8613043a 0x10419980a106b6 0x111c35d8005061e 0x94c1ad40a18d4a)) (q (w 0x12b425086150886 0x104002830f0666 0xb3e20e851d0d76 0x38c1f78bd90755) (w 0x54415822717d6 0xb3c6de8aa50a92 0x73420e89150a3a 0xb22167c68f0d36))) (q (q (w 0x1ad435d80410666 0x2843478005061e 0x15642b581328593 0x25e406741338082) (w 0x2fac1f78251057a 0x10bc020813309fe 0x1a6c0e68dbd0592 0x33e05082cf0d1e)) (q (w 0x10645bc84bf16a5 0xc3c020833306b6 0x28434786bb000a 0x1be400a40a1819e) (w 0x89c23c849c819f 0x94c542413387f6 0x1bd400a41cd9226 0x3d408280e70532)))) (q (q (q (w 0x184c1e884e91862 0x1ad40208253010e 0xfec2688ba50d4a 0x25b40508a35039a) (w 0x10ba00ac0a107f6 0x164407a85730532 0x1041fd81331862 0x5434d86a50142)) (q (w 0x104626842e802b 0x54451811d000a 0xea406740158082 0x1af432086911c92) (w 0x10740e68b4f0d76 0x560508041002a 0xfec2c885590a09 0x28400a869b072a))) (q (q (w 0x2d40204015800a 0x1600a8005061e 0x1600286a51869 0x144a00ac55f0dc1) (w 0x14dc00240419baa 0xef455888f4800b 0x24d4727875c8143 0xbcc19980071b42)) (q (w 0x33e1ac8008816b 0x147a073c5951149 0x307a099c4ed024e 0x68469041cd8772) (w 0x94e0ce8c0904a3 0x1ad214cc739006d 0x1c5451442bd912a 0xb2640885b70aee))))) (q (q (q (q (w 0x10a2167c3770da1 0x3d46fc431b93f2 0xd1635f89c0867f 0x366a1acce9b0011) (w 0x2aac004435b8b52 0xe062d48dd686ef 0x1ada1d4cad90ec1 0x49c3d743ab8d1a)) (q (w 0x14a45cc8aeb0a46 0xf464838852877b 0x241218ec10b0639 0x10ae206842b1c2e) (w 0x16e442584d50cf1 0x241424886410932 0x1b9442888450556 0x1b1415c42ab8c62))) (q (q (w 0xaac2078d790e86 0xf7c1698b5b03ba 0x2fbc1f186350c66 0x2114427888d0ba2) (w 0xaae1ca884d10a2 0xe54217c10d0011 0x169c5ba44359a3a 0x35743688b88886f)) (q (w 0xbc41a880c304fa 0xec418c8315039e 0x24d4421812f07ba 0x70c1ca8457000a) (w 0x1a942728c3101ea 0x1eba061c1af0a56 0xfec5cc8af70862 0x30c077800909ca)))) (q (q (q (w 0xcfc42140c38a16 0x6bc1ee83b1105e 0x10d40868bd10fea 0x256a19fc0091092) (w 0x32f43fa84778a6e 0xec46a34491867e 0x11dc68e889107ba 0x12442bb8a29035e)) (q (w 0x12760618009067e 0x127e061833f08ed 0x33e43838287152d 0x1fd468e8c5f0762) (w 0x12741aa8843093e 0x15dc514857d0f22 0x21140d78bdf0922 0x24424881110a2))) (q (q (w 0x3a82248c4670186 0x130407d449d8ac2 0x211438b80750fb2 0x2640d98df0893f) (w 0x16e425980bd0fb2 0x2114169849f1986 0x13422b846710a2 0xf8c05ec06f022e)) (q (w 0xe540d7849d0fea 0x4143d78139027e 0x1fd423b80f50216 0x12441ca81af093a) (w 0x23ca061c0c31092 0x167c6864477872a 0x124627288331852 0x2f4442181cd0011)))))) (q (q (q (q (q (w 0x6bc248812d025e 0x2f444798008825b 0x169c38a8bff0ab2 0x215c21a80f51022) (w 0x2b12096c0c3025a 0x6bc1ee83b10e0e 0x57c0cc4491886a 0x3334421415f8336)) (q (w 0x2c40af83b1079a 0x1fd408581050f5e 0xdfa0afc5a9093a 0xec40cd81530e0e) (w 0x2f4408380b107ba 0x16a40af8009021a 0x21240d784911a1a 0xc343ea415f886a))) (q (q (w 0x19d450983b51bc2 0x44c0af8857067e 0x213c42288490272 0x57e0d780f5000a) (w 0x57c28580ef0259 0x2b1468640ef8186 0x1694686412d983a 0x21ba0cdc54902bf)) (q (w 0x2fc3d7847b01da 0x1a94408883317fe 0x9ac20085d50336 0x30c0028d751056) (w 0x284c42b40bf81de 0x66e2bb899e81db 0x2219fc5a910ad 0x15640cd4305860a)))) (q (q (q (w 0x210c4bc833e8337 0x139c686894706aa 0x14dc35280090a06 0x18ac07f8de0867f) (w 0x156c2af874308a2 0xb2433a83b50776 0x214442285a910ae 0x1eba164c1af0916)) (q (w 0x1144390804d1806 0x3f407f855f0fea 0x2f7c09c85b701f2 0x214442281af0592) (w 0x16da164c48b0aee 0xb24686437f8ab6 0x14dc28184e709d2 0x30c352819b067e))) (q (q (w 0x66e05f884901de 0x215c25886410fa9 0x2c420d8ad1097e 0x95458b87af1a1a) (w 0x66c06185371806 0x156407780bf1092 0x2c635285610fea 0x343429b86a504a9)) (q (w 0x12fc2298c1c8337 0xb2640886530e0e 0x66c1648a290b6d 0x3bc05f80b1035e) (w 0x257c09640ef8186 0x1fd442480ed0e0e 0x2c40d780ef1a3a 0x15c2058c0c3017e))))) (q (q (q (q (w 0x3f46f040bf821a 0xa2468c40c38342 0xe441c583e3143a 0x3be1cd8d3281db) (w 0x436130832504c9 0x220cdc3a70011 0x79400441f183e2 0xb26196800883cb)) (q (w 0x22196c3310011 0xcac004433191b2 0xcfe1aa80088657 0x22197c32f0011) (w 0x23dc0044327864e 0x446187811086ab 0x221d3c6ad0011 0x40c00441098212))) (q (q (w 0x41e08380088207 0x22087c10f0011 0x1a9c0044325864a 0xc8e191800888a7) (w 0x220f5c1eb0011 0xc04004435386a6 0xc0e18180088603 0x221d2c3a50011)) (q (w 0x7cc00441ed83da 0x7d60fa800883e7 0xd721b0c30f06c1 0xc3c0fb435d861e) (w 0x7ee18781fa83ef 0x220fec30f03f9 0x251400443218642 0x12764e880088923)))) (q (q (q (w 0x2224fc9e90011 0x276c00444a19a46 0x12be4f28008895b 0x22268c9530011) (w 0x29ec00444eb9502 0x13be53b800889db 0x22279ca690011 0x21c400444f59582)) (q (w 0x1416586800889f7 0x22286c8fd0011 0x2e2c0044523964a 0x15a658280088aa7) (w 0x22235c46b0011 0xc3c5bf45719802 0x16865cc80088b23 0x222d5c7530011))) (q (q (w 0x31f400445b5935a 0x178e5cb80088b7f 0x222f2c8990011 0x32cc00445ef9992) (w 0x181631780088beb 0x22303cd130011 0x34940044609903e 0x100e20180088c17)) (q (w 0x2218fc31f0011 0x272c004461f90ba 0x18be1878e008c53 0x1ca14ec29d0011) (w 0x3a640044073861e 0x194674e80088c8f 0x2232dc94d0011 0x24c400444318862))))))) (q (q (q (q (q (q (w 0x19a65cd80088cbf 0x22025c04b0011 0xc3c2024671946e 0x176e18785da880b) (w 0x22023c0470011 0xc3c4644679979a 0x5460a880088d1f 0x2cca349ce0d0011)) (q (w 0x130c004430f861e 0x1a9e56a80088987 0x221dec3bd0011 0x43400440bf817e) (w 0x4ac09287ba8013 0x1ab61c1832e821b 0xcba358c4690e85 0x17ca1d2c303074a))) (q (q (w 0xe240e244f389e6 0x130c1e784ac838b 0x82c01680e88713 0x3a6179833b062e) (w 0x5646c284171c91 0x56627285291806 0x120220bcc031ac5 0x3702261c4e50a52)) (q (w 0x46c09b46b381ee 0x23604680b90e2e 0x55c0ae85430285 0x1d7417b8745011a) (w 0x289c55c83150ec2 0x23607e81a10736 0x115205cc593090d 0x111209bcc03020a)))) (q (q (q (w 0x165452f862f0072 0x13241fd84e50c8e 0x1324497818b0a5a 0x2fac122801882af) (w 0x396452f862f02f6 0x2a6c0ab84e50a5a 0x23e4070802282f7 0x3860ab852d01c6)) (q (w 0x3734597892d07b9 0x16fc3eb80b9033e 0x287c63185a10aa6 0x165471f8a5f09ca) (w 0x14b4070859502f6 0x38626a892e8173 0x23fc01240b98172 0x140420088090f8e))) (q (q (w 0x2e428183a3074e 0x384296815709ca 0x2af4075855681c3 0x396407080230b16) (w 0x55c05c85030d1a 0x23e205cc4e50a5a 0x15b42b38023024e 0x139472c40e18172)) (q (w 0x1b0407786de82af 0x641f88e4115c2 0x3840ab801f1d22 0x15642b3856d0ade) (w 0x39fa05cc4e50172 0x3864b082490a7a 0x33e2077c1b51931 0x4438e83871936))))) (q (q (q (q (w 0x55e6758bb9076e 0x5ee10381a7197d 0x14ba0cfc687159d 0xa3457d41a788a6) (w 0x1b2c2ce86fc848b 0xcdc209819e870f 0x7da0cfc2070f2e 0xe5423743378542)) (q (w 0x132623a86368747 0x155e1ca86df143a 0x17c22c5cb570e85 0x75c264459383da) (w 0x1326134860d0c5a 0x1fd42db857d04e9 0x9d6424884b1a3a 0x1b8a2cac4790ae9))) (q (q (w 0x26143e943a18742 0x20040de87e48b3b 0x18dc12b859c8c6f 0x1bc25984d509b2) (w 0x15641ff84410876 0x304c17e89648c6f 0xff42ba84e70a96 0x142c1e0842901e2)) (q (w 0xbf62d686370d52 0x1ad607a83ff1ce9 0x68c05d46b784d6 0xbf435b880f0ffe) (w 0x3c217ec55907fe 0x20041e08429049e 0x64a35bc2fd0c6e 0x8c1f845c18b82)))) (q (q (q (w 0x174c07884470076 0x67409f46b99d0a 0x1bc26a85c10b96 0x172c065867a8b83) (w 0x38c07a85c08cf7 0x3a141f88c0f01ca 0x1ae421484ab090a 0x1adc41c87110ada)) (q (w 0x1a3c60940e58c6e 0xe61ff80870072 0x392255c0f51ce9 0x39635b88390072) (w 0x15242ba824f1ab9 0x9ac01c862f1632 0xbf407280b91002 0x9ac0718b18849f))) (q (q (w 0xe1c16088ba81c7 0x17c431886650cd6 0x15240718461008a 0x200412784450b2a) (w 0xbf4072826b0172 0x15d2071c3ff1d0a 0x1a6c0408a8d1072 0x176c2028c13061e)) (q (w 0xffc35480e30026 0x13a46e7811081c7 0x38c27f85010d36 0x7a071c3ff0d52) (w 0xfcc546808118b2 0x2c5c34d84e70b22 0x1aa474284ff10d2 0x1e92072c0e307fe)))))) (q (q (q (q (q (w 0x2942c883f3097e 0x93e1ff8e8509d2 0x63600f84bf0319 0x13643eb81ad0175) (w 0x4141f887cf0876 0x3a141278c1301ea 0x15ac0c6856f0ab2 0xffc07180e50ae6)) (q (w 0x2ec01c8bce8177 0xffc07180e50ad6 0x634201845a8073 0x304c12a869b014a) (w 0x1aa4742842f12b6 0x2ee1ff80390862 0x10ec32384d50ae9 0x3a141f8845507e6))) (q (q (w 0x2ec1ff80390862 0x6342658e2c81c7 0x100c34d850c81cb 0xffc07280e2831b) (w 0xc6a071c039031a 0x1c4422e80bb0376 0x174c71684d90a9a 0x3a140c684610aaa)) (q (w 0xe432385490862 0x39607184e707fe 0x20043f28e531095 0x4fc0ce81928377) (w 0x1104037805d00b6 0x152460980f501ca 0x118427386470a9a 0x10c4742818d01c6)))) (q (q (q (w 0x6ea02dc3ff0072 0x16c4b581ed186e 0x156471684b309b2 0x1184609864701ea) (w 0x634071871109ce 0x3a1401c84310176 0x9ec3f7403987fe 0x1f8c3e98c9513c2)) (q (w 0x2f2202dc1a3035a 0x16c2dd40bb885e 0x10bc334405b8a52 0x68c0d687d3192a) (w 0x12ac0e040e387fe 0x15641ff84e701cb 0x132c25f84d900b6 0x17b20c6c0390966))) (q (q (w 0x38c46de896b066e 0x132c1ff86a9031a 0xfcc1ac418d897e 0x132c718801f0046) (w 0x319c3fa41bb897e 0x3d42178c8d0ac2 0x6bc0c681bb0cd2 0xffc742805b0ab2)) (q (w 0x132c26c84b30072 0x10bc3ff405b897e 0x1142dc81f70afe 0x16ec2ac85610382) (w 0x3d41b940458a52 0xe5473a818d9a3e 0x9ee0e781bb87fe 0xc62160c05b03da))))) (q (q (q (q (w 0x23a43fc418d831a 0x10bc2dd85610ffe 0x14a40e080e301ea 0x38c2ac8c3681c7) (w 0xe842ce40e386a6 0x1fba17ec5590ad6 0xc3e4cd85bb035a 0x99c07182fd01c9)) (q (w 0x17c46de86310cde 0x136425982c112d6 0x16c21c84bf0996 0x29202dc03907fe) (w 0x2002071c4e909ce 0x3d407e81c10ad6 0xffc160ce7501cb 0x38c02d8cb705fb))) (q (q (w 0xe429984cb097e 0x1d542c381568637 0x474474813d0056 0x7fc43a8c831912) (w 0x6ac133826106a6 0xc6c0f685930cde 0x22d4443843907fe 0x14ec45184d90fca)) (q (w 0x38c02d8529196e 0xe429984cb097e 0x2ee05d880082af 0x13643f28cb70e46) (w 0x12fc071805b1096 0xb0401c85330996 0x38c02d8cb707fe 0xe429984cb097e)))) (q (q (q (w 0xbf20abc15700b7 0x289a160c0390a66 0x10fc035800905a6 0x17bc08387cf0102) (w 0xe429983ff0382 0xbf635686e28013 0x1aa4004855909f2 0x164c318803902ae)) (q (w 0x7b44b5869d07fe 0x14cc16080bb0582 0x356c38740098072 0xe9469582850cae) (w 0x14dc3548e85085e 0xffc68580390a66 0x2ee0f6896b0d2a 0x116c160c08117a5))) (q (q (w 0x7042f781070637 0x357465b80bb0782 0x55c1ff8e8503da 0x2ee00480390a66) (w 0x228c2eb8e251001 0x8c401c85330a52 0x42c082845a866f 0x55c1608e85066e)) (q (w 0x156461042c187fe 0x32dc31882c10382 0x241ff8d5d0be2 0x2601c85330176) (w 0x240e781bb0175 0x1ba412781ec8013 0x1a6c273896b151a 0x294a004c6a90012))))))))) (q (q (q (q (q (q (q (q (w 0x21d428a811306c2 0x111c20688b31412 0x2a340528013087e 0x13a427385910d1e) (w 0x1aa474284dd0d36 0x228c0ab853707fe 0x14cc004884b0a52 0x2ee13d80a58072)) (q (w 0x27f20ddc0a50375 0x250c160cac50cc6 0x1c5c22c8600866f 0x1b0431682b912f6) (w 0x7440ea83371176 0x3a140728a0d0376 0x36ac05288b5110e 0x18c44b585cf0d2a))) (q (q (w 0x21d41ff85f10c76 0x3c445988a31412 0x14a4004884b0176 0xd42052c0390a66) (w 0x17e21f805f00ba 0x2ec1ff8e4b0be1 0x194c4a18e3881cb 0x29465b80e51176)) (q (w 0x1a5431d8a0910ea 0x35744b585f11166 0xffc74280bb01e2 0x2442585291146) (w 0xa12052c0390a66 0x16a425888e70166 0x2a3465b40bb8ca6 0x19da072c6950d96)))) (q (q (q (w 0x357431c81cf1b06 0x4f20ddc705137e 0xd4440081130342 0x6ec32a8ba10c12) (w 0x1bc21980bb01ca 0x14cc42583ff0d52 0x250c18080470072 0x1a472b41bb9d0a)) (q (w 0x16fc34a8c8a80d3 0x194c4b4851b0e0a 0x10340348429090a 0x22cc6d581bb087e) (w 0x3a1402383011286 0x228c0ab83ff0d52 0xe429980090a52 0x238c45941bb814a))) (q (q (w 0x3a1405d840d0832 0x474004884b02ae 0x14a445181bb10ea 0xcf20e8c0390a66) (w 0x3224320857713aa 0x22cc6d58207197e 0x1a820eac11d1096 0x100c07183f1060a)) (q (w 0x174c1fe8e6719be 0x21d40e880e503aa 0x228c3548e850376 0x2401c85330a52) (w 0x7cc2f840e5814a 0x29407281bb8c76 0x36a420440e587fe 0x38c1f98d3f0836))))) (q (q (q (q (w 0x96c28281c103ea 0xe0c1cd8801085e 0x18e44cd86dd0ab2 0x55c29b86a90c62) (w 0x22ec69880090d82 0x3a1401c853301ca 0x7461ff80a50376 0xb1469f8ba10811)) (q (w 0x17c4339867d03ea 0x11c3878d3103a2 0x240ab85371d0a 0x3941ff80a50376) (w 0x5ea0e8c0390a66 0x47442588b31b56 0x1f3c1118d4a83ab 0x7043678107050a))) (q (q (w 0x38c4cd8559063e 0x111c2018631196e 0x174c07883fd19ea 0x22ec0e8887503aa) (w 0x2405281bb01ca 0xffc3548e851146 0x2601c85330a52 0x81c526828b051d)) (q (w 0x22052c333000e 0x24ac21740e592f2 0x122c07181c101ea 0x175c6548973039e) (w 0x14a44548333000e 0x186c05241d18072 0x2ec446d83bf03a2 0x1bac0cf40a5954e)))) (q (q (q (w 0x67e3cb841314a2 0x174c022844701c5 0x242eb88a71952 0xe4294863b0c72) (w 0x11430d819e808b 0x16045bb85b10f16 0x1ffc12480a50b5e 0x15642b0855f0ab6)) (q (w 0x39445488491336 0xccc00380390a52 0x11631c86310012 0xbcc579862d02cd) (w 0x157c3608333000e 0x1242052c99b0ab6 0x1ee405040e5885e 0x1c2c08b770b62))) (q (q (w 0xb1c0e840a18666 0x29405085bd1762 0x9241c180e515e6 0x15842af855b0ffe) (w 0x14a4454899b0ab2 0x2419980070072 0x25e402286390c62 0x39ec2c940458012)) (q (w 0xffc02285f1039e 0x90c6b886028143 0x229c30d80a5840e 0x186c0bd40e59092) (w 0x25e40724167823a 0x17c42e781cf0142 0x1aa402285ed19ea 0x55c01c852907fe)))))) (q (q (q (q (q (w 0x1a2464e40458012 0x90c641833b00ee 0xa4c10040a1823a 0x157c36f86db06ce) (w 0x2ee475387171986 0x1dc21f840d0a2e 0x474199800700de 0x2840bdc713040a)) (q (w 0x55c1ff80a5118e 0x2ee2050c11d0012 0x39ec0088c0b0dda 0x2cec015820d046a) (w 0x2840d7884f0272 0xccc0038009015e 0x2861ff8157023a 0x15f437682350bc1))) (q (q (w 0x4f42fc8e7b0eaa 0x6bc42781390056 0x4740578333000e 0x8e451383c4814b) (w 0x367c015813d047a 0xccc00381af17ea 0x186c46384a7023a 0xffc08e80a1014a)) (q (w 0xccc003800902ae 0x17ec5f28a408143 0x4744f8833b015e 0x1894342867f0d0e) (w 0x173c56685ed0c62 0x1aa405086870d0a 0x1bb2050c00907fe 0x1a244eb89f10b62)))) (q (q (q (w 0x29608e8c890676 0xf1c68786630e09 0x4740bd885706b6 0x21420bdc631014a) (w 0x2940bd88c7040e 0x17c434a863b0c62 0x2840e78d5d12d6 0x240ab83ff1d0a)) (q (w 0x7fc05240a1808a 0x33d4001863119de 0xffc35480a101e2 0x286022800902ae) (w 0x17c42e781cf01c9 0xffc35485ed19ea 0xe429480a102ae 0x1dc177833a814b))) (q (q (w 0x90c343898905b2 0x25ac0e780e50482 0x15c32985a90246 0x186c5ee87ff13c2) (w 0x1e5c1ff88a7040e 0x18e44248009035e 0x18ec1e3863118e6 0x22bc4548157014a)) (q (w 0x14a41998007008a 0x39674280a10072 0x1cb432689ff00ad 0x18ec1e380e50ba6) (w 0x28445780a50c72 0x11401c85291d0a 0x73c73d81ec8143 0x3962d48122814b))))) (q (q (q (q (w 0xb0402b817b8ca6 0x35744b585f10d2a 0x3a1445783c7014a 0x342c02280390a52) (w 0xf1a02bc3ff0142 0xffc0508d0b1d0a 0xb046de417b82f6 0x1a546ae85f102f6)) (q (w 0xffc0508d0b078e 0x5ee05080a51d0a 0x1bb42d98229061d 0x1a047538513081a) (w 0x47400481570db6 0xffc00185f10c62 0x67e0508057008a 0x24d4316839f01d1))) (q (q (w 0x203407a842f0276 0x67c2ac85611942 0x23342f8811d0c62 0x174c0bd800311a6) (w 0x11400483ff0bae 0x11602b80a10462 0x25aa02bc4e7049d 0x11602280a1014a)) (q (w 0xffc278827b0be1 0x1afc36d40a18072 0x2843188c20814b 0x204c44040a18ab2) (w 0x114004852910e6 0xf02074c0390ab2 0x1984377828513d6 0x19cc34a82c50c82)))) (q (q (q (w 0x18c41c185ed0cfa 0x1564360899b0dbe 0x67e1c186e282f7 0xc2f885050c62) (w 0x1c3c0dd855902f6 0x74632084a282f7 0x11c2d5830102f5 0x14dc3548e8501d2)) (q (w 0xe427c81570a66 0x1aaa074c3ff0142 0x18045e082030f16 0x5ee2e781230c82) (w 0x5ec2f683450ca1 0x16ec2db848f0aee 0x2124453861b035e 0x294328417b808e))) (q (q (w 0xe427885590d52 0x1412052c6310142 0x14dc05285e7033e 0x156405084f90b56) (w 0x29631886a90072 0x15cc2b58d5b1b79 0x25a20cfc6950c12 0x16dc30d85770dda)) (q (w 0x67c0d78a990fea 0x156437186db0736 0x11b42bc81d283ab 0x16ec2db8b0f091e) (w 0x7542ac8af1035e 0x175c0bd80a50bda 0x250c27885590d52 0x11c74283ff0376))))))) (q (q (q (q (q (q (w 0x31c27c85ab0a52 0x55c07480090142 0xd7a052c0390a6e 0xe0c197832b03da) (w 0x15f42bc86071216 0xf1c2db85bb0aee 0x14a44398007035e 0x1142ac84f9014a)) (q (w 0x1aa401c85370012 0xffc05081bb1d0a 0x15e416540a581d2 0x10bc3fc8cbd0afa) (w 0x17f44c140e9800e 0x1bc44082430faa 0x21e421f80bb0c36 0x7b4223841b1086))) (q (q (w 0x13a407183f3039e 0x25ac546840309ba 0x6ec0748ca10382 0x55c1ff86a91d0a) (w 0xe42948873014a 0x146a074c009008a 0x12a44c18881078e 0x18ec01d843f081a)) (q (w 0x2a3426e80e300ae 0x32840e0896b0bda 0x55c1ff86a91d0a 0xe42948873014a) (w 0x12ac0748009008a 0x48a022c3ff01d2 0x17a074c4850ca6 0x3a4214405f80d2)))) (q (q (q (w 0x5ee698805e81d3 0x33b43b141d587ea 0x157c1cf8451061a 0x266c124861b0ab6) (w 0x22a445388490c5a 0x331c00180c71306 0x10fc20684850952 0x122c22380130076)) (q (w 0x15c0f786310c76 0x2a3434b84dd01c6 0x32840e0896b0bda 0xffc3548e850d6a) (w 0x55c01c85370a52 0xee02280a50012 0x100c274817b07e5 0x55c7428ca10382))) (q (q (w 0xc041ff81bb014a 0x2fd202bc0450076 0xc9469883310226 0x3d41ff81bb1d0a) (w 0x11401d800900ae 0x8040ea896a8403 0xc0402b8107021e 0x55c022803b0376)) (q (w 0x5ea01dc3ff1d0a 0x1a741ff81bb1d0a 0xf1c46b404592d6 0x22e4742805792f2) (w 0x21fc1ff81bb0a66 0xec2948537115a 0x61c27941578072 0xb0400f41878d52))))) (q (q (q (q (w 0x235c0c3835f0636 0x21fc08e815712f2 0x3a1400d8013008a 0xec45685331172) (w 0x357401c85290a6e 0x25ac34a83ff0be2 0xb0405d8884808b 0x25e402b88d701d2)) (q (w 0x15c20c3c695115a 0x41c65081691a8a 0xbf20a8c89d02a2 0x61c43f8151021e) (w 0x6ec29486a91d0a 0x18c434e8d5d01e2 0x22e402283590be2 0xe429985370076))) (q (q (w 0x1164b5869b07fe 0x55c37f897911ad 0x1a5429488ad10fe 0x22e42f8866b0cca) (w 0x11429985370076 0x3c601c83ff12d6 0x1bfa0a8c1ad127d 0x54446b41579286)) (q (w 0x19ac3f680f102ae 0x11425984d90cca 0x3a144b585f10d2a 0xec45685331172) (w 0x6ec01c85290a6e 0x7b402d404587fe 0x152c328405b808a 0x182471e835081e3)))) (q (q (q (w 0x235c6988d4504b6 0x15d40d785b70afe 0x22e42ac84f101e2 0x14a429b88ad0a66) (w 0x2dc44e40f18602 0x3514275805f064a 0x16dc2bf88d71a62 0x6ec29488ad1d0a)) (q (w 0x6bc18081f507fe 0x14cc29b803b1172 0x16c54680f10072 0xffc0dd804503ea) (w 0xe401d8e850d52 0x13a40bd889c816f 0x1584405842f0382 0xc0429988b9016e))) (q (q (w 0x14dc02d8a8d01e2 0xec0dd804503ea 0x3a1435483ff0072 0xd245ed8676816f) (w 0x3140b740f18e6a 0x22c06580eb1016 0x15dc21f840913e6 0x19dc66380e917b6)) (q (w 0x22e41ff8e850ef2 0x227434a85290a66 0x31601d80390a6e 0x32e20480eb1995) (w 0x3a61628bdb050a 0x19542e1822b0195 0x3a433e870f0df2 0x41c0788321018a)))))) (q (q (q (q (q (w 0x22e402f8359113a 0xe429985370076 0x11c0fa83ff0376 0x179c34d86950602) (w 0x1140f6805b016e 0x6ec7428d311d0a 0x3544382405b87fe 0x70432a8a8d0d2e)) (q (w 0x202c21786091942 0x15c35485590ac2 0x235c74283ff0376 0x22b402d887f12f2) (w 0x14dc29988b90a52 0x8b202fc03b0072 0x19b416884b10836 0x2214305872d0166))) (q (q (w 0x1aa42f68a8d1aa2 0x182432a89e100ae 0x6ec02281ed1d0a 0x21fc4bc88d707fe) (w 0x22e429488ad00b6 0xec01c85370a66 0x15c0cf8ca080af 0xffc0dd8e85085e)) (q (w 0x16c43f897911ae 0x14cc45c8529115a 0x15e01d80390a6e 0x1bc21f840d1bfd) (w 0x4742e988cb0e26 0x2cc52385ec8167 0x17c02b880b0736 0x1140f688550d52)))) (q (q (q (w 0x22b41ff805b10fe 0xec29988b90a52 0x1fb202bc0390a6e 0x215402b84d90cba) (w 0x21fc08e804503da 0x22e429488ad00b6 0xe401d85330a6e 0x1b7201dc0a10073)) (q (w 0x634341869b1c26 0xe41ff86a90626 0x73c022c039072a 0x16e1ca842480af) (w 0x3d42f886310072 0xffc02b896b1942 0x3dc28c403b8076 0x367c70d4057922e))) (q (q (w 0x92c4b5405f8a32 0x1a7c5fb834b06c2 0xf341ff81c11942 0x26cc16980fa8143) (w 0x6a442282748167 0x5542b0884b0fea 0x277c09640b78b5a 0x3162cd83cd0e16)) (q (w 0xd8425681f10a09 0x1a3434c810b1222 0x8943cd89b10f5e 0x1fd412d88110442) (w 0x1024062884b016e 0x156c3b740cb879a 0x1d640e28b35002a 0x2ef432587c30f96))))) (q (q (q (q (w 0x2cec32087050d7e 0x213c2e8898d06d2 0x215442288510196 0x7fc062884b035e) (w 0x5637283cd0812 0x37ac4888361085d 0x15cc34686970d32 0x26cc05e87ae81d3)) (q (w 0x10bc085813f0272 0x370a05ec1af01ea 0x213415584b5006a 0x2cc05082af0fb2) (w 0x21441ca86751366 0x156c2b98467108a 0x6bc2dc84b30b6e 0x2dc3fa825b017a))) (q (q (w 0x15dc4278e3306b6 0x212c42a85a71092 0x27c0bb40a1818a 0x1ebc10f84ad0c12) (w 0x13742888d79004e 0x328405083a70ca2 0x1024408885107f6 0x302c2b98467079a)) (q (w 0x6bc2bb85b70ab6 0x1fd412d80bd01d2 0xd6c2d38849016e 0x27e42780c51096) (w 0x12b415283610fc1 0x27420381770912 0x27c11082250f5e 0x15cc2dc84b3017a)))) (q (q (q (w 0x212405b87f504b6 0x20442bb85a706b6 0x212c0d783cd0812 0x185c00a409f818a) (w 0x56065884f10aa 0x3b413882f10695 0x2864228361072a 0x1eb205ec0391099)) (q (w 0x36541468823144e 0x92423a884510a2 0x2ec432186c10dbe 0x32e12f8c10818b) (w 0x1fd2074c11d0772 0x212c26a8c6102da 0x3ae46d85770afe 0x1f6425c81ab0061))) (q (q (w 0x1ebc686823b08ce 0x15bc12d8e4d094a 0x14cc0138bc5036a 0x312018c84b09aa) (w 0x68401486df0a86 0x3c636087f51a3a 0x3c4018830d1025 0x1ccc3d1871d014e)) (q (w 0xec4268bbd10a6 0x211442886eb1816 0x103c36080e91086 0x3ac1da83b10822) (w 0x29e26a82948063 0x2ec42bb80f1836a 0x1c22096c7d51096 0x68436f82490716)))))))) (q (q (q (q (q (w 0x211442887f51a3a 0x4b41da83bb0d82 0x2232096cbb10b0a 0x141430181cf008a) (w 0xe6421a83a7196a 0x137c0628383072a 0xc471985110d0a 0xeec1da812d0dd6)) (q (w 0x3a42fb86af10a2 0xf72018c0eb0d82 0x6e46e4404587a2 0x25845a540c58ade) (w 0x37242e585591a3a 0x131406281b70b32 0x3a63858bfc818b 0x25842b1855d1b39))) (q (q (w 0xb6c1d880e910ae 0x34740d2809107ba 0x1fd4245884510a2 0x38d2048c0c50fb2) (w 0x10ba048c0910ade 0x1ebc07a84350312 0xec5c8818b109a 0x24946aa884304b6)) (q (w 0x34342678be90aee 0x1b04048884510a2 0x3142c780a6818b 0x50c01440c5836a) (w 0x1d1416d82370652 0x1f64359804507c6 0x214429d8e4d036e 0x212468e87f5108a)))) (q (q (q (w 0x191a014c0c50172 0x298c34484dd062a 0x1b7c022855d0f22 0x62c1fd80f50d82) (w 0x21440148d0d08ce 0x1fd4048847f108a 0x31405c88491a3a 0x6843fa402989aa)) (q (w 0x121a014c029018a 0xa442b80c58b36 0xa6299809108fe 0x125440980310575) (w 0xa9c3ea884510a2 0xa4425857f0126 0x205c4b940918d82 0x211442881af0062))) (q (q (w 0x15fc04982a70faa 0x2444c184df0d82 0x52018c0291096 0xec421884d013e) (w 0x123428b8113023a 0x142c357857d0b72 0x212c01881af10ae 0x7cc30440918052)) (q (w 0xc0421784ad065e 0x284426821f074e 0x27c00a87af0812 0x210c01383cd04b6) (w 0x44c08d811d0c56 0x9e28588451022 0xac09e80530e41 0x156c22880270a2e))))) (q (q (q (q (w 0x214460585b711ca 0x6bc42b86af108a 0x142c01880b70fea 0x9e04880291096) (w 0x96c05985b501f5 0x1d543ec88430982 0x27840d7881100e2 0x212c28580b70fea)) (q (w 0x14e01888570052 0x36142dd84b30175 0x170c34b850706b2 0x96c2bb81af0b12) (w 0x182413e8013074e 0x2dc3fa88571022 0x212c013850b0062 0x1564349409f8052))) (q (q (w 0x170c34b86bf0dbe 0x9f404f832f0706 0x2dc3fa88110c12 0x212c01385770a16) (w 0xe9c01888570052 0x7c4197409f8602 0x1fd404f819b0167 0xa4425850b016e)) (q (w 0x2f204fc301074e 0x103404f8bc5002a 0x1abc42280111772 0x4e407a802b0aee) (w 0x215c0d7813d00a6 0x142c01880b7004e 0x303204fc0291096 0x1c843ba86ab1576)))) (q (w 0x26cc07c82af0e2e 0x27c33a839501da 0x24442288511086 0x14c0158139004e) (w 0x212c01881af027a 0x9f8052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17047003262),(2,2040039),(3,1491011),(4,15368921184),(5,2150098844208105591415719610859524),(8,19949194611137382822494212),(10,5172628534293940526049466780524584),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,756671264160669736),(20,15100870696),(21,2147663877),(23,97927455969281793736343561),(24,756674564507492392),(26,32039854985043497856811029),(27,7674638256168252850309),(28,1876020),(29,229),(30,117658213859389),(31,8117414157133615939717),(32,252566065176379990021716885508),(34,1819524075560075296),(35,127008962437172),(36,65285979224339787375091753),(37,59243416400315122732539956),(40,297270014690721814),(41,6198650992152761409543),(43,123627312162239812714364957),(45,7248191508),(47,15089828501749435277344),(48,515044717463179285298995593348),(49,1035923583082487951),(51,8523377665533124206727),(52,896320791733747847),(54,1026907036569444452),(57,66497266479428222669914165),(70,262469584900308692111357878289),(72,756671263690842152),(73,67076719624269),(79,6198650992153701187606),(80,41209921980293920674745175100197437446),(81,8523374642),(82,15369740409),(83,123709957603485),(87,53332421566486),(88,136900472741928),(89,73751411773999945809436724),(90,32038748090315536790306857),(91,963862685743906845),(92,1843415),(95,66497340275413366634283060),(96,15906668685),(97,3557138461),(98,17114603740),(99,16644776003),(100,986391683225854100),(101,38387896242237055963684886),(103,136901614182452),(109,342311506978865158),(111,1182081070102621274382749162847808696671707142),(112,314468810054909124499724533788),(113,14161658060),(114,1148548762098589886),(115,1026944425064693846),(116,140202833731774),(118,3557138464),(119,1153045214564819101),(120,15101313181),(121,3691421716),(128,29319845731931171890626592),(129,86321663205428),(131,10000425012),(132,86321663090740),(134,963870935705747542),(135,10000310324),(136,702643465285042229),(138,17614360195764928077450771906454282244),(140,140204176105638),(143,391847256132943900),(144,101717040758837),(145,1148548762098712766),(148,968374535534575763),(153,122060287959187),(155,66498889995571441725251718),(160,15839568036),(163,69823436044567461183635592),(165,631415919036265032420110344324),(166,75566055071195379099197597),(167,9408969982263881269300),(172,122060220375173),(173,81917643251765),(175,8228229759804418359336),(176,1153061707440652433),(177,1126023616599310493),(178,4685941425712012869679),(179,4686017986907825692713),(181,6174498869),(190,140202833739933),(191,8228238735114278961292),(192,8228184702363708260488),(197,15101173908),(202,7231862353554629075077),(205,103915459944500),(211,136904298913844),(222,29139004432392),(223,136351858475049),(225,2089209),(226,224857241919534),(230,69822679785504),(232,129756331630641),(233,269902968788186869195566759980),(239,10773132750418941878276),(240,10773348923201055662084),(241,4095636594410358423596),(242,95119098552372),(244,8187912261),(245,92919806599220),(248,95118829854772),(251,774711505958502453),(252,1026915284316102788),(253,1026913085091250229),(254,1026915284114505781),(260,4464575992130506661895),(262,56630687752199),(263,10846928735012546469894),(264,3763527634444456624148),(265,1031446924644434117),(275,136903963369668),(277,1035923583082487942),(279,1035927981531652230),(281,34088551882793),(283,8523309088),(290,468429893160804397),(292,8523710524),(296,10470162465),(297,8302034753247350325281),(298,1098998720098443412),(299,6509994013),(300,12396648917279309037584),(301,12282208403),(309,15369691284),(310,572014334059495469),(311,262470492148165809932799000625),(313,1806001728584532012),(319,13540410107939457957927),(321,17614360195764928077464284904494039061),(322,102266259734690),(330,1013431975908999325),(332,62871005538427247334113413),(334,120960775774260),(342,468430990793367584),(344,631415012194254306317853589671),(346,67798659881706363680014104443079622673),(350,9445854484106793640086),(353,855785096552194183),(356,9002839868169239298100),(357,436898647113220125),(358,490925348289355796),(359,139654822838461),(375,262463237744594295481530769412),(383,549493036112060435),(384,12282388532),(385,12550823988),(386,12013690932),(389,1013423728363749521),(392,31435797993673398306627605),(398,756691059061342248),(401,134702859493428),(402,101715899752500),(403,846777896022474804),(404,17614035677211874224287235610173915140),(405,9002857885867223187508),(406,828757449729155124),(407,9002857882567748780084),(408,855785096552300596),(410,1819512527466668073),(415,136901614297140),(425,101717107875892),(426,6936696433976699617332),(428,7748515290158765678644),(430,136351858475061),(432,136351858360373),(436,468430992873742368),(438,1148544913673683120),(439,454914143926263849),(440,105016045478050),(442,140751247114413),(443,9002857885867223064628),(444,981889732597473426),(445,311992928758686608703602655273),(446,14905541226987667136544),(447,53332622925856),(448,9408771827179080302737),(452,5172564143276018026594486747013172),(453,7315234848),(455,6174498845),(459,17114521783),(462,3837377684773577949189),(465,972834700895100969),(466,9002853371271070253108),(467,2007092),(468,262463237744553761984366157830),(469,138003474841748),(471,8523595831),(478,8191322751509851439144),(483,140200551743650),(487,9408839372927153684625),(489,2109534022582507853443204684857350),(493,8187789357),(495,3837386693622570016800),(498,80273342496835),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,178125984538628),(516,9150440845105727586454),(517,6510067772),(521,1468220762757849094),(522,1468229558850871302),(523,74961518356363282209620088),(527,3557064733),(529,140203236532443),(530,59377654865940),(531,572013232198762549),(532,1035945575865442438),(533,71333966048710348304605285),(535,10537312308),(536,118760410341428),(539,1153061706769203362),(547,15503999183),(550,9408825870374608806038),(552,15053020595190753755202),(553,16712114228),(554,923326993851793540),(557,932334193106534532),(559,722988418740655753939327975428),(560,986377388634980484),(561,67103057689934427164221585),(562,119860593524899),(564,57181383303245),(565,68010194749475522526478388),(567,7969461869733136998441),(568,1130507421997170850),(569,486445941139087396),(571,6174449684),(573,981902929958592674),(576,1148536666665402575),(577,1026874047126208553),(578,1035950524204638342),(579,140202833854684),(587,38387453479846891496267846),(589,968383332164452484),(590,9002857885867558862900),(591,1121499673590530100),(592,9002839870917078843444),(598,851275997957562420),(599,9002839868169843277876),(603,53331481591825),(605,990910679304274057),(606,1013430876934627488),(609,17114521807),(612,1639361395613409321),(616,73751522481488735147032628),(625,19949194611138482535448580),(630,828762948495392820),(631,8449437545956878884916),(634,118208037281844),(637,604183654732187160241427783732),(640,120960776175764),(642,74962403673984079022424116),(644,1130537661654302868),(652,15089828501748629897236),(653,9408911450314413629510),(657,6789203555527171481652),(659,1040449724644516002),(663,136905574064343),(666,16711950520),(670,6376087612),(672,6510215197),(674,1013431426018943109),(675,1121530462130856105),(681,81922609283100),(682,999917878962176135),(683,1639377341283475500),(692,120960708747316),(696,84672462872628),(708,108312969494662),(709,172883715272948064964789656042571206852640),(715,9408956494009484279928),(720,14429495348),(721,1148540514956050595),(730,9408636703796895031348),(735,8117513257766230212660),(739,2150190460839210870385626239385618),(740,9445881507354093674656),(742,140752589652128),(746,15436906723),(748,4021845122763840700453),(750,1013431976714281105),(753,896305396288897076),(754,100616656429108),(756,2040033),(757,164714279950016639465063052577125869699076),(762,9002857885316863524916),(770,855784545856962612),(772,9408623198495906701364),(774,3959857188),(783,532373459644927459483718492212),(787,876630),(788,101166008926236),(789,1842020080779714564),(790,7248240693),(791,702644564997996597),(798,1071971074282225837),(799,130307430383788),(804,13503588686185123004494),(805,1648386740299874350),(813,1013430325836152884),(814,53329065590801),(815,103366442246196),(824,136903627448372),(826,6510067765),(828,828762947891413044),(829,633897239502416522232036728969),(841,120960373006388),(851,9003002018649632645172),(853,217709476692000),(856,17614380564840006845011535748560961580),(867,69826371084375),(872,139654822838458),(874,3800484196078147936288),(875,139654687866976),(883,14563614787),(891,141304090280127),(897,32039854985043497856811012),(906,1121518367771648162),(907,1787965337157812228),(908,1121526064957112516),(909,1751958533056086060),(910,1823994134176776196),(912,1842008532686258180),(913,2751701009),(914,19948751844240868136501252),(915,3252489),(916,3318025),(917,3350793),(918,140203236540623),(919,32040113279987428408877073),(924,102266460979345),(925,468429889805295621),(927,136904567431383),(928,73752740119740881652908180),(929,262470492037476332793191841836),(932,3219749),(933,3252517),(936,3252519),(938,47832446869511),(939,3350823),(940,1769972931565568044),(941,14646976032994075500562),(942,1783483730447679532),(943,990388907281733631615105925138),(944,1819512527466643500),(945,1842030525603495980),(948,14352044320389790793794),(949,140203035205839),(950,1769950940997263366),(951,14499618272979467206722),(952,262470492332655769768214151186),(954,38085074311363111413989420),(955,144295842390971137499199861702962712723460),(958,8412508017467434606692),(959,3252549),(961,3318085),(962,468430991934496847),(965,3252551),(966,3318087),(968,14942340130748496445506),(970,14610298737421724516418),(971,30239321489415),(972,67103315912816914985099409),(973,1148555359436914878),(974,32039854998555396720312336),(975,932341890627543180),(980,1153061699789250623),(981,80273342496875),(983,756685010740740136),(985,1026900988382969956),(987,1143994578694602878),(988,30240126795781),(989,963850593599782998),(995,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1002,69826371133527),(1003,657604719426961424),(1008,1040432681274671254),(1013,12818284576),(1028,15101255863),(1031,963856087936049173),(1033,69825498677335),(1035,572010484829118496),(1040,31435797894589808457883654),(1041,6510051376),(1042,15503482966),(1045,136903963369620),(1048,1035953269560516713),(1051,454896551270432809),(1054,1148541614803321039),(1059,2150098844208105591415721020260358),(1065,1819524075560099884),(1079,9003029042996780089491),(1086,311992928758668593755471593516),(1090,1117012568181407864),(1092,7674624745370176069774),(1099,17282012711237326575327518455906025508),(1102,1116972980930379896),(1109,127002116546615),(1115,17614238573116594006839822205619388460),(1120,468430991934283783),(1133,8523595838),(1134,6383316631413488566420),(1135,8523220012053610373207),(1136,544992186539229222),(1138,53332622811168),(1139,140203706269883),(1140,47832447057940),(1142,69826370789398),(1146,34088551882774),(1151,3691421725),(1154,495453140528439366),(1156,113260906021007),(1158,9445881510652762488994),(1159,140203236540614),(1160,1148519072331612310),(1163,119989097627480888594112530),(1164,1040401339421220919),(1167,4685950432362250092604),(1168,140202229817479),(1170,69827176415287),(1171,8486529217774857560160),(1174,1335357),(1178,32989040254996),(1180,105015844151461),(1181,10939539518),(1182,118761014403219),(1185,1148522920622260386),(1189,17114325155),(1195,454896551270359060),(1197,118761014403220),(1200,8523579452),(1203,34088887181333),(1207,14497194120),(1208,13540387581146570522690),(1210,743151116342337574),(1211,32947139744644019507281964),(1212,69825498636343),(1214,32989040255012),(1215,74961075454361527884324984),(1221,34088551882790),(1222,544996034964398118),(1223,463926291520200745),(1224,1117016417478754424),(1229,8523710556),(1233,9445804942310728138925),(1234,140753461969069),(1235,15101116612),(1236,17114800372),(1237,2097401),(1240,1148555905367113890),(1241,3557163040),(1243,88515182559248),(1244,11878760480),(1245,120411020517523),(1246,10133700616),(1249,8523579445),(1250,6509723656),(1251,9408839379524223475862),(1252,53329065574417),(1254,4686022489958167199788),(1260,486445941139210300),(1264,17114554525),(1267,53330475032593),(1270,4464575992131244785671),(1271,69825297104947),(1272,47834259308599),(1279,140203706245310),(1280,69822209974304),(1281,8188076061),(1283,9999482902),(1285,5152286701149666038394332898271368),(1286,47831507435527),(1288,16712106168),(1289,572010485164728352),(1291,391851654179504150),(1292,125909249327237),(1293,123616465476733269268643844),(1294,8188166197),(1297,314468810017979606455774847022),(1298,631418941572030871145016434838),(1299,393245),(1301,1126034062429315219),(1302,53803323994527483543601180),(1303,906210194384828244073138995238),(1304,67102135271651103778979985),(1306,2039992),(1308,16711868600),(1309,4058752127208035762198),(1311,7674638264415596716168),(1314,972895730301067411),(1319,441403896880578610),(1322,995397782700515474),(1326,1040432681274720431),(1328,3557064723),(1329,69824827506767),(1334,6789226075723526119559),(1335,30239724142614),(1336,140203236532400),(1338,140753327890608),(1343,9445881505702342918306),(1345,8301827554674377588872),(1347,1071978770998018193),(1352,8523726910),(1353,1040455223477338247),(1354,100066027610166),(1356,126454307012669),(1358,9445881505701738938530),(1362,1148538315999994054),(1364,1098996520672854164),(1369,22542136090629),(1370,495452590638030889),(1371,8818579613909079687364),(1372,368657),(1377,98530332310453589293457414),(1378,140754602909886),(1379,391851654649405462),(1380,140753462198417),(1381,3959873568),(1384,140204444647640),(1387,544991084745760809),(1388,1823994134915096582),(1391,120960776175637),(1393,7674638256169058181253),(1395,77078282337941328869294242),(1396,1148554258850832504),(1398,876604),(1399,549493036112404539),(1402,792726454291169289),(1403,118761685926023),(1404,8117504253867792375965),(1407,55531511849020),(1409,1117010915222388856),(1411,972895731106373767),(1412,69827176046639),(1415,6174384160),(1416,56628540227631),(1418,15503966423),(1419,1098999269854257299),(1420,14899929238),(1421,17181909176),(1423,140203236311206),(1425,262462330902642123870004674578),(1427,140202833838225),(1428,8301823051074750234764),(1429,77379960255384546129690686),(1432,8523489359),(1434,753723),(1435,1148547662855405744),(1436,1035953266741813289),(1437,3837386691975785865248),(1439,486445941273698372),(1441,2576128491365168170659189658861612),(1442,8523702366),(1444,15503909014),(1446,727940178971584252433408524294),(1448,1116968032187777040),(1450,108864805675144),(1451,572024229395554336),(1453,468430992873914404),(1455,572024229395554366),(1457,855784546460942375),(1458,136354073288824),(1460,4464575992129231691817),(1461,468430988847120391),(1464,9445881514501657575622),(1468,15503843494),(1469,140203236532407),(1470,17114800343),(1472,1148536114828992690),(1473,62870636653085369849487496),(1474,53332622442525),(1475,134152767954996),(1478,3020234784),(1480,123709554925701),(1481,32988368994321),(1482,4161011741),(1486,118761685926095),(1492,118760544542855),(1495,139654822863034),(1496,8523726942),(1497,66498484090639526938181777),(1499,140754603163823),(1500,5839044627),(1502,8188108845),(1504,98531513050719486512644174),(1509,118761685827734),(1514,123709555245192),(1515,47832446959624),(1516,972895731106242695),(1519,53332421566496),(1521,5839020087),(1523,1946337300),(1526,1121517267991543941),(1527,544994935452770372),(1528,69825498636355),(1529,53329870954518),(1530,6509740052),(1531,1148518522240155798),(1533,3837314625581896466439),(1537,120960775856261),(1538,906210194384796718875747663942),(1539,8302034753247350751377),(1541,6308945939),(1544,69827176546359),(1545,125908578615444),(1548,4095641094161963606038),(1552,7248511029),(1553,3557179428),(1558,123153825849411),(1560,1098997070428741780),(1564,876597),(1567,7563957791726800871560),(1569,69824827285557),(1573,69822679760918),(1578,55528894341140),(1579,123709555261636),(1581,118761685901447),(1583,4161241117),(1584,507933),(1586,262474118076966323544475885574),(1588,125909182677140),(1589,104465954168995),(1593,884795),(1595,1099003118413734036),(1596,999917328870719671),(1599,14832099388),(1601,47832447107091),(1602,828762948495523990),(1604,51682885427238),(1609,6510067760),(1610,981897982155816976),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1618,252559716987521837668862312452),(1619,8486529194685113376822),(1626,262460819745340580137078677510),(1627,1008926177124515936),(1628,262470492037476332790507159556),(1629,14905446623357140467741),(1630,6510329885),(1632,468400752277233669),(1633,119687567288493311217205314),(1638,47832917008437),(1640,32040297760945562395926534),(1641,572013781216305193),(1642,7181320242),(1643,463922444504588329),(1649,1153061709118496958),(1653,47833453936695),(1659,855785096552431751),(1660,1819512527802261548),(1662,10773132750418941878293),(1672,436900846203306001),(1674,55531511709741),(1678,92369446215720),(1684,17593662578695),(1687,783720904035377307),(1688,105015642783906),(1689,981897982155915292),(1691,55528894382125),(1693,10847144930335655264275),(1695,1008906931979452512),(1696,140203236384913),(1697,69827176136751),(1698,1116993323036344440),(1700,2751643665),(1701,127008761045158),(1702,136349911810081),(1703,1117016417612955768),(1707,463922444504784918),(1715,3837386691973973352455),(1716,1035927981732978822),(1718,1040432131183337622),(1722,136903627669652),(1724,262474421489161483201370275844),(1726,8523220015354763034774),(1727,270245116848013317),(1730,121509860581509),(1731,8412724196295184293984),(1734,936844940499099784),(1737,123155772080161),(1739,2751627281),(1740,262463237855265752722788368388),(1743,47831507533831),(1744,29140413947945),(1745,74960153031586150884679800),(1749,8486511172590022500448),(1755,8523220013702877814871),(1757,15503483006),(1758,124809201172684),(1760,47830903455763),(1761,262473816140686350512724017158),(1762,8214690355266556165292224770646037),(1763,14905541226988136923168),(1765,127005875118215),(1766,1144032512986611838),(1769,69822142816288),(1773,436896996302069777),(1775,32989308690452),(1776,29140078297108),(1779,122406949266710146943524885),(1783,69825095983126),(1784,7674566190327542120583),(1787,436896996302168093),(1800,8191286718314249928849),(1802,29139809861637),(1805,1842008535035191302),(1810,450407795049955357),(1811,2576128489248662461534013315137540),(1812,1013430876934627473),(1813,468430990323638319),(1815,1040435979809603719),(1816,14631444613),(1817,56631157776391),(1819,3911007011441152860182),(1821,32038674262801896899411984),(1825,77380661420835824102465687),(1826,53330340814865),(1827,544994385696464934),(1830,1013430327178821792),(1834,137455329755299),(1838,7932987261437885997188),(1844,851274898043265171),(1845,123314344747336098625716290),(1849,4026867729),(1853,3691421732),(1855,269902968640626434001976442908),(1856,6715272442052011352127),(1858,1876131),(1861,55011511845290076996902999),(1863,557139516642253234127217361041),(1864,123709890871459),(1875,67625804152854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c39484b700f5 0x1dda05dc1af19f2 0x2ec55c8b0f0abe 0x27c0288a6f023e) (w 0x2144015813d00a6 0x6bc28580b7108a 0x212c01385790122 0x28401c40518052)) (q (w 0x210c1e68015109a 0x144089811b023a 0x215c0d780270aee 0x212c28586af0062) (w 0x2543cf40158052 0x7145c940278b6a 0xa412b884a8063 0x147c15884088073))) (q (q (w 0x169c0978b8118f2 0x1461d883b31086 0x304c06c85eb1099 0x44c18e87af0056) (w 0x56458c8555109e 0x13944228851162a 0x14e00a88490a52 0x239413784b505bd)) (q (w 0x14c2bb837f0b72 0x3b4028871b0eca 0x6bc33a83e3055e 0xe5401c87f506c2) (w 0x1abc422885110ae 0x212427280291096 0x8dc2c54039802a 0xf8c2af855b051a)))) (q (q (q (w 0x258450e81af1a86 0xdfa028c6c1072a 0x167c0af40538af6 0x211442880508123) (w 0xe601c80291096 0x15a204fc5731765 0x28600a88490ae6 0x284048847b0779)) (q (w 0xe400a88491022 0x2442b585688123 0x5601c80151092 0x16ec165848f1979) (w 0xe62b086df0d86 0x6bc00a87f51a3a 0x56014884b108a 0x215405885e91095))) (q (q (w 0x16465a4015802a 0x1661c28dde8053 0x24604a810902f1 0x2861f081d10ddd) (w 0x23d2058c6451521 0x2f0202ac98b00aa 0x2de3c487c30c96 0xdf205dc7170d55)) (q (w 0x1f444e40bd8e3a 0x125a03ec0150106 0x20e59886430b0a 0x159206ccbbd10a5) (w 0x1dc09f40eb8f62 0x7145848a0081f7 0x14c3c88451008a 0x11636081b1096e))))) (q (q (q (q (w 0x1822096c2670029 0x50e6c685b51706 0x54634686990655 0x2c7a0abc2630029) (w 0x145c0acc1ff081a 0xecc177415f9912 0x7fc50b4169876e 0x4743078611081a)) (q (w 0x33ac0ac833c82db 0x4740b681230762 0x75c23941598c9a 0x304424c81e282df) (w 0x2a0bbc68313de 0x13c1ee80c3055e 0xe4c09f813907c6 0x85425640c381fa))) (q (q (w 0xd4c1808c6b0692 0xafc26980d282f7 0x2fe2b980bf0156 0x2ac04a80850199) (w 0x16a46c2817e830f 0x6262998b9082ff 0x66430280ab00c5 0x944516859b079a)) (q (w 0x1b940ce83010666 0xc0451240638342 0xd4c488406380c6 0x2fa031c30100c6) (w 0x11341c08cb70132 0x20a43f283cd17ee 0x67418080631002 0x18e0d081af0356)))) (q (q (q (w 0x2ca05fc5b5030d 0xe9c05f8609095a 0x34fc08488290602 0x2c9a059c8010fca) (w 0x6205fc7d70ade 0x1c2c07480ef158a 0x4ac09280bf0b36 0x68403180b3079a)) (q (w 0x2fe0ce81ab035e 0x166c3f9870b1539 0x34cc0a98e10830f 0x54e13c856d0ace) (w 0x63613e8a55079d 0x166c0c68153030d 0x14cc1294153879a 0x9442cd812502a6))) (q (q (w 0x68403180b3017e 0x18e0ce81ab035e 0x134c65b40b396f6 0x1b340c180270532) (w 0x27840bf879b0712 0x20a469f80950212 0x6740d581af0fca 0x9e03180b3079a)) (q (w 0x9c05fc1af1b25 0x2dec05f40278166 0x11f40ca415380c6 0x1f3c084809103e2) (w 0xe0404b8cb706aa 0x12b40d581af0fca 0x2fdc22681c90c12 0x2cc1e68e2f1ada)))))) (q (q (q (q (q (w 0x9c0ce830102a6 0x5ec235406380c6 0x18a4291832b0792 0xc042b783a7085e) (w 0x6bc3f240b382aa 0xc04276852282a7 0x13ec066417b9052 0x148c2f280ab057e)) (q (w 0x2546988349074e 0x34fc08484ef065a 0x6bc414830102f6 0x67405981ab02a6) (w 0x2ac26b80368167 0x353c04c8df0806f 0x22246988a310586 0x33626d883b0152))) (q (q (w 0xe9c06989390939 0x64c2cc8d330136 0x34c4095801b06f2 0x6e05483c3003a) (w 0x6c22b8a6d00c1 0x2a409580130602 0xa5c15180d28037 0x94405484d70036)) (q (w 0x34c405f819d0342 0x4ac19880b3003a 0x15642a9846a8037 0x34e180823112c2) (w 0xcc409285e50049 0xddc1c180d28213 0xcc40928025074e 0x2fc08480150602)))) (q (q (q (w 0x2cc0d0880d0036 0x154c26840d380c6 0xc040d080d3074e 0x2fa00dc01b0166) (w 0x193c54340b39012 0x62c69985990832 0x372c29985531c9a 0x2fc128819d09b6)) (q (w 0x2fba069c1a1100a 0x382084c63303d2 0x236c32286431446 0x1c5a0bdc6c10dde) (w 0x327c3ae873b1816 0x5ec1dd83d7076a 0x6841048bbd0212 0x200a0bdc61b0d82))) (q (q (w 0x1ffc069817b0012 0x6bc1a980150166 0x68440688070ff6 0x6c19f8d4d00c6) (w 0x51408181728013 0x34e21781728167 0x40e095830b003d 0xfbc1f983a70a0d)) (q (w 0x10bc0bc80990206 0x2cc04880d30292 0x25c21781788167 0x1a82059c0b31a62) (w 0x36f4167802307e6 0x16642c78099003e 0x118c0558b29006e 0x66c2568d3105ca))))) (q (q (q (q (w 0xde26d83010646 0x2660cb83430325 0x2401b856f0165 0xde031819d0036) (w 0x3252059c599014d 0x5c404e80430cb6 0x15bc09581830fae 0xd42021c25b085e)) (q (w 0x242402180a7031e 0xf2425640438602 0x325204ec1730322 0x67404e81490316) (w 0x6ac004842f0ade 0x4ac0c487d6813b 0x96c0598043013a 0x6ac004819d006e))) (q (q (w 0xa542c78464806f 0x1772021c42f0316 0x136c2b780430b32 0x8400b801d0fae) (w 0x6ac004819d006e 0x9243188ac8806f 0x2ec446d864107aa 0x22ec0d581530e1e)) (q (w 0x6c19f803700c6 0x52465b4043835e 0x2cac19288dd09a6 0x266c1ea86310552) (w 0x1e7c0cd86c112c2 0x2760ce82eb012e 0x2a400f84d31111 0x2440ba87cf0292)))) (q (q (q (w 0xbac3cf809d0ab2 0x13d43cc819b012e 0x10c2bb870f1052 0x67400481ab02a6) (w 0xcfc01b80631176 0x34ba048c1af0036 0x1bc44480991b1a 0x32dc12384c7015a)) (q (w 0x141404f80c9039e 0xe9c217838307b2 0x244451858501c2 0x540ce80430aee) (w 0x54c004815506a6 0x22d441488870356 0xcfc01b80631176 0x36aa004c1af0036))) (q (q (w 0x22e40048d87008e 0xcfc1a981af006e 0x15c22840098036 0x11b42be801b9986) (w 0x1b7c36186e30b6e 0x15840d180150b76 0x6dc7268e8e806f 0x25842ac8e730fae)) (q (w 0x13541f7892d002a 0x17d2021c3fb0a66 0x941d6808d074e 0x6dc0da82370fae) (w 0x16241f287ab033a 0x2e43dd828104ee 0x12f4232405787de 0x282031c5331c9a))))))) (q (q (q (q (q (q (w 0x18c0ce80571d02 0x10c4b085591a86 0x18fc49684d50d82 0x10e1fd83ef04ee) (w 0xfbc748894b01d1 0x20f42c6846480af 0xfec1f78057090e 0x10c3db40578a66)) (q (w 0x10e1f78e8500ae 0x120a02bc6710029 0x20944184063931e 0x24641283ee811b) (w 0x1dbc04cc53d06fd 0x24b41f182df0ece 0x2e1a04ec1af06d2 0x168c28e409f874e))) (q (q (w 0xb4c022842b107e 0x24b459d83e3013a 0x18cc1fd8529035e 0x18c59f82910c62) (w 0x2443e685d116b6 0xfdc1f287ab011a 0x1ecc02187cf07de 0x140a048c7bb09ca)) (q (w 0x33c5d7839502b6 0x151c3e38a3915a2 0x1a9472a852b0502 0x5204ec3ef09ca) (w 0x1f3c1fb809d00c6 0x143e687b30086 0xfbc3dd80911076 0x2d5c0298b4280c7)))) (q (q (q (w 0x2a1a029c6c10afe 0x119421585a90ca6 0x20fc6dd89e10f9a 0xabc31987d700a6) (w 0xf7401282d3051a 0xdc41189d91c8a 0xf943d5863f125a 0x18c3d9827707ee)) (q (w 0x1f3c0d783fb0462 0x206201bc3ef0086 0x72c089811d06a2 0x2bd409e40538392) (w 0x208c1d882d300a6 0x16240d7892d1276 0x10c3e783ef0392 0xde01b801500c6))) (q (q (w 0x14e29b85471d15 0x36ec41881c31075 0x14c00a4091907e 0x1435287cd0c32) (w 0x18c3d980430f9e 0x14e1f780370122 0x5448c8db71031 0x14c44e88310c3a)) (q (w 0x1ecc03180370122 0xde02187cf07de 0xde01b8e8507dd 0x54a021c12f0219) (w 0x1c2c2e440538356 0x2461d386a680c7 0x1df204ec62112ed 0xdc30f406d80da))))) (q (q (q (q (w 0x29e31081d28143 0xd2054c3e70e05 0x185c602403587ce 0x3263608d428167) (w 0x20a069c4db0cf5 0x17444f64083881e 0x126024846e81c3 0x1a34257847102a1)) (q (w 0xb9c00a40e98d32 0x43617480148207 0x520a2c1e70029 0xd5c00a414983ca) (w 0x54e176801482a3 0x520adc2e30029 0x22400a417185c2 0x20604080148113))) (q (q (w 0x520b9c1eb0029 0x85400a417586a6 0x5ee10b801482f3 0x520bfc21d0029) (w 0x7bc00a41838436 0x21e0438014830f 0x520c6c24b0029 0x86400a418f849a)) (q (w 0x33e06780148323 0x520c9c25d0029 0x98400a419584ca 0x65e118822a802b) (w 0x7da0ccc23103f1 0x8c40fd419b8462 0x22e118808a833b 0x4820cfc23106c1)))) (q (q (q (w 0x14b462b41218462 0x17cc150819a834b 0x184a0cdc6a30e32 0x26f429041bb8306) (w 0x2d520e0c3f307e2 0x1bc0e041c58112 0x1f5c0d685290882 0xdc0d28cb7038a)) (q (w 0x116c230845507e2 0x70635485f2834b 0x72644e818d1469 0x1f3430b83690d61) (w 0x141c05287b3121e 0x15f42bc82cb0aa6 0x2cd458785b70b76 0xfd43d583e5035e))) (q (q (w 0xfcc1ac83a707e2 0x29644e87cf006e 0x208c20582d710f9 0xa1c0e287d71846) (w 0x39ec01d81fd033a 0xfc40e780370f56 0xe5437287cf038e 0x187401d87b2833b)) (q (w 0x72e4e187b6838f 0x236285808d0349 0x19346dd83f10c1d 0x72a0d2c7b707ea) (w 0xdc113855916fa 0x1e43d082588397 0x2dac1fc80db0efe 0x15dc58a87cd16d2)))))) (q (q (q (q (q (w 0x75c31986d90b6e 0x14a43d9846f0092 0x22740e38e150076 0x157c65c40498396) (w 0xe746e1810101f2 0x1f342e880e11676 0x102c1578099034a 0x7043d9808d07c6)) (q (w 0x12402887b7033a 0xf942d681af072a 0x22741fa80370f56 0x2e43e740498396) (w 0x156423b40498092 0x444012850101fa 0x38cc4e64025806e 0x298c64f809d1b86))) (q (q (w 0x173438587b70192 0x11d434482f5036a 0xc5418c82910da6 0x140407a847700b6) (w 0xf941ca80250ade 0x1243dd80370f56 0x6ac55c8dc6804b 0x962998024811b)) (q (w 0xc4c410868917f5 0x25e40e187b68223 0x1f3c0a887c703a3 0x28d402487bb004a) (w 0x75629b846e83a7 0x66c3d981e58c32 0xdc00287cd03a6 0x1aaa0cdc39507ea)))) (q (q (q (w 0x1c7438b83350992 0x38543e0884701f2 0x17e1ca805f1b3e 0x1aac16f855f0569) (w 0x1db438b87210ece 0x2646e180ff01f2 0x19d415781af072a 0x3840d287cc83a7)) (q (w 0x17c0e087b303a6 0x67433a80ed055e 0x227402889b30f6e 0x1eac1f281af0336) (w 0x943e783f5006e 0x34a012c0490f76 0x2adc21d808b090a 0x135429c80cf088a))) (q (q (w 0x1401280370a6a 0x142c0e887cf0e1a 0x1f1c19f8b1a8093 0x722045c0250092) (w 0xd2413e849f032e 0x1a8437b86d1059e 0x1c1c04f83f308c2 0x1f1c180833f0116)) (q (w 0x114c00283f50092 0x15a024c025113a 0x227402487bb004a 0x120c0d387ce80af) (w 0x1243dd80570076 0x38ea024c025113a 0xadc0bb40579612 0x22e19c833d05f2))))) (q (q (q (q (w 0xdc01283a71551 0x14f408040d389ca 0x34a0bbc5bb091e 0x16dc0bb839b0aa6) (w 0x6bc01280a107ca 0x2ea050c0b90f9e 0x1eea05dc0e106d2 0xfc2069c0a11156)) (q (w 0x1f1c0ba81bb013e 0x1f340d280d381a6 0x941fa81c70c2e 0xfd406941778092) (w 0x117a069c1a5004a 0x243e340a98152 0xb409f819b97ae 0x2843dd802519fa))) (q (q (w 0xd40cd80da833b 0x40ce8b5b005e 0x1da43a6877b0152 0x943d583e50f22) (w 0x1b0408485d104da 0x5dc06987cd0106 0x602480a10f76 0x236c605811d1645)) (q (w 0x160c34586450a26 0x9b400084df0d8e 0x174401287ab0d82 0x1eec0bb80d30f9a) (w 0x3a435040018142 0x4e41f9817901ea 0x27c1a48113004e 0xfd40ba83cd1222)))) (q (q (q (w 0x1f3a013c025074e 0x27c4057840d134e 0xbc401387c7023a 0xdc36184df0d16) (w 0x171a013c0a10f76 0x269c3e781ad0212 0x27c420681c50fae 0x1eac341868905f6)) (q (w 0x43db8027006e 0x12406987cd0ba2 0x2a605087bb023a 0x23a425b803501bd) (w 0x269c3eb87cf035a 0xf94206840f038a 0x9c01280370f56 0x23042e880010f6e))) (q (q (w 0x474054833b0416 0x1eec0bb80d30f9a 0x25c405940358142 0x3a9c28b84990212) (w 0xf9408e80351476 0x43db80270f56 0x5dc06987cd0ba2 0x9e02480a10f76)) (q (w 0x27c1f889a70149 0x1edc01387c702ea 0x1abc01280370002 0x605087bb0092) (w 0x9e3b58429134d 0x1dd426e86c515dd 0xf8c080824506b2 0x1b54496893b0132)))))))) (q (q (q (q (q (q (q (w 0xda401387cf014a 0xdc3d583e50012 0x1eec0bb86af004a 0x174400080490142) (w 0x1f1c3db81a50f9a 0x302c3af40278f66 0x4243c88c9f09be 0x1d8436085d10106)) (q (w 0x2b7c09f403584e6 0x2f541f8806f1d22 0xde01b853318ae 0x1f3c2bf88170c91) (w 0xd43e68447006e 0x8dc5de87630f96 0x1eac1f280091ba6 0x2843dd802507ea))) (q (q (w 0x1b043e380010092 0xcf2013c7b3004e 0x81c55a8cd70f52 0x19340b64035823a) (w 0x41fa80350f9a 0x29201ac0a10f76 0xd438581bf013e 0x1eec02486af004a)) (q (w 0x9619980010142 0xee46088bbd0115 0x1edc0b380358d82 0x4013811d004a) (w 0x1ecc02480a10f76 0x6e454140018076 0xc5a012c09502a6 0x9e07f813b005a)))) (q (q (q (w 0xcba016c1830029 0x35fc0614037874e 0x684045c0fd0726 0x1494216851e812b) (w 0x4340ad82848133 0xc5401981e0813f 0x1d641c682f50c1a 0x41400040338e92)) (q (w 0x10c43e740a18216 0x13f409440a58b42 0x11ec2a785510d42 0x1f3c5e585d50612) (w 0xfec72e85270132 0x139458388290802 0x2a66c28c028133 0x2a4552856b0295))) (q (q (w 0x18741d140c38986 0x36e07a826a81a7 0x37e210817f0c29 0x8ba074c49b1795) (w 0x61c50c410197b2 0x10740a341298ba6 0x51e06988b08277 0x2c1c01d80990149)) (q (w 0x54435d409989ca 0x34414f81fc814b 0x54c032806b002a 0x4e00984d91752) (w 0x1960968d6902ad 0x652035c10d0259 0x124c28940d18306 0xeec058414b8a2a))))) (q (q (q (q (w 0x1a9429b80a48163 0x18d40ed85de814b 0x59e01d892682af 0x37a0b6c1450029) (w 0x5ec6a540df8c9a 0x18ec086867c82ef 0x241413f80b282ff 0x269457340b391c2)) (q (w 0x64000418786da 0x4b200cc023003e 0x19e200fc29b0542 0x8e0ba81910262) (w 0x4c60f0874b0f79 0x293a08acde10229 0x4c42ab419b8a7e 0x67605680188263))) (q (q (w 0x16e02c809d00b5 0x1dd436281310c19 0xb7c25b805b01fe 0xf7415780330ece) (w 0xe540d780ed1046 0x157c3198c208067 0xc5471587748263 0x52403541a780b2)) (q (w 0xd1c1b8819280d7 0x320c0ff80148373 0x20404381a48377 0x25c08180d6834b) (w 0x5ec0ca40978366 0x34ec38b40d782b6 0x27c4d141038ea2 0x166c473890d16e2)))) (q (q (q (w 0x56e38584230c9a 0x187445980471161 0x61c67140478c36 0x61e26a870b0c9a) (w 0x2d20cac63b14e9 0x2d61db83b3072a 0x208c5c682d500bd 0x1fc000405f835e)) (q (w 0x4460eb81108383 0xbcc588811517e9 0xe6c01c4115835e 0x24d41c281148073) (w 0x208ac1af0f72 0x5e0108017003a 0x7643a82570ff1 0x86003808b0ff1))) (q (q (w 0x8201cc1a90071 0x64a010c7f90342 0x11ea045c2d300de 0x2a4061849b127a) (w 0x64e00b84c30a52 0x10dc1e386670e09 0x19471881450d96 0x126c2008087088a)) (q (w 0x155428e812706ba 0x139435785291632 0x1d02032cb15002e 0x64c2df830510de) (w 0x14742ea849b0bc6 0x49e01d85a10aaa 0x5c1d384e50a52 0x5dc4d8406580ca)))))) (q (q (q (q (q (w 0x5c326879b0246 0x19658a80648247 0x29e13480a70c59 0x19605c839700c9) (w 0x200a05ac0b50465 0x14740c9825701a6 0x19427285290076 0x14a401d8146828b)) (q (w 0x49a032c065028a 0xe9c2728529162a 0x169c05c8065002e 0x12ec09b862e80cb) (w 0x10ec033808708f2 0x14a420e8b490882 0x15a033c01707f6 0x352093c237008a))) (q (q (w 0x4de0d98c3f033a 0x131c00c414582a6 0x54c61f8137028f 0x368441b809c82ef) (w 0x5de0d981768327 0x2d945a881450fd9 0x105c4ad8884828b 0x14a457484810186)) (q (w 0x235c0cec01709ca 0x7162b0880b0ab2 0x1220e3c1af0399 0x71c43f8b0704b6) (w 0x15640e285291806 0x12627285611016 0x3d40a880f31101 0x15644158a3916fa)))) (q (q (q (w 0x2bdc0e541c58092 0x139429887f9020a 0x2fb40528577124a 0x14c427287151056) (w 0x15840e280170d82 0xd2a024c0490ab2 0x5c6988285060e 0x21fc12d80e8838b)) (q (w 0x2d2446b88cb19a6 0x14a46018b03033a 0x62074c0171016 0x89c1fd8b9d0b3e) (w 0x5c29884e50e2a 0x1af472182bc8393 0x15840e480e883a3 0x84a024c5590092))) (q (q (w 0x39a074c8b10b4a 0x39e28580e90e7e 0x39c4c7852f1165 0x1c5411386a507ee) (w 0x21d2073c017000a 0x14bc0a888bb075e 0x1a9451c8b7d0aee 0x156407380170e2a)) (q (w 0x3bc00c40e78092 0x18e0da80630e16 0x39c02480b91171 0x15cc2b580188093) (w 0x3a6043816c81cf 0x130c06185730031 0x30e00b8529033a 0x4bc58c85771709))))) (q (q (q (q (w 0x3be47f887f035e 0x30c46b80491385 0x30e45c80ef1016 0x2077c2571015) (w 0x96c5838b9d0152 0xa12054c52909ca 0x5c2564151802e 0x67600b894282db)) (q (w 0x148a0e4c01708b5 0x5c2da41db802e 0x79e00b85be83c3 0x35f20f4c0170c11) (w 0x5c51841eb802e 0x7be00b8a7e83db 0x10da0f8c0170e71 0x5c0a141f3802e))) (q (q (w 0x6e600b81b88287 0x27a09dc0170275 0x5c0ad409f802e 0x5e00b818682b7) (w 0x21c096858917a9 0x58c00c41878002 0x30e05c80c282c7 0x620e4cc5b0391)) (q (w 0x270c45d41f58ada 0x20fbc6a50a5e 0x100407385751376 0x3d46ba882b1862) (w 0x14c457b8b9d08ee 0x7dc35284e50b5a 0x3a2024c0c30092 0x40409081cb021a)))) (q (q (q (w 0x24845db81d10266 0x1af400281f30b4e 0x2b44348868d0e0e 0x12606180490a62) (w 0x1422061cd4f180d 0x13540be40e98d1a 0x4ce0d68d288203 0x5720bec0fd027d)) (q (w 0x160c2c287950ac6 0x2784031415d872a 0x39fc36e40638ade 0x920d6c6c112c2) (w 0x960928d4500fa 0x57203ec58f03d9 0x18ac38b8451011e 0x4fc2c2858300ea))) (q (q (w 0x23e08b811b01fa 0x30c03080ad1321 0x100404787ed036e 0x2f9c2998bd512de) (w 0x22e409f806f09aa 0x3f444d88cf0afe 0x1244568d4d1016 0x23e4ab88c280c3)) (q (w 0x5436583410e01 0x1dac150801f110a 0x4340bf8a7506ea 0x7e38581ef09aa) (w 0x1fb41758195011d 0x5f4037801f00f2 0x22b4474887f03de 0x1c2c07e83930092))))))) (q (q (q (q (q (q (w 0x235c12b88b9003f 0x15dc4058d4d00c2 0x15fc07888b880c3 0x1240308577115a) (w 0x1c5c25b8cc2811f 0x271c0f840ad80ea 0x2b43f681b312fe 0x4e4089811b022e)) (q (w 0x23a443f825b027e 0x6bc2bb88cf1136 0x23c46b89e116ca 0x2b602488ad00c2) (w 0x1144078c55f15fd 0x226c09e862b021b 0x15e40d78395119e 0xec46188ad0afa))) (q (q (w 0x49605680ff0092 0x1c60388e1b0219 0x1c43f689b9026d 0x2d94056812500de) (w 0x15f401d89e11186 0x233c44d81af0af2 0x1240308395115a 0x22e2056c08f11ae)) (q (w 0x23c46b80ad00c6 0x370a030c57700c2 0x370c461408f8776 0x235c1ee83bb0076) (w 0x4e408d88cf1136 0x202c1c98d4d01fa 0x7a056c049115a 0x353440580ad0b36)))) (q (q (q (w 0x25fa00fc0ef1172 0x1d438e40ad82a6 0x2b626c80ac81df 0x226c46b808f0ce9) (w 0x6bc09c811b119e 0x230c02488ad072a 0x164194408f8076 0xe540d78139022e)) (q (w 0x233c4e28c5500ea 0x23c4f081451136 0x230c02488ad003e 0x7c44bf410d8076) (w 0x365c48887ed060e 0x27845b2810d033e 0x21fc089825b011e 0x22b40d788e90272))) (q (q (w 0x232047c01f0092 0xe5403a810d8e3a 0x51404b807c80eb 0x1f8203ec7ed09aa) (w 0x1c5c0cb875d050e 0x67c03b834f019a 0x1d43f68d8d00fa 0x44c08d813f00de)) (q (w 0x233c44d81391b82 0x6d402488ad09aa 0x21fc04788b9003e 0xed41dd83b1126a) (w 0x49646b839507ba 0x1fb45a8802500f9 0x62412d8000804b 0x1fb40da80cd00fb))))) (q (q (q (q (w 0xebc43f8025033e 0x18409281ab11ae 0x9600f808f1172 0x21fc012812b00f9) (w 0x23c45c801f075e 0x7a012c8d700c2 0x9404788b90202 0x232c0c188de804b)) (q (w 0x145a03ec97910fe 0x233c03e808f9af2 0x23941bf80f901fe 0x6bc02488ad11ae) (w 0x43203ec02500c2 0x2b43f6807d0236 0x3e407f88cf1136 0x21fc00f839504b6))) (q (q (w 0x12445688d712f2 0x367c38e407d804a 0x19d403e8bbd10a6 0x233c44d81af0d82) (w 0xec46180f901fe 0x12445688d7004a 0x6d46a7829480fb 0x1f445c84d50316)) (q (w 0x1f601280f5003e 0x103c650890f1195 0x221428b83fb081a 0x1c409e40ad8916) (w 0x226c2db8559015a 0x1841bf80f5119e 0x230c02488ad035e 0x27840a283950076)))) (q (q (q (w 0x1c600f807d004a 0x221424588e508a1 0x1142056c8cf1136 0x18ac05684671a22) (w 0x233c44d814500e2 0x6bc030837f01fe 0x944f08049115a 0x1ca038c07d003e)) (q (w 0xb9417581c51b46 0x25f443f825b12fe 0x27845b280f50366 0x15640cf807d003e) (w 0x230c03881d70b6e 0xe5403080250076 0x39cc3f64061835e 0x1861ca807100c2))) (q (q (w 0x2c7c08c8c770c21 0x18a038c64d0306 0x18445c818b0b2e 0x7c01280f500fa) (w 0x961e48a0a803f 0x1863a186c51405 0x15846fb8a131101 0x21c040800080e7)) (q (w 0x206095800080fb 0x21e1798d370e85 0x21ca056ce4d0031 0x12400f81c7014a) (w 0x3342f488a2819b 0x22ba066c049003e 0x7c02480cd0386 0x43601d88a4819b)))))) (q (q (q (q (q (w 0x70406a41198092 0x46206ac1b315c6 0x33400288a703ca 0x126024801f072a) (w 0x21e098848b010d 0x1d2066c9ab003d 0x3e404740759b82 0x1d44e2408f81fe)) (q (w 0x114424580e280eb 0x1d407a8e1b0a06 0x25bc02680130fba 0x300c58b807d0002) (w 0x15642af85370076 0x15fc50987f906fe 0x21ec43a86a500e6 0x1c340038707039a))) (q (q (w 0x4e00f8049019a 0x4c0d78c4310e9 0x7c02480cd0e1a 0x231404380188027) (w 0xec1db895b04aa 0xf7440680f50a6e 0x2fcc5fa8bdf1596 0xe54352811d035e)) (q (w 0x4c44088bb11a6 0x3343868707000e 0x2fd2009c049003e 0x284c2af837f011e) (w 0x29400940738afe 0x48451a4013803e 0x231203ac013003e 0x13400040878076)))) (q (q (q (w 0x15644298c030e3a 0xf745de880504b6 0x107c5308e150b6e 0x1b0445981af0afe) (w 0x22f438681d7072a 0x231c29b803b1356 0x1d40098005111e 0x211a026c049003e)) (q (w 0x46c05e40758192 0x6bc0398e15022e 0x2d14024804d0026 0x126024857f17e2) (w 0x1ce01d85e91161 0x23e30c839503a9 0x12402680730026 0x70c4664049803e))) (q (q (w 0x23c043404d800a 0x7c024804d0026 0xc52009c01f0386 0xa4300401f92ce) (w 0x5e41a440298bfe 0x11d46e287be8093 0x229a026c62d0992 0x2202039c8cd00ca)) (q (w 0x1762043c87300ca 0x1f5445a408f8ee2 0x14443a40a58c46 0x34fa05ecc39000e) (w 0x2ef40f588b10252 0x22cc4298183050e 0x30e421380511b8a 0x28741ca896108ea))))) (q (q (q (q (w 0x33662180bd0d82 0x46645180651175 0x2542cd80631009 0xa0a031c8cd111e) (w 0x23c053412185e6 0x1834316816b0ab6 0x366400f408f85ea 0x5941dc8c4b00aa)) (q (w 0x7e07c80ff05e6 0x156454806511a5 0x29e4418065113d 0x4961cf82cd0849) (w 0x13e09c804f027d 0x2292094c6870621 0x5da095c8c500ca 0x1f409d40898112))) (q (q (w 0x31c441841d148a 0x4c3578007111e 0x167c0338018818f 0x392033cb150b4a) (w 0x1c2072c72d0cb2 0x2de406f80e70142 0x13340a340a18306 0x4de03c81bc8263)) (q (w 0x1c1c883850241 0x4ee1798b110666 0x25f414483b30241 0x45409d83e307ba) (w 0x2c441998007035e 0x5c451f411585e6 0x2d3432184128243 0x1d3c3b0878d0052)))) (q (q (q (w 0x36c45840298eb2 0x13c08b80ee81b7 0x34a2027c139027e 0x2e444140ef8236) (w 0x1445f880c68277 0x1943ff41459872 0x5a409e4147901a 0x4b403786750f72)) (q (w 0x208c0e782d30512 0x1abc1998e7b06ba 0x4b60d783950026 0x51c03380a1115d) (w 0x1cc096808704ae 0x4c0a280c700aa 0xecc07c8328818f 0xe541088be30f72))) (q (q (w 0x6bc0768c390cea 0x46c09987e8825b 0x278401981d30112 0x95c4478805119a) (w 0x3b41ca88231872 0x52099c12d035e 0x22040c1825b00fa 0x1c400e4153901a)) (q (w 0x5ac2ac813302a6 0x73c2d6805901ea 0x19d415787750c1a 0xb4c09681af01da) (w 0x31c61c83951046 0x2cda00ec257028a 0x1e6c2bb85b90966 0xec40d783fb0756))))))))) (q (q (q (q (q (q (q (q (w 0xe5441182d30cea 0x3944f0801880e3 0x54c00e807102bb 0x15640e786310266) (w 0x5ac306862d01ea 0xb4c096877500b2 0x208c07683b1055e 0xe540d786751872)) (q (w 0x7612b8145018e 0x1443fd80a91105 0x30e412b85ad017a 0x174459d808e80e3) (w 0x18c40a0812b0c2e 0x18b407c855f039e 0x29c02c816b0c1a 0xabc03887750026))) (q (q (w 0x30e441180ed022a 0x741ca81af0cea 0x2fc40528050811f 0x157c73540518b5a) (w 0x15f43c285b8814f 0x1a146b3813c818f 0x35e470d8a1b0c56 0x3fc2af855b014e)) (q (w 0xca096c0c701f2 0x4540d7812d0c2e 0x1a2a019c0131872 0x1b1401983eb07da) (w 0x1dd417a805902d6 0x208c0768115055e 0xe540d786751872 0x7600e808f00a2)))) (q (q (q (w 0xce45980671145 0x12f407480e302c5 0x19e2b785330316 0x23e44081010ff1) (w 0x37bc288811b0829 0x38e225858309be 0x362033c1b500cd 0x1fec40184271b8a)) (q (w 0x1b0461c8c6900ce 0x258412484750ab2 0x159206cc0f5072a 0x1d8c3c787b101c6) (w 0x30e406c8059024a 0x258412484750192 0x298c4e640e3872a 0x49418a8c9f0d12))) (q (q (w 0x221c21383b5019a 0x11d406486c11872 0x3361ca89610492 0x73c09f806f0059) (w 0x68401082d3111e 0x3f45138095083e 0x310c06680e302aa 0x29c444f40219872)) (q (w 0x20340ad8804805b 0x18a071c067019b 0x41403e80011526 0x14cc07180cd0216) (w 0xb4c016888e80c7 0x30e40318a27012a 0x18e0448052805b 0x9c69b80f90652))))) (q (q (q (q (w 0x47407983b313c2 0x28443a82f3199a 0x25401d88011162 0xb445988871176) (w 0x7461c83950042 0x185c094819a8043 0x1fec40181ad0ba2 0x31a428083f700ce)) (q (w 0x4c61c83950a66 0x9e04180f50ab2 0xb607e839512c2 0x113c2c18e330015) (w 0x35e40068b4c8017 0x1d3c30b800b0e86 0x27434382f703ba 0x49418a83190eb2))) (q (q (w 0x310c0588c3900b2 0x258412484750106 0x1f92005c013072a 0x371429d808d0112) (w 0xb44008887035a 0x20c23a800b01fa 0x30e41ca89610492 0x642b384868017)) (q (w 0x19c406876b0b36 0x3f4006c18b0076 0x1b3c0a6402d81ea 0x144400c809f0aee) (w 0x13dc206841b002a 0x25bc5ea84430322 0x41426a807d0002 0x203200ac5330312)))) (q (q (q (w 0x340478015018a 0x112430b80b2802b 0x5404a8e2507d2 0xc642ac8689039e) (w 0x16423b8125062a 0x30e41ca802d01e6 0x11d407540158026 0xbd43168e1b0336)) (q (w 0x14c19480bb01c2 0x3fc07c89e10112 0x221c04a8801072a 0x22c42e881571872) (w 0x17dc45d81670076 0x74010800b002a 0x2784031402d8026 0xb407981a707ba))) (q (q (w 0x59c45885d102ae 0x22ec04a803b1002 0x17dc0058015110e 0x740098c390042) (w 0x19c407400b872a 0x5600580f50172 0x2a430b801f10e9 0x46406d88010066)) (q (w 0x5445a88871146 0x2c00e801301fa 0x13544b780ac802b 0x6d408284bd00fa) (w 0x14cc3ff856f00ce 0x159c0fa401f8172 0x7c31380948043 0x21d200fc00b0276)))))) (q (q (q (q (q (w 0x25440080f30152 0x7c45a88871146 0x2e00a800b003a 0xec243876b0041) (w 0x2e445780158b36 0x34c086401d8232 0x2c29980b90026 0x2540548800803f)) (q (w 0x2f403888871146 0x7c0058627016a 0xb606980128043 0x16a019c39500e9) (w 0x9c06c4059824a 0x32404a847500b2 0xb41ca8961143a 0x9e29985ad0d82))) (q (q (w 0x4c56b803b1115 0xca013cc39004e 0x6b2016ca0d024a 0x4d43448def14c6) (w 0x11d46e2837d0326 0x258450e80c9009a 0xce07e86c1072a 0x9e00580270041)) (q (w 0xca016c0a50059 0x30b4052802d00a2 0x860058021004e 0x208c05a80ed06f5) (w 0x18341ca81af0cea 0x15401d812b03ae 0x4c00f81190026 0x34a00fc0210016)))) (q (q (q (w 0x1f9a013c0130a66 0x4040b08803026e 0xec29988c50e16 0x11d40884027804e) (w 0x2a016c16f06de 0xb2010c021004e 0x4e1ca80130c3a 0xe54458888b00bd)) (q (w 0x7c00580130076 0x2005cc390042 0x1f45ea8a930802 0x41c16440138a66) (w 0x49c649401f860a 0xee40d783db16be 0x863608333000e 0x1c743b08ab90e49))) (q (q (w 0x7e005801e804f 0x2b0a016c42f00cd 0x13846418bb90296 0xccc003878b0e2e) (w 0xb44594033823a 0xf4a016c00b100a 0xe2c04e404d8016 0x22c09f40518ac6)) (q (w 0x2c0ba8009144e 0x14a405c809880b3 0x724073405b8016 0x2c272809109ea) (w 0x2c2b7809080bf 0x1c655c874280c7 0x8203ac1a91729 0x6cc0a1408b8c4e))))) (q (q (q (q (w 0x214000408d8016 0x2c164407f80fe 0x23e0058330810b 0xcba048c00b0655) (w 0x2c19340958016 0x276005842e8133 0x43a050c00b020d 0x2c18240a98016)) (q (w 0x2ce00581de815b 0xc0205ac00b074d 0x2c18140bb8016 0x316005849c817b) (w 0x5b2066c00b0941 0x2c25740d38016 0x36e00584d081b3 0x1d6a071c00b029d))) (q (q (w 0x2c59140e98016 0x46005801081d7 0x120a076c00b09c5 0x2c0ed40f38016) (w 0x3f6005856881f3 0x168207fc00b0ae1 0x2c0f041058016 0x42e00581e6820f)) (q (w 0xa72086c00b03d1 0x2c1ac410f8016 0x456005865e8223 0x1a4a025c00b0095) (w 0x2c19f411b8016 0x49e00583a4824b 0x5ca067c00b019d 0x2c00441298016)))) (q (q (q (w 0x4b600581748013 0x1aa099c00b0291 0x2c01b406b8016 0x8e0058022806f) (w 0x542005c00b008d 0xfb43014047817a 0x14a402f40bd87d2 0x3cc045405f820a)) (q (w 0xe43fc408b8076 0x22e045800700be 0x22c43988a90041 0x2002010c03b01e6) (w 0xee41ee839b00be 0x22c02f80be8117 0x8601088751146 0x22e05080a90001))) (q (q (w 0x3cc0968023019a 0x8e01d812f016a 0x2d405481290109 0x8e01180208143) (w 0x1f8c03e81b30049 0x1ffc022825b01f2 0x10c360803916ae 0x220c079812d0142)) (q (w 0x189c05d86e50046 0x8e01d80210012 0x84011805b1145 0x2a409480988043) (w 0x28d2011c1150002 0xec0794025819e 0x1ac02380f880b7 0x5e4642404781ae))))))) (q (q (q (q (q (q (w 0x64467b406b825a 0x156c3ce4099825a 0x2d5c40985b9008a 0x6bc0498c2d014a) (w 0x11636080210afe 0xd2049c0d90331 0xee44768ac71832 0x1144588035823a)) (q (w 0x23a052c03b0042 0x20041cd83dd0762 0x28469f806b01f2 0x11400480bb025a) (w 0x1a2c26f8896811f 0x1c7407481d90e76 0x138417f81388153 0x174404180a9022e))) (q (q (w 0x1d846cf800b110e 0x1b045de8dd30eba 0x2411b88b51162 0xec010804510ea) (w 0x2ee40a584148153 0x3366cf811709c2 0x1c74067c04d01f5 0x2a463280cd122e)) (q (w 0x367c3b0875d0f1a 0x8dc047800b1ba6 0x2ef405288750012 0x1b0445a88871162) (w 0x23e01d8021008a 0xee4010811d0195 0x11400288b30d82 0x21d40928a34800b)))) (q (q (q (w 0x11404788b9000a 0x1e5c0158032800b 0x2e40024021823a 0x11601d88a50067) (w 0xadc2fe82f903c5 0xf6c19e8c4b0b0a 0x4741d78ceb1822 0x11602286c10772)) (q (w 0x922033c09d00cd 0x8dc1cd896100a2 0xec02288770012 0x96c040806a808b) (w 0x14605d80a101f2 0x1161cd80c90089 0x1402280671005 0x49429a40458076))) (q (q (w 0x1ffc01e8c5e80d7 0x2061dc800500ce 0x384014408f8066 0x2ef411b85d10162) (w 0x151401f40298d82 0xd240698043030a 0x60c52e8b79069a 0x1ffc0da8029114e)) (q (w 0x2405d88a9000a 0x2014c873025a 0xec42ac810f0132 0xf744b085330142) (w 0x1409680290736 0xa643980090176 0x25ba01fc0670009 0x43c726801900fe))))) (q (q (q (q (w 0x156429981b71c52 0xf439189610fc6 0x114014803f0ffe 0x1426a8033011e) (w 0x1bc16980d08053 0x44c004813d07c2 0x60c1a483b1069a 0x229c01ec0bb025a)) (q (w 0x11401486170c3a 0xa6019808f10e6 0x22b4035808110e5 0xa601980050052) (w 0x2b62019c045006a 0x214c02b804f01de 0x31840d08a27076a 0x1b045de80070ff2))) (q (q (w 0xcc43d80450052 0x10e0968035807e 0x4c54a8c7f021d 0xcc653853300ce) (w 0xb7a009c03b000a 0x1d843b38ad9009e 0xf8c1da82450eb2 0x13e022802907ba)) (q (w 0x137c60580e90d15 0x1fec3a18c9f0eba 0x32d405e4057900e 0x15c1cd8aed009e) (w 0x424058808301c2 0x1b045de80330ba2 0x13e0228029046e 0x264299810f0001)))) (q (q (q (w 0x258448f85590762 0x13c54c88c7111e 0x2401e80510142 0xd600280350176) (w 0xb4c0878099030d 0xf741f185590762 0x14454c853312c2 0x185c0098009007a)) (q (w 0x10c0228005006a 0x202c6a68b948027 0xd600280670772 0x4c096804390fe) (w 0xd60098034809f 0xe6c048809d1015 0x3fa035c0b50706 0x22c00080d91cd2))) (q (q (w 0x8e05080b50046 0x351401187eb0131 0x24050806b00a2 0x13c01a887f0176) (w 0x3ac05140138026 0x2acc5768e27001e 0x374c6cf839b18c2 0x20c0338056801f)) (q (w 0x11400285d10212 0x1c5a011c0290d82 0x31943c780cd019e 0x1fec6cf87630eba) (w 0x3c0118067100e 0x140048dd3046e 0x11430e86c1177a 0x3a011c0330052)))))) (q (q (q (q (q (w 0xfc3fc400f8342 0x2ef4019800f0046 0x4c01480450d82 0x212011c043001f) (w 0x22a014c03b0126 0x62c1fd843d00d2 0x2ec08780c300fe 0xec439187ed18fe)) (q (w 0x19c405839b172a 0x2400984d50a66 0x17a4011800f000a 0x1d1c0594005800a) (w 0x12dc038400f8e36 0x5dc27087e70296 0x1bc3aa801113c2 0x4f4565802b1006))) (q (q (w 0xe45ef8bf514de 0x22fc08e88c5035e 0x4e002803b0256 0x231400980151161) (w 0x230c43b80050076 0x2632009c03b000e 0x2da011c005145e 0x2ae43f14033800a)) (q (w 0x15401980890eb2 0x1402f88af13c2 0x17440d78b3b06d2 0xe40a38acb0c2e) (w 0x4c0438007035e 0x76002801d000a 0x21ba019c0e701f9 0x42818741015a)))) (q (q (q (w 0xcc49080b50116 0x14a408284e50986 0x1446b88ad0172 0xec00e85f70baa) (w 0x29c0188742803b 0x2c3c45b40318ab6 0x2cec25b80310b6e 0x185c2e88acb06d2)) (q (w 0x29c35540318362 0xc403d872b0e4e 0x4417d84e119aa 0x2fd41b4813d0056) (w 0x4742e881af1676 0xba018c617041a 0xac67c800f0f06 0x2b2c08f8369027a))) (q (q (w 0x2243f280531572 0x3445d88b513c2 0x554018809d023a 0x360028617000e) (w 0x2032007c0390061 0xea2017c005002a 0x2bb41ef8acb048a 0xe6c0d08a2717ce)) (q (w 0x2002018c6170ba2 0x340078031005e 0x36003811d041a 0x1d5c3e4820f0045) (w 0x12dc5ef84510f22 0x21ec00380890fba 0x3842e88b3b035e 0xe43fc81af06d2))))) (q (q (q (q (w 0x1fe44f08617000e 0x3444080070072 0x5443a400f800a 0x4c0068881001e) (w 0x32f2006c005003a 0x12dc3a1400f8afa 0x8e1db81af0732 0x1c2017c57d1aad)) (q (w 0xbc1db802301e2 0x432011c11d0e5e 0x6cc09880970242 0x278401187ed16a2) (w 0x22e40d78bdf1596 0x233c00980070202 0x74006887f11ae 0x34540304023800a))) (q (q (w 0xbe57f85610736 0x2e541db85610736 0x22e2018c00f17be 0x202c6a68031002a) (w 0x233c00980070046 0x74006887f11ae 0x38c515400d800a 0xf2c02440138002)) (q (w 0x4a00ec12d0176 0x64402c40138116 0x3d404e808b101a 0x4b405d8003010a) (w 0x4a011c005016a 0x281c06d4013816a 0x6441a683490226 0x8c00e80f90026)))) (q (q (q (w 0x17dc2ea80b50142 0x34004812d0176 0x6e4062400d8076 0xd2402e819d0266) (w 0x3e40098191069a 0x4b405d80b50142 0x37345a44013803a 0x22bc00688cd020a)) (q (w 0x6ec008401d800a 0xac0378755013e 0x22ec0d78bf5027a 0x203404e8067024e) (w 0x1408e80b50006 0xc655c875c8047 0xac07b8755004d 0x2f9c565813d14de))) (q (q (w 0x47446980230342 0x1c440801d000a 0x39c085401d800a 0xda011cb1f16f2) (w 0x8c0c6817b01a6 0x37c04e80ad09d2 0x27c0608b36804f 0x100471881270096)) (q (w 0x9c03e80010252 0xec04e80b501be 0x7c0c780228003 0x11c06f81a509d2) (w 0x27840008005016a 0xe400281470003 0x7e002800d00e6 0x1c00f815b0231)))))))) (q (q (q (q (q (q (w 0x140068073003a 0x40c01887e8803f 0x29bc01580890eaa 0x27840d7813d1596) (w 0x4744638805005a 0x5642bb815e8047 0x8e0038023023a 0xcec344804113e1)) (q (w 0xac07b8755194a 0x6845f3813d14de 0x8e003811d0046 0xf7443a83b1002d) (w 0x1fe454a81a10072 0x3401188790002 0x5e00e801f000e 0x2d9400c809f0c79))) (q (q (w 0x27fc07288e70246 0x2e542db83b10aee 0x6bc000880b0ac2 0x235c00688cb0c9a) (w 0x232a000c005002e 0x22e446b800d02b6 0x600280170002 0x142ea80131199)) (q (w 0x4006803d0076 0x2b40144001804a 0x6cc0468ae300fe 0x1d2006c10709b2) (w 0xacc4ba4013876e 0xd941c18775012a 0x416e89e71c8a 0x1fc0464017800a)))) (q (q (q (w 0x1a7c014401d89b2 0x2740318189037e 0x7e0008533016a 0x29bc0108b8d0eb9) (w 0x3cc08e81af1596 0x234c010c03b0002 0x136406a4023800a 0x34c3f780ab05ca)) (q (w 0x96c04e8095002e 0xe40d78b8d101a 0x227c46980b50c3a 0x1444080bb118a) (w 0x2842012c03b0002 0x220401288d7024a 0x1400180b50046 0x227c4698e368007))) (q (q (w 0x7c40680050002 0x22bc440811d0d5e 0x235a00fc0050172 0xc45d801f0dae) (w 0x26c0a8401f800a 0x1fc00c81811b1a 0x156408784bd0b8a 0x6dc1b1838f1c9a)) (q (w 0xabc3f782d30eea 0x20345ca8723144e 0x234c0048b8d00ce 0x1419984d50a66) (w 0xc45d801f0002 0x33540104003800a 0xac00882fb09c2 0x4740d78bf51b3e))))) (q (q (q (q (w 0x7e01d800101e6 0x3b2010c155000e 0x272432e82dd1982 0x343ee40238002) (w 0x6fc0d78d9f0046 0x27401088770c3a 0x1abc00380b502aa 0x8601d800101e6)) (q (w 0x7e0038039003d 0x11a424785790035 0x18740d18541197a 0x7c43d88770ff2) (w 0xc00380f30042 0x200dc03b0002 0x343f2401f9a92 0x47435781bf003e))) (q (q (w 0x443a80651146 0x2f9a006c0b5013a 0x47405f8cbb1bce 0x228c00688010002) (w 0x1c00d8875116a 0x2006c00300ca 0x1bc046401b80b6 0x4746ed813d0fda)) (q (w 0x6bc4f08b650002 0x15f401740218386 0x1584009839b0b6e 0x6bc5ef80211016) (w 0x70c46188cf000e 0x21fc01d80030036 0x1e00680030386 0x1c009c9a91171)))) (q (q (q (w 0x1e00180b5001a 0x1c7428782ad0ec1 0x29c03b85b7166a 0x31c0268519027e) (w 0x2e346cf861b1c8e 0x40798117035e 0x132c57c400d8076 0x57408680e707f6)) (q (w 0xf3405d8d6d01ca 0x8c00e87e88037 0x7fc006801b1672 0x2ec089825b17ee) (w 0x55407981af1b3e 0x6e01d80010006 0x29c010c4690b75 0x1a2c36287630e86))) (q (q (w 0x33545c685d106d2 0x82012c0010c3a 0x18740128cd10abe 0x1b2010c00119aa) (w 0x52c01087e7020e 0x4427080dd1772 0x2f7c09c865d0056 0x6bc6cf80030036)) (q (w 0x401d815501e6 0x26dc1c087de8037 0x44c00b8019079a 0x187412a895b171a) (w 0x224c44586e70a2a 0x27400d83e907d6 0xccc00180b502aa 0x40d780f30176)))))) (q (q (w 0x103428d40178076 0xfec12c843f0222 0x1bc4ff801908ce 0x19347178d410f4e) (w 0x1344028519027e 0x45c51681ff001a 0xf3405d83330226 0x8c3e984d90006)) (q (w 0x6bc6cf88030c3a 0x40798039002e 0x82006c03b000a 0x138406e8bb90296) (w 0x4e4057802b0022 0x367c01c8803001a 0x1c00b80f3035e 0x6c0010076))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,254),(2,127),(3,1835190),(4,1499169),(5,8264965570281188622377),(6,123153423278146),(7,53332153065501),(9,1148552060431433824),(10,2089185),(11,100615851024481),(14,140198269829265),(15,180241),(29,229),(90,245),(93,1499315),(118,2435096331165020241924),(121,125350835830825),(140,1008875593884500054),(141,14765670533),(225,2089209),(301,12282208403),(445,311992928758686608703602655273),(455,6174498845),(814,53329065590801),(913,2751701009),(925,468429889805295621),(954,38085074311363111413989420),(970,14610298737421724516418),(1136,544992186539229222),(1163,119989097627480888594112530),(1252,53329065574417),(1299,393245),(1369,22542136090629),(1407,55531511849020),(1435,1148547662855405744),(1457,855784546460942375),(1478,3020234784),(1482,4161011741),(1519,53332421566496),(1531,1148518522240155798),(1593,884795),(1695,1008906931979452512),(1724,262474421489161483201370275844),(1739,2751627281),(1743,47831507533831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727957 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xe3c513837b1729 0x224c3fd8b8d0ac2 0xccc0d78017001a 0x360008005000e) (w 0xb7400f873b01d9 0x96c00e87e51b2e 0x367c443800302aa 0x1c00488b10016)) (q (w 0x14000800d0232 0x2d8c470400b8076 0x138408d8d791a7e 0x22cc2e8868b09ba) (w 0x15742b18631166e 0xdac1c78c730ab2 0x1f9426c87750d8a 0x1c8c1d882d305aa))) (q (q (w 0x20045ca8ab3144e 0x4640048b8d0016 0xc00688b1116a 0x1400380bb0666) (w 0x8fa002c03b0002 0x3b45fb81d903fe 0x367c32e89c90226 0x55444d88c30176)) (q (w 0x96c00e87ed00f2 0xb7401d80010386 0x6bc12d801d0fda 0x400181c301e6) (w 0x2bfc3ca40098076 0xe6c5ef8561001e 0x233c08b800b922e 0x70c07988c31136)))) (q (q (w 0x3601d8001035e 0x3409c80f70015 0x3cc461889b119e 0xec00081c3035e) (w 0xc0e180091016 0x140098007000a 0xa000c003016a 0x1002a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h106 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,Z941,(R u106 (R u100 Z1753 100) 106),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u100 Z177 100),Z4064,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨(R Z484 u42 42),(R u121 Z1265 121),(R u106 Z2165 106),(R Z3260 u123 123)⟩,⟨(R u79 Z759 79),Z1496,Z2390,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R (R u121 Z2945 121) u123 123)⟩,⟨Z532,Z1325,(R Z2220 u123 123),Z3327⟩,⟨(R u32 (R u12 Z789 12) 32),(R u62 Z1519 62),(R u79 Z2424 79),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1868 100) u116 116),Z2806⟩,⟨⟨(R Z377 u136 136),Z4143,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1157 85),(R u100 Z2044 100),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z618,Z1372,(R u37 Z2284 37),Z3425⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1579 u15 15),Z2477,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),(R u101 Z1898 101),Z2858⟩,⟨(R Z429 u137 137),Z1214,(R u57 Z2080 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z701,(R (R Z1446 u76 76) u96 96),(R u62 Z2345 62),Z3524⟩,⟨Z906,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3956,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,Z1757,Z2632⟩,⟨⟨(R u100 Z186 100),Z4086,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1077 21),Z1957,(R u57 Z2928 57)⟩,⟨Z502,(R u121 Z1277 121),(R u106 Z2169 106),Z3296⟩,⟨(R u79 Z767 79),(R u62 (R u32 Z1504 32) 62),(R Z2408 u15 15),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,Z984,Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1128,(R u101 Z1996 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z554,Z1336,(R u106 (R u100 Z2251 100) 106),Z3357⟩,⟨(R u32 Z793 32),(R (R Z1548 u96 96) u126 126),(R u79 Z2428 79),Z3697⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u37 Z1878 37),(R Z2829 u56 56)⟩,⟨⟨Z395,Z4149,Z395,Z395⟩,(R u85 Z1167 85),(R u100 Z2048 100),(R u57 Z3118 57)⟩,⟨(R u79 Z648 79),(R Z1389 u123 123),(R u101 Z2304 101),Z3489⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1596 79),Z2485,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u120 Z2894 120)⟩,⟨(R u65 Z441 65),(R u120 Z1221 120),(R u121 (R u106 Z2100 106) 121),Z3226⟩,⟨Z707,(R u21 Z1456 21),Z2359,Z3553⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),Z2577,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,Z1785,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨(R Z506 u76 76),Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 Z771 79),(R u32 Z1511 32),Z2413,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4004,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u100 Z1851 100),Z2753⟩,⟨⟨(R u79 Z344 79),Z4133,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1133 21),Z2009,Z3091⟩,⟨Z558,Z1340,(R u100 Z2257 100),Z3380⟩,⟨(R u32 Z797 32),Z1553,Z2439,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120)⟩,⟨⟨Z402,Z4157,Z402,Z402⟩,Z1180,Z2052,(R Z3155 u126 126)⟩,⟨(R u79 Z657 79),(R Z1393 u123 123),(R u101 Z2317 101),Z3501⟩,⟨Z894,(R Z1601 u96 96),(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4052,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R u120 Z2905 120)⟩,⟨(R u65 Z450 65),Z1235,(R u106 Z2144 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z719,(R u85 Z1475 85),Z2370,Z3560⟩,⟨Z926,(R u101 (R u65 Z1698 65) 101),(R Z2590 u116 116),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u100 Z1797 100),Z2651⟩,⟨⟨Z288,Z4094,Z288,Z288⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨(R u12 Z520 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,Z3322⟩,⟨(R u79 Z775 79),(R u62 (R u32 Z1515 32) 62),(R u79 Z2417 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,(R u100 Z1862 100),(R u120 Z2791 120)⟩,⟨⟨Z365,Z4138,Z365,Z365⟩,(R u21 Z1143 21),(R (R Z2032 u36 36) u56 56),(R Z3101 u123 123)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2266 100),Z3415⟩,⟨Z818,(R u32 Z1560 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1029,(R u101 Z1892 101),Z2849⟩,⟨Z406,(R u32 Z1193 32),(R u120 (R u100 Z2056 100) 120),(R u62 Z3178 62)⟩,⟨(R Z694 u142 142),Z1435,Z2329,Z3517⟩,⟨Z899,(R u32 Z1620 32),Z2548,Z3900⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4058,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨(R u12 Z462 12),(R u57 Z1248 57),(R u106 Z2156 106),Z3245⟩,⟨Z723,(R u85 Z1487 85),Z2383,Z3613⟩,⟨Z932,(R (R Z1734 u36 36) u42 42),Z2604,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u100 Z1754 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z179,Z4083,Z179,Z179⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z491,(R u121 Z1268 121),(R u106 Z2166 106),(R Z3262 u123 123)⟩,⟨(R u79 Z761 79),Z1500,Z2394,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1808,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1987 101),(R u121 Z2974 121)⟩,⟨(R Z538 u15 15),Z1327,(R Z2221 u123 123),Z3328⟩,⟨(R u12 Z790 12),(R u62 Z1520 62),Z2425,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1013 u28 28) u148 148),(R (R u100 Z1869 100) u116 116),Z2823⟩,⟨⟨Z385,Z4145,Z385,Z385⟩,(R u85 Z1158 85),(R u120 Z2045 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z644 u5 5) u15 15),Z1373,(R u37 Z2285 37),Z3428⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1591 79),Z2482,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u116 116),(R u101 Z1901 101),(R u120 Z2887 120)⟩,⟨(R u65 Z434 65),(R u120 Z1215 120),(R Z2086 u42 42),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z702,Z1447,(R u62 Z2349 62),Z3525⟩,⟨Z908,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3958,(R u1 Z10 1),(R u1 Z10 1)⟩,Z954,(R u106 Z1758 106),Z2636⟩,⟨⟨(R Z188 u76 76),Z4087,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1078 21),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u106 Z503 106),(R u121 Z1280 121),Z2170,(R u120 Z3298 120)⟩,⟨(R u79 Z768 79),Z1506,Z2409,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z334 79),Z4128,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1129,(R u101 Z1997 101),(R u121 Z2981 121)⟩,⟨(R u79 Z555 79),Z1337,(R u106 Z2252 106),Z3359⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R Z1549 u96 96) u126 126),Z2429,Z3703⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,Z1017,(R u37 Z1879 37),(R Z2830 u56 56)⟩,⟨⟨Z396,Z4151,Z396,Z396⟩,(R u85 Z1168 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3143 121)⟩,⟨Z651,(R Z1390 u123 123),(R u101 Z2310 101),Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),Z1597,Z2486,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1049 21),(R u37 Z1907 37),(R u120 Z2899 120)⟩,⟨(R u65 Z443 65),(R u120 Z1224 120),(R u121 Z2102 121),Z3231⟩,⟨Z714,(R u21 Z1458 21),(R u106 Z2362 106),Z3555⟩,⟨Z923,(R u37 (R u1 Z1677 1) 37),Z2586,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,(R Z1787 u36 36),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z272 u5 5),Z4091,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨Z512,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u79 Z772 79),(R u32 Z1512 32),Z2414,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u100 Z1853 100),(R u62 Z2770 62)⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1140 21),Z2011,Z3097⟩,⟨(R Z562 u76 76),Z1341,(R u106 (R u100 Z2260 100) 106),Z3388⟩,⟨(R u79 Z805 79),(R u32 Z1554 32),Z2444,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R u101 Z1889 101),(R u120 Z2840 120)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1182,(R u120 Z2053 120),(R u62 Z3166 62)⟩,⟨(R Z669 u69 69),Z1422,(R u101 Z2320 101),Z3503⟩,⟨Z896,(R u32 Z1608 32),(R u121 Z2516 121),Z3896⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z455,(R u57 Z1239 57),(R u106 Z2147 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z720,(R u85 Z1478 85),(R u106 Z2373 106),Z3608⟩,⟨Z927,(R u101 (R u65 Z1703 65) 101),(R Z2591 u116 116),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u100 Z1798 100),Z2656⟩,⟨⟨Z289,Z4097,Z289,Z289⟩,(R u85 Z1106 85),(R u37 Z1974 37),(R u121 Z2942 121)⟩,⟨(R u12 Z521 12),Z1316,Z2214,Z3323⟩,⟨(R u79 Z776 79),(R u62 (R u32 Z1516 32) 62),(R u79 Z2418 79),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R (R u100 Z1865 100) u116 116),(R u120 Z2792 120)⟩,⟨⟨Z369,Z4140,Z369,Z369⟩,(R u21 Z1144 21),(R (R Z2034 u36 36) u56 56),(R (R Z3102 u116 116) u123 123)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,Z3417⟩,⟨(R (R Z829 u76 76) u96 96),(R u32 Z1562 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u101 Z1894 101),Z2850⟩,⟨(R u1 Z408 1),(R u32 Z1196 32),(R u120 Z2057 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z695 u142 142),(R (R Z1441 u76 76) u96 96),(R u62 Z2332 62),Z3519⟩,⟨Z901,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2553,Z3901⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4059,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u12 Z470 12),(R u57 Z1251 57),(R u106 Z2161 106),Z3246⟩,⟨(R u79 Z751 79),(R u85 Z1488 85),Z2385,Z3632⟩,⟨Z933,(R u106 (R u100 Z1749 100) 106),Z2610,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3954,(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,(R u106 Z1755 106),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u100 Z180 100),Z4084,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R u106 Z492 106),(R u121 Z1271 121),(R u106 Z2167 106),(R Z3263 u123 123)⟩,⟨(R u79 Z762 79),(R u32 Z1501 32),Z2399,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,Z1809,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1988 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R u79 Z550 79),Z1328,(R Z2222 u123 123),Z3351⟩,⟨(R u32 Z791 32),Z1532,(R u79 Z2426 79),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1014 u28 28) u148 148),(R (R u100 Z1870 100) u116 116),Z2824⟩,⟨⟨Z391,Z4147,Z391,Z391⟩,(R u85 Z1159 85),Z2046,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z645 79),Z1375,(R u37 Z2290 37),Z3447⟩,⟨(R u21 (R u1 Z849 1) 21),Z1592,Z2483,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u116 116),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨(R u65 Z437 65),(R u120 Z1218 120),(R u121 (R u106 Z2093 106) 121),Z3211⟩,⟨Z705,(R u21 Z1449 21),(R Z2351 u42 42),Z3545⟩,⟨Z920,Z1659,(R (R Z2567 u58 58) u178 178),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3960,(R u1 Z11 1),(R u1 Z11 1)⟩,Z956,Z1765,Z2639⟩,⟨⟨Z258,Z4088,Z258,Z258⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨(R u106 Z504 106),Z1282,Z2181,(R u120 Z3307 120)⟩,⟨(R u79 Z769 79),(R u62 Z1507 62),Z2411,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,Z986,(R u100 Z1846 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R u79 Z556 79),Z1338,(R u100 Z2254 100),Z3372⟩,⟨(R u12 Z795 12),(R (R Z1550 u96 96) u126 126),Z2435,Z3742⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1018,(R u37 Z1880 37),(R u120 Z2837 120)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u85 Z1170 85),(R u100 Z2050 100),(R u121 Z3144 121)⟩,⟨Z654,(R Z1391 u123 123),(R u101 Z2311 101),Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1598 79),Z2487,Z3854⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u120 Z2900 120)⟩,⟨(R u65 Z446 65),(R u120 Z1227 120),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z715,(R u21 Z1461 21),(R u106 Z2366 106),Z3557⟩,⟨Z924,(R u37 (R u1 Z1678 1) 37),(R Z2588 u116 116),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,(R Z1788 u36 36),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨(R u12 Z515 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u79 Z773 79),(R u62 (R u32 Z1513 32) 62),(R u79 Z2415 79),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u100 Z1855 100),(R u62 Z2771 62)⟩,⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),Z2020,(R (R Z3099 u116 116) u123 123)⟩,⟨(R u12 Z566 12),Z1358,(R u106 Z2261 106),Z3390⟩,⟨(R u79 Z807 79),(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,(R u101 Z1890 101),(R u120 Z2841 120)⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R u32 Z1187 32),(R u120 (R u100 Z2054 100) 120),(R u62 Z3167 62)⟩,⟨Z671,Z1424,(R u101 Z2322 101),Z3505⟩,⟨Z897,(R u32 Z1609 32),Z2537,Z3898⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4056,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨Z459,(R u57 Z1242 57),(R u106 Z2148 106),Z3239⟩,⟨Z721,(R u85 Z1481 85),(R Z2379 u126 126),Z3610⟩,⟨Z929,(R u101 (R u65 Z1704 65) 101),(R Z2593 u116 116),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u100 Z1799 100),Z2662⟩,⟨⟨Z291,Z4098,Z291,Z291⟩,(R u85 Z1107 85),(R Z1983 u167 167),(R u121 Z2943 121)⟩,⟨(R u12 Z522 12),Z1317,(R Z2217 u123 123),Z3325⟩,⟨Z777,Z1517,Z2420,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1008,(R u100 Z1866 100),(R u120 Z2795 120)⟩,⟨⟨Z372,Z4141,Z372,Z372⟩,(R Z1154 u151 151),(R u100 Z2042 100),(R (R Z3103 u116 116) u123 123)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3418⟩,⟨Z830,Z1566,Z2467,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u101 Z1895 101),Z2851⟩,⟨(R u1 Z414 1),(R u32 Z1199 32),Z2064,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z697 u142 142),(R (R Z1443 u76 76) u96 96),(R u62 Z2339 62),Z3521⟩,⟨Z903,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z173,Z4060,Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u12 Z471 12),(R u57 Z1254 57),(R u106 Z2163 106),(R Z3258 u123 123)⟩,⟨(R u79 Z754 79),(R u85 Z1490 85),Z2387,Z3633⟩,⟨Z934,(R u100 Z1750 100),Z2613,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3955,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,(R u106 Z1756 106),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u100 Z183 100),Z4085,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R u106 Z495 106),(R u121 Z1274 121),(R u106 Z2168 106),(R u120 Z3295 120)⟩,⟨(R u79 Z763 79),(R u32 Z1503 32),(R Z2406 u15 15),Z3642⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z983,Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4126,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨(R u79 Z551 79),Z1335,(R u106 Z2250 106),Z3353⟩,⟨Z792,Z1543,(R u79 Z2427 79),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1874 37),Z2826⟩,⟨⟨Z392,Z4148,Z392,Z392⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R u57 Z3117 57)⟩,⟨(R u79 Z647 79),Z1384,(R u37 Z2291 37),Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1595 79),Z2484,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u116 116),Z1905,(R u120 Z2893 120)⟩,⟨(R u65 Z440 65),Z1220,(R u121 (R u106 Z2096 106) 121),Z3225⟩,⟨Z706,(R u21 Z1452 21),(R u106 Z2356 106),Z3546⟩,⟨Z921,(R u37 (R u1 Z1666 1) 37),Z2574,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3981,(R u1 Z16 1),(R u1 Z16 1)⟩,Z957,Z1782,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z262,Z4089,Z262,Z262⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨(R u106 Z505 106),Z1288,Z2188,(R (R Z3313 u96 96) u126 126)⟩,⟨(R u79 Z770 79),(R u62 Z1510 62),(R u79 Z2412 79),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z3052⟩,⟨(R u79 Z557 79),Z1339,Z2255,Z3375⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R Z1552 u96 96) u126 126),Z2437,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u37 Z1882 37),(R u120 Z2838 120)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,(R u85 Z1171 85),(R u120 Z2051 120),(R u121 Z3150 121)⟩,⟨(R u79 Z656 79),(R Z1392 u123 123),(R u101 Z2316 101),Z3500⟩,⟨Z883,(R u79 Z1599 79),Z2488,Z3866⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u21 Z1052 21),(R u37 Z1909 37),(R u120 Z2901 120)⟩,⟨(R u65 Z449 65),(R Z1229 u96 96),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z718,(R u21 Z1462 21),(R u106 Z2368 106),Z3559⟩,⟨Z925,(R u101 (R u65 Z1692 65) 101),(R Z2589 u116 116),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u100 Z1796 100),Z2649⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,(R u85 Z1104 85),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨(R u12 Z516 12),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u79 Z774 79),(R u32 Z1514 32),Z2416,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R u100 Z1857 100),(R Z2776 u56 56)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u21 Z1142 21),Z2026,(R (R Z3100 u116 116) u123 123)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 (R u100 Z2263 100) 106),Z3412⟩,⟨(R u79 Z812 79),(R u32 Z1558 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u101 Z1891 101),(R u120 Z2842 120)⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R u32 Z1190 32),(R u100 Z2055 100),(R u62 Z3168 62)⟩,⟨(R Z692 u142 142),Z1429,Z2325,Z3506⟩,⟨Z898,(R u32 Z1614 32),Z2541,Z3899⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u12 Z460 12),(R u57 Z1245 57),(R u106 Z2152 106),Z3241⟩,⟨Z722,(R u85 Z1482 85),Z2382,Z3611⟩,⟨Z930,Z1712,Z2594,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u100 Z1800 100),Z2700⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨Z528,Z1322,(R Z2219 u123 123),Z3326⟩,⟨(R u12 Z788 12),(R u62 Z1518 62),(R u79 Z2421 79),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1010 u28 28) u148 148),(R (R u100 Z1867 100) u116 116),(R Z2804 u126 126)⟩,⟨⟨(R Z375 u136 136),Z4142,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),Z3105⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1369,(R u37 Z2281 37),Z3420⟩,⟨(R u21 (R u1 Z836 1) 21),Z1571,Z2475,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u116 116),(R u101 Z1896 101),Z2852⟩,⟨(R u1 Z415 1),(R Z1205 u56 56),(R u57 Z2076 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z698,(R (R Z1445 u76 76) u96 96),(R u62 Z2343 62),Z3522⟩,⟨Z904,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4062,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨(R u12 Z473 12),Z1256,(R u106 Z2164 106),(R Z3259 u123 123)⟩,⟨(R u79 Z757 79),(R u85 Z1493 85),Z2388,Z3635⟩,⟨Z936,(R u106 (R u100 Z1752 100) 106),(R (R Z2615 u59 59) u179 179),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

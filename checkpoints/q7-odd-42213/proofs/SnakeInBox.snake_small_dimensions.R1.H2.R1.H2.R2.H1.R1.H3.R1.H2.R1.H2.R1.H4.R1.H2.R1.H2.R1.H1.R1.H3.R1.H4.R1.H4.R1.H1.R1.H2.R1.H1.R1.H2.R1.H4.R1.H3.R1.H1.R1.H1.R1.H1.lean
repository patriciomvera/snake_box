import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309947) (lf 57349) (lf 57349)) (lf 11342766215) (lf 47834058006599) (lf 1062975421309026468)) (node (node (lf 110512261111943) (lf 116560312827956) (lf 110512261111943) (lf 110512261111943)) (lf 3154436111) (lf 1794243) (lf 69826438291535)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 103366241173668) (lf 6107603027) (lf 16577781975)) (node (lf 4228079639) (lf 11732696719620923932718) (lf 53332555767837) (lf 3227943))) (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (lf 468400752277372936) (lf 118210990497927) (lf 8781695141208057757862)) (node (node (lf 95118293049477) (lf 12885778496) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 1062963875027648652) (lf 16040960177)) (node (lf 10805747849) (lf 8254906427) (lf 118761551708356) (lf 16980590828)) (node (lf 53330676293649) (lf 35738289143840) (lf 6376087639) (lf 3277117))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 468418346611163204) (lf 128108608659625)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 13893165199) (lf 1007667)) (node (lf 120409073885339) (lf 35738221912093) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 811043) (lf 680003) (lf 1843297) (lf 3244363))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 8560262138234951729288) (lf 2056427)) (node (node (lf 3025491222364862709779) (lf 125358553464916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550840499) (lf 15101206735) (lf 958565)) (node (lf 3394471143134332092428) (lf 103915996946589) (lf 1794139) (lf 3244303)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 15504023779) (lf 3309923)))) (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 15503581351) (lf 47833655336967) (lf 61029808365639)) (node (node (lf 11342585993) (lf 126455917625396) (lf 11342585993) (lf 11342585993)) (lf 4058562945784431820814) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 12147990677) (lf 15301697636) (lf 12147990677) (lf 12147990677)) (lf 103366241058964) (lf 14430150867) (lf 8523833435)) (node (lf 423355958903881742) (lf 17114341567) (lf 12839352759550854397980) (lf 3195179))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 127007486173319) (lf 1908841)) (node (node (lf 1140973575) (lf 13422362691) (lf 1140973575) (lf 1140973575)) (lf 35737416605737) (lf 7449747535) (lf 1071986469257216176)) (node (lf 10738630792) (lf 12819341499) (lf 118761551593620) (lf 16980476092)) (node (lf 15100813469) (lf 106115691421873) (lf 8523604055) (lf 3178821))) (node (node (node (lf 1006706695) (lf 1597475) (lf 1006706695) (lf 1006706695)) (lf 1532079) (lf 114912455614661) (lf 15638241481)) (node (node (lf 2951695242168969052168) (lf 17046683715) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12953460909) (lf 1712209) (lf 4501537042519412064306)) (node (lf 119859250946194) (lf 106115557187765) (lf 1108007568553951430) (lf 3195139)) (node (lf 29139809902597) (lf 1728707) (lf 53332622934048) (lf 3178833))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 745549) (lf 16980484325)) (node (node (lf 945853788618653843) (lf 16913170516) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550824083) (lf 14027432137) (lf 7852564533)) (node (lf 846764701413228692) (lf 7084401006900703232156) (lf 6241869851) (lf 3227925)) (node (lf 125906229436549) (lf 125908377215173) (lf 55531981545509) (lf 3244397)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 56630687883271) (lf 4353927054535982596134)) (node (node (lf 7379454313395251101828) (lf 12885450816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 5167947789) (lf 17114718415)) (node (node (lf 14295670933) (lf 15435915366) (lf 14295670933) (lf 14295670933)) (lf 16510238886) (lf 14430134419) (lf 17114833147)) (node (lf 4362346525) (lf 1144019871287689390) (lf 6510338139) (lf 3244337))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 113259362508934) (lf 14362001475) (lf 113259362508934) (lf 113259362508934)) (lf 11215841098488869093392) (lf 5302181903) (lf 958563)) (node (lf 14496825480) (lf 16845889723) (lf 423386199232135190) (lf 572024230804963390)) (node (lf 12953329809) (lf 869299194305052832) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 128107668906183) (lf 1049465172316979368)) (node (node (lf 7674638247921714299016) (lf 123158724870216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 44535388905489) (lf 2023603)) (node (lf 51131384569883) (lf 139100906021045) (lf 123709622509769) (lf 3293443)) (node (lf 55528894275589) (lf 55530505183301) (lf 1013431976446263456) (lf 3178845))) (node (node (node (lf 9740061023700435124228) (lf 126455112319016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218125) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 14027432081) (lf 974951)) (node (lf 2214813719) (lf 1564735) (lf 14967070931) (lf 3293467)) (node (lf 1368103) (lf 117111747289221) (lf 4280113054993776934948) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 15906513101) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 2064619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094124083) (lf 522468140014780436) (lf 17114816699)) (node (lf 6510092321) (lf 35738356162593) (lf 69825498701903) (lf 3309875))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 26939175854089) (lf 15301640259) (lf 26939175854089) (lf 26939175854089)) (lf 11879702697) (lf 16040730831) (lf 974931)) (node (lf 6107144219) (lf 35738222026781) (lf 122610110882003) (lf 140203773386943)) (node (lf 1008911880453062800) (lf 106115489988768) (lf 140202699579599) (lf 3293511))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 119310502109321) (lf 1007723)) (node (node (lf 1204243) (lf 16913072200) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 12396644407632502292496) (lf 1859795)) (node (lf 51129237020685) (lf 139101174472885) (lf 15101272277) (lf 3211529)) (node (lf 99517413531813) (lf 55531042086981) (lf 123709555343520) (lf 3293533))) (node (node (node (lf 92918464454791) (lf 105565196386356) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 1925325) (lf 130307497500845)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 522450545680990228) (lf 15101206673) (lf 7986798679)) (node (lf 4228128791) (lf 69823350956079) (lf 53332555817045) (lf 3309861)) (node (lf 10847144907794593103878) (lf 8412634141899923931268) (lf 130307497435301) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3342715) (lf 155653) (lf 155653)) (lf 15503532199) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 9731907717) (lf 117659824472116) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 14295408787) (lf 16913268832) (lf 14295408787) (lf 14295408787)) (lf 103366241173652) (lf 5704933395) (lf 2023655)) (node (lf 4228046863) (lf 12953575611) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 1409359877) (lf 10469269532) (lf 1409359877) (lf 1409359877)) (lf 468400752277356552) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 112710479093893) (lf 15772155968) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 1695823) (lf 15906709681)) (node (lf 14563942549) (lf 3959840795) (lf 118761551708308) (lf 139105000063164)) (node (lf 10625756967207516209168) (lf 292768064666468384) (lf 8523604059) (lf 3326269))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 468414498119122952) (lf 15638257865)) (node (node (lf 2951623176328392572936) (lf 1597547) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318390276241) (lf 16040845519) (lf 811091)) (node (lf 120409073868947) (lf 33538661785629) (lf 1108007568621101266) (lf 1148553160883421374)) (node (lf 1351717) (lf 811075) (lf 53332690051153) (lf 3260747))) (node (node (node (lf 11208351879) (lf 11274838056) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 123709085573265) (lf 958549)) (node (lf 103914386186381) (lf 139100905971885) (lf 6376104027) (lf 3293455)) (node (lf 125905424130181) (lf 117111747322053) (lf 1053968771944571074) (lf 3342691)))) (node (node (node (node (lf 286727) (lf 98965710602256) (lf 286727) (lf 286727)) (lf 127005338427527) (lf 56629748359175) (lf 56631493189671)) (node (node (lf 13490069641) (lf 12080472116) (lf 13490069641) (lf 13490069641)) (lf 11879702695) (lf 7315529805) (lf 17114718439)) (node (node (lf 14295474325) (lf 15772450916) (lf 14295474325) (lf 14295474325)) (lf 12752142502) (lf 14698586323) (lf 8523833403)) (node (lf 423372451980984334) (lf 140200686117039) (lf 1826911) (lf 3244331))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 127008023044231) (lf 7047274597)) (node (node (lf 3154255887) (lf 13423370312) (lf 3154255887) (lf 3154255887)) (lf 26941055115281) (lf 5436465167) (lf 130857723101360)) (node (lf 118757994430600) (lf 12685107379) (lf 1761367) (lf 2089087)) (node (lf 106113677893777) (lf 106115691421857) (lf 8523604047) (lf 3227973))) (node (node (node (lf 1543577607) (lf 13422362659) (lf 1543577607) (lf 1543577607)) (lf 128655344124076) (lf 119310502125765) (lf 15638241449)) (node (node (lf 2951695242168969035784) (lf 17047249022) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879686289) (lf 53331750412361) (lf 2056439)) (node (lf 1286173) (lf 106115557187741) (lf 123709622509781) (lf 3227907)) (node (lf 55528894308389) (lf 1859779) (lf 53332622835744) (lf 3211601))) (node (node (node (lf 40134925950983) (lf 117659019165736) (lf 40134925950983) (lf 40134925950983)) (lf 15906218149) (lf 876621) (lf 15906676941)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 114912724066449) (lf 7852433461)) (node (lf 846764701413228684) (lf 9298023808194401697964) (lf 6376087635) (lf 3227927)) (node (lf 810742502202318980) (lf 117111478853765) (lf 57731139018789) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 98530627489893313900199942) (lf 4353900032388126785574)) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 7315628109) (lf 17114718383)) (node (node (lf 117108525670533) (lf 16913317990) (lf 117108525670533) (lf 117108525670533)) (lf 16510337190) (lf 1744981) (lf 16980599003)) (node (lf 6509830173) (lf 1581121) (lf 53332690001999) (lf 3326257))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 8486466154191170060422) (lf 7047274537)) (node (node (lf 113261375783055) (lf 14362894422) (lf 113261375783055) (lf 113261375783055)) (lf 11215908654132681342992) (lf 7449862223) (lf 958547)) (node (lf 118757994430600) (lf 9224227824150620029082) (lf 531476438915366934) (lf 572024230268092478)) (node (lf 15100813457) (lf 106115624304816) (lf 140202833862871) (lf 3162439))) (node (node (node (lf 4764852231) (lf 15301640227) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 119310502125705) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 125357748158536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460881) (lf 53331750363153) (lf 2056419)) (node (lf 33537319477269) (lf 139100906021021) (lf 15101272279) (lf 3326211)) (node (lf 88253503491431971867082756) (lf 55531042054213) (lf 123709958062240) (lf 3195229))) (node (node (node (lf 9740205138888510980100) (lf 11275165736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488437388) (lf 1695949) (lf 15906480301)) (node (node (lf 29139004465157) (lf 14362173526) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 15101206729) (lf 974935)) (node (lf 4228128795) (lf 4362592315) (lf 16846151899) (lf 3326235)) (node (lf 56628003282983) (lf 125907840311429) (lf 4280131069392286416932) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 216195324652584968) (lf 127007486189767) (lf 127008828350631)) (node (node (lf 112709673787525) (lf 123158187999296) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 15906480325) (lf 131407143362735)) (node (node (lf 5838659603) (lf 17046683755) (lf 5838659603) (lf 5838659603)) (lf 4094124059) (lf 522464291522641940) (lf 16846119099)) (node (lf 35736342732817) (lf 35738221944865) (lf 6510338127) (lf 3178813))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 40136939708425) (lf 7047028777)) (node (node (lf 44533509398543) (lf 15302418532) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783057) (lf 14027448463) (lf 974899)) (node (lf 6107389979) (lf 33539064504349) (lf 122610110881991) (lf 1148555360443678942)) (node (lf 303139) (lf 1597507) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 2582715319200744800263) (lf 2064419) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315365933) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 123709085573321) (lf 1859763)) (node (lf 51131384569877) (lf 106115557073053) (lf 14564368585) (lf 3293449)) (node (lf 95119098552453) (lf 55531042021381) (lf 1859683) (lf 3342685))) (node (node (node (lf 110510650499207) (lf 12080144436) (lf 110510650499207) (lf 110510650499207)) (lf 3288719375) (lf 1695939) (lf 139104127393965)) (node (node (lf 10182836931262867980292) (lf 125359358771296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 522446697188851732) (lf 8265082710607389065360) (lf 17114783975)) (node (lf 6375612439) (lf 8523358271) (lf 53332555816989) (lf 3326245)) (node (lf 11745435815) (lf 8412670170696942895236) (lf 1062977070778040516) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 85771570872336) (lf 286725) (lf 286725)) (lf 127004935774343) (lf 43435608825863) (lf 1892455)) (node (node (lf 11342520453) (lf 123157382692916) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 1679437) (lf 69826438094895)) (node (node (lf 117110136283283) (lf 139653010145376) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 6107619411) (lf 2023639)) (node (lf 6375858199) (lf 140200686117051) (lf 51132995575837) (lf 3326247))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 918828891648401540) (lf 16913006656) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 5436465223) (lf 130857723298000)) (node (lf 14563844233) (lf 8254873627) (lf 972894631594852500) (lf 16980590780)) (node (lf 10805813393) (lf 35738289045536) (lf 69825364418639) (lf 3244351))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 468418346611163144) (lf 15638257833)) (node (node (lf 2951695233922430500872) (lf 2064451) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686313) (lf 14966972559) (lf 811059)) (node (lf 102265051635858) (lf 11658630518499585654812) (lf 1108004270019068102) (lf 3162371)) (node (lf 29140078370853) (lf 1614019) (lf 53332622934096) (lf 3293515))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 8560262142083443753096) (lf 1639370194860933196)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 1532083) (lf 14027448465) (lf 958517)) (node (lf 103914386137229) (lf 139100905971869) (lf 6241869907) (lf 3326223)) (node (lf 125906229502117) (lf 125907840344261) (lf 1876069) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 105562780467216) (lf 548871) (lf 548871)) (lf 15503515783) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 110512261177481) (lf 16912908340) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 6241755205) (lf 16040911055)) (node (node (lf 12147925125) (lf 16913301604) (lf 12147925125) (lf 12147925125)) (lf 135252682358950) (lf 14295916691) (lf 8255135803)) (node (lf 1318945) (lf 17114325179) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 8486466157489772093634) (lf 57731273498697)) (node (node (lf 3154239495) (lf 14227767363) (lf 3154239495) (lf 3154239495)) (lf 35737416605713) (lf 6375989319) (lf 130857454665904)) (node (lf 14496825492) (lf 12685107355) (lf 52232641372183) (lf 572024230805094494)) (node (lf 123705863938193) (lf 106115691323553) (lf 123710025195735) (lf 3260741))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 6493974569610265067656) (lf 116561655005256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 53331750412305) (lf 2023651)) (node (lf 33537051025429) (lf 139101174472891) (lf 119311441764553) (lf 3252619)) (node (lf 55528088969221) (lf 1613893) (lf 53332488618016) (lf 3293521))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 745551) (lf 15906676909)) (node (node (lf 29139004465171) (lf 123159664394326) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 15101206733) (lf 2023543)) (node (lf 846763051944411276) (lf 9298023808194401632412) (lf 8255135771) (lf 3244315)) (node (lf 1026915284316102788) (lf 125907571875973) (lf 4280131071041755430980) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 4353927054535982366758)) (node (node (lf 24740957921293) (lf 109964048269376) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 6241755149) (lf 16040714415)) (node (node (lf 117110136348821) (lf 139653412798566) (lf 117110136348821) (lf 117110136348821)) (lf 135252682358950) (lf 51132995510293) (lf 16980598971)) (node (lf 4362346513) (lf 35738356260913) (lf 69825498701911) (lf 3227955))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 113261375774854) (lf 15033172035) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 14027448519) (lf 958515)) (node (lf 1946378259) (lf 1548349) (lf 531472590289027094) (lf 572022031244836926)) (node (lf 15101075617) (lf 106115624304800) (lf 140202833862863) (lf 3211591))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 128106595147913) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 126457259802696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 12396644407632502292552) (lf 2056403)) (node (lf 51129505521685) (lf 106115557138605) (lf 14564384969) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 46734143692805) (lf 123709957996704) (lf 3244381))) (node (node (node (lf 9740205152082650513412) (lf 16912810024) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1433647) (lf 1679555) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 270245118056103956) (lf 123709085524113) (lf 8523800679)) (node (lf 6375612443) (lf 69823350956091) (lf 14967070875) (lf 3244321)) (node (lf 56627600613383) (lf 125908377182341) (lf 4280131071041755185188) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 468400752277372964) (lf 113812943986823) (lf 9076870068535266394310)) (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 5838659591) (lf 17047576702) (lf 5838659591) (lf 5838659591)) (lf 8254890043) (lf 522468140014665748) (lf 9372081034554964132026)) (node (lf 53328528777233) (lf 292768064666468384) (lf 8523620447) (lf 3195197))) (node (node (node (lf 13221601413) (lf 16912711708) (lf 13221601413) (lf 13221601413)) (lf 483363) (lf 57729796874311) (lf 15638257893)) (node (node (lf 18143082815497) (lf 15435874371) (lf 18143082815497) (lf 18143082815497)) (lf 12953460911) (lf 14966972615) (lf 1007715)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 122609976631495) (lf 1148555360443678910)) (node (lf 319523) (lf 565315) (lf 1144037465621479630) (lf 3162443))) (node (node (node (lf 9597689991) (lf 17046683683) (lf 9597689991) (lf 9597689991)) (lf 3984766962290204639244) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 11289668610479358230546) (lf 14027448521) (lf 1728691)) (node (lf 2213753419977885646860) (lf 139101174472877) (lf 15101272265) (lf 3326217)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 6913040483) (lf 3318163))) (node (node (node (lf 11342520455) (lf 13087703092) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 10182981046450943836164) (lf 126458870415456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 522450545680875540) (lf 1728595) (lf 17114783959)) (node (lf 6375612431) (lf 8523341883) (lf 51133398294557) (lf 3162407)) (node (lf 96218610196615) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 9663963152) (lf 548869) (lf 548869)) (lf 11745419399) (lf 56630687899719) (lf 61029942616135)) (node (node (lf 13490004101) (lf 125356405981236) (lf 13490004101) (lf 13490004101)) (lf 7449468943) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 846776247694688404) (lf 5839151123) (lf 2056315)) (node (lf 279240770828025870) (lf 12953575599) (lf 12839366271999406604316) (lf 3162411))) (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (lf 92919941079177) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 6376005711) (lf 130857723297968)) (node (lf 14563942537) (lf 4501284810151336230938) (lf 117112082825364) (lf 139105000063164)) (node (lf 12953329821) (lf 35738154827808) (lf 6376054863) (lf 3350935))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 468418346611146760) (lf 128108608430249)) (node (node (lf 2951695242168969052172) (lf 2064579) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751766673) (lf 16040714383) (lf 679987)) (node (lf 119859250954395) (lf 11658617006051033448476) (lf 1108007568621101254) (lf 3187075)) (node (lf 55528357437477) (lf 1630403) (lf 436900847076114464) (lf 3342667))) (node (node (node (lf 891803995215036551) (lf 109962437656616) (lf 891803995215036551) (lf 891803995215036551)) (lf 12684992677) (lf 647245) (lf 1639370194860736556)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 123709085556937) (lf 7852564565)) (node (lf 720662262378037388) (lf 139100905906333) (lf 8255152219) (lf 3178773)) (node (lf 125905692565637) (lf 112713432342661) (lf 59930162520101) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 9664225296) (lf 286739) (lf 286739)) (lf 1035923583082487942) (lf 47834057990151) (lf 4353927054535982596166)) (node (node (lf 13490266249) (lf 139650057355316) (lf 13490266249) (lf 13490266249)) (lf 11879702671) (lf 7315497029) (lf 16040911023)) (node (node (lf 14295408773) (lf 139653278580836) (lf 14295408773) (lf 14295408773)) (lf 16510337202) (lf 14698602707) (lf 13946306040904549089338)) (node (lf 2214830097) (lf 17114325167) (lf 69825498701915) (lf 3326251))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 7896134315035445444742) (lf 57731273498665)) (node (node (lf 9961593105863934074886) (lf 14228676692) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 7449731143) (lf 129757943038128)) (node (lf 14496727176) (lf 12819325083) (lf 531476438915366982) (lf 572024230805094462)) (node (lf 123708011454621) (lf 106115557105825) (lf 140202833862875) (lf 3293509))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 110514274869385) (lf 15638012073)) (node (node (lf 7674566190327676371080) (lf 117661166649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460905) (lf 53331750395977) (lf 2023635)) (node (lf 51129237069845) (lf 103916399665309) (lf 14564384981) (lf 3260675)) (node (lf 55528894341157) (lf 46734412161093) (lf 123709958062288) (lf 3342673))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 876635) (lf 16980484301)) (node (node (lf 46731190509587) (lf 125358687682646) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 123709085556881) (lf 1040503)) (node (lf 846764701413179532) (lf 9298010295745849426076) (lf 4501428942933745877018) (lf 3277083)) (node (lf 1026919682631049348) (lf 125908377247941) (lf 4280131071041755430948) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 117657408552976) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 98531217821735768159698950) (lf 131407277777063)) (node (node (lf 9887797121271134789636) (lf 116561118134336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 14027432133) (lf 140203773452495)) (node (node (lf 117110136283269) (lf 2064491) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 522468140014780484) (lf 17114816731)) (node (lf 6509830161) (lf 35738356260897) (lf 6510338135) (lf 3277107))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 368675) (lf 1646665) (lf 7047258153)) (node (node (lf 9346855575561) (lf 15033983072) (lf 9346855575561) (lf 9346855575561)) (lf 97318524493969) (lf 14966989007) (lf 1007735)) (node (lf 3959660571) (lf 35738222026805) (lf 531476438915268630) (lf 4686022498755334094910)) (node (lf 123708011454609) (lf 106115624206496) (lf 140202699612375) (lf 3227975))) (node (node (node (lf 4764917767) (lf 876579) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 114912455598217) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 13422649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 12396576851988690042896) (lf 2056371)) (node (lf 51131384602653) (lf 106115557138589) (lf 123709622493385) (lf 3178761)) (node (lf 88255274414894044026257412) (lf 55530236715013) (lf 1013431976446263456) (lf 3277149))) (node (node (node (lf 9731907719) (lf 139649252048936) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 1794253) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 16913186902) (lf 46732801187861) (lf 46732801187861)) (lf 522450545680990244) (lf 14027399313) (lf 8523800663)) (node (lf 2214780943) (lf 4362592303) (lf 1126021967331868826) (lf 3178789)) (node (lf 10846892702916925472774) (lf 7822338331541218279556) (lf 128108474179749) (lf 3342703)))) (node (node (node (node (lf 106662426886276) (lf 16912613392) (lf 106662426886276) (lf 106662426886276)) (lf 468396903785332744) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 15906480269) (lf 16040960209)) (node (node (lf 1252047976952643590) (lf 17047715966) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4228341811) (lf 117112149942421) (lf 139105067180221)) (node (lf 53330676293661) (lf 35738289143856) (lf 69825364451415) (lf 3244349))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 26940249612297) (lf 15436636262) (lf 26940249612297) (lf 26940249612297)) (lf 11879702673) (lf 16040714439) (lf 1007699)) (node (lf 102814874558611) (lf 35738221977629) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (lf 417827) (lf 581699) (lf 1144036915530088654) (lf 3195211))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 1482931) (lf 114912858284177) (lf 1126035161941164210)) (node (lf 3394471143134332141580) (lf 139101174472861) (lf 1008925627905638600) (lf 3244301)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 106993846205060452603936802) (lf 3162467))) (node (node (node (lf 13490004103) (lf 109963242962996) (lf 13490004103) (lf 13490004103)) (lf 4228243495) (lf 1925327) (lf 1957999)) (node (node (lf 10537312403) (lf 15033262176) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 5839167571) (lf 2089207)) (node (lf 1812127759) (lf 8523341871) (lf 53332555767885) (lf 3211559)) (node (lf 127005338443943) (lf 1630279) (lf 1044961022799544484) (lf 3277179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ba387c6590e1d 0x164c2974921880e 0x1b441894923881a 0xb7c187430b8616) (w 0x249627f85328627 0xe161c2838b0495 0x249e35c86bf0e61 0x14c629b86b90a61)) (q (w 0xc0a29bc49d0149 0x16e429f492986ae 0x101c298492b8dfa 0x1b4436d861e925b) (w 0x1b3c36a873a925f 0x19a402083f89263 0x1c4c39085210a46 0xcb40a449338a16))) (q (q (w 0x14ca49ac16702de 0x148a49bc6bb0d8e 0x1c8249cc7210daa 0x13fc28c493b8e22) (w 0x24fe37e8542927b 0x15062a086cf0a8d 0x14922a3c5b10832 0x221a4a0c11707d6)) (q (w 0x23824a1c88d0cd2 0x1c824a2c8e90cd2 0x177430749478d96 0x252e38887249293) (w 0x14ba4a6c1110a45 0x19a449d494f89fe 0x229c4a9c89d12a3 0x25444374955914a)))) (q (q (q (w 0x1efa4abc87710ea 0x13cc2e749598ffa 0x25761ac894a92b7 0x257e38883630e49) (w 0x2586468855b11bd 0x25842ae85591199 0x23442aa88ec92c3 0x154c2ae88ce92c7)) (q (w 0x1b0c2f8496392c6 0x259e33485fa92cb 0x25a644a855b112d 0x15124b5c64d0bf5) (w 0x1afc396496d883e 0x16542e5496f8a5e 0x1476371851c92e3 0xf8c29049738b02))) (q (q (w 0x22542ae889a92eb 0x236c2ae890492ef 0x25ee388872292f3 0x253a4bec4210a81) (w 0x16cc4be494f8de6 0x260631588fa92ff 0x260e41381111061 0x92a4c2c6d10605)) (q (w 0xb3c1dc49878582 0x262e27985d89313 0xbd617e86b505e9 0xbf6466811110fd) (w 0x1ca235ac6bd0be1 0x444475498d8cd2 0x1bbc398498f911e 0x264e38387309323))))) (q (q (q (q (w 0x11c43c687dd0f89 0x1a4c12549958482 0x26661008310932f 0x266e08282e30605) (w 0x7a4cec2cf0765 0x764184499f8842 0x268e34986a69343 0x1c924d2c371061d)) (q (w 0xcd439249a786b2 0x9043aa878e9353 0x26ae28485228f1f 0x8ba4d6c6ff061d) (w 0x80418549af80ca 0x26ce27f851a9363 0x17c24dac20100cd 0xd9439249b78d8a))) (q (q (w 0x26ee38a824a9373 0x22023b5c7f90ed5 0x260e4c181090216 0x118a4dec2df0605) (w 0x92a4dfc461092e 0x19bc39449c184be 0x2716173801e9387 0x4544e3c3650605)) (q (w 0x272e0fd830a9393 0x92a4e6c2d705f5 0x6d443c49cf871a 0xf1c4cf49d1910a) (w 0x237c0da8896933f 0x27562ee85f093a7 0x275e0d481a71135 0x26ca4ecc6630e51)))) (q (q (q (w 0x16b44be49b38dc6 0x2776384873093b7 0xc424efc6690d49 0x15da4f0c6cf0dba) (w 0x19a435349e38e26 0x279e37f831093cb 0x9024f4c6c70a35 0x814118478d8f1a)) (q (w 0x12fc34e49eb8c8e 0x108c4e2831093db 0x8ca4e2c2030e06 0xb1435749ef858a) (w 0x1c1418849f18ce2 0x8cc13586a693e7 0xb7c4e349f58c9e 0x193c1678230938f))) (q (q (w 0x69c1af83b893ef 0x27ee0e582f493f3 0x4c24fec08b0255 0x3ac09749ff8116) (w 0x280e08381329403 0xbe2502c3e90bfd 0x25643f74a078d8e 0xe924acc68708e2)) (q (w 0x282e0cc8a0986f6 0x1d2a506c7110e75 0x443c58a0f8ff2 0xd441b1824a9423) (w 0x4450787c09427 0x1fe43e04a0f88e2 0x1bdc2ca852e942b 0x286633a85fa942f)))))) (q (q (q (q (q (w 0x92a50dc6750bf9 0x172a1a9c35306ce 0x1d543a94a1d8b3a 0x1d5617180e88ea7) (w 0x145c50fc6c30bd9 0x264e1b889929443 0x92a511c1cb0439 0x1bdc2974a2585ca)) (q (w 0x1c4c36f4a2789fe 0x160407b85189453 0x18e42f84a2b8dd6 0xe0c1da4a2d8396) (w 0x22741e98894945f 0x12d433984829463 0x28ce1e386ad0d4e 0x28d635682650d49))) (q (q (w 0x92a51bc6a50cfa 0xa841d34a398e32 0x28f61e985169477 0x1d2e3a6874b0021) (w 0x1d3641b83d3105d 0x28fe17d86c70a31 0x290643f83d3110d 0xc3a521c78f0fed)) (q (w 0xfea522c209144a 0xb7c1804a478086 0xb9419886de9493 0x292e104824b148a) (w 0x1cba526c1ff0495 0x28441204a4f86e2 0x29460f28a489423 0x11c23c5c78b0481)))) (q (q (q (w 0xd2412547c18f82 0xd841a7824a94a7 0x1bac4f482fa869f 0x295e133830294ab) (w 0x17f252cc09902dd 0xf3428d4a5b8cee 0x297e360873094bb 0x42530c57f0a2d)) (q (w 0x14623a2c7470e8a 0x17223a3c83d0b02 0x16545134a638b02 0x28e63308a38944f) (w 0x290a532c7110e79 0x1cc4142868706ea 0xfd42ff4a438e5a 0x29a62c5854294cf))) (q (q (w 0xc3a535c09d01a5 0xb2c0694a6d85ae 0x21ac2ca887694df 0x143417386de94e3) (w 0x29d6101886094e7 0x24f253bc18d0b95 0x20f253cc6eb0b02 0x20c0674a7b8b02)) (q (w 0x29e607b8a7894fb 0x172253fc13f0721 0x28c428b4a818326 0x2a1628485429507) (w 0xdaa543c0690251 0x23c0994a89865a 0x2a3615783a69517 0xdb2529c35514a5))))) (q (q (q (q (w 0xf342944a8f84ce 0x2a4e25a85d09523 0x16a454ac37b0e61 0x2a6636285ee952f) (w 0x12643534a9b85f6 0xa5405a4a9d8d5a 0x14d4361860e953f 0x1b5c12f83009543)) (q (w 0x2652551c2650e46 0x1172552c1370272 0x9141c84aa789e6 0x16c429f4aa98486) (w 0x143c2d6853e9557 0x1c142888544955b 0x1aac30b86ae955f 0xe242d9873e8c2f))) (q (q (w 0xfbc2904ab18e0a 0xd6448c8a529567 0xd2c1ad824a956b 0x2ade373851a8697) (w 0x184255cc89d1462 0x7b41804abb8bba 0xc4255ec24505c2 0x9a40b74abf80ca)) (q (w 0x1a0434189949583 0x2b1636186129587 0x83a563c04303d9 0x27841878ac98526) (w 0x17c0984acb8dba 0xc3c55f8ac8959b 0xeda564c5450622 0xe1c1a54acf857a)))) (q (q (q (w 0x28ba568c3b70772 0xb2415e824b0696 0x139c2ec4a2f95a2 0x13fc520851a95a7) (w 0x13842eb4ad5886e 0x2b662d885d695af 0x21c5014adb89c2 0x23dc2d4891e9407)) (q (w 0x151430c831095bb 0x2b860f8831095bf 0x2b8e09880330259 0xc141818329151d) (w 0x2b9614583b6951f 0x3ac39286d70605 0xb241254ae78a36 0xed41dc8383070e))) (q (q (w 0x2bae203861295d3 0x19fc3074aed8bba 0x2bc61ff861295df 0xc32579c3830495) (w 0x17c257ac6ff0712 0x19fc30e4af7879a 0x101c562852e95f3 0x18ec31988d4958b)) (q (w 0x2bf6334872295f7 0x14d257fc5530261 0xa344e04b01880e 0xc0c18482e11383) (w 0x1bcc4924b038772 0x2c160888524924b 0xc12583c6db0601 0x14245824b098db6))))))) (q (q (q (q (q (q (w 0xedc148873c960b 0x12642ec4b0b870a 0x2c3e24f80a6961b 0x15023a9c7530021) (w 0x1c043114b118b66 0x111a589c5e10c7a 0x2b941864b1580de 0x8341884ae5870e)) (q (w 0x2c662038614962f 0xe4254bc6f7152d 0xe3c4e74b1b8652 0x2c760f48304939f) (w 0xc3258fc67f0e79 0xe3c39e8b21852e 0xc42591c6ff0e22 0x2c9616f83130526))) (q (q (w 0x2c9e36587150496 0x14ba594c7030625 0x2c9458d4b2b87fe 0x295c1824b2d8626) (w 0x2cbe2d9893e94af 0x7c4598c3710615 0x2cd6203889e9667 0x184a59bc9cf0625)) (q (w 0x2cb41814b398bba 0x1bfc59b4b3b85be 0x2bb637c8aec966f 0x2cf61c486ff0625) (w 0x2cfe16f8b231425 0x7b25a0ca390e79 0xc142928b4387d2 0x13cc3218462968b)))) (q (q (q (w 0xd741a6824a968f 0x2be61ff8af89693 0xdbe121824906dd 0x2d2e5a4829114c9) (w 0x18725a6c6d70e79 0xe1c5674b4f8bc2 0x2d4e01b852496a3 0x28e25aac423168d)) (q (w 0x2d5e3a1873f0d26 0xf7c2388a150f55 0x19a45638304942b 0x14a449c86dd0ce2) (w 0x2b1e0888559129a 0x2d661aa82c90771 0x1c845adc6d30c01 0x1b5c32d872296bb))) (q (q (w 0xd641da83031606 0x1d0436587429607 0x23641e9890c8e83 0xec13481ec8e87) (w 0x14de01e853696bf 0x1c7254fc063153d 0x197434e471d8cc2 0x10d61e384348d3b)) (q (w 0x10c2216c3c70859 0xf2c2f14431878e 0x10be1e3842e8bc7 0xfda1fec3c507f9) (w 0xf141fc43f7878a 0xfee1e283fa87f3 0x10ca5b0c5510a8d 0x196c33e4433878e))))) (q (q (q (q (w 0x27b632e89ec8cfb 0x2c12523c3c5148d 0x4244944b058a9e 0x199632986649253) (w 0x7da333c6530ccd 0x6f40fc41f7837a 0xb760df82dc83f3 0xf7a1f0c3bd07c1)) (q (w 0xefc20943df877a 0x105e1df84168827 0x74a20ac3bf0829 0x195434441d38376) (w 0xf761de83dc8d13 0x177a343c6550d0d 0x6ec0ea45df8cae 0x75e0dd81d683ab))) (q (q (w 0x27aa4bfc55112fd 0x18b457649eb8102 0x2d8e37c892095db 0x28b2491c6f91245) (w 0xd8c5514a2d8dd2 0x27d616289f49547 0x28ca522c7031489 0x1b3c5654247848e)) (q (w 0x24ce24089329467 0x2b7a4e2c3c71389 0x19545614acb8e02 0x292e3818a4a9587) (w 0x4256fc6f91601 0x1d2400847518ea2 0x463a780108e93 0x9023a7c7870481)))) (q (q (q (w 0x1e5416e42418f12 0x1e263cb82dc8f0f 0x11c216ec79905b9 0x1efc23847958f7a) (w 0x1e663e184708f2f 0x11c23dec7c508e1 0x1f8c2ef44718f8e 0x1f0e3f085de8f7f)) (q (w 0x1c3a2efc7df0bbd 0x200c38747c58ffe 0x1c3e400870e8f8f 0x1eca3bec7fb0ef9) (w 0x1fec3a747b38ff6 0x1e563fd87948e9f 0x1e722efc7fb0bbd 0x1ff43e9479d8ffa))) (q (q (w 0x1f7e3fe87e68fa7 0x9023a4c7fd0e91 0x1ff43cb42418ffa 0x1da63fc87688f2f) (w 0x1eaa3c0c7f90f01 0x1fe43db47ab8ff2 0x1e1e3fc87868f6f 0x423d6c7f30f59)) (q (w 0x1fcc3cc40118fe6 0x1d6e3ee875a8f33 0x1dc23b1c7dd0ec5 0x1f743d747718fba) (w 0x1ee63ee87b88f5f 0x1f623e6c7dd0f99 0x1f743a847d98fba 0x1ef63ee87bc8ea3)))))) (q (q (q (q (q (w 0x1dea3b2c7a70ec9 0x1e9c3b9477b8f4e 0x1e163d387848ee7 0x1e8a3aec7a70eb9) (w 0x1e9c3c947a38f4e 0x11ee23d801e8f27 0x7a1e4c3c9003d 0x212400f43c5878a)) (q (w 0x1f76461801e8f4f 0x7a1ddc3bb003d 0xf2c00f43c7878e 0x11d623a801e8797) (w 0x7a240c481003d 0x22ec00f47e190ca 0x1f9e455801e8fc7 0x7a3f9c8af003d))) (q (q (w 0x231c00f47f99126 0x1ff6465801e8ff7 0x7a3ffc8b3003d 0x22dc00f4801917e) (w 0x212643e801e9007 0x7a408c811003d 0x74241401f905a 0x5e00b8482803b)) (q (w 0x1efa00dc01b0905 0x7043e144838382 0x177e0e085de8f7f 0x24ca3e1ca450615) (w 0xea45a5482d88ee 0x21963828ac88753 0x2a6a43ec6c505f5 0x5c1e448938396)))) (q (q (q (w 0x24c434888ab8036 0x72c2fa48af8a1a 0x22de4db82f69167 0x16d445548bb8396) (w 0x142c32d866f115e 0x22ae29189390a1a 0xf22457c07f16a9 0x148c294850d07d6)) (q (w 0x230e19f883c917f 0x231e31d863711a5 0x232e16d82d91421 0x24ce17a82f90392) (w 0x291632483e908c9 0xc1452b803503d9 0x22ee37488ba9537 0x192427983ed08c9))) (q (q (w 0x2c0619f83a69593 0x80c5a5c7030c45 0x1c54162836896ab 0x19a439487210d5e) (w 0x19b41b64b658c96 0xc2418285fd05c2 0x2c2632581e11612 0x2d9e33584ed0d49)) (q (w 0x2da62d785b50035 0x27ac117825f03dd 0xc0a5b5c2050c8e 0x1b5c38c8a5706da) (w 0x2dbe171830496db 0xe825b8c9cf1359 0x3dc28d4b7386f6 0x13cc327846296eb))))) (q (q (q (q (w 0x2de619f8b7296ef 0x2dee37186e111c1 0x194c129848f1329 0x22225bec5ef0be2) (w 0x1a9a5bfc87f080e 0x2e0e3228b818d16 0x14c428384090e95 0x16843de4b858a66)) (q (w 0xf4c46d4b878b4e 0x77c1824b89921e 0x243a5c6c2df1717 0x23325c7c8db0c6a) (w 0xf225c8c8e10c6a 0x173a5c9c9e10402 0x2e5e2da8b9589c2 0x14a44a6850d0789))) (q (q (w 0x1b8437288869733 0x21fc31a88869737 0x243431a88d8973b 0xc341c689c0973f) (w 0x19144978231045e 0x2e8610186ff0d16 0x2e8e3458645125d 0x2e9634582030c3d)) (q (w 0x2e9e37f864b0bc2 0x2ea60e586e905ed 0x2d241d4838b076d 0xaec1638af28753) (w 0xeda163c3b9076a 0xf342934af3870e 0xea61d483b49757 0x2af4170803f0601)))) (q (q (q (w 0xc245af816e957b 0x140c2808a0e975b 0x2ebe0e185f0941f 0x145c07586c30612) (w 0xbe25d8c6e70a3a 0x9944dd4bb393d2 0x28424ddc7290e4a 0x1cfa508c1f303ea)) (q (w 0x9ac0f64bb58e22 0x1b5c1808303007e 0xc0a5dbc7290e4a 0x172255ec2e1157a) (w 0x163c4ee4bb98b3a 0x2eee36a854493bb 0x1cea5dec5910b91 0x8725dfc67f0b16))) (q (q (w 0x146a5e0c1bd0376 0x15e45de4bc381d6 0x2f162bc8516977b 0x15e42c7c58f0b91) (w 0x2f2637e8bb4978f 0x1c925e5c6f10c1d 0x15ec2c74bcd8e2a 0x2f3e1a083a68b1f)) (q (w 0x24aa5e8c41d08b9 0x743fc492b8832 0x1ff25e9c0170036 0x2f5648e80170036) (w 0x16741bec37d0e61 0x17bc4294bd78e16 0x5aa5ecc1bb0382 0x166c2e5416b8292)))))))) (q (q (q (q (q (q (q (w 0x2f76075852297b7 0xe925efc54d0a45 0x9f43974be186ee 0xef428b4be384f2) (w 0x9f439a4be58782 0x2fa61598be784f2 0x2fae397867f0d55 0x135c3e58bbd0f2d)) (q (w 0x1e543f2866697db 0x194c129848b17df 0x2fbe3298bee97e3 0xb42fa4bf384a6) (w 0x135c3ca87c897eb 0x1c0420f853e97ef 0x2fee129866697f3 0xb41ee87530f61))) (q (q (w 0x1a2c5064bfd877a 0x300632b85ee97ff 0x284a601c4d31129 0x1b22602c65d052e) (w 0x6ec10f4c078bba 0x1f3426b4c09837a 0x303602b86129817 0x303e13e82771575)) (q (w 0x1b84608c5dd0bdd 0x14741ec8a0e9827 0x183a60acbe50a32 0x30662568c178966) (w 0x306e1ac83571079 0x303260ec3591379 0x121c1ee4c0d80aa 0x308634586ac983f)))) (q (q (q (w 0x2fd2611c5dd0bd9 0x284c1834bf5839a 0x309e26587c0984b 0x17d2614c3591491) (w 0x2f7a615c48d0926 0x1b5c3924bdf8a12 0x124c5f94c2d860e 0x2fec3c787ec985f)) (q (w 0x19543964c318ca6 0x1c2c4c84c338cb2 0x124c2f64c3586ea 0x30e620f861c986f) (w 0x149a61dc68b0c86 0xce40ae4c3d8a12 0x2ce63788b38987f 0xdc4620c3350741))) (q (q (w 0x12a43964c438e4a 0x3002622c5990b96 0x12ac2e54c018ca6 0x312602183c4988f) (w 0x5c00e801b0fc5 0x31363788aba9897 0x13dc627c64308bd 0x314e382831298a3)) (q (w 0x315637e868b0c49 0x2f4a62bc3710e61 0x70c2fa48a39146 0x31662ce88ea97a7) (w 0x122e243848b1441 0x17b262dc3a51121 0x1cba62ec6530cae 0x176c2f84c5f8e16))))) (q (q (q (q (w 0x31863488a0c8bb7 0x92a631c67112f5 0x7c418a4c65957a 0x31a600e83c698cf) (w 0x9ca635c7f70d0d 0x1f02139c09d0ce2 0xaa43c64c6d8f6e 0xde41d24c6f8546)) (q (w 0x1a3c104861e98e3 0x5c00d87fe98e7 0x1a1a47ac8f5003a 0x31d639887330dea) (w 0x1a2c2a486d90c39 0x31de3808643083e 0xb8c0828a571689 0x10842a249419282))) (q (q (w 0x273c39f4b458e0a 0x31d263cc71112be 0x26543f783750e16 0x140428b4c758f2e) (w 0x31965098c6498f7 0x1cce39a86b70e65 0x2d0239ac7150e4d 0x2d0616482bd070a)) (q (w 0x2a76321868b1539 0x2fe263ec68b1682 0x118a5fcc54d0a12 0x148a63fc643083e) (w 0x167448f4c81820a 0x321634786249907 0x284c643c6710e45 0x6c6244c898496)))) (q (q (q (w 0x323600b83f89917 0x2f12578caf10a91 0x745ea4bc58a02 0xaf4125491d923a) (w 0x134c2e54bd58592 0x32462698814991f 0xc12649c95f0709 0x10846344c958dae)) (q (w 0xafc0694c698832 0x26fc1fe8460992f 0x1ec27b84629933 0x178e32f85e29937) (w 0x197e231803708b5 0x5ba64ec67f1575 0x1a4c39e4c9f813e 0x328e337893a9943))) (q (q (w 0x329608a834f0605 0x172a183c2e3060d 0x329e2658441095a 0xe925f0c2a717c1) (w 0x100c60b4ca9981e 0x2f965f288ac982f 0x2f6a655c49b07f1 0x30642e54bdb8996)) (q (w 0x32b602c84129833 0x183a158c24f0561 0x3064657c4a9094a 0x32c60e183049833) (w 0x22a2654c3771951 0x32ce1df83bd0882 0x193c20f820318a9 0x32d612c81d298ab)))))) (q (q (q (q (q (w 0x2e9261dc6fd1875 0x19fc3084ba58c8a 0x35401880a6996f 0x67c5314cb981a6) (w 0x32f635f8b629977 0x10d265fc4db0bad 0x1fc3f04cc1897a 0x330e09681310202)) (q (w 0x3316043810d0265 0x2642663c6ff14c9 0x19a43904cc98b16 0x33361c8830e9997) (w 0xea61c486ff0751 0xd345a48bd515e5 0x1c0c58b4ccf95d2 0x1bec3458b40962f))) (q (q (w 0x33461e984429683 0x16c4669c0610861 0x180a66ac5430a8a 0x19ac3574cd78cd6) (w 0xc4402f812e99b3 0x337635f853299b7 0x25ea66fc6630bd9 0x1a4c5a483b30d42)) (q (w 0x81c1854ce194ca 0x69c531882499c7 0x339e041813299cb 0x1512672c18d19c9) (w 0x2c2c1a54ce993c2 0x1fc1e44b0b86b6 0x33b617187e099d7 0x150c677c4bd0861)))) (q (q (q (w 0x162c5314cf18a8a 0x2d641c283b499e7 0x219c318887099eb 0x33e62ce8a6299ef) (w 0x14ca5a1c3eb1685 0x132422f4cfb8de6 0x1d143d483de99fb 0x340652b81ec99ff)) (q (w 0x340e37180eb1279 0x1c9a682c35f1049 0xd6c1d84d078cee 0x19b40f285fc9a13) (w 0x111c0758a869a17 0x165c2e54a878a36 0x28f2687c1991a1b 0x17842fe4a3d8dce))) (q (q (w 0x41c04181289a23 0x2c8614d8b209a27 0x2bb268ac5090a89 0x1aaa68bc30d03e2) (w 0x2d3457a4d198992 0x252a34cc2090d32 0x9645f74d1b86be 0x111268fc5f11a3b)) (q (w 0x14242904d21880e 0x1cfc5908a389a47 0x17c2590c9cf0e82 0x13cc3574d2587a6) (w 0x34a60758a569a4f 0x14721b0c36114a1 0x13cc2eb4d2b87a6 0x158c2b585189a5b))))) (q (q (q (q (w 0x148402085228ad7 0x34c62f084309a5f 0x2532699c5951975 0x15442e74d358ab2) (w 0xfa44544d3789e6 0x13e42ea4d399172 0x34f65ba882a9a77 0x17c269fc41b0c39)) (q (w 0x7841844d418c6e 0x1bec345873a9a87 0xf041df8a169a8b 0x2a4e2d88a929a8f) (w 0x2822051c0a31269 0x16d43a04d49832a 0x5c1dd4d4b8d22 0xcfc17c4d4d803a))) (q (q (w 0x18ec2214d4f81ee 0x15126a8c3bd077e 0x72c6a04d538e02 0x350637283c3077a) (w 0x1ca26aac26b03d5 0xb3c4fc4d5786be 0x356e047812e9ab3 0x22d4415858117c9)) (q (w 0x357645681b5034e 0x149a4b6c70112d9 0xfa42924d5f8bf2 0x358e59c88bc9ac3) (w 0x22a26b2c51b1159 0x4aa6b3c8bd12da 0x35a6083816f0062 0x35ae2a184bd0a89)))) (q (q (q (w 0x16f26b6c1b50259 0x17226b7c545097a 0xabc1d24d718332 0x35d621385409ae7) (w 0x174a6bbc1990749 0x3ac17c4d798352 0x35f603e82309af7 0x35fe284854d12e9)) (q (w 0x153c6c0c10b0a45 0x10844df4d838a12 0x361e26485c49b0b 0x1ca26c4c6d50e49) (w 0x6d42e94b0d961a 0x139c1f2845c9b17 0x363e16786ae9b1b 0x1a926c8c0eb1365))) (q (q (w 0xfa42944d938522 0x14440744d958222 0x6a6cbc10105c6 0x173a4edcb6113b6) (w 0x23c2324d998b66 0x353600d8d4c9b37 0x35326cec6690e69 0xa343554d4d9182)) (q (w 0x36862d88d749b3f 0x276a564c0871591 0x276e03f84211b1a 0x35826c6c0eb0255) (w 0x17842ff4da38a1a 0x369e2d689e29b4b 0x110a6d4c5b51a99 0xee26d5c3bd077e))))))) (q (q (q (q (q (q (w 0xf045e14dad859a 0x16c46a64daf877a 0x1c5c2bb4db18b5a 0x193c4314db38b5e) (w 0x12dc25c87409b6b 0x36e628785429b6f 0x25b26ddc1030775 0x43c6dd4dbd8a22)) (q (w 0x36fe0478a9a9b77 0x2bf26e0c3651319 0x1a9a6e1c71106ca 0x8443284dc58d2a) (w 0x37260cf83a09b8f 0x150403f84b708b9 0x373603f847a9b97 0xeea6e7c07f0255))) (q (q (w 0x36526e8c07d010a 0x6641d04d958ab6 0x37562a789aa9ba7 0xfa46914dd78222) (w 0x2abc6e684609bb3 0x37364608c691a9a 0x25ce41589731159 0x3a407580ff0206)) (q (w 0x36c41dd88b505ce 0x143c2a18b450aea 0x373638283bd1b9a 0x11926edc3710629) (w 0x37366e68ddd89d2 0xb9c288896d10c9 0x3734047807f0776 0x35346d88db890cb)))) (q (q (q (w 0x25ca6d8c70509ce 0x4bc0758107021e 0x118425a8db1116a 0xef4432808708ca) (w 0x25ce0888d6490cb 0x35962fd86691189 0x20ac6d8c1a5101d 0xefc2208a6309a6)) (q (w 0x27026e6c18d077a 0x8c4188830b05ca 0x22f44318203045e 0x377e46086310c76) (w 0xf046f0ca010a35 0x348c45686e3077a 0x17fc01a83ba9bc7 0xc2c36d82e700be))) (q (q (w 0xb9c1884de5861e 0x218c1018dd11bcf 0x37a6318863b117a 0x22a46f180691b56) (w 0x17ea432c70510ca 0x355636c85ff1aaa 0x22d26f1c4f308c9 0x165c2974deb8b2e)) (q (w 0x37be1e083bf1bdb 0x37ce4588df18de6 0x35444544df590ca 0x37d66fa88b49aa3) (w 0x44443d833f0741 0x14bc0c2851b115a 0x3ac448882b0a6a 0x4bc0c681b50352))))) (q (q (q (q (w 0xef41e083bf0262 0x37d443288b10de6 0xcd44a588c49bef 0x37941b8817b0742) (w 0x16a44644de58dfe 0x1bcc29785351bca 0xf0443288b1077e 0x3ac4b948659bee)) (q (w 0x35424b9c3bd0782 0x37441dd886300fe 0x3ac28d88ad0206 0x22440da812d15c6) (w 0x37d41de83c110ca 0x22f2432cdf700d2 0x80c1174d518e06 0x368e0818da29bcb))) (q (q (w 0x14a26fac07f0261 0x1b94456887b0222 0x3782432c8650dc6 0xef41e08dab00d2) (w 0x18a469188ad0dc6 0x11546744de190ca 0x184c07581f1025e 0xf041df86e30a36)) (q (w 0x1c1431483c3077a 0x115631f88bd0de2 0x14945a2810f0775 0x115445685091b46) (w 0x11564328de11152 0x14ba6f0c64910c9 0x4c440781b31bd6 0xefc6d5806900de)))) (q (q (q (w 0x192c43186f30782 0x378445488650c52 0x22f222ac4551162 0x6841d348658c7a) (w 0x37ae2ae88a89bc3 0x37de46089cf0f85 0x180a6fcc26b0bf5 0x37dc6fc8dfb8cda)) (q (w 0x22f437788c90bc2 0x1bc445e863d0de2 0x18f42f08d649bf3 0x37f607581289acb) (w 0x14ba6efcde91bbd 0x37fe4588de98b52 0x37a61e083bf1bd1 0x203c28d81b31bf9))) (q (q (w 0xdc462d4e0180de 0x4a4185818d1aba 0x1e0a62dc6e30a26 0x3040fb80710eb6) (w 0x316c0068007042e 0x32cc07581f10506 0x1a428d86130c1e 0xef41e083bf1b56)) (q (w 0x1b8c31884370786 0x3662b830a800f 0x22d410bcdef1161 0x22b42ac854f1bdf) (w 0x15546f74e03800e 0x115470188a90aba 0x11566b288bd1bf2 0x358a6b2c1f10c25)))))) (q (q (q (q (q (w 0x37be0f88d638406 0x348a6fccd4110c5 0x348e6f888b10a9e 0x359a702c3890615) (w 0x37e26b3c6350c56 0x36ac4548df9811e 0x4bc4e3806910f6 0x160407588c51056)) (q (w 0xf046b38be50a36 0x359e45686e1077a 0x198c39383531055 0x2f942f68581118a) (w 0x22b41e183bd1182 0x80c4314e078dc2 0x38263158637117a 0x278418782931c0e))) (q (q (w 0x1c146b386d50dba 0x21ec4e3882a9acf 0x35042c080eb118a 0xef41e08be50a36) (w 0x218a5f2c8ad0dc2 0x18d41df8be51ac6 0xa8462d4d6383e2 0x17c407581c30452)) (q (w 0xc441738dd10a36 0xf045f28d6310c6 0x22b437083c3077a 0x359c2aa88a90c6a) (w 0x37c445887051a46 0x366a5f2c4551172 0x18dc454886309e6 0x22d422a88b90c6a)))) (q (q (q (w 0x37e445c4c5b97ca 0x3046594d2388aa 0x203c4158b011b56 0x6d40d981a91122) (w 0x22a45f288b5031a 0x22d46918de29ac7 0x1a40984df197ca 0x22a46fccd631b56)) (q (w 0x4a26f8cc5b1be2 0x36ac6b180691786 0x157445688a90c6a 0x22d41de83c10ab2) (w 0x115445c86e117ca 0x18a421b8df89ac7 0x36d26fccd631be2 0x203c4158b01055e))) (q (q (w 0x6d40d981a91122 0x22d46918131031a 0x348e6b18df117ca 0x348e6918df91151) (w 0x316a69ec1a91a79 0x80c1884c5b8c52 0x36d608883049ac7 0x22e431a8deb18b5)) (q (w 0x2f965f288b508aa 0xef44b98cb10be1 0x115445c86e10786 0x2f94691887b05be) (w 0x2cec367852288ab 0x295c0968b37036a 0x25ce16f88c10222 0x4bc624844f155d))))) (q (q (q (q (w 0x2aa25f2c70519b6 0x8046fa81ed036a 0x40462489db12fe 0x1154460804317ca) (w 0xb7c38283110626 0x6d459683009893 0x1c1416f897f1bea 0xdc020812e965b)) (q (w 0x2cbc5b988c898b7 0x20ac08c833f0a3e 0x6340da81a91122 0x115462d887b0262) (w 0x184674451f8032 0x2c02691c70500be 0x11dc2de4deb855e 0x37be1df8dee9be3))) (q (q (w 0x22d2542c7051509 0x37e62ac854f1be6 0x348c22781b10121 0x381e62d812f025a) (w 0x32ca705c1b515d1 0x6c445a880f09a6 0x18c46a88dde9c1b 0x16bc6d44d518c52)) (q (w 0x1c4449d873f0936 0x377e0c88b789b53 0x377c4158d831bfd 0x37fe37783c1077e) (w 0x9bc4e786ff1b51 0x37fc464894b1276 0x1154460897310f6 0x14ba4b9c8c51bf2)))) (q (q (q (w 0x16dc4588da98de6 0x162c261849b1a9a 0xefc5da873d0e42 0x1c4437f84550782) (w 0x17b445c4df9918a 0xcd439386630cee 0xdc44e781990742 0xf0c1de88c11bf2)) (q (w 0x1c443728973116a 0x37fc4644df9918a 0x1c144584df99bf2 0x2cdc4648b3b142e) (w 0x21ec16f811114ae 0xefc4b988b51bf2 0x25ce1c983c11182 0x22a26fcc1111839))) (q (q (w 0x1084098851f1c1a 0x15146ea8dbb1a46 0x22c4382854f0a12 0x22446fc86ef1bd2) (w 0x338228fc8c512e6 0x147c46486ff0712 0x231446089731122 0x1b6c4e286228a3f)) (q (w 0x18dc18888bd10c6 0xfac45c8e090c56 0x11546a888a907d2 0x34e24b9c51f0c52) (w 0x1c0c45e8d510c56 0x147e28f845512e6 0xc2c172829b0495 0x230410181dd0622))))))))) (q (q (q (q (q (q (q (q (w 0x170c6e6812892e7 0x146c28b8cb301d6 0xef41e08dab00d2 0x354428f88ad0dc6) (w 0x1c9c4624d399152 0x1a5c1338d4d0e2e 0x34e41f285f91bee 0x1b745f24d4d88aa)) (q (w 0x3ac458855512da 0xf041df851b142e 0x22b43718455077a 0x34e46a688c90a3e) (w 0x107c51388b097cb 0x147c45683bf1a72 0x22c46c8812e9a9b 0xef4225841f089e))) (q (q (w 0x112e28f88ad08aa 0x112c1fb84970d51 0x35344648df704be 0x1c0c28f8be50c3a) (w 0x113e22a85f90bc2 0x35446d580691c01 0x22b437183bd0782 0xabc4484be58a3e)) (q (w 0x22c0da821b101e 0x3ac097812d00d2 0xeec55788b11366 0x157431181f1041a) (w 0xef45f288a90896 0x22d4381851f115a 0x113e2f081c3089e 0x20ac448815b0741)))) (q (q (q (w 0x6340d481b50a2e 0xdc44d980eb025a 0xb9c557830f1162 0x1574311820d0776) (w 0xf045f288a90896 0x147c45686e3077a 0x22c26a6c5e10e06 0x292c46485111a8e)) (q (w 0x17844608a5b1bee 0x188c10683bb118a 0x22d422785e10896 0x2312225c7031a9a) (w 0x147c22583f71436 0x112e22784550bc2 0x25cc1738dd1045d 0x218c101861f0622))) (q (q (w 0x112e2f087030896 0x218c1f68be51151 0x112c01b80431bca 0x34e445a444f88aa) (w 0x115422583ed089e 0x113e16f83048897 0x4a470184591151 0x25ce3788455025a)) (q (w 0x56c525c2af0739 0x6a40d9882b101e 0xabc6d84be5831a 0x22d42c083a51056) (w 0x35741b8889117ca 0x7c44b9830b031a 0x146c28b861301d6 0xef41e083bf0c66))))) (q (q (q (q (w 0x147c45686e30786 0x155410b4be58de2 0x1bc469c808f025e 0x146c0758be510c6) (w 0x22b437183bd0782 0xc1210bc8bd0a3e 0x85a69cc1e10202 0x23c09842178896)) (q (w 0x36ba6a8c55d1a9b 0x357628f88ad0dc6 0x21ec6ae8d3d12e5 0xf041dd82e71a72) (w 0x147c45686e3077a 0x112c45e8be510c6 0x35924b9c217116a 0x10c454822f0c62))) (q (q (w 0xf0c1df803707da 0x2f9443186f108aa 0x4c26aec44b117a 0x22a41d2855d031a) (w 0x27041c18891000e 0x8bc11883710542 0x25cc100807d0616 0x218c10b88b51aba)) (q (w 0x112c45e86f117ca 0x1e28f88ad1182 0x2f9443242178c96 0x1e003821710c6) (w 0x22e428f85551acd 0x4ba10bcdf3000e 0x162c2e7444b9b7e 0x2cb2432c3bf129e)))) (q (q (q (w 0xeec43288b11892 0x125c456844b0202 0x22d42ae8c5b07fa 0x1154003851f042e) (w 0x34f4096486585be 0x22b437183bd0782 0x85c45a855d0a3e 0xf045e1886510f6)) (q (w 0x147c45686e3077a 0x104523844e842f 0x147c003821707f6 0x6a4094486588aa) (w 0x21ec5ba882b117b 0x1b8c1de83c110ca 0xfec0208037115a 0x115428f8007042e))) (q (q (w 0x134c168880e9057 0x18d46f78cb30452 0x291c6a088631152 0x85c1fd80371172) (w 0x22d422a851f000e 0x113c43d480f9056 0xfec5238041101e 0x147c22a8007042e)) (q (w 0x85e2da8c60800f 0x7e21fdc321073d 0x6641d344558f02 0x203e13481ea8a3f) (w 0x1f3626c87cd0f05 0x1fca415c1e1089d 0x239c00d8017003a 0x40408687f290cb)))))) (q (q (q (q (q (w 0x78417083009183 0x239e2068a268603 0x1a9a4a7c2b5130d 0x1ca41a9868f0572) (w 0x7fc15c823092e7 0x289e381830c930f 0x119425f80610869 0x1bec30e4a4788b6)) (q (w 0x1a2c37d8624965b 0x2f9602181ea9787 0x7da624c3651051 0x318630786130506) (w 0x1cd2659c5e116a9 0x1d4a69ec24b06a6 0x1d526aec0f101f2 0x369a6b2c50d020a))) (q (q (w 0x139c00d4d678a1e 0x273c6634d9189b6 0x9bc194824a998f 0x8a26d3c7250e42) (w 0xbe26d5c03f0066 0x65c2e548cb9196 0x295a6d8c4d31b5f 0x22c2af4dbb821a)) (q (w 0x15026dfc129025a 0x19046594dcd8aa6 0x2c2c36b8ae49967 0x1bfc1c483b50696) (w 0x90c124836a95cb 0x2c2e252841486d7 0x62a6e8c7bd0e1d 0x28241bd813d0176)))) (q (q (q (w 0x694387876f100e 0x122441187bd0f32 0x17245318bbd094a 0x1b8c364852f1a1e) (w 0x70400781bf09fe 0x1bcc42b8847047a 0x14346c0400f8b2e 0x21044158852847b)) (q (w 0x2c726f4c6330c56 0x34a428c4def821a 0x6f437c8aea9a53 0x16c42184aeb8382) (w 0x2e2e08b8b8a9be7 0x37326fbc1910741 0x6ec6924dff8b66 0x2c144274e018382))) (q (q (w 0x17c4575884d079a 0x212c42a86e11c02 0x192c327864510a6 0x2c1631481c10376) (w 0x42428e85811045 0x213c3828b3b01d6 0x21543098aeb0876 0x704324863d1096)) (q (w 0x6f410f83930e56 0x210431486ef0376 0x1f7c3ac4e03960a 0x380424780730cce) (w 0x1f7e4298bd90be2 0x2f0410f82af1c06 0x6ec0058005037a 0x2c1442082370382))))) (q (q (q (q (w 0x249a701c6290dc6 0x213c62983710b3a 0x208c2c0893d0a32 0x211460e892901d6) (w 0x216c16f86e31c06 0x380e19a8b7298a7 0x208c4228303033e 0x21344e48df90222)) (q (w 0x272642d82df18a6 0x2c8c4af8afd18c9 0x1c4416f8859167e 0x216c4e4885d18a7) (w 0x6d466749c9960a 0x2724428885b10b2 0x215465b86aa98cb 0x2c00287de996f))) (q (q (w 0x1611b81c10376 0x14334863d196d 0x13e4563884d0dc6 0x87c15082af100e) (w 0x314c42e86ef1782 0x18a40e081bb037a 0x21144e4885110b6 0x2e32002c21118ca)) (q (w 0x2c144204237821a 0x198c5ec4005800a 0x214c315885b0e4e 0x1f411782ff03c2) (w 0x21343d386e30402 0x140888101021a 0x1f7e38188550d96 0x634264897110a1)))) (q (q (q (w 0x112c094845f0aba 0xf3442583ff011e 0x6f42f88aeb0c26 0x1416f81c10376) (w 0x213c37f885d0dda 0x1c0c42a8de90e0a 0x1f7c41588530dc2 0x92c1c18b3a8fbf)) (q (w 0x216422781d9166e 0x25c63ef8313164a 0x2726080810d0f4d 0x1f7c188820112e2) (w 0x307442d47df85be 0x1aa401d8b0e92e3 0x4a427b81a501a2 0xabc034884b100e))) (q (q (w 0x21145e0821f15d6 0xa5c14a828b12e2 0x210400281bb037a 0xb7c18282430fbe) (w 0x21546f48705109e 0x37dc41142958e06 0xe1c422885b138e 0xcd414a830b06e2)) (q (w 0xa5659282df0606 0x19a582c7031649 0x87c309806907fe 0x4343d3830b0532) (w 0x7040dd81bd0202 0x215431986f1052a 0x314e3ef8841160a 0xa5462982071391))))))) (q (q (q (q (q (q (w 0x79439a824a852b 0x216c50986690bfa 0x1784002829510b2 0x18cc42a863710a6) (w 0x24f239ac7df1082 0x1604540493d8dc6 0x2a062ce8a8098a7 0x382c4284c658b02)) (q (w 0x294c59e885d18ca 0x35265bc29510b2 0x2fda6f4c4f90366 0x1734280843b090e) (w 0x16040cf85190a3a 0xabc4038de910a2 0x18442578cb7108a 0x215437186f10c26))) (q (q (w 0x834031884d1046 0x3ac4e481110212 0xa8442b88470382 0x6f410f80691782) (w 0x1f7c42087350376 0xc0a423c2df0622 0x6c442283a1066a 0x25c44224857831a)) (q (w 0x4a442b8807055e 0xb7c1898371108e 0x6f410f80691782 0x1f7c42087350376) (w 0x208c65b884c908f 0x294c4de89290222 0xa5614a82df10b2 0xabc40384f70d59)))) (q (q (q (w 0x212c33f8295108a 0x213c42a8aeb0c22 0x211c37687050e06 0x2f0415080050382) (w 0x1f7c4208735037a 0xa562f08c3a800b 0xffc20f8b3910a9 0x348c09846ed837a)) (q (w 0x1f7e36e83048e6b 0x211e00d801d0f4d 0x79452d4857802e 0x1a2c37d8a6492e3) (w 0x2f0619a87269393 0x1d0261cc5e11871 0xfda65bc67f0b16 0x1a410f4de98936))) (q (q (w 0x17fc33583f69c13 0x7fc6424e0b8bfa 0x25062868940990b 0x1712706c3490601) (w 0xe145674e0f8872 0x2b3e67a8b5914a6 0x1e9a5acc07d0251 0x33d6188808505ce)) (q (w 0x1c0c1018b590252 0x2d6421b852b0866 0x2bae3188aea8867 0x384610284230c45) (w 0x92c04281db0465 0x8040fd894f0f4e 0x26b418582e705ca 0xc32709c38910b2))))) (q (q (q (q (w 0x15744c54e1585ca 0x1bac31a8e009317 0xbda70bc0051086 0x6a44228823067e) (w 0x210c0dd81bf036a 0x385c4254e19800a 0x3864665898b10a6 0x386600288430dd6)) (q (w 0x2a2a70dc33513b1 0x386442d4a8b8aba 0x7040df86c90e0e 0x13fc00288430dd6) (w 0x215465988529c33 0x10ce5758e170866 0x10cc425808f0251 0x4a4047855e8867))) (q (q (w 0x11640964aeb825a 0x215433485e10bf6 0x18ec31988531096 0x1a410f86290c6e) (w 0x210409481bb037a 0x2112219c85b0866 0x3e0c681a7001e 0x210c0dd81bf05f5)) (q (w 0x10cc0758459800a 0x21445158823001e 0x210c37584ff1c32 0x1eb43d0400f800a) (w 0xbda219c34507be 0x1bac0dd81bf1352 0x2a423d0c0051086 0xcd417b4a9181d6)))) (q (q (q (w 0x38763498b489c33 0x36262ac8d890a45 0x208a70fc7111351 0x6340d385c902b6) (w 0x388619a885915d2 0xf3433185f310a5 0x1b542938729131a 0x1b940e081bb1352)) (q (w 0x213419a80051086 0xbec075885b001e 0x1b940dd81bf05ee 0x1762007c0051086) (w 0x6d46c585f3896e 0x126c422801b1c47 0x1e9c4118521067e 0x42c08186d50e26))) (q (q (w 0x36243948725021e 0x144218859066a 0x16542e44e258ab2 0x38a638486c89c4f) (w 0x1762715c4890b11 0x285a716c4f30aae 0x311662284a50d7e 0x80c1188d7d19e9)) (q (w 0x33d616786450e06 0x1512007c6f3001d 0x35a44234d7d9c0e 0x213c42c81a90b5a) (w 0x1bb44254847801e 0x1b94007884f1c02 0x215a376c0051086 0x18ac59c485790b2)))))) (q (q (q (q (q (w 0x16c458688469c03 0x1b5441185430352 0x21343d080f70d96 0xbec007884f1c4a) (w 0x1b940dd82f7066a 0x1e860df80051086 0x1a9c35784b90d39 0xe0c1258671108f)) (q (w 0x2d22703c859070e 0x381c1d9830b03f6 0x381e42c82cf1c26 0x302417d80691401) (w 0x215470388410c66 0x210c37281bb037e 0x35f42924a01800a 0x3ac07b884d0a12))) (q (q (w 0x213c38280051086 0x280467a82fb001e 0x6fc66781a71046 0x210c37281bb10b2) (w 0x3ac0964525800a 0x1442186e508b2 0x36c42888a6890b3 0x23c042884b0f4e)) (q (w 0xabc420812f1a46 0x6340d283a5100e 0xcfc428882310b2 0x116407582f70f42) (w 0x210c37281bb037e 0x3c4278705000a 0x25ea22cc525108a 0x16dc42b866f1c32)))) (q (q (q (w 0x213c0dd81bf0b72 0x1442186e5001e 0x1e9e1bd885c8f43 0x149442284590f42) (w 0xdc45e487a68f43 0x1e8422c8525108a 0xfda22cc00f109e 0xcd439445258086)) (q (w 0x1e9e33482f70f43 0x21344258e1710a6 0x6fc22c854f0aaa 0x1b94007884f0376) (w 0x2f6222cc0051086 0x201e00288430dca 0x2166338868b198d 0x280633784ed0d5d))) (q (q (w 0x25b2534c2a113f1 0x386457e496d8aaa 0x142442686ed10a6 0x1c142a185410daa) (w 0x3c42781bb037e 0x18a400288430dca 0x1c1442746ed88b2 0x2ffc42a4bd9801e)) (q (w 0x2ffe37786f110ba 0x18f436a8af110a9 0x385c19a885315fa 0x6ec0df81bd05ee) (w 0x1442186e50382 0x2f645ff84590c52 0x153c42685551096 0x1bb6376800f109e))))) (q (q (q (q (w 0x2bc60d984f90bad 0x2f66284854b0a45 0x21140cc8e1f0741 0x272442883710712) (w 0x1bc442e88550b66 0x1bb4007884f0dde 0x385c4c6885297ff 0xcfc4118d83109a)) (q (w 0x3c42780051086 0x38844224823866a 0xbec376858b1046 0x1b940dd885b05ee) (w 0x6fe0df80051086 0x1f9425787b30825 0x123c5fd86130c22 0x201c42a821d0be2))) (q (q (w 0x1924321884110a6 0x6f40df884b0c9e 0x3c0e081bb0016 0x18a400288430dca) (w 0x1642d8bff08b2 0x2112005c35f1385 0x6340da833516e6 0x19bc27685d90e52)) (q (w 0x16c42d6885d10ae 0x1442885530b66 0x3c427885b0dda 0x3e1e187be800b) (w 0x177a0ddc3c30905 0x44446041bd8786 0x7062a68dd8837f 0x36f21e1c55b1b45)))) (q (q (q (w 0x157445744138aaa 0x120e3158c4c88b3 0x34522efc6fb1749 0x157456446ed8e0a) (w 0x201e38289988f7f 0x3212411c645130d 0x155c45f48418c8a 0x211637488b29087)) (q (w 0x304a425c71116d9 0x1c14674484d8c56 0x21460ca8be0909f 0x2daa429c55513b5) (w 0x1bac5d948558026 0x216e0888b9890af 0x31f242ec6ff18f1 0x1b9c51048af8df6))) (q (q (w 0x122e373848a9167 0x2a8234cc7030d31 0x69c57248bf8df2 0x224e37488929183) (w 0x2dd24c3c6ff1641 0x19144b949998dc6 0x1884366862492e7 0x18961718d388c43)) (q (w 0x21524edc50d1901 0x11e445748558102 0x122e244848a915f 0x326234cc38f0d31) (w 0x241a510c4610082 0x30a2550c6330c6e 0x15fc2384ac983b2 0x1ba42f84ae58af2)))))))) (q (q (q (q (q (q (q (w 0x322a590c5dd0396 0x4544e34b6b803a 0x2db657d8cf6822b 0x21125bac62b1641) (w 0x18d45d2c8bb1c36 0x2f8637282f89767 0xbea5ffc7f10d11 0x1467f4c0983a2)) (q (w 0x19c416586ae9827 0x313624d87289853 0x28f428d8d5d15c9 0xf2263cc0050dd6) (w 0x1b7401a8a9b00fa 0x3206203860e98fb 0x242c6254c858bba 0x1c4437f86de9897))) (q (q (w 0x19c41b187289917 0x9bc6d38b569933 0x312c2d78a0d0d26 0x85c4a587210cde) (w 0x173a485c7111216 0x2bc2674c4f30aae 0x1462578c5b30aa6 0x21f267ac6c30d62)) (q (w 0x60c19346b18d62 0x8ba09dc70d0276 0x21da43ec07d0402 0x4c08c4cf78c6e) (w 0x143c2a44cff8032 0x1d9c07d4d398dfa 0x75a6bec0050e8a 0x4346734da3849e)))) (q (q (q (w 0x3766080812c9b7b 0x34060888d011b69 0x4ce2ac81b50265 0x8a2703c2df1715) (w 0x294c4a78e13852e 0xf14293465d8cba 0x38661fc85269c2f 0x38862ce859711f1)) (q (w 0xebc11481fd1569 0x1b7470b807d0252 0x44431281e1060a 0x13ec3554e259c0e) (w 0x294c23c847f0cb6 0x6c41d7822903fa 0x385c03e81290cba 0x44418286dd05c6))) (q (q (w 0x11e61a4855b1c0e 0xc2a23fc3591231 0x294c5c98e1703fa 0x4a41d58e0708fe) (w 0x11dc70c447f8222 0x19762868d65028e 0x156c703811108fe 0x11fe71283570692)) (q (w 0x19740888c7d1c2d 0x389423c847f00fa 0x381c088834906ae 0xd2608889bd0ab6) (w 0x272a23cc5dd11f9 0x1f4097447f870e 0x294e1a481110cbb 0x2e625c9c6dd0a45))))) (q (q (q (q (w 0x444703834914a6 0x64c0cb88048693 0x17b412c866694a7 0x2e6636186b30be2) (w 0x15222f9c5f30ba5 0x175263ec6fd0b66 0x152c2904d6589da 0x385e03285409c0f)) (q (w 0x2ab270cc0610a81 0x1cb2556c701083e 0x10522cfc7090b3e 0x19dc3904e258f76) (w 0x38c636c85269c5f 0x38ce2e584890b91 0x2a92521c0051485 0x145614aa5800a))) (q (q (w 0x24ce00289329587 0x2df2508c0051421 0x143a24b7d800a 0x4600280108e8b) (w 0x283a3a4c0050e91 0x143a94a0f800a 0x1d2e002874a8ea7 0x1e323a8c0050ea1)) (q (w 0x143c7478d800a 0x1e2e002878a8f1f 0x9023a7c0050e9d 0x145c24241800a) (w 0x30560028c14970b 0x265263ac00518e9 0x146374995800a 0x2ff60028bfc98df)))) (q (q (q (w 0x232a618c0051861 0x146ae48cb800a 0x35762658994800b 0x8c235dc6bb14bd) (w 0x2b0a52fc07d0402 0x1e643eb4e35839e 0x374a71cce2b1c6f 0x18fc61c4e3b86f6)) (q (w 0x1d443c181f69873 0x265271ec0db181a 0x38cc71fcbf7055a 0x2bc0c54e418b96) (w 0x391608e85329c87 0x187a723c92f0621 0x39262f082030c82 0x392e47781cb10d5))) (q (q (w 0x393646c84d3103d 0x2c842f7848f0ccd 0x393e0e586e90bba 0x1b5c728c1fb0621) (w 0x394e3938d3d0d96 0x1c5418881fb0495 0x394a72ac6cb0dae 0x97c3544e538cd2)) (q (w 0x1d143ab4e5784d6 0x7543a887788eaf 0x1e2c3c081f69cb3 0x39762d287329cb7) (w 0x1b2460a85671ba1 0x1f142ca8732982b 0x6c40147c58d92 0x2406480801d002e)))))) (q (q (q (q (q (w 0x374633784e90d49 0x150a72fc75308e1 0x398e2888e618e0a 0x13cc732c6690d5d) (w 0x39a60e582fa9ccf 0x1c8270ece1d14c9 0x1bc448a4e6b8dae 0x154c2ec4e6d8dde)) (q (w 0x9bc0b74e6f836a 0x29343104e7184e2 0x39d670c812a9ce7 0x39de36e86cf061d) (w 0xbdc17c802b1cb1 0x1694200852e9cb3 0x140dd45a58dde 0xda273cc4070812))) (q (q (w 0xbda73dc2430492 0x188a73ec6e5039e 0x81638082050856 0x35f273fc55513f9) (w 0x1bdc4ee4d7d81b6 0x2dc40fd8a249d03 0x12642e84a258616 0x353e3758d4e9d07)) (q (w 0x358a742c3cf1cbd 0x156c2944d638e06 0xfae1f5810f1d0f 0x10ba724c7031c91) (w 0x1edc20a442f80c2 0x16744804e898f82 0x3a362c085cc9d17 0x4ca747c59d0b89)))) (q (q (q (w 0x6dc2ec4133821e 0x3a4e37d873c9d23 0x17ea712c7531c49 0x4a274ac5fd17ca) (w 0x40c1e34e97820e 0x3a6e0c88a089d33 0xe7a74ec103025d 0x38c1e34e9f86f6)) (q (w 0xa8450540e38082 0x41c07f83c69d43 0x3402751c1a50256 0x19843904d0185be) (w 0x1424703465b8cb6 0x27864f085428cc3 0x149a703c33d1cf9 0xbcc28e4af795ee))) (q (q (w 0x3a9608d87529cfb 0xb7c1884ea788e2 0x3aae01581d29d53 0x3ab612a825b0bdd) (w 0x3abe19b833d0f1d 0x2842758c08b08c5 0x1eea759c2d905b6 0x15547584eb58ea6)) (q (w 0x3ade1e98b209d63 0x1ca75cc1c90445 0x363428c47578eae 0x1c144f04d8d89fe) (w 0x1514669812a93c3 0x3aee508821c99a7 0x151275ec195074d 0x152c5974ebf80ca))))) (q (q (q (q (w 0x1af454b4ec18a12 0x3b1603284309d87 0xbd2763c7510f05 0x42c0964ec98386) (w 0x3b3603b81309d97 0x7aa767c4fd0a31 0xcd417c4ed1807e 0x3b560f884829da7)) (q (w 0x32d62f88cb50bd9 0x3b5e2cc86810e59 0x3b660e382a90445 0x3b6e0e683db0be1) (w 0x3b760fa84111c01 0x317a76fc02b0be1 0x5cc2b74c5f86ea 0x13d627a85d082e7))) (q (q (w 0x17322e8c2d9064d 0xdc41d04ee18afe 0xde41ba878c9dc7 0x3b9e0cd83a09dcb) (w 0x11c232dc65b1231 0x5ec1d04919895e 0x13e43554ee9830a 0xa8c7198d5c9dd7)) (q (w 0x13246874d5d8552 0x3bbe0848aea9ddb 0x1842778c3d31175 0x12a44ca4ef38d7a) (w 0x3bde03784449deb 0x172a77ccd190b95 0xb5c6334efb94a6 0x4ba77ec2f7043a)))) (q (q (q (w 0x15546ad4eff821e 0xf4c3588a2c9e03 0x1fa43334a2d8396 0x214426689949e07) (w 0x3c1e32581ee9e0b 0x3532784c0850251 0x69c7654f0b8aaa 0x25961e989649d97)) (q (w 0x28aa786c1a11ae5 0x1d2a787cd4f0d8e 0x1641104f1181f2 0x3b92789c415009e) (w 0x35f278ac3a70682 0x24942978f1780ae 0x3c6600384ff0de6 0x73601181cd0445))) (q (q (w 0x2c2a78dc02f0445 0x3b9472e4eb59d6a 0xef41ef8a150f5e 0xc7c18c839e9e3b) (w 0xc8c2b74f1f85ba 0xf6461b85169e43 0x8fc3c486c8986f 0x1bfc485423f8cb2)) (q (w 0x1e2647d890d121e 0x2aec70084af0d11 0x1fdc5fd884d0426 0x1b22485cc0f0fda) (w 0x71c5614f238ace 0x161a792cabb043a 0x161a793c7990fae 0x2c2c2974f2988da))))))) (q (q (q (q (q (q (w 0x3cb632b823e9e57 0x172425285790f81 0x1bcc2e5852f1c66 0x122c2e64f2f89fe) (w 0xd646244f3195ca 0x1b0479082dc9893 0x20fc59e88289e43 0xc7e18f82dc9e67)) (q (w 0x87c111827703f1 0x3cde02c821e9e6b 0x167a79cc359176d 0x1f442c34f3b8de6) (w 0x75c11c82dc9e7b 0x1c9c383872c9e7f 0x37066e0890e9e83 0x75c110823503f1))) (q (q (w 0x3cd27a1cf351b46 0x1c4441f4f458f0a 0x3d1e4c68ccb06ca 0x3d0a7a4c70f0d91) (w 0x1d243a8877f0ef2 0x247c6e0883e9e97 0x87c6d182209b83 0x9421d8c129e9b)) (q (w 0x1c0c37f89149e9f 0x3c541d24f518622 0x3d4e61a8f1598de 0x72c7aac33f05e9) (w 0x3d6630687329eaf 0x161a7adc01d1091 0x10344ca446f88de 0x3d7e12f81ea9ebb)))) (q (q (q (w 0x3d8619e81cf05e9 0x264439985671231 0x3d8e3a889199dca 0x1fe27b2c2350689) (w 0x5bc03f8b5f060e 0x4246248d690256 0x20a445289770352 0x21e4183c89b112a)) (q (w 0x17942b3857d152e 0x3b647724b5f87a6 0x66c0ab8073073e 0x1ef43ae8c6f1ea6) (w 0x55e61a800708e2 0x1c0c18983711cb9 0x14bc206889f095e 0x1d4c23884ff0de6))) (q (q (w 0x14bc02b80070236 0x3d9e1ed84ff0de6 0x1c3ca81571e79 0x7e40e3821c82af) (w 0x30d43c1891918de 0x12bc1bd8e5c9233 0x12347b3815782ae 0x13fc379852f00ae)) (q (w 0x3cf61e983db124a 0x2d7c79e815710f1 0x14bc02b8519091a 0xf4c1ed89250de6) (w 0x55e37184ff0a36 0x1d443a9890b1e3d 0x2d7e2ee86c901be 0x8d413f8347073d))))) (q (q (q (q (w 0xabc10e81f90476 0x1d742f48f3500e6 0x1eec364879d0f0a 0x389420a80df0f6a) (w 0x1e7602b800716be 0xc1c24686f30a5e 0x5c7ad43078bca 0x17cc2ec8ad31b22)) (q (w 0x2904413855d0352 0x159c2be8307110a 0x13fc371846d0ac2 0xf4c1ed85e5124a) (w 0x1c75343078cb6 0x21341098aba96bf 0x2d7a5f9cbf30d12 0xf6c02b8519091a))) (q (q (w 0x2d7e37184ff0a36 0x2294453895f166d 0x284c5db4d918cb6 0x196c48a8703164a) (w 0x3cf632d8b369e3f 0x3d6e32184f308b5 0x257c79e4f678aba 0xe7278fcf1f1ed3)) (q (w 0x62c09b815118de 0xdc43e885870322 0x46c18987510e8a 0x3c7c489891f0df6) (w 0x15c24680071b22 0x249427f86f30a5e 0x12c418383db0bca 0x146c1838b5f081a)))) (q (q (q (w 0x24940ab86e30a32 0x54627f86f30a5e 0xffc2068f5b1111 0x2214520855d1d4e) (w 0x12341e6800702a2 0x2494379852f00ae 0x55c18383db0bca 0x13fc37185190a36)) (q (w 0x55e03f87fa82a3 0x331409681310202 0x6d479c87430aba 0xc1c79c8902860f) (w 0x27444c54b5f8bca 0x2d7c4428a411d4f 0x2eb25afc3930bca 0x5421abc10906ae))) (q (q (w 0x1b8c27f851b16be 0x37c008823e82a3 0x54432c86570d92 0x1b8c28d800707b6) (w 0x13fc379852f00ae 0x18243644151924a 0x11b42b3859f082a 0x3d0c0cd8072847f)) (q (w 0x28542c3840d1ea6 0x1dec3ae87d5047e 0x1ebc3d5877d0f66 0xf7c06f87a90f62) (w 0x15c24680071826 0x3d0a20ac6f30a5e 0x1e543e087770f02 0x19a432486ae8b3f)))))) (q (q (q (q (q (w 0x87430681f88f67 0x2d7e08d8c128fab 0x1e147a14f39800e 0x10ec203859e9ed7) (w 0x4244e34f6d8802 0x15f47b8c8291edf 0x10ec203859f10f2 0x12344528b5f0802)) (q (w 0x1ddc7b54f7380ae 0x10527b5c1bd0376 0x1c54b85671eda 0x1bcc2978057091a) (w 0x249400386e31ee6 0x105627f86f30a5e 0xdc43818f59113d 0x7c416f830b0622))) (q (q (w 0x1bcc29788791edb 0x8fc7ae4f7389fe 0x1dfc3c5878703f2 0xaa463787b90482) (w 0x87c13b8f73186a 0xf54012802f0446 0x1c37184150006 0x1bcc2978057091a)) (q (w 0x3ce211fc92509fe 0x167a20ac057091a 0x37c7b586c90ace 0x10ec203859f9e96) (w 0x1c27f84150802 0x21e220ac057091a 0x279c6e047879b22 0x223c4a888869e73)))) (q (q (q (w 0xb5c79c4f5d911a 0x3ce62b3857d0d92 0x64455283730315 0x1f443b28587015e) (w 0x1c3ca8471132a 0x182c7a281ba8ecb 0x4dc0c541bb843e 0x9042c3819106e6)) (q (w 0x103479a877f0fa6 0x6ec79c87650962 0x7c413b805709fe 0x88c15482af043e) (w 0x9401787871eba 0x123449286e3082a 0x8fc27f86f30a5e 0xf542008e5e847f))) (q (q (w 0x146411f851a882b 0x8fe0a884ff0dc6 0x1b243bd860b1e99 0xf7c06f85670f62) (w 0x15c2468c13142a 0xee45a88ab48ecb 0xd644c64b51836a 0x2d465a888fb1206)) (q (w 0x2d444428ea710fd 0x2d4601782230542 0xe4c49286e30eca 0x1bcc297840d080e) (w 0x182479d476589fe 0x285406f85670d92 0x10343b280251e9e 0x15c24686e3080e))))) (q (q (q (q (w 0x249427f86f30a5e 0x1df43bd8f428ecb 0x2d441ef87a90f62 0x10042cf4b518726) (w 0x1bcc3718b5107aa 0x2d4602b848d09fe 0x2d44753c11b1e9d 0x14bc02b848d0eca)) (q (w 0x1d9649284ff0de6 0xc4448f86cb134d 0x223a5a8c2df167a 0x1d125a8cb511c0a) (w 0xbc6d187770236 0x15c0038221043e 0x1c5a881f11d4e 0xee2753c057091a))) (q (q (w 0x1d947534f3986b2 0x13fc379852f000e 0x146428d823f124a 0x8fe0a884ff0dc6) (w 0x246c3b2c951122d 0x8fc48486f31866 0x1d4c7b1415182a2 0x3a9e7b888a4847f)) (q (w 0x12bc2e583991cb9 0x30d41518995094a 0x10340f989949e8b 0x115622a878a9ec7) (w 0x3a242578e5d06f2 0x3b647a282211ec6 0x14bc02b8ea7186a 0x15e449284ff0de6)))) (q (q (q (w 0xaa47a24f6b8b02 0x3ab46f080729e8b 0x3c945728f630eba 0x1bcc37185dd081a) (w 0x24626f0c579000e 0xde4039875d0eb6 0x12bc2e58e5d0342 0x3d146f08e89094a)) (q (w 0x14bc02b8ea7186a 0x15e449284ff0de6 0x1d6e0038f6b0b02 0xdc43aec6db0629) (w 0x1c0c3218e5d0c46 0x3d8c7448889095e 0x123476c822103e2 0x1bcc297805707fe))) (q (q (w 0x31444054919986a 0x222425285cb0342 0x24640348de11d12 0x21e45208c351e8a) (w 0x12341e680070eb6 0x1bcc297805707fe 0x17942bc892509fe 0x2fca3adc3d307b6)) (q (w 0xa8c3de8e890fea 0x2fce7b7883e9233 0x2464628c4a51a1d 0xfea6f0c0070de6) (w 0x1ef43ce870f063a 0x37841fdcc51000e 0x1c3e02b86f31d4e 0x1c3a3cec31d0d91)))))))))) (q (q (q (q (q (w 0x1bcc297848d0dc6 0x16042bc892509fe 0x1c3e3ad83d307b6 0x22c27b8c4f1111) (w 0xabc48c880b1246 0xfea48cc3ff0de6 0x21e452089190de6 0xf6c1e9875b0e1e)) (q (w 0xf3400386e30bca 0x1bcc2978057091a 0x16042bc892509fe 0x100421d859e87f7) (w 0x123427f8b6307aa 0x3d14505459f80ae 0x1d6e0128f1a8e1f 0x14bc24685790e1d))) (q (q (w 0x1c3e00384ff0de6 0x1c3c48ccea710f1 0x370c453470f8b02 0x21e444e88a51052) (w 0x88c15784d6989f 0x1f24012802f1a1e 0x12340038795142a 0x313c62887c98af2)) (q (w 0x1b8c1fd859f0e1e 0x13fc379852f000e 0x2b921fdc581124a 0x20e2387c0571d4a) (w 0x6341b883571652 0x129425785cb1cba 0x13fc297870f1246 0x3d02627c5e50b02)))) (q (q (q (w 0xdc41d887c304ca 0x248c25788891cba 0x69c27f852f0e1e 0x22342c0882706be) (w 0x1bcc0038c4f0cb6 0x69c1ab4265924a 0x1c3e1c4830e86af 0xd5c41e895d107d)) (q (w 0x223c68d882686af 0x9941ab8c4f911a 0xfec2c085e507b6 0x14bc02b8b5e84cb) (w 0x18347444b5f800e 0xc2c1b88733095e 0x94017821f03e2 0x14bc02b800716be))) (q (q (w 0xb7c4944b5f8de6 0x313c2c083931e66 0xfec132859f16be 0x14bc49280070dc6) (w 0x15e424684ff0de6 0x3dbc41d42658b02 0x1604132888b122e 0x1b8c28c851b02a2)) (q (w 0xd5c753415189fe 0xd5e59e891e84cb 0x188a1fdc65b164d 0x264c1da459f841a) (w 0x315c18749938e4a 0x92a593c6cb0e0e 0x196c1878383070e 0x30b43318bd296bf))))) (q (q (w 0x161472f4bd38e52 0x88a616c0f50afa 0x227a627c0230056 0x2cec6168703081a) (w 0x228407580071d4e 0x14bc02b815101b6 0x1cac49284ff0de6 0x3cd41bd8f589b87)) (q (w 0xa8c154878b0f02 0x8c0158c4f043e 0x56c5b94de180ae 0x30d46f08d7d02aa) (w 0x5440038dc31866 0x13fc379852f00ae 0xdc3924a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,139101979811997),(6,747667365320114270),(7,222108194734179),(8,1805979735667294212),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(81,65894021054729772913016965),(113,896324638145159302),(138,139102516584605),(153,1013427027099844741),(157,3357577669831729274895),(168,415979288739577498482359214100),(171,1135017616814973060),(181,65893393982526506971316364),(185,36875705900513246224834593),(221,257521754969624567618824372230),(222,213861857525859),(223,99515802632276),(224,125908511531209),(230,3837377657284981858309),(233,10773132750418941878276),(234,10773348923201055662084),(235,10773348927599370608644),(251,1324083581899038726),(252,1324114368627269638),(258,8560329705974398263431),(267,1148557009711014095),(283,12148088965),(286,118761551274131),(287,1416241615450584450150274533054819426436694020),(288,1769972931565568044),(291,8781695134059420057773),(306,8412530541511542571036),(313,76471494859125663271723153),(330,1148544913942175945),(344,11215841098488600633360),(355,1053948428294553745),(366,1819486138784964626),(378,32988905898004),(382,900801844728102964),(384,1031427681311695017),(387,68917073622161277416284229),(389,1556646),(393,16510337205),(399,1819488887564034066),(420,1008923427472842921),(421,1053948428361777309),(423,1053946228801650845),(425,1139539361270186141),(427,138551418593406),(432,125906229502109),(437,1135012671898681519),(439,1135011022027219100),(446,572024230804963387),(450,1148546560793501868),(468,1148557008905445536),(477,80273342496835),(481,125908377215123),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(494,11953868503918762827780),(495,11953940561512800755716),(496,11953940565911115702276),(501,14295834757),(507,954875284611965060),(508,1026932878649892996),(509,139105066721452),(510,1026937276964839556),(521,127008023060627),(522,144294679154210597108698960016868626284550),(523,12027736550504854511622),(534,1035945575865450695),(535,963883583378350217),(536,1035941177416278150),(537,16616891588725547927190913084222046212),(538,1035945575865442438),(549,8412688185644134318228),(551,12148048020),(554,32040297616812779986280454),(556,127008694149255),(567,12839415813244776448028),(568,15053020595190753755202),(570,112709740839044),(572,1035951066376331360),(573,113809252466820),(575,12953444521),(576,120406322233476),(577,60480052568102),(581,468429892288651341),(634,8302034751047320469649),(654,50583239688212),(655,53330676514864),(658,954875284611965093),(664,51682885550102),(667,108313439240333),(672,122060287959238),(675,1013428677844263113),(693,522469789684899860),(711,572010485097168925),(719,9076843046387410583687),(722,572004986935435337),(744,4501284810151336255514),(749,8375344284202294607908),(751,140203236540585),(753,15436906723),(761,123709555335328),(779,1062976519612530855),(784,1071984270166769830),(786,125906229469331),(813,235),(814,118758598410375),(815,8560262142083443769477),(816,123709488275652),(818,200118431940684),(819,200118431744044),(830,1135037413527748780),(835,1648378493358686254),(836,1648386740299874350),(844,140203236270255),(846,1144045712428351662),(856,54429382639636),(858,4538421516870707871780),(861,69825297104947),(886,118761685950662),(903,140204242903218),(910,1144052860663316666),(921,69826371108926),(922,118761685516423),(928,140203706269886),(929,1135032463845400645),(930,1751936540138848260),(931,76168082542343524180443156),(932,1769950938648330244),(933,1787965337157812228),(934,8412616103304641421340),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,945855437886095507),(939,21763099804354644795244548),(941,468412297619251205),(942,135255165485222),(945,3318031),(946,17114636395),(948,3252501),(949,3252503),(952,3318043),(953,3350811),(957,3350821),(958,3186983),(960,3252519),(962,3350823),(963,105561572507700),(964,125352782102624),(965,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(969,3350833),(970,14352044320389790793794),(971,14499618272979467206722),(972,14794766178158820032578),(974,35667591764654508822978610),(976,16980475965),(977,3350845),(979,9335083889386932551716),(981,3252549),(982,3285317),(983,3318085),(985,1139536613766406320),(987,3252551),(988,3318087),(990,14942340130748496445506),(991,125909182521477),(992,14610298737421724516418),(993,128658364154028),(994,4460309672259348557865147680062196824651808818),(995,1837537925454839866),(996,1182081069604079708228341035570928116667260969),(998,10884011393588319059984),(1001,3219805),(1002,5963303277597003422898418415337478),(1004,3318109),(1006,80273342496875),(1007,116010624778388),(1008,756685010740740136),(1009,1026900988382969956),(1011,900800198816596040),(1017,954843394345042004),(1020,864771401797632064),(1021,138548264091780),(1022,1143994578694602878),(1023,963850593599782998),(1024,1035908187637710950),(1025,1008886589873487968),(1027,118209446748295),(1031,810740302977540228),(1032,657604719426961424),(1041,127005338443912),(1045,125906229469332),(1046,1139531116745236680),(1056,1108012515215138985),(1057,1013427027636813958),(1058,3984965149812410720297),(1059,9372008966515296960686),(1060,810728206269186100),(1061,9408969986663605567636),(1062,59380540940324),(1063,118761685827750),(1064,4362461201),(1065,8634107674520226177159),(1066,8523422693281852891271),(1067,382843355748802580),(1068,1148557009107108071),(1069,972894629648187524),(1070,1148557008905683125),(1074,981901280825409620),(1086,127554691563655),(1097,3984965149811403989012),(1105,981897982156210240),(1109,9408979012007151444116),(1111,1148544912331448513),(1113,3984965149814021595204),(1115,35062686146492527439945764),(1117,3837377668281373466665),(1118,123705595429000),(1119,4058752127208035762198),(1120,140203437596829),(1121,1134992872366907445),(1123,125357748199465),(1125,19275956037725488262696618093675855876),(1139,4685936918815998386255),(1146,981902380337037398),(1152,1008926177124515936),(1157,8275535114846930514124937401606185),(1164,105557411659804),(1166,1144034165945630846),(1168,4353895523839958990921),(1169,463924093772251215),(1170,51682885672982),(1171,69825297276990),(1172,106115020243101),(1173,9408812373322977894601),(1174,463922444504735766),(1175,1071984270166614182),(1176,140203706269907),(1177,19275956037725488262696618095085256710),(1178,8043501078399339872396),(1179,51682885394454),(1180,1139540462594072724),(1181,17114833132),(1182,50583374045204),(1183,1148539965267435730),(1184,7969952817076222886035),(1185,130304208306228),(1186,130306355789908),(1187,16980566252),(1188,4353927054535982620742),(1189,17114833084),(1190,118761551708341),(1191,1053948428160475305),(1192,17114833125),(1193,1148557006086111296),(1194,105561572802624),(1195,92367433269288),(1196,274854729019115366590001463342),(1197,123709958062281),(1198,140204712665269),(1199,140204712566957),(1200,119303454752840),(1201,119303454769224),(1202,35062686146501874832449572),(1203,1139538264443338948),(1204,977386677893398592),(1205,8707894651363880632489),(1206,127008023134409),(1207,4686004479957704302662),(1208,9335097462319832539309),(1209,9335115479467456536733),(1210,972894631594926281),(1211,977386678698704960),(1212,1144033610820223048),(1213,140204713017532),(1214,999917878962102407),(1215,1148541614467653767),(1216,1026943867390058592),(1217,81919253839900),(1218,135802303979668),(1219,1148546562739552428),(1220,106115489931424),(1221,15101141152),(1222,16980418748),(1223,1143996227424780340),(1224,69827176415294),(1225,76471679380602446586757214),(1226,262470492037476332793191841836),(1227,1148549312323993772),(1228,382851052867067933),(1229,117110606307475),(1230,106115624304809),(1231,968384434159108228),(1232,846776247359185044),(1233,1148547662922252463),(1234,16510238783),(1235,139104999710901),(1236,16980590653),(1237,118761685950612),(1238,17114316978),(1239,8560185559446818193543),(1240,12752068743),(1241,47834460618772),(1242,891805644482478215),(1243,4280113054991763529764),(1244,139104999612573),(1245,1139539361203101870),(1246,12617949332),(1247,8560262140434176327816),(1248,1053947328648847525),(1249,16980222140),(1250,1040442028197224580),(1251,139100368904340),(1252,140204712976574),(1253,12752117929),(1254,806208108530794516),(1255,140203437580460),(1256,810736450055700532),(1257,954851638131720256),(1258,4280113056093489889316),(1259,88521222914112),(1260,16980082797),(1261,118761551470739),(1262,572022030372397118),(1263,1139541563179573456),(1264,122060287959206),(1265,1139532766213980314),(1266,1139541563179573424),(1267,17114218662),(1268,522464290582978580),(1269,1040442026653720711),(1270,1144045712428294318),(1271,1044930232648499336),(1272,1139538263033618601),(1273,14429864102),(1274,1071967223843987592),(1275,905329639316308104),(1276,139101174366365),(1277,454896551270359060),(1278,972888031169249425),(1279,118760745992337),(1280,1139538264174731440),(1281,972888031169323141),(1282,8560320698775009566884),(1283,522463190534496276),(1284,69823350833184),(1285,69825498456112),(1286,1148557009711120606),(1287,262468981064678267941168398340),(1288,2150190453584585897409895756611588),(1289,1139539361270243502),(1290,2150183033198643116711202311913476),(1291,572010484829143110),(1292,9335097462319832735940),(1293,9335097462319832735908),(1294,69825498578976),(1295,4280131071041755308100),(1296,574473094970082794893888102536),(1297,3837377660034230853670),(1298,1148546560592019625),(1299,127006345150630),(1300,9335160511064878760114),(1301,436895898602479645),(1302,3726625148993387438100),(1303,128655813771421),(1304,8412616123095850721344),(1305,126457998540934),(1306,130857454665901),(1307,76171108339870595209101516),(1308,140204578291884),(1309,97311141625888),(1310,454914145604223049),(1311,4280059002999135305748),(1312,8412616116498780954676),(1313,2576168112700570624422407651729452),(1314,8449581680390435315848),(1315,591805464962424588981524570308),(1316,12617949348),(1317,2398355985747239239697),(1318,8634116660276118233255),(1319,860257356004376686),(1320,125906699329709),(1321,85771571437601),(1322,382843355278901268),(1323,99517749108884),(1324,6936696433976766767237),(1325,9335097462319832473764),(1326,887272903971323924),(1327,127555161366663),(1328,4280081520999218651204),(1329,436900846605959197),(1330,1148557009711120574),(1331,8560320698775009263749),(1332,139101174210609),(1333,62870636653085369849487502),(1334,16510337075),(1335,7674624745369370738828),(1336,9371909852130196578344),(1337,1126035161941188755),(1338,1040437078246555688),(1339,88517196365904),(1340,436896998315434013),(1341,1134992874514653269),(1342,7674566190327676371077),(1343,76773873955536453938405523),(1344,69825498677277),(1345,564561111289186329257218555968),(1346,122060287959253),(1347,396175875257396130599045505092),(1348,9298023808193998979227),(1349,1013420428419661972),(1350,292766963879641105),(1351,76169411045732989051043988),(1352,118761550553109),(1353,8302007728900203405472),(1354,572024230804963393),(1355,69827176357953),(1356,4280131071041755045924),(1357,8412530547011919970441),(1358,1148544912331448496),(1359,13825794191),(1360,126459138875433),(1361,139100369068205),(1362,262466865186185465618499870747),(1363,8302007721203018006664),(1364,139650863194285),(1365,74357239914028594649227462),(1366,8523409192380991725769),(1367,118761685827731),(1368,1148555359034204353),(1369,1031443076219551949),(1370,106115557138606),(1371,454910297112084500),(1372,68916151280401209981665300),(1373,4353927054535982620710),(1374,1026924081684324520),(1375,135253286338695),(1376,6936754985170774499476),(1377,314470321470415540720478142508),(1378,35667149065321336745304102),(1379,1139534415078531240),(1380,1139516820744937641),(1381,8597223188624259563698),(1382,118758464290951),(1383,1148546560793419936),(1384,1053948427489247389),(1385,1013428677173125280),(1386,564555063856052548669203185684),(1387,1013431976446255264),(1388,8302007728900270579872),(1389,1013428677844263072),(1390,139654889914463),(1391,463918595878494230),(1392,16510238759),(1393,14496825477),(1394,123314344747336099095494722),(1395,76471494881612320024969284),(1396,128655814000800),(1397,8265105231901711663252),(1398,463926292795432998),(1399,8818075149170713051206),(1400,140202833797265),(1401,106114684674208),(1402,140200686010534),(1403,527425930801860485694884692004),(1404,9076843046387409870919),(1405,126457259827241),(1406,139105000005820),(1407,123709487841416),(1408,292763116058705949),(1409,1139516820744831124),(1410,15503630511),(1411,124807187701924),(1412,76170776109298042581254292),(1413,12027736547755672788998),(1414,9335065929974206136480),(1415,1067447680156934276),(1416,1148541614534877382),(1417,1040457422433992870),(1418,3837283095438514528273),(1419,15503605895),(1420,35667370430758768689618982),(1421,1144019871287713966),(1422,1031423832416747653),(1423,1148555360443285615),(1424,3837386693623106936873),(1425,140204712542383),(1426,16510263471),(1427,1130501371528659038),(1428,15503704245),(1429,896281203341713490),(1430,9408911461862038323398),(1431,1148541614534877394),(1432,1359935),(1433,516135),(1434,8486367012868504215616),(1435,140203437498540),(1436,468430992873930790),(1437,1144049558168707220),(1438,17114341557),(1439,1148557008905412789),(1440,1148546563343655089),(1441,7859218307238809895077),(1442,972895731106521223),(1443,8523409190730717511816),(1444,1139539361538744494),(1445,1044962122311188646),(1446,1148553160883159219),(1447,9076870068535266418886),(1448,106114013184052),(1449,7969952822021810364549),(1450,1044962122311188649),(1451,1148553159809417388),(1452,92919471177863),(1453,1130533264211607716),(1454,1139540463466348708),(1455,135252883685548),(1456,123709488226505),(1457,463922444504809545),(1458,76473007636265341965115548),(1459,1071984270032773325),(1460,9408893443614701092999),(1461,8634058124478226407589),(1462,126457260343401),(1463,99516809379987),(1464,140203437473964),(1465,69823350931488),(1466,463926291520200745),(1467,8302007721203017785480),(1468,571992890360987677),(1469,15302557813),(1470,157908300264026684373581145366796356141092),(1471,8486403092793753395252),(1472,1148547662922703024),(1473,1148547662855143593),(1474,982960057972650308992139182084),(1475,14942340133497879494722),(1476,9371972920119111884869),(1477,959366238378991749),(1478,99517144924293),(1479,1144039663100477545),(1480,1026937276695650388),(1481,118761551454356),(1482,123709958062287),(1483,140202833805519),(1484,13429698115552707969092),(1485,15302295669),(1486,1026930678283706420),(1487,138553767559273),(1488,1148546563343458440),(1489,1148544910586355878),(1490,9334520931188180688937),(1491,140203236565161),(1492,454896551270432809),(1493,117112082432069),(1494,68915708509049480019157140),(1495,6087948019062310453316),(1496,56826191711672146827321412),(1497,9334507404996135788585),(1498,1148557009710989502),(1499,1139536062668251304),(1500,69825498677280),(1501,1130538760897487046),(1502,53332421550112),(1503,1148555360442638431),(1504,139105000063037),(1505,1148545463832068262),(1506,522470889196527684),(1507,572010485097603104),(1508,1148557008100319422),(1509,495453140528414790),(1510,16980082875),(1511,292760367078309917),(1512,65289669037080275546341511),(1513,626454486070312257876531126340),(1514,128655813984433),(1515,69826908004411),(1516,123709488275604),(1517,53331616145440),(1518,118761551708181),(1519,118211795820692),(1520,32988906012692),(1521,572024230804594735),(1522,887308094182588581),(1523,572022030170726447),(1524,752705931634138946563052240912),(1525,71334297995501146074955838),(1526,17614238548355979832402798062946484240),(1527,4021795574921199894572),(1528,4021795576570601553969),(1529,1144053405720756252),(1530,35062833733974056664997893),(1531,262470492148165809933201719312),(1532,1040453574143418569),(1533,200118431744049),(1534,25390246441303524251942918),(1535,1783494729120989230),(1536,522476387627212836),(1537,7379562373944026071057),(1538,1139542110049312935),(1539,36876591452321773685194802),(1540,4280099517803394138117),(1541,14942227534160608165904),(1542,4353900032388126400519),(1543,4353900032388327940143),(1544,4280131071041889673252),(1545,247610980104290664207699984388),(1546,6328041973976251728512961566516774159148225327319818633789444),(1547,35667149065323536305479753),(1548,35667149065323536439697440),(1549,106115557138460),(1550,139101174407316),(1551,11953868506667541897220),(1552,1148545463832150192),(1553,4280131071041889673284),(1554,76473191982101192137539732),(1555,980480551227314684194674253890),(1556,1139538263033618577),(1557,4280113054993441464356),(1558,2150165700526935801809428260470790),(1559,4021809092317285990449),(1560,4021732513529488326700),(1561,69826908086366),(1562,69825297129531),(1563,35062686146509021792321613),(1564,9076870067985376272585),(1565,1148544913740849353),(1566,118211795779732),(1567,19647221428669554555518988),(1568,103908211408928),(1569,1139548157496533024),(1570,38387748641262869798314016),(1571,436900846203305999),(1572,1139514621720789020),(1573,1026940575633997924),(1574,139101979844796),(1575,468400752277233669),(1576,436896997912928321),(1577,53332622876701),(1578,1148544913002537129),(1579,860257356004376670),(1580,1144030860094988372),(1581,14497128581),(1582,522476387627212868),(1583,572022031244599355),(1584,727944410248868925175312482310),(1585,140204712624301),(1586,69825498619933),(1587,135252682358823),(1588,70730204196258027646017668),(1589,1837529677708247086),(1590,12064648055249806393410),(1591,14905446628855839596585),(1592,571992890025566240),(1593,1108013067185963183),(1594,21103644601263457654040081686669410348),(1595,1148544913472413897),(1596,144296507045528899218114112860379381407750),(1597,522468140417458244),(1598,1148541614467727558),(1599,8523368657784785150088),(1600,35667370430758769427931209),(1601,139654888955999),(1602,35667370430758769629257801),(1603,139104999669933),(1604,9335178529859219923118),(1605,1148557008368713906),(1606,70730573144651400432124101),(1607,436900845800652817),(1608,7822068058931142991945),(1609,9408979016953410085045),(1610,138000857333908),(1611,7674633752568625479820),(1612,16980025517),(1613,8560262138234951311495),(1614,8818075149170713075750),(1615,7564011834922329342097),(1616,1148555360443285679),(1617,17114833101),(1618,8634035592734449189021),(1619,3837359659931050475552),(1620,35667149065325183559393312),(1621,1067478469435760772),(1622,12027664488512367419431),(1623,4353900032388126875727),(1624,99517748903973),(1625,127008962560169),(1626,5922750837791199965689772211765252),(1627,140200484135007),(1628,515044718053547161499015979150),(1629,436900846606229533),(1630,553999385324347465),(1631,8302034751047723458720),(1632,1035950524204638342),(1633,65289410665551508943175720),(1634,972888032578633861),(1635,1148557009174216876),(1636,122604070322238),(1637,16980590821),(1638,9372053980518385336494),(1639,139103925969056),(1640,3837377677628094857224),(1641,4990042280206309504228332823380116),(1642,609136020865042665328319463561),(1643,1044961021390258340),(1644,1044961021591658672),(1645,1108004267535532167),(1646,554007631661555734),(1647,8744279165676485886020),(1648,9408979023553231331518),(1649,12752117895),(1650,58336869627547496718442536),(1651,972865490375549061),(1652,123709958037705),(1653,950370032092782724),(1654,6678527591384127406120),(1655,1035950523265114246),(1656,74357424381469331744686214),(1657,1004356048922083357),(1658,54432000286740),(1659,1144006672785416293),(1660,572010484694515741),(1661,51682885648406),(1662,8560194582591139020881),(1663,954862087519248519),(1664,1026937825176912004),(1665,81919790997589),(1666,9334921799940239065116),(1667,1139548160047677613),(1668,7121298993149721706653),(1669,1044961022799421613),(1670,53332153073696),(1671,53332153073729),(1672,1062977070912282788),(1673,87971467501701),(1674,1108004270019092678),(1675,74355948470745069173530697),(1676,130857722839121),(1677,140204712665245),(1678,4021795574921199894565),(1679,19276016979050135353452984489724117058),(1680,3837386685927331012616),(1681,118761685328007),(1682,35062686146509021792247844),(1683,1062977070509400240),(1684,54710461157638724140048466),(1685,454914145604149268),(1686,1013431976446206112),(1687,118761551708293),(1688,8449631216137508806790),(1689,4685909891720541642781),(1690,123709354033333),(1691,123709958054089),(1692,1148539965468762310),(1693,123709957603473),(1694,9335115479463631356061),(1695,74357719601440902302261449),(1696,55529833930793),(1697,1031427680908943508),(1698,140204511650014),(1699,69825498636355),(1700,69823350833169),(1701,140202833731774),(1702,118760746066080),(1703,382841706011574301),(1704,123708548391072),(1705,1040450275608510662),(1706,70126147096801536703266948),(1707,139104060186781),(1708,139101174309021),(1709,118760746066068),(1710,1182071540700742918530658710458490007455080480),(1711,8744788132365077880980),(1712,8449581680390569533588),(1713,15503605929),(1714,123709957972128),(1715,1139534415481462938),(1716,972880884343742597),(1717,1108004270019068111),(1718,123709555220628),(1719,628947897160025246943046983890),(1720,53332622934081),(1721,292768063391268881),(1722,999917878962151559),(1723,53330676531248),(1724,123709958062237),(1725,671100120179580978),(1726,19949194611138482535448580),(1727,118211795853513),(1728,118761551708317),(1729,14430150813),(1730,70125667499474967975755911),(1731,114905475432540),(1732,1139534415078588564),(1733,123709958062273),(1734,65287897829846889662177365),(1735,1062977069368484009),(1736,105565264003136),(1737,1062977069368352943),(1738,125908377215157),(1739,118209647952019),(1740,1148541614534877392),(1741,8560262142083443753129),(1742,139103590383803),(1743,1071986467646464175),(1744,1013428677844263047),(1745,10773348927599706152964),(1746,1044962122512498852),(1747,1139548160383246510),(1748,51682885648454),(1749,792726454291046533),(1750,869298093518225553),(1751,53332622835729),(1752,53332622778385),(1753,1148541614736162970),(1754,117110136520868),(1755,140201759989950),(1756,1108007568822436055),(1757,99517749108869),(1758,972877036052947077),(1759,8265105231901107585169),(1760,1144013819610955804),(1761,261366934986444655280494981704115166806057),(1762,1062977069301235887),(1763,1049465172316979241),(1764,436884902144081949),(1765,65289927291497307614773383),(1766,123709958054086),(1767,972888031169249415),(1768,1139541563179376841),(1769,53330676531260),(1770,14430150804),(1771,14430150837),(1772,118759403815059),(1773,135251876954175),(1774,8560262140434176311432),(1775,69823350874141),(1776,172881056776384242542701287721652147363845),(1777,8560302678878136598664),(1778,1044962118485704840),(1779,16510140563),(1780,1067469673342738564),(1781,2398315442904628437009),(1782,531478088182808646),(1783,125906229543045),(1784,1144037465621381325),(1785,69521536667095274670841990),(1786,118760745992327),(1787,35738289143837),(1788,139102516682933),(1789,1044961020786090148),(1790,10738532373),(1791,140202833797318),(1792,56631627399206),(1793,103912372183072),(1794,17114341542),(1795,454899300049502253),(1796,617050326306177060),(1797,70126147164364328548991108),(1798,1031430430090764457),(1799,3579091739247060246597),(1800,74357498236005667703169159),(1801,8818336396986193051784),(1802,135252682432678),(1803,999917878961823879),(1804,999917878961578119),(1805,16979435581),(1806,77078356160948071067795645),(1807,17114832957),(1808,139652338819167),(1809,123709555335361),(1810,252563344724350999821138575364),(1811,572010485164728352),(1812,38387748726837310703419442),(1813,12839352759550854438940),(1814,123709353959584),(1815,139105000005805),(1816,124808865546388),(1817,53332622811168),(1818,21103746035597721608254844369900052517),(1819,12876304794493026664514),(1820,2150165702038314504837535380291612),(1821,69825498456124),(1822,160630559239959004033855856661615127732228),(1823,144294679032498808326202026140991415001134),(1824,1182071540700742911102716243291304700766699552),(1825,5476483349289677751891024563798022),(1826,531476438915366919),(1827,1108016365787996326),(1828,130857387729065),(1829,8412679160296561352741),(1830,1135017066924613713),(1831,110016086971624876998492201),(1832,135251877028009),(1833,76473192198279471675285661),(1834,1139548710138904745),(1835,1071984268623061157),(1836,19275834343267866352692088810019897350),(1837,32038674249289998237229062),(1839,262470492037476332790507159556),(1840,122060287959250),(1841,122060287959187),(1842,1139538264443191472),(1843,9335097462319765594288),(1844,4280099517803394310164),(1845,16980476083),(1846,17047535735),(1847,123709488234689),(1848,1067448230181314708),(1849,589330189420618157237992784041),(1850,8191327264454791561351),(1851,1728702),(1852,2028486098790218399601680219283477),(1853,864795044384989340),(1854,3394583752918373408805),(1855,968384431541878929),(1856,572010485097619518),(1857,8744770122914773704864),(1858,17614096571487847391846150224063021060),(1859,117111478845588),(1860,2150187984958800258232302042628102),(1861,8265123243004034801759),(1862,436895898468089885),(1863,69825498677328),(1864,1013428677374386321),(1865,1148555359906750654),(1866,71335183677961894102401192),(1867,87971467427973),(1868,959376132037197956),(1869,69823350833181),(1870,118761551192200),(1871,69823350931504),(1872,97315302678593),(1873,7969889742489767706758),(1874,15089828501747421724676),(1876,16510263462),(1877,10773132750418941878293),(1878,4280113054993776877613),(1879,15089914069593136472110),(1880,8560257638483816398993),(1881,2150190453584401461496005454520324),(1882,252564251418715710793019604996),(1883,31435871794169839217975337),(1884,3837161484502867968005),(1885,144297005627674727207321776929832091926532),(1886,35738154827793),(1887,9076770979996205637767),(1888,140202833797333),(1889,69825632854081),(1890,1035941177416278183),(1891,1328598175166021636),(1892,90713736257556),(1893,118761551569053),(1894,118757994406023),(1895,950323299224297492),(1896,810742502202318997),(1897,851244104804614164),(1898,91816603738213),(1899,4686022498754864357455),(1901,35062686146509021791985669),(1902,463926292795170823),(1903,35062686146509020650971141),(1904,436895898468458528),(1905,105007723020320),(1906,14905541226988472623148),(1907,292768064666312721),(1908,52231164887063),(1909,1071986468787191953),(1910,114905475375169),(1911,67707742059745419619205277),(1912,31435797935129352399659049),(1913,4538430527368699109414),(1914,2251609936497483573855380341899308),(1915,3837283095438648746001),(1916,8781713125361339580448),(1917,702640713217327184),(1918,4989943214775925330632181058707492),(1919,118761551102085),(1920,118210990252180),(1921,217710617788460),(1922,17614238560735380151424584671998345233),(1923,8596993480850920480900),(1924,92919471177861),(1925,118210990252192),(1926,436884902143926289),(1927,436895897461628957),(1928,119989023840511190087385094),(1929,807168341448865030987638505513),(1930,1000293939048362536085582250013),(1931,21460868502579972841578500),(1932,28412966877247168575610884),(1934,1416247061962439190377446490332743188414300164),(1935,9335079421529151225958),(1936,1000283964893958988116212998162),(1937,35667591764660558150385714),(1939,262472305979671133941301526556),(1940,12839366271998668406812),(1941,6612357715470792687868834457649158),(1942,120896935915540699075215378),(1943,980480551227332701892322541600),(1944,67792777977970753722514664202713972768),(1945,815237302917267484),(1946,88859885123832280323784710),(1947,3837242545447534395399),(1948,1139516820744962208),(1949,69826371084375),(1950,17114243244),(1951,1000343807017002160010809196548),(1952,76473265800574643062292574),(1953,48855051566222284086320996748709904388),(1955,1139536611953852444),(1956,8194405476432766531762872377622578),(1957,17282032998591435869878471911140278276),(1958,722988418703555085364703068164),(1959,247610980067397176060280905734),(1960,97867675975782),(1961,1000293939048493144323066691613),(1962,292763115253374996),(1963,3726535066004918345748),(1965,8523409190730717511876),(1966,98964503035956),(1967,810745250981388420),(1968,454899300049461268),(1969,144296839210555928168030771995941166981159),(1970,11658630518499585679388),(1971,1040455222471213252),(1972,17114833077),(1974,58035117634865717731393575),(1975,16980025501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fcc72ec2df13cd 0x3b6672e891e9d4f 0x87c0f88ea79d4e 0x3c6e78c80230056) (w 0x31bc11080c700e5 0x62c1bb837303f2 0x12942588401081a 0x1d643bf8f2d185a)) (q (w 0x53c3a487510022 0x3c6c07a815502b2 0x15c06d80070dc6 0x249427f86f30a5e) (w 0x196432b86c89e37 0x3d163218bc29e4b 0x5446e18f1b1b21 0x3ac60d89bc9b23))) (q (q (w 0xbac6c882eb02a2 0x1b8c1ac8ae69b87 0x23627acc4ff0a2a 0x30b409684010aba) (w 0x3d644818917036a 0x36c29780571b86 0x13fc37989251b22 0xbac0a880eb000e)) (q (w 0x370e0c88f529b23 0x25dc0978f6d1c11 0x1c0c0e1889f080e 0x1cac16f8b3b060a) (w 0x1d441758f2d1b86 0x1bcc29780570022 0x25dc6c64e09800e 0x1b8c28b80690876)))) (q (q (q (w 0x363627f86f30a5e 0x38227a9c3cf08e1 0xb46be80db01d6 0x15c0038d910a2e) (w 0x54449284ff0a5e 0x382637186f305d6 0x3ce2152c2a50f15 0x3ac60e4f39836a)) (q (w 0x3d6670482eb02a2 0x3dae79a840711b1 0x17943a14f6d8426 0x15740348f6d1e9a) (w 0x145c0da812d0252 0x1bcc29780570dc6 0x3db6481892509fe 0x1a411181c3089d))) (q (q (w 0x3db448181b50252 0x1de43a4877f05d6 0x1bcc29780570ea2 0x3d64003892509fe) (w 0x36c28b802d1c12 0x3ac27f86e3124a 0x36466c882eb02a2 0x38260e2833d05e9)) (q (w 0xbd411183950d75 0x3d66012802f05f6 0xcf410e82830f15 0xdec1cf873305e6) (w 0x3c43a5875118de 0x8fa7b6c00701f2 0x146c704848d1eb2 0x1d446e1423f8dc6))))) (q (q (q (q (w 0x15c0038de11afa 0x222c43c8c3501b6 0x1bcc2978d9102a2 0xbd26e1c92509fe) (w 0xdf26f0c1c504a2 0x2f9c3c5437d8e16 0x1c242384f599bc2 0x3dc63998731095e)) (q (w 0x88c3628ead1e9d 0x1e2c0e282fb05ea 0xdf47ac8f7106fe 0x1b8c28c851b091a) (w 0x14bc02b87530e96 0x1c49284ff0de6 0x3dce3798c331eb3 0xa8c1ca878f1ee1))) (q (q (w 0x1c242578f269eeb 0x8827bbc9910e66 0xf7c21d840703f2 0x3b943c587af0f02) (w 0x353c7ba8f7706f2 0x46c7b94f75986a 0xcd44c64f73924a 0xf6c11f82f5113a)) (q (w 0x146c7b980030392 0x15c00386e30a32 0x30cc49284ff0a5e 0xd4c4c64f738de6) (w 0x71444e878b04ea 0xd127bcc65b0396 0x3dee2fa88bb04b6 0x1e2c17b837f0d75)))) (q (q (q (w 0x1aaa7bec79f068a 0xaac40684f90cd2 0x8d433f87d50542 0x1cb436087a68fab) (w 0x3dec44e8f7d0faa 0x1b8c28a837d1ef2 0x249427f852f00ae 0x20a43cf86f31866)) (q (w 0x262c44a47a781ee 0xdf47bc8f35080e 0x20a44eb87a71b1a 0x249427f852f00ae) (w 0x1e9e07b86f31866 0x1e9c3eacc351ed9 0x1d243bf874b1866 0x1bcc297805701e2))) (q (q (w 0x3dcc07c892509fe 0x39e471447a7800e 0x13fc1e983cf082a 0x1f5444d4e2981e2) (w 0x370c6198f730f4e 0x13fc379852f00ae 0xf4c7a547a7924a 0x29a462747d5805a)) (q (w 0x145c6168f19104e 0x21fc20084070faa 0x4b4094855d00d2 0x14bc02b80070dc6) (w 0x3ac44584ff0de6 0x116a534c92501b6 0x370e2ae84f30c92 0x54444289d114d1)))))) (q (q (q (q (q (w 0x29a63d383931b22 0xbd47a5c25b0ccd 0x2ba27b9c1cb1126 0x46c7ac4ae98cb6) (w 0x4a27bec9251ef3 0x196c6674f7f836a 0x3cd27c1c1b51f03 0x1d5a7c2c43b080e)) (q (w 0xf4c5d94f87818e 0x3e267c187a69767 0xf6c17d82db1eb1 0x1b8c27f851b0396) (w 0x24940e48f789f17 0x2ccc35d4f7991fe 0xbec16d8f4f043e 0x15c0038f8b1ef2))) (q (q (w 0x23fc49286f30a5e 0x1b8c28c851b091a 0x275c6674b3389fe 0xe4c59980f7106a) (w 0x1e9c5348f890cb6 0x1e9c6c8888c8f4f 0x15c7ba88a494d3 0x146c24689250a5e)) (q (w 0x1bcc61984ff0a32 0x3d6416d86e305f2 0x1c0e481cb038a 0x2292599c6f31866) (w 0x2ccc17d82db047e 0x14bc02b80071866 0x1b8c28c89250de6 0x15f41a24b3389fe)))) (q (q (q (w 0x1e043cd8f351ec6 0x9dc6f0878b0e9e 0x87c11182d9199f 0x72401282fb05ea) (w 0x2494379852f00ae 0x1b8c28c851b091a 0xe4c7be8d9189fe 0x2cce48b80071666)) (q (w 0x245c1be8f6d1149 0x1c243e04f6d80ae 0x145c22386c90912 0x23642008e291cf2) (w 0x4b4094855d00d2 0x3ac27f8903036a 0x1c07c80f10e96 0x245c37181cb05e2))) (q (q (w 0x14bc5998f6d00ae 0x3dd637984ff124a 0x4a42ae80691ed5 0x3dd448181b5025a) (w 0x3c43a4877f1eda 0x1c59980eb01f2 0x249427f852f00ae 0x1e9e3d38a690de6)) (q (w 0x1e2c7b187811e69 0x5e42e54a69843e 0x18345fb87331667 0x2cca306c92316c6) (w 0x1e5c599cf71094a 0x183479a877f0f0a 0x15fc1be8a690556 0x87c28b8bc517ce))))) (q (q (q (q (w 0x8c016802b189e 0x30cc0038c531e32 0x1bcc371852f00ae 0x1e9c0a8892509fe) (w 0x248c5b18a148c1b 0x1c2c18b87309ec7 0x3b9414187329ed7 0x10ec5f383450442)) (q (w 0x3a243de89950f46 0x15fc2bc8c3315ca 0x3c742194f6d9ed6 0x3dac7b684af0802) (w 0x3d6416d82f91ec6 0x15c00381c9038a 0x146c51589250a5e 0x14647c5857f0af2))) (q (q (w 0x1bcc3718c3309fe 0x8fc6c88f588867 0x146421982fb05b6 0x14bc02b8c33000e) (w 0x249427f86f30dc6 0x15fc5998ae4847f 0x121c7b844339866 0x17242e28b3382f2)) (q (w 0x8fc00284330a2e 0x14bc02b8c33000e 0x249427f86f30dc6 0x24ea11fc7a70c1a) (w 0x196c487890710b2 0x18343348b5c8c1b 0x1784596460d879a 0xe7a3d3c63d0d16)))) (q (q (q (w 0xbb43c58c6f06ee 0x3c2b386c905b2 0x1d446098407082a 0x13fc0e481cb0e96) (w 0x216602b848d000e 0x21447c287570445 0x1d443c5877f18de 0x15c003874b0e92)) (q (w 0x11b42b48e429b23 0xe541cd8a690ec6 0x88c13b8c6f055e 0xb646c88025043e) (w 0x382442c82fb05ea 0x1d8e02b848d000e 0x229442cc6ff0e1d 0x1b2416b860d123e))) (q (q (w 0x101c20a800f0ace 0x7240e587511826 0x123400384ff0386 0x224c75686668c1b) (w 0x1fb43bf8f851826 0x146c24687530e92 0x1bcc29780570a32 0x1b1417a892509fe)) (q (w 0x88a78ec6e305f6 0x3c74012821f199e 0x183417d82f505b2 0x146c24680070ec6) (w 0x14bc02b86e30a32 0x183649284ff0de6 0x1e543d6840107bd 0x12342c387d10fae))))))) (q (q (q (q (q (q (w 0x101c3de800e999f 0x13540634f1d8802 0x3d22039c22100e6 0x3d262008f1d0f7a) (w 0x1836492811b0c19 0x224c7acc7651211 0x54430686531236 0x6541ce460d847e)) (q (w 0x1e2c11083770eae 0x1c3a8874b18de 0x3dac1b983269ed7 0x1b2473c800f0c16) (w 0x1d4427f85670ad2 0x72c07c800701e2 0x3db617982f1038a 0x3dae0038a111ed5))) (q (q (w 0x262a7bac1a90be5 0x159c3e34f798352 0x3df617b86c9066e 0xc52237c46b08dd) (w 0x25e46b64f898dfe 0x331a7c5c8a7120a 0x196c4e74cc78cb6 0xa927c6cf89139f)) (q (w 0x230445042a58556 0x3e3e32d891b1076 0x3e4633486490c05 0xbbc637825d1ed5) (w 0x3e4e003875105b2 0x36327cac1a31c85 0x20a26c6cf890712 0xb5c1c48d8d13ae)))) (q (q (q (w 0x88c37182f71dfa 0x363637f821d03e2 0xa9413b8757043d 0x3e26003874b0f16) (w 0x8ec18e8c0703f1 0x3e5e3ab8f34980f 0x3e661b983770f15 0x2ac14087570441)) (q (w 0xce40a6878b0316 0x1d2c7cc8191073a 0x12c40c54f9b800e 0x3e760aa814f185a) (w 0x1f56203843b0fa9 0x21e27cfcb511231 0x25dc7ad4fa19cba 0x3e8e44d8895113e))) (q (q (w 0x22145208f671111 0xf347d18b3d079a 0x122410c84469ecf 0x3db47cc8587073e) (w 0x1f6c07b81c505e6 0x3e8e28a8007000a 0x8741cf837703f1 0x3e9616c82ef18de)) (q (w 0x1427f8fa31efa 0x11bc73c8407000e 0x3dc00380050fb6 0x1a2477983269efb) (w 0x31bc0b88e251f47 0xe8423382130546 0x3db47cc8587073e 0x1d2c0e282f105e6))))) (q (q (q (q (w 0x1fdc06d80f90ea2 0x1c00287db08de 0x3ca27b6c0f700ae 0xbbc1d34f2988ce) (w 0x1d5c30581950d92 0x3e9e0038223043a 0x31bc7cc83370ba1 0x159c2b48fa70552)) (q (w 0x174600387510e96 0xcf419b8c6f1d75 0x12542498f9305ee 0x11bc3a885d10b0e) (w 0x3db40038f291c4a 0x1bcc37184ff1efa 0x1f6c3a8874b01ee 0x3e43a4877f000a))) (q (q (w 0x11be00380db00ae 0x22ec615833d0ccd 0x145423781cb108a 0x15c00287ed0dc6) (w 0x31bc1cf446f800e 0x1b2420a8f990e1a 0x71417882f31e4a 0x13fc73c83cf1f0a)) (q (w 0x1d243bf87510e96 0x5c47d145d181f2 0xe7c1d0823b0426 0xbc41798f991ed6) (w 0x1c06d874b038a 0xcf419b8d909d77 0x3aec7c982f71b23 0x11ac24784911c4a)))) (q (q (q (w 0x3e42e88c1308ce 0x1c00287f701b6 0x31bc7d3446b80ae 0xbdc36082d91f4a) (w 0x72c51e8c011b22 0x13fc237851708d6 0x1dfc3a886f30dc6 0x36c02b80f90e92)) (q (w 0x1bc7ca446b800e 0x8ec1908489088e 0x159c3e383250b0e 0xa040c5446f8fb6) (w 0x9e40c5428184fe 0x1746140821d04f6 0x36462e883811c85 0x68c6c885690279))) (q (q (w 0xb641788f3500de 0x101c73c846f0d92 0x1427f852f0802 0x1dd43b687610f4a) (w 0x3e43a4877f0e96 0x11be28a80f7000e 0x2ac03981790511 0x1d243ac82210eae)) (q (w 0x68c0c54e43800e 0x9ee152827b04f2 0x25c3ba878b1c86 0x390e003874b0ebe) (w 0x135475dc0c30565 0xc9c0bc80730432 0x1824721823b0276 0x159c2b486c90c16)))))) (q (q (q (q (q (w 0x1e443af8587012e 0x38943a487590e96 0x1ce00380571e52 0x2ac1448179018d) (w 0x9ec00382210eae 0x1e2c09e86c90c12 0x1dd43b687c71422 0x2ae00380570e96)) (q (w 0x5c409dcf870441 0x1b24193860b02fe 0x312144c057000e 0x2ba062c1a302ee) (w 0x854062818b0196 0xa2435e83250c22 0x38943a587750ec2 0x2be11d800700ae))) (q (q (w 0x1b243ab860b0441 0x5e40c18321018e 0x15c7128689015e 0x1842057c23b000e) (w 0xc9a065c23b0d12 0xc9a0b8c17902e2 0x5c4061818302fe 0x86406586bd0566)) (q (w 0x2ac11d80af0426 0x11a424a84890157 0x71417882f300e6 0x1d2c3c887f70f9e) (w 0x15c3ed8f291c4a 0x872039c0db000e 0x2be0038a111f12 0x2f4061c66504b9)))) (q (q (q (w 0x62c05b80c2817b 0x1c1118757017a 0xa940d18d90816f 0x8d41c080b7017b) (w 0x1e9416c82ef015e 0x3e3c3a587750ec2 0x62a05bc0071c4a 0x2fc05c82a5062e)) (q (w 0x6ec3058757043a 0x15a405b82f70d92 0x3e3c3a585870ace 0x2de0038f291c4a) (w 0x4f405780bd04b9 0x1d843d282d905de 0x1c3a587750eda 0x182c10e40bd9f1e))) (q (q (w 0xd143e382510d92 0x2fc05c818a8197 0x182c3ab821d017f 0xc5c18d86c90376) (w 0xbdc0658171863a 0x11a424a8493017a 0x3ca47128073016e 0x1d2c3cf87ed0fb6)) (q (w 0x3e3c003805701b6 0x2de062828080e7 0x3e4002846f00e5 0x11ac02b800701b6) (w 0x13fc37986e30a5e 0x882039c0f7124a 0x1c343c5827b016e 0xbc404b86c90ada))))) (q (q (q (q (w 0xf3c7c28415038a 0x13fc21d84391cf2 0x1d2c3ba875f01ee 0x15c07c87490efe) (w 0x2aa04bc00701b6 0x1fdc0e282f105e6 0x15c712874b0f22 0x32a055c0db000e)) (q (w 0x5c4003874b0f3e 0x389405580bd05ee 0x11a4243848f0922 0x145c04b8c1308ce) (w 0x15c07c800500e6 0x11ac7c7800701b6 0x13fc37986e30a5e 0x3e52039c0f7124a))) (q (q (w 0x1bc2b4823b062e 0x3cd461585871ef6 0x101c1e98a3d1de2 0x1dd43b084ff0802) (w 0x389204bc1cb0f3e 0x3dc28a8b211e52 0x2ae00287db01f2 0x8746c68f6503f1)) (q (w 0x1e7c79a8757054a 0x2ac0758f8b0396 0x1dfc2358f8f012e 0x1d2c00287db0e92) (w 0x8fc03980f701f2 0x249406d852f00ae 0x13fc37980070c1a 0x94c6c640b78dc6)))) (q (q (q (w 0x72c42680af04b6 0x25c05580eb1f16 0x1d243bf846b1f1e 0x3e43a580050fb6) (w 0x15c11f807301ee 0x183449280db0a5e 0x1b8c27f86f3000e 0x2fc3ab40ab816e)) (q (w 0xc5c18d8a23043e 0x2ac16c82f7180e 0x11ac03981cb012e 0x1d2c3a487db0efe) (w 0x1c07b80f9000a 0x15c30680db047e 0x13fc37986e30a5e 0x12243e64073924a))) (q (q (w 0x313c2238f35055e 0x30b478c80230056 0x1f5428b8f1b1116 0x13fc3718401080e) (w 0xce41d04097800e 0x1d2c7cd8f9918de 0x2ae0c880070ea2 0x2ac057c2a9179d)) (q (w 0x3c6400881911e5a 0x14bc02b80db000e 0x249427f86f30dc6 0x15740d989fc8157) (w 0x3c6c442887f1016 0xb46278517055e 0x3ac11f80970156 0x14bc02b860d01b6)))))))) (q (q (q (q (q (q (q (w 0x249427f86f30dc6 0x30b428b409780e6 0x2ae27f84010faa 0x3aea05bc0070275) (w 0x199c2fa40bd8432 0xc84364800f017a 0x2dc13c83810472 0x103418f8b5103e2)) (q (w 0x30b47ce84a50962 0x1e1c0ac858502aa 0x1d4c3f687510a2a 0x2ac3a587910f4a) (w 0x15c78c80111e5a 0x36c37984ff0a5e 0x2de3718007124a 0x63c063817f02bd))) (q (q (w 0x1b2430582210eae 0x121c16e8e250f8e 0x95412b846708d2 0x1d4c0eb8c130472) (w 0x15c00387510ef2 0xa1c0c7818a817b 0x88455d8757050a 0x11b409c8e251422)) (q (w 0x2fe003874b0f16 0xffc062c40d1ecd 0x32e38686c8818f 0x31c2388f21017e) (w 0x17940e385e907b2 0x3cb43a88753017a 0x13fc00380570022 0x2cf47bf8884817b)))) (q (q (q (w 0x87403481f11f42 0x2f67c580bd0446 0x303c79080cb0f15 0x1d2c3a98e2508e2) (w 0x3140088f2d0ea2 0x368c2f285e907b2 0x1de41ff84ff049e 0x1b2205fc0070ea2)) (q (w 0xa943ab87c70376 0x1d443a5875305ba 0x31600380111e5a 0x1c3a587910565) (w 0x1b2405c81ba818f 0xc5c18c831d0316 0x4dc063818f02be 0x124406282390476))) (q (q (w 0x2e60038c1308d2 0x1c3a9890b1ecd 0x2fc05c83d90bca 0x3e2c05b8517017a) (w 0x3c640088f2d0156 0xffc06d80eb000e 0x1bcc371852f00ae 0x3e7a055c92509fe)) (q (w 0x8c015821f03e2 0x183411f80ab01ea 0x304a039c09700e6 0x25e28c851b091a) (w 0x2ae2b3831d0f8d 0x240a05bcf530a2d 0x2e6482888512ba 0x246a05ec4391a1d))))) (q (q (q (q (w 0x1457280bf9eb2 0x31e4a988a4818b 0x1b8c05e80c50a35 0x100402b800709fe) (w 0x3167078516817b 0x2f627f86e3017a 0xb6c7a4879d05f1 0x32e27f8f1d082a)) (q (w 0x244416b86fb0e1d 0x4de48d8f251142 0x2b9400280cb0a35 0x100427f85790afe) (w 0x2f409b80c50273 0x14bc02b80070dc6 0x13fc5b189250de6 0xe5c0de87c4817b))) (q (q (w 0x172c3d487ad066e 0x129425783df05f2 0x1f2400182db1246 0x1bcc29786e30ec6) (w 0x15fc2bc892509fe 0x31605e80bf0a2a 0x4de6098f4f1d71 0x3c943648f63001d)) (q (w 0x7143d18345063a 0xbe417d87b10f5e 0x4ee00182db07be 0x29a448d8af51141) (w 0xb5c16c81f104ee 0x7246f082fb043e 0x4ec6098f4f026e 0x1c3718515018a)))) (q (q (q (w 0x1bcc29780571456 0x15e405e892509fe 0x66479740c58afe 0x36c07c81378e96) (w 0x1bcc2978057000e 0x249405f813b89fe 0x1b8c27f80c50a36 0x8742e881f8817f)) (q (w 0x56616c82f1027a 0x1f1c19283210315 0x1f120acc1590d92 0x88c0fc82f10476) (w 0x5e40cb87570442 0x1d2c3b6801102b2 0x1c06d87490efe 0x248c25784b1001e))) (q (q (w 0x14bc02b80db0ea2 0x3e5a008c0070de6 0x1d2c16c82f1054a 0x56600387490efe) (w 0x8ec0c581970565 0x1f1c19283210472 0x1d2c3c881590d92 0x1c06d8751001e)) (q (w 0x2b9449184b10022 0x3e400280bf1f1e 0x1b8c2bc80c50a36 0x14bc02b8a2b000e) (w 0x2f449284ff0de6 0x2fe7c0889c8023 0x3e460984870b89 0x4428c851701b6)))))) (q (q (q (q (q (w 0x14bc02b80070dc6 0x2f449284ff0de6 0x3d72008c23f00e6 0xac10f81f11d4e) (w 0x160411f8f190046 0x2f6008815100e6 0x304c0c984870b8d 0xb406d80070faa)) (q (w 0x14bc0168f1900ae 0x1bcc37189250a2e 0x440a8807309fe 0x3ccc4134011817a) (w 0x14bc0168f16817b 0x1bcc37189250a2e 0x223a062c00709fe 0x314c0624159983a))) (q (q (w 0x1d4c3f68f72818b 0x15fc0afc3db05b6 0x1c28c851b05f6 0x4da0b8c6e30396) (w 0x13fc379852f00ae 0x22ea09bc007124a 0x15fc28a88451e96 0x5c400380050fda)) (q (w 0x1bcc297892500ae 0x242c79a417789fe 0x273c77e41798446 0x28ba0bfc8a70dfe) (w 0x60e32d883f034e 0xbdc0bf82d71f1a 0x288c126825b03e2 0x2c2c060884d1c9e)))) (q (q (q (w 0x5e43ab81970b8e 0x1dfc3f687bb0396 0x8fc00380570e92 0x4dc00380051456) (w 0x15c0b880f901e2 0x3004379852f124a 0x145c1ec8a3d0396 0x1b8c27f807302ee)) (q (w 0x1df40fc40c18022 0x9dc02b8bfb0fca 0x3b6c5fa821f0bba 0x3c64011802b039a) (w 0x1cc371857f0b02 0x249406081510022 0x4de27f86f30a5e 0x196c43c8c251149))) (q (q (w 0x5de55a830882e3 0x145c1ed8c531e31 0x4403986e3026e 0x4627f80c102a2) (w 0x161a039c159123d 0x1d4c3eb81c91eaa 0x46c08e84710f32 0x3064a889090b4e)) (q (w 0x207c46c84c91ded 0x4de69d898b0baa 0x230c40f81851495 0x4dc0c681a90366) (w 0x1c29680c11206 0xb6463740c18b16 0xcfc6a78191073a 0x1f5c5da858706e2))))) (q (q (q (q (w 0x24243de87990dfe 0x1024065415192a2 0x24346e180cb91b2 0x12b40a889171206) (w 0x1bcc060853507fe 0x12342b5858b000e 0x13fc28d83cd0a32 0x2d72060c5970dc6)) (q (w 0x19a44c683351d92 0x30448f890f02a3 0x13fc371851b079a 0x1a7c1a987288183) (w 0x6a450685d50d26 0x196c47d88370dfe 0xf3c204841482b3 0x2834194899682f3))) (q (q (w 0x17ec13386cd16ae 0x2bf433486491f22 0x5620bfc65b0e22 0x3dc2c5815992a2) (w 0x47400241a38b2e 0xf3c0bc84710a6a 0x34b20ddc0f109fe 0x16840dd41bd8aba)) (q (w 0x132458a41bb8b4e 0x6ec69d85d5103e 0x162c0d481bd11b2 0x73607b883d122e) (w 0x75e0e685971205 0x30400386f30346 0x1c4c48e41a38022 0x35942ea872109c2)))) (q (q (q (w 0x388448242358352 0x243c41f8669046a 0x30407b81a3123e 0x306008858b0a56) (w 0x1fac2c987d91e51 0x30ac3338bef067e 0x224c2b58e0905ea 0x68e0e584ff0a32)) (q (w 0x47429a804f1e6d 0x16842388005046b 0x2e941ec84ff0b4e 0x1b8c0e58c01000e) (w 0x1bcc0ebc1d70de6 0x1b8c00380110346 0x16a400840c18182 0x29fc07440c18182))) (q (q (w 0x23ec0da889c8347 0x4da11cc151017e 0x240c0da81bd0196 0x1c11c8917114a) (w 0x15ac2468597079a 0x162c27f85190a36 0x4de0e689028197 0x4da0e6c183114d)) (q (w 0x7342c5800702b2 0x16a4065859701ee 0xbec615815e8197 0x75c0e585190a36) (w 0x30406581cb046a 0x13fc00386f30022 0xec40740c18dc6 0x4de1c48bb48197))))))) (q (q (q (q (q (q (w 0x47429a415f8dfe 0x2294460883c839b 0x8820ebc65b123e 0x1ac222423980d2) (w 0x8fe5e082f88477 0x95e0e2834305e9 0x11c213dc68b1d25 0xe2439f42818b4e)) (q (w 0x1414042878dfe 0x1ac2214281800e 0x10ec7a142898812 0x1d4c06f853515be) (w 0x279c45342a587be 0x6442d482b396a2 0x1e643eb858702ba 0x165c10f81f1000e))) (q (q (w 0xa416e83230632 0xa94001802f004a 0x11c43bc87830f52 0x1c37987bd0f2a) (w 0x146c246856b05ae 0x169c27f86e30a32 0xa963bc8f3e82bb 0xf7c25684a70475)) (q (w 0x8d415287af0f7a 0x12340ae80090002 0x1b8c28c851b0ad6 0x4400384ff0de6) (w 0x16a448d415d8182 0x8ee32d858b10ba 0x217448d42a5922e 0x44152888a85bb)))) (q (q (q (w 0x3820aec15d0182 0x30fa070c1350236 0x7cc1548c6f154a 0xa479a821f0446) (w 0x3843a9802f004a 0x11c479387830322 0x1c2d3848d0f7a 0x15ac379815d1e4a)) (q (w 0x1b8c28c851b0022 0x10240e6402989fe 0xf7c3d78778826b 0x12c02a84451e9a) (w 0x425684a70a6a 0x3d3402a8534839b 0x28543bc840900d6 0x73600081cd0f7a))) (q (q (w 0xb7c447813710f1 0xb7c44641378da2 0x87c0f882b3026e 0x3843a9802f004a) (w 0x3c9c2d4858b000e 0x12340e6802908e2 0x3c9428d856b0a32 0x4406086e302ba)) (q (w 0x169c37984ff000e 0xa600885970022 0x368c29a84111e25 0x30b411a8289023a) (w 0x1de43da80ef01ea 0x13fc3de87971e4e 0x5646e041378a2a 0x161411d813682bb))))) (q (q (q (q (w 0x158c2c5800702ba 0x4de3798f5d0b4e 0x247c16f8a57166d 0x397a11dc65b111a) (w 0x7362d085a7039a 0x1e22152c65b05b9 0x25e44ad42b392a2 0xf3c159890511b6)) (q (w 0x13fc0ae80ef039a 0x8ec152802d000e 0x21720aec58b01d6 0x5747ae41cd8cb6) (w 0x8ec09b85170de6 0x4de37184ff01d6 0x576447815f10f1 0x17ea159c1c30469))) (q (q (w 0x3bc61642dd8da6 0xc5e658823485e3 0x30400885a9026d 0xa600885970052) (w 0x111a09bc63d0bf5 0x5541d043198046 0x178409b431b82b6 0x221c4448943026f)) (q (w 0xc7e32d8384863b 0x1f0a125c65b0495 0x196c1a943218cb6 0xc9632d834e8647) (w 0x28da1a5c65b0695 0x196c568434f8cb6 0xe0632d89c086a7 0x284a1c2c65b1691)))) (q (q (q (w 0x196c59f44098cb6 0x10ee32d8b70882b 0x5a234c65b1741 0x196c16340178cb6) (w 0x11ae32d89ba858f 0x7200dc65b0035 0x196c5b4401d8cb6 0x11be32d8c8888db)) (q (w 0x3292248c65b1919 0x196c67044958cb6 0x14b632d8bd489ab 0x324a2b4c65b159d) (w 0x196c5a0456b8cb6 0xea632d83a88adb 0x31a22c3c65b145d 0x196c4c345d18cb6))) (q (q (w 0x182e32d88528c13 0x253a306c65b1b4d 0x196c4b9469f8cb6 0x1d5e32d8d3c8e1b) (w 0x39ca3afc65b16d5 0x196c52647618cb6 0x1db632d8e1c8ec7 0x39523bac65b1449)) (q (w 0x196c72947798cb6 0xc6624483188cb7 0x1df610885970021 0x5360a68153030d) (w 0x54e0d381b51069 0xa23c3c0171091 0x9e478940298422 0x3b7408e814d0a6a)))))) (q (q (q (q (q (w 0x26543db874b015a 0x3cd2056c6f30f82 0x8c0158edb0bba 0x1da43c080fb0002) (w 0x240c60e8884829b 0x75c60e815c8ed3 0x3ac07785a91232 0x30437184ff0a32)) (q (w 0x1e2610880110b16 0x30740bb86991225 0x5760ae888c82ef 0x21e2039c07302ee) (w 0x3b740e18073089e 0x16843e0874b046a 0x1bcc2c580070b4e 0xf643c485a900e7))) (q (q (w 0x844060801107b6 0x1b8c28c80eb0052 0x1b8c27f851709fe 0x2e605c889a82ef) (w 0x229c34cc415176d 0x3d40394789914a 0x161428d80eb01de 0x5743c48265060e)) (q (w 0x162c37184ff0172 0xa42f281770b2e 0x16a410880110182 0x146a039c2110022) (w 0x280c3fd40b985e2 0x53441e80d90352 0xffc7ad414d8aba 0x3b7408e89130a6a)))) (q (q (q (w 0x534077875302ef 0x15743e0847119b6 0x169c2d082df0dfe 0x2234481891f11b2) (w 0x1c06080110de6 0x14640758a3d0efa 0x145c1ec83db079a 0xa437184ff0422)) (q (w 0xb7c52b8608829b 0x146407580110b16 0x99610884ff0dc6 0x3bc18282b30e95) (w 0x1f041328bf305be 0x1c37985a70b42 0xf6c28c80eb0022 0x13fc108851707b2))) (q (q (w 0x9960a680290dc6 0xe741a083390159 0x202c41382af01de 0x175c0c681b30352) (w 0x15745da837109e6 0x21fc37f85a70b42 0x5341328885111e 0x442c580070182)) (q (w 0xf6c51e85190efa 0x844039851707b2 0x16a401486e309fe 0x4b2056c2110022) (w 0x9962ae814d8352 0x61c159c37318dd 0x1edc29a80531e26 0x2e1c3e08edd023a))))) (q (q (q (q (w 0x1614178814f02aa 0x13fc46c8265107a 0x1cc01480070de6 0x169c3be89030ac6) (w 0x14e07582110022 0x6a458a8d3b103d 0xbc4793883d0916 0x1c28a80530512)) (q (w 0x240c2b180290b16 0x84400885a70efa 0x1ce1ff8aa680a7 0x46c3fd8535010e) (w 0x15743e0874b01b2 0x53e379817681b3 0x36403f8abf154d 0xf643a1855d029e))) (q (q (w 0x14c28d83cd07b6 0x247c2d382df0dfe 0x1bcc37184ff1206 0x158c01485e5000e) (w 0x844008877d015a 0x3660e6890480a7 0x12b425989491e3d 0x53e2f282110de6)) (q (w 0x13fc075831705e1 0x14d20aac0070de6 0x1fc3a5811b00e6 0x40408687fd008e) (w 0x1f044bc88db0896 0x146c1e683db07a6 0x7345f9858502aa 0x14c06c82df029e)))) (q (q (q (w 0x1c37986e309fe 0x2b42b180290bca 0x844008858b0efa 0x1774345888880a7) (w 0x256a039c6e3186e 0xbc456a40d98aba 0x36443f8a410512 0x169c50680731e4e)) (q (w 0x2214446888f0dfe 0x30437184ff00a6 0xa42f2858b000e 0x4405685630efa) (w 0x84400885a90422 0x14e00e87fa8053 0x2002039c3651295 0x2b600b801d0036))) (q (q (w 0x222c008858b0549 0xa448b82110182 0x4610880110b52 0x1ab2014c1f11939) (w 0x19145e140c18cfe 0xd5418f40d98406 0xed20a7c3b70772 0xad41608ab5063e)) (q (w 0xd6c18f414f829e 0x378a0aac3b70772 0x356a0bbc08f0c9e 0x6c3c341878aba) (w 0xb0418f4265803a 0x17f2152c3b50772 0xc1e32581dd0cda 0x37ea18bc0f702a5))))))))) (q (q (q (q (q (q (q (q (w 0x38821aac64b03ba 0x273c5ab439d8a56 0x2672256c6ff076b 0x743f044b38ad6) (w 0x1a7c1db45d7802e 0xa941ae834d063e 0x12ce1ac84b2854b 0x2bca3bec3591311)) (q (w 0x26241a683850d3e 0x1e2620a89bc8f0f 0x204a3c8cc0d18c1 0x19046d2479d8112) (w 0x5c00d80528f3f 0xcdc19e878c80a7 0x1d0c68181868f4b 0x244a3e1c01110ea))) (q (q (w 0x1f161ff840701b2 0x1f1e2ae808f16ed 0x13fc2f287c30a2d 0x1f0e2cb89030dc6) (w 0x1f0c4868d031055 0x23623e1c01110ea 0x20f40d48a8b0376 0x146428b80eb01ee)) (q (w 0x231448187c3111a 0x1b8c27f859710ea 0x180a3e1c0110de6 0x5da3e4c64b0cd2) (w 0x34a430441778aba 0x4437184ff10ee 0x340c3c4460985be 0x2e244bc844a8f9b)))) (q (q (q (w 0x20ac4878517147a 0x1f3e16f86e309fe 0x165c30487cd1a06 0x1ca2304c7c30b16) (w 0x290428b47cd8646 0x1f562f286e309fe 0x1f543edc64f1a4d 0x3d744e78671058a)) (q (w 0x1f56008885f110a 0x6a44128187105d 0x23ec76a82309003 0x5fc32782c511fa) (w 0x23444e7868b011e 0x1bcc0dd880110da 0x283433f8bb5000e 0x3dc07586ff0b16))) (q (q (w 0x19c4394417f879a 0x20d44e783231003 0x1044140480f871e 0x23540ac83d91292) (w 0x16840dd868b037a 0x145c07b817f101e 0x2ed433f87d50a32 0x1bcc37184ff141a)) (q (w 0x165c00386ff0022 0x5fe2c587c30c12 0x6a454581bb11b5 0x3dc41f8e21120a) (w 0x223c28c851701d6 0x18240bf88771192 0x1bcc37184ff0a56 0x21c3f0417f8022))))) (q (q (q (q (w 0x784326822e8377 0x10460f0879e8503 0x4b22d0c3cd1462 0xc944d046098aba) (w 0x279a3cfc38f139e 0x73443a47c38402 0x1f0c3fd47d58022 0xb7c11d8101021a)) (q (w 0x1f562c581cd0faa 0x2dfa429c3231295 0x214a42ec3ff1966 0x214e388873f071e) (w 0xe3c30648c18dfe 0x1c444a7c73f1217 0x1f5437f888d12a7 0xdcc4ca47d58b16))) (q (q (w 0x3fc083880292bb 0xae4162824a92e7 0x265e327822d130f 0xb6c17c83371829) (w 0x146c1ed85dd0e96 0x30dc6a284789343 0x1b8c27f871102b2 0x158c2c585a71e4e)) (q (w 0x165c481817f000e 0x93c1bb899482b3 0xbd41d383a105b2 0x64419f80f71a9e) (w 0x16140af889b08f3 0x158c2c585a702b2 0x240c00387d502fe 0x6a441441598b2e)))) (q (q (q (w 0x353444a49bb836a 0xb0451c497792ee 0x262414383b706de 0x254c41e436f8712) (w 0x162c0d489c18dfe 0x13d62ae84f493cf 0x214e37f885310e9 0x1f12501c8c111b1)) (q (w 0x2a2c50184411182 0x123428d80eb10a6 0x13fc2d38f270912 0x158c2c580110dc6) (w 0x5644f380070b82 0x1f162c589c102fe 0x1c44429c6ff129d 0x5640da858b114a))) (q (q (w 0x253e2d3847882b3 0x253c0ac49c1800e 0x16143ea80070ac6 0x21820acc17f0f8a) (w 0x22920afc87502be 0x57c37f895306de 0x52c175858b0022 0x27040ac87c50faa)) (q (w 0x5fc2b187c50b0a 0x78452441598faa 0x25e46a688da82bf 0x1f16659891486df) (w 0x46c29a8adf07fe 0x23241ea8b890e96 0x13fc3798135086e 0x1f561af89888a6b)))))) (q (q (q (q (q (w 0x6d43c3494f835e 0x229c2cb89051383 0xe760ac839c93cf 0xbc40c3813511b5) (w 0x232437984ff01d6 0x136c14c80b2826b 0x243a059c45d00ce 0xffc63085dd0502)) (q (w 0x11c10089b10166 0x23c0c381010ffa 0xf3429a897911b6 0x1bcc37184ff0a36) (w 0xb7c6b18915120a 0x4d4140c01110ee 0x6cc0088877046e 0x1e0c2b185a70f82))) (q (q (w 0x16141ce8905170e 0x23240bf891f17e6 0x14d446d497982b2 0x13fc14084f50a36) (w 0x241400888770dc6 0x162c3e081350f02 0xe7448288c90ac6 0x8dc0bf8bf30b0a)) (q (w 0x5640088877123e 0x11e209ac5a712f2 0x20fc2d384798b0a 0x241446485630352) (w 0x279c09a888f073a 0x5640088877123e 0x123454344f582fe 0x2324793836f0912)))) (q (q (q (w 0x158c37184ff08f2 0x4d4447839d1192 0x4443b891f13ce 0x169c27a817f02b2) (w 0x5661608d08826b 0x1bcc37183d30271 0x217c59e886082ff 0x1db41d9439d8022)) (q (w 0x11e637f8389059e 0x2f2062c0c51279 0x223205ec919034e 0x2f4152835786ae) (w 0xe7406285811232 0xe7623c883c817b 0x2254047864f08bd 0x13241e683ff0872))) (q (q (w 0x12f425f873a88f3 0x6ec2af44f5886a 0x69c094812d00be 0x146451580eb104a) (w 0xe24387830b05ce 0x14ac28988610dfe 0x442e086e309fe 0x14d60c68aea8377)) (q (w 0x144c49e80eb0b92 0x16ea2d3c5c10a56 0x1c3e5da8a650986 0x6ea3bac9cf0ee9) (w 0x346c41241bb8b4e 0x5624bcc86110ea 0x5661c48775034e 0x69c1ce49e7907a))))) (q (q (q (q (w 0x444bc89e7054a 0x279e338893a873b 0xe744528a038eea 0x2f40dd858112f2) (w 0x1b2205ec1350022 0x2ae3a985e90156 0x4e4200817f18f1 0x5fe33f89488273)) (q (w 0x1bcc37184ff0271 0xbe460480aa8273 0xc4a055c51b05f6 0x223437f81090f3e) (w 0x217a0ddc875107a 0x27c21cec8251ede 0x13246d8887f0c9e 0x6340d285cb1016))) (q (q (w 0x19dc1ed88868bd3 0x46c3938f2f0e96 0x2bac075851b0332 0x1cc3ba83670bd2) (w 0x1704371852b0a26 0x1bcc2978057000e 0x2922039c71109fe 0xd8e79e836303b2)) (q (w 0x6ec1ce8073104e 0x7400d801e80e7 0x4403941bb802e 0x2f46b88581124a) (w 0x21344864073826a 0x248c0e181dd17de 0x193c16289130466 0x1c3ba824d08d2)))) (q (q (q (w 0x4443a88d9011e 0x15c09c857f0af2 0x13fc379852f124a 0x4d405e8d7100e6) (w 0xb946334073800e 0x1a4c438824b1576 0x273c66389c90cfe 0x1bfc4a889e710de)) (q (w 0x1cc00886f3017b 0x4e450180728273 0x4e6133872880e7 0x193c16286710466) (w 0x248e51a89ce8bd3 0x3ac41581871505 0x284e37184ff127a 0x1f0a2d0c5a11669))) (q (q (w 0x189440847c385be 0x1f404480851036 0x28be1e68176944b 0x28de0088f6910e9) (w 0x292e279864f0d59 0x8ea526c2010ff5 0x293476c423b8f12 0x8ec080810d1ed2)) (q (w 0x23c2f4423b946e 0x10040bc80b88bd3 0x2e62be86e309fe 0x17a44448aed10fd) (w 0x39ac5c1831103e2 0x1dd433882c51eba 0x2234008885f0dfe 0xbc04b423b8476))))))) (q (q (q (q (q (q (w 0x23f465988fa8bd3 0x20d44b98aea946f 0x3e641d04a4d82a6 0x44501886c94d3) (w 0xbec05585e894ff 0x240a055c51b0a32 0x244a53fc07314fe 0x358a541c7431966)) (q (w 0x39c43ba4a8785ce 0x75c1d488291276 0x3ac07b89bb12f2 0x2a9653f823b0022) (w 0xb061c482c1076d 0x228c49d867b0ee9 0x20a446085b50b5e 0x26ec4bc81d70752))) (q (q (w 0x21d40da83a883af 0x11a427a43a990c2 0x23c0c38cff0f8e 0x1c4437f852b0a26) (w 0x13d67178ab888d3 0x2294388877508d2 0x441d484ff036a 0x1c4421b84f488d3)) (q (w 0x1dd416088a512ee 0x75c0a583a908d2 0x1cc552801109fe 0x75e53f823b05d6) (w 0xe9c1d082ad1f31 0x15744fe42c1832a 0x209443388090352 0x6a40d988048753)))) (q (q (q (w 0x2f605e887488d3 0x36441c44f58de6 0x6a40c3882f080e 0x1e9416040d987fe) (w 0x39c449d42c190a2 0x25e6160881e8cf7 0x101c1738d631071 0x25e433d882f003e)) (q (w 0x1dd409480850112 0x13d406c8a8b16b2 0x1d4407b80eb0022 0x3c402b80f90e96) (w 0xb1435340d9800e 0x14ba27ac6450d16 0x249427f86f301b2 0x8ec53f81d7026a))) (q (q (w 0x1e3415380c881b3 0x3d8403a84a50962 0x1d2c04b87590f82 0xbd401787490ea2) (w 0xcfc2be80b905b2 0x2094404811b1a9e 0x14642468057000e 0x1d637184ff0a36)) (q (w 0x20f40a881770e99 0x1b8c27f851b079a 0x3d8453440c98352 0x5e4017874b012e) (w 0xcfc2be82db05ea 0x6cc03a80c91a9e 0x1c008818d0352 0x13fc28d851900ae))))) (q (q (q (q (w 0x6c2eb40758dc6 0x1bcc00880bc812f 0x3266a888d8817b 0x9c42d780ff02d5) (w 0x24ec460867b06ce 0x2ac16b830f071a 0x1dd437f80070236 0x354441784ff0192)) (q (w 0xc3c591860c8157 0x1b2416b87110dfe 0x2a0c08d8751001e 0xf4c1ea8f270ace) (w 0x2ac21b84070802 0x123402b83ff000e 0x3e27f851b0a32 0x1f042068d6311a9))) (q (q (w 0x5e4017874b1aa2 0x15f416b82db05ea 0x2f40078d4f067e 0x14bc02b800700ea) (w 0x29fc09a89250de6 0x146c28c848d00e6 0x8ec0eb84ff01b2 0xe0c125400f8dc6)) (q (w 0x2fcc2c080c480e7 0x160441f4075911e 0x241403a891e8157 0x245203ac00f026a) (w 0x1bcc16f8d631242 0x1d42e081b506de 0x21dc09a84ff111e 0x1d600788a70022)))) (q (q (q (w 0x13fc0d38a2b107d 0x1f5441f40bd914e 0x3ac48f893d0b02 0x1d448280bd15d6) (w 0x3c453801110ee 0x2d5203ac5130a56 0x2f66b186db0c8a 0x21dc1ff8407122a)) (q (w 0x1bcc27f852f0022 0x17040da813506de 0x4443b88a700ea 0x1f145c44075801e) (w 0x3161ff8437080e 0x1f3a06cc2df1ac5 0x3ac03a81351ae2 0x5ae007801110ee))) (q (q (w 0x17740b585150be1 0x243c0e180d9122a 0x3ac16f882b060a 0x4400788770dc6) (w 0x247a0ebc93d02d7 0xa0211dc58117e6 0x10343de87c10f06 0x232437984ff0a5e)) (q (w 0x6cc06c891502d6 0x15f446d8187021a 0xdbc0d4883f0b0a 0x8ec482801110ee) (w 0x24840eb800f026a 0x1bcc27f80d9122a 0x440078877026a 0x245454387fc82d7)))))) (q (q (q (q (q (w 0x2d640948407010a 0x24140c381a911b6 0x3ac07b883f0276 0x14bc492801110ee) (w 0x1d4007816b111e 0x4ee09a84ff0de6 0x75e3268cfd1a1d 0x10343e089a1121e)) (q (w 0x15c1ff88c90de6 0x236c28d848d079a 0x13fc37185190af2 0x358c36d8b548477) (w 0x4ec11d42818c8e 0x236c1408915011e 0x13fc379852f07fe 0x1d40b5888f124a))) (q (q (w 0x3c0088877026a 0x1d43e3890480eb 0x14bc1ff801110ee 0x236c09a84ff0de6) (w 0x4ec28d80c5001e 0x4d400788770a5e 0x4437986e309fe 0x217c60e8874801f)) (q (w 0x33b203ac0eb0022 0x4a4494808700fe 0x16044128109034e 0x4427f86e30a32) (w 0x15746628cc2818b 0x1d4062886d036a 0x4b203ac01110be 0x17042ca855f19ca)))) (q (q (q (w 0x316008852b0a26 0x21d209ac5a9001d 0x31443681b51606 0x316007801101d6) (w 0x209435d80e10171 0xb7c594892906e2 0x1b8c27f851910c6 0x14bc02b840710e2)) (q (w 0x219c06285a9124a 0x13fc430885f00ea 0x1d600780110de6 0x70c062c6630bdd) (w 0x5ae1018a268277 0x20f211dcc1d1205 0x261c11842a7983a 0xbc43a980b686df))) (q (q (w 0x77c17187f8816f 0x2da178c3090606 0xa9a05bc0f501de 0x8ec0d385a70b02) (w 0x8044fb40ef836a 0x201400f8db1105e 0x69c0d885a70b02 0x1ce1c380728477)) (q (w 0x240c153cac91362 0x434090823b1006 0x1d40da80ef0202 0x264c41e40ef826a) (w 0x169c2c08c1b1dde 0x1bcc29585130b82 0xb7c5af423b801e 0xe0e18481d9130a))))) (q (q (q (q (w 0x1d41c1847f1569 0x8ec15388028707 0x2a0a11dc23b1206 0x4c42ae88d9080e) (w 0x14bc1ff87fb00fa 0x1bcc37184ff0a36 0x404086823b0efa 0x1d4077838301d6)) (q (w 0x16042d340ef826a 0x225405c8a128477 0x46c08e81870a5e 0x1c37984ff124a) (w 0xa9e624823b1136 0x2cc5184383937a 0x26c410083cd07fe 0x13fc28d852f02be))) (q (q (w 0x272a059c6f30dc6 0x10240fe8229051a 0x226c0d980b305fe 0x48441487f90476) (w 0x424080810d0246 0x1d4452838301d6 0x2462059c0ef026a 0xbc21c1c89b0476)) (q (w 0x2cc45282a716b2 0xa9e03a813501de 0x146c29784370b41 0x1bcc37184ff12ee) (w 0xe0c2e082a701d6 0x4d403a80ef0166 0x69c11d88268167 0x8c2077c87913a2)))) (q (q (q (w 0x21e211dc2291e0e 0x223403a80ef1f02 0x373a03ac0b3026a 0xf5474240b38aba) (w 0x34cc1ce887481df 0xa9e00780750022 0x1824178c18d16e5 0x1c0c438840710ce)) (q (w 0xb7c1818b3b066a 0x2b0a1c1c3930e56 0xe842578e890682 0x46c0c8873302f2) (w 0x20942be848d06f6 0x3ac084893d0a36 0x15c153886d0706 0x4d461a89250a5e))) (q (q (w 0x1d400884ff10c6 0xa9e37986e3001e 0xe0e48989c71071 0xe7648689c7106d) (w 0x23ea200c24f074d 0x111a23fc8d3030e 0xc647bb44b18912 0x3bc05b85171afa)) (q (w 0xefc54b837b0e12 0x249406d852f00ae 0x1bcc37184ff0b4a 0x2de03a8135001e) (w 0x134c54b86b51449 0x4bc0c6802b0b96 0x157c5758d7d0a2a 0x2dc2e08d331ae2)))))))) (q (q (q (q (q (w 0x15c1df852b0a26 0xa9c09a89250a5e 0x1b8c03a84ff086e 0x3dda05bc00f0de6) (w 0xefc1bd811b0172 0x14d42e5431980ae 0x123421c83190b82 0x144c05b893d0a36)) (q (w 0x1b8c27f852f0a56 0x1d409a89250de6 0x14ba05bc2a7001e 0x146c24689250632) (w 0x24f437186f309fe 0x10e4687800f01d6 0x14bc05b80eb0a36 0x1b8c03a84ff026a))) (q (q (w 0x20ac23f40b78de6 0x1d4c0168ede8633 0x12bc18c8c3708e2 0xdec35e87090e66) (w 0x15c1df82a7152e 0x1bcc37184ff0a5e 0x4d449280db016e 0xe7223fc00f00ea)) (q (w 0xe761d183351a86 0x1af40c585f10176 0x2a5c1bd813d09ae 0x2b943cb87730f96) (w 0x63401585cb094a 0x15e45758d7d0a2a 0x17046998d710afe 0x14ac28980db08fe)))) (q (q (q (w 0x14bc02b83bf186a 0x249437986e309fe 0xa9c0078075026a 0x1d4c7b8447f816e) (w 0xc641ed837b0236 0x1bcc2978057077e 0xe8a18cc48d09fe 0x2b0c72084d79d5a)) (q (w 0x14d62ee87330d06 0x14d43418e410739 0x1294744837b0e66 0x15e4575818d0b96) (w 0x123418c85c11a66 0x144c23f893d0a36 0x15c1df8c350a56 0x1bcc37184ff0a5e))) (q (q (w 0x3c03a8135124a 0x234a18cc0b7054e 0xe762ae80c91996 0x23ec401864d14bd) (w 0xe74098447f91a2 0x6cc3e38812873b 0x11fc51283ff073a 0xd041d182a1055a)) (q (w 0x1d4c74483db1586 0x3ddc7b884af0322 0x46c38387090e66 0xefc61a8a9706f6) (w 0x1bcc27f852f00ae 0xe76246800f124a 0x26d459382990c19 0x7c04782df1362))))) (q (q (q (w 0xe74699882f107a 0x404086893d0a36 0x2dc18c80eb0212 0x4d429783ff054e) (w 0x1b8c007807509fe 0x177461b40b78de6 0x30e3f280c2854f 0x17c41b886bd1321)) (q (w 0x80c443802b0616 0x2e45bf885d1afa 0x2dc42f887b086e 0x36c28b852f00ae) (w 0x1b8c37984ff0a36 0x440078135124a 0x97419a865a8633 0x2b0c05d8887049a))) (q (q (w 0x1ccc0c585350cca 0x1fac09e880b06f6 0x1dcc0d2802b004e 0x172c4138d7d0f7a) (w 0x34cc2bf857915ca 0x2224442818d11ce 0x23c14081870252 0x217c43d831910fe)) (q (w 0x15c1ff8c350022 0x146c06d80eb0a5e 0x1bcc0078517124a 0x4d444686e309fe) (w 0x13c0b700ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,139101979811997),(6,747667365320114270),(7,567511834144989269),(8,57180443811881),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(19,3911178165822132092980),(20,8818295833249102749797),(41,138553096519884),(57,12953575596),(58,3911178165822132060212),(75,981897982156013608),(81,65894021054729772913016965),(85,9371648620262064889941),(86,1035947774888738918),(87,292758717542432797),(89,1013420427815583879),(91,6678198793423802769460),(92,17614157423670534124192275966462148614),(94,15503769769),(95,1139536060788539456),(96,127557308907631),(97,960671696435120800623881388044),(98,8744279165676485885988),(99,140200618262592),(100,1135030812498198600),(101,98967322140813),(108,15503630505),(112,3210102791484643377171),(113,896324638145159302),(119,2150158272886700121074969509773318),(138,139102516584605),(153,1013427027099844741),(154,477438741481971797),(155,129757876101316),(156,139104060022949),(157,8744499848655498158178),(166,123709554925716),(167,1148524019999645856),(168,1139536612959887380),(169,106113677393948),(170,1148524019664027805),(171,1135017616814973060),(172,140200685936797),(174,999898081778991156),(175,125906699329705),(181,127006345150633),(184,58035007166108946034851892),(185,36875705900513246224834593),(187,123708548612265),(188,2150158273491421285300415744196626),(191,8818075149170713075782),(193,139650929770524),(195,123708548391060),(209,5152252032179510946872818614304915),(221,981897982155915292),(222,123709957939360),(223,99515802632276),(224,125908511531209),(230,140204712902837),(233,10773132750418941878276),(234,10773348923201055662084),(235,4645169510981085205738578611200065),(251,1324083581899038726),(252,1324114368627269638),(258,8560329705974398263431),(267,1148557009711014095),(282,35667148993257142550298631),(283,12148088965),(284,617050326775963686),(285,54408155911284314405404804),(286,118761551274131),(287,76473782525575437367001108),(288,1769972931565568044),(291,8781695134059420057773),(293,12483674284),(299,238715522013962260),(306,981897982156111924),(313,76471494859125663271723153),(317,140204511649982),(320,127007083511977),(323,140204511576257),(324,3837314620635906121735),(330,1148544913942175945),(338,1148557006153785504),(339,35062686155517870314504269),(344,11215841098488600633360),(345,14905446628856175140905),(352,14906752695288235204625),(355,106115489857681),(366,1130533264413204676),(376,88519209394236),(378,32988905898004),(382,900801844728102964),(384,1031427681311695017),(387,125909249401001),(389,1556646),(393,16510337205),(395,7121168344774156394517),(397,418870503634346005),(398,882804489857040436),(399,140200686117036),(400,15503704236),(401,139100905914525),(402,103915996954781),(420,1008923427472842921),(421,106115557081245),(423,9298230997419579539660),(425,106114684551325),(426,125907236135081),(427,138551418142772),(432,125906229502109),(433,140204712566953),(437,1135012671898681519),(439,1044937379474096264),(446,69826907979835),(448,105015844151461),(449,1035927430030475292),(450,139101174472878),(468,68008276125903987440582672),(474,140204243140780),(477,80273342496835),(481,125908377215123),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(494,11953868503918762827780),(495,11953940561512800755716),(496,11953940565911115702276),(501,14295834757),(507,954875284611965060),(508,1026932878649892996),(509,139105066721452),(510,1026937276964839556),(512,292766964148117536),(516,139100905971886),(520,1040457421158785193),(521,127008023060627),(522,140204712632501),(523,12027736550504854511622),(534,1035945575865450695),(535,963883583378350217),(536,1035941177416278150),(537,67793203943233542471120168365641449495),(538,1035945575865442438),(541,17114218668),(549,8412688185644134318228),(551,12148048020),(554,32040297616812779986280454),(556,127008694149255),(564,123705862881296),(565,139100838830254),(566,1148541615004549255),(567,1139548157161939118),(568,15053020595190753755202),(570,112709740839044),(572,7084310877176479653952),(573,113809252466820),(576,120406322233476),(577,60480052568102),(581,468429892288651341),(584,8412697195593711812805),(586,959366238379032733),(598,17114579116),(600,3837341644433029365768),(601,1148557006153883817),(618,1148557009710751934),(619,2353017036080757928150957761601568),(634,1148547662855119017),(654,50583239688212),(655,53330676514864),(658,954875284611965093),(662,12953534641),(664,51682885550102),(667,108313439240333),(672,122060287959238),(675,1013428677844263113),(692,140200686035104),(693,1148557006153965749),(694,140203236270257),(707,12953321629),(711,572010485097168925),(719,9076843046387410583687),(722,572004986935435337),(723,6235436397760904618069),(744,8043748802220925706372),(749,8375344284202294607908),(751,140203236540585),(753,15436906723),(756,157907635325470618735462604840608546832390),(761,123709555335328),(772,123708548317332),(773,1031448024156020871),(774,139104999694510),(779,1062976519612530855),(784,1071984270166769830),(786,125906229469331),(814,118758598410375),(815,8560262142083443769477),(816,123709488275652),(819,200118431744044),(830,1135037413527748780),(835,1648378493358686254),(836,1648386740299874350),(844,1148557008502694056),(846,1144045712428351662),(847,106115355779241),(856,54429382639636),(861,69825297104947),(886,118761685950662),(902,1139540463600345245),(903,77078356160942575187574974),(910,1144052860663316666),(921,69826371108926),(922,118761685516423),(928,140203706269886),(929,1135032463845400645),(930,1751936540138848260),(931,76168082542343524180443156),(932,1769950938648330244),(933,1787965337157812228),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,945855437886095507),(939,1139540459775164573),(941,468412297619251205),(942,135255165485222),(943,981897982156251301),(944,71939646596761015184359593),(945,1040433780048076967),(946,17114636395),(948,1008912429335969844),(949,3252503),(950,9408979023550479843517),(952,3318043),(954,17114169513),(956,139105066647721),(957,3350821),(958,1139516820744904864),(960,3252519),(962,3350823),(963,139101174309024),(964,140204712566932),(965,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(968,727944410248868925175312482327),(969,3350833),(970,14352044320389790793794),(971,14499618272979467206722),(972,14794766178158820032578),(974,900812843401150480),(975,9408699764637844086932),(976,16980475965),(977,3350845),(978,14905446628856040955950),(979,140203236565190),(981,3252549),(982,3285317),(983,3318085),(985,1139536613766406320),(987,3252551),(988,3318087),(990,14942340130748496445506),(991,125909182521477),(992,14610298737421724516418),(993,140199880630407),(995,123708548628649),(996,1139536612960837796),(998,139104060031133),(1001,3219805),(1004,3318109),(1005,1062973220607885481),(1006,80273342496875),(1007,116010624778388),(1008,756685010740740136),(1009,1026900988382969956),(1011,900800198816596040),(1017,954843394345042004),(1020,864771401797632064),(1021,138548264091780),(1022,1143994578694602878),(1023,963850593599782998),(1024,16980082861),(1025,1008886589873487968),(1027,118209446748295),(1031,9408979011455716950044),(1032,657604719426961424),(1041,127005338443912),(1045,125906229469332),(1046,1139531116745236680),(1056,1108012515215138985),(1057,1013427027636813958),(1058,3984965149812410720297),(1059,9372008966515296960686),(1060,810728206269186100),(1061,9408969986663605567636),(1062,59380540940324),(1063,118761685827750),(1064,4362461201),(1065,140204713132254),(1066,8523422693281852891271),(1067,382843355748802580),(1068,17114341554),(1069,972894629648187524),(1070,69218382681307851570864180),(1074,981901280825409620),(1086,127554691563655),(1097,3984965149811403989012),(1105,981897982156210240),(1109,9408979012007151444116),(1111,1148544912331448513),(1113,3984965149814021595204),(1115,35062686146492527439945764),(1117,3837377668281373466665),(1118,123705595429000),(1119,4058752127208035762198),(1120,140204712902813),(1121,1134992872366907445),(1123,125357748199465),(1125,19275956037725488262696618093675855876),(1146,981902380337037398),(1152,1008926177124515936),(1157,140204713132223),(1164,105557411659804),(1166,1144034165945630846),(1169,1148548762434142399),(1170,51682885672982),(1171,69825297276990),(1172,106115020243101),(1173,9408812373322977894601),(1174,463922444504735766),(1175,1071984270166614182),(1176,140203706269907),(1177,19275956037725488262696618095085256710),(1178,8043501078399339872396),(1179,51682885394454),(1180,1139540462594072724),(1181,17114833132),(1182,50583374045204),(1183,1148539965267435730),(1184,7969952817076222886035),(1185,130304208306228),(1186,130306355789908),(1187,16980566252),(1188,4353927054535982620742),(1189,17114833084),(1190,118761551708341),(1191,1139534413736255645),(1192,17114833125),(1193,140204713099486),(1194,105561572802624),(1195,92367433269288),(1196,274854729019115366590001463342),(1197,123709958062281),(1198,2150158270771006118245676999884844),(1199,140204712566957),(1200,119303454752840),(1201,119303454769224),(1202,35062686146501874832449572),(1203,1139538264443338948),(1204,977386677893398592),(1205,8707894651363880632489),(1206,127008023134409),(1207,4686004479957704302662),(1208,9335097462319832539309),(1209,1008892638194090080),(1210,972894631594926281),(1211,7084310920608866697280),(1213,140204713017532),(1214,999917878962102407),(1215,1148541614467653767),(1216,1026943867390058592),(1217,81919253839900),(1219,12483698857),(1220,106115489931424),(1221,15101141152),(1222,16980418748),(1223,1143996227424780340),(1224,69827176415294),(1226,262470492037476332793191841836),(1227,7416428880081804624008),(1228,382851052867067933),(1229,117110606307475),(1230,106115624304809),(1231,968384434159108228),(1233,1148547662922252463),(1234,16510238783),(1235,139104999710901),(1236,16980590653),(1237,118761685950612),(1238,17114316978),(1239,8560185559446818193543),(1240,12752068743),(1241,47834460618772),(1243,4280113054991763529764),(1244,139104999612573),(1245,123705863176220),(1246,12617949332),(1247,8560262140434176327816),(1248,139103321989289),(1249,16980222140),(1250,1040442028197224580),(1252,140204712976574),(1253,12752117929),(1254,806208108530794516),(1255,17114325164),(1256,810736450055700532),(1257,954851638131720256),(1258,4280113056093489889316),(1259,88521222914112),(1260,16980082797),(1261,118761551470739),(1262,572022030372397118),(1263,1139541563179573456),(1264,122060287959206),(1265,1139532766213980314),(1266,1139541563179573424),(1267,17114833069),(1268,522464290582978580),(1269,1040442026653720711),(1270,1144045712428294318),(1271,1044930232648499336),(1272,1139538263033618601),(1273,14429864102),(1274,1071967223843987592),(1275,905329639316308104),(1276,139101174366365),(1277,454896551270359060),(1278,972888031169249425),(1279,118760745992337),(1280,1139538264174731440),(1281,17114833065),(1282,8560320698775009566884),(1283,522463190534496276),(1284,69823350833184),(1285,69825498456112),(1286,1148557009711120606),(1287,262468981064678267941168398340),(1288,2150190453584585897409895756611588),(1290,2150183033198643116711202311913476),(1291,572010484829143110),(1292,9335097462319832735940),(1293,9335097462319832735908),(1294,69825498578976),(1295,4280131071041755308100),(1296,574473094970082794893888102536),(1297,3837377660034230853670),(1299,127006345150630),(1300,9335160511064878760114),(1301,436895898602479645),(1302,3726625148993387438100),(1303,123708548390981),(1304,8412616123095850721344),(1305,126457998540934),(1306,130857454665901),(1307,8265033150663676952672),(1308,140204578291884),(1309,97311141625888),(1310,454914145604223049),(1311,4280059002999135305748),(1312,8412616116498780954676),(1313,2576168112700570624422407651729452),(1314,8449581680390435315848),(1315,591805464962424588981524570308),(1316,12617949348),(1317,1071980419862626473),(1318,554661822953488520714312744988),(1319,860257356004376686),(1320,125906699329709),(1321,85771571437601),(1322,382843355278901268),(1323,99517749108884),(1324,6936696433976766767237),(1325,9335097462319832473764),(1326,887272903971323924),(1327,127555161366663),(1328,4280081520999218651204),(1329,436900846605959197),(1330,1148557009711120574),(1331,8560320698775009263749),(1333,62870636653085369849487502),(1334,16510337075),(1335,7674624745369370738828),(1336,9371909852130196578344),(1337,1126035161941188755),(1338,1040437078246555688),(1339,88517196365904),(1340,436896998315434013),(1341,1134992874514653269),(1342,7674566190327676371077),(1344,69825498677277),(1346,122060287959253),(1347,15503532179),(1348,9298023808193998979227),(1349,1013420428419661972),(1350,292766963879641105),(1351,76169411045732989051043988),(1352,118761550553109),(1353,8302007728900203405472),(1354,572024230804963393),(1355,69827176357953),(1356,4280131071041755045924),(1357,8412530547011919970441),(1358,1148544912331448496),(1359,13825794191),(1360,126459138875433),(1361,139100369068205),(1364,139650863194285),(1365,74357239914028594649227462),(1366,8523409192380991725769),(1367,118761685827731),(1368,1148555359034204353),(1369,1031443076219551949),(1370,106115557138606),(1371,454910297112084500),(1372,68916151280401209981665300),(1373,4353927054535982620710),(1374,1026924081684324520),(1375,135253286338695),(1376,6936754985170774499476),(1377,314470321470415540720478142508),(1378,35667149065321336745304102),(1379,1139534415078531240),(1380,1139516820744937641),(1381,8597223188624259563698),(1382,118758464290951),(1385,1013428677173125280),(1387,1013431976446255264),(1388,8302007728900270579872),(1389,1013428677844263072),(1390,139654889914463),(1391,463918595878494230),(1392,16510238759),(1393,14496825477),(1394,123314344747336099095494722),(1395,76471494881612320024969284),(1396,12953551008),(1397,8265105231901711663252),(1398,463926292795432998),(1399,8818075149170713051206),(1400,140202833797265),(1403,527425930801860485694884692004),(1404,9076843046387409870919),(1405,126457259827241),(1406,139105000005820),(1407,123709487841416),(1408,292763116058705949),(1409,1139516820744831124),(1410,15503630511),(1411,124807187701924),(1412,76170776109298042581254292),(1414,9335065929974206136480),(1415,1067447680156934276),(1416,1148541614534877382),(1417,1040457422433992870),(1418,3837283095438514528273),(1419,15503605895),(1420,35667370430758768689618982),(1421,1144019871287713966),(1422,1031423832416747653),(1423,1148555360443285615),(1425,140204712542383),(1426,16510263471),(1427,1130501371528659038),(1428,15503704245),(1429,896281203341713490),(1430,9408911461862038323398),(1431,1148541614534877394),(1432,1359935),(1433,555361926702991462843680771187019614527511),(1436,468430992873930790),(1437,1144049558168707220),(1438,17114341557),(1441,7859218307238809895077),(1442,972895731106521223),(1443,8523409190730717511816),(1445,1044962122311188646),(1446,1148553160883159219),(1447,9076870068535266418886),(1449,7969952822021810364549),(1450,1044962122311188649),(1451,1148553159809417388),(1453,1130533264211607716),(1454,1139540463466348708),(1455,135252883685548),(1456,123709488226505),(1457,463922444504809545),(1458,76473007636265341965115548),(1459,1071984270032773325),(1462,126457260343401),(1463,99516809379987),(1465,69823350931488),(1466,463926291520200745),(1467,8302007721203017785480),(1468,571992890360987677),(1469,15302557813),(1470,157908300264026684373581145366796356141092),(1471,8486403092793753395252),(1472,1148547662922703024),(1474,982960057972650308992139182084),(1476,9371972920119111884869),(1477,959366238378991749),(1478,99517144924293),(1479,1144039663100477545),(1480,1026937276695650388),(1481,118761551454356),(1482,123709958062287),(1483,140202833805519),(1484,13429698115552707969092),(1485,15302295669),(1486,1026930678283706420),(1487,138553767559273),(1489,1148544910586355878),(1491,140203236565161),(1492,454896551270432809),(1493,117112082432069),(1494,68915708509049480019157140),(1495,6087948019062310453316),(1496,56826191711672146827321412),(1497,9334507411593541099561),(1498,1148557009710989502),(1499,1139536062668251304),(1500,69825498677280),(1501,1130538760897487046),(1502,53332421550112),(1503,1148555360442638431),(1504,139105000063037),(1505,1148545463832068262),(1506,522470889196527684),(1507,572010485097603104),(1508,1148557008100319422),(1509,495453140528414790),(1510,16980082875),(1512,65289669037080275546341511),(1513,626454486070312257876531126340),(1515,69826908004411),(1516,123709488275604),(1517,53331616145440),(1518,118761551708181),(1519,118211795820692),(1520,32988906012692),(1521,572024230804594735),(1522,887308094182588581),(1523,572022030170726447),(1524,752705931634138946563052240912),(1525,71334297995501146074955838),(1526,17614238548355979832402798062946484240),(1527,4021795574921199894572),(1528,4021795576570601553969),(1529,1144053405720756252),(1530,35062833733974056664997893),(1531,262470492148165809933201719312),(1532,1040453574143418569),(1534,25390246441303524251942918),(1535,1783494729120989230),(1536,522476387627212836),(1537,7379562373944026071057),(1538,1139542110049312935),(1540,4280099517803394138117),(1541,14942227534160608165904),(1543,4353900032388327940143),(1544,4280131071041889673252),(1547,35667149065323536305479753),(1548,35667149065323536439697440),(1549,106115557138460),(1551,11953868506667541897220),(1552,1148545463832150192),(1553,4280131071041889673284),(1555,980480551227314684194674253890),(1556,1139538263033618577),(1557,4280113054993441464356),(1559,4021809092317285990449),(1560,4021732513529488326700),(1561,69826908086366),(1562,69825297129531),(1564,9076870067985376272585),(1565,1148544913740849353),(1566,118211795779732),(1568,103908211408928),(1569,1139548157496533024),(1570,38387748641262869798314016),(1571,436900846203305999),(1572,1139514621720789020),(1573,1026940575633997924),(1574,139101979844796),(1575,468400752277233669),(1576,436896997912928321),(1577,53332622876701),(1578,1148544913002537129),(1579,860257356004376670),(1580,1144030860094988372),(1581,14497128581),(1582,522476387627212868),(1583,572022031244599355),(1584,727944410248868925175312482310),(1585,140204712624301),(1586,69825498619933),(1587,135252682358823),(1589,1837529677708247086),(1590,12064648055249806393410),(1591,14905446628855839596585),(1592,571992890025566240),(1593,1108013067185963183),(1594,21103644601263457654040081686669410348),(1595,1148544913472413897),(1597,522468140417458244),(1598,1148541614467727558),(1599,8523368657784785150088),(1600,35667370430758769427931209),(1601,139654888955999),(1602,35667370430758769629257801),(1603,139104999669933),(1605,1148557008368713906),(1607,436900845800652817),(1608,7822068058931142991945),(1610,138000857333908),(1611,7674633752568625479820),(1612,16980025517),(1613,8560262138234951311495),(1615,7564011834922329342097),(1616,1148555360443285679),(1617,17114833101),(1619,3837359659931050475552),(1620,35667149065325183559393312),(1621,1067478469435760772),(1622,12027664488512367419431),(1623,4353900032388126875727),(1625,127008962560169),(1626,5922750837791199965689772211765252),(1627,140200484135007),(1628,515044718053547161499015979150),(1629,436900846606229533),(1630,553999385324347465),(1631,8302034751047723458720),(1632,1035950524204638342),(1635,140204713033900),(1636,122604070322238),(1637,16980590821),(1638,9372053980518385336494),(1639,144296340871766825958790567160883603275780),(1640,3837377677628094857224),(1641,4990042280206309504228332823380116),(1642,609136020865042665328319463561),(1643,1044961021390258340),(1644,1044961021591658672),(1646,554007631661555734),(1647,8744279165676485886020),(1649,12752117895),(1651,972865490375549061),(1652,123709958037705),(1653,950370032092782724),(1655,1035950523265114246),(1656,74357424381469331744686214),(1657,1004356048922083357),(1658,54432000286740),(1659,1144006672785416293),(1660,572010484694515741),(1661,51682885648406),(1663,954862087519248519),(1664,1026937825176912004),(1666,9334921799940239065116),(1667,1139548160047677613),(1669,1044961022799421613),(1670,53332153073696),(1671,53332153073729),(1672,1062977070912282788),(1673,87971467501701),(1674,1108004270019092678),(1675,74355948470745069173530697),(1676,130857722839121),(1678,4021795574921199894565),(1679,19276016979050135353452984489724117058),(1680,3837386685927331012616),(1681,118761685328007),(1682,35062686146509021792247844),(1683,1062977070509400240),(1685,454914145604149268),(1687,118761551708293),(1688,8449631216137508806790),(1689,4685909891720541642781),(1690,123709354033333),(1691,123709958054089),(1692,1148539965468762310),(1695,74357719601440902302261449),(1696,55529833930793),(1697,1031427680908943508),(1698,140204511650014),(1699,69825498636355),(1700,69823350833169),(1701,140202833731774),(1702,118760746066080),(1703,382841706011574301),(1704,123708548391072),(1705,1040450275608510662),(1706,70126147096801536703266948),(1707,139104060186781),(1708,139101174309021),(1709,118760746066068),(1710,1182071540700742918530658710458490007455080480),(1711,8744788132365077880980),(1712,8449581680390569533588),(1713,15503605929),(1715,1139534415481462938),(1716,972880884343742597),(1717,1108004270019068111),(1718,123709555220628),(1719,628947897160025246943046983890),(1720,53332622934081),(1721,292768063391268881),(1722,999917878962151559),(1723,53330676531248),(1724,123709958062237),(1725,671100120179580978),(1727,118211795853513),(1728,118761551708317),(1729,14430150813),(1730,70125667499474967975755911),(1731,114905475432540),(1732,1139534415078588564),(1733,123709958062273),(1735,1062977069368484009),(1737,1062977069368352943),(1738,125908377215157),(1739,118209647952019),(1740,1148541614534877392),(1741,8560262142083443753129),(1742,139103590383803),(1743,1071986467646464175),(1744,1013428677844263047),(1748,51682885648454),(1749,792726454291046533),(1750,869298093518225553),(1751,53332622835729),(1752,53332622778385),(1753,1148541614736162970),(1754,117110136520868),(1755,140201759989950),(1756,1108007568822436055),(1757,99517749108869),(1758,972877036052947077),(1759,8265105231901107585169),(1762,1062977069301235887),(1763,1049465172316979241),(1764,436884902144081949),(1765,65289927291497307614773383),(1766,123709958054086),(1768,1139541563179376841),(1769,53330676531260),(1770,14430150804),(1771,14430150837),(1772,118759403815059),(1773,135251876954175),(1774,8560262140434176311432),(1775,69823350874141),(1777,8560302678878136598664),(1778,1044962118485704840),(1779,16510140563),(1780,1067469673342738564),(1781,2398315442904628437009),(1782,531478088182808646),(1783,125906229543045),(1784,1144037465621381325),(1785,69521536667095274670841990),(1786,118760745992327),(1787,35738289143837),(1788,139102516682933),(1790,10738532373),(1791,140202833797318),(1792,56631627399206),(1793,103912372183072),(1794,17114341542),(1795,454899300049502253),(1796,292763115857453076),(1797,70126147164364328548991108),(1798,1031430430090764457),(1800,74357498236005667703169159),(1801,8818336396986193051784),(1802,135252682432678),(1803,999917878961823879),(1804,999917878961578119),(1805,16979435581),(1807,17114832957),(1808,139652338819167),(1809,123709555335361),(1811,572010485164728352),(1812,95043462333967462457727414593742225031099345015054342),(1813,12839352759550854438940),(1814,123709353959584),(1816,124808865546388),(1817,53332622811168),(1818,21103746035597721608254844369900052517),(1819,12876304794493026664514),(1820,2150165702038314504837535380291612),(1821,69825498456124),(1822,160630559239959004033855856661615127732228),(1823,144294679032498808326202026140991415001134),(1824,1182071540700742911102716243291304700766699552),(1826,531476438915366919),(1827,1108016365787996326),(1828,130857387729065),(1829,8412679160296561352741),(1830,1135017066924613713),(1831,110016086971624876998492201),(1832,135251877028009),(1835,1071984268623061157),(1836,19275834343267866352692088810019897350),(1837,32038674249289998237229062),(1838,17114243238),(1840,122060287959250),(1841,122060287959187),(1842,1139538264443191472),(1843,9335097462319765594288),(1844,4280099517803394310164),(1845,16980476083),(1846,17047535735),(1847,123709488234689),(1848,1067448230181314708),(1850,8191327264454791561351),(1851,1728702),(1853,864795044384989340),(1854,3394583752918373408805),(1855,968384431541878929),(1856,572010485097619518),(1857,8744770122914773704864),(1859,117111478845588),(1860,2150187984958800258232302042628102),(1861,8265123243004034801759),(1862,436895898468089885),(1863,69825498677328),(1864,1013428677374386321),(1865,1148555359906750654),(1866,71335183677961894102401192),(1867,87971467427973),(1868,959376132037197956),(1869,69823350833181),(1870,118761551192200),(1871,69823350931504),(1872,97315302678593),(1873,7969889742489767706758),(1874,15089828501747421724676),(1876,16510263462),(1877,10773132750418941878293),(1878,4280113054993776877613),(1879,15089914069593136472110),(1880,8560257638483816398993),(1881,2150190453584401461496005454520324),(1882,252564251418715710793019604996),(1883,31435871794169839217975337),(1886,35738154827793),(1887,9076770979996205637767),(1888,140202833797333),(1889,69825632854081),(1890,1035941177416278183),(1891,1328598175166021636),(1892,90713736257556),(1893,118761551569053),(1894,118757994406023),(1895,950323299224297492),(1896,810742502202318997),(1897,851244104804614164),(1898,91816603738213),(1899,4686022498754864357455),(1902,463926292795170823),(1904,436895898468458528),(1905,105007723020320),(1906,14905541226988472623148),(1907,292768064666312721),(1908,52231164887063),(1909,1071986468787191953),(1910,114905475375169),(1913,4538430527368699109414),(1914,2251609936497483573855380341899308),(1916,8781713125361339580448),(1917,702640713217327184),(1919,118761551102085),(1920,118210990252180),(1921,217710617788460),(1922,17614238560735380151424584671998345233),(1924,92919471177861),(1925,118210990252192),(1926,436884902143926289),(1927,436895897461628957),(1928,119989023840511190087385094),(1930,1000293939048362536085582250013),(1937,35667591764660558150385714),(1939,262472305979671133941301526556),(1941,6612357715470792687868834457649158),(1944,67792777977970753722514664202713972768),(1946,88859885123832280323784710),(1948,1139534413736353968),(1949,69826371084375),(1950,17114243244),(1952,76473265800574643062292574),(1954,1148544912062988454),(1955,1139536611953852444),(1960,97867675975782),(1962,292763115253374996),(1963,3726535066004918345748),(1965,8523409190730717511876),(1967,810745250981388420),(1968,454899300049461268),(1972,17114833077),(1975,16980025501),(1976,8275537590727082831315641160974398),(1978,123709555335325),(1979,21103644606216427290403542375573471260),(1980,15101141149),(1984,16980123808),(1985,16980385985),(1992,1139536613296603300),(1996,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221205dc85d1481 0x3ac28a81870b4e 0x3a9218cc01110be 0x2214572805707b6) (w 0xa04444840d0f8e 0x24f443d892507fe 0x13fc29780bb0632 0x9c008885f0de6)) (q (w 0x221a18cc0b7026a 0x1f1c442831903ae 0x2ec1e683ff011e 0x1bcc03a84ff0a5e) (w 0x9c05b801110be 0x2fc4864027826a 0x114c172836e80eb 0x193c10182811ac6))) (q (q (w 0x2ee27085d4816f 0x20bc07f813f01d1 0x92c3678d510fce 0x26c44e5830f149a) (w 0x111c3ce41d782a6 0x1c423484890252 0x1c1bd82c11ee2 0x253c4894319830e)) (q (w 0xdbe1018839113e 0xdbc20381d71129 0x1e2c126824b05ca 0xdc41bf830b1396) (w 0x22520ebc5c10a56 0x122422380c91f06 0x1a404281d71ee2 0x1d6418c89bb0252)))) (q (q (q (w 0x1d443a5875306fa 0x3e402b81870e92 0x14bc07580f101ee 0x13fc28989250a36) (w 0x3c00886f30dc6 0x75e0038135004e 0x1704064878712ed 0xe763e388948633)) (q (w 0x275c0d282c11031 0x1d2c3a98433106a 0x3e402b8aeb0ea2 0x14bc07580f101ee) (w 0x14ac28989250a36 0x3c37986e309fe 0x75c0038135004e 0x3dc403884b083af))) (q (q (w 0x15c3a9843280e3 0x146c29780f101f2 0x1b8c27f8007124a 0x4d4013800f0de6) (w 0x377c1bd8f7687b7 0x114e24683bd0867 0x13fc379852f0b82 0xdbc384800c88ff)) (q (w 0x362e083bd199e 0x101c006811b0171 0xef437983d507a6 0x6d41ce400d80ae) (w 0xffc23f800d0632 0x1bcc27f89250a5e 0x75c09a8027001e 0x192c33482dc801b))))) (q (q (q (q (w 0x5dc44a40b99996 0x14bc229800e86df 0x9c09a84ff0de6 0x11fe4e2828088a7) (w 0x14bc21c8d0f08a5 0x114e09a84ff0de6 0x5e2258c5cb11f9 0x101c51b85790236)) (q (w 0x340eb83bd07a6 0x13fc379852f07fe 0x1cca29ac135124a 0x1686772855f9586) (w 0x1ef42d0833d1c75 0x168624683bd1e4e 0x16822ebc709152d 0x80c25845a1881a))) (q (q (w 0xdc417c830b072e 0x12bc39687330d82 0x175c2d08e89094a 0x1bcc3718c351bbe) (w 0x15c2468515077a 0x12c605e88d4872f 0x20e432dc1a71f01 0x12c4140889f1226)) (q (w 0x23646ac882e8503 0x65c40644b1912a 0x193c2e5845f09ee 0xffc1e6889b08f2) (w 0x3fc3fd4479811e 0x2bac7c0803f107a 0x117c26485cb031a 0xb3c327823314be)))) (q (q (q (w 0x3e02332cf27011e 0x19942bc890302a6 0xa0420684b108f2 0xef41e6852b0a26) (w 0x7ba140c3ff091a 0x1d4c4fa898d0042 0x7ec238869d070a 0x117c118840d09ba)) (q (w 0x193c047823311fa 0x234408d82cf017a 0x28ac2be89031136 0xbac39584ff0502) (w 0xffc24683bd079a 0x14bc29a839700ae 0x3c37984ff124a 0x340eb8135004e))) (q (q (w 0x16846288e88801b 0xa063c087c083af 0x12341de8c3503ad 0x75e02b85810af2) (w 0x15ba1cbc0bd113d 0x3bc7b886c10302 0x145c1e785a51c52 0x14bc02b800501e2)) (q (w 0x13fc37185190de6 0x4a4160879c8303 0x60441781a90632 0x14bc02b874b0ea2) (w 0x4d40078925030e 0x3c407586f3000e 0x1b8c28c80f901ee 0xc66013800d09fe)))))) (q (q (q (q (q (w 0x10363a587510581 0x6944eb80571032 0x3e457588350a5e 0x169c07580f101ee) (w 0x14ac2898925127a 0x13fc3798027000e 0x3600681350632 0xdec160875900e1)) (q (w 0x143a587510e92 0x114c28d80f101f2 0x218c013800f0dc6 0x13fc379852f00ae) (w 0x4d4008800d124a 0x6d47c0887480e3 0x3403888610583 0x10341d440718022))) (q (q (w 0x266407580f101f2 0xc6643186e30a36 0x3c18c848d0865 0x14bc02b8863004e) (w 0x4d449284ff0de6 0x3400880710b82 0xea60da898a8633 0x1c4433831910c2)) (q (w 0x219a038c011001a 0x20940c081a90c12 0x1c428c80eb01ee 0x218c013800f0dc6) (w 0x44006892509fe 0x9540ea4071826a 0xb6c3bd82fb05f2 0xf541e9817915ca)))) (q (q (q (w 0x15e437184ff0b4a 0x196c43041798a2a 0xf6c43a817903ae 0x1bcc2978863001e) (w 0x28ac4128135124a 0x9c27f807110da 0x2cca0bcc011001a 0x14642e485c5000a)) (q (w 0x1c443681790a2e 0x218c013800f0dc6 0x13fc379852f00ae 0x4d4008800d124a) (w 0x3e2448440801b 0x1cbc488837102d5 0x195432c86f31902 0x16a439640278cae))) (q (q (w 0x3432a86590de6 0x80c308891080e3 0x4d632b865503e2 0x4443986f30622) (w 0x1c40b5c91b0dfe 0x1c6006888b05be 0x5e62cb817711fd 0x235a0c0c1af0b0d)) (q (w 0x2304545891b004e 0x165c41d88ff0352 0x21cc48b80eb01ee 0x196436482d70022) (w 0x1b8c37980710cae 0x1c62c5800d09fe 0x19540138c811ea1 0x1964364813505ae))))) (q (q (q (q (w 0x21cc371865709fe 0x9e379800d0022 0x1c428d83cd02f1 0x13fc371801110e6) (w 0x46006802711ae 0x1954008872d02d5 0x196437986c905ae 0x3432b86e309fe)) (q (w 0xd4c15a834a801b 0x1172008c1a71312 0x2cea013c4e707ce 0x1c616f8a5716be) (w 0x8c209ac48d1e4d 0x77452d416b885e 0x193c15c823282f3 0x7562cb8d70835f))) (q (q (w 0x75e15c81fd0461 0x1aaa0fec4f90bb1 0x192c2fe42b58d2a 0x296c12543198cd2) (w 0x1f1c32789ae86a7 0x6d43be43db811e 0x12f423b85be881b 0x1f1c27985cf07fa)) (q (w 0x2c1c1a9442f82ee 0x8cc14584090602 0x6ac1d84301845e 0x21403e87fa8357) (w 0xec66f485fc86a7 0x10ce08483250611 0x37a2180c1e10601 0x114e2ff85fd0082)))) (q (q (q (w 0x117e36686d1060a 0xc2417081d90495 0xd7c43c42e18606 0x1f41e54479904e) (w 0x192c1808319010a 0x2832180c1e10c4a 0x180a244c6970df6 0x5aa29ac66b07ca)) (q (w 0xb9449784bf130e 0x15be1018d63017a 0x180a207c40f0a5d 0x168632681e307da) (w 0xf1a017c02f10ad 0x13430945a5957e 0x3cac2e245a78886 0x182627685d88c07))) (q (q (w 0x2652332c4e90d5d 0x4d428c467b839e 0x132422041358a36 0x332c36983188d6b) (w 0x1b440ee87788da3 0xbd2368c6690e42 0x17a637588570bd2 0xb3c33880730765)) (q (w 0x1d3619187248e93 0x21123acc0f7107d 0x2c523b9c7290cc6 0x72c2f7477989a6) (w 0x1cf42618bb48f07 0xef4077479d8e22 0x1f1612b893281df 0x1f3e17a8e1b1125))))))) (q (q (q (q (q (q (w 0xc7a3eac6f91901 0x19c44e7483b8ce2 0x7aa460c9c910bb 0x1a3435648e784ce) (w 0xfdc1ae8c4c9243 0x17ec2fe804317ca 0x24f62f086690c7a 0x253e0d381091605)) (q (w 0x1a9a4bbc28b0c41 0x15b434589c91076 0xfb40f485fe9077 0x261662683f692f3) (w 0x143dd498983d2 0x1bcc27f85190c06 0x1c1c39246038dc6 0x15e474484af0e5a))) (q (q (w 0x249402b86030afe 0x1bcc27f8595142e 0x1d7c26e86ae9327 0x17ec389852d07ca) (w 0x24f4463475f8bfa 0x1a3c4f2499990ce 0x209431b8385106e 0x23ea4d0c35f0c52)) (q (w 0x19a44d7c86d0c6e 0x18a435686a709e6 0x23ec0da80be936b 0x18dc7c1886c9377) (w 0x26ee2968d9d1376 0xee40da898d135d 0x3400389931376 0x268451589b49327)))) (q (q (q (w 0xd341c2852d0d1e 0x13fc28989991326 0x15ba4c9c2eb001a 0x26861018231011e) (w 0x26ee16789b58a56 0x264a4e3c69f0461 0x264e00686291376 0x2bf46ce86d30ebd)) (q (w 0x28ac47e475f8cd2 0x14b441c8d2713cb 0x19a43af834d06be 0x27d631488711542) (w 0x27960da89e51071 0x23544fa87870022 0x1e1e00684ff1326 0x20ec4c9ccf7121d))) (q (q (w 0x266631489990ebe 0x18dc3538669121d 0x20ec1c288770d1e 0x26641a686290a5a) (w 0x26ee31489ba9333 0x27d617585131332 0xd341c2852d1345 0x18a4550866915fa)) (q (w 0x279415249a38e22 0x24544d1887102b2 0x3427f878713ea 0x221c31b885e8f0f) (w 0x21fa4facbb713cb 0x1d7c2fe85fb1312 0x144c4fa85e10cd2 0x27d63c3800d0c52))))) (q (q (q (q (w 0x19a4296868f0d4d 0xd644f283851427 0x3431489f5069a 0x18a44da49f58f0e) (w 0x26d64fa82cf001a 0x27d6314875f1541 0x23f42c081931c4d 0x20e44fa8871081a)) (q (w 0x2354444894f06b2 0x10363c3800d136a 0x21dc3af8637121d 0x20ee314883b11b6) (w 0x253e48a89a310e1 0x253c4cc83591075 0x245425988889077 0x1e1c206883b1376))) (q (q (w 0x2622206c00d0a26 0x24f42fe85fb06b2 0x2db443785e10cd2 0x26142fd44b38c52) (w 0x178418c866903c6 0x26ec4c689068f0f 0x10dc31d86350966 0x12d40b5483b8a26)) (q (w 0xe1434786ad0ec2 0xd341ae8763059e 0x1d86039832082d7 0xc2a0b5c52b02d5) (w 0x19a435382970536 0x5ac48382cf070a 0x18ec31a84b31076 0x18a4289840d086e)))) (q (q (q (w 0x15c75a440d801a 0x24942e280db01ea 0x1b8c27f8519142e 0x271a07ac5810b2a) (w 0x1d7c48444b38ec6 0x27da41dc6290c6e 0x20ec439808f0406 0x103446b800d1222)) (q (w 0x12ce04784b29077 0x21cc31b8a131211 0xd741a683850966 0x18a448888d71076) (w 0x1e1a259c40d001a 0x18d4439890902d6 0x18a425984370c76 0x144c2068911001a))) (q (q (w 0x219c3af886e82d7 0x20dc53188fa881b 0x6340da85a9131a 0x12ce16789f90772) (w 0xecc4c68389121d 0x18a420684b3059e 0x34319862b001a 0xa5c353440d82d6)) (q (w 0xe1433484b3938e 0x12c441b869f011e 0x12c61af834d104a 0x219c4378e6710d9) (w 0x1a9c33488fa9077 0x23c4e382971496 0x24944e088d0924b 0x18a42968a791076)))))) (q (q (q (q (q (w 0x12c41a68385001a 0x18ac3198629081a 0x12ca258c16b001a 0x250c04783850d3e) (w 0xd34258887f10be 0x18cc314840d06b2 0x10360b5800d0c56 0x5ac20686310019)) (q (w 0x1036324875e82d7 0x1eca258cac900e5 0x103447d44b389e6 0x6c3f3440d91a2) (w 0xbd23afc01d002e 0x8aa2f5c9b30bd6 0x1a3c1c247b39d92 0x3674296483b8d4e))) (q (q (w 0x1c4c34688a2924b 0x97c6268afd0d4e 0x17f474a85fb04ce 0x227444f86690bc2) (w 0x18a410886370c66 0x28ac0b68828927b 0x289c1b7832f1136 0xb9401d803f0086)) (q (w 0x8c4162898703de 0x18ac44f82031bca 0x3431484ff0bca 0x5b644a808f10f2) (w 0x21840b6898d1139 0x5b60b5800d127a 0x18c444e8787113d 0x144c0b684370c6a)))) (q (q (q (w 0x3449e88610c52 0xca4513416d82d6 0x8c41b7c9870656 0x2184314808f14ea) (w 0x1e1e44a816d127a 0x5ac006862b113e 0x227c4e283969287 0xae40fd823a872f)) (q (w 0x1a924a7c32306ce 0x22541ce84f313da 0xe74515889a873b 0x18144a788291cf6) (w 0x13fc33485a1072e 0x5b439588790c52 0x21840478943113a 0x5ac44a800d127a))) (q (q (w 0x125c3868b6482db 0xc642fd81e307ee 0x227444f86690bc2 0x18a421b86350c62) (w 0x1e1c18cc93d10c2 0xe5e0b58513001a 0xe5c44f862b018d 0x3418c816d114e)) (q (w 0x13d20b6c16b0a26 0xf9450c43198ce2 0x1fe423589ea872f 0x208c170810d0202) (w 0x24821cec861011e 0x19bc357446b89ba 0xe7444f44f589d2 0x22540b686370c56))))) (q (q (q (q (w 0xe760b5800d0c6a 0xae452580f51135 0xe742048c490d1e 0x18dc430816d1122) (w 0x18ac44f8635112a 0x331a07ac16b001a 0x229c1cec95f0d16 0x34315889f01ea)) (q (w 0x1a9207ac16d02d6 0x92c451868f09ba 0x19a457e8d9d0e26 0x1a9c22489768e1b) (w 0x1c34204868f0d4a 0x17844b885fb07ca 0x18ec3198895113e 0x265a224c6690c52))) (q (q (w 0x1a9c3578c0508ae 0xd4431882b9112a 0x178457e889f0812 0x7843e485fd0da6) (w 0x2274334844910c2 0x5ac006862901ea 0x19c412540f582da 0x1c54639872902d7)) (q (w 0x1a9a0b6c7250da6 0x391a22bc67104c2 0x1a3469f470d8e06 0xd9c3498cc68f0f) (w 0x18bc60847c98646 0x3a5412f85fc9243 0x253e38987269287 0x1b4c38a8c730495)))) (q (q (q (w 0x261613a832292ef 0xe9a4c4c63d1a21 0x1b4c74a4997833e 0xb644ca49998e42) (w 0x26d619483689347 0x4e633b813914b5 0x29624ddc1a50251 0x15d40a449c1820e)) (q (w 0x271e35d82f8938b 0x34e24f5c5511559 0x1c0461c49f58b6e 0x28662a78a849427) (w 0x14d2512c2df1bdd 0x153c74e45358c92 0x29363818c72946f 0x283a3c3c6430f0d))) (q (q (w 0x94c6184a0f8782 0x296e3748c0894b3 0x3ada534c6f91909 0x1bd476b46398c72) (w 0x38628380e094eb 0x2b12283c6eb147d 0xef450a4a3f8df2 0x28561df8e88877b)) (q (w 0x393a53cc6e70be1 0x1b5c5934a7f8c5e 0x15be322856e9507 0x290a224c4491279) (w 0x15742174a439866 0x29a63168a68885f 0x20e2542c3d3156d 0x28fa545c8fd1a66)))))))) (q (q (q (q (q (q (q (w 0x9ac3914aa583e2 0x1ca438a816a954f 0x2ab6191816b8e4a 0xc52523ca470d49) (w 0x1c9a55bc6cb0dae 0x259a16ec3cd05ba 0x1fc2314ac58c92 0x139c26d80169593)) (q (w 0x2b3e3f6866689b7 0x10ba568caf90e65 0x2af256ac17718b6 0xa343564aeb86a2) (w 0x3dc43f4af38c1a 0x1d644474af5905e 0x261c0fd82308eb3 0x2be64de83510812))) (q (q (w 0x219a170c40905c1 0x18ac4384b03918e 0x26ca583caa110de 0xb76006862905ba) (w 0x2c2e436863311f9 0x34cc4128637106d 0xc52590c00d135e 0x82434786ad051a)) (q (w 0x2c9e381800d0c52 0x231c581863510dd 0x21dc31989149667 0x13fc6288a16966b) (w 0x15fc2bc8a14966f 0x13fc29980570c06 0x18ec43740578de6 0x2cdc02b46038c6a)))) (q (q (q (w 0x2cde27f8595142e 0x26bc7bc8ddf106d 0x18140038909166e 0x27943018b03160e) (w 0x17aa59fc0f5001a 0x24722f5c0f7067e 0x236c3c38397129e 0x3a5413388770c76)) (q (w 0x26242f0800d0c52 0x12bc5214b418cd2 0x13fc2ca8a171e82 0x1c9c38380f50de6) (w 0x1e1c1cb89009693 0x1c1c54b4b518bc2 0x2d961bd873296b3 0x13fc2ca8a170c0e))) (q (q (w 0x2cb25b5c00d16d3 0x1832595c58b1656 0x14bc1ff8f450526 0x180c58186f309fe) (w 0x1c446a2858b1392 0x27925b8c00d160e 0x30cc1df8b371ede 0x26bc5908595142e)) (q (w 0x2c1c302860309fe 0x2c8607a86f3001a 0x209259bcc291035 0x3de459f86370bd6) (w 0x3d43018b0313ca 0x345b889931642 0x19c455186ae8bd7 0x2bac16f8b270496))))) (q (q (q (q (w 0x13cc58386290bd6 0x2c0c5b889931642 0x2d022f5c00d0c06 0x3431489431702) (w 0x180e2f585e10cd2 0x25c4204897715f9 0x25c62f08a4d0e06 0x180c13386cb15f9)) (q (w 0x19a42f089891d2a 0x180e00686290bd6 0x180a4bbc63b11a1 0x17ac006862912e2) (w 0x180c4a88b348c07 0x25da301c5eb001a 0x1b2c389886d16a2 0x9341338afd1692))) (q (q (w 0x17ac33489890c0a 0x25de301800d0c52 0x17844bb89711d29 0x3431485eb0cd2) (w 0x181c02b888892ef 0x2bae1df800d095e 0x2c0e36686db061d 0x17f474a826715f9)) (q (w 0xdc43348a831606 0x17ac3148aeb0e66 0x30cc50b8b6d086e 0x344bb8b0b0b2a) (w 0x2bae37984ff0c06 0x1c407582ff05b9 0x18a47c885fb0d9a 0x2db439585eb0cd2)))) (q (q (q (w 0x2bac301800d12ee 0xe0c319882485bb 0x26cc57e80eb06ca 0x17ac54182dd079a) (w 0x25dc58585951a66 0x1bcc07a8603001a 0x99c74a42dd95d6 0x3a7a1c1c5e11312)) (q (w 0xe0c5b684b30542 0x25de19a86690c52 0x2db42798d930965 0x26344bb89710812) (w 0x17ac33482dd0c06 0xb7600680f50c52 0xdec2d48ad10a5d 0x14bc25280568bd7))) (q (q (w 0x223c71086351a1e 0x14ac487891b1192 0x15e00686f309fe 0xc664e48319139d) (w 0x351202bc0571209 0x15c388868b1656 0x3431480f509fe 0x1832301c6f30c0a)) (q (w 0x162c29783ff1082 0x1b4c02b89c91a8a 0x3d427f86030d9a 0x15e379860505ba) (w 0x26ca301cf790eb1 0x345c78603145e 0x80c5e1460385ba 0x35142c5852f07fe)))))) (q (q (q (q (q (w 0x13fc02b86030e22 0xb7400686290de6 0x180e2ae8ad480af 0x1b36487862b1229) (w 0x1d66443862b1111 0x391471984a51429 0x6646878bbd0a5e 0x18ac48888fd0b2e)) (q (w 0x3437984ff0c6a 0x25de4f887749083 0x210447d8d0f0992 0x15c36682dd0c52) (w 0x23f250ac0f5001a 0x13cc4bb49819302 0x18d431588d512ef 0x28be16e800d0c52))) (q (q (w 0x241c318897711a5 0x1b3416e8629145e 0x15e50a8057001a 0x19fc18a83710e65) (w 0xffc31186210db6 0x18862ca8703142e 0x13fc2f586db1ac5 0x3438186290de6)) (q (w 0x188e07a805705ba 0x21044838b6b11f5 0x210607a80570c46 0x18d4315860311a9) (w 0xb7400685130a56 0x180c46949778e56 0x21044bb89070c62 0x14ac02b872b0c46)))) (q (q (q (w 0x15e16e800d0a26 0x27ba301c47f0add 0x25444824623811e 0x181e303852e9083) (w 0x25de48a87c91071 0x15e02b86d105b9 0x331c26185710159 0x1b464af81cd1946)) (q (w 0x331c26185711895 0x1b4431581cd1946 0x178c3668c8b12be 0xb7400682df01b2) (w 0x13fc31046d180ae 0x27be101800d0c52 0x285602b80d905b9 0x28be047882305c1))) (q (q (w 0x3dbc545862b106d 0x344c080f51a66 0xc0450a86d100ae 0x92a07ac05705ba) (w 0x23524c0c409179a 0x241a50ac6350c56 0x285650a88d30c62 0x1cac11b80d9085e)) (q (w 0x34289852b0da2 0xc0407a805705ba 0x37b202bc2dd00ae 0x6a467f40f587fe) (w 0x8de21a81871aa2 0x1f3a16ec07d0789 0x744465442f8396 0x1b463748f6105ea))))) (q (q (q (q (w 0x26323e7c04d03f1 0x2a2e31e86690706 0x285a10cc21905e9 0xcdc6374ad18a0a) (w 0xbe41b88a6c95ab 0x279c4e74a6d8742 0x31c2585c9c915d7 0x72479a4b218546)) (q (w 0x264089816e964f 0x178431f8a048227 0x2a5c2d48cdc940b 0x2cfe146824a9657) (w 0x299a5a0ca590bdd 0xc52533c5e103c6 0x1cb41b8867f125e 0x165431086bf124e))) (q (q (w 0xf1c5aa46218e06 0xd043c6492f8796 0xf5c4db4b498672 0x1c824dbc1d114b6) (w 0x296e33789750daa 0x1eca5a8c6c1152d 0xbd23d9c2a1072a 0x39a2200c33d0802)) (q (w 0x1b5c5134b558dd2 0x2dae38386f718ae 0x39241ff867f12dd 0x88a4b7c6f71966) (w 0x741e24b71855e 0x2e061fa83ef0036 0x124400e83c90a4d 0x22ea248c01b002e)))) (q (q (q (w 0x8245564b83879a 0x1bdc1018620970f 0x36a25d0c6450c43 0x18825d2c3bf0782) (w 0xdd46374bc38c8e 0xe9a1bac3a70742 0x1f244e14bcd8f4a 0x2f561968368979f)) (q (w 0x1c3a2876701f9 0x1d2c08e8b8481fb 0x3f401582f697f7 0x172c2c78c26980b) (w 0x1b1c17b4c079c66 0x30366ef88349813 0x3046081810f1005 0x1cc435d8707047d))) (q (q (w 0x6c00b892e847f 0x17642f9882d09da 0x2a1c32285591aa2 0xe9c19a816c9827) (w 0x304c0c689a10542 0x10ba609c7030c8a 0x25c3af80eb0c6a 0x20b427684911896)) (q (w 0x15644c585d90be6 0x30766ef8824982b 0x309619a8b590e49 0x2082613c18d16e6) (w 0x309c41f88771bd6 0x30540c681b30352 0x304e2958c131516 0x80c0b6836f1341))))))) (q (q (q (q (q (q (w 0x22ea0b6c7030c8a 0x36241e6836f866a 0x24f421780eb0a52 0x5b45458861113a) (w 0x14ac6098f830ab2 0xf241e285209343 0x13b400d8017003a 0x262c2ec85f3105a)) (q (w 0x21c0984c138ab2 0x2de2b780b708fe 0x72c23fca991751 0x332c39088fb0cc6) (w 0x22ec0758baa982b 0x1e0c47d4c29885e 0x3012616c6630cd2 0x30b4393823f066a))) (q (q (w 0x46c08e87070d7a 0x377c5958a970d76 0x18ec372837b0b52 0x2dc436805712c2) (w 0x914052423f8a56 0x200c0a4849d00ee 0x5a4294812b0a16 0x360411e8d6902de)) (q (w 0xcd419f88350216 0x22ec54882f4814b 0x21b447d89af0396 0xbd436a8bdc9523) (w 0x26241c181c30e4e 0x29454886690c7a 0x29629580b7047e 0x2f9c257878f18d5)))) (q (q (q (w 0x282439989270a5e 0xcdc19e837b0b52 0x2940c68b73031a 0x1d82052c8ff0c0a) (w 0x8fe54187230ce2 0x2a461d5835d0641 0x3e042d4823f847e 0x268448280a51136)) (q (w 0x5b442f40a58de6 0x202c2958e9b055e 0x304c0d488270366 0x223c4428c1313a2) (w 0xfe429040a5814a 0x72c76185ee9343 0x1ca44708b910cc6 0x15c19a898b131a))) (q (q (w 0x2d445d44b2b8dca 0x2d4454588e096a3 0x14ac05b88691656 0x294475888111be) (w 0x3e0444b40b780ae 0x2de02b80a5016e 0x274c0d48ddf1061 0x237c4758881016e)) (q (w 0x135205bc057014a 0x148a4e9c6ff0712 0xeac6714b2b8206 0x19c40394c05870a) (w 0x972616c3b30d5e 0xb6c5fe425d812a 0x142c2904c3185ea 0x1c44306870e986f))))) (q (q (q (q (w 0x23c4fb4c398dfe 0x8ec08182dc987f 0x8ee2908d2f0a46 0xb76334863d0705) (w 0xd741c280731395 0x272e3a487288707 0x14cc17c84fd17b9 0x13943554533926e)) (q (w 0xe0c4e549379042 0xbe40158e3c8707 0x1b1c35986c305ee 0x101c51f8b630a62) (w 0x13f43618af68d67 0x1b1c5d480c69397 0x218419a859716c6 0x2fec1268f02818f))) (q (q (w 0xf441eb89cf0bde 0x72c45d86c505b6 0x272416e889d1752 0x15c4b480c7113e) (w 0x24f419a85971122 0x1b9437982eb10c2 0xda41958c8a818f 0x142c4a889e70bc6)) (q (w 0x14ac3e48e7b1872 0x1704063831905d6 0x1db2063c7110e4a 0x1b7a18fc35d063e) (w 0xb94645476d8a16 0xda419586de927b 0x142c4a889e70bc6 0xcae38889c90e1e)))) (q (q (q (w 0x2bde33882610d55 0x1a4c392874d0655 0x2bda195c71114ca 0x1c4c5c0474d896e) (w 0x332a05ccccb0172 0x6d46094bdd8e26 0x30a436a8c149873 0x149c1e68844982b)) (q (w 0x1c9439486d50cc6 0x3ac60a8c4d866a 0x3143904c15885e 0x30a45d486d50d8a) (w 0x10bc0758c4d0396 0x30a636a8520818b 0x2d7a626c6370189 0x19a46658e6b0d96))) (q (q (w 0x348447e4c5186ba 0x2064264863d00de 0x19fc0d886ab0d4e 0x18ec37b85a90e6e) (w 0x1c1c1d983b906e2 0x31442068afd124a 0x103633485e510da 0x1cde29380eb02a1)) (q (w 0x138405d84c30d55 0x180476885268177 0xe1429682b498a3 0x273c19542b5869a) (w 0x315e4f3834d8dfe 0x1d345064c698a56 0x1d3634886ff198e 0x36cc19687c906d1)))))) (q (q (q (q (q (w 0x20b2635c50b10ee 0x243c2d78ce90ab2 0x31ae5cd8c6b018a 0x2c1c638c5af1a89) (w 0x19c438f8c6b1326 0x312c626809698d7 0x1d043288af29897 0x16d434885570df6)) (q (w 0x2bce2708b97042e 0x243c4c980c510ed 0x31ac6258af3189b 0x2bce5cd871f0cde) (w 0x2bcc5cd893b1899 0x976155825c95e7 0x1da2374c6e90189 0xc0a3b4c2eb0222))) (q (q (w 0x2eac5e94c4b8222 0x269e4d386d506b2 0x1b7468080431b69 0x4442ac8d350a52) (w 0x5ae1c2816a9757 0x30b2570cae115d9 0x2f4e167864f09ba 0x318a1b1c36318d1)) (q (w 0x13742314c2d8e9a 0xd8e1b18904989b 0x5e44c38dc50495 0x192c33486d30e2a) (w 0x24e4337849082f3 0x11b474c4491905a 0xcb46d949399156 0x279c13283690a16)))) (q (q (q (w 0x304c0d48ca31296 0x13b42e74c63911e 0x2474639c5bf18d7 0x31e62ac882d1406) (w 0x7bc0b6887d0869 0x193c3e383eb13e2 0x31e62958c7909e6 0x12462ac81110921)) (q (w 0x1a4c48e850b1a69 0x12443278a4b1402 0x292e64c89810572 0x15644168c731145) (w 0xf1a639c72b0a56 0x142c291810307b6 0x1f1c1f585bf03de 0x33a44f883db8aae))) (q (q (w 0x14ac63984f30c9e 0x1e043f84c738e56 0x2bb463082830d12 0x24542ee840714d2) (w 0xcfc299811d02da 0x236c5c7888f0b16 0x173c41f890f114e 0x156460981a9172e)) (q (w 0x128c37982110a56 0xfe2299cb9b09c2 0x44429486dd1716 0x14cc3f8c5591a6a) (w 0x12f43e3453388e6 0x8ea299c53319d2 0x39ec0fd87250daa 0x268211dc2430572))))) (q (q (q (q (w 0x183468b49a19a5e 0x268436786d50dba 0x6a40b6889f0476 0x225429585591826) (w 0x2e20b6c473113a 0x156c4ba417982f2 0x2d8c36187d48477 0x268665b88be8fab)) (q (w 0x745c5c3c90a41 0x16bc2368b81002e 0x24ec33a85591b16 0x34d46c08bd488db) (w 0x15644a5850b1b66 0x31862ac8e2297ab 0x36dc4988d351369 0x17cc2e781a90972))) (q (q (w 0x189a2f9c5b50ab2 0x82e34d820b0852 0x2fba214cc39113d 0x2ea442683d11d5a) (w 0x177431a81cb16ea 0x273c2d78b5687a3 0x1c84337826f10ca 0x1bfc10b87110e4a)) (q (w 0x12262da84888d37 0x3542640cc991301 0x305c5ff4c85836a 0x29a45768b630506) (w 0x3740168bfd0e96 0xcd45d482f50d8e 0x17bc247866312f6 0x17740e58edd16ea)))) (q (q (q (w 0x1bcc39580571a82 0x3da444240dd8dca 0x25ec22b8cc68e97 0x29a432886630cfe) (w 0x22740e58605109a 0x273a22bc861112a 0x31c41685bb185a 0x115c44f8d451392)) (q (w 0x274c388852b1136 0x132451a8cc6818f 0x219c5348d0f0cfe 0x2db406e845790da) (w 0x132459b40dd8c0a 0x165c6878db1139e 0x1bfc47d852b0656 0x181432880dd11a6))) (q (q (w 0x31e06382eb13a6 0x37643889a91751 0x198c056874d12f5 0x1b1464585ef0a16) (w 0x21c406e81cb05ae 0x328c38885e316da 0x19c466340dd8dca 0x1d422ddc33512f6)) (q (w 0xb6c0168c6f046a 0x22ec17a86c705b2 0x18dc0e58c011752 0x3724bdc6e50de6) (w 0x241a06ec0c71616 0x31e06380dd1616 0x31c4e9869910f1 0xa840608aba81bb))))))))) (q (q (q (q (q (q (q (q (w 0xcd449083a70426 0x132449d87250cc6 0x1b8438881991a1e 0x194422b862b0de6) (w 0x374063874b0c0a 0x1ab434989808183 0xa844e486511112 0xcd41d083a706e2)) (q (w 0x343c26489e70e4a 0x1d2c06087110332 0x221a060c0dd018e 0x30606380c10d32) (w 0x2024063c1b11f01 0x388443388611b62 0x6c441040dd8a56 0x229c46d8db11f02))) (q (q (w 0xf4222bc52b1c42 0x29a436385050d02 0xf721e8c6e516c6 0x30bc3d4842f189e) (w 0x163c2e48c190f2a 0x22546ab882f0326 0x2e942ee805707a2 0x1bcc372862b1802)) (q (w 0x72c426848f0cc6 0x388406e845716ea 0x3cc5fd43d18a56 0x64c603842f01da) (w 0x31c0d388048d33 0x38846d886991f02 0x3f23a5c4570a56 0x33ec331811b17ea)))) (q (q (q (w 0x2dac4e58721046a 0x20a45c3810b085e 0x15c3a5889f0d32 0x30042958e21174a) (w 0x1b9422b86370396 0x8fc7c046998de6 0x115c34c88d5112a 0x3742958e210de6)) (q (w 0x26bc60a40dd87a2 0x30406e823f90da 0x36c440d40dd8dca 0x22744878595018e) (w 0x30406e88fb11a6 0x198c77686a481bb 0x72c534884d0cfe 0x2a5a1e8c87711b6))) (q (q (w 0x115e4338b630d7e 0x282c4ee8c1917e1 0x21341bd81991a1e 0x177431584570396) (w 0x115e3798d470b2a 0x67c19f897b1601 0x194422b83d08d33 0x176c31343d18c0a)) (q (w 0x14bc68783ff0872 0x2ab4347852b1c42 0x20fc0858b871396 0x236c0e586990e06) (w 0x21dc4648993122a 0x115e1e886f30dca 0x2e1c71d8b6b1351 0x176e4388595183a))))) (q (q (q (q (w 0x343c50589dd1ab9 0x1654619837b0332 0x176c6128b508d1f 0x37406083d108ae) (w 0x1a3a1e8c6e5047e 0x243c22bc595186a 0x23ec45c88d310de 0x30437980dd07a2)) (q (w 0x229c6fc888e81bb 0x176e08889a687a3 0x1a3e42f8df910c1 0x21e46d880c71015) (w 0x36c06f80e08d33 0x301c0108bfb170a 0x176c48c81931a02 0x30cc34c8d470b2a))) (q (q (w 0xf442ca868f0c6e 0x1bcc06080dd0dc2 0x21fc2ed889481c3 0x1b84347863701c2) (w 0x1da444d40e181ba 0x38607080dd110a 0x160e26785830b99 0x1a3e2c787bd1e29)) (q (w 0x217c43d8457111d 0x1b0c50b46998de6 0x93c2fa85ef0872 0x26545a483a714b2) (w 0x1ef464c898104ea 0x163c2c185cb0996 0x29c44128c35033e 0x14ac431887310ee)))) (q (q (q (w 0xe9a21cc6350dc2 0x9d45a483a10566 0x15ec3de8c991302 0x1c2e585c90996) (w 0x38840cf85831236 0x45421c852b107e 0x45421c800708ae 0x37407086f30d32)) (q (w 0x311434742b38182 0x20bc0cf8e330b96 0x236c08a8595186a 0x22a446b886710fe) (w 0x38406e80c10566 0xcd462542b38de6 0x2dc221cc2df16e6 0x64421c445780de))) (q (q (w 0x241408a88350d1f 0x30407082b3110a 0x37e444340e181ba 0x9d45a483a68567) (w 0x132c3de8c8118de 0x30d471985cb0b1e 0x20dc159889d033e 0x221c48781150b2a)) (q (w 0x242445c88d310de 0x30406e80e111f6 0x4ac2868cea8183 0x2cac3f040dd8a46) (w 0xecc5488c051466 0xaf42ad8f8107d6 0x386430816b070e 0x1dca34cc18d1f01)))))) (q (q (q (q (q (w 0x1d2e02b8e3317fa 0x24ec19a866308fd 0x18dc38881cb0e4a 0x2ff41b7447f8dc2) (w 0x33ec11a80db0e96 0x38cc21780eb1396 0x1bcc370863700ae 0xdbe34c80db8396)) (q (w 0x165c21b847f114e 0xf444e9887888ff 0xf4223fc0e108fe 0x30423f82eb1ed2) (w 0x156c1f580dc87a3 0x10dc2ca836e81bb 0x20a408580dc86df 0x36c1b7818d0326))) (q (q (w 0x9721b7c595086e 0x163c4ca8663038e 0x209c26683350e42 0x69c40583b31506) (w 0x31c13a82bd070e 0x176c1be816b1f02 0x351c2e58e331866 0x165437986e10c6e)) (q (w 0x976070836f0d32 0x21e423fc3eb1a01 0xf4412e80e106de 0x274c48740e18182) (w 0x254061425d913a 0x26543ca81c50556 0xdf426683350b1e 0x69c40d83b3106e)))) (q (q (q (w 0x22e44848f81018e 0xaf41c385cb1c66 0x1bcc2ca816b04ea 0x2540c680be812b) (w 0xacc12e889d10de 0x8fa04ac0e1113a 0x2fe04a88fb0dc2 0x226c05f87691109)) (q (w 0x242c1954095812a 0x1bfc38883930a56 0x66406d40bf90ee 0x10dc17580bf0b2e) (w 0x2b2205fc0950182 0x1db438740c38ab6 0x178c38886ff05be 0x6641d083711392))) (q (q (w 0x1c9419a834d0a56 0x1c441c9852b13ce 0x36c23f888e81b7 0x2fe04a80bf0182) (w 0x19ea06dcc251c75 0x3862ee884d1832 0x38e211fc6f31889 0x36c05f425d8bae)) (q (w 0x1bfc19540bf812a 0xace1c9852b01b7 0xcfc195c3a106e2 0x1c921a6c09505d6) (w 0x2fc1a688370f92 0x3da4443434d8e22 0x25405f8199069a 0xe9c1578bf6869b))))) (q (q (q (q (w 0x8fc12e833f0b1e 0x15c2e485cb1c66 0x21bc45c8909086e 0x221a1b7c5950332) (w 0xd34487836f08fe 0x2fe04a80c1017e 0xe4c060cf6918d1 0x10e4442434d812a)) (q (w 0x1b844d7886d182a 0xd34482809511f6 0x190c235434d817e 0x4540c8883486df) (w 0x1b841a68c15110a 0x2fc43688fb135e 0x101c35a4095812a 0x18a443380bf856a))) (q (q (w 0x21c41e683e91702 0xd6416e8c511332 0x1b4c36a871306ba 0x21843348ccb131a) (w 0x2fc46d434d812a 0x2cd41e683e91702 0xd6416e8c51122a 0x1b4c36a871306ba)) (q (w 0x25544a88ccb131a 0x20fa05fc6690bca 0x139477d43d18326 0xad66ab82b50992) (w 0x227c44a8c67147d 0xb741f48b81056a 0x19a473582eb0e6e 0x263438986d50d96)))) (q (q (q (w 0x332c383873106e2 0xad605f85950de6 0x1aac43f8b7f0d69 0x31442968649079a) (w 0xd641ae82dd1332 0x1b54369898d0cd2 0x2e0221ccccb0e2a 0xafc29386ab09ca)) (q (w 0x11ae0ce880d0222 0xafc3248c031019 0x172c26486ab0d4a 0x21e46408c4908d6) (w 0x1cb433f82b50872 0x263436a87070e26 0x165433486f31996 0x64c41440bf817e))) (q (q (w 0xd741ac8e94856b 0x19a4665898d0da6 0xd3405f86290892 0x7c455b40bf812a) (w 0x219c4c88a3f06e2 0x14ac4ab8a7110e2 0x30221a6cb6d0e0e 0x388451f8b63042a)) (q (w 0x245446d84070886 0xd3471d86e50a56 0x1cdc1e683e916da 0x25442f282eb05ba) (w 0x263419a8ccb0daa 0x2d7417f8526842b 0xa84157893685bb 0xb745c08695074e))))))) (q (q (q (q (q (q (w 0x223c6408f47033e 0x254433485e512ae 0xcd466587130daa 0x2d6466542dd931a) (w 0x25405f821505ba 0x2542068840817f 0x254404a4215817e 0xafe15f824a85bb)) (q (w 0x241410a8a971135 0x332c38380bf05ba 0x156c2904095812a 0xefc1e0852e817f) (w 0xb766248478842b 0xaec17fc1b1076d 0xd741af8a5300e6 0xfa405f42bb870a))) (q (q (w 0xd361068a26817f 0x2c021dfcc290e49 0x170404a43c18322 0x2e1408d8bfa881b) (w 0x112671b85888873 0x72c5d48c311175 0x8fe11f85ca88d7 0x37223ccc331235)) (q (w 0x133446d8821034a 0x20fc0858d0f0996 0x13962ad8d8088ff 0x249a293c595047d) (w 0x28fc5b181f11662 0x1a1a2ebc5950b13 0x14a2142c72d050a 0x20fc1f4855b0216)))) (q (q (q (w 0x1b6430045db91b6 0x1b0c3c885308cf7 0x1722343cb63080e 0x24ca2c6c58d0af6) (w 0x1a5658084010546 0x3a1a34cc92716c5 0xe0c20646b587d2 0x1cde07989b68e1f)) (q (w 0x1cca3a5c1fb187d 0xa641c2476986fe 0x1db606a83b9076e 0x63415d8dad14a5) (w 0x20fc27288da8577 0x21e42dd86b289cb 0x29a416f867f0506 0xc6444f8a3f15c2))) (q (q (w 0x1bcc44e88a70dfe 0x1c3c003840d0422 0x1cdc21c87c08b77 0xdc406d890f08f2) (w 0x14ac2c6833f0742 0x1b9417585c10de6 0x1ace2e584cb1c66 0x14143bf87d31c55)) (q (w 0x36a39bcb630d0e 0x170429587111886 0x2244118aac81b7 0x36c4108915107e) (w 0x15c3598737081a 0x1c20682110de6 0x134c17585bb0e1e 0x245206dc5c90b96))))) (q (q (q (q (w 0x66406d46b38d0e 0x36435940db8b76 0x11e444787c10f02 0x30600382110182) (w 0x280c359cbf3111d 0x132c2e080c10af6 0x66468781d51c66 0x103437985bb01b6)) (q (w 0x162444f40c18e1e 0x2f9c5a440db9742 0x1ef46198b731412 0x1bcc61980070b1e) (w 0x38cc12e8e33047e 0x1c11f85cb0b92 0x36c0cc86f31866 0x1c3c20680570182))) (q (q (w 0x103450188a68183 0x23c327823284bb 0x38442688d70386 0xacc48740e1800e) (w 0x272448842b38b82 0x2ff42f645899236 0x46c08e86c30da2 0x38fc25285310a5e)) (q (w 0x296415980e10b12 0x1c206805706e6 0x38cc2e586e505d6 0x2c0413c82a10b1a) (w 0xcfc1d083710de6 0x38638780c104ba 0x300462e81d1183d 0x16ee2ee8c190f2a)))) (q (q (q (w 0xace4878aeb0565 0x1f443eb87ad0b75 0x1b3c27245bb9c56 0x2132272c30f135a) (w 0xe941768c0f14b2 0xb6427283710742 0x14142b386c905ae 0x1bcc02b85dd0b76)) (q (w 0x38cc2e486e5000e 0x94c54c42ed8b96 0x1d3c1d38e07039e 0xddc1b985890f4a) (w 0x1f643e886e506e2 0x11e423f8e3889cb 0x13941d083351296 0x1c37980571c56))) (q (q (w 0xacc1768e330b96 0x97407082eb0b92 0x252a23fc0c10e1e 0xffc05e891512ee) (w 0xbb423f85050a5e 0x97420686f30566 0x384175870f0182 0x2f6387825d0332)) (q (w 0x112a070cc57111d 0x1e2446d82df0ab6 0x170429580e10222 0x2f6060870f017a) (w 0x25242f885051c69 0xffc1e685dd0a5e 0x2f0c2318465113e 0x22544b4808f0c9e)))))) (q (q (q (q (q (w 0x13247198007113a 0x3a0422440e18b96 0xdf40708ddf06f6 0x8fc3798c33000e) (w 0x3863728e330b92 0x2be212ecd7b025d 0x23c32782b38222 0x38fa176c89510f2)) (q (w 0xdec5058e8117ce 0xbb4225cc3306fa 0x8fc2e58e3301c2 0x1c3c003840d00ae) (w 0x2f637980bd0182 0x66444a89691a99 0x15c06080bd031a 0x26ea05ec70f081a))) (q (q (w 0x204c41780c18112 0x25544b7889e81c3 0x9e415842ed8bca 0x2c0407983a105ea) (w 0x15bc44442b1867e 0x11fc158843888ff 0x1e143c9868705da 0x254423c84710f82)) (q (w 0x132c269857b1b1e 0x172c2e48e330992 0x1c10886f30a56 0xc04334864b086e) (w 0xac605e840d0326 0x245206dc0db12a9 0x28ec35442ed8ade 0x3cec521867f067a)))) (q (q (q (w 0x11242b380db05da 0x363c23f895108f2 0x38cc26484cb0e6e 0x15c29585cb0b92) (w 0x179400382110de6 0xc04334864b086e 0xb3c4fc82ba85db 0xac417685e501b6)) (q (w 0xbb40cc840d017a 0x36e15880bd081a 0x22544b483e91b35 0x132432586691b1e) (w 0x193423242b180ae 0xaee1f4855b011e 0x13ac61b84df0375 0x20141f4855b0576))) (q (q (w 0x3b8c4d842ed905e 0x40c17e87e7067e 0x254446d4301821e 0x172c26482bb1bbe) (w 0x15c180882b10fe 0x172c26482bb0562 0xc0620680bd01b6 0x25442ed823f0895)) (q (w 0x38cc2e580070de6 0x172c1588301047f 0xac606d80bd081a 0xbb408586b501c1) (w 0x36c1588193032e 0x356a05ec40d017a 0xbf441540db8ab6 0x156c6a640e190fe))))) (q (q (q (q (w 0x165c05e42b1831a 0xbb636c8396817b 0x267217ec0eb14d9 0x17ea180c3590962) (w 0x28ba225c499092e 0x18ac44e447f8222 0x18d444a4497913e 0x18d441b44b1913a)) (q (w 0x6c176823a89cb 0x30dc23084b5086a 0xfa42ad808f0576 0x2f4c34e86a68477) (w 0x274c0fd83850e92 0x125c04789f7059e 0x103405e8629142a 0x1a9c25c80b88577))) (q (q (w 0x2e633482cf1b1e 0xbb644f86311129 0x14ac15d823b0172 0x2e605e8629081a) (w 0xaee28286071e75 0x30fc42a83eb0ff1 0x80c543856f08fe 0x10d620680b90a56)) (q (w 0x10d423fca670c05 0x18a4206852b0172 0x26a419540b9817a 0xb140f7432b8e22) (w 0x40c1e28a5f10fa 0x13241f5812f08ca 0xcac36685950b96 0x156c05c86290b82)))) (q (q (q (w 0x2f450a82b1011e 0x103404782b3081a 0xac605e8a150c52 0xace48a863111b5) (w 0x3902195cddf1111 0xe9c5f38c350576 0x18c407088d7067e 0x1bcc0cf85270656)) (q (w 0x3861598595000e 0x38cc21e8ad11c71 0x165429385c90b96 0x15c31889110332) (w 0xaee00380b9017a 0x38415d8199047d 0x2544159859500ae 0x2f420680b90562))) (q (q (w 0x2224318887e8173 0x14ac11d80b881c3 0x103415880bd0c52 0x261c0fd822a8173) (w 0x7840af83510812 0x18a420682b10172 0x18845c740b9817a 0xfac497423b8c52)) (q (w 0x18a4543823b10aa 0x103405c8319017a 0x11fc20680b901b2 0x18a4206852b0172) (w 0x31444e40b9817a 0x304c61c89d110c2 0x2e404a80bd9736 0x30c20e85be818b)))))))) (q (q (q (q (q (q (w 0x34d442188ab0a16 0x33a427985570222 0x2a5c2d48cbc8187 0x1b2c38a8ccc81b3) (w 0x332c4a88e6b1cf6 0x2f411dc669131a 0x2e461c8c1313ae 0x2545638b6d012a)) (q (w 0x21dc579894a847f 0xe4c42f8c1d0563 0x206a15dcc130352 0xfe2195c80b0dd2) (w 0x36241df866f021e 0xabc1d383350e52 0x6342ac82bb0656 0x6a411d8c130366))) (q (q (w 0x25411f83931826 0x8ee04a8ac716da 0x25405c8b070179 0xfa43248a46817b) (w 0x2b1c05e423f8cd2 0x8ec2ab84f3047e 0x217a05ec52b012a 0xe4c7168c270562)) (q (w 0xaee36b830e8563 0xcd41b887250d96 0xcac15783a7074a 0x38b4158818d0366) (w 0xcae2ab8a5a8563 0x2c1c05e8bab0561 0x8ec2ab84f3047e 0x11b205ec52b012a)))) (q (q (q (w 0x2f54451423b98c2 0x252c4f386750be6 0x43c6aa423f9276 0x8ee11d823e8563) (w 0x8fe05c83831135 0x31cc63c4351817a 0x11cc248416d82da 0x30e40b683838fe2)) (q (w 0x12f449c83da82db 0x1f1c1f580c313e2 0x193c279832b19d2 0x5b6295855902da) (w 0xe82195c351017a 0x309410083a70f66 0x4c40758c11031a 0x2584327808f025e))) (q (q (w 0x2e402b80d911a2 0x6bc0ef885a86a3 0x2584327808f03ae 0x36408882e111a2) (w 0x2e402b8351110a 0x6be05c839306c6 0xcaa0ebc33f1bed 0x31e20d7c0bd035e)) (q (w 0x14cc52542e18a66 0x33043e342e185c2 0x309c609435199d2 0x19bc3f843638656) (w 0x107406183da877f 0x33a43e3835113e2 0xb82061c64f09e6 0xcac1c980bd06c6))))) (q (q (q (q (w 0x5e466541af835e 0x2f545c0852882f3 0x19dc4a585590be6 0x2e045c5432b9276) (w 0x2f54081810f0036 0x252c2ac832b0be6 0xcae49d86770cea 0x6be0d781790179)) (q (w 0x23f21a8c58b16c5 0xd8e0d780b90852 0x2e447e82e10179 0xf6e1b18393035e) (w 0x1c1c44483bf0e41 0x6a441c8a971bbe 0x2e447e80bd1826 0x10dc1ed8363035e))) (q (q (w 0xd8c06188d486c7 0x2e447e83db0e56 0x5e40d7852b017a 0x8fc04a40bd817a) (w 0x5e639580b68187 0x2e404a83191209 0x2f40bc8095817a 0x1a3c04a41798172)) (q (w 0x20d204ac1790186 0x2e40bc8095022a 0x1cac5798c62812b 0x2f404a84891296) (w 0xe4c05e80b9014a 0x4561bc839e8187 0x252061c0c30189 0xb82062c0c302da)))) (q (q (q (w 0x5b605b80950e56 0x30c1c980bd0172 0x191c70840c3818a 0x30a062c6d90d9e) (w 0x32020bcc0951756 0x197423a41af8492 0x1fc44ed852907e2 0x5e406180950ab2)) (q (w 0x210a11fc0c30222 0x4442ab8523018a 0x2f40618179047e 0x30e40b640c3812a) (w 0x2ccc04a80bd0172 0x2ccc04a83830186 0xf1c5a340c38186 0x116442181030242))) (q (q (w 0x30c1f585571c5a 0x1c9a061c0bd012a 0xc2436b86dd1abe 0x292062c3591896) (w 0x30c05e80b90476 0x5c42fc872682db 0x1fe4451820b0812 0x143428583ef07ea)) (q (w 0x14a436786d50dba 0x15640888d35018a 0x2540b682eb0bc2 0x292062c0bd0186) (w 0x30c05e80b90656 0x34d436a8cca814b 0x30c0628393014a 0x31544794095812a)))))) (q (q (q (q (w 0x21cc48d891111ae 0x1874123824a814b 0x1b4c38b8719149a 0xe24345856d1d26) (w 0x21cc31d88d68173 0x2f63458ba71426 0x246c488839d122d 0x1d943c189088187)) (q (w 0x31648d86570ca6 0x21ca0b6c3d314f1 0x222c37280c50bbe 0x24242f080bd0186) (w 0x2f6479891b1222 0x3144398319122d 0x244405e86e11236 0x18dc31a80a4818b))) (q (q (w 0x30c44540a5817a 0xc2a052c0a5018a 0x18cc30740bd9d8a 0x3163198bca8187) (w 0x18320b8c1171639 0xe3c2d98bc90e22 0xc2a0bcc5b31792 0x2422105c7111216)) (q (w 0x82c0f8848312a2 0x29448b891b0caa 0x154c2ce88fe814b 0xc3c36e858b0a86) (w 0x1bbc39584790e0a 0x1bbc32a8659149e 0x6860d08a8c8417 0x2d3a11dc51119a9)))) (q (q (q (w 0x82c052423f8d1a 0x281c28c40a591e6 0x13a434e8e568417 0x1482123c24308e6) (w 0x14ba158c5290562 0xb8665784a70d86 0x10c218cc4f31059 0xcb40a285410032)) (q (w 0x1c046dc41458e4a 0x174c0d48d67028a 0x256c0a2c71308fa 0x3dc19f88568657) (w 0x351461188f086c7 0x1c843318ccb11de 0xe0c5b988f88707 0x18d41e98725066a))) (q (q (w 0xcac44c88cf11de 0x6343898d8b1996 0x256c37180570ba6 0x6bc582846e8657) (w 0x377c06c888111c6 0x2374466869b11d6 0x6a418c8831112e 0x173c2e987131b16)) (q (w 0x22620a2c1450656 0x5120d7c897012a 0x225a0a2c5cf09e6 0x5142ac83199f06) (w 0x657 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,139101979811997),(6,6980034645),(7,3837341644433029382212),(8,12953395357),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(19,68010047270111171421732997),(20,8818295833249102749797),(23,3136216737647807332357),(41,138553096519884),(43,16979255381),(56,139654486990996),(57,12953575596),(58,125355063803968),(74,16980287575),(75,981897982156013608),(81,65894021054729772913016965),(82,876630),(85,9371648620262064889941),(86,1035947774888738918),(87,292758717542432797),(89,1013420427815583879),(91,9372085527155850346583),(92,1148553160480841921),(93,1062973221010538656),(94,1035941177416278206),(95,125908377288905),(96,92919269851281),(97,4353927053985891008553),(98,495452590436827177),(99,16980123793),(100,1135030812498198600),(101,98967322140813),(108,572013783363952705),(109,117111478624404),(110,117111478550676),(112,1035937877538447412),(113,896324638145159302),(119,262470492295739760873408970758),(122,896281203543040082),(126,3099179116718851145732),(137,7859159740101682143365),(138,571992890830880815),(153,1013427027099844741),(154,19275956112010958744220313305215107092),(155,129757876101316),(156,1139538264443338925),(157,8744499848655498158178),(162,1139534415682822360),(166,123709554925716),(167,1148524019999645856),(168,1139536612959887380),(169,106113677393948),(170,1148524019664027805),(171,1135017616814973060),(172,140200685936797),(174,999898081778991156),(175,125906699329705),(181,16980123822),(182,3837377684775725768740),(184,1031441424804364421),(185,36875705900513246224834593),(187,123708548612265),(188,140204712927447),(191,8818075149170713075782),(192,15101075613),(193,139650929770524),(195,123708548391060),(208,436884902009708561),(209,5152252032179510946872818614304915),(213,7121298999746992775313),(215,1139528366354497600),(221,981897982155915292),(222,123709957939360),(223,99515802632276),(224,125908511531209),(230,140204712902837),(233,10773132750418941878276),(234,53332488675393),(235,35738289086493),(251,1324083581899038726),(252,1324114368627269638),(254,123709554950289),(258,8560329705974398263431),(261,4280059002999605207060),(266,64877494984771),(267,1148557009711014095),(268,2213848006566183337993),(282,35667148993257142550298631),(283,4665511346542916315353523611402409),(284,617050326775963686),(285,609136020865042665327647940745),(286,118761551274131),(287,9076843046387611984070),(288,1769972931565568044),(291,76775349870719781553152165),(293,12483674284),(299,238715522013962260),(302,7969605993167550062642),(306,981897982156111924),(313,76471494859125663271723153),(317,140204511649982),(320,10884056434532395089986),(322,906210496653208160525018054719),(323,140204511576257),(324,3837314620635906121735),(330,1148544913942175945),(338,1148557006153785504),(339,35062686155517870314504269),(344,70126147119328881762795688),(345,1144040762612105321),(346,864776896872185889),(349,16846340286),(351,102266461061265),(352,123708011511848),(355,106115489857681),(366,1139514613868953628),(368,35667149065317488052002886),(374,1035937878343753792),(376,88519209394236),(378,32988905898004),(382,74354435558486954620657696),(383,106115624206481),(384,139101174407337),(387,125909249401001),(389,1556646),(393,16510337205),(395,7121168344774156394517),(396,1139534415010627648),(397,418870503634346005),(398,882804489857040436),(399,1148557009710751933),(400,15503704236),(401,139100905914525),(402,103915996954781),(405,9335065933273679691840),(420,1008923427472842921),(421,106115557081245),(422,127006345150599),(423,9298230997419579539660),(424,1004359347591594057),(425,138549807693961),(426,125907236135081),(427,138551418142772),(432,125906229502109),(433,382843356084346909),(437,1135012671898681519),(439,127007486189744),(442,122106193731489567527477280),(446,69826907979835),(448,105015844151461),(450,139101174472878),(459,9335097462319832735945),(462,140204712976565),(468,15101141185),(472,574473397570472579475550011524),(474,140204243140780),(477,80273342496835),(478,262473514794756239832910438404),(480,35737685065757),(481,125908377215123),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(488,1144000075715584033),(494,11953868503918762827780),(495,11953940561512800755716),(496,11953940565911115702276),(501,14295834757),(507,954875284611965060),(508,1026932878649892996),(509,139105066721452),(510,1026937276964839556),(512,292763115857379348),(516,139100905971886),(519,4353854987594686390279),(520,1040457421158785193),(521,127008023060627),(522,140204712632501),(523,12027736550504854511622),(534,1035945575865450695),(535,9334520931187173957652),(536,1035941177416278150),(537,99517480599709),(540,119990241451739539671891972),(541,17114218668),(548,262471399174598936929398964252),(549,1044961022799651021),(551,12148048020),(553,70126147164364328548991125),(554,32040297616812779986280454),(555,3837251565841264443409),(556,127008694149255),(559,74659729681894429093699748),(564,123705862881296),(565,2109620688057955812204622354128902),(567,1139548157161939118),(568,15053020595190753755202),(570,112709740839044),(572,139645896450142),(573,113809252466820),(576,120406322233476),(577,60480052568102),(581,468429892288651341),(586,959366238379032733),(587,1035953271506542656),(598,17114579116),(600,1026930679089012800),(601,1139536614907257008),(618,1148557009710751934),(619,2353017036080757928150957761601568),(621,1013429776953188485),(626,1026906483994468380),(634,1139538262832521392),(643,414377898519330836),(654,50583239688212),(655,53330676514864),(658,954875284611965093),(662,12953534641),(664,51682885550102),(666,125907840344228),(667,108313439240333),(672,122060287959238),(675,1013428677844263113),(687,2576121063724932449364843182899244),(692,140200686035104),(693,1148557006153965749),(695,127007955943593),(705,436891499951816733),(707,12953321629),(710,436899197472735261),(711,572010485097168925),(719,9076843046387410583687),(720,1062975419631083653),(722,1107994921686679684),(723,292185285143130397319258210311),(744,8043748802220925706372),(747,4685941425714831745097),(753,15436906723),(756,16617074155171688346079515024168206342),(757,4990047236500343923826758267846721),(772,123709555318944),(773,1031448024156020871),(774,139104999694510),(779,1062976519612530855),(785,1044945626079764644),(786,125906229469331),(796,3800484189480675614761),(813,16980123805),(815,8560262142083443769477),(816,123709488275652),(818,1062977069167222960),(819,200118431744044),(829,1062975420302393508),(830,1135037413527748780),(836,1648386740299874350),(842,157908631861059581364281974464574323326982),(844,4685936917166730846270),(846,1144045712428351662),(847,106115355779241),(856,54429382639636),(857,1144053402029162524),(861,69825297104947),(870,1144040764491153513),(886,118761685950662),(902,130857454854310),(910,1144052860663316666),(921,69826371108926),(922,118761685516423),(928,140203706269886),(929,1135032463845400645),(930,1751936540138848260),(931,76168082542343524180443156),(933,110513872036009),(934,140204712779965),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,945855437886095507),(939,1139540459775164573),(940,1035953270701236276),(941,468412297619251205),(942,135255165485222),(943,981897982156275784),(944,15503728812),(945,1040433780048076967),(948,69826371108911),(949,3252503),(950,76472232805451454317994120),(952,3318043),(954,17114169513),(956,3837359656632179826705),(957,3350821),(958,1139516820744904864),(960,3252519),(963,1108012517094449353),(965,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(968,727944410248868925175312482327),(969,3350833),(970,14352044320389790793794),(971,14499618272979467206722),(972,14794766178158820032578),(974,1148557009710866622),(975,9408699764637844086932),(976,16980475965),(977,3350845),(978,14905446628856040955950),(979,140203236565190),(981,3252549),(983,3318085),(987,3252551),(988,3318087),(990,14942340130748496445506),(991,125909182521477),(992,14610298737421724516418),(993,140199880630407),(994,19275956037725488262696616445012508678),(995,123708548628649),(996,140204712632477),(998,139104060031133),(999,1324114368627269641),(1002,4058752127208505663561),(1005,1062973220607885481),(1006,80273342496875),(1007,116010624778388),(1009,1026900988382969956),(1011,900800198816596040),(1017,954843394345042004),(1020,864771401797632064),(1021,138548264091780),(1022,1143994578694602878),(1023,963850593599782998),(1024,16980082861),(1025,1008886589873487968),(1027,118209446748295),(1031,9408979011455716950044),(1032,657604719426961424),(1045,125906229469332),(1046,1139531116745236680),(1053,76473265998790206305050800),(1058,3984965149812410720297),(1059,9372008966515296960686),(1060,810728206269186100),(1061,9408969986663605567636),(1062,59380540940324),(1063,118761685827750),(1064,4362461201),(1065,140204713132254),(1067,382843355748802580),(1068,17114341554),(1070,140204713025727),(1074,981901280825409620),(1086,127554691563655),(1097,3984965149811403989012),(1105,981897982156210240),(1111,1148544912331448513),(1113,3984965149814021595204),(1115,35062686146492527439945764),(1117,3837377668281373466665),(1118,123705595429000),(1119,4058752127208035762198),(1120,140204713025767),(1121,1134992872366907445),(1123,125357748199465),(1125,19275956037725488262696618093675855876),(1139,851279296895164548),(1146,981902380337037398),(1152,1008926177124515936),(1164,105557411659804),(1166,1144034165945630846),(1168,4280131070491999150116),(1169,1148548762434142399),(1170,1139536612759666865),(1171,69825297276990),(1172,106115020243101),(1173,9408812373322977894601),(1174,463922444504735766),(1175,8560329674633686073476),(1176,140203706269907),(1177,19275956037725488262696618095085256710),(1178,8043501078399339872396),(1181,17114833132),(1182,1148557008368713915),(1183,1148539965267435730),(1184,7969952817076222886035),(1185,71335183677961894102442152),(1186,130306355789908),(1187,16980566252),(1188,4353927054535982620742),(1189,17114833084),(1190,118761551708341),(1191,139104060399804),(1192,17114833125),(1193,140204713099486),(1196,274854729019115366590001463342),(1198,2150158270771006118245676999884844),(1199,140204712566957),(1200,119303454752840),(1201,119303454769224),(1202,35062686146501874832449572),(1203,1139538264443338948),(1205,8707894651363880632489),(1206,127008023134409),(1208,1139538264577581237),(1209,1008892638194090080),(1210,972894631594926281),(1212,8560320698774204096645),(1214,999917878962102407),(1215,1148541614467653767),(1217,81919253839900),(1218,139100905775151),(1219,12483698857),(1220,129757876101284),(1221,15101141152),(1222,16980418748),(1223,1143996227424780340),(1224,69827176415294),(1226,262470492037476332793191841836),(1227,436884902009765917),(1229,117110606307475),(1230,106115624304809),(1231,968384434159108228),(1232,631406847849362325410199158806),(1233,2150158270771006118239079124811820),(1234,16510238783),(1236,16980590653),(1237,118761685950612),(1238,17114316978),(1240,12752068743),(1241,47834460618772),(1242,7084410015749225414812),(1244,139104999612573),(1246,12617949332),(1247,8560262140434176327816),(1248,846764701413154949),(1249,16980222140),(1250,122608030015634),(1251,38387674840762030773149716),(1252,140204712976574),(1254,806208108530794516),(1255,17114325164),(1257,17114833089),(1258,4280113056093489889316),(1259,88521222914112),(1260,16980082797),(1261,118761551470739),(1262,572022030372397118),(1263,1139541563179573456),(1264,122060287959206),(1265,1139532766213980314),(1266,1026919682362122292),(1267,17114833069),(1268,522464290582978580),(1269,1040455223679312073),(1270,1144045712428294318),(1271,8523156940216337096789),(1273,14429864102),(1274,140202431144134),(1276,139101174366365),(1277,454896551270359060),(1278,972888031169249425),(1279,118760745992337),(1280,1139538264174731440),(1282,1040457422299799716),(1284,69823350833184),(1285,69825498456112),(1286,1148557009711120606),(1287,32039670540121858879045636),(1288,2150190453584585897409895756611588),(1290,126459139653737),(1292,14899929301),(1293,9335097462319832735908),(1294,69825498578976),(1295,4280131071041755308100),(1296,574473094970082794893888102536),(1297,3837377660034230853670),(1298,15369412741),(1300,9335160511064878760114),(1301,436895898602479645),(1302,3726625148993387438100),(1304,8412616123095850721344),(1305,126457998540934),(1306,130857454665901),(1307,118211795378312),(1308,140204578291884),(1310,454914145604223049),(1312,8412616116498780954676),(1314,8449581680390435315848),(1316,12617949348),(1318,127558852821167),(1320,125906699329709),(1321,85771571437601),(1322,382843355278901268),(1323,99517749108884),(1324,490934144717955118),(1326,887272903971323924),(1327,127555161366663),(1328,4280081520999218651204),(1329,436900846605959197),(1330,1148557009711120574),(1331,8560329707623531487365),(1332,495452590638293065),(1333,62870636653085369849487502),(1335,7674624745369370738828),(1337,1126035161941188755),(1338,572024229798355023),(1339,88517196365904),(1341,1134992874514653269),(1342,7674566190327676371077),(1343,13429693611951067070505),(1344,69825498677277),(1345,137997233078366),(1346,454910297112125460),(1347,15503532179),(1348,9298023808193998979227),(1349,1139537714687148200),(1351,76169411045732989051043988),(1353,8302007728900203405472),(1354,572024230804963393),(1355,69827176357953),(1357,8412530547011919970441),(1358,1148544912331448496),(1359,13825794191),(1360,126459138875433),(1361,139100369068205),(1362,6161680951611394547785),(1363,1139548157296091301),(1364,139650863194285),(1365,74357239914028594649227462),(1367,118761685827731),(1368,1148555359034204353),(1369,1031443076219551949),(1370,106115557138606),(1372,68916151280401209981665300),(1374,1026924081684324520),(1375,135253286338695),(1376,6936754985170774499476),(1377,314470321470415540720478142508),(1378,1139536614974365892),(1381,8597223188624259563698),(1382,118758464290951),(1383,224307687555116),(1385,1013428677173125280),(1386,122105418783588687511167017),(1387,1013431976446255264),(1388,8302007728900270579872),(1389,1013428677844263072),(1390,139654889914463),(1391,463918595878494230),(1393,14496825477),(1394,123314344747336099095494722),(1395,76471494881612320024969284),(1396,12953551008),(1397,17114833087),(1398,463926292795432998),(1399,8818075149170713051206),(1400,140202833797265),(1402,7379508363184359145493),(1403,1139541561568633005),(1405,126457259827241),(1406,139105000005820),(1407,123709487841416),(1408,292763116058705949),(1409,1859774),(1410,15503630511),(1411,126459139391593),(1412,76170776109298042581254292),(1414,9335065929974206136480),(1415,1067447680156934276),(1416,1148541614534877382),(1417,1040457422433992870),(1418,3837283095438514528273),(1419,15503605895),(1420,35667370430758768689618982),(1421,1144019871287713966),(1422,1031423832416747653),(1423,1148555360443285615),(1424,571992889958408224),(1425,140204712542383),(1426,16510263471),(1427,727940178934488086356751859717),(1428,15503704245),(1430,9408911461862038323398),(1431,1148541614534877394),(1433,125357748715625),(1436,468430992873930790),(1437,1144049558168707220),(1438,17114341557),(1439,105015844151468),(1440,2353017036080757977688354706538532),(1441,7859218307238809895077),(1442,972895731106521223),(1443,8523409190730717511816),(1445,1044962122311188646),(1446,1148553160883159219),(1449,7969952822021810364549),(1450,454892702778335252),(1451,1148553159809417388),(1453,1130533264211607716),(1455,135252883685548),(1456,123709488226505),(1457,463922444504809545),(1458,69826371108929),(1459,1071984270032773325),(1460,38387269052944049075036225),(1462,126457260343401),(1463,99516809379987),(1465,69823350931488),(1466,463926291520200745),(1467,8302007721203017785480),(1468,571992890360987677),(1469,15302557813),(1470,157908300264026684373581145366796356141092),(1472,1031444175731146949),(1473,7268485594932174037033),(1476,9371972920119111884869),(1478,99517144924293),(1479,1144039663100477545),(1480,1026937276695650388),(1481,118761551454356),(1482,123709958062287),(1483,140202833805519),(1484,13429698115552707969092),(1485,15302295669),(1486,1026930678283706420),(1487,138553767559273),(1489,1148544910586355878),(1492,454896551270432809),(1494,68915708509049480019157140),(1495,6087948019062310453316),(1496,56826191711672146827321412),(1497,9334507411593541099561),(1498,1148557009710989502),(1499,1139536062668251304),(1500,69825498677280),(1501,1130538760897487046),(1502,53332421550112),(1503,1148555360442638431),(1504,139105000063037),(1506,522470889196527684),(1507,572010485097603104),(1508,1148557008100319422),(1510,122105418783584289129087008),(1511,140204712763549),(1512,65289669037080275546341511),(1515,69826908004411),(1516,123709488275604),(1517,53331616145440),(1518,16980418779),(1519,118211795820692),(1520,32988906012692),(1521,572024230804594735),(1522,887308094182588581),(1523,572022030170726447),(1524,752705931634138946563052240912),(1525,71334297995501146074955838),(1526,17614238548355979832402798062946484240),(1527,4021795574921199894572),(1531,262470492148165809933201719312),(1532,1040453574143418569),(1538,1139516821281710215),(1539,8032148671856153285989410246230045),(1541,14942227534160608165904),(1542,8264843976389180268597),(1543,4353900032388327940143),(1545,139103322153120),(1548,35667149065323536439697440),(1549,106115557138460),(1552,1148545463832150192),(1553,4280131071041889673284),(1557,4280113054993441464356),(1562,69825297129531),(1565,1148544913740849353),(1566,118211795779732),(1568,103908211408928),(1571,436900846203305999),(1573,117110606307506),(1574,8560262141533687955592),(1577,53332622876701),(1580,1144030860094988372),(1581,14497128581),(1583,572022031244599355),(1586,69825498619933),(1589,123709958062285),(1590,12064648055249806393410),(1591,14905446628855839596585),(1592,1148555359436939483),(1594,21103644601263457654040081686669410348),(1595,1148544913472413897),(1597,522468140417458244),(1598,1148541614467727558),(1599,8523368657784785150088),(1600,16980025518),(1601,139654888955999),(1602,123708548587689),(1603,139104999669933),(1605,1148557008368713906),(1607,436900845800652817),(1608,7822068058931142991945),(1610,138000857333908),(1611,7674633752568625479820),(1613,8560262138234951311495),(1615,7564011834922329342097),(1616,1148555360443285679),(1617,17114833101),(1619,3837359659931050475552),(1620,35667149065325183559393312),(1621,1067478469435760772),(1622,12027664488512367419431),(1623,4353900032388126875727),(1626,5922750837791199965689772211765252),(1628,515044718053547161499015979150),(1629,436900846606229533),(1631,8302034751047723458720),(1635,140204713033900),(1636,122604070322238),(1637,16980590821),(1640,3837377677628094857224),(1641,4990042280206309504228332823380116),(1642,609136020865042665328319463561),(1643,1044961021390258340),(1644,1044961021591658672),(1647,8744279165676485886020),(1651,972865490375549061),(1653,950370032092782724),(1655,1035950523265114246),(1656,74357424381469331744686214),(1657,1004356048922083357),(1658,54432000286740),(1660,572010484694515741),(1663,954862087519248519),(1666,9334921799940239065116),(1667,1139548160047677613),(1669,1044961022799421613),(1670,53332153073696),(1671,53332153073729),(1673,87971467501701),(1674,1108004270019092678),(1676,130857722839121),(1678,4021795574921199894565),(1679,19276016979050135353452984489724117058),(1681,118761685328007),(1682,35062686146509021792247844),(1685,454914145604149268),(1687,118761551708293),(1688,8449631216137508806790),(1690,123709354033333),(1691,123709958054089),(1697,1031427680908943508),(1698,140204511650014),(1700,69823350833169),(1701,140202833731774),(1703,382841706011574301),(1704,123708548391072),(1705,1040450275608510662),(1707,139104060186781),(1712,8449581680390569533588),(1713,15503605929),(1715,1139534415481462938),(1716,972880884343742597),(1717,1108004270019068111),(1718,123709555220628),(1719,628947897160025246943046983890),(1721,292768063391268881),(1722,999917878962151559),(1723,53330676531248),(1724,123709958062237),(1727,118211795853513),(1728,118761551708317),(1729,14430150813),(1730,70125667499474967975755911),(1731,114905475432540),(1733,123709958062273),(1738,125908377215157),(1739,118209647952019),(1740,1148541614534877392),(1743,1071986467646464175),(1744,1013428677844263047),(1748,51682885648454),(1749,792726454291046533),(1751,53332622835729),(1752,53332622778385),(1754,117110136520868),(1756,1108007568822436055),(1757,99517749108869),(1758,972877036052947077),(1759,8265105231901107585169),(1763,1049465172316979241),(1764,436884902144081949),(1765,65289927291497307614773383),(1766,123709958054086),(1768,1139541563179376841),(1769,53330676531260),(1770,14430150804),(1771,14430150837),(1772,118759403815059),(1773,135251876954175),(1774,8560262140434176311432),(1775,69823350874141),(1777,8560302678878136598664),(1779,16510140563),(1781,2398315442904628437009),(1784,1144037465621381325),(1785,69521536667095274670841990),(1786,118760745992327),(1790,10738532373),(1791,140202833797318),(1792,56631627399206),(1793,103912372183072),(1794,17114341542),(1795,454899300049502253),(1796,292763115857453076),(1797,70126147164364328548991108),(1798,1031430430090764457),(1801,8818336396986193051784),(1802,135252682432678),(1803,999917878961823879),(1804,999917878961578119),(1807,17114832957),(1808,139652338819167),(1814,123709353959584),(1816,124808865546388),(1817,53332622811168),(1821,69825498456124),(1823,144294679032498808326202026140991415001134),(1829,8412679160296561352741),(1830,1135017066924613713),(1832,135251877028009),(1835,1071984268623061157),(1836,19275834343267866352692088810019897350),(1837,32038674249289998237229062),(1838,17114243238),(1840,122060287959250),(1841,122060287959187),(1842,1139538264443191472),(1845,16980476083),(1846,17047535735),(1847,123709488234689),(1848,1067448230181314708),(1850,8191327264454791561351),(1851,1728702),(1853,864795044384989340),(1854,3394583752918373408805),(1855,968384431541878929),(1857,8744770122914773704864),(1861,8265123243004034801759),(1862,436895898468089885),(1863,69825498677328),(1864,1013428677374386321),(1865,1148555359906750654),(1866,71335183677961894102401192),(1867,87971467427973),(1869,69823350833181),(1872,97315302678593),(1873,7969889742489767706758),(1876,16510263462),(1877,10773132750418941878293),(1878,4280113054993776877613),(1879,15089914069593136472110),(1880,8560257638483816398993),(1881,2150190453584401461496005454520324),(1886,35738154827793),(1887,9076770979996205637767),(1888,140202833797333),(1890,1035941177416278183),(1891,1328598175166021636),(1893,118761551569053),(1894,118757994406023),(1895,950323299224297492),(1897,851244104804614164),(1898,91816603738213),(1902,463926292795170823),(1904,436895898468458528),(1905,105007723020320),(1906,14905541226988472623148),(1907,292768064666312721),(1908,52231164887063),(1909,1071986468787191953),(1913,4538430527368699109414),(1914,2251609936497483573855380341899308),(1916,8781713125361339580448),(1919,118761551102085),(1920,118210990252180),(1922,17614238560735380151424584671998345233),(1924,92919471177861),(1925,118210990252192),(1926,436884902143926289),(1927,436895897461628957),(1928,119989023840511190087385094),(1937,35667591764660558150385714),(1944,67792777977970753722514664202713972768),(1948,1139534413736353968),(1950,17114243244),(1960,97867675975782),(1962,292763115253374996),(1963,3726535066004918345748),(1965,8523409190730717511876),(1967,810745250981388420),(1975,16980025501),(1978,123709555335325),(1980,15101141149),(1984,16980123808),(1985,16980385985),(1996,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac05b80d911c5 0x36458288e28707 0x170439283830812 0x2374195885311d6) (w 0x1c4c2ac855312c2 0x37aa195c1450b82 0xb6c2f443838336 0x19418a43bf8d8e)) (q (w 0x19c41ae872887b7 0x220402b888287e3 0xa1e2d7828687eb 0x103604a80570fe5) (w 0x1cba20ec3d31845 0x1bbc47c44299de6 0x15442d88cbe886b 0xf142e88f5a887b))) (q (q (w 0x6c00e8017015a 0x1c142a2446d8aa2 0x23d402b886488ff 0x124636c853e8913) (w 0x99225cc6fd1419 0x16b40a2452789da 0x155e3658bba8a67 0x15042a285710b79)) (q (w 0x1a5c2128b2c8acf 0xb9434f83908adb 0xa361858311051a 0x15c637e85b31769) (w 0x150a2c4cb810a41 0x1b2c36a87071992 0x176e196836c8b77 0x177e28882e701d1)))) (q (q (q (w 0x21d22f4cead1219 0x17a62f4839f0552 0x14fe1e383c90a7d 0x6bc2f9c00d1131) (w 0x180e19f8e3a835f 0x824190829b0e19 0xb9429643218486 0x22fc5df85308c0f)) (q (w 0x21f4042892e8c3b 0x18865438203045e 0x194e02b809511bd 0x19562dc85b704c9) (w 0xfd6441809507e9 0x36a232bc6691311 0x3a32cc5050ac6 0x16cc25c400f891a))) (q (q (w 0x286467785448cbb 0x19de2a785090e0a 0x1a1e65784030881 0x3aca347c4370ced) (w 0x654408402d805a 0x1a6e3888afc8d2f 0x146234fc0f11e21 0x67464746b58a06)) (q (w 0x1b4621885488d93 0x183e3088cad0c1d 0x1ba636189d90bd9 0x3a2a387c2df1915) (w 0x11ec240853f0aa6 0x152239bc58b08ea 0x99c56047498b7a 0x14a23b2ce710c02))))) (q (q (q (q (w 0x13e474847738ab2 0x40408687fe8eff 0x1e1608488bc8f07 0x1e2604180770ffd) (w 0x1ea603e80850ffd 0x1eb66a780f713d1 0x18823d9c2af1d79 0x30623e8c1c30c8a)) (q (w 0x145a317c5dd0c5e 0x8fa3e9c6e712ca 0x9ac423423f884a 0x3323ebc24304be) (w 0x92a25dc0d70976 0x247a3eccb5f05ca 0x4c436b83ab0e4a 0x3d544538abf0616))) (q (q (w 0x1c143768ebf00c2 0x1ff441f85090a9e 0xfc081898f0216 0x1f860e188eb01d6) (w 0x1f863f08dd511d5 0x12fe25f84c30a81 0x1fc638084251555 0x94e12d8253074d)) (q (w 0x5ba404c5e11695 0x247a0b3c1671512 0x1f8447c8813812a 0x16b46dc47e191d6) (w 0x2106167822a9047 0x1dca421c41f1eb5 0x93c17a47738216 0x230c1cf484784a2)))) (q (q (q (w 0x874179813490a7 0x231448b863b073e 0x3a8c5a341358dd6 0x23642ae84590116) (w 0x28240ca881f026a 0x1a1414186831226 0x264439989270e12 0xdec429814b0b82)) (q (w 0x17a453f41358546 0x24343de85dd0fd6 0x244c3df84850c66 0x2d8420f853f00a6) (w 0x208c6e6897d1cc6 0x16ac2d18add0e0a 0x1cac462891706f6 0x1bac2c5855d10ea))) (q (q (w 0x23dc27f85ea8a7f 0x11642f087fb0826 0x1efc32486ef0e06 0x19fc7af86a88bd3) (w 0x14c399866b0a6a 0x23dc382882316c2 0x17a44898633001a 0x157417586490f7e)) (q (w 0x21d429f837b09e6 0x17bc3c78ace8bd3 0x1aec24286bd1c0e 0x14c09a8c351322) (w 0x23dc382882316c2 0x243431b81cb001a 0x157429f837b0bd2 0x4d643a86eb122e)))))) (q (q (q (q (q (w 0x5a29fc1951ae5 0x28a2e8c5d10832 0xa7405a40a388ee 0x2b6c3048264853b) (w 0x138429344778a66 0x17a61fa888c8a4f 0x1bb2342c40b0885 0x181c1d946ed8856)) (q (w 0x5560d381548c0f 0x2232429c0571119 0x223c37e838909aa 0x3362429c8531106) (w 0xe14492485589d2 0xba4074485b857a 0x27ac1f1826481d3 0xba628487f11086))) (q (q (w 0x152c17481c10eb1 0x1fc4411858885d3 0xba40708b9d0e02 0x1b7a174c5090a96) (w 0x148c07285430ae6 0x3962f087010a12 0x4da11fc701047d 0x9945c085738cd6)) (q (w 0x299c42480e5047e 0x18ec2f0885f040a 0x704314887f01c2 0x3960478c7e81c3) (w 0x132427b8daf1015 0x27945fc858b01ca 0x153c0708b9d0eb2 0x384174888481c3)))) (q (q (q (w 0x2124215854481c3 0x195449f40e58e02 0xcd45b988788383 0x1fc6416888c85d3) (w 0x220214ec4c70539 0x154c2ac8883001a 0x22ae2aa8e60898f 0x3ba45cc67f0185)) (q (w 0x347c2f648bd8806 0x38cc2548521079a 0x38441381930b96 0x21ec2a78d830a12) (w 0x22341fa8b9b110e 0x2204330888481c3 0x123424383d90b8a 0x121e1e6888d07ea))) (q (q (w 0xdec4c887071995 0x12a64468f8310f2 0x1a2c6e886551a89 0x22fe1fa86290e22) (w 0x13dc40581971439 0x23c23188850992 0x279431485550f8e 0x22fc44783f5083e)) (q (w 0x2f7413247598eb2 0x22fe42a86af09ba 0x23263ac86690c52 0x222246ac59d16c9) (w 0x217c4a186330bc2 0x154429949098c52 0x332a485c3f5110a 0x24244c389258e2a))))) (q (q (q (q (w 0x1d6646487590cd2 0x1c1429a82250621 0x174462682649193 0x3fc41181b89213) (w 0x3c2c78089091092 0x1c1417288c9100e 0x261c16885550c92 0xfd42d0808f059e)) (q (w 0x1b4c66545a18cd2 0x192433485a11286 0x16863348649117e 0x201e20f85550a81) (w 0x14242a68d7f0381 0x126c39041c187ea 0x33aa390c53d08ba 0x167444748bf810e))) (q (q (w 0x24262398df09193 0x24be1fa8d371109 0x14842e880e313c5 0x108444085091afe) (w 0x22042a68bdf07ea 0x384440493794c6 0x22242ee882714c6 0x622070c561110e)) (q (w 0x1e4400480a9027a 0x21e2054c61303ee 0x17bc3318d57074e 0x52c05481c70556) (w 0x3ab43b7878101c2 0x1a0c56187990f82 0x252460c837d1c66 0x17040cb85bd0ac2)))) (q (q (q (w 0x2e6c3ac888b10f6 0x1774378841907fe 0x1684443841f1112 0x1cac1fa858b1016) (w 0x38617487288153 0x7de0c6866f1f06 0x242c27985d90ba2 0xfd429d80a9110a)) (q (w 0x298c5e788268153 0x7044428881032e 0x2a444785b30caa 0x2a640583f50b16) (w 0x27745618e3f09ad 0xdec1be8e330b96 0xa0c25c888f0b3a 0x252460c86130cfe))) (q (q (w 0x1d6421b888b10f6 0x177437883ff1736 0x1684443841f1112 0xfd4054892f032e) (w 0x1cc14f41c19016 0x2524309867f03e2 0x504338852d0496 0x174428789e30e52)) (q (w 0x1d640a582dd0016 0x22242ee86f107fe 0x2c42d08887083e 0xfd420c80a90842) (w 0x24da005c1c110f2 0x19fc25c888f0b3a 0x168444387591292 0x107c44486f107fe))))))) (q (q (q (q (q (q (w 0xfd4054892f032e 0x2e00588271016 0x84c50540a9818e 0x177430986630bde) (w 0x252433f84b9111e 0x1684443892f1736 0x22243ac86f107fe 0x21e442f83f5083e)) (q (w 0x143c45540b18152 0x26c250414187ea 0x398c42481410ba2 0x2c43548451089a) (w 0x2c27b84211d42 0x252433f84b9111e 0xffc2d08887125e 0x107c44487590de2))) (q (q (w 0x26e054887907ea 0x234354813b0459 0x7c404d864f05a2 0x1d644a486130cfe) (w 0x177437883ff1736 0x221c1fa841f1112 0x26e00584f70b42 0xb443278baf0459)) (q (w 0x7c459c40a9811a 0x11941e685dd0152 0x221c3ac864f011a 0x22241ff85a11736) (w 0x14ec00584f7083e 0x223a046c3f50136 0x30c33f8ea1198e 0xffc16982cb10f2)))) (q (q (q (w 0x107c44485dd0de2 0x2c2d0888707ea 0x2b0a054c08d10be 0x121c0e3856106fa) (w 0x19bc61185ef0ba2 0x252433f86ab0cc6 0xffc5cd875910f6 0x107c44485dd0de2)) (q (w 0x13dc2d0888707ea 0x217c04d858b0016 0x1aaa058c0a9011a 0x223c32a866f1172) (w 0x1bc41ff80a90162 0x221c20f88890bba 0x26c00584f70b42 0x236046885f07ea))) (q (q (w 0x382054c7a116e5 0x1dfc0c6888f0cde 0x242c2ec8b2f0ba2 0x14f429d808d110a) (w 0xfd400584f70136 0x15440fb84768017 0x992046c3f5110a 0x1544485808d0a8e)) (q (w 0x24ba046c3f5110a 0x2214046888f0b66 0xa6c306408d87ea 0x1c441fa84b91792) (w 0x209a058c88f0137 0x37441488a630f9a 0x220433784e90d5e 0x30e04683f51afe))))) (q (q (q (q (w 0x172c5fb87a10341 0x2224378862f177a 0x30c327864310be 0x220442988790332) (w 0x1954242866f1afe 0x21ec44780b10b16 0x221c21b83f51116 0x146a058c08d0b42)) (q (w 0xcd471d40c39732 0x5062458e8e81c3 0x1c142b341c18afe 0x1cac2e0800b07ea) (w 0xfd42aa80b1011a 0x1c142aa8d6a8163 0x308a0e3c0b107ea 0x16e425c41f79a3e))) (q (q (w 0x2f140fb429b8d22 0x155445f845d079a 0x220444485dd054e 0x1b6428885090f0e) (w 0x13740e386cf09fa 0x2c04680b10946 0x1d642d088871736 0x157a005c3f510f6)) (q (w 0xf3c530408d986a 0x71e31e823e8163 0x1c2c43c83790f1d 0x209c399872d1aae) (w 0x17142208581095e 0x199c2cc84cb0fda 0x1bbc445887b17de 0x704331800b10fe)))) (q (q (q (w 0x2f1469285ed04b2 0x706005887f0c6a 0x170c0fbc2850e61 0x3ec00484170882) (w 0x1e5c3b387b70fde 0x1102004c7950f82 0x1664265872d095e 0x8c20b844281f7)) (q (w 0x1f0400487b70002 0x28f4542858101f6 0x1af436185dd0162 0x21ec5208bc50382) (w 0x1bbc1fa852b1116 0x21fc5cd88870c6a 0x64c2c740098016 0x1a1c2f8825917de))) (q (q (w 0x121444485dd1846 0x260c1e683f901ca 0x148c2908d2f0206 0x2444085090a9e) (w 0x2c43f863510f6 0x1bbc5cd83f5110e 0x2a633780a88163 0x11dc43c8265031a)) (q (w 0x22142638f830a66 0x2c43f86350162 0x173a058c3f5110e 0x16cc0a280e58a4e) (w 0x223a0e0c3f5098e 0x36e211fc0b11946 0x1bf411f82650caa 0x8fe058888f07ea)))))) (q (q (q (q (q (w 0xc7c43c858b1975 0x209a142c3f50dfa 0x19bc39482850f92 0x153c440809b0caa) (w 0x70444283f5047e 0x21fc31a80b1111e 0x347204dc8870016 0x133c45987d3178a)) (q (w 0x2c62e485cd094e 0x1104223804f082d 0x166426585c48383 0x140c28088bc847f) (w 0x33d428c851d0c26 0x190410242858dc6 0x36c443f42058bc2 0xba62158d52853f))) (q (q (w 0x5721bcc7051bcd 0x3baa0aec58b0b3a 0x43c5a9444d85a6 0x6c416980d688a3) (w 0x11de559809a88bb 0x2c23b87f104c9 0x35ac446854f0a12 0x9962a785090e0a)) (q (w 0x15da12ac2550be9 0xe92071c52101c6 0x29a23bcee517ce 0x121e06880d5034a) (w 0x6a400a81070145 0xf424e83f68147 0xfde50f8a84807b 0x1ab439d8719130d)))) (q (q (q (w 0xb8625282e0894f 0x2341a082ad0745 0xca41308b3e8683 0x10d637984348747) (w 0x1e42012c02507b9 0xf76298852f0d86 0x129646f8f791061 0x12be1bb83730e9d)) (q (w 0x12e638184230b3d 0x382c31f85e11a15 0xc0a26bc5e103ca 0x39c59482df0652) (w 0x1b7c1988b2881cf 0xb7c2f0870301ce 0x824685824a81cf 0x1c0c75480e70bc2))) (q (q (w 0x25e42298b1c81cf 0x1cc1a6433183d2 0xcc407384d70ff6 0x2d2a198c5e105be) (w 0x1784381820d157e 0x25c407387fb05be 0x10ac2cf40e7944a 0x143c514434d8e06)) (q (w 0x7a41f9860089af 0x39e31e80e683d3 0x149e0398ab514a1 0xb7c52b843b1675) (w 0x21a402b886a8a63 0x14f60ca88188a77 0x22ca065c0cb0941 0xb941c044a187a6))))) (q (q (q (q (w 0x358c18582310703 0x151e3238621011e 0xf1c1e2864308c1 0xf8e1f18ddc8abf) (w 0xc922a3c2030a8d 0x350c584861f03fe 0x17840f0845308be 0x16bc0a241ff8c8a)) (q (w 0x114e0d289c0828b 0x2152143c717050d 0x1544421445f8c92 0x149e1c385268aef) (w 0x10722c7c63519a1 0x1bfc05c441d8dce 0xa9e37382a68173 0x1f4a170c6f905c1))) (q (q (w 0x85421c459f87a6 0x10e66b58cd2842b 0x17aa2d0c6d50e41 0xa3c05a45eb8dee) (w 0x244a147c0d7019e 0x24322f7c8d90c62 0xf1a306c9130c56 0x289431281e110fa)) (q (w 0x13cc610462f8f8e 0x14de29b81668c8f 0x78470687631081 0x188232ac5e11a16) (w 0x157a37bc00d0c52 0x2a1c2ae808f08b2 0x14ba22cc6f703c6 0x15c379852b15ba)))) (q (q (q (w 0x20241ff872b09fe 0x20f2297c00d0c52 0x60644680f70302 0x32e33580cb0a69) (w 0x13cc30b82c90ec1 0x185c2f588a48c2f 0x1c0c006862909fe 0x14be02b852f0bc2)) (q (w 0x15c44681351149 0xefc20783bc826b 0xcd417a82f90392 0x231448b85e50666) (w 0x123438d856100ae 0xcce27f851b0a32 0xccc0a187bf0ff5 0x4d40c080730b52))) (q (q (w 0x12e421b86e30de6 0x39c446845910ea 0x1e1c02b866b00a6 0x19b412582e50e06) (w 0x18a42f08a4d0a5e 0xf942b94135801a 0x5c1e387a68287 0x60648e801d0036)) (q (w 0x1e1c0c083e50195 0x178427980e70e06 0x31c2065c13508b2 0x32c48f81818e2e) (w 0x1f1a065c057026a 0x18cc43a862f046e 0x144c29586291226 0x11f40658057001a)))))))) (q (q (q (q (q (q (q (w 0xf941aa83b4826b 0x1bfc253869100a6 0x8944e78e14846f 0x14d422f8355130e) (w 0x8dc2da805307ca 0x20f2112c4f30dfe 0x22946ef80c90352 0x10dc3178c85111a)) (q (w 0x4d43148225123e 0x32c489863310ea 0x61a064c057001a 0x5dc1e689b301d6) (w 0x243431b88748197 0x3402b80cb026b 0xa2c30f40c98192 0x32e37d86d31472))) (q (q (w 0x5de41786311071 0x178420881e10761 0x324295856e830f 0x236431d8874844b) (w 0xa2e073887e846f 0xa2c31d80e710bd 0x32411282368517 0x8ca112c00d00ae)) (q (w 0x7fc2fe80370d42 0x178420881e1030e 0x8942f741878caa 0x32600680570192) (w 0x71c4f583e508d9 0x11fa0ffc6050aee 0x23f2112c3c70792 0x2382199c8fb16ea)))) (q (q (q (w 0x133c770435580ae 0x1c1400c86d08763 0x225c0648898876b 0xefe5ad8afc877b) (w 0x13e464b440f8cd2 0x15c04a88e28823 0x23c46c188e288b3 0x6b40fe445f88b2)) (q (w 0x11b602b88f10aa6 0x117a23ec4e315b1 0x1164478445f88da 0x11b60d48b0c88b3) (w 0xd7c44f819516e5 0x16cc48a846d066a 0x35e422c845f103a 0xd7c7ba80ac86bf))) (q (q (w 0x11642a984590a66 0xb94183824a815b 0x25443443078db6 0x32447b435f90ea) (w 0x117e2ac855311d2 0x14a236c743088d 0x27bc481447f89da 0x17842f5448d8192)) (q (w 0x13fc381848d026a 0x123648f800d0c52 0x340648b691205 0x123648f848d1226) (w 0x460088c531079 0x28ac41e81a70b0d 0x18cc4898331111a 0x22940088875026a))))) (q (q (q (q (w 0x18a427f8513091a 0x240c48f8595001a 0x4043fd40118192 0x12363e18331821a) (w 0x21f452f825f0ee9 0x188c2f7425f8ff6 0x1832253c6290c42 0x76c0ee825f150e)) (q (w 0x343ba8629094e 0x3d43d3425f8022 0x21d409a86331226 0x1bcc006801104be) (w 0x46064890309fe 0x3d607581090e8d 0x176a0abc08702ad 0xb8c3aa899b14ae))) (q (q (w 0x26c43fd425f8a1a 0x97c16f8b8d151e 0x35b212fc01111d2 0x97c1a4845f88be) (w 0xc2a12fc01111d2 0xf0c04844a780be 0x5c41d584a70ff6 0x444748a9b0606)) (q (w 0x5c609681b1025e 0x253225cce4d0b8d 0x4447481710dba 0x6c47268a7682e3) (w 0x23a412f81710ab6 0x117c48185970022 0x39c16f8a9a89ff 0x39340ce8d0c8a5f)))) (q (q (q (w 0x2a94185419d903e 0x14bc29385951226 0x8dc46c82eb06ae 0x20c3fd82e31536) (w 0x13fc094819d00ee 0x4447481710ab6 0x20f412f845f1206 0x20c03b87fa82e3)) (q (w 0x142c01f8d60833b 0x137421180530ff6 0xf0c0ab846508c2 0x50c1f48a050ab6) (w 0x18cc489801111d2 0x18a409a823710ea 0x13a42aa845a8287 0x143c4b6435787ca))) (q (q (w 0x107c0e3835700a6 0x18cc489814311ee 0x21d43148135046e 0x6cc22b881e826b) (w 0x21d409a812d11b2 0x97c45281c31686 0x5340b88db514ae 0x1b742ac81110a52)) (q (w 0x240c6eb88f71a6a 0x536088812c8287 0x4bc06d894102ad 0x3c3440f40db8222) (w 0x320c72685ca846f 0x295c4ed843b033a 0x44406d82df025e 0x36e0a6818d0286)))))) (q (q (q (q (q (w 0x312a0a6ce4d0b99 0x50c45282df01c2 0x24a4070c43b123e 0x50e08882df14ae) (w 0x295c0a1817101c1 0x36c2a788f705be 0x1bc414240db8222 0x4d40238b171226)) (q (w 0x3ac080848d0ff6 0x10ec48b85311b76 0x23dc37e831103e2 0xb7c06d88e90022) (w 0x43408085a481c3 0x69411b413585be 0x1e7c1b08bad10ea 0x160441e8109064a))) (q (q (w 0xc3c1b88b250876 0x4447b86fd05be 0x28ca0a1c0db11d2 0x22c7308e1718fe) (w 0x14fc2e4881f0b16 0x66443a85cd0992 0x123478041718aaa 0x36c474801111ee)) (q (w 0x50c07088d902e2 0xb7c187831106e2 0x4447b86fd114a 0x17ba070c0db11d2) (w 0x36c3148b9f030e 0x4240d281688287 0x32ec2e5883d1c9a 0xcbc19480db11d2)))) (q (q (q (w 0xc3c5928aa90496 0x23dc21b82df0e0a 0x66406d88e90022 0x38448f859d114a) (w 0x61e6418cba82e3 0x23a40088f0111ed 0x16046c3423781b6 0x2ddc327890308c6)) (q (w 0x162c084883d011e 0x4043fd84210a82 0x4447b810d0aaa 0x8de11b80db11d2) (w 0x97e11b817111b1 0x4447b86fd0e79 0xd4a142c0db11d2 0x306a194c12f16de))) (q (q (w 0x3821abcc8314c6 0x11b20a7c91f029e 0x2241a98e4d0c4a 0x8dc46c814300d2) (w 0x306a1b0c0db11d2 0x1cac641825f18a6 0x53e06d88e9029e 0x63406d835711d1)) (q (w 0x3934746883c86af 0xd5c70982848847 0x97c55a83ab075e 0xa16184814f192a) (w 0x154c481814f024e 0x4447b83090652 0x108a0a7c0db11d2 0x5c40c681b1034e))))) (q (q (q (q (w 0x36c474823711b2 0x5c41b0812882e3 0x4bc11383788653 0x1fec19489030aa6) (w 0x4447b814f03be 0x29ea0a7c0db11d2 0x243412f859f034e 0x50c14281c303c2)) (q (w 0x240c094823711b2 0x53c03e812f0aa6 0x36c474801111ee 0x23dc7678b2e8287) (w 0x50c09180eb0022 0x240c06d88e90dc6 0x16ac507414f82e2 0x14641e783d5124e))) (q (q (w 0x53c48f837b0a3a 0x1b8c02380eb122e 0x36c474823711b2 0x50c08681010ff6) (w 0x5c448181b5114a 0x249c2c58e60829f 0x8ba113c37b09fa 0xd042c58e170c96)) (q (w 0x24340f082051226 0x23141bd8227150a 0xd4c00888f701d6 0x1fec11b88d9031a) (w 0x2294091810d0202 0x240c0d9881f036a 0x53c2be858502e2 0x23a40a18109107a)))) (q (q (q (w 0x31ac029414f81b6 0x2c442d98823084e 0x240c0a7891f0dfa 0x4447b812302e2) (w 0x4043fd80db11d2 0x3820a7c143021a 0x4c42a989030ad2 0x50c0808353029e)) (q (w 0x36c474801111ee 0x140428180ee82e3 0x3d428e823f040b 0x16043718171123e) (w 0x53c09885531206 0x20f41a987fb008e 0x3ac084810d0202 0x245c11b88d90286))) (q (q (w 0x36c474801111ee 0x147410285188287 0x393464185c4829f 0x53c0758129033a) (w 0x247c3718917047e 0x23a446c80470032 0x154c39a417181b6 0x4447b81711206)) (q (w 0x37d20b8c0db11d2 0x160448142058aaa 0x4c40848553107a 0x23a400888f70252) (w 0xb7c4f9422781b6 0x5c4113805f046f 0x23a400888f7040a 0xd43fd417181b6))))))) (q (q (q (q (q (q (w 0xcc4382807084bf 0x23a400888f702e2 0x2cf4070407181b6 0x5c6038890301c3) (w 0xa162a98511165d 0x154c4bf83310255 0x1c40b8828502ae 0x36c474801111ee)) (q (w 0x16cc25f873a82af 0x1bf42a98b2f0daa 0x4447b807102e2 0x2432194c0db11d2) (w 0x674048858f03d2 0x50c0958e7500d2 0x1b640ab88d9050a 0x3a0c58883ff165e))) (q (q (w 0x1bf4411832900a6 0x23dc2a980710b66 0x5c406d88e90022 0x1464030822682af) (w 0x1b8c0ab80eb0662 0x1c459784fd1622 0x23a400888f70aa6 0x1f7a038c17101b6)) (q (w 0x150c70c851104be 0x240c0c3883c82af 0xabc40f81b3034a 0x5c60c6891f1412) (w 0x23a4038887501c2 0x3860a188a501b6 0x1bf458881350a61 0x384481855302e2)))) (q (q (q (w 0x23a400888f7114a 0x50c038887501b6 0x4bc679815681c3 0x1bf40d3883d031a) (w 0x6d4481801111ee 0x36c474807101c2 0x162c21084b8826b 0x3d427e893f0a8a)) (q (w 0x16040d8818d0662 0x23dc37e81a7107a 0x6d448186e30022 0x36c474807101c2) (w 0x15540a640f5826a 0x63400888f701ea 0x69c41e85810362 0x6d448180db11d2))) (q (q (w 0x172207ac07101c2 0x20f42c080f51906 0x3840da81a71206 0x36c4748071031a) (w 0x1b843158c2280e3 0x2a142498a0e81b7 0x2232070c3d30a3a 0x6c44ff40f58016)) (q (w 0x50e16582be826b 0x536210808b1d45 0x29ba0abc4cb0b95 0x317c4ca4171813a) (w 0x10942d88dcc830f 0x674545809a833b 0x2214446821107ea 0x9344ac818683d3))))) (q (q (q (q (w 0x195c1e68be5194e 0x2c841d88bc7063a 0x1bbc302887b1116 0x2c43f88810422) (w 0x2414581990bca 0x223c44082110016 0x22320c3c88d03d2 0x22040f4888f0012)) (q (w 0x223416e8d06844f 0x1bbc54185c50b02 0x202c063888c84bf 0x1d84464825f09a6) (w 0x21e411380f510fe 0x223c0f48881030e 0x7a613285e8830f 0xc841834187830e))) (q (q (w 0x220444786450012 0x217c1fa8d6304ca 0x4ba004c88d030e 0x10ac42480851b56) (w 0x2a1c381884f051a 0x131c0c3885f0406 0x262f48009110a 0x358c19083071739)) (q (w 0x217c00486290a8e 0x2e8c7a84009830e 0x80c00486050e56 0x30ec36c896c830f) (w 0x244e4888c844f 0x7a60f4888084bf 0xe8419a88011119 0x273c1c488790332)))) (q (q (q (w 0x996004825f06e2 0x7a40648af11105 0x202c13288850012 0xe2443c885f0a7e) (w 0x240c3825f06e2 0x154c41180e48013 0x12a404d40e58e0a 0x223c2d8858b111a)) (q (w 0x232072c0e50b66 0xdec5058e3b04a2 0xa6c4a8809a811b 0x2ef443d808d111e) (w 0x21fc0cc888d0762 0x2214004888901ea 0x310457e400981ca 0xa6c5e4809b06e2))) (q (q (w 0x1674447888d0e22 0x22140cc80090b16 0xfd4008400981ca 0x339a004c0091106) (w 0x240f4408d820e 0x574005829e8013 0x21e2005c009111a 0x202c4468009018e)) (q (w 0x3e0c446400b8016 0x2c442800910f2 0x2e1388b0e8013 0x14b204dce2118a5) (w 0x1df4072c85b157a 0x3d60da83591e72 0x396167835901c9 0x5761ac898d176d)))))) (q (q (q (q (q (w 0x5741a48a6311b9 0x20cc2b5818d1c42 0x23b44fc83b30772 0x3961ac80f501ca) (w 0x38cc2e582511de9 0x23545f389dd06fa 0xdec0cc83a516e6 0x61e2da8ad681eb)) (q (w 0xcaa0f4c9c911e1 0xd6400442518b5e 0x16bc2da88f484bf 0x9c62c088e884cb) (w 0xd52145c6cf0a61 0x254467428d812a 0xafe4258008853f 0x23a2165c2df1b69))) (q (q (w 0x36e216ec8f70022 0xc7637e83078b6e 0xc3a190c5b30959 0xaec55843298c0e) (w 0x23c215dc7050712 0x23aa195c6f30de2 0x20c2198c8f90192 0x21921a0c8330192)) (q (w 0x238a1a4c8f50192 0x23621a9c8f10192 0x236a1aacf830752 0xecc0c683891772) (w 0xd5e41785810772 0xb241ab835d11b1 0xd6667c88da86af 0x6344678705063e)))) (q (q (q (w 0x20bc46c8f8100ae 0x3438288ce86c3 0xd844ce8b6d0652 0x1d821b0c35700e6) (w 0x23621abc36106ae 0xdf60d383619f02 0xd5e1aa88d106ae 0x153c2848451025d)) (q (w 0xea646c810f053e 0x23621d7c9c911b1 0x5ac46c429f853e 0x301464343d5870e) (w 0x1f9c10387d911b2 0xc3c18586d705ce 0x1c1414f43a98752 0x3afc702429f8752))) (q (q (w 0x23341ea829e8753 0x2214fc35706c2 0xc040ae435788de 0x1c6038800882bb) (w 0x1ca0aec00902ba 0xc061c383851002 0x23b21b0ce330891 0x8243ae43d58ca6)) (q (w 0xfd63218703149a 0xc040b582bd0765 0x23bc72589208847 0x72c29d442590d6) (w 0x109404a828d109a 0x972212c6e508b2 0xb9c2e88481010e 0x19bc38f86df05ae))))) (q (q (q (q (w 0x15142f183350dca 0xc3a12ec5550e0a 0x301412e84279cd6 0x3e0421287051cee) (w 0x109a12ec38507ea 0x3be41ea43f58e0a 0x109e14688ee884b 0x388421282970615)) (q (w 0x3e041fa818d07aa 0xa7c1aa825d0cc6 0x108c1c282bd0602 0x2c0c74a425d82ba) (w 0xa7c12e86490cd2 0xd74180815d05d6 0x108c1c2874b0846 0x123c012425d853e))) (q (q (w 0xdd2012c84d13aa 0x5a14bcb210f4a 0x13bc2ec429f87e6 0x20c402b8832857b) (w 0x4602b801086bb 0x4ac04680770791 0xfd65d8800886eb 0x21a2211c50b0a45)) (q (w 0x197a212c86707a6 0x5c1e4445189b6 0x33c13180a688b7 0x6b415e40a781aa) (w 0x225c02b8898835b 0xaf600d845a84c7 0x139c22dc5ad012d 0x10f42a885d90ba6)))) (q (q (q (w 0x1c4c0718522887b 0x117e2db809681c7 0x11b62c08d050e51 0x21ac37e831f0e49) (w 0x21d2237c711012a 0xb9c42c448d93a6 0x12a6008886a8927 0x21d2246c48d10ed)) (q (w 0x123421b872b04ba 0x12fe29980968973 0x1142263c4191b95 0x34435445193d6) (w 0x1fbc0fb44db90d2 0x139e26585c30f2e 0x3d6377859d01e9 0xa6c4a98ca308bd))) (q (q (w 0xfa4158445f8dfa 0x190c32342b18ab6 0x153437e8d1489ff 0x2b6c30480968a4f) (w 0x1a4c6cf873c8a5b 0x55e2c981568a5f 0x22084c1090011 0x268c17c42e385c6)) (q (w 0xe841d382790802 0x245c04a88e484f3 0x151e0c988308a77 0x220ecc1d90011) (w 0xc4c0044305860a 0xc0e18180088627 0x22088c1110011 0xbac08c43098612))))))))) (q (q (q (q (q (q (q (q (w 0x40608080088233 0x22082c1050011 0x45c004410d821a 0x77e0ef8008822f) (w 0xda216fc2df0011 0x784004436985d6 0x7960f2800883c3 0x7ba0f5c2eb03d5)) (q (w 0xd9400441ef85d6 0x15a6524800886cb 0x22192c3250011 0x2b9c004456b967a) (w 0x15ce55180088adf 0x222bbca570011 0x2cec00444098812 0x105620a80088b27))) (q (q (w 0x222dacf3d0011 0x257c00441cd839a 0x176e4de80088b8f 0x2224ac4950011) (w 0x365400445e99372 0x17f669a80088bd7 0x22303cd970011 0x6fc00446179bae)) (q (w 0x187e6da8008837f 0x221b5c2eb06d5 0x20ac00446218eaa 0x113e22780088c47) (w 0x22312c6250011 0x36f4004462f9bb2 0x194e1758cfe8c8f 0x2232acb250011)))) (q (q (q (w 0xbac73d465f944a 0xfee1fd80088d43 0x22367cf6f0011 0x57c00446d19cba) (w 0x10ce219800882bf 0x2236dc2eb15e9 0xbac4da439d873a 0x2de17580b68def)) (q (w 0x2238ccc810011 0xbac0b3471b8f0a 0x1c7e17588e682cf 0x22390c7c30011) (w 0x14c4004470f8e1e 0x14de17585368a63 0x2a2a073c0e70011 0x8dc004474385d6))) (q (q (w 0xb2e1658008846f 0x22072c0e50011 0xa2c00447478f06 0xa2e17582b08013) (w 0xbd2158c553060d 0xb72017c0f9005e 0x14242c442eb9f06 0x1adc77943078a96)) (q (w 0x14242a6892a8a97 0x1ade5b188cc8b13 0x1d2e4708b7b13a9 0x2cbc1ff8aef1261) (w 0x1d562a885b31622 0x1bf438b85b70e75 0x7fe0ff889c8e77 0x228a323c1b30c8d))))) (q (q (q (q (w 0x82a3acc5d1189a 0x19242fd420b8dd6 0x11d22fdc3e50cd6 0x176a335c10701fe) (w 0x97c47b475d8222 0x23da12fc8990eba 0x5b23b1c3350e52 0xe8c35347678386)) (q (w 0x70c18246a794ca 0xabc06688168edf 0x44431147758542 0xc4c37f88f88c47) (w 0x1df66e9837106f6 0x1df447685590259 0x176a3bfc25f0222 0x1dfe088877f066a))) (q (q (w 0x23b40d987b3102d 0x21ac3bf825f0efa 0x4442ed83350c46 0x7941fd8afc84bf) (w 0x79619a88f70ad2 0x64409481091065 0xb7c4d643fb831a 0x2dcc1d088f906e2)) (q (w 0x18943d481e507f6 0x87c171876e8bb7 0x188e09480690f12 0x1c6a312c195102d) (w 0xc2c41981f10472 0xe9c47683710336 0x8e615781a1073e 0x7c418582990821)))) (q (q (q (w 0x1e24310832502c6 0x36fc00483030c46 0xe4c08481a50252 0x18cc11c881705be) (w 0x176c43580e711e2 0xdb20b1c25f03ca 0x1884365832d1996 0x28cc29883030aee)) (q (w 0xe4c03b87890e8e 0x18cc11c881705be 0x176c43580e711e2 0x3b8a14cc16303ca) (w 0x18e031830b07f6 0x29e23984e3014d 0xdc40e18b030c01 0xf4005839f043a))) (q (q (w 0x13e406a80cf0542 0x29c216806703e2 0x4c447886330aba 0x58404987748017) (w 0x23b40cf8581074e 0x3ac3a380630016 0x237432f82990252 0x23c43198239102e)) (q (w 0x7942ed886b01ce 0x2e0b1883304be 0x23b41b889ad0135 0x2c0c681b30742) (w 0x8e440b81631066 0xb7c07388f10c66 0x23740f285db10d6 0x39447b400b84be)))))) (q (q (q (q (q (w 0x23da005c00b1132 0xca444c86ff063e 0x18e44c83890dfe 0xf0c45f855b1489) (w 0x24e324828a80cf 0x118424c84b50579 0x156c1f4864d12d6 0xf0c45f850b0db2)) (q (w 0x19e2f5809300ce 0x2fa049c4df17a1 0x142c15e406780ce 0x1ec049409b8a1a) (w 0x24e008835e80f7 0x2182053cec110ed 0x304c7c1818d16f2 0x209405388750c2e))) (q (q (w 0x24c43540a79b06 0x13c3a940a7814e 0x33e07a8860817f 0x356431887301e9) (w 0x21da072c0a710da 0x24c43580e508be 0x35bc2a1416190ea 0x251c6658caa82c7)) (q (w 0x148469781630d96 0x153c416846f0a12 0x21ac053816110c2 0x38a053c8750126) (w 0x149c21085d10b6e 0x29c2a6887512ea 0x38e049886b0a12 0x29c25c80e510c1)))) (q (q (q (w 0x14b2053c0e310ee 0x154c299833505e2 0x21ac06a886d131a 0x29c434801110ea) (w 0x2b6c276845a81ab 0x6d42a98e6f0ba6 0x12e43028b6d09b6 0x38e06a8861014e)) (q (w 0x355c2368a811049 0x21a443088750cd2 0x38c43680e5814e 0x254443a40d581aa) (w 0x35606a80e390ee 0x277c3a182910e31 0x178431e844b1402 0x71c2a98875097e))) (q (q (w 0x29c43480c910d6 0x39206ac0d510e2 0x21cc06a886d01ea 0x398206ac0e310c6) (w 0x1dc09440e38aa6 0x5863da81c081cb 0x58e1e784cf0881 0x11c20f2c0f70415)) (q (w 0x152a11cc5a30b56 0x97e37a8be304ee 0xa2e375869f029d 0x33a14cc1a90879) (w 0x21b443188730972 0x14bc19140cf8532 0x25c274866f1386 0x21d4388829b063a))))) (q (q (q (q (w 0x155406788770dfa 0xa66344860e819f 0x2ef43cb87b50fde 0x173424584cd10a2) (w 0x21c458385dd0de2 0x21cc07a8877044e 0x21bc053886910c6 0xaf621b852b01aa)) (q (w 0x17342458caf17d9 0x218c4398b070de2 0x21c42ee80a710d2 0x21da181c0d510de) (w 0xaf407a8303044e 0x10dc43188730332 0x582113c4b910c2 0x21745e441618f2e))) (q (q (w 0x25c15ec5b70e52 0x21d414d87c91386 0x111c0278744812f 0xc0e24581630eee) (w 0xac2818bef03a6 0x8fc2cf8a3d04b6 0x74e3738bc51166 0x2fbc3bd8eab0be9)) (q (w 0xc962bf86e715ca 0x1c1c35e8cdf0e4d 0x95612d8254865b 0x1e5419287e50185) (w 0x2f142bf832d01f6 0x30e3738255066a 0x30e06181d30a39 0x3ea0e9ce7d0b3d)))) (q (q (q (w 0x17d42f88bef0d7a 0x3ec5f785ec84b7 0xbcc28d86bf0d86 0x30c0e9857f04b6) (w 0x30e3738bc504aa 0x1ed435e84e70381 0x2fbc3cb841d0bda 0x1fa20e0c57f0dce)) (q (w 0x17b420286670d3e 0x3ec26586bd0882 0x74e2bf86e70382 0x22cc11f814117dd) (w 0x215c45b81cf03a6 0x1bbc295886310e6 0x35443786e7178a 0x32d20a0c0a710d2))) (q (q (w 0x2fbc01585030606 0x8fc28e8a3d0bce 0xae3738bc51166 0xac0e0832d01f5) (w 0x5820e0c6e7178a 0x15fc07dc0fb09ce 0x10742f684a10d7a 0x5863738bc50dde)) (q (w 0x3ea0e0c2590381 0x27542cf8c2b0d7a 0xd940b081c10be2 0x1bbc5e280c30282) (w 0x1b9c43188731666 0x35443784250a56 0x21d4053886910ce 0x25e067809710ee))))))) (q (q (q (q (q (q (w 0x154c061c5330a59 0x2cca067c8750352 0x33c43640fb81aa 0x29c43484a9012e) (w 0x15442dd8724812f 0x2dcc19a809310d6 0x2184061837b031a 0x24c43585510972)) (q (w 0x1bc43aa40cf90ea 0x31dc4388b070bba 0x21bc06788770b66 0x33e049886b01aa) (w 0x1eb443a85b30399 0x1b9c43b848d10c2 0x24c4358097104a 0x21a406a886f084a))) (q (q (w 0xfda0a0c0cf014e 0x1c6413a831b14b2 0xce41fa86e70b0a 0xdec5b98e9b066a) (w 0x1eb42a980c3031a 0x50443a82c110c2 0x33c433842501f6 0x21a406a886f0dce)) (q (w 0x21ac04b8825014e 0x3ec05840c38126 0x1b9c4318867084a 0x21a42c080d510de) (w 0x25c412819f014e 0x24c113886a8163 0x209405388690b02 0x30c43680b1012e)))) (q (q (q (w 0x96407b802a8163 0x3ec0b0859f1a56 0x12e42468867084a 0x21b42c080b110c2) (w 0x21a443188730186 0x209406a886f014e 0x15ba015c093012e 0x163a049c3d30dd2)) (q (w 0x17f204bc04d00b2 0xaa053c1110012 0x13dc72b40b182be 0x18b420e40c38c86) (w 0x110401180be819f 0x9c441e4023888e 0x23ac02b88f8817f 0x5c14f8cd681ab))) (q (q (w 0x205402b881681f7 0x11643e8802a80af 0x50606788450bea 0x19a4477863507a6) (w 0x18a0afc6630dca 0x380c47c41618726 0x328c3a688f48383 0x73e28982511296)) (q (w 0x23e466587071529 0x3e0c44c8951086a 0x2dcc44c42278b16 0xcd44a888f91f06) (w 0x13b411385d4847f 0x2ec0a18624844f 0x1c4c38a822711ea 0x19a47c188991996))))) (q (q (q (q (w 0x63411f40bb847e 0x205a05dc98d0176 0x89e15081431a92 0x3de4394815f119d) (w 0x3a6c41983230bd2 0x89c38a82490542 0x11620afcf831132 0x18a431586ad0d1a)) (q (w 0x162c0d985d4844f 0x1af429f8731102e 0x198c32285ed0056 0x233c35586ad07a6) (w 0xdec370836f0d1a 0x23bc270815f044e 0x8fe7c188990176 0x6f47bc84c51971))) (q (q (w 0xac29f88170366 0x19c420e88cf0c9e 0x89c1bd84730cc6 0x3e0c44c84e102be) (w 0x2ec477823f08b2 0x205c0d981bc84a3 0x2264108853f0ca2 0x34720dec0bb1f06)) (q (w 0x233c067816d054e 0xaa12cc5dd1162 0x1c2412c87db037a 0x1aac5f584c30d7e) (w 0x89c1bd84a304a2 0x3e0c44c84e102be 0x2ec477823f08b2 0x183c1ec8c6c837b)))) (q (q (q (w 0x1cbc20e80db0e12 0x1ab4357867f0cc6 0x8fc22c85dd037a 0x23cc1bd815f044e) (w 0x23bc7c188991162 0x36e27084a30176 0x392c6a88a85119d 0xcfc6a782f50d8e)) (q (w 0x304c46e80f711de 0x2de4419415f8176 0x29c0c681a911f2 0x6f61c98c13039e) (w 0x2de45b983350125 0x1b840c681a91066 0x70404941cf8c6a 0x1b840de88dd0c6a))) (q (q (w 0x64446780bb11de 0x392a049c6cf1066 0x39ac45b83231ca2 0x1b843b18729128e) (w 0x198c0a041c191de 0x24c0af88330382 0x18d437088f9039e 0x233c0de88dd07a6)) (q (w 0x12b2049c0bb11de 0x7044e1867104ca 0x1b843d688330f92 0x6f446e83d30c6a) (w 0x24c46780bb11de 0xb7c59187188283 0x24e049814102bf 0x15740a28ca311e9)))))) (q (q (q (q (q (w 0x1bfc10b41418126 0xbc44c541418282 0x26a40a088f90126 0x13cc2e785bf0e26) (w 0x6f60a080930aba 0x64446e8b79014d 0x23e421a81bd01b6 0x24c7bc88330282)) (q (w 0x18c47c40938726 0x36e119802a814f 0x131c231864907f9 0x6f6167802a8283) (w 0x2bea0e0c1e10055 0xc120e7c8c71626 0x17320f0c10105c6 0x89e0c681b11922))) (q (q (w 0x20ba11fc359105d 0x1604417425189ca 0x6c47664259919a 0x9c62cb88de84b7) (w 0x206213ac0bf0b91 0x63e5298835031e 0xea203ec07d0055 0x1aaa153c2250dfa)) (q (w 0xe1c1d689ed0cda 0xfe4098830b00e6 0x24244cf84fb0a42 0x150c75f8d151ad6) (w 0x4c40da825b054e 0xba43828a37044a 0x201212dca37044a 0x8bc01542a79b62)))) (q (q (q (w 0x1554209855e845f 0x30ec20f84908583 0x2ecc01542e38df6 0x288c3e7822285d3) (w 0x2bfc41942f18396 0x6444188835001a 0x8cc30f84330c52 0xb7c12182c303b2)) (q (w 0x6642da8089031a 0x6340868f088467 0xc6e37f85308607 0xe4c18186970202) (w 0xd02119c2330e42 0x42408888351bfe 0x83c02f80650252 0x8cc0c886550da2))) (q (q (w 0x19637f818d0332 0x14c2119c1990a79 0xd02181c6ff0212 0xcb62a983258322) (w 0x7a18dc3930635 0xce608681010322 0x19458b83030636 0xcb2032c39305be)) (q (w 0x63409643038ab2 0x2b3411b83248637 0xc0c18d81110672 0x4242c94303831a) (w 0xc0c36780708637 0xc960cc88028607 0x234447e80d911d9 0xc6c04587030e0a))))) (q (q (q (q (w 0x20d448281090252 0xc0c0c881990466 0x196032818d0726 0x8ce279864913bd) (w 0x3d2181c64b12cd 0x1f9a18dc7dd0776 0x10343ff855505d2 0x10343ff82250fc6)) (q (w 0xcb62a7822485d3 0x10343ff82e90fe6 0xcb619687fe85d3 0x33a19cc7051bb5) (w 0x25419640e181c2 0x1554112432d8ff6 0x11d4240832d0912 0xaa1acc7fb08f6))) (q (q (w 0xd643af435f8c9e 0xd6623d84750902 0x18d401583030fc5 0xd961e283cb0c76) (w 0x1f7407a816b0ff1 0x1ff412187fb0776 0x180438f81eb0d36 0xf141e583030cd2)) (q (w 0xba43fd416b8ff6 0x319400f424382d6 0xc6c3fc82cf13f2 0x90c3fd832d0fe6) (w 0x1524679801e859f 0xf1c1528159031a 0x122437e87f30792 0x11d43fd8481065a)))) (q (q (q (w 0x304408415988f6 0x3ac078802309a6 0x1ef43f58b990a36 0xc945ed83b108e2) (w 0x1fe43d68bc5003e 0x90c16787fd02b2 0x1f740b587e307a6 0xcb43f986eb0776)) (q (w 0x17043fd835906ca 0x5662a982248183 0xcb424480c11006 0x11ec23a87fb0902) (w 0x5ae008853a8183 0x2462121c5b304c9 0xc5c0ae426582ba 0x2360d2808c854b))) (q (q (w 0x22167c1a51a25 0xe2c650400982ba 0xc0e28883b485d3 0xac2139c36704e5) (w 0x15540a642b18dfa 0x97e13e825e829b 0xdd218bc5390b41 0xb9c0d1431b834a)) (q (w 0xc9637c83dc8347 0xaa161c2c30055 0x76c01542c5858a 0x7660ec802a83b7) (w 0xaa166c2cd0055 0x190401543598c96 0xdb6326802a86cb 0xaa1b7c6450055)))))))) (q (q (q (q (q (q (q (w 0xae401542d185a2 0xade15b802a8573 0xaa044c0890055 0x214015408f811e) (w 0x1e603c802a810b 0xaa040c0810055 0x7ec01541df83be 0x80e101802a83f7)) (q (w 0xaa0eec1dd0055 0x80401541e383c6 0x8ae115802a8403 0xaa114c2290055) (w 0x8b401542318462 0x83e108820e8057 0x7aa0f6c21103d9 0x84416a41eb8422))) (q (q (w 0x2461088090845b 0x11ec24081590911 0x5663fd832d08ea 0xf2c382870f0e91) (w 0x12241e483c70182 0x11d4196847b0902 0x7a0acc1590ff6 0x1c1436787371976)) (q (w 0x11d423d84810912 0x1fcc060815d0ff2 0x8c200fc7fb065a 0x1bfc3f040c1837a) (w 0xb5610087f88423 0xca2196c12101b5 0x2d3418643758712 0x1b1c11a43878dfe)))) (q (q (q (w 0x1ad21c5c2f708d6 0x101c19243a98dc6 0xed61bc8158875b 0x2141da43bb806a) (w 0x38620180e0876b 0x92a1e1c20102b1 0x213a1e2c2c50572 0xd7c23143c78402)) (q (w 0x17406943c9811e 0xec0f5405d81ae 0xf2e081812c8077 0x562099c0850265) (w 0x3b2a1eec131094e 0x4fc0ac43e98ab2 0x826104820d0496 0x836098807d02b1))) (q (q (w 0x854000806d164d 0x254466406d8f02 0xfde07f8158842b 0x69c0968ae30e6a) (w 0x39dc75f8cf087f7 0x96a1fec7050616 0x804185440d80fa 0x34546b580bc8823)) (q (w 0x4c205ec7050a12 0x348c1fb441d8112 0x83a1fbc131025a 0xb9c1bc89ad071e) (w 0x23c03f81590826 0x3a2212c12f010e 0x25f410740e9827e 0x1b5c58f8482827f))))) (q (q (q (q (w 0x1bfc702885903e2 0x21477f442d8712 0x2a7c24e80d08867 0xd7c168823108ca) (w 0x13d2068c4eb08e6 0x3440dc443586be 0x4c691825a81a3 0x1424206443d8a12)) (q (w 0x91c0f5440d8026 0x8c417283c4848f 0x19246ee43c593e6 0x12f476243e587ca) (w 0x4340ef83088883 0x112e0308d14888f 0x3b9a22dc2030769 0xa4c107445f867e))) (q (q (w 0xa4e1738379061e 0xc2c18883810461 0xc2c0fd824a8703 0x10ee21d89cf05ca) (w 0x113a230c2c501b5 0xf54481444f8382 0x8c2237c52b08db 0x288a239c20306de)) (q (w 0x3ba45b144758c6e 0xe04117447b95be 0x122e10080810903 0x2b12246c6a70e51) (w 0x16dc48044918bc2 0x6f418083b28933 0x12760de89f88603 0x240a250c6fd063d)))) (q (q (q (w 0xb47ab44a982be 0x23ec1998ba90906 0xcfc47e88ff116a 0x12b4407824d12a2) (w 0x1cec5e48d450cfe 0xb638883d50b6e 0xa6c0168ca31201 0x240c44d84a907aa)) (q (w 0x328c24c8952805b 0x240c1ea86fd0536 0x120e21889f48667 0x120e2418555127d) (w 0x126630285110b6e 0x72c07b85810a0d 0x351424c889e8953 0x126614d87110b6e))) (q (q (w 0xa6c24c8ca31145 0x1a1c68e449982b2 0x33e2ee80cf13aa 0xa6c2db850f0905) (w 0x12d619a820a8907 0xa6c2418ca3002d 0x1cec651801a8907 0x24ea25cc29b0d16)) (q (w 0x12f60e5884d0cc6 0x27ca25fc5810415 0x39ac009801905aa 0x227425c889f097a) (w 0x6c2db84ac8973 0xa6c25c86710cde 0xcd41ba44b992a2 0x1bf40ae80f70416)))))) (q (q (q (q (q (w 0x20f428980bf05ba 0xd7c10080c0897b 0x153c21e40818102 0x1cec02944c391d2) (w 0x244a029c68b115e 0x16244868053085a 0x14e47488d900ce 0xe2474986d710b1)) (q (w 0x23a4029868f0d16 0x1cf4345820e80a7 0xc2c42c86d705d2 0xe1a107c6fd0712) (w 0x17ba174c69303f6 0xeca1c3c60d00ce 0x20f407b8389096a 0x26321d9c1bd02aa))) (q (q (w 0x116a25ac6691076 0x6f4263c47300fa 0x2abc2208e6289b7 0x49c1da81590883) (w 0xc02093c07d010a 0x2a9a180c1fb070a 0x8a436b80730756 0x49c18083110616)) (q (w 0x9747c08705086e 0xe1626d8301837a 0x12d642d863d0969 0x243c33487a10415) (w 0x136e254858101ee 0x56226fc35f0cc9 0x5e00b801b003a 0x76067857d18f5)))) (q (q (q (w 0x1a72270c5b11729 0xd7c26f86a50572 0x2bdc11686aa89bf 0x13b4451422d8d3a) (w 0x4e402181ea89cb 0x4e6350822c8087 0xac46cc8b9708fd 0x2e5c272422d8aa6)) (q (w 0xac62a982b11b32 0x11fe3df860b02b1 0x32a272c63d16cd 0x1a2c61080cb946a) (w 0x79c1f98b5a89cf 0x16bc2ea41e78cf2 0x13b433986aa87e7 0x5641ed8c7c89d3))) (q (q (w 0x19cc3578dc703ce 0xc0c36a86d70642 0x13b437f85b31562 0xa1c1c48d4b002e) (w 0xa1e2ac8d8a83cf 0x6d41e581330419 0x2140ac41338ab2 0x2a7c066408580fa)) (q (w 0x36c11882690976 0xf0a066c0890586 0x212106c38103b6 0x404298426985ce) (w 0x1b4408683c28587 0xc0e37f82c30a62 0x8a2190c9a50741 0x8da03cc20100f2))))) (q (q (q (q (w 0x17cc44b43818402 0x3c428a80228787 0xf6e73589ac8047 0xf6c1b88bc10741) (w 0xf6e388843b0ce2 0xd645e280cf1219 0x76c02280db079a 0x2140ac81070142)) (q (w 0x1c4d6841105ce 0x332022c43b058a 0x207c48681a506b2 0x2f6c4ca8851181e) (w 0xe841d28337177a 0x244c41e804506e2 0xec478780070dc6 0x1bc446c843b049a))) (q (q (w 0x3405283db1226 0x2860af8070808b 0x2852022c199008a 0x11602285ef12a2) (w 0x5a066cbcf105d 0x6641ed415f9946 0xf6e2b28f2283b7 0x11602281db11d1)) (q (w 0x58c45183ff13e9 0x22745e280cf090a 0x224414d89511462 0x18c41e186f10dc6) (w 0x11444a8897113e 0x1161998045114a 0xc82067c5dd0ecd 0x38c09886dd031a)))) (q (q (q (w 0x74476341638aa6 0x93417b8e590f22 0x11ec21d86c70d86 0x1bfc30e811b023a) (w 0x101c37888ad0e22 0x58a08dc6e511ba 0x1bf42d98285010a 0x7461b881d682c7)) (q (w 0xb720b1c1630089 0x3240b181db8126 0xcbc6b34163808a 0x200434980170496) (w 0x15c432e829b1386 0x58c19a822d050b 0x90c2564321808a 0xb743b189c30ce2))) (q (q (w 0x3240b183350642 0x2afc2184163808a 0x38c6e68b950dba 0x73403842438aa6) (w 0x12b606481da8643 0x90e37e85b30485 0x58c022817911d1 0xcdc1418e5a82f3)) (q (w 0x4745348aed067a 0x254430e828d0236 0x18c447287110606 0x23a437f88dd080e) (w 0x58c46688e302f2 0x11412183bc8237 0x21474b40458236 0x12841ba411b82b2))))))) (q (q (q (q (w 0x58e37e80bf023b 0x58c1ba84a10765 0x6f40aa815d0dfa 0x4744814163808a) (w 0x47602281630dfa 0x4720b1c4a10509 0x89a08ec0450576 0xedc250834b017e)) (q (w 0x1bf41c4837505d2 0x237c4668045037a 0x47602282bb023a 0x18a0bcc63111a1) (w 0x1141c982278022 0x14141404243823a 0x2f6c35b83251c66 0x55441882710326))) (q (q (w 0x101c46f88ad11ca 0x23740de88cd0c62 0x474022824311c6 0x11608e804505d6) (w 0x288407f80d10ba1 0xb1419681dd041a 0x109421d831d06be 0x155404786fd0262)) (q (w 0x120c24c40d1808a 0x5a08ec8a50972 0xa6c5e787c9057a 0x836489883902ab) (w 0x344121c5b31a6d 0xa447740d1808a 0xdc44a8823114ca 0xe9c1d082dd0542)))) (q (w 0x341af86ff0332 0x1fdc14c4029811e 0x30643d28eaf0f72 0x664146c5dd1952) (w 0xcd416e869b11de 0x11421b872b0052 0xcac47688f311e2 0x29801a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(4,14161182772),(5,125908443381812),(6,6980034645),(7,468425493705203782),(8,712789),(11,14631420108),(13,119860593524871),(14,160632553102247480991249666412937717760029),(15,657599221734563937),(17,8295763047532366175352370523185173),(18,6571787945108127219751975408402441),(19,68010047270111171421732997),(20,42373807874514856286094012077589307432),(21,8560081975006121230376),(22,1148541063167475753),(23,46733271146501),(29,774709855079800873),(30,116561655931021),(33,626467786025566775178818920489),(34,1148544363045388328),(41,9408974502908421783636),(43,1139528367697166352),(46,7674638256168252833927),(49,140202094542912),(50,4362502177),(51,15369674953),(54,8052408797934819377209528872771625),(56,2064436),(57,12953575596),(58,125355063803968),(60,792723704102576168),(61,7969925795479465107591),(62,9195020328),(64,110513871708200),(66,9799016488),(68,9731907624),(70,118757793079429),(71,13490004008),(72,7379346223155702169641),(73,1139534415144861761),(74,16980287575),(75,454910296507867143),(77,117112150016204),(80,2089012),(81,123708816728197),(82,876630),(83,117656200593472),(84,1139523414189940768),(85,9371648620262064889941),(86,1139537164662710374),(87,292758717542432797),(88,125906698272808),(89,1013420427815583879),(91,9372085527150213128245),(92,140203303690433),(93,1139536614907363414),(94,8486475169637701583038),(95,1135023664799686749),(96,1044941227563221032),(97,8781690621112198930577),(98,495452590436827177),(99,16980123793),(100,15100207189),(101,77078282337941882249281713),(102,9408979001010960269340),(103,6087893975317026086985),(104,9408875423717895176232),(106,1144053407936053374),(108,572013783363952705),(109,1044931881580167208),(110,117111478550676),(112,2150190464163683073838761944072196),(113,123709958054098),(114,87970863521927),(115,15504023604),(116,945858736622305427),(119,262470492295739760873408970758),(122,572015433302425665),(125,8560320694376492990597),(126,3099179116718851145732),(128,10000425012),(130,117107988783156),(132,10537312308),(134,10000310324),(136,14295408692),(137,7859159740101682143365),(138,571992890830880815),(139,117107988668468),(140,7822122130718134927413),(141,720662261841051688),(142,9408875423716551950389),(147,8486470657788246827048),(153,123709353893928),(154,118760746262673),(155,129757876101316),(156,2832539045185604473609242397418217172900421673),(157,8744499848655498158178),(159,569519521424225362647801192489),(160,294039692322463433646375140678487245906052),(161,12483698833),(162,1148557008301678808),(166,968384434159198353),(167,287234129043011769866463117318),(168,1139536612959887380),(169,106113677393948),(170,140204712845469),(171,436896997912944672),(172,9798992004),(174,1581108),(175,140204712870094),(176,140202095419478),(177,1148557008301646017),(179,623979814585573784367605579829),(181,876631),(182,3837377684775725768740),(184,7674624745370176069774),(185,36875705900513246224834593),(187,1035937875927834652),(188,1008916274741043296),(191,8818075149170713075782),(192,140203236532443),(193,139650929770524),(195,1148541614534811808),(199,123155772473377),(206,127008694264015),(208,436884902009708561),(209,628937015646912955181771686035),(213,7121298999746992775313),(214,1013428677172764817),(215,1139528366354661440),(221,981897982155915292),(222,12953460776),(223,81922609545268),(224,125905154768936),(227,127008962699471),(230,140204712902708),(231,7933000780483373375529),(232,105007722962973),(233,6378258780376274103783398777757384804017788303307751060504597),(234,53332488675393),(235,35738289086493),(236,95118829191208),(237,1013427578130317377),(238,125905692565544),(239,90718635196456),(240,11007057972),(241,125905155432488),(242,414377898989232157),(243,631418941572174998429398073385),(244,9408979005958091751510),(245,774709854475821097),(246,1026915284114505769),(247,1026915284114505781),(251,110621398517237324282839118),(252,1324114368627269638),(253,11745419304),(254,123709554950289),(255,69823768085962437826478144),(256,11208286248),(257,15503515688),(258,118210990178439),(260,8523170473009478852740),(261,414377898989232148),(262,1148544363245912092),(263,1148536115432570921),(264,135800760025172),(266,1139520662726672456),(267,1148557009711014095),(268,2213848006566183337993),(274,972895726811005060),(275,140202094534720),(276,792724804889280552),(277,1044931881714614312),(278,140204645818583),(279,1044926384022028328),(280,1044931881714384936),(281,1139541562978214089),(282,35667148993257142550298631),(283,14429765684),(284,15053115179580162408514),(285,609136020865042665327647940745),(286,118761551274131),(287,76774168945773310303076384),(288,1769972931565568044),(289,140202833797321),(291,5152306513026551402355797151621161),(293,12483674284),(296,1026930676673093660),(297,59927746158624),(298,4280113054991763611693),(299,238715522013962260),(300,7822320292946741272648),(301,65289927318523852845285508),(302,139654956851272),(303,572014334193311791),(305,1139528367697559616),(306,4295393308),(308,12013609000),(312,1008922871139590228),(313,9334845229950213267601),(314,9298113862039033856032),(316,157908632347869603129126486432674708979732),(317,140204511649982),(320,10884056434532395089986),(322,1148557008301646012),(323,123709958037697),(324,3837314620635906121735),(325,8052379083746471807875246555832326),(326,11510641282244579415380763463519388488416115466272),(327,62871743399174749788635270),(329,9076834030386760695849),(330,1148544913942175945),(331,122106193731489567057715232),(333,140204712845519),(334,16040190086),(335,1031444175261311109),(338,869283245211688981),(339,5756032722676344234012),(344,1148541614467579968),(345,1144040762612105321),(346,864776896872185889),(347,97318524297256),(348,11879702568),(351,9408969986661927780404),(352,8523364146483743998084),(353,135252816322612),(355,106115489857681),(357,14295531572),(358,106114751537192),(359,10537279621),(360,11879456808),(362,7084301905715446415400),(366,16913187028),(367,1466420),(368,468430991934496847),(369,9408879931166081867977),(374,1035937878343753792),(376,727940178934704265738620092457),(378,32988905898004),(382,74354435558486954620657696),(383,106115624206481),(384,9372085526608444137512),(386,97867541938228),(387,8449622215536330580174),(388,103365100077108),(389,1556646),(393,16510337076),(395,626465065425896260254897348744),(396,1139534415010627648),(397,7969943785685497561233),(398,140202431152343),(399,1148557009710751933),(400,17114578996),(401,139100905914525),(404,135252883783868),(405,15436791927),(408,1144038014773264510),(409,17114595424),(412,118209446723647),(416,1013427578130890780),(420,8302016735550037934284),(421,106115557081245),(422,1044962122311327879),(423,9298230997419579539660),(424,1004359347591594057),(425,1035951623716372582),(426,15101075528),(427,1139548157161881652),(428,15638241320),(430,1139528367697264668),(431,15638011944),(432,17614238570642527759756376763237924892),(433,382843356084346909),(434,128108608659496),(436,7084401006900166230069),(437,1135012671898640437),(438,128108474212392),(439,15638257704),(442,140204242903228),(444,14429765779),(446,109964116074568),(448,118206560108584),(449,292763115588919313),(450,1144053408003006504),(451,138553901883497),(453,1315901875013570764798486632463878536372232228),(459,9335097462319832735945),(462,140204712976436),(465,12819341489),(468,50583239294995),(470,88859885128365020432375848),(471,1148544911995813960),(472,436895898267099168),(474,968365188544774184),(477,968365190423847046),(479,9335115476716328812708),(480,35737685065757),(481,963886881375584320),(482,1044953322191126568),(483,972895730300674088),(484,972891882211819560),(485,118761551298707),(488,1144000075715584033),(490,139103255052384),(493,4353954072834540789810),(494,972881983855280260),(495,11953940561512800755716),(496,11953940565911115702276),(497,8560262144832491298952),(498,1031443075682607240),(500,123709353894045),(501,14295834757),(504,16980123821),(505,1148541614736146592),(506,56823350899569048402034740),(507,972895727750717572),(508,1026932878649892996),(509,118761685786781),(510,1035946675981058238),(512,292763115857379348),(516,139100905914420),(518,7969961830873352429608),(519,1139536612960993444),(520,12751790120),(521,127008023060627),(522,140204712632372),(523,12027736550504854511622),(526,118757994405928),(529,120411020501140),(531,139103523487844),(532,38387748699819012279222310),(534,140200685396069),(535,9334520931187173957652),(536,1035941177416278150),(537,118761551077416),(538,1139523419156906024),(540,609136020532996765652469678228),(541,17114169384),(542,972895731307782279),(544,8486475169636828897427),(547,103363018915880),(548,262471399174598936929398964252),(549,9076770979996406718599),(550,1071986468787331217),(551,125904013918248),(552,574474001996506921287833665669),(553,103364630290565),(554,32040297616812779986280454),(555,3837251565841264443409),(556,139103657705574),(557,1040449720617582632),(558,936854835097075848),(559,292768064196550673),(560,1044930232312725544),(564,123705862881296),(565,2109620688057955812204622354128902),(566,15034138720),(567,15033172055),(568,15053020595190753755202),(569,127005405282344),(570,454892702644117542),(571,8194407952312476149613803231084576),(572,139645896450142),(573,3800421137436625084476),(574,8302007728900203085969),(575,1031448024156020882),(576,1108013062823149608),(579,515044718053547153251739172996),(580,9335034403677772824780),(581,1108013065171951656),(582,9408979023553500119272),(584,1139537714687320260),(585,17114341523),(586,959364588843016244),(587,1035953271506542656),(590,139101174210600),(594,954873628364275740),(595,12751806599),(596,3726679198785985650717),(598,1013427578130309185),(599,1751958533525987372),(600,1026930679089012800),(601,1139536614907257008),(602,139103724937409),(606,9408974490811310547029),(607,3579051189256885346324),(609,1135025316550467668),(611,127008022855720),(618,1148557009710751934),(619,9335160511064878801074),(621,628950009164080207415518502941),(623,628944875066769578662406201384),(624,123709555400911),(626,1071983720276959437),(627,1148555909259911376),(628,1071980420131061933),(639,1148544913673625776),(643,414377898519330836),(654,50583239688212),(655,53330676514864),(658,954875284611965093),(664,135252816330804),(665,1139534415481471191),(666,125907840344228),(667,5111655026530485128788836026023989),(671,35738288988177),(672,122060287959238),(675,954848889419759649),(677,554003234286264358),(683,138003206561990),(691,76775866352538295910121670),(692,12617809972),(693,17114341428),(694,9408884439714182652111),(696,1148557008301646014),(697,139100100599860),(699,97868145918004),(705,436891499951816733),(707,12953321629),(710,436899197472735261),(711,454910296508121096),(719,3837377681477190885412),(722,1107994921686679684),(723,292185285143130397319258210311),(733,1130522268155240510),(739,140204712501300),(744,981902929958609095),(747,4685941425714831745097),(751,118207835963539),(753,15436906723),(759,138553901777001),(765,125909249663177),(769,572010483352510493),(771,118207835955252),(772,123709555318944),(779,14430150708),(791,118757994422324),(796,3800484189480675614761),(803,1013428673146036276),(809,954848892909838389),(810,16510214196),(811,139103724937380),(812,51133398310982),(813,16980123805),(815,15369019444),(816,123709488275652),(819,200118431744044),(821,112710479159430),(827,1035946126091026566),(829,1062975420302393508),(830,1135037413527748780),(834,3837386678229943779335),(836,1648386740299874350),(842,157908631861059581364281974464574323326982),(844,4685936917166730846270),(845,140204712960188),(847,14647097636781151133702),(856,54429382639636),(857,1144053402029162524),(861,69825297104947),(868,436900845800628241),(870,1144040764491153513),(871,16979828788),(877,7379400237759766896661),(886,1040450275608535175),(891,7084410015748688412725),(902,130857454854310),(908,16979968052),(910,1144052860663316666),(921,69826371108926),(922,118761685516423),(925,140203706245335),(928,140203706269886),(933,68916593605952107541200932),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(939,1139540459775164573),(940,4706058835194243242142126646034496),(941,468412297619251205),(942,14295728180),(944,15503728812),(946,69219341984059482428383380),(948,69826371108911),(949,3252503),(950,76472232805451454317994120),(952,3318043),(953,123709353918621),(956,3837359656632179826705),(960,3252519),(963,1108012517094449353),(965,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(968,727944410248868925175312482327),(969,3350833),(974,1148557009710866622),(977,3350845),(978,14905446628856040955950),(979,140203236565190),(981,3252549),(983,3318085),(985,35738154770449),(990,14942340130748496445506),(992,14610298737421724516418),(994,19275956037725488262696616445012508678),(996,140204712632477),(1002,4058752127208505663561),(1003,1144041864137384101),(1004,135252883652780),(1008,139649050722388),(1022,1143994578694602878),(1025,1008886589873487968),(1027,127008492937417),(1033,139652271947863),(1041,1108009218089877719),(1059,29140346839060),(1062,59380540940324),(1063,118761685827750),(1064,4362461201),(1067,382843355748802580),(1097,3984965149811403989012),(1105,981897982156210240),(1117,3837377668281373466665),(1120,140204713025767),(1121,1134992872366907445),(1123,125357748199465),(1125,19275956037725488262696618093675855876),(1156,139653010940109),(1168,4280131070491999150116),(1169,1148548762434142399),(1170,16980418747),(1171,69825297276990),(1174,463922444504735766),(1176,140203706269907),(1177,19275956037725488262696618095085256710),(1178,8043501078399339872396),(1182,1148557008368713915),(1186,130306355789908),(1189,17114833084),(1191,139104060399804),(1192,17114833125),(1198,2150158270771006118245676999884844),(1201,119303454769224),(1206,127008023134409),(1209,1008892638194090080),(1214,999917878962102407),(1218,139100905775151),(1220,129757876101284),(1222,16980418748),(1224,69827176415294),(1226,262470492037476332793191841836),(1227,436884902009765917),(1231,968384434159108228),(1232,631406847849362325410199158806),(1234,16510238783),(1237,118761685950612),(1247,8560262140434176327816),(1249,16980222140),(1250,122608030015634),(1251,38387674840762030773149716),(1252,140204712976574),(1254,806208108530794516),(1255,17114325164),(1259,88521222914112),(1262,572022030372397118),(1264,122060287959206),(1267,17114833069),(1270,1144045712428294318),(1273,14429864102),(1277,454896551270359060),(1278,972888031169249425),(1284,69823350833184),(1286,1148557009711120606),(1288,2150190453584585897409895756611588),(1292,14899929301),(1293,9335097462319832735908),(1297,3837377660034230853670),(1302,3726625148993387438100),(1304,8412616123095850721344),(1307,118211795378312),(1318,127558852821167),(1321,85771571437601),(1322,382843355278901268),(1324,490934144717955118),(1326,887272903971323924),(1329,436900846605959197),(1330,1148557009711120574),(1333,62870636653085369849487502),(1337,1126035161941188755),(1338,572024229798355023),(1342,7674566190327676371077),(1344,69825498677277),(1345,137997233078366),(1353,8302007728900203405472),(1355,69827176357953),(1358,1148544912331448496),(1359,13825794191),(1360,126459138875433),(1364,139650863194285),(1367,118761685827731),(1372,68916151280401209981665300),(1375,135253286338695),(1377,314470321470415540720478142508),(1381,8597223188624259563698),(1382,118758464290951),(1385,1013428677173125280),(1386,122105418783588687511167017),(1389,1013428677844263072),(1393,14496825477),(1394,123314344747336099095494722),(1396,12953551008),(1397,17114833087),(1400,140202833797265),(1405,126457259827241),(1406,139105000005820),(1408,292763116058705949),(1418,3837283095438514528273),(1420,35667370430758768689618982),(1421,1144019871287713966),(1440,2353017036080757977688354706538532),(1442,972895731106521223),(1450,454892702778335252),(1451,1148553159809417388),(1455,135252883685548),(1456,123709488226505),(1457,463922444504809545),(1465,69823350931488),(1466,463926291520200745),(1470,157908300264026684373581145366796356141092),(1472,1031444175731146949),(1473,7268485594932174037033),(1476,9371972920119111884869),(1479,1144039663100477545),(1480,1026937276695650388),(1481,118761551454356),(1492,454896551270432809),(1497,9334507411593541099561),(1498,1148557009710989502),(1502,53332421550112),(1507,572010485097603104),(1508,1148557008100319422),(1510,122105418783584289129087008),(1515,69826908004411),(1516,123709488275604),(1517,53331616145440),(1520,32988906012692),(1524,752705931634138946563052240912),(1527,4021795574921199894572),(1539,8032148671856153285989410246230045),(1541,14942227534160608165904),(1542,8264843976389180268597),(1562,69825297129531),(1566,118211795779732),(1571,436900846203305999),(1577,53332622876701),(1580,1144030860094988372),(1581,14497128581),(1586,69825498619933),(1591,14905446628855839596585),(1594,21103644601263457654040081686669410348),(1601,139654888955999),(1613,8560262138234951311495),(1615,7564011834922329342097),(1617,17114833101),(1621,1067478469435760772),(1623,4353900032388126875727),(1629,436900846606229533),(1635,140204713033900),(1637,16980590821),(1642,609136020865042665328319463561),(1671,53332153073729),(1674,1108004270019092678),(1676,130857722839121),(1681,118761685328007),(1688,8449631216137508806790),(1698,140204511650014),(1701,140202833731774),(1703,382841706011574301),(1716,972880884343742597),(1717,1108004270019068111),(1721,292768063391268881),(1722,999917878962151559),(1723,53330676531248),(1727,118211795853513),(1728,118761551708317),(1729,14430150813),(1730,70125667499474967975755911),(1744,1013428677844263047),(1752,53332622778385),(1756,1108007568822436055),(1764,436884902144081949),(1766,123709958054086),(1769,53330676531260),(1775,69823350874141),(1777,8560302678878136598664),(1785,69521536667095274670841990),(1786,118760745992327),(1790,10738532373),(1792,56631627399206),(1794,17114341542),(1796,292763115857453076),(1807,17114832957),(1808,139652338819167),(1814,123709353959584),(1816,124808865546388),(1817,53332622811168),(1841,122060287959187),(1842,1139538264443191472),(1845,16980476083),(1846,17047535735),(1848,1067448230181314708),(1850,8191327264454791561351),(1851,1728702),(1855,968384431541878929),(1873,7969889742489767706758),(1879,15089914069593136472110),(1880,8560257638483816398993),(1890,1035941177416278183),(1897,851244104804614164),(1898,91816603738213),(1902,463926292795170823),(1922,17614238560735380151424584671998345233),(1926,436884902143926289),(1927,436895897461628957),(1944,67792777977970753722514664202713972768),(1960,97867675975782),(1963,3726535066004918345748),(1980,15101141149),(1984,16980123808),(1985,16980385985),(1996,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc16e87c90d35 0x3c3c008829991de 0xb7434d88ee8577 0xaea15ec3350022) (w 0x116448942bb8c56 0xa423682bb058b 0x23c098402981a2 0xa215dc55d0352)) (q (w 0xb72014c0d1095a 0xa6068802904c6 0xba6474895111c1 0x20c4175c7c91295) (w 0x19fc76a430391d2 0xdc41508a650462 0x67c19f8dc91602 0xd7c47486ff0606))) (q (q (w 0x23c46f88e305d2 0x8c60148897008a 0xa843ce84350691 0x6440eb83a706e2) (w 0x1bfc15d8341067e 0x19f20a2c55d028a 0x36c135849b0bf2 0x64458082a10d5e)) (q (w 0xd04279835f1bc6 0x514047855d0576 0x3440148897008a 0xb7c26b40298462) (w 0x76423040d1802e 0x5fe1ff817e828b 0x2fba0c8c19f0b19 0x21343a58253091e)))) (q (q (q (w 0x51421d4231915a 0x1141af8029011e 0x5162db80168053 0x10ea0d5c2cd0355) (w 0xd7c04780db04ce 0x11437f8375037a 0x116c24040298052 0xd942f0834d0406)) (q (w 0x94e2a989e0808b 0x1a2c37d88c10919 0x328c39d88a284d7 0xba634588a50536) (w 0x1a2c1b782030e19 0x5a192c0290607 0x139c2b6832d89da 0x6042d98d450da6))) (q (q (w 0x328c39d80168693 0xece03883658536 0xe820afc21702bd 0x2f321dec3a515aa) (w 0x10961b9837718de 0x327a1d4c0f10751 0x1a7c4654435834a 0x178431f839688c3)) (q (w 0x120e57183dc872f 0x1ef217fc38905fd 0x12365de83b117b6 0x1266417815511b1) (w 0x37c28d8b5507bd 0x47c34f80030a06 0x1c0c280551c66 0xf7a02ac7ab0ed6))))) (q (q (q (q (w 0xb6c28d8b550afe 0xc07885030752 0xb8c48940038dc6 0x6242c580df9792) (w 0x1463a88a1100a2 0x72407c875b14a9 0xdc402a80508753 0x440528007091a)) (q (w 0x1a2430a891280a3 0x162c2cd8bc905c6 0x12c02780490312 0x12642aa80510442) (w 0x1e3c3fb83710e56 0x1dc41e08bbd027a 0x123400183a90ea2 0xdcc1bb878d0332))) (q (q (w 0x3e643d586e3000e 0x1261928011014a 0x12415e828d05e1 0xccc0cc83a7091a) (w 0xddc3c680070e56 0x2947cc878106e6 0x7e2024c3250022 0x2943c680510002)) (q (w 0x2a82027c7810022 0x5c27e853512da 0x70c17984a30a36 0x38cc10d8ae507be) (w 0x614025831d0b92 0xc9431b863b0dc6 0x62408f80010aaa 0x17242e58ae50956)))) (q (q (q (w 0x155402780df0b16 0xe9c5de8499027a 0xdc40cc8f0f0006 0x1eac3b5878f000e) (w 0xddc3c687711f32 0x1b8c00880a506e6 0x6192863b0c66 0x12e48189c911f9)) (q (w 0x12c78780010531 0xdc402486330c6e 0x146a000c3250022 0x7241798e3307be) (w 0x37c23a821d0b16 0x1b8c24c8555009e 0x1234001813d06e2 0x2ef47cc87ab000e))) (q (q (w 0xc940cc83a7067e 0xdcc1bb878d0ee2 0xb72024c011014a 0xebc57d404f83d2) (w 0x2432028c3250c76 0xc9431b8aa11392 0x15414a820c80ab 0x155406f858b18a6)) (q (w 0x12c027804900a2 0xdc400086b90de2 0x32ec1a340018022 0xe4c0168199074e) (w 0x1c40e6858b064a 0x294257879b0002 0xcca000c3730022 0xe9a024c33d0a3e)))))) (q (q (q (q (q (w 0xe4c01681991c3e 0x40248071064a 0xcfc4cb83328003 0x4408e80628093) (w 0x1bf44e484d50097 0x12f206fc01100c6 0xc2c10383750696 0xc9406f88a5041e)) (q (w 0xccc00880630dfa 0xa544a8891281bf 0xc94319805100aa 0xdc400080de80a3) (w 0x11847cc40018142 0x17ec00b405586ee 0x227414a8894823b 0x328c0a240b98172))) (q (q (w 0x47e0388bc90536 0x16cc39f86d501c5 0x40a2c3710dfa 0x61600080c903b6) (w 0x9ec27f86430195 0x79a065c4f30d16 0x22941aa82c9086e 0x5140314189864a)) (q (w 0x600081850192 0x2bec36987170239 0x16cc1a4873f1542 0x18a46a583250dfa) (w 0xd4c06588ce823b 0xc94319863b023a 0x1bf42d98b568197 0x46bb8332823b)))) (q (q (q (w 0x37e06f80a0828b 0xe244524185828a 0x284174804a8393 0x6140a2804b8712) (w 0x18c6bb88ec830b 0x6160068001030a 0xa1429f8af1103d 0x614000839f066a)) (q (w 0x61400681db064a 0x1d0434581888003 0x4762d98bc9023a 0x4720b1c1630561) (w 0x47603181630392 0x60c2800d0002 0x58e14a895111b1 0x18a40b1826b1219))) (q (q (w 0x61619286370c76 0x1420c4c39d05b9 0x18a405c889f0712 0xc9431b863b0c66) (w 0x40a28051844e 0x1544731847e8173 0xd4c5508afb0b66 0x2e400083250c66)) (q (w 0x233c2798922828b 0x18a40a2868b0692 0x32406583250c76 0x1e32000c0b90002) (w 0x118a05cc373091a 0x22c27b85551d46 0x2e402384990c92 0x254441e881f00aa))))) (q (q (q (q (w 0x2941cc8395005e 0x1c15482a3055e 0x12341de402f9e1e 0x1c00680a500ab) (w 0x53475840b9864a 0x2e446c864909ee 0x254441e881f0332 0x1b8c0168f0f005e)) (q (w 0x41578393001a 0x66402a40cb864a 0x311c0c54055800e 0x32c08f41458b36) (w 0x273c2e38070823f 0x37a065c0cb023e 0x32e065804b8096 0x37e4868155106d))) (q (q (w 0x1b1416c83d91681 0x47e0e58ba91176 0x4f40a28f310f79 0x2e40018771177a) (w 0x1c78781990007 0x1ec43d28337072a 0xa8c371811f1d5e 0x340528001064a)) (q (w 0x34205ccf0f01be 0x2e4038829b1946 0x178c37e8325005a 0x2e602583930196) (w 0x3c3c65d858b0399 0x32c17588328197 0x23b4006806305ba 0x244a05cc00d0172)))) (q (q (q (w 0xabc40e84f71cca 0x18cc5508afb00a2 0xa8419280b90c52 0x1a4c20440518002) (w 0x15205cc69b06ca 0x1b8c0b180e7005e 0x3405280510002 0x9ac16e402f864a)) (q (w 0x14431e802f01a3 0x13c45d9881a805f 0x19bc54e86ab019a 0xc9414d873b002e) (w 0x33634580010542 0xe6c1ca80070005 0x1e943d78eaf066e 0x3c3c066890d023e))) (q (q (w 0x1b8c0178051055e 0xc94151800d014a 0x14434583b30002 0x9cc06188ce8007) (w 0x273c065835d1766 0xb740c4881711de 0xabc0178003009e 0x181400082a1064a)) (q (w 0xe00680510d16 0xbe006804b00c5 0xbc1c980030059 0x6140684003864a) (w 0xc028802d8c52 0xc4a8822c8007 0x37c0e88570805f 0xc84001802f121a))))))) (q (q (q (q (q (q (w 0xb72017c0030b66 0x32401788ef0176 0x18e446c402f8006 0xcd414289130486) (w 0x1b8c19082a3023e 0x16cc0178001064a 0x24c407140018006 0xc2d980010d16)) (q (w 0x600180c903b6 0xe00180c90239 0xb44898951120d 0xc00086330c6e) (w 0x7444184001864a 0x23a40aa81cd1792 0x328c47440038002 0x16e42db80170002))) (q (q (w 0xb8460540038006 0x1f547868e33077a 0x19fc1b881991a1e 0x7345068bb504e2) (w 0x237447188df11ca 0x1bfc19280030002 0xf6a016c00111d2 0x10bc235823105de)) (q (w 0x238476e85dd0396 0x172c71982e112a2 0x23a419286f10b92 0x1f540cc86e50002) (w 0x162c37f8a650cfe 0x3462017c00111d2 0x19c440a8d0f0286 0xe3439c89cf1e1a)))) (q (q (q (w 0x1a4c38c404b86e2 0x23a40258a65005e 0x1bfc192800111c6 0x446e88df005a) (w 0x55441840038006 0xdc402588dd03ae 0x1bec1ce89c9141a 0x72c1c5402d8d16)) (q (w 0xb601688e8805f 0x400188df064a 0xf041518a588007 0x1f245d4883105b2) (w 0x198c2478729066a 0x23845ba81cb1242 0xc9400088e912a2 0x12e00088e30dca))) (q (q (w 0x1bfc0af85af0399 0xc000804b11d2 0x13a41d187288097 0x27244608cc7002e) (w 0x60434586ff042e 0xc000804b11d2 0x18cc01688e28007 0xb600083250006)) (q (w 0x1a2c0c084e5002d 0x12c01688de8097 0x233447087a70836 0x18cc31d863711c6) (w 0xe00083250006 0xc44b831f11d1 0x225c1ba80010dfe 0x600086ff0006))))) (q (q (q (q (w 0xe241078e771689 0xb62a780bc8007 0xfac2a28a37133d 0x12e2a68509011e) (w 0x2027c1e301b5 0x42c21a40519432 0x2ee087815880c7 0x2f601682030615)) (q (w 0x30e21b800115d6 0x27cc461810b1725 0x15141b88ec51ba6 0x1bf42a780bd0606) (w 0x240c2dc80010a12 0x10dc06180510b66 0x3365c08c3c8197 0x30c06581c90179))) (q (q (w 0x28605084370002 0x14a419a8b831219 0x5c0858063019a 0xa8c4ae40638a9e) (w 0x12602481d7015e 0x144c45284c300a5 0x16e42db80171946 0x122029c00100a2)) (q (w 0x2f6c031883d0af6 0x207c02981990b92 0x16cc2c589171b62 0x16dc00b8ca3090a) (w 0x1c00080510b72 0xbfa024c0a10c76 0x12430b405385a6 0x328c48140498002)))) (q (q (q (w 0x1242dc85b7002e 0xf8a024c0510b66 0x153c031c35f011e 0x5c0008ca311b2) (w 0x12402885b90b6e 0x27ec1f788d28143 0xcfc291852101d6 0x360c6bf8895105e)) (q (w 0x16e42db80170a12 0x42a7804900a2 0xc46c40bd8142 0x153c65180a10092) (w 0x16e42db8017017a 0xad2001c00100a2 0xc30b40498332 0x3c3c41f40038002))) (q (q (w 0x23aa028c8a711d6 0x102c07040a18156 0x3fc08387fc8157 0x30e11f88cc817b) (w 0x1e430881c30d61 0x4a423980bd122a 0x9f413b8089034a 0x21441d288210542)) (q (w 0x1b9413c87a506ee 0x32e001891b0f7a 0x32c066c49d114d 0x15fc572891f0046) (w 0x346001891b0b9a 0x80c1e283790109 0xc73680df86de 0x158c2cd80d081c3)))))) (q (q (q (q (q (w 0x4a2068c0e10b9a 0x1f041458047017a 0x2240d2891b0b22 0x134c26585c31042) (w 0x3461d8800301a2 0x32e0708dfd0195 0x69406580cd123d 0x132c2bc88210112)) (q (w 0x3442e585c909a6 0x1c00188eb0762 0x33608381588197 0x31d2068c59d0195) (w 0x3863de86ef08ee 0x1b140fb840b0b4d 0x145412782f70d82 0xcf420083a7000a))) (q (q (w 0x1fd423885c901c2 0x2f1c2e584cb0f7a 0x38637286ef0762 0xf14071c35903dd) (w 0x3fc0ac82d500f2 0xb440d280890252 0x35c04c809d021f 0x203404481a505a2)) (q (w 0x59403981aa8133 0x22422e809d0252 0x2640d3849d103e 0x134c07085cb0992) (w 0xc06884790b96 0x26606586ef000e 0x23a2068c8e501e9 0x2640688897093a)))) (q (q (q (w 0x23aa04cc0070196 0x22b4472800301ea 0x127407a88948197 0x236c46b88a911b2) (w 0x14204cc0990006 0x146001891f070a 0x1db208ec0990b3a 0x224168813d8362)) (q (w 0x134c4028829107a 0x172c53180e10992 0x144377811d08f2 0x14604c8003000e) (w 0x20c2070c00318b1 0x47600188eb0c06 0xb4408e813d112d 0x132426988150112))) (q (q (w 0x14447480e10b96 0xc04c80c30132 0xc3c173811a80a3 0x14204cc7050822) (w 0x3fc06640c38332 0x2aa4167810e819b 0xc0cb8099101a 0x30c0c68587031a)) (q (w 0x77406d409980a2 0x38600183d08187 0x43e02880990b3a 0x2fc2c08f811051) (w 0x249c17389a48237 0x3ac01c85190232 0x1c14044812901ae 0x6345298049059a))))) (q (q (q (q (w 0x46c37285c50992 0x3840cc810f031a 0x2642a380510132 0x1c04022405180a2) (w 0xc1598b8f0113 0x4a410080cc8133 0x3d2066c7050902 0x1c29580d7814a)) (q (w 0x43e028809901c3 0x1c14258804505d9 0x116c24e85ee808b 0x1140d380cd00fa) (w 0x8aa03ec0510c52 0x43c03e40cd8776 0x944044817680fb 0xc18040899e1e))) (q (q (w 0x1140de84c70bde 0x116028807d0112 0x30203ec8ad01a1 0x32c44b81bd019a) (w 0x238c2f08203069a 0x1144668b910c62 0x3d2022c0510c52 0x2260528051800e)) (q (w 0x30616b83390d75 0x1092065c0f51051 0x29402a8199091a 0x52c0c140558a56) (w 0x1140038055114e 0xec1df40558006 0x5bc369803d0eca 0x19ac0b7403b8e4e)))) (q (q (q (w 0x29341a6803d0646 0x19bc2f0863d026e 0x3460e5859e819b 0x29400380f500a9) (w 0x149409b410f8a56 0x33632b8669019a 0x46e4068f81103d 0x7141df89851329)) (q (w 0x9340f5411d8386 0xcd41a28453077e 0x4760a5811d05ea 0x215c09ec1c50689) (w 0x8c08e83cd14aa 0x15e40a58ae50f46 0x1af4062411d8afe 0x31653a86810806))) (q (q (w 0x265208ec6690239 0x2d7a0a1cac30ed2 0x46c08e88a5139a 0x172c011818d00ea) (w 0x69c08d402395ca 0x7d410f411d901a 0x10fc111414580d6 0x514002884714aa)) (q (w 0x50c12681c50046 0x18e42ce8bd71b62 0x1c572857f0af2 0x1c14377852b014a) (w 0x11402a80c5021e 0x7140a240238dca 0x5563e081430516 0x1404384817313b9)))))))) (q (q (q (q (q (q (q (w 0x17142e484cf02aa 0x314011859d17ae 0x14ac0528045000e 0xbea011c0550dde) (w 0x2fa209ec2f9027a 0x1de410f8221038a 0x14035844300b2 0x1b04385813d0a2a)) (q (w 0x1e4c3fa859d03ee 0x29457287bd0f46 0x15fc2bc814b0a56 0x334063889e80b3) (w 0x7c07f816e827b 0xd341ad82cf013a 0x244c2f0863d0ec2 0x22ea00fc13d114a))) (q (q (w 0xf4c51681d304aa 0x65c08d414b8af2 0x6340a58075003e 0x1642cc84cb0b96) (w 0x29402280070dca 0x43c02a86ef0a56 0x167402a401f8046 0x5c414e86a880ab)) (q (w 0x18f43b0834d0cda 0x229448982d30bc2 0x63408e8075027a 0x17142e484c909a6) (w 0x8c00f80d100aa 0x236a00fc045021e 0x2252011c00300a2 0x29400f802306fa)))) (q (q (q (w 0x1c145af401f8a56 0x35c41483f11cd6 0x1bbc0a588370cd2 0xc05080bf0b02) (w 0x29402280070dca 0x247a02ac01f0a56 0x38402cc83f09b6 0x1d60228003003e)) (q (w 0xf340e18335081d 0x3e045408828817f 0x3462ce85c9031a 0x1d40688a811079) (w 0x11400f805900aa 0x2fc46c40558006 0x1474283820b11a6 0x20bc12c86db0952))) (q (q (w 0x7e022801f00aa 0x39fa02ac6d70e4d 0x95c4ca4059834a 0x2b605688fc80eb) (w 0x5a015c1e30055 0x1bda05fc4e309de 0x6cc20e40d19552 0x16b42d8830681af)) (q (w 0x2d844118016821f 0xa74226411b8aa2 0x9b4137805d01a6 0x6dc16383b700e6) (w 0x107c228407389f2 0x476081808481a7 0x1aea061c36d0185 0x17fa09ec2d7134a))))) (q (q (q (q (w 0x56436c8c5b03c6 0x16c46ba8d6b1cc6 0x91a0a5c5530e0a 0x19241f28535010e) (w 0x159c36c878682ab 0x107c380855512da 0x4b407f808482bf 0x144418d41638262)) (q (w 0x10641e441658872 0x36820b8c55509ba 0x97c11041738aa6 0x43c50c418183e6) (w 0x60e0a68544821f 0x80c18882690901 0x2ea0c2c70306de 0xd6401540bb8206))) (q (q (w 0x4bc24580ba8057 0xa3c2608a7c8207 0x29ac02e80b48313 0x59c1b58261013a) (w 0xb4c039405d82de 0x8f418d852280e7 0xf7205ac10b0ab2 0x24320b3c4930712)) (q (w 0xd842e4418b80ce 0x6de02381588357 0x23aa0e4c18b11b1 0x25441941cd803e) (w 0x268449641d1907a 0x3e0c44c41d3880e 0x5d60ba832683b7 0xc320eec31911d1)))) (q (q (q (w 0x76c47b41e383f6 0x102c0fa861483b7 0x76c5ec81dc83cf 0x14ac409833083d3) (w 0x23f402288f083ef 0x241400f88f883f3 0x23c2106c00111d6 0x23da107c9150006)) (q (w 0x23a210bc91f0006 0xc44c421b803e 0xc4824221914e 0x27c02e422791da) (w 0x2f8204fc01700bb 0x4da116c33705b2 0x18f432b86690086 0xd443a040438bc2))) (q (q (w 0x2c64309867f0d86 0x2b441c4137880e 0xcec17c40ad9226 0x23b2118c6e505b2) (w 0x77446f41db83b6 0xc7c18904847b 0x226211fc21703b6 0x97444b424384ba)) (q (w 0x93600f88cc848f 0x2332127c16b0149 0x23ca128c8cf0022 0x406a416b82d6) (w 0x32404a81dc81ab 0x10a2064c3d503b6 0x1bc434181f306fe 0x8fc11041dd8c66)))))) (q (q (q (q (q (w 0x85610a88ce847f 0x1a0c0f9854b0e59 0x233c00188da83e7 0x20fc001883284ab) (w 0x97e00088ea84b3 0x98646883551129 0x18cc31b81ff113d 0x23dc04981da83ff)) (q (w 0x9a606f809388da 0x20741bd845f0159 0x2b6107855301ae 0x2b444f8f831225) (w 0x23f2056c09304d2 0x2b604980ad01be 0x4a4114810703dd 0xb9c1c880850572))) (q (q (w 0xc2c1888aa905ca 0x4b408e813081bf 0x6c42cb82a6823b 0xe4c05341ef834e) (w 0x19640ab8280841f 0x7540cc83ad1c66 0x101c12780070b2e 0x1e043c881d284d3)) (q (w 0xab41b886c31f32 0x230c1e081d708f6 0x47440f81a9107a 0x9a4236855901ae) (w 0x229448f88d9080e 0xcac2f782c5049e 0x4ba0e9c095030a 0x156c08141d78176)))) (q (q (q (w 0x247c37f835f011e 0x74e04a81d30207 0x4dc06d835911a5 0x1f6421681f104ce) (w 0x124c04281bd1c0a 0x7ec37f83890652 0x17bc162891f1c0a 0x74c04a81850656)) (q (w 0x24f2081c0950206 0x25444f383690bc6 0xdc43ce87250136 0xbac419833f1b92) (w 0x1c4444c86ff1946 0x23e447b81850137 0x83c08180930206 0x2040eb41038206))) (q (q (w 0x40a040c55b011e 0x4de0c282c501b2 0x18c1e4817f069d 0x16542e584c906be) (w 0xcac1c382c50206 0x6340c58067030a 0x4dc46c855b023a 0x20f2031c095114a)) (q (w 0x11b415d817f9bbe 0x229409b88d900c6 0x2362031c0950206 0x4cc23685d70102) (w 0x254162838700c6 0x142031c103030a 0x18c081808191e6 0x205a099c0630126))))) (q (q (q (q (w 0x4de7108db1018e 0x233c099889903b6 0x18c47b81030e56 0x10dc09982428317) (w 0x1cac03188f70316 0x4447540638206 0x40e0c280630052 0x40a099c6310bad)) (q (w 0xb74131816b00a2 0x364466418b80c6 0x440c282c50206 0x74e03182dd04c6) (w 0x74c15d8ddf0681 0xb74131818b07aa 0x9720c5c10300c6 0xb14008823d0266))) (q (q (w 0x40c0c5839305ba 0x40e0c280630052 0xa4081808111f1 0x40c049818500c6) (w 0x31c6d880568317 0xa471082630486 0x62c0ed82dd030a 0x137a014c0630206)) (q (w 0x5c423287590936 0x154c04784f306be 0x2b6c19685d880af 0x6f41dc40638a66) (w 0x32a081c903036a 0x298c44b40cb800e 0x2942ce80cb0c06 0x634382804b0a56)))) (q (q (q (w 0xa42aa808f0262 0x8944cf83c68317 0x23c09780ff020e 0x2a408d41d38aaa) (w 0x1c1441a8829107a 0x15540478131031a 0x2a601481d30316 0x226c41180571135)) (q (w 0xc0c280a91bbe 0x74c0c587050aaa 0x17dc03c40578052 0xe441fc81b9056e) (w 0xb9448485210216 0x80455f812f0902 0x286468a8433024e 0x142408e8677005a))) (q (q (w 0x6142e080450a9e 0xb601487050006 0x8a42408aa901c5 0xa8403cc2010822) (w 0x4bc504810712e6 0x63409389d70352 0x1c140c2800302c6 0x2a602b802d0052)) (q (w 0x804240835901bd 0x1c14001812912e6 0x4c03c40df8052 0x1e601487050006) (w 0x3a418781fb0721 0x1c14173851106f2 0x8a406788fa81c7 0xd64027402b8056))))))) (q (q (q (q (q (q (w 0x380417980aa809f 0x13c47d85dd02da 0x200c010802b03e2 0xe84150807901c6) (w 0x37c0c681231412 0x14ac4b180ad014a 0x226c1bd854f11be 0x2a402b802d0aa6)) (q (w 0x38a010c0290006 0xa40018085024a 0x226a010c0a90042 0x13840dd402b981a) (w 0xe8419a88c31386 0xdec6ef8805032a 0xa406b87051046 0x34435187288153))) (q (q (w 0x80420880790902 0x1e601487050006 0x2ae1298df3109d 0x33e1ac814b01f5) (w 0x227428e85850039 0x46401f80cf1462 0x19dc44b80ab0882 0x1c37288a500f2)) (q (w 0x2b40c280031cda 0x20a438288230a56 0x4bc075802d04c2 0x8ec042401d8052) (w 0x1e60148705030a 0xac03c80a90039 0x154c02b802d0042 0xb401480210056)))) (q (q (q (w 0x63417e401d80ae 0x1c143728131025e 0x6a40b140218052 0xb4113855300af) (w 0x1e6014852b03a6 0x214475854f0041 0xc16b82e71a9e 0x35a010c33f0052)) (q (w 0x66c11388210aa6 0xc3c1b883a11b92 0x1e412c833f0042 0xc295801d0442) (w 0x234200ec0290e0a 0x2b4318896300ae 0xa429581d3005a 0x30c2434021803a))) (q (q (w 0xb4427b8a9f009e 0x180c24b83e502e2 0x2940c280cb0372 0x120409880210a56) (w 0xa4382802d011e 0x84015801d0c52 0x27b424d86a4809f 0x12044df846503f6)) (q (w 0x614047811b09e6 0xa438286290006 0xbb46ef817680af 0x740c2804f00ae) (w 0xb40bc404f8042 0x154c2a7855503f2 0x74014852b030a 0x241407584be805b))))) (q (q (q (q (w 0x15c19f812f11d6 0x26412c808f0096 0x84016804f0442 0x1c14001852b003a) (w 0x1f5c3ec401d8052 0xd7c1e280db03f6 0x860478705037a 0x740c280290006)) (q (w 0x1142068676805b 0x740148185005a 0xeac1808102805b 0xc01083fd0262) (w 0x12e00e8029030a 0x348c04284410769 0xc01680210096 0x8600e8029030a))) (q (q (w 0x7401480030709 0xb62f186de803b 0x1554022801d1205 0xa4010854f0aa6) (w 0xfac2ef899e803b 0x2ec50c85bd0aea 0x35ac68a8003168a 0x42c21140218a12)) (q (w 0x8638280208053 0x20a40758e3300e9 0x158401485230092 0x7400385bd17ae) (w 0x7cc062858b0dde 0x14ac0528003113e 0x14246b5801d0dde 0x225450c858b0e0a)))) (q (q (q (w 0x148a010c0e10042 0x8437680298176 0x1417d40218a12 0x8740f881f50182) (w 0x227c0a182ab038a 0x38cc2668ae502be 0x65c5e385cb0b92 0x14ac0528003000e)) (q (w 0x1b943778bd70b3a 0x297403d4005803a 0x3fc2b384fd044a 0x5340c1808d01d6) (w 0x20a4002880d00b2 0x1c14001859d18a6 0x8407088970dca 0x7c07a8896800b))) (q (q (w 0x1c0108005008b 0xfda002c52b014a 0x14fc40c808d034a 0x226c00e837b0056) (w 0xa8c08a4005800a 0x32bc47e4021803a 0xae20284450cae 0x3c12025c5091b01)) (q (w 0x66400385cb1c66 0x1ef424285d0809f 0x162c2cd85411b72 0xcf43d28bbd009e) (w 0xe941d3837706e6 0x23ac02c8821055e 0x74003804b039a 0x14ac0cc80a50e0a)))))) (q (q (q (q (q (w 0x792025c003120a 0xcfc4d588eb0142 0x2414295804b04b2 0x12dc0a0404b8006) (w 0x1fc4be85671212 0x3fc08381cd133e 0x241438280bd0216 0x1a52027c04b0006)) (q (w 0x1c37280bb008e 0x3ac29580a5003a 0x2841054057867e 0x96419f805711d6) (w 0x66402580eb009e 0x88400189050a56 0x112002c52b000a 0x155410680a5000e))) (q (q (w 0x116002852b0a9e 0x20640d286690075 0x240c44d837b0a7e 0x7446f8a2d11f6) (w 0xf3c11c403b866a 0xbe442b878f0d76 0x8b4704803b0042 0x7405280070dca)) (q (w 0x226c1bd88df12c6 0x153c2aa820d008a 0x23ea01dc52b000a 0x87c47e8097019a) (w 0xbcc481806b028a 0x1c14b8b730ea2 0x14fc40c81a5014a 0x74295820d06f6)))) (q (q (q (w 0x12e46f80f901e2 0x105c077800f0a2d 0x16ac2d182390d7e 0xa0c3dd87330e5e) (w 0x284403584550ea6 0xe6c179821d0446 0x1c372833d066e 0xdec00e86ef014a)) (q (w 0x1a12007c0f901e2 0x5d461a404f80d6 0x15e1bd82d90e16 0x111434083cf09b1) (w 0x1ac20581e7009e 0x1e2c12084610f96 0x23ec06688fd00ae 0xe7c154811f1206))) (q (q (w 0x3e4025800f0042 0x14fc40c81a50076 0x29400386e506f6 0x742aa820d0dde) (w 0x237c29589631136 0x3e002854f008a 0x23ec4ca806b0055 0xf3c3e281c30afa)) (q (w 0xb647048f571206 0x8417a820b0d8a 0xcfc6a780f706c6 0x7437780070dca) (w 0x1c5410383908057 0x1543938311061e 0x23ec48186690077 0x3ac4b9801d145a))))) (q (q (q (q (w 0x12e44d802b106a 0x1c37280211265 0x12a027c01d1c12 0x25cc023804f066a) (w 0xac41a800f01d6 0x11444d896311be 0x142a78555041a 0xc2958705014a)) (q (w 0x11f421a8016800b 0x1d5a007c1a90aa6 0x6c1228249093e 0x640b98e75138a) (w 0x5bc0b4800f0122 0xffc02d402b9ad2 0x162c0be817b1b9a 0x2dcc1cf89910426))) (q (q (w 0x554016404586f6 0x12016c01d0e3a 0x3c40f40479ef2 0x208c00e837b0a7e) (w 0xac19a85530e0a 0x1c14411801d066a 0xae0d485530256 0x294027804505e9)) (q (w 0x1b9417c86c10a56 0x67404f4045803a 0x1ecc40f80bf02ca 0x6a42a987051046) (w 0x7400280470056 0x47c665881a8097 0x7f400e86e5102a 0xdec3d985bb073e)))) (q (q (q (w 0x845ec81a90aa6 0x12c00e80470056 0x18c10b4021800a 0x1429581a90aa6) (w 0x154c1fb40218042 0xae08380050352 0x1ecc00e40218042 0x12e010817e808f)) (q (w 0x7ac30d86191435 0x5c1228315106e 0x33540a3832f0b1e 0x14442ef83ff0b62) (w 0x5645578e6305ce 0x1a40418077105e 0x2f640958e7f1062 0x154c3828823003a))) (q (q (w 0x1564e1811a809f 0x19840878cab0e4d 0x1b7a009c0130ca6 0xb9c28885b11a62) (w 0x15e3828aaf1cc6 0xa3c0c484c51b99 0x15c08c803914fa 0x2ec4188a2d106e)) (q (w 0x16ec02a882f0026 0x154c3828823017e 0x11a4402804f01d6 0x746ef837b0a7e) (w 0x20dc0f58a1a8027 0x186c51680171552 0x20c42d8830f1596 0xa4c173851106f2))))))))) (q (q (q (q (q (q (q (w 0x20bc05d8aaf1cc6 0xcc045807702b2 0x1c144118003003a 0x11201cc0eb0aa6) (w 0x4c19a839f0432 0x201402780eb0072 0x377c1bd853f08d2 0x14010804b003a)) (q (w 0xe61c1801c8027 0x177c02b8715028d 0x6cc0fe404582b2 0x96419f80471042) (w 0x154c001852b0026 0xc52009c021000a 0x5a436e8149065e 0x64030805f0a8a))) (q (q (w 0x275c09587051046 0xb2010c5530b82 0x1444074811b0826 0x740ac809105ce) (w 0x4ac38288230006 0xc449a402d8aa6 0x4c4524015802a 0x3c7bc80908063)) (q (w 0x4ac00a801d0042 0x275c2a987051046 0x3e00980050b82 0x1b645d486011139) (w 0x1514060803d093e 0x17c49a801b0b16 0x5cc0598e7500c2 0x2f6400188a70032)))) (q (q (q (w 0x3c1b381eb066a 0x4ac0188015003a 0x275c2a987051046 0x3e00980050b82) (w 0x5c56981ad0121 0x3c0ac8aaf1526 0x208c00e812b002a 0x4c2e089d70e0a)) (q (w 0x3e01580050aa6 0x13f455c8ccb1149 0x225c2ab854501ee 0x20a422580b300c2) (w 0x4ac3828013001e 0x46a00ac0050aa6 0x142a9870515a6 0x229401b81508033))) (q (q (w 0x28b444e80450026 0x4ac00a8019112a 0x154c3828823003a 0x1445281e901ee) (w 0x4c00788290a56 0x25f418b8b44802b 0x13b409c402189e6 0x227433a8043131a)) (q (w 0x3dc001801d145a 0x208c00d800f1052 0x140b985530e0a 0x82015c013114a) (w 0x6c015889500fe 0x154c382882302e6 0x140d98013114a 0x544449889c8037))))) (q (q (q (q (w 0x7743a787e50cce 0xf9c013841f113e 0x7412b82310aa6 0x1c1408d8485114a) (w 0xc453800f1052 0x8600280131142 0x4ba013c29f02a1 0xa4a015c0050aa6)) (q (w 0x7404381590826 0x19ec66a40318e0a 0x316c44e80430cd2 0x22540488a2d006a) (w 0x6cc00d802b0062 0x740f480f7002a 0x1c1400285530a56 0x4c0078829114a))) (q (q (w 0x22745ba889e802b 0x198408786ed079a 0x142a9801d0ca6 0x6e00a8013001e) (w 0x398c2d880430861 0x22740028553155e 0x225c44a801d145a 0x54075801b0176)) (q (w 0xa4a015c013114a 0x7401081190582 0x2ec075800f0e0a 0x19ea010c0150036) (w 0xfc0138d6b0cd2 0x28b40ac889d0082 0x7401088950056 0x142a987051046)))) (q (q (q (w 0x2ec44b80eb114a 0x1600980150036 0x48400c802b0231 0x6c05d80050066) (w 0x73a002c00f002a 0x74030807f00be 0x245448880f4801f 0x159c380801391fa)) (q (w 0x10842a08463096e 0x18cc3148003000e 0x159a00ac00f003a 0x231c380842b038e) (w 0xc00e801515f6 0x4e0038012802b 0xc04381590826 0x56200cc01d0c66))) (q (q (w 0xb0200dc0870826 0x4a00dc01b01a6 0x159a009c01d0c66 0x107c4038463096e) (w 0xc00a80190026 0x3c6c240138c52 0x554550400f8c52 0xc08d800f0036)) (q (w 0x4c382801d0c52 0x174016400f8e0a 0x20bc0d480a30cd6 0x10c00b84ed1bbe) (w 0x1c1401188d11046 0x14ac31d8255014a 0x231c2f0834d038e 0x740078afb0c52)))))) (q (q (q (q (q (w 0x3d412a400f800a 0x294007855512c6 0x1431d852b000e 0xc0af400f803a) (w 0x22540ff8633113e 0x3c00e80050c76 0x240c6418274800b 0xfac018825a801f)) (q (w 0x142aa8509087a 0x63c12e800e8027 0x155409a83fb086e 0x3e0018013000a) (w 0x3c21b83550009 0x3e0c25a88fa801f 0x142421e80288027 0x31c40a40158a9e))) (q (q (w 0x7c10d859d1b62 0xc00a81cd049a 0x2bf2001c00f000a 0x1b94541813d1da6) (w 0xf3c58a40198dde 0x1e3c00c823909a2 0x23ec03788fd0302 0x206412b82310026)) (q (w 0x31c0a982a51766 0x1c1400280071f02 0x234400e852b014a 0x240c00a823d001e) (w 0x141c98003047e 0x1cc04840038a56 0x154c57181310e6a 0x3c00e8003036a)))) (q (q (q (w 0x12d446c4003800a 0xc31d8afb118e 0xe00e8005001e 0xb6c1eb823501f9) (w 0x2ea445d82f50d8e 0x24a002c01d0396 0x204236400f8006 0x226409b82428027)) (q (w 0x11b447b872b0112 0x272404d40158006 0x67c19f83a106e2 0x29c0b082eb1066) (w 0x237447b801511f2 0x11b200ac00308da 0x109a00cc00300a2 0x1704007401b80ce))) (q (q (w 0x35200ac015003f 0xf0a010c46d0102 0x23cc003865b01ea 0x144c1ae846d01aa) (w 0x319400188f7002a 0x144c47b80d508da 0x5600f8003002a 0x245c00fc051123d)) (q (w 0x5404a800308da 0xffc3d382c48047 0x1124282865916c6 0x343c2cb84cf0996) (w 0x34001800703aa 0x17940e48023002a 0x11b400a8095122e 0x1eac01240238006))))) (q (q (q (q (w 0x9fc026878b08aa 0x288c111833d066e 0xabc0d08f0d08ae 0x543728917001a) (w 0x27f2012c01d0396 0x9e0d2810b0ab6 0x7e001801f08d9 0x1a4416282090c4d)) (q (w 0x5c5b183ff1c62 0x141432c83f9013a 0x44c0b781690ac2 0x165c0cc8bdb0356) (w 0x42c64f800703aa 0xcd400f86ff034a 0x3401388d9000a 0x8c4868025103e))) (q (q (w 0x245c00181d108da 0x1600a80950de6 0xb1200fc1a91c59 0x110c48684071312) (w 0x115c03781c30396 0x14dc738801f11b2 0xe4c00e8003103e 0x6a400a80950216)) (q (w 0x1405a8773079a 0x5a002c00303a2 0x5e0c3860907e6 0x37200fc1ef0b0d) (w 0x42c45288d9034e 0x2292011c015012a 0x2540118015003e 0x229200fc015000a)))) (q (q (q (w 0x11b2011c015012a 0x56200fc003003e 0xf2c0988df5010e 0x7c0e840258ab6) (w 0xfa4452401f8006 0x5404a8005003e 0x1400181d0800b 0x1b1416c8b7c800b)) (q (w 0x72c0178ba908ce 0x67c58081c90546 0x340038191067e 0x25400e86e50de6) (w 0x224a00fc015000a 0xbc1a1815b17de 0x172c719857b099a 0x6c440f85970b92))) (q (q (w 0x72446c8025031a 0x1bcc0068007114a 0x1404a801d0dca 0xc236801f002a) (w 0x2ea41f08288803f 0x3cc07682d90ea6 0x1f0413c89950f56 0x2bc0ab82a308e2)) (q (w 0x67c48b8b010b06 0x340038191067e 0x1404a801d0dca 0x7c00a800308da) (w 0x165c00a40238046 0x301a012c00308da 0x1bcc003819300da 0x4cc013c015003a))))))) (q (q (q (q (q (q (w 0xa4029891e8053 0x25401286c9103e 0x7c00a846d000a 0x7e001816b0046) (w 0x13e400b8ddf03ed 0x25401c881f0366 0x5400f8559000a 0x3ac1b889c6800b)) (q (w 0x5e372812d0906 0x2b8c00b8167123d 0x6d41e58015012a 0x162c19a801f0ab2) (w 0x22940da828715d2 0x5400f8095000a 0x400c88ea800b 0x54006800511ca))) (q (q (w 0x8546ef84a4802f 0x170400088eb0006 0x6600a800d000a 0x6405b80d906a5) (w 0x23a400088eb0006 0x170400a800d000a 0x9c1ae4017802e 0x2394123865b0bae)) (q (w 0x165400188e90786 0x44758017047a 0x1600a800d000a 0x18ec001801b0429) (w 0x144c00e80050c6e 0x1431b863b0392 0x18ec1284015803a 0xc00a801d000a)))) (q (q (q (w 0x9740108262802f 0x742e080050c76 0x6600180150002 0x7ac2448267129d) (w 0x124432b878707da 0xe5c31b8011128a 0x1784381801505ba 0x18cc00182c5002e)) (q (w 0x3a00bc005003a 0xc16e80170032 0x109c16e400f802a 0x1431b8015001e) (w 0x185c001c01d0006 0x1c404a800a800b 0x1c2002c003000a 0xc005400f8006))) (q (q (w 0x56001815c8017 0x8ac11783a3094d 0x57411040178402 0x6dc0a740198006) (w 0xc075810d0202 0x7600183048037 0x40200fc0030611 0xc08240218006)) (q (w 0x96001810c8047 0xb7a013c003022d 0xc2b440298006 0xb600185728057) (w 0x1022017c0030aed 0xc20a40318006 0xd600183f48067 0xd5a01bc003057d))))) (q (q (q (q (w 0xc24a40398006 0xfe0018606807b 0x197a020c0030c5d 0xc35940438006) (w 0x11e00186ce808b 0x1c62025c00304c9 0xc2b5404d8006 0x1460018530809f)) (q (w 0x39a029c0030221 0xc11b40558006 0x16600182ca80af 0x6fa004c0030011) (w 0xc084405b8006 0x17e001864680bb 0x77a030c0030381 0xc03240638006))) (q (q (w 0x19e00181d880cb 0x782034c0030ca9 0xc058406b8006 0x1be001844e80db) (w 0x111a038c0030eb9 0xc16140738006 0x1de001838080eb 0xc4a03cc0030171)) (q (w 0xa4412540038006 0x249411984b3005a 0x1400a8896805b 0x1fe00088f880f7) (w 0x18402d8359002d 0x56202dc06f00da 0x1ae030804300d6 0x5c035406f80ee)))) (q (q (q (w 0x1b4030800d0c52 0x5e02d806f0016 0x14ac05280f511bd 0x1403c88eb115a) (w 0x16942ab803880b7 0x10c03a855300d2 0xe649287050052 0x14474839300b6)) (q (w 0x81464d81b880b7 0x1d42aa81590b4a 0x1c140148043008e 0xec0ac40478c92) (w 0xcd402180750cd2 0x1cac382839316e6 0x6a01dc00f00ca 0x14412a85cd0996))) (q (q (w 0xe4c02280470b02 0x89c052870500ca 0x1400086e30a56 0x14ac01d821700b6) (w 0x3c1c980388037 0x3d412f401b8036 0x1c002801111ca 0x1e00d846d0016)) (q (w 0x16a401686991199 0x4422c825f06f6 0x2c02a800505ba 0x1ec003c0070036) (w 0x12c0248a628037 0x226c028859d00ba 0x6e00d8007002a 0x1c00a80391149)))))) (q (q (q (q (q (w 0x2e00587050036 0x5444f86330785 0x5c02a80050a56 0x1c00c4005800e) (w 0x16002800b000a 0x1e01380630039 0x1c0ac802300a1 0x2e382802900ee)) (q (w 0x7c19780670495 0x1cc0ac8021007e 0x201c09f8056802f 0x6638280690aaa) (w 0x940158aa903d9 0xc03480510062 0x3a00dc0050e0a 0xc03b80170062))) (q (q (w 0x56200ec70500d2 0xb3c00480e50346 0x1a4001805d034a 0x6c00740098e0a) (w 0x226200dc72b003a 0x4e00a801b0026 0x4c00dc095001d 0x7403e8896803b)) (q (w 0x4600a80130022 0x7600284271219 0x46008846f0025 0x4e38280690099) (w 0x7e002890d11de 0x7600f852b0039 0x24a00fcacd02b1 0x442e0800f0026)))) (q (q (q (w 0x1a458d80168027 0x5403b87050006 0x1c8c09d802a802f 0xb7438386bd066a) (w 0x19400d8a9716e6 0x4c00e86e10a56 0x540d7800e8043 0x8e00980210a56)) (q (w 0x14ac00d818506a5 0x74011862b0022 0x324007401b8026 0x82011c52b0b82) (w 0x6e00d801d0c6e 0x6c00980230021 0xbc21d88f88023 0x44014800b00a6))) (q (q (w 0x400b807e8017 0x2e00883930016 0x4e0ac803714e5 0x14c02c821100a1) (w 0x3200bc0110a26 0x5c12f80010d9a 0x1430283930016 0xe3c0f1400b8022)) (q (w 0x4a00dc6ff0052 0xc42009c6ff0176 0x1c01e80130402 0x1e00d86ff0052) (w 0x4448a80170001 0x4c1018f508027 0xe4c00580110052 0x2c00a88a68017))))) (q (q (q (w 0x13c003400b8022 0x2c12f83030bc6 0x2003c011000a 0x1e00580070a26) (w 0x2e00887e100b1 0x2c0388033001d 0x144c005c01104be 0x32ec022891e8027)) (q (w 0x2c00880190b16 0xc401a4017800e 0x1a400480a1001e 0x2e243bc88210e0a) (w 0x229c113801711b6 0x243c31b800d00fe 0x1c00880130016 0x10400f4009800a))) (q (q (w 0x35cc41081b300be 0x1c14001805706e2 0x1fc453855300ca 0x244878637001a) (w 0x2c00980070022 0x540098001000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h110 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3871,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z970 91),Z1770,(R Z2592 u122 122)⟩,⟨⟨Z177,Z4039,Z177,Z177⟩,(R u21 Z1141 21),(R u101 Z1898 101),Z2823⟩,⟨⟨(R u76 Z488 76),Z4136,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1336 u92 92) u122 122),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R u15 Z736 15),(R Z1575 u27 27),Z2342,Z3501⟩⟩,⟨⟨⟨Z35,Z3917,Z35,Z35⟩,(R (R Z1014 u28 28) u148 148),Z1800,Z2643⟩,⟨⟨Z290,Z4073,Z290,Z290⟩,Z1182,(R Z1957 u110 110),(R u120 Z2889 120)⟩,⟨(R u76 Z602 76),(R u21 Z1462 21),(R (R Z2164 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1839 u44 44) u164 164),Z2677⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,Z1219,(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨Z654,Z1514,(R Z2218 u75 75),(R Z3261 u128 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),Z2435,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z1868,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z429 u137 137),Z4116,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1268 121),(R u120 Z2045 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z697 u142 142),Z1543,Z2276,Z3385⟩,⟨Z924,Z1737,(R u121 Z2516 121),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z980 91),Z1774,Z2606⟩,⟨⟨(R u76 Z184 76),Z4043,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1154 u151 151),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨(R u76 Z497 76),Z4142,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R (R u15 Z746 15) u143 143),(R u91 Z1586 91),(R Z2354 u62 62),Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1036 u92 92),Z1810,Z2647⟩,⟨⟨(R u15 Z305 15),Z4079,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1193,(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u85 Z1475 85),(R (R Z2169 u110 110) u122 122),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u76 Z816 76),Z1634,(R u15 Z2401 15),Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1066 85),Z1845,(R u120 Z2685 120)⟩,⟨⟨(R Z378 u136 136),Z4101,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u120 Z1223 120),Z2011,(R (R u57 Z2929 57) u185 185)⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R Z2222 u75 75),Z3319⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R u120 Z2790 120)⟩,⟨⟨(R Z455 u75 75),(R Z4122 u62 62),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1280 121),(R u120 Z2049 120),(R u57 Z2955 57)⟩,⟨(R Z720 u110 110),Z1547,(R u37 Z2285 37),Z3415⟩,⟨Z929,Z1752,Z2551,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1785,(R Z2616 u179 179)⟩,⟨⟨Z190,Z4065,Z190,Z190⟩,(R u85 Z1159 85),(R u37 Z1912 37),(R u120 Z2840 120)⟩,⟨⟨(R u76 Z501 76),Z4148,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R u15 Z780 15),(R Z1603 u79 79),(R u15 Z2386 15),Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3950,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),Z1814,(R u60 Z2655 60)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4083,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1205 u56 56),(R u37 Z1971 37),(R u57 Z2916 57)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),(R u85 Z1488 85),(R (R Z2192 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u76 Z820 76),(R Z1653 u92 92),Z2413,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1078 21),Z1852,(R Z2697 u124 124)⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,(R u120 Z1227 120),Z2024,(R u121 Z2938 121)⟩,⟨Z681,Z1533,Z2254,Z3325⟩,⟨Z903,Z1724,(R Z2483 u110 110),Z3742⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4027,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1112 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,Z1296,(R u120 Z2053 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u15 Z725 15),Z1553,(R u101 Z2313 101),Z3447⟩,⟨Z936,Z1756,(R Z2565 u178 178),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1796,Z2630⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2850⟩,⟨⟨Z510,(R Z4159 u62 62),Z510,Z510⟩,(R u21 Z1452 21),(R (R Z2140 u44 44) u170 170),(R u121 Z3144 121)⟩,⟨(R u15 Z787 15),Z1614,Z2390,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),Z1819,Z2663⟩,⟨⟨Z359,Z4087,Z359,Z359⟩,(R u120 Z1215 120),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨(R u15 Z622 15),Z1503,Z2197,Z3257⟩,⟨(R Z827 u79 79),(R (R Z1658 u92 92) u128 128),Z2425,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z1859,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z406,(R Z4112 u62 62),Z406,Z406⟩,(R u57 Z1242 57),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨Z689,Z1539,(R u76 Z2262 76),Z3352⟩,⟨Z920,Z1729,(R (R Z2487 u110 110) u128 128),Z3747⟩⟩,⟨⟨⟨Z173,Z4035,Z173,Z173⟩,(R u21 Z1131 21),(R u101 Z1892 101),Z2798⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,(R (R Z1311 u28 28) u154 154),(R u120 Z2057 120),(R u57 Z3013 57)⟩,⟨(R u15 Z730 15),Z1562,Z2330,Z3495⟩,⟨(R Z962 u27 27),Z1761,Z2586,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3872,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z971 91),Z1771,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z178 76),Z4040,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R u76 Z489 76),(R Z4139 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1337 u92 92) u122 122),(R u57 Z2074 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u15 Z741 15),(R u91 Z1580 91),Z2344,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u148 148),Z1801,Z2644⟩,⟨⟨Z291,Z4074,Z291,Z291⟩,Z1187,Z1958,(R u120 Z2898 120)⟩,⟨(R u76 Z604 76),(R u21 Z1464 21),(R (R Z2166 u110 110) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z803 u12 12),(R (R Z1630 u64 64) u160 160),(R u15 Z2398 15),Z3604⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R (R Z1842 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨(R Z375 u136 136),Z4093,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1220,(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨Z663,Z1517,(R Z2219 u75 75),(R Z3262 u128 128)⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2437,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z1869,Z2753⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2046,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z705,Z1544,(R u37 Z2278 37),Z3388⟩,⟨Z925,Z1749,(R Z2537 u81 81),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3901,(R u1 Z10 1),(R u1 Z10 1)⟩,Z981,Z1775,Z2610⟩,⟨⟨(R u76 Z185 76),Z4044,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1156 85),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z498 76),Z4143,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R (R u15 Z748 15) u143 143),Z1588,Z2382,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u92 92),Z1811,(R u60 Z2649 60)⟩,⟨⟨(R u15 Z308 15),Z4080,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1194,(R u37 Z1962 37),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u76 (R Z613 u75 75) 76),(R u85 Z1478 85),Z2170,Z3211⟩,⟨Z817,Z1635,(R u15 Z2402 15),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3993,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1846,(R u120 Z2686 120)⟩,⟨⟨(R Z379 u136 136),Z4102,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1224 120),Z2016,(R u121 Z2935 121)⟩,⟨Z671,Z1529,Z2250,Z3321⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨Z151,Z4024,Z151,Z151⟩,(R u85 Z1109 85),(R u37 Z1876 37),(R u120 Z2791 120)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1288,Z2050,(R u57 Z2956 57)⟩,⟨(R Z721 u110 110),Z1548,(R u37 Z2287 37),Z3425⟩,⟨(R Z930 u81 81),Z1753,Z2557,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1787,(R Z2618 u179 179)⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,(R u85 Z1166 85),(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨⟨Z503,(R Z4152 u62 62),Z503,Z503⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2117,(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),Z1606,Z2387,Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),Z1815,(R u60 Z2656 60)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4084,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u57 Z2917 57)⟩,⟨(R (R u76 Z617 76) u92 92),Z1496,(R (R Z2193 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u76 Z821 76),(R (R Z1654 u92 92) u128 128),Z2414,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4001,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),Z1853,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,(R u120 Z1228 120),Z2029,(R u121 Z2939 121)⟩,⟨Z683,Z1536,(R u76 Z2256 76),Z3327⟩,⟨Z904,Z1726,(R (R Z2484 u110 110) u128 128),Z3743⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4028,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1128,(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,Z1305,(R u120 Z2054 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z727 15),(R u15 Z1556 15),(R u101 Z2316 101),Z3449⟩,⟨Z943,Z1757,(R Z2566 u178 178),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1010 u28 28) u148 148),Z1797,Z2636⟩,⟨⟨Z286,Z4070,Z286,Z286⟩,(R u85 Z1170 85),(R u101 Z1937 101),Z2851⟩,⟨⟨(R u15 Z525 15),Z4160,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1455 21),(R (R Z2141 u44 44) u170 170),(R u121 Z3150 121)⟩,⟨Z791,Z1620,(R u15 Z2391 15),Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1822,(R u60 Z2667 60)⟩,⟨⟨Z363,Z4088,Z363,Z363⟩,Z1216,(R u101 Z1988 101),(R u57 Z2922 57)⟩,⟨(R u15 Z634 15),Z1506,Z2201,(R Z3258 u128 128)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R Z2430 u79 79),Z3651⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4013 u62 62),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1085 21),Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4113,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),Z2042,(R u121 Z2943 121)⟩,⟨Z690,Z1540,(R u76 Z2264 76),Z3357⟩,⟨Z921,Z1732,Z2488,Z3749⟩⟩,⟨⟨⟨Z174,Z4036,Z174,Z174⟩,(R u21 Z1132 21),(R u101 Z1894 101),Z2799⟩,⟨⟨(R Z480 u12 12),Z4133,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1312 u28 28) u154 154),Z2059,(R u121 Z3036 121)⟩,⟨(R u15 Z731 15),(R u15 Z1563 15),Z2333,Z3496⟩,⟨(R u91 Z967 91),Z1762,(R Z2588 u122 122),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3896,(R u1 Z6 1),(R u1 Z6 1)⟩,Z972,Z1772,Z2594⟩,⟨⟨(R u76 Z181 76),Z4041,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1144 21),Z1905,Z2826⟩,⟨⟨Z495,Z4140,Z495,Z495⟩,(R (R Z1338 u92 92) u122 122),(R u57 Z2076 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u15 Z743 15),Z1583,Z2347,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,Z1808,Z2645⟩,⟨⟨(R Z296 u69 69),(R Z4077 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R u37 Z1959 37),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u76 Z606 76),(R u21 Z1467 21),(R Z2167 u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u76 Z814 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2399,Z3609⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,(R u85 Z1062 85),(R (R Z1843 u44 44) u164 164),(R u120 Z2680 120)⟩,⟨⟨(R Z376 u136 136),(R Z4099 u62 62),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1221 120),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1524 u62 62),(R Z2220 u75 75),Z3317⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z1870,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2047 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z714,Z1545,(R u37 Z2281 37),Z3390⟩,⟨Z927,Z1750,Z2541,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3903,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z982 91),Z1782,Z2613⟩,⟨⟨Z186,(R Z4048 u62 62),Z186,Z186⟩,(R u85 Z1157 85),(R u37 Z1910 37),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z499 76),(R Z4146 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R u91 Z1389 91) u92 92),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨Z777,(R u91 Z1592 91),Z2383,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,Z1812,Z2650⟩,⟨⟨(R u15 Z317 15),Z4081,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1196,(R u37 Z1969 37),(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R u85 Z1481 85),Z2188,(R (R Z3232 u64 64) u191 191)⟩,⟨Z818,Z1640,Z2409,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z1847,Z2689⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,Z1225,Z2020,(R u121 Z2936 121)⟩,⟨Z677,Z1530,Z2251,Z3322⟩,⟨Z899,Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3694⟩⟩,⟨⟨⟨Z157,Z4025,Z157,Z157⟩,(R u85 Z1110 85),(R u37 Z1879 37),(R u120 Z2792 120)⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,Z1293,(R u120 Z2051 120),Z2999⟩,⟨(R Z722 u110 110),Z1550,(R u37 Z2296 37),Z3445⟩,⟨(R Z932 u81 81),Z1754,(R Z2562 u178 178),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1788,(R Z2619 u179 179)⟩,⟨⟨Z261,Z4067,Z261,Z261⟩,(R u85 Z1167 85),(R u37 Z1914 37),(R u120 Z2842 120)⟩,⟨⟨Z504,Z4153,Z504,Z504⟩,(R u91 (R Z1393 u75 75) 91),Z2135,(R u121 Z3138 121)⟩,⟨(R u15 Z785 15),Z1608,Z2388,Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z1817,(R u60 Z2661 60)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4085,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨(R u15 Z619 15),Z1500,(R (R Z2194 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 Z822 76),(R (R Z1655 u92 92) u128 128),Z2416,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),Z1854,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,Z1229,(R Z2032 u56 56),(R u121 Z2940 121)⟩,⟨Z684,Z1537,(R u76 Z2258 76),Z3328⟩,⟨Z906,Z1727,(R (R Z2485 u110 110) u128 128),Z3745⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4032 u62 62),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1129,(R u101 Z1890 101),Z2796⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R (R Z1309 u28 28) u154 154),Z2055,(R u57 Z3010 57)⟩,⟨(R u15 Z728 15),Z1557,(R u101 Z2317 101),Z3471⟩,⟨Z946,Z1758,(R Z2567 u178 178),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1011 u28 28) u148 148),Z1798,Z2641⟩,⟨⟨Z287,Z4071,Z287,Z287⟩,(R u85 Z1171 85),(R u101 Z1938 101),Z2858⟩,⟨⟨(R u15 Z530 15),Z4161,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1456 21),(R (R Z2143 u44 44) u170 170),Z3155⟩,⟨Z792,(R (R Z1627 u28 28) u160 160),(R u15 Z2392 15),Z3599⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3959 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1053 21),Z1824,(R u120 Z2674 120)⟩,⟨⟨Z364,Z4089,Z364,Z364⟩,(R u120 Z1217 120),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨(R Z643 u5 5),Z1511,Z2207,(R Z3259 u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R Z2432 u79 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1102 u150 150),Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1256 u27 27),(R u120 Z2043 120),(R u121 Z2944 121)⟩,⟨(R Z692 u142 142),Z1541,(R u76 Z2267 76),Z3359⟩,⟨Z922,Z1734,(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4037,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u101 Z1895 101),Z2804⟩,⟨⟨(R Z481 u12 12),Z4134,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1314 u28 28) u154 154),Z2064,(R u121 Z3037 121)⟩,⟨(R u15 Z733 15),(R u15 Z1569 15),Z2336,Z3498⟩,⟨Z968,Z1763,(R Z2589 u122 122),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3898,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z979 91),Z1773,Z2600⟩,⟨⟨(R u76 Z182 76),Z4042,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1145 21),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z496 76),Z4141,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1339 u122 122),(R u57 Z2080 57),Z3105⟩,⟨(R (R u15 Z745 15) u143 143),(R u91 Z1584 91),(R Z2353 u62 62),Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3944,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1018,Z1809,Z2646⟩,⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R u37 Z1960 37),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u76 Z609 76),(R Z1470 u157 157),(R (R Z2168 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u76 Z815 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3613⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,(R u85 Z1064 85),(R (R Z1844 u44 44) u164 164),Z2683⟩,⟨⟨(R Z377 u136 136),(R Z4100 u62 62),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1222,(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1525 u62 62),(R Z2221 u75 75),Z3318⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),(R (R Z2457 u44 44) u176 176),Z3670⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4022,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1107 85),(R u37 Z1873 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2048,(R u57 Z2954 57)⟩,⟨(R Z719 u110 110),Z1546,(R u37 Z2284 37),Z3412⟩,⟨Z928,Z1751,Z2548,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3904,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z985 u81 81),Z1783,(R Z2615 u179 179)⟩,⟨⟨(R u76 Z187 76),Z4049,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1158 85),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z500 76),Z4147,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u121 Z2102 121),(R Z3129 u62 62)⟩,⟨(R u15 Z779 15),(R u91 Z1597 91),Z2385,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),Z1813,Z2651⟩,⟨⟨(R Z323 u5 5),Z4082,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u37 Z1970 37),(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u85 Z1487 85),(R (R Z2191 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨Z819,Z1646,Z2411,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z1848,(R u120 Z2692 120)⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,(R u120 Z1226 120),Z2022,(R u121 Z2937 121)⟩,⟨Z678,Z1532,(R u76 Z2253 76),Z3323⟩,⟨Z901,Z1723,(R (R Z2482 u110 110) u128 128),Z3696⟩⟩,⟨⟨⟨Z160,Z4026,Z160,Z160⟩,(R u85 Z1111 85),(R u37 Z1885 37),(R u120 Z2793 120)⟩,⟨⟨Z466,Z4125,Z466,Z466⟩,Z1294,Z2052,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z723 u110 110),Z1551,(R Z2299 u173 173),Z3446⟩,⟨(R Z934 u81 81),Z1755,(R Z2563 u178 178),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z1791,Z2627⟩,⟨⟨(R Z272 u5 5),Z4068,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),(R u101 Z1932 101),Z2849⟩,⟨⟨Z505,(R Z4158 u62 62),Z505,Z505⟩,(R u21 Z1449 21),(R (R Z2138 u44 44) u170 170),(R u121 Z3143 121)⟩,⟨(R u15 Z786 15),Z1609,(R u15 Z2389 15),Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1045 21),Z1818,(R u60 Z2662 60)⟩,⟨⟨Z354,Z4086,Z354,Z354⟩,Z1214,(R u101 Z1986 101),(R u57 Z2919 57)⟩,⟨(R u15 Z621 15),Z1501,(R (R Z2195 u44 44) u171 171),(R Z3237 u191 191)⟩,⟨Z823,(R (R Z1657 u92 92) u128 128),Z2420,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),Z1857,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1235,(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨Z687,Z1538,Z2260,Z3351⟩,⟨Z908,Z1728,(R Z2486 u128 128),Z3746⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4033,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),(R u101 Z1891 101),Z2797⟩,⟨⟨Z478,(R Z4131 u62 62),Z478,Z478⟩,(R (R Z1310 u28 28) u154 154),(R u120 Z2056 120),(R u57 Z3011 57)⟩,⟨(R u15 Z729 15),(R u15 Z1561 15),(R Z2325 u110 110),Z3488⟩,⟨(R Z957 u27 27),Z1760,Z2583,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3916 u62 62),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1013 u28 28) u148 148),Z1799,Z2642⟩,⟨⟨Z288,Z4072,Z288,Z288⟩,Z1180,(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z4167 u62 62),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,(R u21 Z1458 21),Z2152,Z3193⟩,⟨Z793,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2394,Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),Z1831,Z2676⟩,⟨⟨Z370,Z4090,Z370,Z370⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨Z650,Z1512,Z2217,(R Z3260 u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2434 u79 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2044,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z695 u142 142),Z1542,(R Z2270 u124 124),Z3375⟩,⟨Z923,Z1735,Z2511,Z3765⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4038,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1140 21),(R u101 Z1896 101),Z2806⟩,⟨⟨(R u76 Z486 76),Z4135,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1331,(R u57 Z2067 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u15 Z735 15),(R u15 Z1573 15),Z2340,Z3500⟩,⟨Z969,Z1765,(R Z2591 u122 122),Z3870⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

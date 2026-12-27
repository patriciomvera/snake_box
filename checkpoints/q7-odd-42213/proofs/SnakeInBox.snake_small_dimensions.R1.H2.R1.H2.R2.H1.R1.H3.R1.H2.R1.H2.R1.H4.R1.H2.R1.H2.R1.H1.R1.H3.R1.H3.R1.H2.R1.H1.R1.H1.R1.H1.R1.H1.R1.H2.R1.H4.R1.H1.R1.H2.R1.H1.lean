import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 15906480269) (lf 141304358756543)) (node (lf 918828891648401540) (lf 103916265447589) (lf 1843353) (lf 3506473)) (node (lf 1532059) (lf 11658630518499585720364) (lf 1621357445551800360) (lf 3342691)) (node (lf 30239321546759) (lf 9445602264933327044768) (lf 1007715) (lf 1245291))) (node (node (lf 4630683653) (lf 62125695688745) (lf 62128917192783) (lf 141304224751857)) (node (lf 1204243) (lf 101717107859607) (lf 68725987057749) (lf 3424567)) (node (lf 990895282853150860) (lf 16980091061) (lf 16175177933) (lf 3375473)) (node (lf 8486285992611741450374) (lf 13758931077) (lf 1126035161941164210) (lf 2031779))) (node (node (lf 13355786375) (lf 106114751766697) (lf 5839151123) (lf 3195139)) (node (lf 10268876947) (lf 136901614297241) (lf 193520556802080) (lf 3342661)) (node (lf 10805780625) (lf 106115691372719) (lf 110620845065368920025317422) (lf 3309947)) (node (lf 828755251310133384) (lf 1630345) (lf 17114833147) (lf 14362894422))) (node (node (lf 92918464454789) (lf 3959873587) (lf 188022327492678) (lf 3211543)) (node (lf 10268893319) (lf 12819341499) (lf 13208364209916567371846) (lf 3359063)) (node (lf 29140078370853) (lf 35738356260897) (lf 62129856913489) (lf 100065222246416)) (node (lf 7315365933) (lf 1794243) (lf 141304224653501) (lf 139653412798566)))) (node (node (node (lf 1335429) (lf 11879702671) (lf 7449747535) (lf 9445881521099733975230)) (node (lf 13892722831) (lf 846777897163571348) (lf 1794139) (lf 3260715)) (node (lf 12550627475) (lf 139101174472891) (lf 876643) (lf 3457383)) (node (lf 56628540137479) (lf 680003) (lf 679987) (lf 16912679036))) (node (node (lf 11074117765) (lf 62125695672361) (lf 62128917192721) (lf 141304224686273)) (node (lf 10403094675) (lf 9076653869361651925142) (lf 16980353243) (lf 3178813)) (node (lf 855771900466610318) (lf 35738356244535) (lf 132507057627309) (lf 3482023)) (node (lf 57727112241189) (lf 56630151012359) (lf 17114783975) (lf 16644374568))) (node (node (lf 11208417415) (lf 132504104607917) (lf 14698569875) (lf 3293443)) (node (lf 10268876933) (lf 101716973658265) (lf 1859683) (lf 3162443)) (node (lf 10805780625) (lf 140200686117039) (lf 140203907735759) (lf 3441021)) (node (lf 10994736881380318609442) (lf 114362498449544) (lf 17114816699) (lf 2031683))) (node (node (lf 11342520453) (lf 12148170899) (lf 14967038151) (lf 3211553)) (node (lf 12282159239) (lf 16845889723) (lf 13208364209366475784230) (lf 3490135)) (node (lf 95119098552453) (lf 1441187618913386528) (lf 13577312605488510992432) (lf 1245219)) (node (lf 12684992677) (lf 5436448837) (lf 1153060609606779068) (lf 16644964464)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 14966972615) (lf 141304359002361)) (node (lf 927837190414786694) (lf 1499191) (lf 14967070931) (lf 3375413)) (node (lf 12684845205) (lf 106115557138605) (lf 2056427) (lf 3211625)) (node (lf 127005338443943) (lf 1728707) (lf 2023635) (lf 1597603))) (node (node (lf 13221798021) (lf 62125695639569) (lf 16174948557) (lf 141303956119745)) (node (lf 12013756563) (lf 101717107974313) (lf 15101321423) (lf 3375425)) (node (lf 999903581619536014) (lf 69823350956079) (lf 139104127393965) (lf 3424627)) (node (lf 10920940888539839889416) (lf 13893165191) (lf 140754200477880) (lf 126456051843126))) (node (node (lf 1122313) (lf 132503030800529) (lf 1531274456545771588) (lf 3449251)) (node (lf 12147925125) (lf 136902151184553) (lf 15839543460) (lf 3342667)) (node (lf 303139) (lf 17114325179) (lf 140203773452463) (lf 3383707)) (node (lf 1925293) (lf 12175328519692063703106) (lf 68726792364093) (lf 16644735060))) (node (node (lf 11342651529) (lf 1482805) (lf 14430150809) (lf 3227941)) (node (lf 10268893333) (lf 1548349) (lf 1108016365720846502) (lf 3318163)) (node (lf 99517413499013) (lf 141300197728441) (lf 141303419363565) (lf 12215058486)) (node (lf 15906349229) (lf 7315628109) (lf 210015244730478) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 14966972559) (lf 141304358969585)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 1810525) (lf 3506485)) (node (lf 990879889287708812) (lf 139101174472877) (lf 62129722466349) (lf 3309933)) (node (lf 127005875364007) (lf 1679557) (lf 2056371) (lf 15436374118))) (node (node (lf 2617434119) (lf 132503030849705) (lf 5839167571) (lf 9482770504547611443392)) (node (lf 46732801122323) (lf 106115288719513) (lf 9371954918371161194702) (lf 3522881)) (node (lf 158333969637392) (lf 11732696719070832541742) (lf 62129856897103) (lf 3449251)) (node (lf 101716705222823) (lf 8486466157489704943750) (lf 8389615675) (lf 16644571200))) (node (node (lf 92919001325703) (lf 1466419) (lf 117112149942421) (lf 3178761)) (node (lf 47832446984199) (lf 9150449853405433594024) (lf 61029942616135) (lf 3424597)) (node (lf 1368227) (lf 17114325167) (lf 9372026984762365821102) (lf 3506559)) (node (lf 3288703013) (lf 1925325) (lf 1711436585126035516) (lf 16644751446))) (node (node (lf 112711552868493) (lf 1387141674136125460) (lf 2040021) (lf 3375401)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 62129454243881) (lf 3490145)) (node (lf 6641602578041397330052) (lf 7121298999747529801888) (lf 1153054011731837104) (lf 14228324436)) (node (lf 4228259887) (lf 15906480325) (lf 1720444884832075838) (lf 4228259887))))) (node (node (node (node (lf 155653) (lf 91277957943850287122137102) (lf 8707854109071898083468) (lf 140204578824383)) (node (lf 9731956871) (lf 101716973625493) (lf 16711950489) (lf 3522857)) (node (lf 1794203) (lf 11658900736126696767532) (lf 197919610052648) (lf 3359079)) (node (lf 56628540153895) (lf 9445602263833815416992) (lf 1007699) (lf 1925272))) (node (node (lf 4630814725) (lf 62126769446959) (lf 53331750412305) (lf 141304224751841)) (node (lf 1543675923) (lf 100617327796375) (lf 68725987057741) (lf 3473719)) (node (lf 10403111055) (lf 16980091053) (lf 16175177901) (lf 3408241)) (node (lf 8486322024707295297670) (lf 14295801989) (lf 17114800375) (lf 16912769148))) (node (node (lf 10134610055) (lf 97318390276241) (lf 14295916691) (lf 3227907)) (node (lf 99516071190675) (lf 106115288703145) (lf 193520556703776) (lf 3162439)) (node (lf 12953329817) (lf 12953575607) (lf 140203907735783) (lf 3375485)) (node (lf 828759099802173576) (lf 1712325) (lf 16980599003) (lf 15033983072))) (node (node (lf 9731907717) (lf 3691405331) (lf 188022327492630) (lf 3326231)) (node (lf 12282175639) (lf 12685107355) (lf 13208364209916567371814) (lf 3408215)) (node (lf 29139809902597) (lf 1441187619047702576) (lf 62129856716849) (lf 13087408144)) (node (lf 11879686309) (lf 1925339) (lf 141304224522429) (lf 16108052592)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 7449731143) (lf 9445881521099197104318)) (node (lf 11745222791) (lf 828761849185206420) (lf 12765696388745191374874) (lf 3309867)) (node (lf 14698111123) (lf 12685107381) (lf 1007723) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 811075) (lf 1666398938913718322) (lf 17046896766))) (node (node (lf 13221601413) (lf 62126769446957) (lf 12396716465226540220432) (lf 141304224555201)) (node (lf 14161191059) (lf 9076626847213796245654) (lf 16980386013) (lf 3309885)) (node (lf 999887088542466190) (lf 69823350956091) (lf 16980484301) (lf 3506545)) (node (lf 26940786663433) (lf 56630687883271) (lf 17114783927) (lf 100067638165556))) (node (node (lf 13355901063) (lf 132503030833297) (lf 8043744303020015894674) (lf 3326211)) (node (lf 12147957909) (lf 136901614280873) (lf 13060772241828601151522) (lf 3195211)) (node (lf 12953329817) (lf 17114341567) (lf 140203907735727) (lf 3506557)) (node (lf 1433773) (lf 647245) (lf 16846119099) (lf 2031811))) (node (node (lf 92919001391241) (lf 12550856883) (lf 14430036119) (lf 3244321)) (node (lf 14429905047) (lf 12550824091) (lf 127008828350631) (lf 3539287)) (node (lf 11611218085) (lf 141300197744825) (lf 13577312605488510795824) (lf 1335448)) (node (lf 11611185293) (lf 7315529805) (lf 1139548160517701820) (lf 16913465468)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 16040714439) (lf 141304359002353)) (node (lf 97316511015053) (lf 34638307581975) (lf 14967070875) (lf 3391797)) (node (lf 12684845197) (lf 12953559221) (lf 1941613) (lf 3342697)) (node (lf 100616656707719) (lf 1859779) (lf 2023603) (lf 14228414548))) (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 14027432081) (lf 9482770506747171700960)) (node (lf 14161240211) (lf 101717107974297) (lf 17114603743) (lf 3408193)) (node (lf 999903581216882830) (lf 69823216705591) (lf 9298240007368015970476) (lf 3473779)) (node (lf 10920940892388331929608) (lf 15503909063) (lf 2056315) (lf 12214689846))) (node (node (lf 1188959098322862084) (lf 132504104607889) (lf 1531274456545771540) (lf 3514795)) (node (lf 14295670933) (lf 136902151184537) (lf 15168209060) (lf 3342673)) (node (lf 319523) (lf 12819292335) (lf 131407143362735) (lf 3408255)) (node (lf 1532079) (lf 1695949) (lf 1711436586065690716) (lf 138552693194836))) (node (node (lf 9731940485) (lf 33538661834773) (lf 2040023) (lf 3309861)) (node (lf 12416393367) (lf 35738222026805) (lf 1071983720075411622) (lf 3375457)) (node (lf 12148121765) (lf 141300197728433) (lf 141303419363505) (lf 12886147136)) (node (lf 15906218125) (lf 14832771277) (lf 1720444884832075838) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 16040714383) (lf 141304358969537)) (node (lf 7674638256168252850316) (lf 1396149973036613654) (lf 53332555817045) (lf 3522869)) (node (lf 990895282853200020) (lf 16980123837) (lf 13429734148749316948012) (lf 3211631)) (node (lf 127005338427527) (lf 1745093) (lf 1859795) (lf 1925283))) (node (node (lf 4764917767) (lf 106114751783057) (lf 6107603027) (lf 9482761497348356702400)) (node (lf 46732801122309) (lf 136902151184567) (lf 1843297) (lf 3547567)) (node (lf 1319065) (lf 106115691405495) (lf 62129856897071) (lf 3187075)) (node (lf 6789194545579406164104) (lf 1630405) (lf 8523833435) (lf 138551351017536))) (node (node (lf 10268778631) (lf 3691421747) (lf 14295802005) (lf 3211529)) (node (lf 1252030384766599174) (lf 1531963) (lf 57731273252903) (lf 3473749)) (node (lf 1466531) (lf 9371810785588751548590) (lf 9372022478413690945710) (lf 3539327)) (node (lf 4094042157) (lf 1695939) (lf 141304224768237) (lf 16644833376))) (node (node (lf 11610988677) (lf 1387137825643986964) (lf 1745049) (lf 3408169)) (node (lf 155035032051730) (lf 68723839311925) (lf 197919610052710) (lf 3514795)) (node (lf 1368103) (lf 9445602264933595545776) (lf 1085498367919390896) (lf 14362542166)) (node (lf 3154436111) (lf 13758931085) (lf 141304358985967) (lf 3154436111))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 1695823) (lf 9445881521099734106334)) (node (lf 113809185431687) (lf 103915996881045) (lf 2039961) (lf 3162411)) (node (lf 12550627475) (lf 106115557187765) (lf 893035) (lf 3408231)) (node (lf 56627600613383) (lf 565315) (lf 1007667) (lf 16107372656))) (node (node (lf 11074084997) (lf 35737416605737) (lf 62128917192781) (lf 141304224751809)) (node (lf 82814444134824463330082835) (lf 7010591510958326464662) (lf 68725718556749) (lf 3506487)) (node (lf 12819062935) (lf 9298023808194401697964) (lf 139104396091597) (lf 3441009)) (node (lf 1384489) (lf 1630279) (lf 16712130791) (lf 98967321215016))) (node (node (lf 11208351879) (lf 132503030833321) (lf 14698602707) (lf 3252619)) (node (lf 12147925139) (lf 106115288703129) (lf 1585320401323032608) (lf 3227975)) (node (lf 15100813465) (lf 140200686117047) (lf 132507192058063) (lf 3391869)) (node (lf 828759099802157192) (lf 1613961) (lf 16980598971) (lf 15436636262))) (node (node (lf 92919001325701) (lf 12282405043) (lf 1540278906820018198) (lf 3162395)) (node (lf 100615582834823) (lf 16845873339) (lf 13208337187768711561254) (lf 3424599)) (node (lf 10773096719422698307588) (lf 1441187619047702560) (lf 62129722695761) (lf 126453501706256)) (node (lf 12685025453) (lf 1053962173398220994) (lf 1153060609606910172) (lf 2031723)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 14027448519) (lf 9445881518900173848766)) (node (lf 13892706439) (lf 846776247694688404) (lf 14967087323) (lf 3326251)) (node (lf 14698373275) (lf 139100906021045) (lf 1941739) (lf 3539303)) (node (lf 100617059377319) (lf 1614019) (lf 2056439) (lf 12080930868))) (node (node (lf 11074183301) (lf 35737416572945) (lf 16174948559) (lf 141303956250849)) (node (lf 10403111059) (lf 9076653869361651826838) (lf 16980353229) (lf 3277119)) (node (lf 999903581619568790) (lf 35738356211759) (lf 16980484269) (lf 3359091)) (node (lf 10920688686960707141640) (lf 12027736546106338197510) (lf 16577781943) (lf 16644472884))) (node (node (lf 13356032135) (lf 106114751733905) (lf 1744981) (lf 3350935)) (node (lf 14295441557) (lf 136901614280857) (lf 1892579) (lf 3244363)) (node (lf 12953329809) (lf 12819325111) (lf 132507191861423) (lf 3539325)) (node (lf 1417379) (lf 745549) (lf 9372081034554964132026) (lf 117661971955796))) (node (node (lf 10268844169) (lf 12282388627) (lf 9076798001593970114710) (lf 3293473)) (node (lf 7896026202252887867526) (lf 16845856923) (lf 131407143297191) (lf 3359067)) (node (lf 12148088997) (lf 141300197744817) (lf 13577312605488242360368) (lf 11275534376)) (node (lf 15906218149) (lf 6241755205) (lf 1153060608667254972) (lf 17047683198)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 13893165199) (lf 141304359002337)) (node (lf 6493974569610265067656) (lf 1396149973036711974) (lf 14698569883) (lf 3424565)) (node (lf 14832328845) (lf 139101174472885) (lf 68727060930637) (lf 3178861)) (node (lf 127005875314855) (lf 1613893) (lf 2056419) (lf 14362632278))) (node (node (lf 1105927) (lf 106114751783081) (lf 132505178579089) (lf 9482770506747171569856)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 17114587355) (lf 3440961)) (node (lf 1318945) (lf 69823216672815) (lf 1957999) (lf 3506547)) (node (lf 10920940892388331913224) (lf 15503777927) (lf 8523849851) (lf 16644489270))) (node (node (lf 92918464454791) (lf 8855301943827497320616) (lf 1531270608053633044) (lf 3547567)) (node (lf 1237015) (lf 136901614182553) (lf 15839297700) (lf 3375445)) (node (lf 811043) (lf 140200551833775) (lf 140203773255855) (lf 3441023)) (node (lf 1053944579064430754) (lf 1679555) (lf 1711436586065690684) (lf 123159664394326))) (node (node (lf 11611021453) (lf 33538661720085) (lf 1761433) (lf 3211559)) (node (lf 12416393365) (lf 68723839311931) (lf 1108012517094375590) (lf 3408225)) (node (lf 11611185285) (lf 141300197695665) (lf 141303419347121) (lf 1245251)) (node (lf 1433647) (lf 15906513101) (lf 210015244730430) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 35737416622121) (lf 8781650092566125265038) (lf 141304358904033)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 68725718605909) (lf 3359031)) (node (lf 990895282853200012) (lf 12685058221) (lf 13429788191944845393964) (lf 3285391)) (node (lf 127005875298439) (lf 1613957) (lf 1859763) (lf 16107462768))) (node (node (lf 10134560903) (lf 132504104607919) (lf 5704933395) (lf 3162371)) (node (lf 1243022085866012676) (lf 101717107875993) (lf 53332555735073) (lf 3178821)) (node (lf 1319057) (lf 12953575611) (lf 69826572574799) (lf 3219847)) (node (lf 828759099802173604) (lf 13356277897) (lf 8523833403) (lf 139650862661696))) (node (node (lf 11342520455) (lf 3959857203) (lf 990909030104334484) (lf 3391763)) (node (lf 10268893331) (lf 4228358203) (lf 61029808365639) (lf 3490133)) (node (lf 1859747) (lf 1581121) (lf 1974385) (lf 10201726992)) (node (lf 7315267629) (lf 1794255) (lf 141304224768221) (lf 138553498501216))) (node (node (lf 13758472325) (lf 11363464594523139899412) (lf 16711852185) (lf 3424553)) (node (lf 155037179789339) (lf 68723839311917) (lf 1621357445551800360) (lf 3539297)) (node (lf 30239724216359) (lf 9445602264933595545760) (lf 1153054011731607728) (lf 15033630816)) (node (lf 7449468967) (lf 15906611405) (lf 141304358887647) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 5436465223) (lf 9445881521099734106302)) (node (lf 11745239183) (lf 846777897163571364) (lf 1117015867253227672) (lf 3244331)) (node (lf 14698111123) (lf 12953559227) (lf 909419) (lf 3424615)) (node (lf 56628540203047) (lf 581699) (lf 811091) (lf 2031768))) (node (node (lf 13221568645) (lf 26941055115281) (lf 53331750395921) (lf 141304224686305)) (node (lf 10134659219) (lf 9076653869361651925158) (lf 14832853205) (lf 3522871)) (node (lf 14966546575) (lf 1564735) (lf 139104396091565) (lf 3457393)) (node (lf 26940786663461) (lf 56630687948871) (lf 16712130743) (lf 105564391079976))) (node (node (lf 13355835527) (lf 106114751766673) (lf 14430134419) (lf 3260675)) (node (lf 14295408787) (lf 136902151184565) (lf 15101305041) (lf 3342663)) (node (lf 12953329809) (lf 12953575599) (lf 132507192058031) (lf 3416479)) (node (lf 385069) (lf 1712265) (lf 17114816731) (lf 16107724912))) (node (node (lf 10268778629) (lf 12550840499) (lf 188022327394326) (lf 3244315)) (node (lf 12282159251) (lf 12819325083) (lf 13208364209916567142438) (lf 3473751)) (node (lf 99517413531813) (lf 1441187619047604256) (lf 13577312605488510992464) (lf 16644177936)) (node (lf 15906250925) (lf 1679437) (lf 1153060609606910140) (lf 2031851)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 16040730831) (lf 9408965512754617893054)) (node (lf 13892968591) (lf 846777897163456660) (lf 14832853147) (lf 3408175)) (node (lf 10403094669) (lf 16980091067) (lf 1958123) (lf 3178857)) (node (lf 96218610196615) (lf 1630403) (lf 2023651) (lf 12215148598))) (node (node (lf 13221666949) (lf 62126769446953) (lf 14027448465) (lf 141303956250817)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 9298167940976811344076) (lf 3309887)) (node (lf 999903581619568782) (lf 69823350956087) (lf 15906480301) (lf 3391859)) (node (lf 10920940892388331929636) (lf 15503843527) (lf 17249018041) (lf 13087719478))) (node (node (lf 7305658333200028598407) (lf 132504104607913) (lf 51132995510293) (lf 3416479)) (node (lf 99516071190661) (lf 106115288604825) (lf 15839543492) (lf 3293515)) (node (lf 123708011454617) (lf 140200551866551) (lf 140203773452495) (lf 3359103)) (node (lf 1532077) (lf 745551) (lf 2072701) (lf 15772319828))) (node (node (lf 11342585993) (lf 6863008549520194945170) (lf 16711868629) (lf 3178789)) (node (lf 101715094462613) (lf 9224227824150620029082) (lf 1108016365720846534) (lf 3391835)) (node (lf 11342749829) (lf 106115557171377) (lf 13577312604388730732592) (lf 12080840756)) (node (lf 12684992653) (lf 7315497029) (lf 2089087) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 16040452239) (lf 16040845519) (lf 141304359002305)) (node (lf 7674566190327676371080) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3473717)) (node (lf 846764701211852940) (lf 12953559213) (lf 68727060930605) (lf 3244397)) (node (lf 127004935774343) (lf 1459208065340948484) (lf 2056403) (lf 15033720928))) (node (node (lf 1543577607) (lf 97318524493969) (lf 16174948497) (lf 9482770506746634698944)) (node (lf 1220629) (lf 106115288719529) (lf 17114587343) (lf 3506497)) (node (lf 53330676293649) (lf 11732696719620923932718) (lf 69826572574823) (lf 3252619)) (node (lf 101716168335525) (lf 127008023044231) (lf 8389615707) (lf 139650191573046))) (node (node (lf 9731907719) (lf 8855301943827497320592) (lf 1531274456545656852) (lf 3383707)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 1892455) (lf 3391829)) (node (lf 1351843) (lf 17114325175) (lf 8855513644349823500462) (lf 3473791)) (node (lf 1417261) (lf 1794253) (lf 1711436586065559612) (lf 15772336214))) (node (node (lf 13758505101) (lf 1387141674136125476) (lf 16711868569) (lf 3309863)) (node (lf 12416458905) (lf 68723570860085) (lf 1108016365720617126) (lf 3473761)) (node (lf 12148056197) (lf 141300197695649) (lf 1153054011731837136) (lf 1597592)) (node (lf 3288719399) (lf 14832738501) (lf 210015244632126) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 26941189333009) (lf 1712209) (lf 141304358904001)) (node (lf 7674638256168252833928) (lf 105015777091751) (lf 53332555767885) (lf 3408183)) (node (lf 990895282450497676) (lf 139100905971885) (lf 16980517101) (lf 3342703)) (node (lf 6715398561535624495238) (lf 14295867589) (lf 1728691) (lf 2031651))) (node (node (lf 11208302727) (lf 132503030849681) (lf 6107619411) (lf 3187075)) (node (lf 1243039678052057092) (lf 136901614297257) (lf 193520556802128) (lf 3293509)) (node (lf 1581217) (lf 140200686117051) (lf 69826572574767) (lf 3277179)) (node (lf 792726454291169416) (lf 1712327) (lf 114248139091603012690067514) (lf 14228676692))) (node (node (lf 84122371432581) (lf 3557187603) (lf 1761367) (lf 3178773)) (node (lf 100615582834835) (lf 8254890043) (lf 61029808136231) (lf 3539285)) (node (lf 1351717) (lf 35738356260913) (lf 62129856946257) (lf 10939924496)) (node (lf 7315234853) (lf 1925327) (lf 141304224653533) (lf 16644882534))) (node (node (lf 13758734477) (lf 1387141674136010772) (lf 2040033) (lf 3457321)) (node (lf 1269907) (lf 68723570810925) (lf 197919140266024) (lf 3195235)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 1153054011597390000) (lf 15436284006)) (node (lf 4228243471) (lf 14832738445) (lf 141304358887615) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11822dfc50b0b7d 0x164c15647f1874e 0xc7414742a5854a 0xaa20b8c0d102e2) (w 0x16d42fa42ad84ca 0x1fd621c84628fe7 0x1fde0f481eb022d 0xcfe19f834903a9)) (q (w 0x2021a4c5830be9 0xb1414447f987f6 0x1d4437047fb8626 0x1ffe3a8869c8ffb) (w 0x1bd4400c7470e89 0x1304402c5d31007 0xcd40be8294900f 0x19bc34381650392))) (q (q (w 0x18f4321863f0c8a 0x85c0484809800a 0xffc24683e49017 0x13c2406c1170236) (w 0x1792407c5930b3a 0x161414b48118a3e 0x194c3aa86a50bea 0x204e37286e90ca2)) (q (w 0x114a40ac58908c5 0x1d443a748178872 0x45a40dc7431033 0x1e9a40ec0ff018a) (w 0x7523d3c7b905aa 0x1f4240fc33d068e 0x1de2410c48508f6 0x20843c3882388f2)))) (q (q (q (w 0x121424087da904b 0x20a623f877c904f 0x17a2415c8270f0e 0x1b52416c5c10c2e) (w 0x20c6370882f8ea2 0x1d1c359483388c2 0x20de16987a6906b 0x1eee30d86110f75)) (q (w 0x1eec3f786250f79 0x1b2e39e86ca8f77 0x1e9c41b82cf0f51 0x1ef63a886f28f4f) (w 0x1cb42c547ef8e9e 0xb343d4472d8cae 0x1ce434a48378592 0x1fb430b87b89073))) (q (q (w 0xa923ddc7bb0fd6 0xd5c154483b86ae 0x1d1c36b483d8b56 0x1b82420c6f5107f) (w 0x211623088438f7a 0x1adc423c6fb0df1 0x1a4a425c4c31093 0xb443c3484d906a)) (q (w 0x213e3d3876d0ee6 0x17c2428c7390db1 0x1d2c2eb48538b06 0x1e9416a87ac90ab) (w 0x17042f347a5906e 0x216619785f490af 0x36a42dc7510d61 0x1ffc35846618cc2))))) (q (q (q (q (w 0x217e09d812890bb 0x1eb2430c24103a9 0x7ec14a4863890a 0x4ec09541fb83fe) (w 0x9742f8833883ff 0x1d4439043398b0a 0x219e28f85ec90cb 0x1b3a42ec85d06cd)) (q (w 0x7241e8868b0de2 0x21ae134828890d3 0xe02436c3150bd1 0x1a32437c1430696) (w 0xaa2346c1c90c9a 0xd2423048718b56 0x21d60c982a490e7 0xc842f448778686))) (q (q (w 0x21ee2e281d490f3 0x752331c64d0cc5 0x1d1c349487d83c6 0x1e843e5801490ff) (w 0xaf416a87b48f97 0x12b429285ec9103 0x1b7437d86989107 0x1f62443c27b110b)) (q (w 0xa22444c475090a 0x634152488b8642 0xd3e1a781d4911b 0x1b7242dc85b0e9d) (w 0x18442d8488f8df6 0xb2c2d848918b46 0x225612781c49127 0x225e0ab81590381)))) (q (q (q (w 0x17d2381c7510e05 0x12a41f248998b76 0x22762c484549137 0x1d3a345c68b0391) (w 0x65c0e1486590ca 0x22862558878913f 0x125a2adc4130ab5 0x118a083c449020e)) (q (w 0x99444548a38692 0x229612781c29117 0x229e0a5831b0705 0x22a6017802d09a5) (w 0x9e241cc8390e91 0x4d41b4484d909a 0x16d440d88589157 0x1dbc15a87709037))) (q (q (w 0xb0416687aa915b 0xcbc14a47ab915a 0x22be41a8744915b 0x1a4e34987470cf5) (w 0xda433e87390d69 0x1ad61fc85328cfb 0x4a420884930971 0x21341b448b18262)) (q (w 0x22ce1cd84d2909b 0x4ca45ac5cb0b41 0x1b2c38d48b7853e 0x21ca365c54107a2) (w 0x194432987550dd2 0xcbc14a86a10d4a 0x21ce39c86e48e37 0x216445cc4610eaa)))))) (q (q (q (q (q (w 0x1c6e38d85850b12 0x1a863aa87390d41 0x190a45dc5f5052a 0x1434388bd8e6e) (w 0x23061ca84ce917f 0x7b429948c38a26 0x712462c4cf09a6 0x231e29981e703da)) (q (w 0x2326186831f03a9 0xf4400288bd0d99 0x232e28985d4917b 0x174a466c0230361) (w 0x12fa467c6570e86 0x1d142eb4805900a 0x200c2eb48d18c9e 0x1ef63de869c91a7))) (q (q (w 0xa2a46ac25b04ed 0x144c26748d784ca 0x125e081849691b3 0xa5246dc52b099d) (w 0xc8c0ea48dd84b6 0x12b444d48df861e 0x14c401784029137 0x2a41f281d5002a)) (q (w 0x48408e81030202 0x41a470c89b11be 0x1cc1f280150b86 0x41e44d88e100ee) (w 0xd6a470c7ef0be9 0xb9e098812b05ce 0x2d21adc64d0c95 0x15d435a464b84d2)))) (q (q (q (w 0x13440e284d303ce 0x752326c2cb02da 0xa2c144834d03d2 0x5235ac265055a) (w 0x99414480d1018a 0xbc417d876f0f56 0x9ac2d048e38522 0x239e42384be91cb)) (q (w 0xd0c15448e98eb2 0x193c37a84c091d7 0x174c2af85f091db 0x1bcc3a18755097e) (w 0x1b8437286570ca2 0x1e242da84a108c2 0x10e430d86250f16 0x23c637d86e891df))) (q (q (w 0xa5423088f38d4a 0x161447183610ee2 0xe5446c85d30bb2 0x1bcc3a184510982) (w 0x10e41d2838f0daa 0x1b8423048e38942 0x238e47188f58cae 0xe9447787730872)) (q (w 0x18fc35e839691ef 0x1b261e886c911f3 0x5ec0ac88f70f11 0x1dec3c284eb009a) (w 0x23de23c87790766 0x22c409780ad01d9 0x41c107820d0332 0x107c21481350eba))))) (q (q (q (q (w 0x12ec1c784bf0982 0x2b63c1804d02b2 0x1c6a076c0c510d5 0x16cc2fa4107874a) (w 0x2ac15485a1064e 0x46a435c26d014e 0x16cc09a85a10166 0xaa247dc5f506ce)) (q (w 0x21ac47d832701ce 0x4f4048486b84da 0x4ce07f811b0266 0x16841ca85db099d) (w 0x4cc05b80ab08aa 0x9b443582a1053e 0x1b8432b86d50d62 0x118437286510eaa))) (q (q (w 0x1dc421c86110f16 0x8bc0ac878311be 0x47c24a85a08267 0x14ac01485db07ca) (w 0x7522edc4d3099e 0x14b42ed886b84d6 0x237c1c788a9099e 0x4cc00a83bb0f06)) (q (w 0x1dc40ca81990eda 0x1bcc0568499020e 0x1e2c23086e10cae 0x23bc3b988f70c22) (w 0x5ec0ac838f0f0a 0x10e41d784eb009a 0x11e43bc83b30ef6 0x1fca056c3a50b4a)))) (q (q (q (w 0x1d5426085d706c2 0x195c32886f30e86 0x4ce23086e10dca 0x1e2c3c485b50942) (w 0x18bc30c86210ee6 0xecc3bd8439015a 0x2b623c8779074a 0x12842da84390265)) (q (w 0x176e1d9877a8267 0x1dcc3c587890266 0xe9431786190c42 0x237247bc4790ef2) (w 0x66446f48fb865e 0x4d4083880d0ee2 0x1bcc22984c1016e 0x118437086570daa))) (q (q (w 0x18443c584b90926 0x5ec0ac84bb071e 0x10e405684110f06 0xecc3bd88ef0ee6) (w 0x11e43bc88f70f0a 0x238c3c44493874a 0x1340bd81590926 0x23bc3b9843909d6)) (q (w 0x23dc3c283b30ef6 0x124e1d284790ef2 0x7b41e083bb0065 0x7542f588a900f6) (w 0x9b413588df002a 0x170c3b885a10332 0x1dec25c81070922 0x18443b9878b0766))))))) (q (q (q (q (q (q (w 0x126425087890c4a 0xe3c05684110926 0x5ec0ac84bb0b4a 0x1de43c184eb009a) (w 0x14c40ea407b88f2 0x17a42e185c507ca 0x2b644d88df0bda 0xb5c18d813f06fd)) (q (w 0x83410281910332 0x9c43c18159015a 0x16d446c85d2815b 0xeec05687890942) (w 0x16941c785b1075e 0x195c3a1807b09d6 0x10e41d284610dc2 0x1dca056c4790ef2))) (q (q (w 0x16c416387ab0e36 0x16941d280ad0ede 0x2b62ed807b02f6 0x1e2a083c5b50bad) (w 0x1d0c2eb40ad815a 0x213c3b7865705f6 0xa540d282cb0d3a 0x83414f8771033e)) (q (w 0x16c4234860d064e 0x160c2c484390ef6 0x1284026817b02b2 0x6dc1dd84d28923) (w 0x1ec2d285b109d6 0x175c47a87428927 0x181c23485b30ef6 0xbec16b829f0c1a)))) (q (q (q (w 0x14c613883a506ba 0x118437088d9119d 0x11a42d9877b0776 0x67c106860d0c0e) (w 0x176e0268159074a 0xaec3d585310ee5 0x13ac24985db0522 0x1de405684910942)) (q (w 0x16942d884ed08f2 0x1a9446e449180f6 0xc9c23086e90ca6 0x130442483648927) (w 0x124c165876e86cb 0x1dec3b8819f0872 0x181c234829f041a 0xe942e085b10c0a))) (q (q (w 0x67e026817b02b2 0x2b40cf84910f11 0x169423c877900f6 0x2114260407b89da) (w 0x19443a485d2815b 0x11820cfc4530db2 0x14a41f244698872 0xe3c2be8579081a)) (q (w 0x124646984c0881b 0x124e2be81e70aed 0x75204cc0750131 0x23cc14c44eb8b92) (w 0xe0418b881e8a63 0x130a2edc13f0706 0x16942d846578852 0x203642887488f57))))) (q (q (q (q (w 0x144c1ca85d308ae 0x114a422c4d109a6 0x1d2436e85d70b06 0x1a5434c86510ca6) (w 0x191432180048d2b 0x194436c84528c87 0x9e43a485890c8b 0x16c2328c6950bae)) (q (w 0x57c26a46d98576 0x114a44dc5130dbb 0x4b2419c4391066 0x35414d48a98202) (w 0x111622288b48537 0x174a45ac68d0e3d 0x21ac15448cf87de 0x115a46cc1590332))) (q (q (w 0x9941434457816e 0x1a0e32a868291c7 0x752353c6550d4d 0x195434d48ef8322) (w 0x1a6e45f81c88cab 0x235a45fc17311c5 0x1a5413c48f3856a 0x1a1c0e448f58b0a)) (q (w 0x1b3636683d08d0f 0x75247bc30503a9 0x1762185c31d0616 0x160c2eb48fd915e) (w 0x1b5c3a2845111ff 0x1ca439347458c9e 0x15bc480c6f70e4f 0x12d424b4903898a)))) (q (q (q (w 0x7a414444978b8e 0x241e16885b0920b 0xab2058c0b104dd 0x14b4268426f856a) (w 0x242e2c285f49213 0x18fe31f863d0009 0x193e32786d708a5 0x118233fc7290cfd)) (q (w 0x23e431e490d874a 0x10e4486463d800a 0x243e298846491f3 0x1302275c51109d5) (w 0xda435b86530df2 0x114c47686d68ca7 0x1be60a383788d6f 0x181a476c4390d6d))) (q (q (w 0x20d436b49118b82 0x20d62c285f08daf 0x133a489c25b0531 0xe8c26949158732) (w 0x24661ab860e922f 0x199248dc0ff0235 0x3fc05a46658e76 0x24761a8860e816b)) (q (w 0x25a424c8490989 0x121403d491f80be 0x24863a8867880f7 0x3cc098469d8d3a) (w 0x40c08d40f781ee 0x249609d81309247 0x162c2a081551169 0xbdc13984090402)))))) (q (q (q (q (q (w 0x1fcc28281e10abe 0x174c2eb84bf0be2 0x1d0c37987550e6a 0x1ba43a887390df6) (w 0x11a441986e10dca 0x102625085b50872 0xbb617682eb0b41 0xc92372c073123d)) (q (w 0x172448e42e385c6 0x1cd61078090864b 0x23da45ac22d06d1 0x5dc14548f78622) (w 0x247e03d8828923b 0x247a493c2b50b61 0xfe4268491f890a 0x20342eb492989a6))) (q (q (w 0x15f41fa8578901b 0xdf411d88f69257 0x78c143492d8702 0x24be0f385e70b32) (w 0x114a498c08f025d 0x21c04e480d901a 0x24d629b85f09267 0x16c2432c8650ad9)) (q (w 0x13d2316c5a50c5a 0x48249bc5a5099a 0x2484370493980ea 0x1fd441884528dc3) (w 0x139c37d870a9243 0xc5c0ea44e78dd2 0x104c2ac46e9860e 0x13962c384e48df7)))) (q (q (q (w 0x1c922c3c4cd09e1 0x138c38385690e72 0xe0c1a086e88e0f 0x139c23047258702) (w 0x20bc3a744e78a6e 0xe0c124881e8e9f 0x1ca4384482f86fa 0x1ca6065828e8e13)) (q (w 0x23dc40f82050701 0x91c40f493b8622 0x86249ec37d0706 0x24ec40f823b010e) (w 0x86649e831111ee 0x752272c4e508c9 0x404177493b8676 0x250629a84ee927f))) (q (q (w 0x21f24a1c51f0bcd 0x10427a487d840e 0x25162ca86068083 0x13d24a3c59d050d) (w 0x167414549498b52 0x253610583809297 0x4c21adc35b0009 0x20c04e494f810e)) (q (w 0xd3e1aa834e92a3 0xd5619385350c0d 0xaaa4a9c211054d 0x255613282ad041a) (w 0xab242dc85b0bed 0x241414549578b5a 0x5ec19382a4920b 0x1ae635d86b892b3))))) (q (q (q (q (w 0xab235dc2050549 0x255435a42ad869e 0xab62d582ac8d6b 0x8c63ae82310f09) (w 0x181a20ec0890839 0x124153495b89d6 0x245629089148093 0x257618c830903a9)) (q (w 0xe024a0c3a51281 0x248235dc3410d76 0x1d542f849218872 0x258628a86c892bf) (w 0x20f24b1c6b906cd 0xe0a4b2c26501c6 0x1822188c3110492 0x259e27581d506a2))) (q (q (w 0x182e305858d0c19 0x1fe2306c41b1015 0x11439a402b8056 0x144628885cc8e6b) (w 0x155a1dcc38f0771 0xe4422545578a1e 0x68e0ac81a28723 0x15620d0c1590341)) (q (w 0x1434299444b8a1e 0x5e60ab81788a67 0x9ba2acc50f0ab5 0xbac058426f8b4e) (w 0xbae2d389268163 0x21f22adc2b312c9 0x143c37d45cd82ae 0x1bee06587fa8a1f)))) (q (q (q (w 0x146a28ec5050a39 0x54c0c5451b8a0a 0x62e1c2839682a7 0x15021cbc3870759) (w 0x142426543ad8a0e 0x5960a881648997 0x227a2a0c0e910ed 0x52437247f980ba)) (q (w 0x1b9618f892e8293 0x10323fdc5ad11b1 0x143446341d183a2 0x14360a3893c881b) (w 0x862405c50512c1 0x96c19c4219828e 0x5460a888088673 0x12324c6490009))) (q (q (w 0x191c00246418c82 0x29632e80a4800b 0x722323c6850391 0x1a3c10141c98d12) (w 0x197636783d08407 0x122a1e8c6d107a1 0x1bbc24546858dda 0x1a2638084ca8917)) (q (w 0x162a265c6ff0995 0x1cc42c5468f8e5e 0x162e399858a8d9f 0x16fa368c73f0b7d) (w 0x1d4434245bf8e82 0x2963a380a48d0b 0x1a3a245c7470915 0x1ce4367468f8e8e)))))))) (q (q (q (q (q (q (q (w 0x1b0e39d86c28d9f 0x1902323c73b0c8d 0x1cf426546418e7a 0x19c639b86708997) (w 0x12362c7370d89 0x1c740e440058e3a 0x19b6378866c8393 0x192235fc6f10d7d)) (q (w 0x1bc432e46498de2 0xf6e1ed80148cbb 0x521c6c38d0029 0xe4c00a438f871e) (w 0xf561ea80148727 0x521f0c3e10029 0x1f1c00a46ed8f7e 0x1bc63e080148ddf))) (q (q (w 0x5237fc7af0029 0x1ddc00a47018f8a 0x1cbe3e180148e3b 0xf9200ac7630029) (w 0x1e441f240138026 0x2e00583e48e63 0x1cc2007c00f07c9 0x56c05843e58f36)) (q (w 0xe4e0ae83928163 0x1a222a0c2b70a81 0x554265468982aa 0x132e3c986ec82ab) (w 0x1bc2376c79d0ddd 0x1e3c37f46ef8f2a 0x1bfe3cc87008de3 0x1cba380c76b0e39)))) (q (q (q (w 0x1d7c00a471d8f2e 0x1cbe3fd82a4802b 0x1a6a398c3851015 0x9e40b1825f04ba) (w 0x4c3e5425d84fe 0x1cce3f3800b001e 0x1cde07280df0719 0x1ce607280df0f95)) (q (w 0x65439dc5ad09e9 0x1d6c35382968e7b 0x5b4134828a8e7f 0x1d1e1a788708e83) (w 0x13c23a8c8130fe9 0x91c49d475f832a 0x1d8e1c1837d0476 0x22f23bbc433013d))) (q (q (w 0x9e221ec43d0876 0x1e3e43f883f113a 0x17b42f481e710f5 0x194647a86508f23) (w 0x1e560bf81850d35 0x7523cbc5c10c11 0xde23cdc2470476 0x10941e847af864e)) (q (w 0x99c49f47bf8842 0x1f0e11783688f83 0x1f1628285070ad1 0x1f1e32e87190a39) (w 0x114a3fdc49b08a1 0x1bcc41f88190692 0xa621a4c4c10dea 0x18c04f48098302))))) (q (q (q (q (w 0x15c4a8480b80e6 0x21ee1a5837e90ef 0x25243ec42f013d 0x131244ec08300ea) (w 0x1aa4180489f884a 0xde41a286328603 0x72435648bd8706 0x174a0e4c2dd066e)) (q (w 0x16e42eb43378a16 0x202c43b87ca8d5b 0x231e09f887a90ef 0xa5243dc61f10f5) (w 0xcda46cc2610666 0xbd435643378a0a 0x249e09f887a91eb 0x24be28585070be1))) (q (q (w 0x182a49dc5bd0be9 0x10dc1e4493d8a86 0x2586018838c92a3 0x25824b2c199055d) (w 0x149c42b496182ae 0x1c7c1d6431f863e 0x1c7e2a184f0875b 0x87610e82250d15)) (q (w 0x1bba18fc613063d 0x1f5c009800b001e 0x21de09e88768faf 0x11424b4c5950c1d) (w 0x216c1b3496b8876 0x12b4254873290b7 0x25be2e285ea92db 0x92411e833f12b5)))) (q (q (q (w 0x150c495495b8c3e 0x24ae30f854312b6 0x13d4277821103a9 0x17a429385950b8a) (w 0x10c439945278bda 0x17142f3495b885a 0x25ce2da849092e3 0x13c24bac00f12c1)) (q (w 0x18642a186050b2a 0x18142ca84ee92ef 0x18644bb854300f6 0x10ee21d87fa92ef) (w 0x220a3fdc5350bed 0x23da441c6210642 0x143410c892d042a 0x12842604219828e))) (q (q (w 0x92411e81d48a1b 0x56c0ab8286925b 0x3c37649798626 0xda24bdc7e30026) (w 0xbf617e851711fa 0x15a247ec2150aad 0x1fbc2f8497d834e 0x16d42f847ef8982)) (q (w 0x152c1ac860692ff 0x62c35f87189303 0x61c14a46bf8a36 0x6341534719865a) (w 0x13bc48f84f09307 0x17524c2c5a3123f 0x2bc1c8498785f6 0x262e28f85ea9313)))))) (q (q (q (q (q (w 0x181a4c6c68f0ea5 0x10441dc498f8aae 0x264e1c885a09323 0x1024cac7590bed) (w 0x14842bf4041807e 0x13044218462932f 0x266e29685e69333 0x26762da88d10ea5)) (q (w 0x13410884ed0341 0x267e30b891089db 0x8cc481c4291205 0x268e29b85f69343) (w 0x26962b689010989 0x269e24885831331 0x134a4d4c61f10dd 0x107c1e449ab9296))) (q (q (w 0x26be1e58396935b 0x134a4d8c075013d 0x16f443449b38b1e 0x17dc2fa840b0a7e) (w 0x16f63fe881908c2 0xa3a048c0910261 0x5cc26849b582e6 0x1ec27849b78a46)) (q (w 0x23c44ca407b89de 0x26ee26684d09373 0x133a4dec6190b61 0xe5428989bf899a) (w 0x270640087450bb2 0x9ba4a9c21512a5 0x12613285a70092 0x13024e1c6210b61)))) (q (q (q (w 0x133403d48e191c2 0x14f42f849c58b4a 0x27262d18796938f 0xde24e5c0d11239) (w 0x22fa0a3c1470f36 0x13342d048bf863a 0x273e12d8278939b 0x204a4e8c83f08a1)) (q (w 0x221413c49d3865e 0x275e2a5860a93ab 0x276630582170261 0x153c4edc3af09dd) (w 0x5b414749dd8b52 0x16a42a1860493bf 0x278e0f6817893c3 0x182a4f2c31b0bd9))) (q (q (w 0x179a4f3c549096e 0x14b42e089e98632 0x27b6338816493d7 0x17da450c5c11141) (w 0x1d641b384c30ac6 0x1ff447886b90de6 0xdf22b1c4690dd6 0x1a4413c49ef8286)) (q (w 0x1ac07c49f18e5a 0x18444e449f38282 0x8b611683669393 0x1a3a4fac5b510b1) (w 0x195413d49f784b6 0x27ee16685b093f3 0x18224fec28109a1 0x1c6a302c60511fa))))) (q (q (q (q (w 0x207c1bc471b8306 0x13340cb894891fb 0x38407c4949876a 0x25c628f897093ff) (w 0x134a500c1f30a65 0x275422a4a03899a 0x96c197829693ab 0x281e0f88532940b)) (q (w 0x24224e6c5a51399 0x12143ba4a0983c6 0x282e393856a8eeb 0x283621a8077013d) (w 0x250a507c2c70b61 0x15e2508c5c10642 0x15e2207c57f081e 0x1dd43e445798a9a))) (q (q (w 0x134c4f184ce8eeb 0x6540e049e38b36 0x147c30985e49427 0x16ac48c4a158b82) (w 0x285e1a282a49233 0x258a50cc1950555 0xf1407c4963864e 0x5b4061828a9437)) (q (w 0x287e0f58178943b 0x235e158816d11ad 0xa62510c0690381 0x4c2654a23902a) (w 0x1f3e3e7800f0016 0xc2c3e0c3510f81 0x92c11f81d509d6 0xca4051869a944b)))) (q (q (q (w 0x1a6e14a87190532 0x289e19785b51175 0xa1a514c20b0895 0x11a2143c16d04ce) (w 0x8d44304a2b874e 0x28b62d682a690c3 0x2392517c5a909dd 0x16d440348e58b5a)) (q (w 0xc40bc4a318942 0x134426781e91467 0x219c2f28595146b 0x1cf251bc6210a3e) (w 0x10bc20e4a39899a 0x12842da87ee883b 0x75446f896e8fdf 0x2e405d835a92df))) (q (q (w 0x28f625087449477 0x2c00780130e01 0xb840ea47838f06 0x17a42f281f1147f) (w 0x1f8c005897a9483 0x25ee17f85d68fc7 0x179a521c06d01f1 0x592522c5950636)) (q (w 0x192433880d91012 0x1762338c68b0d0e 0x106c2ab4a4783be 0x291c13b4557842e) (w 0x291e400887f05fe 0x228a524c407072d 0x23c43fa48a3865e 0x1da624287689497))))))) (q (q (q (q (q (q (w 0x13a2c3c1990b0d 0x214c2314a4d874a 0x14c6298846290a7 0x24d2527c1731211) (w 0x186c5074a518b6a 0x205e250881694a7 0xa1a47ec14311f9 0x1e7a161c2c3060a)) (q (w 0x150c4c247698ed2 0x295603880f88f3f 0xe5422884991315 0x227e24f889e9317) (w 0x16c236cc5a70db1 0x27ba52bc5a7057e 0x8dc49949ef859e 0x161e2d6858694b3))) (q (q (w 0x194252dc26b127d 0x179252ec2fb0942 0x154c2774a5f895a 0x1a261c5868894c3) (w 0x28020aac38b02a9 0xad4024438b8802 0x27ae30b89ea8093 0x25da500c5a314a5)) (q (w 0x169403d49778b52 0x28463098a1080f7 0x1f1a50ec2c91439 0x16a449547c78a0a) (w 0xbf611582fc9257 0x13ce279858f09ed 0x287227bc5a31379 0xf6449549bd84d2)))) (q (q (q (w 0x1ea403787669257 0x1ea402e87ca943b 0xfdc1fd811c94a7 0x126c24f83d087f7) (w 0x25d6009897494c7 0x9fa31ec7690c79 0x12641788453110a 0x21e2442c5e50bce)) (q (w 0x288a43cc5c30952 0x702511c7ff0ffa 0x1142532c0590326 0x18f4533c3d1093a) (w 0xa62534c76906b6 0x1142131c0d704c6 0x200441f84a5119e 0x18fc32f80bc919f))) (q (q (w 0xb2452a40bd8ed2 0x29b62a8860e94d7 0x1fd2513c25b144d 0x210e25084bf1086) (w 0x29be06b80d90179 0x29c61a182b70549 0x29ce0fb81fd0ad9 0x1f1a2c1c583138d)) (q (w 0x7762b3856d03ba 0x28fa3e3c3591261 0x46408d821303de 0x17da0f7c12d03fe) (w 0x16ec2f8421390ca 0x24c6363839690cb 0x1e5212ec76904b9 0x1da431f47958ed2))))) (q (q (q (q (w 0x163b480048c7f 0x10f2320c7690c81 0x1da41ad443d8ed2 0x190e3b4864286b7) (w 0x1a2a324c7690c91 0x1da4346468b8ed2 0x1a1e3b486868d1b 0x21a2323c7690c8d)) (q (w 0x1da410e48698ed2 0x7263b481c8843b 0x1a6a2dec7690b79 0x1da451d469b8ed2) (w 0x19c63b48670938f 0x11c63c384710fb1 0x11c4237847d0ef5 0x11c606087ca88df))) (q (q (w 0x1da602c81930385 0x11de3e684770ef1 0x1f2a3e6c62114ad 0x54a51dc0c10192) (w 0x1a2a51fc6490cee 0x11bc23b4a758c92 0x11de40782aa88df 0x15ea3afc4cd0ebd)) (q (w 0x196253bc1ed03c6 0x19243394a798c7e 0x126c35b4a7b82ca 0x168c2d287e094fb) (w 0x149421885768fc3 0x2a061ad83d094ff 0x2a0e25684a90f05 0x1fe40e180690e01)))) (q (q (q (w 0x7cc0f881208ff3 0x23be0ac88ee950b 0x29ea4aac2b312a9 0x29ee13b8279003e) (w 0x2a1e0f881e706fd 0x238a330c6410cc1 0x28c05e48e38562 0x21ae0c6886a9513)) (q (w 0xafc2d382a50552 0xa9443587469517 0x33c159891c8e8f 0x24762d68a1890d7) (w 0x28662ca859d05dd 0xe5a546c5ad0ebd 0x2372362c6cd0d8a 0x12143f34a8f8306))) (q (q (w 0xf641ef83e30f06 0xf7e28b886887b3 0x181a1f1c8e70e55 0x26b2395c61b0b46) (w 0x20d413c47e7874a 0x1b24011827e906b 0x1a4e349827691cf 0x24c24d6c3a509e5)) (q (w 0x28cc267493186b6 0x32407c4a9189a2 0x2a5606b84629527 0x29ba4cfc5a9133d) (w 0xa5254bc4510042 0x14a54cc8191216 0x3642724a7994f2 0x18040ff44e58756)))))) (q (q (q (q (q (w 0x25c07c810f0252 0x174a087c08301c2 0x198254dc5b7093a 0x14ec4344a9d8172) (w 0x204c40a873e953f 0x204e45c89348e7f 0xa5240ac34b0c0d 0x12744b548b984c2)) (q (w 0x2a86323871492d7 0x160e203858308c1 0x130a551c53d0ad9 0xcac3454aa58f7e) (w 0x10e44674aa78662 0x18ac25589e49553 0xef61de84d493cb 0x29aa555c32d0ce1))) (q (q (w 0x16042714a6b8196 0x2abe29b8935155b 0x190a558c0651525 0x18f421d4ab381b2) (w 0x1a1a55ac4250f7e 0x62427249ed93da 0x23740d3827689cb 0x1ae4353865506c6)) (q (w 0x2ade13680b4834f 0x190a116c1370459 0x18f42284ab98176 0x1b040c58a669577) (w 0x105404183b894cf 0x118220ac3c9013a 0x5ec27a4abd9492 0x2b062d985f0957f)))) (q (q (q (w 0x18f2561c5b90ba9 0xfb431e4ac5870a 0x2b2600e863c958f 0x17da565c1010251) (w 0xd844854acd89be 0x228630a88a0959f 0x16a42a883591221 0x32c159888a9223)) (q (w 0xbd617a8ac295a3 0x2b240c188cd0c79 0x285e15c8a16919b 0x36a16fc2df0e59) (w 0x298c36486630006 0xfb624d83ed0eea 0x2b0e15c83450551 0x256655789591345))) (q (q (w 0x6d2564c19d09e9 0x1cb2569c019003e 0x253a56ac50b0a12 0x102c2b3494f86b2) (w 0xec3304407880e 0x87e10f86868acf 0x2b5e0b082f904fd 0x2a763ba80bb1539)) (q (w 0x17d420585bb07a1 0x1dd43304ad98bee 0x2a263ba8a8895b7 0x24ea56ec34306f9) (w 0x5840a8493b8666 0xd6c344415184b6 0xc0c0ed81ae95bf 0x28ba0edc32f0526))))) (q (q (q (q (w 0x2b0a181c543099a 0x2b1c22a4ac38b56 0x8843434ac788a6 0xfc428e42298452) (w 0x129424e86cc87e3 0x87e113821e894b 0x6c2113c51f09a9 0x1a1c10f81f714f2)) (q (w 0x1e540d787750c86 0x28c56d41f78eea 0x1e561e5863c8a3b 0x12fa570c5850ba5) (w 0xa3a571c63d07d2 0xfbc2b74ae5858a 0x287e0148a1e95cf 0x2b9e3df8ae707a1))) (q (q (w 0x1c7e2d484cd0e3d 0x5e2574c595099d 0xf6419f4aeb8a5a 0x7561ec81d4867f) (w 0x1cba40fc3d9103d 0xf6435a472f87b2 0x176e1ec85da8d6b 0x237a326c3d90c99)) (q (w 0xf6418548df87b2 0x23161ec88c48617 0x1ba247bc3d911ed 0xf6439246e987b2) (w 0x20be1ec882e8e4b 0xd3a2e6c3d90b99 0xf644ae434f87b2 0x23261ec88c892bb)))) (q (q (q (w 0xab24b3c3d912cd 0xf6400542ad87b2 0x1d8e1ec87628017 0x1e6a3c8c3d90f21) (w 0xf64007479b87b2 0x4e1ec8012801f 0x862293c3d90a4d 0xf64496421987b2)) (q (w 0x51e1ec8146925b 0x2182520c3d91481 0xf64512486187b2 0x25be1ec896e944b) (w 0x23f20f7c3d903dd 0xf644ba48fd87b2 0x2a2e1ec8a8a92eb 0x1d1a477c3d911dd))) (q (q (w 0x98439643d987b2 0x6ac46c821e8e5b 0x6ae3ba864314f2 0x8405ec7750179) (w 0x98613082de843f 0xa9216fc5b90e59 0xcb4345472d81d2 0xc0632383008e8f)) (q (w 0x2c009800f0dfd 0x21842758a5a91b3 0xd2c45e82350482 0x291c53d48bd827e) (w 0x5ac29184d495db 0xf661ab83d895df 0xd5c41e85990c11 0xde2578c5ab01c6))))))))) (q (q (q (q (q (q (q (q (w 0x2bd640f8af390c2 0x71257bc8610701 0x2be616788fd02d6 0x277e05b832113bd) (w 0x275a57dc98112cd 0xa2446489d786b2 0x170418f8afb0b26 0x2bfe0b781c095fb)) (q (w 0x215a580c35903a9 0x1cc0194b038a5a 0x2c1e17d85d8960b 0x9da4d5c16d1355) (w 0x7641b14b098b0a 0x1a2a0ecc27714f6 0x175a585c2f305f2 0x184c57e4b099612))) (q (q (w 0x56c0ab828a95fb 0x2c3e2ab8130961b 0x7542d483510c16 0xd644ec4b1192ce) (w 0x10bc1d783c893b3 0x16a41ac8a6c9627 0x2c464ec8b1094db 0x295258ac2f910d1)) (q (w 0x5b44714b178276 0x2c6e0b68a029633 0x48c46f82370129 0x25603981190242) (w 0x752072c0e510e9 0x752091c239048a 0x2bca11cc353069a 0x10a425f48758202)))) (q (q (q (w 0x8e0118ac695e7 0x29aa58ec4290271 0x82c4644a6b8276 0x10c453f85e70afe) (w 0x1ff43f845258a4a 0x59e0b388e2963f 0x237c300808710bd 0x180609d811b03de)) (q (w 0x63c471c08b009d 0x2c8654285ea831f 0x16640ca84b7131d 0xd5c41e883b15e2) (w 0x4dc32b45ab8b56 0x48411b88de8caf 0x263e2198077013e 0x7ba578c1e90bd9))) (q (q (w 0xfd41e441ef81fe 0x31406887009647 0x1154011827a964b 0x29ec179868a964f) (w 0x2cae01d8a9c9653 0x752011c02304fd 0x20fc593433b8676 0x2cb629d856c964f)) (q (w 0x2cbe48e859d0e79 0x2cc609780430259 0x2cc257ac10115e9 0x46a598caf5103e) (w 0x2cce1bc824115ea 0x232e26882f11195 0x4c2396c1930e59 0x48c0e14b35864e))))) (q (q (q (q (w 0xb0c43081c4966f 0x1644ff42c382da 0x7be06e81ee93ff 0x27bc1c18241103d) (w 0xcee1a0833a93df 0x1c020a9c1fd02a5 0x252c465434181ce 0x440f748cb851e)) (q (w 0x28e4287875e83df 0x564538475f8b5a 0xf041358b3694e3 0x2cde0ca8b2f123a) (w 0x2ce611c88a903a9 0xd4c11c88df1641 0x2c862ca859d055e 0x56e0ad891d0f31))) (q (q (w 0x29943b4834d0b99 0x54c2fb40e581ca 0x23cc3d0415391ba 0x260a1a6c1570f1a) (w 0xa24482830b0472 0x1f2a2e6c2650b4e 0xf223c6c0e901ce 0xe2c01948f3872a)) (q (w 0xe740b7803389aa 0x2406480856c9307 0x203c15282150a1d 0x24760ca8b2f123a) (w 0xab2597c8630edd 0x78418042ad8e72 0x175c2e982dd0402 0x16d425087f312fe)))) (q (q (q (w 0x8e4185816683c3 0x1e34152816786a6 0x3443e581930f42 0x173216ec8d7018a) (w 0xa9a180c0cb069a 0x994185818d02ce 0xc0458c876b0b4e 0x155c097416785ba)) (q (w 0x1c243ac8aae85bb 0x143a180c6e711e2 0x203c39e8215166e 0x169c155859d054a) (w 0x59e0b38b2e869b 0x1604264c4c91089 0xee61dc83c88b9b 0x1eb23c6c16b1211))) (q (q (w 0x59e0b382bf0562 0xac606e80e10f95 0x20043ac89f503c1 0x7863fa86e311e2) (w 0x1f060ea84eb0f81 0x21160ea82430139 0x1fd246bc4b50e65 0x8cc3b349d393a6)) (q (w 0x2cde04e87669633 0x6ea59dc4810f0d 0x183c03282110416 0x6ee4ff83590f96) (w 0x1a9259ec53309a9 0x2cec3ed4a4b9496 0x1ccc1cc89aa967f 0x4ec0dd84b7096a)))))) (q (q (q (q (q (w 0x1e84147830b137a 0x32c14585990b26 0x7843f6878702da 0x35453587868377) (w 0x59c3da8b3f0376 0x15602a889c8377 0x1ca20f0ca4b052d 0x14b40ea47298642)) (q (w 0x1e1c0b68728913b 0x24240ea47298fd6 0x6ee0dd8728937b 0x232414389471379) (w 0xa1e0e081c5040a 0x1bc2394c16d00e2 0xfe429946f181ba 0x292e26984d1137b))) (q (q (w 0x29ae065830b051d 0xa1a5a0c4850375 0x1fe2143c16d112e 0x2dc46547f98416) (w 0x1d4c41f880108a6 0x10e419785b50fe6 0xf1432648978942 0x5b44d5894b1197)) (q (w 0x232c58d4b439126 0x61c27148cb899a 0x14541ef41878a76 0x2c9402e864c87bf) (w 0x19360b682f1128e 0x17642eb85b707bd 0x1dfc0c3864d0fe2 0x1c0c16f874b1196)))) (q (q (q (w 0x114c36a888f0ffa 0x1e145a180b70b9a 0x1e2c2d184f71126 0x1e243be84a1112e) (w 0x5b43ba84390ee2 0x164c5a1418788fe 0x1c0216fc16d0516 0xb0c02e8069018a)) (q (w 0x61c16f876b0ee6 0x59e0dd8b4102ce 0x1a43808b250e81 0x59c143818780ba) (w 0x1dbc43181679682 0x7f42f9416782ce 0x7f608187328377 0x1f7a161c4970e65))) (q (q (w 0x7422a42df89e6 0x1736165878687bf 0x17ce29a89ad0fbd 0x1ccc25b85550c1d) (w 0x125e2c9859f092e 0x6940b387a50b99 0x6940b387a50ede 0x14841cc84d482cf)) (q (w 0x193625b88d68b9b 0x179c1be852d103d 0x224e25d882690c7 0x225e447874b160d) (w 0x235e3a187fd0fe9 0xd324d6c53509e5 0xebc514434d832a 0x7142ba84d49453))))) (q (q (q (q (w 0x2c6e034816f073a 0x2d0609885570c1d 0x2d0e0b7839d09a9 0xf225a2c0ff0f95) (w 0x11c046800f0732 0x2bb2023c7cb14a6 0x23d4555408d90fe 0x2004523829704ee)) (q (w 0x1bac37186a70caa 0x76214bc25b05f6 0x2bb2529c6b90caa 0x2aae37586e30caa) (w 0x2cea576c2391515 0xe744d94b4788fe 0x38437849b382de 0x1b4c09b842a8de3))) (q (q (w 0x1fc44e384c1097e 0x2c6a215c43909ca 0x13063c382b101e6 0x9140b580710389) (w 0x9163d082bd07b2 0x1f2414bc2970fe9 0xbec32880bb0172 0xfac44b84508da7)) (q (w 0x1c1421584bf07d2 0x364555808d0dea 0x1f240d286d30857 0xbec32880b90aba) (w 0x59c12d84390942 0x193419281d48da7 0x6441dd85cd15de 0x150c38f8303036e)))) (q (q (q (w 0x295436987df0b52 0x1ed432880b70276 0x12843c384c1048a 0x18ec3ed863505f6) (w 0xd740b387a10fd6 0x235c0834191968e 0x1912260c4a1036f 0x41c01d8749153a)) (q (w 0x128417d84390266 0x1304083881b0c6b 0x1c1609b89a08c8b 0x18d617d86350981) (w 0x64444bc4850ef9 0x38c3c548d7968e 0xf4c1fa83b89343 0xe745a18a13081a))) (q (q (w 0x3a4380816f00d2 0x268427b80e301ce 0x35415f845f0982 0x4ec55843b985f6) (w 0xfe4032840c8983 0x9b426984d1071a 0x6424d0ca650b3a 0xe743804a65890a)) (q (w 0x1cb42ce826d09a6 0xf640b58357107a 0x18d4532878b0ed6 0x235c1dc82bf0522) (w 0x1df21dcc1670322 0x8140d148d7904e 0x2bbe0e281c10347 0x194405c80bb052d))))))) (q (q (q (q (q (q (w 0x18d631a87b69693 0xe43dbca530eb5 0x289c4e9832f13ea 0xbec32880b904b6) (w 0xbec5a44a278942 0x59c5a5c4a11693 0x223c2db8854969b 0x3644e38a690f7e)) (q (w 0x10e42128421169a 0xbec32880bb0172 0x12fa42ac1670942 0x3640468b4d8dea) (w 0x2e412d81a51086 0x59c25082fb0ca2 0x18643c2885590aa 0x12143b88a270f16))) (q (q (w 0x6941dc87751056 0x1e220c8c19102ce 0x1d4a0c8c19114ca 0x1ba41bc43b993a2) (w 0x2236576888d0482 0x49659981250235 0x289e12083731661 0x9041b98af50239)) (q (w 0xb441a1888c86e7 0x1fcc17887ae911b 0x1d6442787af8bae 0x4d437188f11002) (w 0x18cc4cc87f5049e 0x69421c85ef0b6a 0x1fac25087b90976 0x202e126880a94cb)))) (q (q (q (w 0xadc3d082f11179 0x1c40788982856f 0x1fb430f87870562 0x6443dc80d514ca) (w 0x1141c640f19056 0x144c0e084d51686 0x22f613e85d902be 0x21d645e82f110e9)) (q (w 0x223c40c874b0f5d 0x295405b84530daa 0x93c0a585b50872 0x128425d87ed0c66) (w 0xadc32847af8fd6 0x1ee40a18a55016e 0x12ec3c381a5109e 0x21d215bc7eb0942))) (q (q (w 0x1e84098812d0152 0xe643f340a9816e 0x2a43268461097e 0xadc3da825b00e2) (w 0x19543fe86f50e96 0x1b7c36a883f111e 0x50c52a80b708a6 0x1fac25084390696)) (q (w 0x213c3c387af0c3e 0x59c41580f1034a 0x146a054c1910f72 0x12143b940f19542) (w 0x1ebe0c880a9056f 0x18bc3ce81431119 0x1f9e317878501c6 0x107c214880b0eb9))))) (q (q (q (q (w 0x1c044cc8843026a 0x10e42a080e301ce 0x1e2a2a0c0d50942 0x24d43bf480b890a) (w 0x1dac3c5834d0b6a 0x1fd44788759090a 0x268243ac61b05a2 0xaa4120837903d2)) (q (w 0xd0c0a18a711516 0x22362d3862f05a2 0x67a45ec53d1261 0x10e42da897f0abe) (w 0x22343d749838942 0x2ec534488d8152 0x20fc55484530172 0x204c1d387530076))) (q (q (w 0xd342da877f126a 0x21d4446876b0f16 0x59c21c87e70a82 0x2a43d7861b05a2) (w 0x150641584a10eea 0x1a2a3f3c4850f09 0x10a452381390cda 0x210c19a83330dc6)) (q (w 0x21d63a887f51332 0x1bd428a883f1575 0x12fa446c4bf100a 0x20fc40c86f51306) (w 0x128421c84530daa 0x260e24280a8926b 0x96c250843910e9 0x1fbc29b8a4890eb)))) (q (q (q (w 0x10e42148139015a 0x1b1c334888d0942 0x21d406c89c70c82 0x16d449a80b90176) (w 0x1f9c4c187710f16 0x59c21c84a10a82 0x18bc30d882b0322 0x6463ba80a90f5e)) (q (w 0x6442a0c4850f11 0x1d644ac40a98152 0x64637388f10e12 0x16aa3d7c3511151) (w 0x16ae15e83d90396 0x1f241588017052d 0x38c3da86510172 0x59c17d84a101aa))) (q (q (w 0x206c08342978fd6 0xbec32287ec9037 0x6e42be46458942 0xc0c2a1871f077e) (w 0x4ec52a86d30fbe 0x9143da8651016e 0x12840b382fb0152 0x12fa122c2970fd6)) (q (w 0x1bd4181c6c7157a 0x364555808d138e 0x21543da408d9696 0x191412287e90b56) (w 0x2a43c3882b052e 0x1fac3dc87a10f92 0xd4c157424582ce 0x213c3d085da852f)))))) (q (q (q (q (q (w 0x93c2d5c35d034a 0x218418389ee8c8b 0x114c42084be860f 0x295406a88428da7) (w 0x9343b3814b0852 0x1fb449a85ab016e 0x1e1c1ae81a5109e 0x21bc0a183068b57)) (q (w 0x1fa459f85ab0f42 0x69442787870c8a 0x9141ae87eb0152 0xc1e218857e848b) (w 0x16ae0548a570489 0xf22322c47f0489 0x168c2d8471f874a 0x1dc431a884185aa))) (q (q (w 0x21542158b488c6b 0x194405c84850efe 0x225c250863504b6 0x91405481a50872) (w 0x10ae0b382fb0eea 0x1dc431ac2d50f55 0x194405c808c9087 0x225c250884304b6)) (q (w 0x69421c842b09ae 0xbec3ba82450152 0x2362d5864502ce 0x23604682b70489) (w 0x234215c5410489 0x55c0ac81bc811b 0x1cf41e081c28b57 0x16ac2ed4645832a)))) (q (q (q (w 0x91404682d1049e 0x2aa4533473d8152 0x1d4c1d389c7107e 0x21d4528881301b2) (w 0x2ec24287710efe 0x295c3d587e7126a 0x2a40b384390b6a 0x91404682d106ba)) (q (w 0x1cf6415873d0eea 0x1cf42d885a31015 0x91404682d10152 0xe9c540408d8856) (w 0x3943e540a98756 0x4ec52a8ab10182 0x93443b40e581c6 0x12fc20f84290ece))) (q (q (w 0x37406481250932 0x4960a587a10562 0x2c6c39c89d30f69 0x3542f787b90c72) (w 0xc6c09287e8848b 0x1ff437982450c52 0x224c3ed80d50fea 0x11444ad88f2824b)) (q (w 0x2c9a122c4990952 0x137c16f442b90fe 0x17dc0bd83a50a6a 0x1d4c14a82df88d2) (w 0x2dc215869f0dc6 0x36406b813b14aa 0x1ed412d832f13a6 0x1f2421c87b901ca))))) (q (q (q (q (w 0x295455884708e7b 0x2041b944718296 0x106425c83d70952 0xdb45138af510be) (w 0xc6c57c8241049a 0x117c238814b1562 0x1cf4040c5ef0f42 0x2340b38893024a)) (q (w 0x1334577412580e2 0xe740b7836d89a6 0x1c407182b101c2 0x4dc119836686e7) (w 0x20c1df804e88e3 0x5ec2388767021e 0x20f239ec13b11ba 0x14b40b584d10b3a))) (q (q (w 0x1b221ecc7a107b2 0x11542298003093e 0x19ba364c83f0856 0x59424d80fd0cca) (w 0x35c05282f905e6 0x9e413d84530006 0x96c43f883f0856 0x13744f8466f8872)) (q (w 0xbe411585bf0ad2 0x17ac434865d0a26 0x13762e78499093e 0x107c214810f0ecd) (w 0x12fc24d84dc8b7f 0xe940c788df0b7e 0x1c6423487f10652 0x1b8c37a87230e7a)))) (q (q (q (w 0x69433786b30d3e 0x96c2e087a10f92 0x25243ef8035016e 0x2ac452a80c10f96) (w 0x59c03883d90f6a 0x184c3f483730872 0x173c3dd86150fb6 0x4ec09287ed011a)) (q (w 0x26b43ef41258f0e 0x1d5c3938a72831f 0xcbc47d8153147e 0x17ca1b9c6410cea) (w 0x268c26ec5f702f6 0x1b8c3a988fb08d2 0x15ba2dfc42b0d3e 0x146411586db0e4e))) (q (q (w 0x1efc1e8868708a2 0x2e44e3864314c6 0x29cc17983d18176 0x1efc12d829514a6) (w 0x1b6c39386df0d4e 0x14664e38a6308a2 0x1464194832d07a1 0x90c11b81d48a33)) (q (w 0x1d9c0bd81bf046f 0x6fe3d08471052a 0x1d9c0b5894f03a9 0x17ce3d08471037e) (w 0x1144234849f15b1 0x1a9c41f88f10eb6 0x185621c869f0d4a 0x197609b884b08e1)))))))) (q (q (q (q (q (q (q (w 0x1e84300898f03f9 0x7f64b6813b00e2 0x2112300c4290cb9 0x10bc04487af14b2) (w 0x18043b381fd096e 0x1c43d081e101aa 0x137c0a9465d8276 0x1ff440c84690bee)) (q (w 0xb9c4ad804689bf 0x7d42e180ff0972 0x2ca42f5811b080a 0xbc417c849914c6) (w 0x1a4436a81d908a2 0x185447d84df0d62 0x35421c84bb0f92 0x117c12d81e101b2))) (q (q (w 0x23ea023c7ed0a3e 0x1bf437986a709be 0x113c31e83e9097e 0x147c3f68b43008e) (w 0x271c05b81a50c26 0x36432086750c92 0x1f2405d825b03c2 0x197431c40478172)) (q (w 0x4ec25d80470fd2 0x15ba023c0b704b6 0x8ac13b81df156a 0x271c321868705f2) (w 0x1bac32a80bb0172 0x1b9c39386e3107e 0x15440fe809083b3 0x13d427883af0bfa)))) (q (q (q (w 0x6243ef85a9099a 0xa640bd81d9006a 0x1f243fa86eb0d4e 0xcb419483270276) (w 0x1fb430980f30fd2 0x2dc1678047065e 0x213c44082bd04b6 0x4944158167034a)) (q (w 0x162a048c08d0f0e 0x102c344856d0e4e 0x1efc36883d10fe2 0x271c04685cf0872) (w 0x190c343822b000a 0x160b380bb0172 0x14d40fe84b70839 0x160409b84e30ece))) (q (q (w 0x1ae4381868506d2 0x10ec49886df0daa 0x3cc00283cf0936 0x199c07d8293016e) (w 0x1a1c11582f90872 0xe9405d80b90c86 0x24406c81d908d2 0xcbc3f686130fd2)) (q (w 0xaf40238329065a 0x96c415808d059e 0x59c3e481a5109e 0x163c381251102) (w 0xf3421283e315cd 0x14227863d0796 0x271c32186870456 0x184c3f4809101b2))))) (q (q (q (q (w 0xca4197832d0fda 0x59c05c80bb008e 0x213c16787c9011a 0x49444082bd034a) (w 0x23ea002c82b0f0e 0x1a7c371875305be 0x274c19780d90cde 0x1f2404686130fda)) (q (w 0x1e1c44081671056 0x140d28125109e 0x11a40bd8a4c8123 0x1a7c3718083052a) (w 0x304064866f0f96 0x197406a80d90ece 0x1f240d281e10c02 0x2a920ecc25b00e2))) (q (q (w 0xbe41b0868d14fa 0x10bc0fe422b8872 0x107c26181370ece 0x27541ca83c901ea) (w 0x11a406a83a50456 0x1f2437186f50fea 0xca412d843900e2 0x27b207ac881065a)) (q (w 0x9e413d800105f2 0xcb407a887f0cde 0x1fa431c81d90652 0x20ac25d80050122) (w 0xb3c427888104b6 0x59c0d28787024a 0x243a002c7c9011a 0x29d2048c1890756)))) (q (q (q (w 0x25b207ac329065a 0x18541b941258a9e 0x69424d844f0f7e 0x271c19780bb0172) (w 0x12b44c7418982ce 0x150c53f864c83b3 0x1d1a0fec5c113c2 0x207c57b42938652)) (q (w 0x50c4f783190612 0x16442aa82c28613 0x237c1ac86090c16 0x1e842f285e90a56) (w 0xe741b642c38b82 0x7521b6c16f00ca 0x27643d788df1606 0x220407287b4879b))) (q (q (w 0xb7c45643cf8f0e 0x10ac34f86e30ea6 0x1f2421c8a55016e 0xb7e197813b04b6) (w 0x16cc17887b710b1 0xcbc12d881110ce 0x268c0c484be87a3 0x296437e875b083e)) (q (w 0x69417888df14a6 0x4ec3d087c9011a 0x274c06b80d904b6 0x20ac300876700d6) (w 0x1e1c1e7832f02ce 0x7542178a5887c7 0x17142e1852d0e66 0x7641f185e90bda)))))) (q (q (q (q (q (w 0x1ac09d87a1016e 0xf443f486010ece 0x144e980d901ae 0x20ac0d2808d0f92) (w 0x1e1c1e7832f02ce 0x6941e887e90b7e 0x10e400287c9011a 0x35c06c832f04b6)) (q (w 0xf8e1e7816713a6 0xc3c46f81230af1 0x25c4091840e8877 0x122a207c51f0876) (w 0x268c28c87530b76 0xb6c3ef839501f6 0x10440ea84f30792 0xb9c03a81b9082e))) (q (q (w 0x10bc52c8097013a 0x69405d86430cce 0x4ec148835d0f92 0x36406b82df0bde) (w 0x101424c89d301aa 0x1d9c044878700d6 0x1420787e90c02 0x12a4399832f0f42)) (q (w 0x10e404683e3095a 0x3ee41583cf02ce 0x226425f84250b79 0x206437a82f90373) (w 0x1b7c36a883f14a6 0x103c3f480fb08a6 0x126425684a90e66 0xcbc06c80d707c6)))) (q (q (q (w 0x1f2404681a513a6 0xf3c12d80050f42 0x3ee21c81671056 0xb0c2f2852b0c99) (w 0x26cc30442c38b82 0x35415881e1064e 0xb0c256864d079a 0x4ec07d87ed0b82)) (q (w 0x2340b383cf04b6 0x3ee3c380050f42 0x3ec3dc884f0611 0x1e8404681a50f0e) (w 0x8c3c74005800a 0x1acc011c87f107e 0x2ba42f240fb86d2 0x225a16dc52b0732))) (q (q (w 0xb7e002808d0c46 0x1d921e7c6111015 0x25644f9815b069a 0x1d64373870901c6) (w 0x39c3fc43e391e2 0xd340ca8a8d0ebe 0x2bfc38044118ed6 0x2abc07480e702f6)) (q (w 0x1bc208877f0322 0x188430883e30eba 0x1c2405b808d000a 0x1fd447887590dce) (w 0x1431087e68823 0x1214002443b811a 0x1dc415f84108917 0x1421d86570916))))) (q (q (q (q (w 0x1fd43fe86f305be 0x2340028625056e 0xf8c37986568823 0x2a7401d84610ffa) (w 0x130e16a80b70872 0xb5426189f30ec1 0x1bcc32b80d5016e 0x2a7401d84610ffa)) (q (w 0xafc1a644c38872 0x1dfc3b58771069b 0x1c243ac8aaf0986 0xe423086e711e2) (w 0x10e43f38a9d0076 0x23400286210c22 0x104406a816705be 0x2340028625056e))) (q (q (w 0x90c3b486fe8823 0xd343b284c10182 0x6440ad83e315da 0x1dfa0adc2bf01c6) (w 0x2884509817b155e 0x1c040308095005a 0x1dac15f80e901ce 0x6443bf4061827a)) (q (w 0x56c3ae8061123a 0x1d643738709057e 0x12143b8406191e2 0x10ec32b8061012b) (w 0x23400286210c22 0x1bcc16f89210932 0xadc20887f50ffa 0x18604680050c4a)))) (q (q (q (w 0x10a411989010cad 0x2a0c07f811c82b7 0x27c0b4842f0e02 0x1d41218055038a) (w 0x56c3ae813d00de 0x2bb43bf83230a6e 0xafc245876b069a 0xb7c002808d0c22)) (q (w 0x1431087e7012a 0xadc03080d5011a 0x202c04680050c4a 0x156002808d0c22) (w 0x1bac3538a05056d 0x23400286250fea 0x1d4a030c16700aa 0x10e44d1811d8856))) (q (q (w 0x54a0adc32f04b6 0x114430a86d51032 0x12fa0a9c32f0872 0x12243df83730f7a) (w 0x54c1ca8b130f06 0x271c0d2877f0312 0x2ec0a9c6490cee 0x76406b877501b2)) (q (w 0x1d74030813d00de 0x1431087850c02 0xb7c05b8055065e 0x234245876b02ce) (w 0xbcc38c868a82d3 0x1d6c52986a705f2 0x19240b481899346 0x96c3ba81a50176))))))) (q (q (q (q (q (q (w 0x59c03080d701b2 0x122c3c28055065e 0x5a604680050c42 0x40c08d85e1137d) (w 0x4f43b581d90f06 0xd360378b131506 0x10ac4e287530ff5 0x56c3bf83738eea)) (q (w 0xcbc245878502d2 0x23400286210872 0x59c12d877505be 0x15403080d701b2) (w 0x2340028625056e 0x1404686111016 0x103c54183d080ab 0x1dc44e980d900c3))) (q (q (w 0x122c3b587850f9a 0x154002808d034a 0x5a60b387750172 0x2ec4e980d902a5) (w 0x1bc0ec80b90eea 0xcbc300875d027a 0x144158a570ee2 0x1dac05b816900aa)) (q (w 0x62404681670916 0xcbc4e980d90c92 0x122c52b877104b6 0x2e405d877502d2) (w 0x1540028167034a 0x5a621586e282a7 0x1404a87cd0fcd 0x12143bf41d9811a)))) (q (q (q (w 0x10e41e8c37305bf 0x35c06c832f04b6 0x2b3423443e393a6 0x1a7c371875311f6) (w 0x1dd40a981a50cde 0x20ac4e980d9065e 0x7641f181d902ce 0x54c00281671056)) (q (w 0x1452b809483b3 0x56c1e843e380aa 0x20ac4e980d901ae 0xf8c12d832f0eea) (w 0x59c21c815303b2 0x54e002880b000a 0x264a0adc4b712cd 0x56a058c0b101fe))) (q (q (w 0x17a42f38a830a5a 0x56e3b585c111be 0x12dc3c18a8305b5 0x56c1ac89c9096a) (w 0x54c420815b8b46 0x23602a8005011a 0xc6c09f881f06f9 0x163c3c681538ed6)) (q (w 0x213c24287730b62 0x1db202ac055034a 0x127c2294167890a 0x275434c88cd111e) (w 0x76612d843904f2 0x6bc0a8c16302a1 0x764178837b0436 0x19ec54783270666))))) (q (q (q (q (w 0x35c06c842b0d3e 0x7660c1825b0872 0x16c42c6899b02a5 0x1a7454741538636) (w 0xdf402883270366 0x229c0a580f90436 0x76405b831b02a6 0x59c0c1853101aa)) (q (w 0x76612d87750872 0x20aa048c0d90121 0x1e420ecc05503b2 0x5421bdc37d040e) (w 0x1b7c36a86a704c2 0xf46443845284c3 0x9ec0b18adf04c1 0x96c36f865504f2))) (q (q (w 0x12143d5877e84c3 0x101c3c241d983b2 0x17b436285270a26 0x126424d849f0636) (w 0x223c2308453074a 0x1a5c34c87fd0e4e 0x1dac3ba84390d22 0x58c56343e38efe)) (q (w 0x3641f1827b04c2 0x96c3ba843901ae 0x1dfc2d2882b109e 0x134a1f1c1d905a6) (w 0x17a40af83950b2a 0x20fc18d827b08aa 0x126437586e30caa 0x10e41f189210fea)))) (q (q (q (w 0x207c09643e384b6 0x12a429684170162 0x1dac2f485e71506 0x1e42208c13f0636) (w 0xdfc108843b9506 0x24c41938937080a 0x1d4c23085f9074a 0x10442d9868f0dc6)) (q (w 0x1a244e284cd0a6a 0x35406c89c7027e 0x1dd421c845f089a 0x20ac3b5825b0522) (w 0x2e405d877f0b4a 0x13d2244c2710636 0xebc21d448b875e 0xdfc4e289370416))) (q (q (w 0x14c4193817b027e 0xf8c18d848903c2 0x1dac12d84391056 0xf8e0ec82d30efe) (w 0x13bc0bd83a5121d 0x76c13b443b89e2 0x1954547833302a2 0x76e12d86a70d06)) (q (w 0x10e424c8ae308a1 0x2abc3c244898eea 0x1c343ad8489146e 0x14c40ed86df0dfa) (w 0x1aa413881830b9e 0x2443ba80bb0c7e 0x20ac05c843904b6 0x6ac44783de8913)))))) (q (q (q (q (q (w 0x9ec0d781b10d32 0x19ec547833302a2 0x96c3ba842b0d3e 0x35c29841ab8306) (w 0x96c04884890356 0xb4c1f181830872 0x76602a81d9109e 0x154c20b841b05cd)) (q (w 0x85c458893685cf 0x112c108821507bf 0x7660ec82b687c7 0x2562244c6d90ee1) (w 0x1c0c40c846301aa 0xec45e44c18ffa 0x137e0a58adc8987 0x121424445198636))) (q (q (w 0x20520ecc2b703b2 0x27ac19f44898b82 0x2a0c24484170c12 0x17043b5831b105a) (w 0x12140ec878b0b46 0x181c20b879683b3 0x76415b44898b82 0x8c409a890283b3)) (q (w 0x1e1410c88630eba 0x250c24c85131056 0x283c2c6886d0bce 0x1db43b782c7062a) (w 0x1b9440f42198ed6 0x862293c37d0706 0xadc0ec8055090a 0x76617383e280ab)))) (q (q (q (w 0x15602a8625056d 0xf0c51982490afd 0x147c26684cf09a2 0x2b042f442198c4a) (w 0x248447884990eb2 0xc6451943e38fea 0x147c4a184cf09a2 0x162e07f87f68af3)) (q (w 0x115207ec66501f9 0x2c0c4b345bb9182 0x16fe3cb83591192 0xcfa07ec0fd0d79) (w 0x229c42b837d03ce 0x12143c045f98296 0x13ca02ac0550c0f 0x864514460b8a8a))) (q (q (w 0x4fc1bf8937138a 0x5ec0c183270efe 0x17bc21c853103c2 0xaec3b882d10eda) (w 0x283c2d882d30636 0x1b3c4af42198c4a 0x104434485350b66 0x283c3bf84cd138a)) (q (w 0x18942d882d30576 0x24b41e1857e8c2b 0x147c4b88a45099e 0x185427c87850c7b) (w 0x86406a80d9138e 0x117c22684390636 0x1dac168876d0eea 0xb4c15d877104b6))))) (q (q (q (q (w 0x104210cc6250b62 0x10ac3a985f10b66 0x113406a80d901ae 0x96c3ba843908be) (w 0x1dc429a877f099a 0x104418d83e28823 0x283c3bf89c50a6a 0x18942d882d30576)) (q (w 0x9ea208c0550432 0x1b7c199865502a2 0x126434f8453151e 0x1e1406b8a370856) (w 0x60c27c80910a62 0x1dc412d82190822 0xb4450784390eda 0x16c416982bb0eea))) (q (q (w 0x283c3b780550c4a 0x86631285b105a6 0x864312815b0f15 0xadc31285b105a6) (w 0x104620b8b388433 0x112a1efc19907bd 0x8e41ef84118822 0x86610c882a87bf)) (q (w 0x1e1230ac5a505bd 0xb4c42784f90af2 0x163c2c682c705a2 0x18940a942d38c4a) (w 0x15430a82d3090a 0x28d44a140558432 0x181c02a82b682a7 0x24b42a2857c80ab)))) (q (w 0x170c2e2873312b6 0x28a427a42198f42 0x14c4193817b06fe 0x10e421d85ef03c2) (w 0x3c3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9150346227178059522133),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(17,8457975279314839623995480422367238),(21,108313439240333),(25,76171181955672715442585733),(32,1108012517093875847),(35,12907272239035543880945610848116823073595257633402585319120917),(36,1121500773102297223),(42,1139547600761561152),(48,191585055290346256420116272477582400307562996610252806),(61,1121527164602957921),(64,2865990164977120670396446754878707638341722199),(70,6235476935654773530689),(72,3800421137435417001991),(74,16711598134),(76,7674638263315078430856),(82,126033542186047456325828627),(84,2150190460839210870385628521054212),(86,3579082729299630407712),(88,5071211535724598565611629631144091),(90,945853788350218387),(94,234198726703366148),(114,1116993874939945113),(118,103366442524819),(120,33853944816841031409844268),(122,2150098845719631841347876782391300),(123,999903583297282190),(125,115709630678875857147204843247051011670022),(126,178676679786523),(131,1711437685778513980),(135,5213210680429446585334547084279943),(142,7768373352790682798054427219607558),(145,1085469776657326242),(146,9408979024653078814941),(153,38388006895679902000398401),(163,58337681405932864185581713),(164,936832844864536709),(168,421971238626495623837783361260723659489286),(169,633901773896662860166164021416),(170,26374619235),(173,1153061709319970968),(178,1315075283132653572),(179,16711483432),(180,6957076968644615981096537168166918),(184,101167217877125),(188,810742502202318980),(195,828761848581128329),(196,302320292608005321422212973146912309352967635988529158),(197,178125984538628),(199,1117001570380013670),(200,849282484289657082271209685095),(207,37783433354950489835978772),(208,1035923583082487942),(209,1035927981732978822),(211,1072075721353374567144484126761),(213,1416241617112322291263700738147188436442955782),(219,38388006873161903863463958),(220,37729270935075527336441847983405903429818034667564),(221,14093884496541143916583),(223,29233489699714846575266898198035719295822484398130),(228,38085074315869460290191404),(232,77380144857956366622785709),(234,102266259734690),(236,345768261881412394424243233629912125669526),(237,324037933063315256461786560199223658925810441661857798),(238,61147003104704681136571173945312116802),(240,191584415872313952212476335663812683535634359000645654),(247,8191345248616261517459),(251,402911936814960922834865905627892243546116),(253,1396146124410445839),(254,9445881522749135790311),(255,999883789940473998),(257,125732343802867218601263118),(265,38387564232378273640202288),(268,633901773933587876260089528513),(270,14905446628855839596585),(271,310776963000320006),(275,139104395755684),(276,14610330271413866733609),(277,263407994123709836569767681845810372099719854280785940),(278,11806353092076256960529),(280,1080947483116707881),(283,837766848812695697),(284,105015642783906),(290,6896645737863739488716079657295954),(302,51177427936563469212387987541813526534),(304,3802449937406207035343102894352375037837852678),(305,1396163716931960851),(311,1121500773102297238),(323,1139511872942579848),(329,14905446628856175190060),(331,9076622340865188479126),(333,1396198901773951014),(338,855785096552431766),(342,5172628522808001532572920202862724),(344,136349710737540),(347,16711680064),(353,1153061709319962844),(365,140754468700365),(366,72544367756494956485935258),(367,16711991398),(369,9298023808193998979227),(371,628945781798023266483953729686),(373,140754199961781),(374,1108009767241474203),(378,1711436585125814331),(382,4612194975767178092576),(384,12655038453846815596582),(385,8276094731444459590425585923014662),(387,1153054011597365424),(388,77380587377133458709299353),(389,103915996954786),(392,77380144655275690485457056),(399,1148557009375109293),(402,1148553160883421371),(411,208915598762076),(412,115464148397858562643484718),(413,869299743725289634),(415,1148524020670759074),(416,824242304827048068),(420,38386973855492675073212436),(422,636377653274054647093161787537),(423,1148522920622260386),(426,9445881521099733065791),(429,1842008532686258180),(434,3579082717203660242976),(438,6789221567176297726085),(441,2776757219227559565553122722912777966947811334),(445,5192923322692747399744548676845728),(453,138554573168781),(454,887298196832829572),(455,896305396087570564),(456,981902380739747986),(457,124804368744580),(459,1468229558850871302),(470,15053047628335000698926),(476,1724929240522702916),(478,129755728085129),(486,77380661434346621440884886),(487,141304224751742),(488,27808430166953311500271636),(490,923326993851793540),(492,77078356169927781860581526),(493,932334193106534532),(495,2832533601332530335123400569855702239414583446),(496,986377388634980484),(497,5192923313018905521275682194374676),(498,119860593524899),(502,2150175606465360032563105712234502),(504,1639378441399410732),(509,923346238124064922),(515,13577312604388730724423),(516,314474552673922235021151223861),(518,76171182140342292813521032),(519,9445872508950059229346),(520,5152326322786451284240528326262934),(522,569517103277352646072343863432),(526,1071978770998018193),(533,8457975279314839592468633763332102),(541,4990062091780815168226278605471766),(542,262468981064678267941168398340),(546,9076816018191838306482),(549,1144046262788145326),(555,1531305793096949828),(564,188022327517254),(567,16710811732),(568,11806425167262682431505),(571,74357719596911461265621142),(580,9445881522749001294014),(581,1108012517094449318),(584,4612235510914415558688),(585,1153054011731607725),(587,631424987049845819162869784751),(594,119688268305299409180672066),(608,8377090783555639134359324038193234),(609,2576145827664095589672283432697860),(612,49570570839711810090344468),(613,954843394345042004),(622,115461565930270878656348199),(623,9445602263833815474329),(626,108211478896886720403791879),(627,314470925970277389026028208166),(629,1148555905367113890),(630,131404995559591),(633,130857387475110),(635,140204444623032),(646,1585335794821406752),(647,1144046262788087982),(648,1144052860663316666),(652,9445872482560236773529),(653,1639371844329504812),(654,243207025671061508),(658,77380587633869975966884002),(659,633901771793495316392702132384),(664,3210102794234831880214),(665,1135039063399170220),(672,16913473660),(683,131957436235919),(684,1144045712428294318),(685,140200014946457),(689,2576145823432301881751466660053024),(691,2619734925730520383492),(705,115465033918162784439902287),(707,130857387352239),(709,779213455983018131),(725,101166882300067),(733,12544848943885073399828),(734,562167573939998182885985502073618254250028),(735,77380661434359819607122082),(742,16174915748),(749,1153027619828400290),(761,16071280927896885978541214470705856126287724822101149306249266),(764,633902378470036932749797114009),(768,508960088569397265),(770,633902378359595187678180262094),(771,2039915),(773,1085494517682454694),(774,131401304367238),(790,1121528813870391480),(794,1153058409308037273),(798,9445872508949119860898),(799,1751936540138848260),(800,1769950938648330244),(801,1787965337157812228),(802,8523413676736950698153),(803,1751958533056086060),(804,1823994134176776196),(805,7748447747163028619411),(806,140204377366732),(807,1878051627853299732),(808,4612100396326377136148),(809,3579082717203525926944),(810,3547445),(811,1585329197751476241),(816,2435213424755130548228),(817,3350807),(822,3318049),(823,567607106678354354435915993485021861281798),(824,3456759799952514301659015063176339587286056964),(830,1337604827483865120),(831,3481897),(833,3547433),(835,1783483730447679532),(836,27381252195),(837,1819512527466643500),(838,1842030525603495980),(841,1337602078235050020),(842,11400650838089163833364),(845,3456759802610970310560007358970267057571020804),(846,2548009),(848,3137847),(851,3547447),(854,1711436584052031547),(858,74355727132377067843403924),(859,3579082728200118468628),(860,3547457),(861,77378373727311667563593878),(863,4132561606656395673604),(865,3187015),(866,262474119257666047147430658054),(868,4649849669735924479149731875783639147676336134),(869,2271904730338006202848682145497134),(870,14610298737421724516418),(873,3579082728200118861844),(875,2793793),(878,15839297573),(880,2810153),(884,106115557081250),(886,1080944183911415920),(887,963850593599782998),(888,819739254955474998),(892,7121298999747529801873),(893,106115020243097),(896,83572682702980),(897,3383655),(898,34156139369260889183625233),(899,279807698323500495343442067494),(900,3481959),(908,11437445232199360462895),(909,38387195193895315315286057),(910,1008886589873487968),(911,114362363740231),(914,77378373727311667630719136),(915,3481969),(916,9334881263145614327961),(917,9408965514403885097150),(918,855785096552456327),(919,8523251547150365327510),(920,37783101318059662709923844),(921,136354073264332),(922,113260906021007),(923,7268841412844082880644),(924,1116993323170717828),(925,1040455772025577638),(926,16071280929394103352041353992277026510868548598214221590093877),(927,14130777965447109599254),(928,828761848581095571),(930,15385147558010427047996),(935,3137877),(936,4685864854623212724246),(943,9372026980360896495785),(945,633883637721715641268445642897),(954,67),(955,7563957791725995524232),(961,119860593524888),(966,139103388934313),(967,15384967400829514850324),(970,2914896348305489444868),(971,9445881522749001416894),(973,869296994543485073),(975,1148554810352263394),(978,101715093651496),(979,101715093749800),(981,140754200355000),(983,1148539963320828054),(989,141295700901952),(991,123314603042287727034376258),(992,9408686253839297642658),(993,11806425149670160670752),(994,1657386792460812336),(995,9408839390520346411162),(997,136349240836228),(998,1139547611097129129),(999,981901280825409620),(1003,981902380337037398),(1008,136905774579814),(1009,1080983771162443888),(1011,16712073328),(1015,4686036005155297206304),(1016,1540287703248683087),(1017,210015244755006),(1018,188022327517206),(1019,779213455983067284),(1022,3383639),(1023,3383607),(1024,3416445),(1025,3121505),(1026,4612235516962065317968),(1027,4612235516962065317920),(1028,11437229051169969717255),(1029,17047691390),(1030,37783433282889047305846804),(1031,130857387319462),(1032,1153060609606951132),(1033,38387896287281850008354886),(1035,12544348973408069525524),(1036,3383679),(1037,4686035995257544867895),(1038,846776246486589580),(1039,106115691282594),(1040,1253460),(1041,16711352404),(1042,84),(1043,1253472),(1044,16711352416),(1045,96),(1046,1148557007965921468),(1047,77380144655277889709949088),(1048,2810197),(1049,414379000178720788),(1050,115463779539564121110781972),(1051,101716973527080),(1052,3121461),(1053,1148519072331514006),(1054,1148519072331612310),(1055,3416405),(1059,3514721),(1060,1445708812874547232),(1061,176478126473248),(1062,19647258416744840497987604),(1063,12415664168),(1064,3449173),(1065,14094852773213029195798),(1067,1153061709319864508),(1068,1720444884831707191),(1069,4685968426419525910560),(1070,1400655222401269792),(1071,855768601864618126),(1072,869296994543542434),(1073,633901773896446660992952451232),(1074,210015244632155),(1076,262470492037476332793191841836),(1077,824258249557745797),(1080,9408695262688423854230),(1081,3449175),(1083,1117007068609527953),(1084,140754468692149),(1085,9408924951217557602464),(1086,7637744768020833730696),(1087,3416373),(1088,101716168220726),(1089,1139547611097309365),(1090,5192923331761277002917761473871892),(1092,1253462),(1093,1139511873076895892),(1095,3514709),(1096,140204713124024),(1098,8892199939422498881672),(1099,16711942240),(1101,13154230309),(1102,1139541010336301218),(1103,12987016787981436035104),(1104,140204712927413),(1105,115465033918148489312133142),(1106,8892199939422498898056),(1107,9445872482560236716185),(1109,1441240395807162416),(1110,11437553318590417354790),(1111,3121473),(1112,628941247698974383220416757902),(1113,15168348324),(1114,11806208974137992675345),(1115,67102209108169743096004750),(1116,1396149973305188390),(1117,4686022467965317169190),(1119,101167352160429),(1121,15167496261),(1122,1135039062660972740),(1123,1153061705292939440),(1124,1139514621721690274),(1125,9482761497897508184233),(1127,15385147574503101579341),(1128,1878069772278267964),(1129,1589839396126556220),(1130,1387141674270367780),(1131,1835104),(1132,1035947774888738918),(1133,139103389196484),(1134,1396149973036736550),(1135,139100905914530),(1136,4686022487209253781536),(1137,7305698874393304825991),(1138,9224412492627606724791),(1139,51177427995990032112928328846229807124),(1140,210562987032656),(1141,9076667380160534036630),(1142,3579082729299831422996),(1143,1040433780048076967),(1144,3514711),(1145,114362497957957),(1146,1711436584052072507),(1147,869298644079460514),(1148,188029843726421),(1149,11437553318590417379366),(1150,58337607600936672474448025),(1151,1711436584052219964),(1154,828761849185280148),(1155,1153058410314866857),(1156,139103388934308),(1157,210015244238899),(1158,188029843726418),(1160,1153061709319823535),(1161,1396146124611698710),(1162,16175087821),(1163,124259109470341),(1164,1148555359906676919),(1165,990895282853150867),(1166,76775645023117014453264534),(1167,1121531563119272162),(1168,414379000178327572),(1169,990912327162527892),(1170,999903581149773966),(1171,1148550409084174512),(1172,15168282788),(1173,9408924972109419520162),(1174,1085473625552068770),(1175,25636626539),(1176,30830486412040401280090116),(1177,7674638264415596716168),(1178,38388006967742993730805780),(1180,8117414164280642797713),(1181,210015244214327),(1182,9445881516150925017278),(1183,1126004373065261234),(1184,1108012517093662791),(1185,1153060609606951100),(1186,9445881518900173889726),(1187,1022420481855627428),(1189,1022418282630906004),(1190,77380070868302694383476896),(1192,1085476375001964680),(1193,9076874545743393079471),(1194,9076622342514455814294),(1195,8523251547150365401238),(1197,136355616866513),(1198,1139516821281816738),(1200,108312969494662),(1201,1950163646374346784),(1202,74357461157846294518423702),(1203,77380661402821424854696098),(1204,9408947493957323702462),(1205,1531292598890307652),(1206,139104865722574),(1207,9335115471767049961634),(1208,1153060609002537147),(1209,4686035998008135876640),(1210,981897982156251301),(1211,9408961006405741690977),(1212,106115221594275),(1213,14020088513049064284205),(1214,911158025127214137753154674725),(1215,210015244755054),(1216,9445881521099734130863),(1218,1148554810150936802),(1219,14020088513050138124341),(1220,981902380739747991),(1221,841875700496606724906189234258),(1222,1724945734069534770),(1224,1035950524204638342),(1226,235304012070974),(1227,1153054009718317232),(1228,3579082729299630096406),(1230,1724948484660625468),(1231,9408979019154983493822),(1233,1720444884228038718),(1234,279807698175895011507852148768),(1235,37782510945686459863269398),(1236,9408924951217289167001),(1237,882806694182461588),(1239,1468229558783762438),(1240,7674638263316085088392),(1241,16577273989),(1242,846777897163530388),(1243,132506319233197),(1244,188574767890494),(1245,15839584420),(1246,1135039063399112876),(1247,15839584452),(1248,15385624957713340080188),(1249,1139547611433148600),(1250,136905171460193),(1251,15089819494550180372486),(1253,101167217918085),(1254,1126036811544150194),(1255,1387141674270367764),(1256,1878051627853299780),(1257,4685864854623414050838),(1259,1153061708514443439),(1261,1108016365720846543),(1262,140203236540623),(1263,1139511872942579733),(1264,9445881521099398504670),(1265,950367285595668612),(1266,139104060448961),(1267,1153061708514320574),(1268,9445872513899807908013),(1269,140204712665261),(1274,1720444885033033783),(1275,15385134050509878386741),(1276,1950087779065298964),(1277,1153058410314768537),(1278,1062973769558466741),(1279,6789163015433339699335),(1280,140204444229813),(1281,15503753380),(1282,11437553318590417379350),(1283,1135039063399170237),(1284,139103388967085),(1285,15680241429891399680048),(1286,8892253978219376681096),(1287,1153058410314866869),(1288,140204713058485),(1289,8523224525001905701000),(1290,140204713058524),(1291,9408708772936409096342),(1292,1022421581635739802),(1293,7268845915344198615188),(1294,136348636086288),(1295,98967322140813),(1296,828755251310133381),(1297,1860034478551121942),(1298,9408924944619749523601),(1301,1540287703248707663),(1302,8523251547150365376678),(1303,1148548762367180998),(1304,4686036004055785578528),(1305,887308094182588581),(1307,9335174030110164943016),(1308,127006882062505),(1309,136349710721158),(1310,15385147560759206117436),(1312,77380587633858430155210914),(1313,6789122479188201341073),(1315,15385147558008279416877),(1317,1135039062660710564),(1319,139103388999853),(1320,1720444885033427047),(1322,6789163015433339715732),(1323,140754199961769),(1325,1126004373065261239),(1326,4612122914324849532948),(1327,1153060609606910157),(1328,9076838540037729075375),(1329,123314344747336099095494722),(1332,462804790350056342200316504162916678811652),(1333,6789217066326187851929),(1334,1148555359436914863),(1335,26296571794562482562048004),(1338,262463237744553761983627837444),(1339,1085498366040055973),(1340,2435051291319650533380),(1341,6247145584145743035067464222392326),(1342,3579078224600491098132),(1345,139103053660312),(1346,1067474069577007252),(1347,9445800424966601416864),(1348,234199826416320516),(1349,75262642858011976906588310),(1350,130857387352233),(1351,11437445230550093045801),(1352,1062973768954380456),(1353,6789122479188201242757),(1354,1540278906819895315),(1355,56494056017969720086977077815275610133),(1356,15238406790591724052518),(1357,1711436585126027349),(1358,3136189716049103593478),(1359,18777597050402363529304283675741339692),(1361,111225861386504544165945392),(1362,1010265461698437987236273733664),(1363,14905541226988472623148),(1364,15385147574503235821645),(1366,13208422760010325221414),(1367,115465624213973144286584870),(1369,119989097627488584571437060),(1371,945856537129287827),(1372,119989023840511190087385094),(1375,1108012517094375463),(1377,9408708772937214402710),(1378,342311506039324676),(1379,841824919413288674461464182788),(1380,9076838540037124972679),(1381,855786744276238478),(1383,14093884465204995448865),(1384,139100503318681),(1385,10920940892388331790341),(1386,227056332455986),(1387,11363487112520941248532),(1389,243207025469734916),(1392,1711436585126035507),(1394,7121289988698641997972),(1396,16846258372),(1397,9335119953376042066052),(1398,9187302802008508219542),(1400,9445872506202152607909),(1401,1585329197751697425),(1404,58337607564904026493624456),(1405,633902378359595188227398795426),(1406,631425893485965109306351435924),(1408,1148522920823586978),(1410,7231862348606625349765),(1411,14020088505352482988085),(1412,114859316620739711664037924),(1413,14905446628856040955950),(1414,101167217795220),(1415,72544367756494956485935254),(1416,633902377990552182424973082774),(1418,17614096554156082120668584884350394414),(1419,828755250437603476),(1420,1116971880008917041),(1422,10625833546546344886305),(1423,1860043276791988303),(1424,42041825401551738299404656301013385364),(1425,1067465824917815432),(1426,99516004081798),(1429,3136266277794537988117),(1430,111225344837137533896097839),(1431,1474612),(1434,999887088273965119),(1435,74961075454363176883257360),(1437,2031841),(1438,9298239989223523713188),(1439,2031712),(1440,5172633493308612027649046307143830),(1442,136349844816004),(1443,225),(1446,228704928890960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7843f681251059 0x49618d84390876 0x1ff409c86f315e5 0x190423480ad0cd2) (w 0x7863ba84391262 0x14c449080b90302 0x782169c25b0872 0x78616980d901ae)) (q (w 0x2ec4e3877514c6 0x22c0ea42d38eea 0x1f41ea89250117 0x40c39984b900fe) (w 0x46c090810101fe 0x8644f4407d8f42 0x133c26883991466 0x114a10cc4cd0a3e))) (q (q (w 0x101416984b984c2 0x126425484ad0e66 0x143d487750872 0x814245457980aa) (w 0x207c0ea873306fe 0x17a429685c30b8a 0x35c2bc82db0bda 0x1e8418d812501b2)) (q (w 0x50c26687ad04b6 0x8643f482b90f6a 0x1e1c00287df058a 0x1234399412580aa) (w 0x257442b882d07fa 0x1e5c4cf84890aa2 0xcfe3d089eb067e 0x1f7c19f81250fd9)))) (q (q (q (w 0x177c090412580aa 0x122626984cf0052 0x122e15880ef073a 0x143c10bc2171161) (w 0x14c421d817b09ea 0x101403e443b88be 0x1e1c22f80b705a6 0x12ec00287a900fb)) (q (w 0xe9455f81b0891b 0x11542308163003a 0x98433d86e3158e 0x35c2bc848d0856) (w 0x10e4245843b01b2 0x143d487870eea 0x1fa425d84cd04b6 0x1543ef85cf0f76))) (q (q (w 0x185c1b5837706e2 0xb143d681250c52 0x1543c382b90f6a 0x82425880f6824b) (w 0x207c0ea873306fe 0x14ac29685c30b8a 0xc6c25589e50bd2 0x1f6c0a7862b0f42)) (q (w 0x1543c3812501ef 0xc0008578824b 0x15400287a903c2 0x12a439984050932) (w 0x17a43f4852b0003 0x163418d89430bce 0x1f7c09285a90fda 0xae43da82c50f5a))))) (q (q (q (q (w 0x1e1c07b80550f0e 0x12b400040f780aa 0x604298400180aa 0x14f44be414f81b2) (w 0x195439386c904f6 0x1bac37186e70936 0x53c3fa85311242 0x1b120c0c43904b6)) (q (w 0x118424f849b080e 0x984371872308a6 0x12340c080d70856 0x122c00085eb0a26) (w 0x53c3ba87ed0f0e 0x15400287a904b6 0xdc43f487db0872 0x3dc314862b06d6))) (q (q (w 0x16342c785a90286 0xae43d687b5024a 0x1543ef8787058a 0x4962d4833e81ef) (w 0x78618d837b114d 0x1e843c380010276 0x1fa409287ed01ee 0x143ef82710432)) (q (w 0x282419d433f80aa 0xcfc28c87b486ef 0xcfe02a80f70f0e 0x50c18a87a10a4d) (w 0x1e1c19f87ad06f7 0xe0a19fc05501ee 0x161a1bbc37d06ee 0xc644ae833b129a)))) (q (q (q (w 0x1aea18cc4cd06ee 0xcfc415437781c6 0x14f4210856c867f 0x248437382d30e4e) (w 0x10e412d814f0fea 0x35c24684b886ff 0x96c0a7837f01aa 0x1dd400287a90872)) (q (w 0xb4c3df8aa286ff 0x96c0a78775138e 0x230c22a44078872 0x20fc39384070302) (w 0x10e43fa86e30dce 0x740da41818eea 0x1154563867b02c6 0x35c24682610856))) (q (q (w 0xdfc24d818101aa 0x96c0a783790436 0x1ea43c381430872 0x1f7c2668775000a) (w 0x17d405b811c803b 0x17ac0f585b30242 0x1d44296890901ae 0xc6c00e8327103e)) (q (w 0x53c0a18001099a 0x1e1c3ba843904b6 0x143d487df0f42 0x18a43f4861701ee) (w 0xcfc3dd862b0fb6 0x2a4a000c0550b9e 0x9b43e5801d80ce 0x16b415282a9033a)))))) (q (q (q (q (q (w 0x6061a180e3023b 0x6d61ce80c90911 0x6e640c86f50371 0x10e422886d5107e) (w 0x1ed40a1818083d7 0x3dc3ef87870002 0x16c07c400180aa 0x5c43e582b10303)) (q (w 0x238a0b8c0cb01da 0xac41da805b0336 0x6d413387cb03aa 0x1e8437d80ed02e2) (w 0x50c076c4cd062a 0x1f7c3c380010f5a 0x602a833f01ee 0xb3c13882190fbd))) (q (q (w 0x12fa07bc0550f0e 0xb4c37981718842 0x53c3fa89210ffa 0xb4a154c43904b6) (w 0x10ac22880bb0f2a 0x10e412d814f107e 0xaa63ba82a901ae 0x160c2b088650d89)) (q (w 0x1d4c23084bf084a 0x1dd415486e30dea 0xaa621c825b029e 0x1ccc0ea83af14c1) (w 0x14b42c685c30b8a 0x126416d85ed0bd2 0x1fa4266831b0552 0x1f7c3d0800101ee)))) (q (q (q (w 0x1e1c15c87b5109e 0x17bc03e40f780aa 0x10e412d814f0976 0x1bac0d489f880fb) (w 0x96c21c87f50a62 0x133c57584d28353 0x98422a839505a7 0x6d403e81a901ae)) (q (w 0xaa426684990916 0x18a41b583710fd2 0x96c0a7814301ee 0xb3c42782b90f6a) (w 0x1e1c00087750872 0x3de02a82710fbe 0x86218ac3090f51 0x1f7c3d087870612))) (q (q (w 0x86607b805504e2 0x1ed4154849903c1 0x8643f481430632 0x1f7c07b80010f0e) (w 0x1e1c18a80550f42 0x78607b80550f42 0x6a43a8832700f9 0x115203ec2a90932)) (q (w 0xe5450d80b704c2 0xac403e80d705a6 0x1ea40a7831b036a 0x1fa421c814304e2) (w 0x3dc0f084cd0c52 0x1f7c3ba80010f0e 0x602a87b504b6 0x12ec04081b50561))))) (q (q (q (q (w 0x13340a1800100e2 0xc6c3ef878701ee 0x1b52000c05503c2 0x115424f849b0b7a) (w 0x286c0eb80b703d6 0xb4c193833b072a 0x439c891d023a 0x1fa4266831b036a)) (q (w 0x3dc0f086290286 0x1e843c387750872 0x17bc02a82710fbe 0x4943f640019056) (w 0x1f7c2e780010f76 0xb141bd400180aa 0xb14076407d8f0e 0x3de521876681db))) (q (q (w 0x9a408ec05b0f95 0xa3c14480f902ee 0xe740bb84d2824b 0x50c07687de83c3) (w 0x1e1c00087ad00fa 0x1544278400180aa 0xe740b78a0280fb 0x1543f2800081db)) (q (w 0x7ae3d0863c8003 0x76c386875b155d 0x6ac05d863f0d52 0x173c10cc53101ae) (w 0x143d481830eea 0x1eb412d80910fca 0x1e1c15c87b5058a 0x3cc58842a98872)))) (q (q (q (w 0x14ac3d081430c9a 0xaa43f689eb10ae 0x7ae0f587e90f0e 0x218c19385b31175) (w 0x1e843c3814306fa 0x17e43f642a984b6 0x1e843c381830552 0x7ac3f280050f52)) (q (w 0x1e1c0f584de8553 0x1e1a154c2a90f6a 0xaa43d681eb06f6 0x13e431e87e883d7) (w 0xc243c342a98f42 0xaa43d4884f0f42 0x7ae02a800103d6 0x60c12d814f0431))) (q (q (w 0xb1415c87ad0f6a 0x1ea43c387750872 0x2d210cc7e5000a 0xb4c4f187cb0b3a) (w 0x3e450d806700b6 0x35406b81ab016e 0x60c12d814f0a62 0x143d487870872)) (q (w 0x1152154c2710fca 0xeac54e845307da 0x644515846108c6 0x1b543c387e501c6) (w 0xaa421c87b50982 0x18ac3ed87870286 0x173c31487e90432 0x35406581248323))))))) (q (q (q (q (q (q (w 0x60c0a1830108c6 0x1f9400287a90872 0x49456887b4824b 0x173c10c81910f5a) (w 0x49631487e90f0e 0x12fc289849912dd 0x1ff439386f30ad6 0x2020c8c7a10dce)) (q (w 0x10a40c8846301aa 0x93411a82410ece 0x1e8421c8af90436 0x18ac3ed86290fd2) (w 0x13e43d4884f00e2 0x1eec3f48537024a 0x173c3c381eb0c52 0x98a000c00100aa))) (q (q (w 0x9e40d586910ffe 0x10e40c1825b0122 0x4960a183768103 0x13d2000c31b0001) (w 0xa7440781d5042e 0x10bc43b419184d6 0x40c07f80770e66 0x182a0d5c11b0242)) (q (w 0x23bc03e41eb875e 0x236a03ec5a903aa 0x43dc42178732 0xb5c3d5400180aa) (w 0xd440ea4055890a 0xa7611f89328433 0x1cca154c5ad08ed 0x46c090810300fe)))) (q (q (q (w 0x19c08e407f92da 0x276a180c0ff023b 0x296c0ea43098a8a 0x16c424282d6862b) (w 0xc6e2a685768633 0xf0c19dc1e30afd 0x54a19fca9109a2 0x188428f858d0b1e)) (q (w 0xcfe19f84ce82a7 0x15dc4a1854d11bd 0x2a0c19f842d0b2a 0x28dc28f82c10ed6) (w 0xcfe31081531386 0x1c6413183290ce1 0x5840b186a7151e 0x10e422983d10dbe))) (q (q (w 0xc621b5c18304b6 0x54c000835d067e 0xcec26841538c42 0x12a42ca895b1522) (w 0xc6628f85ed0bce 0xcee54881e309a1 0x12a44ad831b0e65 0x2a442ca8811095a)) (q (w 0x147c18c832311be 0x17aa18cc1530f42 0xbba18dc5c30952 0x4542ce81d50472) (w 0x25c19d823f0496 0x1d9c044806d013a 0x1ccc09a81370f0e 0x12642ee84ad0d6e))))) (q (q (q (q (w 0x256c31387db0f42 0x17c208ac51f0636 0x115429a86d51032 0x133c268839514ee) (w 0x17ac2ca85b31522 0x147c18d895b022a 0x256a08ac6130fda 0x84442f857b0206)) (q (w 0xabc19dc205041e 0x167411c878701c6 0xc8c46f8a910b1e 0x1e8428f8439022a) (w 0x16c02741158002 0x3fc098838d053e 0x1fdc209841b082e 0x6d403f8a1b14ee))) (q (q (w 0x1e8454884cf09a2 0xc6c4ad813b01c6 0x8142bd433f8a3e 0xabc49f81d50a9a) (w 0x20c43fa43778472 0x16c026851d048a 0x1e1c21c81a1006a 0x17dc3a782448343)) (q (w 0xdee3f685350ab2 0x1d9c4c586d70459 0x15ec53b824b09aa 0xc040ff437f8a3e) (w 0xdfc20d841706f6 0x72c0d082af064e 0x17ac256873306ee 0x163c2ca859d099a)))) (q (q (q (w 0x10e418d895b067e 0x2dc14887a10a3e 0x4543c380e30176 0x1eb431387db0c26) (w 0xcec59041a18002 0x237c54882390b1e 0x4ec0d085e30646 0x45405b878701c6)) (q (w 0x118208ac7a10a3e 0x1d4c54788dd09ba 0x686197869f0dc6 0x89c3e5858b02f1) (w 0x3e450d806700b6 0x68421580b70276 0x53c3c380d501ae 0x1ed416c825b13a6))) (q (q (w 0xc6430987ed022a 0x10e40a987c90f5a 0x1ea208ac00106ba 0x45608a815382ce) (w 0x13ca0d0c3511601 0xe94456853502f6 0x2064230890b0bee 0x1b7c36a86a70ffa)) (q (w 0x2b5c12e41ff865e 0x206456786b6844f 0xc0621c84530daa 0x1b7c32a827f07a2) (w 0x45a13fc43908a6 0x10bc04b41f383e6 0xcee11c89648633 0x97219fc03b0fe9)))))) (q (q (q (q (q (w 0x1b7c0b0803b0caa 0x114c13f88331242 0x8e4397425d8872 0x8e42ce819086ef) (w 0x1b74442419186ee 0xdde16d852b07ee 0x75420281f510d1 0xe143c786b286f7)) (q (w 0x227207dc0fb06d2 0x12140ad437f8b8a 0xc52203c80b070b 0xc562f5852d0472) (w 0x1bd41b3832d0455 0x62a21dc2f30d66 0xc06b80a501fa 0x10ec41f842b08aa))) (q (q (w 0x127c53e825b05e6 0x96c42684390d6e 0xcb41948b148007 0x2961b38369113e) (w 0x101a07ec5130ad5 0x14ac52f43cf879e 0x20cc0b18566880f 0x1e0a21dc77504fe)) (q (w 0x170c2e2852d06f6 0x126c16d85e90bda 0x1dac3c08499093e 0x20fc1b081b886f7) (w 0xdec22986b70daa 0x10e417882f905e6 0x6e63c087750002 0x1dfc06d83ab1025)))) (q (q (q (w 0xabc53181990cc6 0x1e0c0ea8239080a 0x16cc2e185c50a5a 0xb6c2f485ed0b32) (w 0x10e406a843b0932 0x1dac3c082910eea 0x27143bf40db8002 0xf8a16dc5350a6e)) (q (w 0x1c8c2b540db81b6 0x8e07d8023097a 0x1c9c1b484bd0ad5 0x3ee37586e70d72) (w 0x10e4011803b08c2 0x165454840238eea 0x3ec23143e38bca 0x12641f185130046))) (q (q (w 0x237c19181f504ba 0x8bc3ba843901b6 0x6e4000876b0f02 0x12f407e85e48047) (w 0x114c1b485b30932 0x1c9c44786b30be2 0x1a5c34c887f1032 0x8c12f82790d22)) (q (w 0x169c24281b905b6 0x8e000822f0872 0x6e43bf84f90101 0x1982040c7810ee2) (w 0xec3538ad502a2 0xc0436f86d502c6 0x114c13f88331242 0xbc417985e90932))))) (q (q (q (q (w 0x36e3ba80010872 0x8c02a84850101 0x59c000835d0fce 0x21642d980da8047) (w 0x10ac359875306c6 0xcbc4e980d901ae 0x1dd4000843904b6 0x6141d584e68103)) (q (w 0x8c41540db89f2 0x26e2011c115079e 0x2a743248463154e 0x1dd405c80bb0872) (w 0x3f637081ac81f7 0xec01c803708c2 0x23c41b08994806f 0x3ec01b84631332))) (q (q (w 0x12143c082db06f6 0x8bc3ba84390522 0xbcc17c827505e2 0x76c3ad40398002) (w 0xb6c3bf85f709f2 0x1aac24287750f02 0xcbc4e9814f0c92 0x9cc01c8055012a)) (q (w 0x2ec1ae85cf0872 0xe600087750172 0x1d641b1833904ed 0x1bac47886b90caa) (w 0x118c35781c702c2 0x10e454e864901f6 0x1563ba80b90176 0x242435c88ab07bd)))) (q (q (q (w 0xdc230815f0dd6 0x17bc22f80d50076 0x5464e284cd0976 0x24241ce834107bd) (w 0x161413b815f09a6 0x1d641b485f1026a 0x1bac47886b90caa 0x13344e2815108c6)) (q (w 0x15401a80db0efe 0x12143c0876b05b6 0x17bc21c845f0522 0x616000822f0976) (w 0x11842fb853d072d 0x1ffc3fe8819151e 0xd8c4e386b10d8e 0x25412d832f029e))) (q (q (w 0x1f9c1178039030a 0xe600087750872 0x5f42fb86a111f5 0x59a0dccb0b0a7e) (w 0x1a844d140398072 0xe441541c7951e 0x8e1e781150046 0x28ac28989bf0efd)) (q (w 0x12f41ca83ed0ad6 0x114c22a87f50073 0x1d5c41f88730e4e 0x216c2fb87530eaa) (w 0x76e16d87810872 0x1efc37b83f11415 0x8ac53e86b70e2a 0xcc41b086470d1a)))))))) (q (q (q (q (q (q (q (w 0xbe43ba85cf0872 0x1182115c00105e6 0x76c3aa8873067e 0x76e16d84390bee) (w 0x1fd422a803906d1 0x1ff4393888f0d66 0x1a4434b869910fe 0x97416d8439044e)) (q (w 0x1e0411781db0662 0x1d6441a40398eea 0x118c37588f10caa 0xe406d877f02a2) (w 0x1dac16d81db0456 0x8bc21c84850f02 0x271201cc0010fce 0x12f4327415183b2))) (q (q (w 0x268c109885b0ea6 0x76e11784f90a6e 0x6d4109c6f102a1 0x14f453186b684bf) (w 0x8ae11583610d1a 0x114a01cc0390129 0x98429e868d14c6 0x17dc17c82f302fa)) (q (w 0x1d4c1b188fb125e 0x35c21586b30d3e 0xcbc4e9814f038e 0x1f9c117803904b6) (w 0xe63ba80010872 0x59a130c68d1549 0xbe411540398072 0xcc419587750872)))) (q (q (q (w 0xe444b422b8002 0xd8413040398c46 0x1d642fb88650662 0x118c3fe88f10de6) (w 0xbe417980fb006e 0x6143c082db04ea 0x8bc3ba8439090a 0x3ea01bc2910002)) (q (w 0x2ec3248b0b0a7e 0x3ee17c87750172 0x3543bf813502a1 0xb6c4e981c710b6) (w 0x17bc1ae845f0ee2 0x6e407d4185845e 0x1dd405c80bb0c92 0x188c09d825e8373))) (q (q (w 0x36c0a787b1099a 0x71e2f7835d08be 0x142c284898d125d 0x9cc0c281c70372) (w 0x4311843905e2 0x17dc4d184c2830b 0x1ff440c84610fea 0x10e40c283630d62)) (q (w 0x8bc3ba80b90176 0x3ea0c2c0370002 0x10e41788273038e 0x6e63d987710002) (w 0x14d429b89c50f61 0xe742f084ce838f 0x1ec42668213036a 0x6e40e3805501b6))))) (q (q (q (q (w 0xcbc3b887b30276 0xd7421c845f030a 0x411786230bde 0xe43f38167006e) (w 0x4541e780231056 0xdfc2f64023965e 0xa5a01bc8df0bd2 0x2bc448440398332)) (q (w 0x15442c341858a5a 0x1e5c2548a408373 0xddc48887330c9a 0x27742d485c10f42) (w 0x25d426841c7899a 0xb4c2ef84a9095a 0x6e446f81b5062a 0x4ec26689dd0b82))) (q (q (w 0x13444ba84ce8427 0x97e2ef84a9095a 0x32408783c305a5 0x1d9c521806d1476) (w 0x53c06a8003026e 0x8bc3e487e50352 0xd7416c813b099a 0x71c10987b504b6)) (q (w 0x1f7c00087870872 0x4543f487a909f2 0x43e01187ad0f42 0x193453687af03a9) (w 0x6d4296852b0562 0x97c2e087a10bd6 0x6a609d84cd13ba 0x6a42f083231521)))) (q (q (q (w 0x13340e38787036b 0x71e01184390f5a 0x2462109c539153d 0x2c7c390425f961e) (w 0x144c0fa856910d2 0xbcc2f583150426 0x239a0fac2f105f2 0x1ff443f878f0fe2)) (q (w 0x29f41b486b10d66 0x24400142618872 0x9840fa87b504b6 0x1f9435b8499093e) (w 0x10e453e87a10f92 0x38c12f40038002 0x8bc00141f586ae 0x1f7c3d687a90fd2))) (q (q (w 0x8c2e0810f038e 0x100a001c001022a 0xe64256843300ee 0x2cd439e410f8a56) (w 0x28ec359869f0106 0x35406b80f90856 0x24424c82c30a62 0xb6412d818306d6)) (q (w 0x43c32681f50f6a 0x4dc3c3876700da 0x1f941ae8003026a 0x1eb43d487e90f92) (w 0x17040e387df0872 0x20ac0118001022a 0xb0a001c0230fda 0x13344ee896d036a)))))) (q (q (q (q (q (w 0x6d601187870fda 0x71e09b884b06d1 0x17ac3b382f10852 0x19344b6852b021e) (w 0x1a6a12fc5c1096e 0x9d417c81af0d3a 0x9da139c18304b6 0x21fc34d829782c2)) (q (w 0x96c35886b30ffe 0x58434942c38306 0xcb402986870366 0xda41b181370652) (w 0x18fc32c82730586 0x96c0c180910c86 0x4ec12f81f484e7 0x9cc3da85c10fd2))) (q (q (w 0x10e40da87df09f2 0x1fa411787c90fca 0x1fb43d48001022a 0xc3c380b90176) (w 0xe41580230f5a 0x6d62b1894110b5 0x7d61d7842f11e5 0x61401b81910675)) (q (w 0x104201bc5ad099a 0x57c27789090aa6 0x12644b6827f075e 0x117c09d80e3006e) (w 0x17bc25d86390f42 0x16b4266800106ba 0x8bc3c380810f6a 0x17bc25d86390fd2)))) (q (q (q (w 0x772040c00106ba 0x1ff439384bd1456 0x126c348869704c2 0x8ac12e8227093e) (w 0x14dc06d81db0662 0x10e404087df09f2 0x8bc3e487e50b9e 0x1e1a040c0010fd2)) (q (w 0xc04088270046 0x8c08a87ad0f52 0xa7c50d84ce8103 0x106c20881310a5a) (w 0x13d42778199082e 0x38c01b896d075e 0x4ec26687a10b5a 0x180406a80f6806f))) (q (q (w 0x1ed416c832f13a6 0x2dc22f813b006e 0x17bc25d86390f0e 0x1fa4001808106ba) (w 0xde0118001022a 0x9cc06d80fb00a9 0xdc3ef84f90a6e 0x8bc3e487e50872)) (q (w 0x4543f480030f52 0x20405c80bb0002 0xe41580230f5a 0xe4201bc5ad0071) (w 0x239417780b3092a 0x994435403984d6 0x20625b87c680ab 0x29e206dc3890879))))) (q (q (q (q (w 0xe1c49840f78eea 0x45618587c081f7 0x1ad20c2c2c90e51 0x153c1734191961a) (w 0x2a61c380a883bb 0x29f2109c5070425 0x166424b4227887e 0x6ae09e81aa8457)) (q (w 0x7ba06dc0db14d1 0xd6411541ef8182 0x56e308815a8457 0x12212ec8df0629) (w 0x18441c240498472 0x22fc0248b2484c3 0x2b4415a876b1116 0x27f44a140498046))) (q (q (w 0xe644ba42738a3e 0xc244df89bb0b86 0x18844e1851f04e6 0x752161c4cd0b4a) (w 0xb262bf85770416 0x1e1409a822f0369 0x13344e282c303b2 0x12143be89d301aa)) (q (w 0xd7422f85a508fe 0x6d6000832f0bde 0x16542168a4f0591 0x21e42f389710f06) (w 0x12143b583211106 0x8c0ecc51f0c42 0x20ac21c81da8587 0xcbc242877f0f0a)))) (q (q (q (w 0x2540da82c30002 0x59c01183cf0092 0xb54130878a82cf 0x224440541b582ce) (w 0xafc3b841b5836a 0x1e340ea426185aa 0x97612e85950b8a 0x262161c16f1441)) (q (w 0xf0c1e280890486 0x35426a875d15da 0x1adc490815f026e 0x126454185df04fe) (w 0x12143b58a570872 0xb0c38040998002 0x634576872d01ce 0x26412e81cb06a6))) (q (q (w 0x1d7204cc4850ed6 0x1bcc0168657069a 0x1c043fe8a210062 0x35407380e90fea) (w 0x17bc0008195123a 0xc63e684850f0a 0x2cbc04a82610131 0x2660da81671056)) (q (w 0x1dd40d2862100c1 0x136c3bf40618ed6 0x1b8c1b988dd08c2 0x1e04046866f0d3e) (w 0x1dd419781a50872 0x274c06b80d904b6 0x2644158001090a 0x2665978167036a))))))) (q (q (q (q (q (q (w 0xb2c1438071030d 0x2c204cc1670132 0x113424340b18206 0x61e04c816788be) (w 0x3920dac0990f0d 0x6d400182bd0132 0x7f630981fc84ff 0xe940bd84db031d)) (q (w 0x1d4c23088fb0bee 0x10e433781690d3e 0x364197825b0f92 0x140d289d301ae) (w 0x5a604c80010fca 0x63e29583fb099d 0x153c064896d0235 0x19343d783250562))) (q (q (w 0x2c403e830f031e 0x1e8426685a90f1a 0x25b20c7c5c10276 0x1e8450a8613081e) (w 0xd8411380a48587 0x19540df827906be 0x193436f815f0f5e 0x1264256845307a2)) (q (w 0x10e412d87e50f92 0x2c62052c0010132 0x6fe326825f021e 0x26cc3c6808b0f95) (w 0x155c30782278b1e 0x1ebc2f983270262 0x4ec3d080a503de 0x1a7c35980710b82)))) (q (q (q (w 0x19bc37187f10dea 0x6943e4825b0122 0x117c0da818f0fbe 0xb0c3f481bf089a) (w 0x10e400181690fda 0x1eb413f87b50fb6 0x1192052c0990002 0x29406a829909b6)) (q (w 0x1f24337869f0dc6 0x63c3ef8091034a 0x143ed81690fda 0x117c0da80030fca) (w 0x1eb4000825b089a 0x10e404c827f0f6a 0x29424081b4814b 0x5a607183d8814b))) (q (q (w 0x12641ca8ae90bd5 0x2920f7c6b708aa 0x2643da818715a2 0x11841ca871e830f) (w 0x10e436f86eb08aa 0x14f429b80fa84bf 0x6d4240818681f7 0x13340ff85ba830f)) (q (w 0x16cc42c42798872 0x126436a85eb1032 0xcbc21c834903de 0x1d3c48541ef8002) (w 0x1a9c1ca829508aa 0x1d9c036825f0792 0x1c6c1d281ef026e 0x10e413c87df0306))))) (q (q (q (q (w 0x1e840c287a9065e 0x43f68187036a 0xc8428f831b12b6 0x7be4158099014a) (w 0x7fc39981f508a9 0x76c3ef8879021e 0x1d9c03686390872 0x1ea40f787e90c02)) (q (w 0xd743d080a5030a 0x43f68187065e 0x12040da80990fb6 0xa1457e41b5836a) (w 0x147c4a1827309a2 0xc7c3268afb0b1e 0x184c2e087a10a4a 0x26405281b50fd2))) (q (q (w 0x6bc00d80f683b7 0x1f7c0c184f90366 0xc840df83cd0352 0x1b7c09a81370d06) (w 0x8bc3d084530d6e 0xd64492401b8f0e 0x14b43998115011e 0x46c2f584010206)) (q (w 0xc8409d81bf0242 0x17043d084990196 0x99c08682ee811f 0x23240ea873306a2) (w 0x29b44ee8a4f042e 0x3de2e087a1099a 0x29421c808f0035 0x36406b80d50f52)))) (q (q (q (w 0x6d40c3882b0f0e 0x6e00081db0132 0xa34295822b0229 0x32c0bb85eb150a) (w 0x23c15883210276 0x23e2e087a10932 0x76c0da80a51242 0x43604c80010f0e)) (q (w 0x4320c3c4f9035d 0x22843ed401b8036 0x2940da801b021b 0x12ec0b3401b8132) (w 0x6c05287a1030a 0x2940da810d0132 0x40c096401b8132 0x2960b1827a8133))) (q (q (w 0x1a0c16f84f915a5 0x4d43ad8151017a 0x117c16d885b0bee 0x1e14117827106ba) (w 0x36405180d5065e 0x1db43b8878b13a6 0x1243be800103b2 0x8e242801b0046)) (q (w 0x5ec230821b01f9 0x7740f583970af6 0x1c3c39986c3080a 0x135c26684fb042e) (w 0x1264ad851f0aba 0x86c03682450355 0x20fc11681ad0ece 0x1d6c3a986b90d06)))))) (q (q (q (q (q (w 0x1c6c26c83a50bee 0x10e402487df0306 0x36406a801b016e 0x1ed409d832f0ea2) (w 0x147c18d800106ba 0xc242c6898a8093 0x7fc10b84cf0e66 0xc6c0008439099a)) (q (w 0x1ffc54c40bd8a3e 0x1f7c0c181b10cf2 0x7c00c8049017a 0x9c400d83211512) (w 0x1ed4197875101b2 0x2d1200cc00115a2 0x8144588129009e 0x27403a8255040e))) (q (q (w 0x1ccc044842f012e 0x1d9c09d806d021e 0x1fa431c860110f2 0x36454480170032) (w 0x1ed4197875101aa 0x1e1c001827115a2 0x1f6c3f6800106ba 0x6c22f80230f52)) (q (w 0x1e0c25b85be802f 0x170443c84070ed6 0x5c00186110b46 0x18442d1800313f6) (w 0x8e3c38019802e 0x4dc214884908e1 0x13e29a87068093 0x99402a89050559)))) (q (q (q (w 0x3da05ec7a10566 0x6450887e9037e 0x3de00b80030002 0x8456989d10cf5) (w 0x95207ec43914de 0x25c04e80750416 0x107c214876700da 0x13e429a8557134a)) (q (w 0x4363f487a90fbe 0x183c14c832710b9 0x1142087c59304b2 0x1c0c13184e5043e) (w 0x19e441f87ff0ffa 0xa340af81af0cf6 0x10e407e810d021e 0x1f24138835d016e))) (q (q (w 0x13e40c1822f0276 0x3f63f487a90fbe 0x43603a80890631 0x5dc582407f80fe) (w 0x21c09882b1073a 0x1b403f811506b2 0x6fc07e81370ece 0x4ec19087a10b82)) (q (w 0x2dc00180bd0f6a 0x23c00087e90036 0x28443f4802301ee 0x6400080170006) (w 0x13342a789848007 0x2d1c00188d6802f 0x1e140c484fe8007 0x271c32480610e26))))) (q (q (q (q (w 0x96c19789d301b2 0x1e043ba8003034a 0x1dbc00d80bb0172 0x8e1d58ada8033) (w 0x18621c84610fea 0xa9c0e1826b046d 0x126421284be80ff 0x634274825d0152)) (q (w 0xc9c037807f02f6 0x268c432875d0b02 0x1bcc3ac86570be2 0x1b9c3fe88f10e12) (w 0x1e143bf82db00c2 0x169c52b87cd0062 0x1e2c00c877104c2 0x56c04680b90176))) (q (q (w 0x6c3b587810ede 0x11fc3be80030002 0x277c00d4019890a 0x6600180190596) (w 0xa1c1ce805d0719 0x274a018c9ab0e82 0x1c443f6864101b2 0x6943ef850103fa)) (q (w 0x2e43f280050f92 0xc44080010176 0x157400c801b0f0e 0x271c389850280c3) (w 0x10e42ae80610122 0x1f9400287c9034a 0x1e1c001888104b6 0x63a030c0190036)))) (q (q (q (w 0x1e1c22f8003089a 0x3cc1e6407f8032 0x11a047c13b0f42 0xc1ae87e5064e) (w 0x400c801b0f0e 0x2d0407f8226808f 0x1ebc023812d0262 0x1fc0df808f01e6)) (q (w 0x4ec15e87a10b82 0x1f6c00188810002 0x643f487ad0f0e 0x1fe26b84fe808f) (w 0x1c4c03f81890fbd 0xcbc06c89c70c92 0x1fa402387ed13a6 0x694440825b00c2))) (q (q (w 0xc00280010f92 0x1e1c05d80b90fca 0x1600c801b0f5a 0x1e1c05b80d5162d) (w 0x1a9c50287b4808f 0x11c23186eb01ca 0x5a43c340478fda 0xac2030c0190006)) (q (w 0x4ec52a89ff06da 0x1e1c00180b700c2 0x1402380190036 0x6c21c87ad0f0e) (w 0x600c80030002 0xc0d288370f0d 0x2dc01880010032 0x6400187a10036))))))))) (q (q (q (q (q (q (q (q (w 0x6459d40018002 0x74403e40018002 0x9ac03e40038246 0x6541a78a2d0b3a) (w 0x6610a875e800b 0x75200dc0890261 0x18943d54031840e 0x64546404785a2)) (q (w 0x1860f481d48033 0x1eaa03ec0c71235 0x4412407f85a2 0x3c009838c811f) (w 0x2a61d1839f07ca 0x1a9c478875b1145 0x19c205eca050d4a 0x5840d640c782c2))) (q (q (w 0x1dd412d80c681cb 0x3ce21f8462818f 0x1dd431f865f017d 0x3de2208a94817f) (w 0x2372051c0a3017d 0x25a05fc33502fa 0x36440440fd8106 0x54634683ac821f)) (q (w 0x4b20adc2b909bd 0x1e7c3cc41618c9a 0x12dc4eb416782ba 0x6161a589e682d3) (w 0x5a64f381690431 0x4920c4c23f03a9 0xec420e41258572 0x63e0448924831b)))) (q (q (q (w 0x2aca0d4c2b30321 0x57445941ab81ae 0x123c25741ad82ae 0x48408b83f3098e) (w 0xaec47541b1813e 0x19540638276836b 0x24fa0dfc25b0d4e 0x24b20e8c58d0b26)) (q (w 0x43e741d9860a 0xbfc14b41db8fae 0x1cbc10a82a883bb 0x10320f5c1cb0332) (w 0x57427a41ef804e 0x93c2d541f582b2 0x7342e78a4a83fb 0x1e820ffc15d02ae))) (q (q (w 0x2ae2103c76b090a 0x18bc2d8420b8172 0x5740ab8928842f 0x55c0e684d10a66) (w 0x243e541cd82ba 0x7fa10cc00d0022 0x11cc37741ff8aba 0x4445987930002)) (q (w 0x5740ab800d0012 0x7fc10c87a30013 0x86400481cc801b 0x57624e85d68013) (w 0x112a0e6c4730f95 0x7fe27a84ef0422 0xe341c9855d1189 0x86603a81168423))))) (q (q (q (q (w 0x842113c4790f95 0xf840e6822703b6 0x76e00683db07aa 0x171c2e48003145d) (w 0x18744f085430b2a 0x84621983c88007 0xfd40bc80250791 0x89e46284cf03da)) (q (w 0x3f2115c00b03b5 0x22bc3e140fd80ae 0x162440642378bb2 0x8fe34a827d0b0a) (w 0x2c22122c1371169 0x244a12cc87f1002 0x53443e425d8306 0x169c15d821684bf))) (q (q (w 0x9860808a18842f 0x1ba2133c521099d 0x8bc0c3423b8476 0x4641718120830f) (w 0x13343f0891e84e7 0x9f6294830684f3 0xaa213fc21503a9 0x7ae23581eb0a1e)) (q (w 0x15fc2be81f104fd 0xfe40f7427f85c2 0x7be0b784d109a6 0x12fa142c4a111d9) (w 0x1ea143c4a111a6 0x6d214bc5a3128a 0x1fca075c5a701d6 0x8f437442998e7e)))) (q (q (q (w 0xa9e2ed813f105e 0x8ee392823b0ec5 0x26fa154c431132d 0x1352054c0a90a42) (w 0xb7430742ad940e 0x167c151846c8587 0x26e041809a8547 0x24f2164c5c70c09)) (q (w 0xcbc11642d38c3e 0x85610a844a845b 0xc216dc81912fd 0x3f2018c2e103ca) (w 0xcf456542dd8866 0x2b22171c13d0f36 0x13c2173c5ad076a 0xa2414f834f042a))) (q (q (w 0xbbe13285ad0072 0x99414482a10c95 0x4c48a82ee8543 0x1cec157841305c2) (w 0x4413284cd0b5a 0x111c2218597039e 0xbbe22480af0156 0x994170829f0511)) (q (w 0x14cc1848012853f 0xbce26984d107f2 0xe44ab830d0502 0x165c0e784cd0b5a) (w 0x112405784470886 0xa7c17784f08073 0x13342d680ab0072 0x143c48a80128073)))))) (q (q (q (q (q (w 0x172c39d84f10826 0x99401c85a109d6 0x74c00885ad099a 0xa0c1794281839e) (w 0xa0415080a712ae 0x171417285cb05d2 0x73c01c85a105da 0xe613284cd0b5a)) (q (w 0x13440f880c50519 0x13340cc81d502e6 0xa0601c801104ca 0x180c26885230429) (w 0xaac2d081d50506 0x29c0558037055e 0x104c01c801104ca 0x133414084f10e76))) (q (q (w 0x7c414640a78b5a 0xda055c17309a2 0x29c05581d501ce 0x99426680110072) (w 0x29e26682e68073 0x29c26580010ddd 0x85626681e10072 0x674140c1e1071d)) (q (w 0x16b427884ef02b2 0x25820acc039099a 0x14cc46284d105ce 0x13ac2d0839107ae) (w 0xe413284cd0b5a 0x8560ac8543042a 0x134c01782e70719 0x99426681730156)))) (q (q (q (w 0xbac3e542838072 0x7fc14fc4cf0ae2 0x29c1c783db071a 0x56401c84cd0b5a) (w 0x13340f08283042a 0x1cec0258280814f 0x13340538199006e 0x1e82053c03904ca)) (q (w 0x1e74268857105d6 0x5640538157001a 0x245c1c6400d899a 0xe3c0bb80a789a6) (w 0x133427884ef033a 0x16b400681ad0072 0x8560ed86ec82b3 0x134a053c0a702ee))) (q (q (w 0x16840b980ab08b2 0xabc2878603069e 0x67439d804b006e 0xe413284cd014e) (w 0x5642d6800d035a 0x7841cd829e8097 0x340ac804b05ce 0x2b22006c039099a)) (q (w 0x14ca025c5ad076e 0x1344005830d0a8a 0xbc4b083a1051a 0x732017c4cd071a) (w 0x111401784d302ee 0x7d40cc828303aa 0x9942d684f509de 0x1334006804b0072))))) (q (q (q (q (w 0x112a006c00d0766 0x852017c51107ba 0x1dea01cc0c501a2 0x1f62025c7790002) (w 0x26fa053c7d10002 0x1041da83991646 0x1442020c4cd0b4a 0x76a055c50f03a6)) (q (w 0xa3c0bb828904d2 0x1fcc100897e81a3 0x666080812e82b3 0x6120b3c1670011) (w 0x7f400441858c3e 0x6b626b8278833b 0x6d20e6c2d11129 0xc413f41b58b4e))) (q (q (w 0x54628381508063 0x9620fac0091621 0xe542278b071136 0x4820fec2fb1002) (w 0x7a650f827303d2 0xb7212cc39d09a5 0x4ec04c427980ee 0x12cc0014099896a)) (q (w 0x1c1eb83908007 0x1e2cd89e3118a 0x167413588610c89 0x15043f5426b857e) (w 0x8461cc821084ff 0xa062e381030585 0xa0e30c8543052d 0xa3e2e384b50c11)))) (q (q (q (w 0xa5e16588cb0f55 0x5fe29d817f09c5 0x45a0c4c24b0311 0x8b208dc11b07fe) (w 0x1142116c75b0d72 0xa86250829f8872 0xef2116c22d13e9 0x5ac0de8a1303ce)) (q (w 0x160ca8a39000a 0x6f60ea84eb11c9 0x128c25f83eb0ba5 0xabe0108ac48557) (w 0x51a161c3dd0591 0xe02164c1170202 0x766317837d03b2 0xd1c40f88f71369))) (q (q (w 0x6a62c881a885bb 0x662172c4a71245 0xba63cd8247103e 0x65451680050031) (w 0xc4440f81d8800b 0xb1c4bc82c70c5e 0x662428b2f0f0a 0x1820cac4a108a5)) (q (w 0xf1c45281cd041a 0xe041c182e10062 0x18bc168824f033a 0x77441c897a8063) (w 0x6ac32a80a480c3 0x82c40b89210dbe 0x96c21c814f0942 0x67c1f5851a814b))))))) (q (q (q (q (q (q (w 0x2d320cec4a10da6 0x128428d8aa907d6 0x109c42880da839b 0x201409c87490846) (w 0x2ec0e68a310ba6 0x19ac38b819d0172 0x16d4030814f014a 0x128412d84390eea)) (q (w 0xdbc130892c814b 0x1e0c1cc82a904ce 0x18bc1a5828f030a 0x1e2c27b85a30ed6) (w 0x1dec025827f014a 0x1e041ae844d08e6 0x6410b87710eda 0x20943f384850062))) (q (q (w 0x29d200cc13f1056 0xbfc17b82010076 0x266405c80bb11c2 0x2b42da89730fde) (w 0xc62508439050a 0x632052c3ef0d7d 0x1064094418d8aaa 0x92413e419d825a)) (q (w 0xfc01e82a4839b 0x18bc30d844a807b 0xff409a8272807f 0x144c1c58533046e) (w 0x76659782fb1522 0x1fdc26881f103e5 0x1284117865283e3 0x75408281da83e7)))) (q (q (q (w 0x5cc1fe8041023e 0x26fc50188c50716 0x205c22880b7072a 0x13340f084a10872) (w 0x15cc32240418616 0x41626682bf14ae 0x133c268845b03d1 0x1d742898499027a)) (q (w 0x200412289870bae 0x25fc3ad87530d72 0x11f43b6878b0b6a 0x7a659782fb06ba) (w 0x7a4100c4850ef1 0x1e2c4ce897e83d3 0x1e7c03d8535090a 0x3459782fb099a))) (q (q (w 0x11cc3bd420d8942 0x1e7c10681e8846f 0x1ec082800d0a6a 0x1d12082c27f099a) (w 0x11244e641e983fa 0x2bc54541fd8b8e 0x14bc1a781bd02f2 0x4c1cc89bf1406)) (q (w 0x133400b81b903fa 0x2a4200bc26d001a 0x106c45b41b98a66 0xeec22584f5082e) (w 0x2bc0598007006e 0x9b4266807b0b4a 0x18dc52b87ab08f2 0x341ae84bb020a))))) (q (q (q (q (w 0x7fc1e981b8800f 0x168428880ab039e 0x1ec00685a5000e 0x18dc52b826d099a) (w 0x1e1ae84bb020a 0xf5c0ff83bb1189 0x85400b800707ba 0x2426685a505ce)) (q (w 0x1db2003c473020a 0x5e1ae84a103b2 0x9fc0ba802d0ef2 0x11e407682590f0a) (w 0x13340828007090a 0x11cc0254007801a 0x7aa003c007005b 0x1c04a403789da))) (q (q (w 0x25fa003c479090a 0x85c15b40ab8772 0xada057c007012a 0x9ac0024007800e) (w 0x6d2002c2bb0012 0xbc2d080eb1312 0xf4c1ee81b9039e 0x342d28953007e)) (q (w 0x1ec00284790c36 0xaec3d58625099a 0x9641d28226805f 0x1dec3808409073a) (w 0x135c24282e70f16 0x15040068b2f099a 0x1eac31280050c36 0x36017826d0576)))) (q (q (q (w 0x13d40ff84170545 0xbc100800d006e 0x1eac30d800508f2 0x1ec05780070576) (w 0x1604a84cd0b4a 0x20a2003c47f0fb9 0x9b44384005800a 0x360048737042a)) (q (w 0x1fa002c4850009 0xaec3b9402f8c36 0xec07d40378582 0xee234897f0fea) (w 0x280a01fc8d10dc5 0x9fa03dc15f072a 0x273a03fc001102e 0x48c13e409585f6))) (q (q (w 0x12dc1a881a10f06 0x1e144bb8283096a 0x2be31a84d702ce 0x2be05786190fcd) (w 0x2092059c233038d 0x17c43a9883f053e 0x27144df8535072a 0x3ae2da85130ba2)) (q (w 0x3dc22880210075 0x1d243fe881910a2 0x24d42e9803b8e86 0x11e43bc84390942) (w 0x3b640585b5000a 0x11ba075c80b01d6 0x121441140fb811e 0x1d0c2af82da820b)))))) (q (q (q (q (q (w 0x3b407585d7050e 0xbc40585b50032 0x11c13f84a10ef6 0x128401d402f820a) (w 0xba01dc9350872 0x18c4483402f890a 0xbc24285a50efa 0x120c3168784805f)) (q (w 0x120c3bd40478596 0x27dc3a989f481d7 0x16d427e871102aa 0x1e1404680031016) (w 0x135c24187810ee6 0x11c5978207034a 0x3ac0828439000a 0x1df2001c897005e))) (q (q (w 0x3740ed40478c6a 0x2c409d812d01c2 0x232c2ff85fd0bf6 0x169426681ef035a) (w 0x41422680050522 0x18dc2f7877d05aa 0x157401785cf008e 0x1f52001c47f0006)) (q (w 0x1c000804b0906 0xe082844d0006 0x128417d81e90ca1 0x2342b28b4d000f) (w 0xbec25083370bb2 0x9dc03d8450808f 0x1d343a4865510a2 0x206c40580af008e)))) (q (q (q (w 0x14250825b05f6 0x205a023c1050872 0xbec41f89d3152e 0x1dd44fa881b0ea6) (w 0xa5a03dc4a10872 0x1214082844d0096 0x2340238b2e811b 0x1e243bd802f0ee6)) (q (w 0x41422684850096 0x144c4dd40038006 0xe2398002805f 0x27d2023c25b034d) (w 0x23617d80470eb6 0x23e242808f046d 0x1bd408789c70605 0x1dd426b869f0dc6))) (q (q (w 0x1dec21c825b0942 0x16945078b2f08e6 0x1e243b980030eda 0x1423c8779011e) (w 0x2c2057c82b090a 0xff42e9811f0b66 0x26fc46285130716 0x270422882f1072a)) (q (w 0x2dc057883f1002 0x10e4250855d0522 0x283c239877b099a 0x1e243b980190b4a) (w 0x20ac23c8779011e 0x14ca057c485000a 0x134409f8399150e 0xd2c13d815f1406))))) (q (q (q (q (w 0x1fc40586df0caa 0x1dec26680af126a 0x1de4597825b08e6 0x142d28479141e) (w 0x6404787890aba 0x2be41584850ee6 0x26fc29a83950155 0xec2e98513138a)) (q (w 0x16d400c80050872 0x1dcc057861b1016 0x121404787890942 0x209424282371056) (w 0x4d40f880168077 0x128432881f3016e 0x169423c88250162 0x17ec17d84cd0eda))) (q (q (w 0x9c416b87ab0c6e 0xd7400180050522 0x12ec2ae85cf0076 0x80a00bc82b138a) (w 0x21a4196817d03f6 0x2a6c57084250842 0x1d2c01782f50ad6 0x75c0b986a70e4e)) (q (w 0x1b7c36d883f111e 0x1e043ba8041022a 0x1de425085350aba 0x1410385cf08f2) (w 0xc3b6803b045e 0xbe41589c50aa2 0x1de4017807b1015 0x20ac00b8b2f08f2)))) (q (q (q (w 0x5e3bd80050076 0xbe116813d0eb9 0x1e0a020c07b0ef1 0x34c01782e50152) (w 0x202c18585450eda 0xc00284cd0f3e 0x27142a3803b040e 0x1441580411056)) (q (w 0x13343cf880b0076 0x202c197808d165e 0x5c3c284cd0f3e 0xc002876d0ef6) (w 0x3d2001c4850076 0x1dd43538047021e 0x11cc001400584b6 0xc01687888007))) (q (q (w 0x5c22680fa802f 0xe24280030f12 0x5e0438359025d 0x5c08a830b0431) (w 0x452016c0c501fe 0xbe00b811700ea 0x4c3f1800f0455 0x1061658b2e8077)) (q (w 0x2cba023c183030d 0x23a4528408d8626 0x2ae49689268153 0x2cba00dc4b70035) (w 0xbec32840af8196 0x3161378b2e8163 0x2cba065c269165d 0xc7459740d3858a)))))))) (q (q (q (q (q (q (w 0x3b61668b2e81d7 0x2cba07ac28b165d 0xad459740fb8512 0x47e1468b2e821f) (w 0x2cba091c81d165d 0x33c59740c38186 0x4be1598b2e819f 0x2cba0aac265165d)) (q (w 0x5cc597416782da 0x5ce0bb8b2e82db 0x5e20bac27105b1 0x644597417784e2) (w 0x61e1858b2e82f3 0x2cba0c8c55b165d 0x251c59741a7920a 0x6d64a58b2e835b))) (q (q (w 0x2cba0dcc8bf165d 0x289459741bd9396 0x73e5008b2e838f 0x2cba0ecc955165d) (w 0x2c94597405580aa 0x45608a8b2e83b7 0x2cba0f4ca6b165d 0x2b9459741e183c2)) (q (w 0x7be138827283d7 0x2cba0f9c9b7165d 0x34459740398072 0x6a60d48b2e81a3) (w 0x2cba0fdc2dd165d 0xbc597402d805a 0x7f621a809e805f 0x2c120ffc4cd04b1)))) (q (q (q (w 0x12d416142038192 0x61c49c8114841b 0x8660da84d2842f 0x89e20f8429166d) (w 0x10a411382e30ecd 0x61a113c13f0f42 0x9fa00bc02f002e 0x164c07a40018002)) (q (w 0x8861108b2c805f 0x8ae291816d09a9 0x2092116c58f12d1 0x20644294233889a) (w 0x11ec3c342378ffa 0x9860b6811e84b3 0x2132c1b90471 0x115c08f407b80f6))) (q (q (w 0x9a6167815284cf 0x9ae399800311b1 0x1ffc40c81bb11b9 0x16dc0ae41bb866a) (w 0x67439a885e82bb 0x59c0a9419d8276 0x9be444877a82cf 0x7aa0e2c1c502a5)) (q (w 0x3ea138c0cf02e6 0x3ea139c0c30196 0x32c07a427d8b3a 0xa8400040c38186) (w 0x71c4d881148507 0x200c25f41c7853a 0x6060708180850f 0x23f41be8575099d))))) (q (q (q (q (w 0x5b40fd8215071a 0x34c13e81430302 0x34c13981eb02ae 0x9643e840d384e2) (w 0x23604680d282af 0x23202cc05902a5 0x186c483408d815e 0x54a069c1530b46)) (q (w 0xfcc00541c18382 0x45c12f809f091e 0x1cc1b883750242 0x7e00f80a28243) (w 0x3a407381bd0e01 0xf40d382388147 0x7640f441eb82aa 0x33c07c8025005e))) (q (q (w 0x38c103812f026a 0x7ac55b871c804b 0x4bc05780f90352 0x38c2408135040e) (w 0x4bc521402f804a 0x7ac55b8014819f 0x2bc07c81a9019e 0x4bc09a802f026e)) (q (w 0x5601280e3040e 0x312012c1370ef9 0x54103878704ca 0x540aa80a2805f) (w 0x543c3402f805e 0x25aa00ac02f021e 0x943ae402f872a 0x28e0998000804b)))) (q (q (q (w 0x2067c13d04f1 0x17c1014133850a 0x6a6286800080bf 0x5fa0a6c14d0475) (w 0x1414078417f89f2 0x76627c822081e3 0xba20f4c5070d95 0x4401641eb827e)) (q (w 0xb625a82808023 0x2ca018c0310001 0x4f400b40b38852 0x7ee09e8216802f) (w 0xb22063c163018d 0x9040a94163827a 0x85e12181528407 0x54a110c23502a5))) (q (q (w 0x93c0a94235849a 0x90615f81528477 0x54a121c25102a5 0x1bc0a9406b80d6) (w 0x1c6038815280df 0x54a032c06502a5 0xaf40a9405d80ba 0x65e0cb8152849b)) (q (w 0x54a0b5c16b02a5 0x1a40a9416f82de 0x64e0c9815280d3 0x54a020c04102a5) (w 0x6940bb41538386 0x70e0d2825482ef 0x25420bac1a502e9 0x12143e5406f80de)))))) (q (q (q (q (w 0x7f2127c701034b 0xc16f41fd8486 0x9562508b0684a3 0xce0b7839d0065) (w 0x223c32a874b1611 0xca4063425f8dbe 0xa541318719008e 0x1a4434b87ff0cfe)) (q (w 0x702131c18304b6 0x93a0d1c1c50346 0x20ec13681938326 0x22c1274265907a) (w 0x4b409880ff0202 0x37c1368ac28117 0x87414988b881bf 0x12143ed421d844a))) (q (q (w 0x3c009824e84db 0x194127400b8016 0x7b40e2400f80b2 0xea4270401383ce) (w 0x1dc042803a80b3 0x183201dc09b013a 0xa3c005408581c2 0x226044800a8137)) (q (w 0xa9400e80c10325 0x9341ab80e301f2 0x2a060c13b00e2 0x64e0a080990036) (w 0x6820f3c327051d 0x243048605021a 0x16741334009827a 0x43626a84d1072a)))) (w 0x57436685150bb1 0x1ed894a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,2040039),(2,589386673542740154712599896617036934168580),(3,15385147560759206092853),(4,5192928283521803777459652706574472),(5,14631420108),(6,5172608719696640148169944160321668),(7,84122438541352),(8,9408839364679943987252),(9,1067454278367510568),(10,100609676443681),(11,77077212084469148891095092),(12,16711688304),(13,9408771827179080302737),(14,828750302635278469),(15,378322711207911430),(17,31133049908330788611571716),(18,1008889889078911009),(21,108313439240333),(22,77078097879507244091424928),(23,1531332183590658133),(24,314468810091766587698415312928),(25,9298239958433171284008),(27,136901614297152),(28,131951395651636),(29,594277112988789785409853915271),(30,855785096552194183),(31,1544803399852851260),(32,136901613223976),(35,89464680079549716725309476),(36,4169401060404111065105),(37,139102583947416),(39,591769494917781035589902401574),(42,100615582687284),(44,108202919607636519910236167),(46,9195020328),(47,882795697186939013),(48,37783433282871452972195881),(50,84121834528808),(52,9195003944),(53,84122371432488),(55,1085476375001964584),(56,10268778536),(61,4685909891720541642807),(62,990909028627644563),(63,1531277205459083284),(64,1148531716178313370),(66,1076444433715691663),(68,119860458823823),(69,67102393526068135914029188),(70,12953264180),(71,2072825),(72,3800421137435417001991),(74,11363757335096324431892),(76,1148538314254655638),(77,9445881518898026217662),(81,4685909891720541683777),(82,504463086280081412),(83,139104865665236),(84,38388006967746292936835152),(85,9408924951217557684386),(86,3579082729299630407712),(87,10268876852),(88,4612100396326712680468),(89,508960088569380881),(90,945853788350218387),(94,4685864843627626668054),(95,11437553313092724973609),(96,140200014716968),(97,828752501658509364),(98,1121500773102043188),(99,51509734987502575441508606129801043986),(101,12013690932),(103,13758505095),(104,6936804515419081547828),(105,140204444229672),(109,56494725384528361937416607972364173316),(111,1148524020133732499),(114,89462466222551896017911816),(117,12684992564),(118,136901614051380),(120,4132561606655657492524),(121,188022595969046),(122,828760198978109492),(123,188022327271443),(125,846777896961998900),(126,936836693155217543),(130,2039892),(131,1711437685778513980),(134,102767402377213166832230452),(135,136901614297140),(138,1148513574035144756),(141,923341288442642580),(142,136349710696585),(143,846774597487591476),(144,636359517689497831742335156357),(145,846764700742025268),(146,1153027619761283225),(151,101717107744820),(153,436896998315261972),(163,58337681405932864185581713),(164,936832844864536709),(166,9445602261634724937873),(167,3210102794234831904775),(168,33854018585804027250196524),(169,828759099600601128),(170,12282388532),(171,2031700),(172,210015244754991),(173,1153027620096893081),(174,1711436583985127484),(176,77078171504331958152020118),(177,477902286077393004113463222412),(178,1315075283132653572),(179,11073388584),(180,9445881516149313994914),(181,11611185192),(182,11611185204),(183,11074052136),(184,1585329197751697487),(185,11074052148),(186,9150449853405432553513),(187,774709854475821097),(188,9076626847211917049908),(191,13208377720165357707305),(192,828750302635262087),(194,140203907473601),(195,103915527094324),(196,1085469776657268881),(197,178125984538628),(198,9408839390520346288263),(199,8191286718313780134033),(200,140200014716980),(201,9408758316379728429201),(202,12544348973407935283220),(203,127004801294376),(204,999903583431557262),(206,7010514933820064710800),(207,37783433354950489835978772),(208,140200551743650),(209,69520023849405603923410984),(210,84122438516868),(211,828760199582089268),(212,1585320400987529248),(213,14647106643980540108804),(214,1022420481855488052),(216,5111692163522885444530095497773192),(218,1022418281489924148),(219,38388006873161903863463958),(220,101167352094772),(221,15237582629110666403887),(222,101167016222772),(223,589386673542727774707744133008072867201028),(224,828753601908244520),(225,8855301943827497320489),(226,828759099466383400),(227,631422265490750927379799015476),(228,38085074315869460290191404),(230,1153054009516892333),(231,140204444229684),(232,135802438254779),(234,102266259734690),(236,13577312601638340780073),(237,83572884029492),(238,11363757328498919055401),(240,15167692852),(243,1153061708849963071),(244,277332120254960645426268094510),(245,8191223660772775305358),(246,8032775075259019681438149892390972),(247,623988277804234894565006475317),(248,1017908634280214676),(249,132506319167540),(250,77380661375799826956157078),(251,402911936814960922834865905627892243546116),(253,77077138351540447627845684),(254,72845344517507293060857896),(255,15503491205),(256,16711843924),(257,106114751766568),(259,163),(261,14647097636781151133702),(262,9445881518900308132059),(264,112713230590088),(265,279808000370424893023302664236),(266,131951194325124),(267,97318390079528),(268,882806693041438772),(270,1000349247404609903721594560550),(271,310776963000320006),(272,106114751782952),(275,614076595691007830241972068433),(276,14610330271413866733609),(277,132504305901620),(278,1148548762098712766),(280,1080947483116707881),(281,213),(282,106114751537192),(283,1860056472475066390),(284,105015642783906),(285,132504104607784),(287,37782326446705681499455508),(288,136901614297128),(289,132503030603816),(290,11806353092076122742801),(295,9798992004),(296,2039910),(298,114852565035850290759737397),(300,2031829),(302,11437445226701668032534),(303,12581242458804897357860),(304,846774598091571252),(305,6267544374017579297857590547357737),(306,9408668240538688847912),(308,106115288473640),(309,119860593524838),(310,15033639008),(311,1753174),(319,2064508),(321,1531277205459083332),(323,209463475404880),(332,4686035992508564430870),(333,1396198901773951014),(338,855785096552431766),(339,1153054008711512226),(340,140753663271088),(341,14021110831815758454861),(342,9298239989223523852452),(343,342311506240749574),(344,136349710737540),(347,16711680064),(361,9408924972110560370878),(382,4612194975767178092576),(426,9445881521099733065791),(429,1842008532686258180),(434,3579082717203660242976),(522,569517103277352646072343863432),(564,188022327517254),(584,4612235510914415558688),(585,1153054011731607725),(612,49570570839711810090344468),(626,108211478896886720403791879),(629,1148555905367113890),(635,140204444623032),(664,3210102794234831880214),(665,1135039063399170220),(742,16174915748),(749,1153027619828400290),(771,2039915),(800,1769950938648330244),(804,1823994134176776196),(806,140204377366732),(808,4612100396326377136148),(809,3579082717203525926944),(810,3547445),(822,3318049),(830,1337604827483865120),(833,3547433),(835,1783483730447679532),(836,27381252195),(837,1819512527466643500),(845,3456759802610970310560007358970267057571020804),(848,3137847),(851,3547447),(854,1711436584052031547),(860,3547457),(873,3579082728200118861844),(884,106115557081250),(892,7121298999747529801873),(897,3383655),(898,34156139369260889183625233),(900,3481959),(911,114362363740231),(915,3481969),(917,9408965514403885097150),(920,37783101318059662709923844),(921,136354073264332),(924,1116993323170717828),(930,15385147558010427047996),(954,67),(955,7563957791725995524232),(961,119860593524888),(973,869296994543485073),(978,101715093651496),(979,101715093749800),(983,1148539963320828054),(994,1657386792460812336),(997,136349240836228),(1011,16712073328),(1016,1540287703248683087),(1018,188022327517206),(1022,3383639),(1024,3416445),(1026,4612235516962065317968),(1027,4612235516962065317920),(1029,17047691390),(1033,38387896287281850008354886),(1036,3383679),(1039,106115691282594),(1040,1253460),(1042,84),(1045,96),(1055,3416405),(1059,3514721),(1064,3449173),(1071,855768601864618126),(1076,262470492037476332793191841836),(1081,3449175),(1083,1117007068609527953),(1085,9408924951217557602464),(1087,3416373),(1092,1253462),(1095,3514709),(1117,4686022467965317169190),(1123,1153061705292939440),(1127,15385147574503101579341),(1130,1387141674270367780),(1131,1835104),(1144,3514711),(1146,1711436584052072507),(1148,188029843726421),(1151,1711436584052219964),(1158,188029843726418),(1162,16175087821),(1168,414379000178327572),(1173,9408924972109419520162),(1174,1085473625552068770),(1178,38388006967742993730805780),(1181,210015244214327),(1197,136355616866513),(1201,1950163646374346784),(1203,77380661402821424854696098),(1215,210015244755054),(1216,9445881521099734130863),(1224,1035950524204638342),(1234,279807698175895011507852148768),(1235,37782510945686459863269398),(1236,9408924951217289167001),(1239,1468229558783762438),(1246,1135039063399112876),(1251,15089819494550180372486),(1262,140203236540623),(1274,1720444885033033783),(1275,15385134050509878386741),(1286,8892253978219376681096),(1291,9408708772936409096342),(1292,1022421581635739802),(1294,136348636086288),(1297,1860034478551121942),(1309,136349710721158),(1310,15385147560759206117436),(1313,6789122479188201341073),(1315,15385147558008279416877),(1320,1720444885033427047),(1326,4612122914324849532948),(1341,6247145584145743035067464222392326),(1351,11437445230550093045801),(1355,56494056017969720086977077815275610133),(1358,3136189716049103593478),(1366,13208422760010325221414),(1377,9408708772937214402710),(1378,342311506039324676),(1410,7231862348606625349765),(1422,10625833546546344886305),(1429,3136266277794537988117),(1438,9298239989223523713188),(1439,2031712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20fc40088ff0329 0x1340d141958942 0x14e402c404d8382 0x14543988581158a) (w 0x28f40ae85d90bae 0x1be202cc8010942 0x12d4005424d846a 0x5be0b781fe84cf)) (q (w 0x4f403a8217013d 0x486031812083ff 0x342075c0eb04c1 0x32c07540d18072) (w 0xed408a8039049e 0x16a427884f50aa2 0x692130c4cd03c2 0x78c08b8b0501fe))) (q (q (w 0x25c10481c303ca 0x99c0fa41e3813e 0x17c0d2401b8036 0x61c0fd812307ee) (w 0x33c04f80970412 0x1b409d80af00ee 0x12d4081801680bf 0x291c0528254802f)) (q (w 0x48e1f780f0813f 0x28f42ec80210149 0x862508801032a 0x48a052c25b03b9) (w 0x128412a8a3d11ea 0x1ab2091c2fb1002 0x38c0c9419585ee 0x49e0938116834b)))) (q (q (q (w 0x4f450680890139 0x67204ec2430113 0x9a41bc419d8202 0x77407842678296) (w 0x1d40d0808a83bb 0x1e1a134c20700e6 0x2743b342719112 0x93a04ec95b143a)) (q (w 0x12840ab427381fe 0xbdc17f868684f3 0xa0641f80da84fb 0x752019c0690065) (w 0x81c40f4069840e 0xa1610385da83ab 0x61a144c20709d5 0x81c3744187840e))) (q (q (w 0xa3610389668517 0x24aa147c2070f35 0x81c4964291840e 0x51e10381468527) (w 0x45211cc2070471 0x81c0a64115840e 0x68610381a0829b 0xa9a0c4c2070311)) (q (w 0x81c0b14295840e 0x7ae10381ea82c7 0x7ea055c2070155 0x81c0e341fb840e) (w 0x5a61038168838f 0x982045c2070115 0x81c02f4261840e 0x5e103801680bf))))) (q (q (q (q (w 0x1e1a0eac1d506f9 0x80c133420788ea 0x752088c1110116 0x4fe142813f0406) (w 0x1fc20eac473040d 0x964053420791e2 0x204a14bc1d50fd6 0x90c43b429d874e)) (q (w 0x884145429f886e 0x44209fc285027e 0x1c407c812d003a 0x5c439841118286) (w 0x1d14379815d0bb2 0x2ec37187fd1002 0x7543ec89210fea 0x1fa412c87d10942))) (q (q (w 0xc5c0154285852e 0x110c03e845d0232 0xfc3fa402b81fe 0x1fb42da88210942) (w 0xa1411d89a9007f 0x1e1c0ea87d90f4e 0xa2a03ec2970f72 0x1fb208cc15b024a)) (q (w 0x162092c4a1036e 0x97434f86a30e12 0x194405d80b909f2 0x6540df415b8942) (w 0x1bac371817d1002 0x2ec12d87f50a62 0xae432887b50172 0x128421c87870fca)))) (q (q (q (w 0x6560ea87d902ae 0x1a240df85b913ed 0x2e405d86eb0dc6 0x56c3fa89c702fa) (w 0x96c0a785311242 0x89a0adc4a10872 0x28ec022c6d3008a 0x38c07c82a5016e)) (q (w 0xd2c0ca815b0f6a 0x55c21c84a1024a 0x1f643f487e50f92 0x5f63c3814303aa) (w 0x1e1c0ea803f0fb1 0x9640ad87d0807f 0x1f2401f80df0f6a 0x1e1c0ea87d90fca))) (q (q (w 0x5f4033805b042a 0xa5c3dc87e90f0e 0xaac0ee406780fa 0x1d0c34886f30baa) (w 0x544251806082fb 0x3cc233840b03d2 0xccc0be87fd046e 0x96c2da8299066a)) (q (w 0x3ce30f829480c3 0x21fc052802102ad 0xae43da825d0d3e 0x863ef855d0f0e) (w 0xd2c148864d05a5 0x1ed426b80610fda 0x1f643e482b90042 0x862ae878703aa)))))) (q (q (q (q (q (w 0x19c01080f3007d 0x863dc829700fa 0x3e4007806b0055 0x126425087d1019a) (w 0x1932007c7870286 0xd2c08884d50732 0x57c3a585d90a26 0x1fc11f87ed111e)) (q (w 0x52c07c80b7126a 0x1f6412c87d10942 0x1e1c03880d503aa 0x2dc11f402b852e) (w 0x50c410800f01f2 0x8ec0e2815f0f0e 0x1c414b802b0fd2 0x3543dc87870f4e))) (q (q (w 0xdd40fa400f8042 0x5c40f6402b848e 0x28f444786f50e96 0x176201fc4a10506) (w 0x2b141f78425050e 0x194410580bb007e 0x1fa412c87d10942 0x36406b87e50f92)) (q (w 0x1f6401082b90f6a 0xa5c3c387b903aa 0x235449d80c680c3 0x1a9c32a88190376) (w 0x9e42eb874d0e86 0x7543ec87e50b6a 0x19e3c382b90f6a 0xa408080c9022d)))) (q (q (q (w 0x734149836f02ee 0x26439982a90b9a 0x1fb430f81850696 0x50c14b806100ce) (w 0x1f6415c87b501ae 0x3543dc878703aa 0x32014c00f0042 0x3e422e803d004e)) (q (w 0x12843e8814b019a 0x2b0c2cf83450932 0x9e2508820801b 0x35c49d80c704ed) (w 0x2cac234406184b6 0x18412c87d100fe 0x1ff440c885102b2 0x1d0c3a486a70caa))) (q (q (w 0x16d401385d70e9a 0x1f643f287ed052e 0x3c010878703aa 0x1f640008820801f) (w 0x3fc1f3816080c3 0x60401f87cb158a 0x2dc10580bb003a 0xd2c12c87d10ca2)) (q (w 0x1f2406b80d90286 0x9c0ea87d90fca 0x112033c78701aa 0x85401a805b153a) (w 0x9c3f48143003a 0x9643e884390f0e 0x285c0ea87d901aa 0x18403387b501be))))) (q (q (q (q (w 0x1ee43c381d50fd2 0x3c014802101aa 0x1ee4014800f01e6 0x86158808a801f) (w 0x9e0ac86a1017d 0xde4129819d0525 0x52c1a180e3054a 0x183c04281988053)) (q (w 0x28ec0b140358f5e 0x7ac3d780430126 0x52c1a58379028e 0x1a40e880348087) (w 0x8d411082030512 0x50c17887a706f2 0xd63dc834b0f0e 0x64c134802b0eed))) (q (q (w 0xae036834b0286 0x231c08b8101051d 0x3bc158812100e6 0xae0a180430056) (w 0x82a021c7a7027d 0x96c21c8935029e 0x10c013868702ae 0x1fb431981190f6a)) (q (w 0x1fa425d87e50f92 0x1e1c3dc81d50fb2 0xa5c17f82f70b9e 0x2dc08d4043801e) (w 0x1a421486d30202 0x80c3b384390942 0x934410864d0442 0xbc43d3803504ce)))) (q (q (q (w 0x50c0ea87d90fd2 0xd2c00782970f0e 0x2b1201ac7b90086 0x114423481d9135e) (w 0x1b1c41f87fd0e4e 0x1bd437986f704fa 0x2e405d820b138e 0x1284369814f097e)) (q (w 0x96c12c87d10872 0x1f6400787e50f92 0x10a401a829703aa 0x2dc36940358fd2) (w 0x85441081810872 0x37c071801d001a 0x10a401a87b50572 0x50c0ea87d90fd2))) (q (q (w 0x1ee402182970f0e 0x25c51d8126801b 0x193403b8433019e 0x343b3806d0056) (w 0x1ee43c381430086 0x22ea006c00f05e2 0x99c0a9832702f6 0xbc43d3823b00e2)) (q (w 0x1e1c3dc800f001a 0x7612d82970b6a 0x1b4c0cf842701e1 0xc40a781390416) (w 0x9643e884390942 0x16d4006855d0f92 0x1a2c336868704b6 0x1f643f6801d004e))))))) (q (q (q (q (q (q (w 0xbdc3f282ff03aa 0xa200ec00f052e 0xbc400e87b50572 0x1e1c3dc800f001a) (w 0xa3448a864c803b 0x8f40e881011432 0x21ec055834b0492 0x1ee43c3814b0c3e)) (q (w 0x3c178800d003a 0x9dc06c801e801b 0x1ec32a80bd012a 0xa5c17d89f50eb6) (w 0x1f643f6800d04b6 0x2cac058400f83aa 0x28c17d84a1024a 0x7543ec88210002))) (q (q (w 0x3400787ed0f0e 0x1ccc03c81fc801f 0x21c084810b00d2 0x5040c78131025a) (w 0x894091401d80d6 0xd9432986f503f2 0x417d84a10352 0x88c0d58686803f)) (q (w 0x124432989a70b72 0xbec3f287c905fa 0x343da80b10176 0x7543ec80010942) (w 0x1d12013c2590fa2 0x2ec17d8801013e 0x6a2014c4a10162 0x96c01380290dea)))) (q (q (q (w 0x1f44000800d0f6a 0x9e0ea87d904b2 0x6c421983c30559 0x9a410b81ff02d6) (w 0x4ec01982b103ea 0x354521402b80da 0x84437188f8806b 0x3c015864d000e)) (q (w 0x425080b1016e 0x1d9c03687d90fa2 0x18ec3c38027026e 0x29c006835d0976) (w 0x56a015c1d504b2 0x1fa40158175006a 0xbec1ae87e50f92 0x128409d80b1016e))) (q (q (w 0x9643e887b50002 0x1d9c3c381d50fb2 0xae0068027026e 0x7fc06e81a10039) (w 0x12d421b806d053e 0x35407c8175013a 0x157401486e30fea 0x4dc3b3806d0056)) (q (w 0x2c405b813b004e 0x9643e880010942 0xd743c387b504b6 0x7543ec800d001e) (w 0x33c1cc81e2803b 0x1b40d280770866 0x2c405980b70ece 0xbec1ab80c10276))))) (q (q (q (q (w 0x9643e880010942 0x3c1ae87870fd2 0x740ea87d9001a 0x3c0608786804f) (w 0x1b8c486402b803a 0x7bc1fb80070792 0x69404480770496 0x7c09b876700da)) (q (w 0x38c09d809912b6 0x741ae878706ae 0x29c013855d001e 0x128405880b70872) (w 0x9643e880010056 0x2cfc0ea87d9001a 0x32007c47f001b 0x10bc005401d88f2))) (q (q (w 0x9e242800c803f 0x743e984850095 0x754006826f0002 0x1c3402c869e8057) (w 0x24405280050d36 0xbec12d818304c6 0x2c405d80b90872 0xeac14040058942)) (q (w 0x2a44098753084a 0xa744bf80b90176 0x10e42da8537126a 0x34c15b40358942) (w 0x181c12880351016 0x754137801d0402 0x10e006802b0eea 0x14ec0bf8aad0991)))) (q (q (q (w 0x2a3c13d81c902be 0xbfc35386550e06 0x1fc32886df0daa 0x60c12d84f90942) (w 0x201458e8806808b 0x1cac114804e8097 0x12c2d985810b72 0x19ac12884f90c0e)) (q (w 0x1a0c0fb404b8696 0xfc36f82f704ea 0x145c28a8ac50506 0x82c05d80b909f2) (w 0x82c025804f8eea 0x96c0c18091008a 0xd440584a10872 0x74100860704a2))) (q (q (w 0xac3ba81d504de 0xeac0274045801a 0x1ff439384610ade 0x1b4c25f86f30dee) (w 0x534118875d0852 0x186c0228771006e 0x202c2508439090a 0x741008607006a)) (q (w 0xac3ba81d504de 0xadc006825109f2 0x7600688d70086 0x3a413280e7049d) (w 0x2974412403784ca 0x10e01588d7003a 0x29ec0af81d71679 0x7b43a6865511aa)))))) (q (q (q (q (q (w 0x173c0c583cb07ce 0x82c12d80bb0172 0xfc1ca89c70d82 0xbec12d80910416) (w 0xda01fc4390056 0x1e2c3b882410066 0xfc05b80350b9e 0x3401582510086)) (q (w 0x75446b826f104a 0x34242801d0eea 0x1182019c00d0c0e 0x1b8c011c4630046) (w 0x2c405d80b90872 0x81c39840358942 0x28f412a815d0e16 0x10e417d880100b2))) (q (q (w 0xd43e28004806f 0x2e405d80370e46 0xcc11784f90162 0x9bc41284a104a2) (w 0x75400e877511ae 0x1e12002c02b001a 0x392002c005004e 0x91434d821d00a6)) (q (w 0x1acc34f867b0cb6 0x60c01486490c82 0xbec21c825b0122 0x1200ec0bb0172) (w 0xe541414005801e 0x943a4806f10a2 0x28c0188107074a 0x1e043ba88d70942)))) (q (q (q (w 0x157400c877305f6 0x2094000800d000a 0x3423f81d504de 0xfa401284c48053) (w 0xae1ca818b00de 0x1d2c0b281df04a9 0x128417d888f04be 0x9412184148063)) (q (w 0xefc1e084c5026a 0x36c1ca802b07d2 0x19cc36080310506 0x1fc4048864906b6) (w 0x1bd412d80b90176 0x1c3b880b10dc6 0x11fc41582410942 0x1dd4014878b09ee))) (q (q (w 0x9bc41284390002 0x1e04001877f03aa 0x142ae80190ee6 0x740114029801a) (w 0x2c437180b90176 0x3c46b84a1000e 0x1dfc21c87750052 0x643b987810006)) (q (w 0x400680050aba 0x9c0ea826f104a 0x1e219801e800b 0x68a006c1ad09a1) (w 0x1ee2007c24f00ca 0x3aa00ec787011a 0x7e00281f30b3a 0x4ec11681e10041))))) (q (q (q (q (w 0x1c7a010c0050342 0x4dc07f80ad023a 0x82415887670252 0xe642bd81730312) (w 0x19344ad85210b9a 0x74c2a58021096a 0x4ec00f81150342 0x42508439015e)) (q (w 0x1e1c00282330fa2 0x1f443da807b0fda 0x93a00fc2710466 0x32010c16f032e) (w 0x59c0e281e50026 0x84400d400d800a 0x340d082570282 0x84007804d01c2))) (q (q (w 0x1c40e281c1040a 0x1e9400281670186 0x1f443da807b0fda 0x8cc22f80a70c76) (w 0x3e00284bb06ba 0x20fc5118a9700fd 0x57c023867b0cf2 0x1f4400084a10872)) (q (w 0x4e00281830466 0x10a402483551349 0x6e2cc8593026e 0x7ec003805f095d) (w 0x47c00d8767002e 0x2bc25d8233030e 0x20040ae4021800a 0x47c37a821305e2)))) (q (q (q (w 0xbf44d285150652 0x1c14024801b098a 0x1425081370852 0xac4326808a8037) (w 0x21c003814900be 0xd6400d8767002e 0x29c00980210396 0x4ec057822f08be)) (q (w 0x8cc3e880010942 0x72c4de4013800a 0x1fa401084d109a6 0x6e25d835d0c76) (w 0x15443fe88f909dd 0x5b40d781150cf2 0x9840bd801b02be 0x4c3ef84cd0b52))) (q (q (w 0x18ec3e880010942 0xd74119845f014e 0x143f4822f0976 0x14cc08181f08027) (w 0x134426983f904d6 0x66c139885e8037 0x5b408a81a1041e 0x27740f082b10036)) (q (w 0x13e43ef84cd04c2 0x1fa422f80a70026 0x14119813b015e 0x1ec3f6801f001e) (w 0x8cc3e887b50f0e 0x1400e82710eea 0x1409e81c6801f 0x3c047827e8027)))))))) (q (q (q (q (q (w 0x76242800e8037 0x7cc0d081690135 0xd9a00fc005122a 0x86c012800b03ce) (w 0x15fc00986b90a92 0xf0c1e286df0926 0x148c11585cd021a 0x26040c3811502da)) (q (w 0x168c30c801f0b2a 0x11cc137807b0f16 0x12ec00e87710ee6 0x3c08284a10032) (w 0x3c3f380050036 0x66082800e8027 0x7e239807b04dd 0x1741e280390431))) (q (q (w 0x452010c00502ce 0x71400681c1040a 0x1e2c00281670042 0x4c2ae8041090a) (w 0xba006c005001e 0x14e443484d5107e 0xca428985150dea 0x1c1426289a5065a)) (q (w 0x128417e84290092 0x1a0442381a88043 0x11a011c0510366 0x13140af86fd0d06) (w 0x8bc25084290042 0x12dc0c6402189f2 0xec03a87830386 0x1c09e80fd019e)))) (q (q (q (w 0x93c2ca81e0804f 0x1409e80110012 0x2644108800a8013 0x8340138009096e) (w 0x1d7401185af0013 0x60c27c85a30042 0x3b43c0877f0f16 0x7c1ae855d0006)) (q (w 0x14117847304de 0x784013824e8017 0x3d40da80170196 0x258c0164011800a) (w 0x76c03f80270dbe 0x1409e835d016e 0x11c178867c8053 0x44013815f01a2))) (q (q (w 0x1d740118029002e 0x60c27c80210b46 0x12143c0877f0f16 0x9bc006822f0016) (w 0x1574001877508e6 0x6400d801f06ba 0x2e002800f0026 0x11cc137807b0019)) (q (w 0xa6a006c019001e 0x20c36f812b0d4e 0x2dc0ed832700fe 0x12d400b802d0206) (w 0x139410f4011800a 0x1ff4381807f0506 0x19ec33c80a1107e 0x15c03181b3049e))))) (q (q (q (q (w 0x5e002818300a2 0x1dc08980810f05 0x3440c38087012e 0x5c00480270b5e) (w 0x1e2c2d18011000e 0x13e4239826f00f6 0x12143bf80250306 0xc25d800d045e)) (q (w 0x64009855d001e 0x14005813506ba 0xa0c07b82ae8007 0x20fc46788730756) (w 0x24d43a987551026 0x421c85b514a2 0x11cc0e7826f0f16 0x94400e8773000a))) (q (q (w 0x4c00780190006 0xc00e87708007 0x1e00280fa8007 0x312004c00502a9) (w 0x140bc400b800a 0x3e0028190801b 0x6e2008c005034d 0x140de4013800a)) (q (w 0x660028054802f 0x43a00dc005025d 0x14057401d800a 0x86002808c803f) (w 0x20aa002c0050029 0x2d412740038006 0x164c2c8801f0562 0x1ee40108786802b)))) (q (q (q (w 0xc00982388043 0xbc4003400b8016 0x740054007816e 0x754137400b8006) (w 0x128400384908027 0x16d400180090266 0x5400640018002 0x4407c8239007a)) (q (w 0x9b439c8145003e 0x6400280090002 0x1fb2000c0030036 0x20943c38001001e) (w 0x93a000c0130006 0x2c07480e7002e 0x4002c01d0012 0xc00280210006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h47 h58 h59 h64 h78 h79 h100 h108 h114 h116 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R u101 Z1941 101),Z3247⟩,⟨(R Z296 u69 69),Z1325,(R u108 (R u100 Z2267 100) 108),Z3514⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1521 u14 14),(R (R Z2672 u36 36) u60 60),Z3774⟩,⟨Z944,Z1657,(R u57 Z2923 57),(R Z3934 u12 12)⟩⟩,⟨⟨(R u1 Z44 1),Z1189,Z2019,Z3301⟩,⟨Z406,Z1375,Z2341,Z3575⟩,⟨(R u78 Z723 78),(R u78 Z1545 78),(R u114 Z2791 114),Z3826⟩,⟨Z985,(R u114 Z1757 114),(R (R u121 Z2945 121) u122 122),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),Z1219,(R u57 Z2080 57),Z3319⟩,⟨(R u78 Z486 78),Z1430,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3641⟩,⟨(R u79 Z808 79),Z1584,Z2829,Z3871⟩,⟨(R Z1039 u116 116),(R u108 (R u100 Z1853 100) 108),(R u121 Z3132 121),Z4084⟩⟩,⟨⟨Z179,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3424⟩,⟨(R u79 Z543 79),(R u85 Z1475 85),(R Z2615 u59 59),Z3716⟩,⟨Z894,Z1609,Z2865,Z3902⟩,⟨(R u21 Z1085 21),(R u101 Z1898 101),Z3199,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1158 85),(R u37 Z1961 37),Z3260⟩,⟨(R u79 Z335 79),(R Z1337 u122 122),Z2276,Z3522⟩,⟨(R u79 Z656 79),Z1530,(R u37 (R u21 Z2719 21) 37),Z3789⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),(R Z3938 u12 12)⟩⟩,⟨⟨(R u65 Z67 65),Z1195,Z2031,Z3305⟩,⟨(R u65 Z437 65),Z1390,(R u78 Z2365 78),Z3598⟩,⟨(R u79 Z771 79),Z1554,Z2795,Z3830⟩,⟨Z993,Z1784,(R u121 Z3036 121),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1223,(R u121 Z2109 121),Z3325⟩,⟨(R u78 Z496 78),Z1434,Z2488,Z3661⟩,⟨(R u78 Z814 78),Z1588,Z2840,Z3876⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1867 100) u116 116),(R u121 Z3144 121),(R Z4097 u60 60)⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1271 121),(R u108 Z2201 108),Z3470⟩,⟨(R u79 Z555 79),(R u85 Z1488 85),(R Z2620 u59 59),Z3722⟩,⟨Z921,(R (R Z1632 u28 28) u64 64),(R Z2881 u64 64),(R Z3920 u12 12)⟩,⟨(R u85 Z1107 85),(R u37 Z1906 37),(R Z3207 u122 122),(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1168 85),(R u101 Z1995 101),Z3291⟩,⟨(R Z349 u69 69),Z1341,(R u101 Z2313 101),Z3563⟩,⟨(R u78 Z703 78),Z1537,(R u101 (R u85 Z2746 85) 101),Z3794⟩,⟨Z969,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z3992⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R u100 Z2049 100),Z3309⟩,⟨(R u65 Z449 65),Z1422,(R u79 Z2417 79),Z3614⟩,⟨(R u79 Z775 79),Z1562,Z2799,Z3837⟩,⟨(R Z1013 u28 28),(R u100 Z1798 100),(R (R Z3100 u116 116) u122 122),Z4058⟩⟩,⟨⟨Z141,Z1227,(R (R Z2138 u44 44) u58 58),Z3333⟩,⟨(R u78 Z502 78),Z1438,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1595 79),Z2850,Z3881⟩,⟨(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z3178,(R Z4121 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),Z1288,(R u108 Z2253 108),Z3491⟩,⟨(R u108 Z595 108),Z1500,(R Z2642 u116 116),Z3756⟩,⟨Z926,Z1645,Z2887,(R Z3924 u12 12)⟩,⟨(R u85 Z1111 85),(R u37 Z1913 37),(R (R (R Z3232 u47 47) u59 59) u64 64),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,(R u101 Z1999 101),Z3295⟩,⟨Z402,(R (R Z1365 u28 28) u59 59),Z2329,Z3569⟩,⟨(R u78 Z719 78),Z1541,Z2769,Z3816⟩,⟨Z980,(R u114 (R u100 Z1750 100) 114),(R u121 Z2941 121),Z4004⟩⟩,⟨⟨(R u1 Z102 1),Z1215,(R u57 Z2067 57),Z3315⟩,⟨Z469,Z1426,Z2429,Z3619⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R Z1579 u15 15),Z2812,Z3861⟩,⟨Z1020,Z1817,(R u57 Z3112 57),(R Z4076 u60 60)⟩⟩,⟨⟨Z175,Z1235,Z2152,Z3351⟩,⟨Z532,Z1442,Z2600,Z3710⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1599 79),Z2856,Z3885⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R (R Z3184 u58 58) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨Z289,(R (R Z1311 u28 28) u58 58),(R u108 (R u100 Z2263 100) 108),Z3508⟩,⟨Z612,Z1511,Z2654,Z3762⟩,⟨Z930,Z1653,(R Z2907 u116 116),(R Z3929 u12 12)⟩,⟨(R u21 Z1131 21),(R u101 Z1937 101),(R (R Z3237 u47 47) u59 59),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1154,Z1957,Z3252⟩,⟨(R u79 Z331 79),Z1328,(R u108 Z2268 108),Z3515⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1524 u14 14),(R (R (R Z2673 u36 36) u50 50) u60 60),Z3784⟩,⟨Z945,Z1658,(R u57 Z2924 57),(R Z3935 u12 12)⟩⟩,⟨⟨(R u1 Z45 1),Z1191,Z2020,Z3302⟩,⟨(R u1 Z408 1),Z1381,Z2343,Z3577⟩,⟨(R u79 Z761 79),(R u78 Z1546 78),(R u114 Z2792 114),Z3827⟩,⟨Z988,(R u114 Z1758 114),(R u121 Z3026 121),Z4014⟩⟩,⟨⟨(R u65 Z125 65),Z1220,(R u121 Z2100 121),Z3321⟩,⟨Z488,Z1431,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3642⟩,⟨(R u79 Z809 79),(R u79 Z1585 79),Z2837,Z3873⟩,⟨(R Z1040 u116 116),(R u108 (R u100 Z1855 100) 108),(R u121 Z3137 121),Z4086⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1251 57),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3430⟩,⟨(R u79 Z544 79),(R u85 Z1481 85),(R Z2616 u59 59),Z3718⟩,⟨Z897,(R (R Z1628 u28 28) u64 64),Z2869,Z3905⟩,⟨(R u85 Z1103 85),(R u101 Z1901 101),Z3200,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R u37 Z1970 37),Z3261⟩,⟨(R u79 Z343 79),(R Z1338 u122 122),(R Z2299 u47 47),Z3524⟩,⟨(R u79 Z657 79),(R u78 Z1532 78),(R u37 (R u21 Z2720 21) 37),Z3791⟩,⟨Z959,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3939 u12 12)⟩⟩,⟨⟨(R u65 Z68 65),Z1197,(R Z2034 u36 36),Z3306⟩,⟨(R u65 Z441 65),Z1391,(R u78 Z2371 78),Z3603⟩,⟨(R u79 Z772 79),Z1557,(R u114 Z2796 114),Z3831⟩,⟨Z995,Z1785,(R u121 Z3038 121),Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2112,Z3327⟩,⟨(R u78 Z497 78),Z1435,(R Z2511 u50 50),Z3663⟩,⟨(R u78 Z815 78),(R u79 Z1589 79),Z2841,Z3878⟩,⟨(R u85 Z1060 85),(R u37 Z1873 37),(R u121 Z3150 121),(R Z4098 u60 60)⟩⟩,⟨⟨Z184,(R u121 Z1274 121),(R u108 Z2205 108),Z3471⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),Z2636,Z3724⟩,⟨(R u114 Z922 114),Z1639,(R Z2883 u64 64),(R Z3921 u12 12)⟩,⟨(R u85 Z1108 85),(R u37 Z1908 37),(R Z3209 u122 122),(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),(R u101 Z1996 101),Z3292⟩,⟨Z382,Z1358,(R u101 Z2317 101),Z3564⟩,⟨(R u78 Z705 78),(R u78 Z1538 78),Z2753,Z3800⟩,⟨Z970,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z3996⟩⟩,⟨⟨Z87,Z1202,(R u100 Z2050 100),Z3311⟩,⟨(R u65 Z450 65),Z1423,(R u79 Z2418 79),Z3615⟩,⟨(R u79 Z776 79),Z1566,Z2803,Z3839⟩,⟨(R Z1014 u28 28),(R u100 Z1799 100),Z3105,Z4059⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1228,(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨(R u78 Z504 78),Z1439,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3696⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1596 79),Z2851,Z3882⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),Z4122⟩⟩,⟨⟨(R u78 Z284 78),Z1294,(R u108 (R u100 Z2257 100) 108),Z3495⟩,⟨(R u108 Z601 108),Z1501,(R Z2643 u116 116),Z3758⟩,⟨(R u114 Z927 114),Z1647,Z2894,(R Z3925 u12 12)⟩,⟨(R u85 Z1112 85),(R u101 Z1933 101),(R (R Z3233 u59 59) u64 64),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u101 Z2000 101),Z3297⟩,⟨Z403,(R (R Z1366 u28 28) u59 59),Z2330,Z3570⟩,⟨(R u78 Z720 78),(R u78 Z1542 78),(R Z2776 u50 50),Z3820⟩,⟨Z981,(R u114 (R u100 Z1752 100) 114),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨(R u1 Z103 1),Z1216,(R u57 Z2070 57),Z3316⟩,⟨Z479,Z1427,Z2435,Z3620⟩,⟨(R u79 (R u78 Z804 78) 79),Z1580,Z2813,Z3866⟩,⟨Z1036,(R u108 (R u100 Z1846 100) 108),(R u57 Z3117 57),Z4077⟩⟩,⟨⟨(R u100 Z176 100),(R u57 Z1239 57),(R u108 Z2158 108),Z3352⟩,⟨(R (R Z533 u12 12) u15 15),Z1447,Z2604,Z3712⟩,⟨(R u85 (R u65 Z873 65) 85),Z1601,Z2858,Z3886⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),Z3186,(R Z4138 u60 60)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1312 u28 28) u58 58),(R u108 (R u100 Z2264 100) 108),Z3509⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1513,(R (R (R Z2668 u36 36) u50 50) u60 60),Z3763⟩,⟨Z936,Z1654,(R Z2908 u116 116),(R Z3930 u12 12)⟩,⟨(R u21 Z1141 21),(R u101 Z1938 101),Z3239,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),Z1958,Z3258⟩,⟨Z333,Z1331,(R u108 (R u100 Z2269 100) 108),Z3517⟩,⟨(R u78 Z650 78),Z1527,(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨Z946,(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),(R Z3936 u12 12)⟩⟩,⟨⟨(R u65 Z64 65),Z1193,Z2025,Z3303⟩,⟨Z429,Z1388,Z2346,Z3578⟩,⟨(R u79 Z762 79),Z1548,Z2793,Z3828⟩,⟨Z989,Z1765,(R u121 Z3027 121),Z4017⟩⟩,⟨⟨(R u65 Z126 65),Z1221,(R u121 Z2102 121),Z3322⟩,⟨(R u78 Z491 78),Z1432,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R u79 Z810 79),Z1586,Z2838,Z3874⟩,⟨(R Z1041 u116 116),(R u108 (R u100 Z1859 100) 108),(R u121 Z3138 121),Z4090⟩⟩,⟨⟨Z181,(R u121 Z1265 121),(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨Z546,(R u85 Z1482 85),(R Z2618 u59 59),Z3719⟩,⟨(R Z906 u50 50),(R (R Z1629 u28 28) u64 64),Z2871,Z3911⟩,⟨(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122),(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R u101 Z1985 101),Z3262⟩,⟨(R u79 Z344 79),(R Z1339 u122 122),(R u101 Z2304 101),Z3525⟩,⟨(R u79 Z660 79),Z1533,(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨Z967,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),Z3984⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R u100 Z2043 100),Z3307⟩,⟨(R u65 Z443 65),Z1392,(R u78 Z2375 78),Z3610⟩,⟨(R u79 Z773 79),Z1558,(R u114 Z2797 114),Z3833⟩,⟨(R Z1010 u28 28),(R Z1788 u36 36),(R u121 Z3040 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2117,Z3328⟩,⟨(R u78 Z498 78),Z1436,(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨(R u78 Z817 78),(R u79 Z1591 79),Z2842,Z3879⟩,⟨(R u85 Z1061 85),(R u37 Z1875 37),Z3155,Z4114⟩⟩,⟨⟨(R u100 Z185 100),(R u121 Z1277 121),Z2222,Z3473⟩,⟨Z562,(R u85 Z1493 85),Z2639,Z3733⟩,⟨(R u114 Z924 114),Z1641,(R Z2884 u64 64),(R Z3922 u12 12)⟩,⟨(R u85 Z1109 85),(R u37 Z1910 37),(R Z3210 u122 122),(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1170 85),(R u101 Z1997 101),Z3293⟩,⟨Z400,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3566⟩,⟨(R u78 Z706 78),Z1539,Z2767,Z3810⟩,⟨Z971,Z1712,(R u121 Z2939 121),Z3998⟩⟩,⟨⟨Z88,Z1213,Z2053,Z3313⟩,⟨Z455,Z1424,(R u79 Z2424 79),Z3616⟩,⟨Z777,Z1571,Z2806,Z3840⟩,⟨(R Z1015 u28 28),(R u100 Z1801 100),(R u57 Z3106 57),(R Z4062 u60 60)⟩⟩,⟨⟨Z173,Z1230,(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨Z512,Z1440,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3707⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2852,Z3883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4124⟩⟩,⟨⟨(R u78 Z287 78),Z1305,(R u108 (R u100 Z2258 100) 108),Z3500⟩,⟨(R u108 Z607 108),Z1504,(R Z2644 u116 116),Z3759⟩,⟨(R u114 Z928 114),Z1650,Z2900,(R Z3926 u12 12)⟩,⟨Z1129,(R u101 Z1934 101),(R (R (R Z3234 u47 47) u59 59) u64 64),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1187,Z2009,Z3298⟩,⟨Z404,Z1369,Z2335,Z3572⟩,⟨(R u78 Z721 78),(R u78 Z1543 78),(R Z2778 u50 50),Z3823⟩,⟨Z982,(R u114 (R u100 Z1754 100) 114),(R u121 Z2943 121),Z4010⟩⟩,⟨⟨(R u65 Z116 65),Z1217,(R u57 Z2074 57),Z3317⟩,⟨(R (R Z480 u12 12) u14 14),Z1428,Z2450,Z3632⟩,⟨(R u79 (R u78 Z805 78) 79),(R u79 Z1582 79),Z2814,Z3868⟩,⟨(R Z1037 u116 116),(R u100 Z1848 100),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1242 57),(R Z2168 u122 122),Z3403⟩,⟨(R u79 Z539 79),(R u21 Z1449 21),Z2606,Z3713⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,Z2859,(R Z3895 u12 12)⟩,⟨(R u21 Z1080 21),(R u101 Z1895 101),Z3187,Z4139⟩⟩,⟨⟨(R u78 Z291 78),(R Z1313 u58 58),(R u108 Z2265 108),Z3510⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1515,(R (R Z2669 u50 50) u60 60),Z3764⟩,⟨Z941,Z1655,(R Z2910 u116 116),(R Z3931 u12 12)⟩,⟨(R u21 Z1142 21),(R u101 Z1939 101),Z3245,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u37 Z1959 37),Z3259⟩,⟨(R u79 Z334 79),(R Z1336 u122 122),(R u108 Z2272 108),Z3521⟩,⟨(R u78 Z651 78),(R u78 Z1529 78),(R u37 (R u21 Z2716 21) 37),Z3787⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),(R (R Z3937 u12 12) u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1194,Z2026,Z3304⟩,⟨(R u65 Z434 65),Z1389,(R u78 Z2362 78),Z3579⟩,⟨(R u79 Z765 79),Z1553,Z2794,Z3829⟩,⟨Z990,Z1782,(R u121 Z3029 121),Z4019⟩⟩,⟨⟨(R u65 Z127 65),Z1222,(R u121 Z2106 121),Z3323⟩,⟨(R u78 Z492 78),Z1433,(R u108 Z2472 108),Z3651⟩,⟨(R u79 Z811 79),(R u79 Z1587 79),Z2839,Z3875⟩,⟨(R u21 Z1044 21),(R u108 (R u100 Z1862 100) 108),(R u121 Z3143 121),Z4096⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3445⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R Z2619 u59 59),Z3721⟩,⟨Z920,(R (R Z1631 u28 28) u64 64),(R Z2880 u64 64),(R Z3915 u60 60)⟩,⟨(R u85 Z1106 85),Z1905,(R Z3206 u122 122),(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),(R u101 Z1987 101),Z3263⟩,⟨(R u79 Z346 79),(R Z1340 u122 122),(R u101 Z2311 101),Z3538⟩,⟨(R u78 Z702 78),(R u78 Z1536 78),(R u101 (R u85 Z2742 85) 101),Z3793⟩,⟨Z968,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z3986⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R u100 Z2044 100),Z3308⟩,⟨(R u65 Z447 65),Z1393,Z2376,Z3611⟩,⟨(R u79 Z774 79),Z1560,(R u114 Z2798 114),Z3835⟩,⟨(R Z1011 u28 28),(R u100 Z1797 100),(R u108 Z3097 108),Z4052⟩⟩,⟨⟨Z139,Z1226,Z2135,Z3331⟩,⟨Z499,Z1437,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3668⟩,⟨Z822,Z1592,Z2849,Z3880⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),Z3158,Z4119⟩⟩,⟨⟨(R u100 Z186 100),Z1282,(R u108 Z2252 108),Z3488⟩,⟨Z594,Z1496,(R Z2641 u116 116),Z3735⟩,⟨(R u114 Z925 114),Z1643,(R Z2885 u64 64),(R Z3923 u12 12)⟩,⟨(R u85 Z1110 85),(R u37 Z1911 37),Z3211,Z4167⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1171 85),(R u101 Z1998 101),Z3294⟩,⟨Z401,(R (R Z1364 u28 28) u59 59),Z2325,Z3568⟩,⟨(R u78 Z718 78),(R u78 Z1540 78),Z2768,Z3813⟩,⟨Z972,(R (R Z1735 u36 36) u50 50),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨(R u1 Z90 1),Z1214,(R u100 Z2056 100),Z3314⟩,⟨Z459,Z1425,(R u79 Z2428 79),Z3618⟩,⟨Z797,(R Z1577 u15 15),Z2811,Z3854⟩,⟨Z1017,Z1811,(R u57 Z3111 57),Z4064⟩⟩,⟨⟨(R u100 Z174 100),Z1232,(R (R Z2143 u44 44) u58 58),Z3341⟩,⟨Z528,Z1441,Z2594,Z3708⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1598 79),Z2855,Z3884⟩,⟨Z1076,(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),Z4128⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1310 u28 28) u58 58),(R u108 Z2259 108),Z3505⟩,⟨(R u108 Z610 108),Z1507,(R Z2645 u116 116),Z3761⟩,⟨(R u114 Z929 114),Z1651,(R Z2906 u116 116),(R Z3927 u12 12)⟩,⟨(R u21 Z1130 21),(R u101 Z1936 101),(R (R (R Z3236 u47 47) u59 59) u64 64),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1188,Z2011,Z3299⟩,⟨Z405,Z1372,Z2340,Z3574⟩,⟨(R u78 Z722 78),Z1544,(R u114 Z2790 114),Z3825⟩,⟨Z983,(R u114 Z1755 114),(R u121 Z2944 121),(R Z4011 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R u57 Z2076 57),Z3318⟩,⟨(R (R Z481 u12 12) u14 14),Z1429,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3639⟩,⟨(R u79 (R u78 Z806 78) 79),Z1583,Z2815,Z3870⟩,⟨(R Z1038 u116 116),(R u108 (R u100 Z1849 100) 108),Z3129,Z4082⟩⟩,⟨⟨Z178,(R u57 Z1245 57),Z2170,Z3412⟩,⟨Z541,(R u21 Z1456 21),Z2613,Z3715⟩,⟨Z883,Z1608,Z2862,Z3899⟩,⟨(R u21 Z1083 21),(R u101 Z1896 101),Z3198,(R Z4151 u60 60)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1314 u28 28) u58 58),(R u108 (R u100 Z2266 100) 108),Z3512⟩,⟨(R u79 (R u78 Z645 78) 79),Z1518,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3767⟩,⟨Z943,Z1656,(R Z2911 u116 116),(R Z3933 u12 12)⟩,⟨(R u21 Z1143 21),(R u101 Z1940 101),Z3246,(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (lf 56628540153895) (lf 1564847) (lf 16175177901)) (node (node (lf 9731907717) (lf 10201423896) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 647245) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 6107603027) (lf 141303419248833)) (node (node (lf 12684796045) (lf 16644964464) (lf 12684796045) (lf 12684796045)) (lf 136902151184537) (lf 139103053717709) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 9445602264933595545760) (lf 132507192058031)) (node (node (lf 918828891648401540) (lf 14227767331) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 6241755149) (lf 13946297033705294348346)) (node (node (lf 47832446984211) (lf 16644571200) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136010772) (lf 14295916693) (lf 3547567)) (node (lf 1318945) (lf 12550824091) (lf 1153045214430625952) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222823) (lf 1679557) (lf 13577312605488510992432)) (node (node (lf 97316510998665) (lf 98967321215016) (lf 97316510998665) (lf 97316510998665)) (lf 35737416605713) (lf 647183) (lf 139104127525053)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 2040021) (lf 3277077)) (node (lf 12953329817) (lf 139100906021045) (lf 13208364209916567371846) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 15503909063) (lf 1007699)) (node (node (lf 14161240211) (lf 12080144436) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 15101206735) (lf 17249050873)) (node (node (lf 1532059) (lf 126458870415456) (lf 1532059) (lf 1532059)) (lf 101717107974297) (lf 1810525) (lf 3326245)) (node (lf 10773096719422698307588) (lf 1432179320012849198) (lf 893035) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 35738356162593) (lf 16980484301)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 1679555) (lf 2023655)) (node (node (lf 99516071190661) (lf 131953610063926) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 14698586323) (lf 3195139)) (node (lf 990895282853200012) (lf 9150449853405433594008) (lf 9298167940976811344076) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 1597507) (lf 16040911055)) (node (node (lf 9731956871) (lf 15033172003) (lf 9731956871) (lf 9731956871)) (lf 16040452263) (lf 15906480325) (lf 2056411)) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 14295802005) (lf 3178761)) (node (lf 53330676293649) (lf 68723839311931) (lf 15906660517) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 828759099802173604) (lf 1613957) (lf 141303419363565)) (node (node (lf 7674638256168252850316) (lf 13087604776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 16040714439) (lf 1139548160517701820)) (node (node (lf 1261025489527685140) (lf 14227955796) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091751) (lf 16711950489) (lf 3408153)) (node (lf 1335331) (lf 12953559213) (lf 13208364209366475784230) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 10200834072) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 127007486173319) (lf 679987)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 15101206733) (lf 17249018097)) (node (node (lf 12550627475) (lf 16644833376) (lf 12550627475) (lf 12550627475)) (lf 136902151184567) (lf 53332555767885) (lf 3375401)) (node (lf 99517145063557) (lf 106115691372719) (lf 1941739) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 1441187619047604256) (lf 9298240007368015970476)) (node (node (lf 1207006484530069517) (lf 12080930868) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243495) (lf 1794243) (lf 16577781943)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 14698569875) (lf 3293443)) (node (lf 10403111055) (lf 1531963) (lf 192420575363150) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 811075) (lf 8855513644349823500462)) (node (node (lf 11745222791) (lf 1335403) (lf 11745222791) (lf 11745222791)) (lf 8781505959783715618958) (lf 15906480269) (lf 68727732019261)) (node (node (lf 12282159251) (lf 15435874371) (lf 12282159251) (lf 12282159251)) (lf 846777897163571348) (lf 1540278906820018198) (lf 3293455)) (node (lf 1581217) (lf 68723839311917) (lf 129757540286628) (lf 3522881))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 828759099802157192) (lf 1630279) (lf 141303419347153)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 1712209) (lf 17248936127)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (lf 7010591510958326464662) (lf 761947) (lf 3522841)) (node (lf 811043) (lf 139100905971885) (lf 1108016365720846502) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 100065759117336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 1630405) (lf 2023635)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320616) (lf 123709085556881) (lf 17248952513)) (node (node (lf 12684894363) (lf 16644882534) (lf 12684894363) (lf 12684894363)) (lf 106115288703145) (lf 12839492374438441861196) (lf 3522857)) (node (lf 12148121765) (lf 12953575599) (lf 1941613) (lf 3293535)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 141300197728441) (lf 13503521126143666798638)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 7315529805) (lf 140754200477880)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 1531274456545771588) (lf 3416479)) (node (lf 104464343318678) (lf 12685107355) (lf 6510223393) (lf 3178813))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 1859779) (lf 62129722695761)) (node (node (lf 82209907429028706310520840) (lf 2031651) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416622097) (lf 663631) (lf 1711436585126035516)) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (lf 1499191) (lf 2040023) (lf 3358995)) (node (lf 15100813465) (lf 106115557187765) (lf 61029942616135) (lf 3293509))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 12027736546106338197510) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 16644374568) (lf 10403094675) (lf 10403094675)) (lf 132503030849681) (lf 53331750395921) (lf 140754267586750)) (node (node (lf 12416393353) (lf 15772336214) (lf 12416393353) (lf 12416393353)) (lf 9076653869361651826838) (lf 14832853203) (lf 3211553)) (node (lf 1859747) (lf 1564735) (lf 9076870067985174806694) (lf 3424597))) (node (node (node (lf 10268778631) (lf 116558433779736) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 1712325) (lf 2056371)) (node (node (lf 10268876947) (lf 12214362166) (lf 10268876947) (lf 10268876947)) (lf 8855301943827363070096) (lf 16174948497) (lf 141304224751809)) (node (node (lf 14832328853) (lf 2031723) (lf 14832328853) (lf 14832328853)) (lf 136901614280873) (lf 14832853205) (lf 3260715)) (node (lf 1368103) (lf 1564859) (lf 13429734148749316948012) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 1581121) (lf 139104396091597)) (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 745549) (lf 2040055)) (node (node (lf 10268876933) (lf 126456051843126) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 5704933395) (lf 9482761497348356702400)) (node (node (lf 846764701211852940) (lf 138554572243056) (lf 846764701211852940) (lf 846764701211852940)) (lf 136901614182553) (lf 14832804045) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 9445602264933595480224) (lf 16175194319)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 14832771277) (lf 2072827)) (node (node (lf 47832446984199) (lf 138551351017536) (lf 47832446984199) (lf 47832446984199)) (lf 101716973740197) (lf 117112149942421) (lf 3358983)) (node (lf 35736342700049) (lf 9224227824150620029082) (lf 1859683) (lf 3326271))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 101716705222821) (lf 13758931077) (lf 13577312605488510795824)) (node (node (lf 6493974569610265067656) (lf 100066832859176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 14027448519) (lf 1153060609606910172)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 1396146124410372118) (lf 1745049) (lf 3326229)) (node (lf 12953329809) (lf 16980091067) (lf 13208364209916567371814) (lf 3162443))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 14430036103) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 16174948559) (lf 17249050865)) (node (node (lf 1794203) (lf 15033262176) (lf 1794203) (lf 1794203)) (lf 136901614297269) (lf 53332555817045) (lf 3211559)) (node (lf 99517413531813) (lf 106115691405495) (lf 909419) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 35738221944865) (lf 16980484269)) (node (node (lf 10268844169) (lf 11274616867) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 1794253) (lf 2023639)) (node (node (lf 12147925125) (lf 16644489270) (lf 12147925125) (lf 12147925125)) (lf 12148170899) (lf 14295916691) (lf 3227907)) (node (lf 990895282450497676) (lf 9150418326558640242840) (lf 6510305367) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 565315) (lf 16040911023)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 13758931085) (lf 2056379)) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (lf 101716973625493) (lf 990909030104334484) (lf 3211529)) (node (lf 1297089473536073744) (lf 68723570860085) (lf 15839543492) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 14295867589) (lf 132507192107217)) (node (node (lf 7674638256168252850312) (lf 116559507521576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 1261021641035644936) (lf 15772319828) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107859607) (lf 2039961) (lf 3424537)) (node (lf 303139) (lf 139101174472877) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 127008023044231) (lf 1666398938913718322)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 132503030800529) (lf 16174948557) (lf 17249018081)) (node (node (lf 14698111123) (lf 138553498501216) (lf 14698111123) (lf 14698111123)) (lf 101717107875993) (lf 68725987057749) (lf 3408169)) (node (lf 12148088997) (lf 12953575607) (lf 1958123) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 1441187618913386528) (lf 1957999)) (node (node (lf 9731940485) (lf 12214255651) (lf 9731940485) (lf 9731940485)) (lf 3154436111) (lf 1053962173398220994) (lf 16577650871)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 6863008549520194945170) (lf 8043744303020015894674) (lf 3318163)) (node (lf 12819062927) (lf 4228358203) (lf 1843297) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 57727112224777) (lf 1614019) (lf 1974385)) (node (node (lf 13892706439) (lf 1925283) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 8707854109071898083468) (lf 1711436586065690716)) (node (node (lf 14429642899) (lf 15436636262) (lf 14429642899) (lf 14429642899)) (lf 828761849185206420) (lf 1108003719927611542) (lf 3408145)) (node (lf 1843361) (lf 68723570810925) (lf 15839297700) (lf 3547567))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 56630687948871) (lf 141303419347121)) (node (node (lf 5570224147) (lf 11275165736) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 62128917192783) (lf 16846282943)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (lf 9076653869361651925158) (lf 745555) (lf 3162395)) (node (lf 1351843) (lf 16980091061) (lf 1071983720075411622) (lf 3244369))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 13356277897) (lf 2023603)) (node (node (lf 46732801122309) (lf 16644472884) (lf 46732801122309) (lf 46732801122309)) (lf 8855234388183685070992) (lf 132505178579089) (lf 17248821441)) (node (node (lf 14832378011) (lf 138553901154406) (lf 14832378011) (lf 14832378011)) (lf 106115288703129) (lf 12839492372788973043788) (lf 3162411)) (node (lf 11611185285) (lf 1581247) (lf 68727060930637) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 141300197695665) (lf 13503516619794991923246)) (node (node (lf 11610988677) (lf 1597475) (lf 11610988677) (lf 11610988677)) (lf 91277957943850287122137102) (lf 6241755205) (lf 2056315)) (node (node (lf 30238247673863) (lf 12885778496) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136125460) (lf 1531274456545771540) (lf 3449251)) (node (lf 104464343318670) (lf 16845873339) (lf 1585320401323032608) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3342715) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 1613893) (lf 62129722695729)) (node (node (lf 82209907429036952849072140) (lf 2031779) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 647239) (lf 139105067049149)) (node (node (lf 14429905047) (lf 2031683) (lf 14429905047) (lf 14429905047)) (lf 34638307680295) (lf 1761433) (lf 3391763)) (node (lf 12953329809) (lf 12953559227) (lf 57731273252903) (lf 3342661))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14430101703) (lf 1153054011731607728)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 62128917192721) (lf 140754267521214)) (node (node (lf 6789122479188201341064) (lf 131955757547606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 14832853147) (lf 3178789)) (node (lf 1351717) (lf 35738356244535) (lf 62129454243881) (lf 3473749))) (node (node (node (lf 11342520455) (lf 117657945423896) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 1613961) (lf 1859795)) (node (node (lf 99516071190675) (lf 13087719478) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 132506252353681) (lf 141304224686273)) (node (node (lf 12684845197) (lf 2031851) (lf 12684845197) (lf 12684845197)) (lf 136901614280857) (lf 16980353243) (lf 3309867)) (node (lf 30239724216359) (lf 12819292335) (lf 13429788191944845393964) (lf 3440993))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 35738356260913) (lf 139104396091565)) (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (lf 12684992653) (lf 12175328519692063703106) (lf 16712130791)) (node (node (lf 12147957909) (lf 12214689846) (lf 12147957909) (lf 12147957909)) (lf 3691405331) (lf 5839151123) (lf 3162371)) (node (node (lf 990879889287708812) (lf 16913465468) (lf 990879889287708812) (lf 990879889287708812)) (lf 7084382990303170461848) (lf 16980353237) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (lf 8486322021408760414342) (lf 9445602264933327044768) (lf 16175194287)) (node (node (lf 1216014783430656015) (lf 14362001443) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819226791) (lf 15906513101) (lf 16980599003)) (node (node (lf 10256777044238822162438) (lf 14227767363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 99517816152213) (lf 14832804037) (lf 3383707)) (node (lf 53328528744465) (lf 1548349) (lf 13060772241828601151522) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (lf 101716168319113) (lf 1745093) (lf 13577312605488242360368)) (node (node (lf 7674566190327676371080) (lf 105564391079976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 16040730831) (lf 1153060609606910140)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036613654) (lf 2040033) (lf 3277079)) (node (lf 15100813457) (lf 106115557138605) (lf 13208337187768711561254) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 16644177936) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064430754) (lf 15503777927) (lf 811091)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 14027448465) (lf 17249050849)) (node (node (lf 12550627475) (lf 15772418144) (lf 12550627475) (lf 12550627475)) (lf 106115288719529) (lf 68725987057755) (lf 3227943)) (node (lf 95119098552453) (lf 12953575611) (lf 876643) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1441187619047702576) (lf 15906480301)) (node (node (lf 11342585993) (lf 11275624488) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 1695939) (lf 2023607)) (node (node (lf 14295408773) (lf 138550679928886) (lf 14295408773) (lf 14295408773)) (lf 12550856883) (lf 14698602707) (lf 3252619)) (node (lf 990895282853150860) (lf 9150449853405433495704) (lf 6510272591) (lf 3522869))) (node (node (node (lf 78582687194285503361908741) (lf 3359091) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663433) (lf 581699) (lf 131407143362735)) (node (node (lf 11745239183) (lf 15436374118) (lf 11745239183) (lf 11745239183)) (lf 16040583343) (lf 15906611405) (lf 16846119099)) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (lf 103915996881045) (lf 1761367) (lf 3293453)) (node (lf 1319065) (lf 35738221977645) (lf 15839543460) (lf 3473729))) (node (node (node (lf 79187223900077411688054791) (lf 83572547584016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 828755251310133384) (lf 13758931077) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 16040714383) (lf 17249034479)) (node (node (lf 1261025489527685128) (lf 131955623329876) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 100617327796375) (lf 1117015867253227672) (lf 3473689)) (node (lf 319523) (lf 16980123837) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 8486466157489704943750) (lf 2056439)) (node (node (lf 29138736029701) (lf 12080472116) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607889) (lf 14027432081) (lf 17249018049)) (node (node (lf 14698373275) (lf 15435915366) (lf 14698373275) (lf 14698373275)) (lf 136901614297257) (lf 68725987057741) (lf 3424553)) (node (lf 11342749829) (lf 12953575607) (lf 1925347) (lf 3162463)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 106115691421881) (lf 62129856897103)) (node (node (lf 11611021453) (lf 12215148598) (lf 11611021453) (lf 11611021453)) (lf 7449468967) (lf 1679437) (lf 16712130745)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1744981) (lf 3326211)) (node (lf 855771900466610318) (lf 4094124083) (lf 6510321745) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 10920688686960707141640) (lf 1630403) (lf 62129856946257)) (node (node (lf 13892968591) (lf 16107044899) (lf 13892968591) (lf 13892968591)) (lf 35737416622121) (lf 1695823) (lf 1711436586065690684)) (node (node (lf 118209782145171) (lf 1597547) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 1761493) (lf 3457297)) (node (lf 10805780625) (lf 11658630518499585720364) (lf 1892455) (lf 3178821))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 483375) (lf 56630151012359) (lf 1153054011731837136)) (node (node (lf 82814444134824463330082835) (lf 15771959336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783057) (lf 62127843434513) (lf 140754267586798)) (node (node (lf 12416393367) (lf 126458199326806) (lf 12416393367) (lf 12416393367)) (lf 9076653869361651925142) (lf 1007707) (lf 3244315)) (node (lf 1368227) (lf 16980091053) (lf 1108012517094375590) (lf 3375445))) (node (node (node (lf 9731907719) (lf 10201096216) (lf 9731907719) (lf 9731907719)) (lf 7315234829) (lf 1712327) (lf 2056419)) (node (node (lf 10182836929063844724740) (lf 138550545711156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8855301943827497320592) (lf 16175079633) (lf 141304224751857)) (node (node (lf 10403094669) (lf 16107044971) (lf 10403094669) (lf 10403094669)) (lf 136902151184565) (lf 15101305051) (lf 3195179)) (node (lf 12148056197) (lf 12819325111) (lf 68727060930605) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 7121298999747529801888) (lf 16175194343)) (node (node (lf 13758472325) (lf 1335363) (lf 13758472325) (lf 13758472325)) (lf 11879702695) (lf 7315497029) (lf 8389615707)) (node (node (lf 47830433718279) (lf 15772155968) (lf 47830433718279) (lf 47830433718279)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 3457285)) (node (lf 104464343285902) (lf 12819325107) (lf 15101305041) (lf 3309885))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 46734412128261) (lf 62129454063665)) (node (node (lf 82209907429036952849072136) (lf 16912449571) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605737) (lf 7449731143) (lf 141304224653533)) (node (node (lf 118209782145159) (lf 2031811) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 1843413) (lf 3178773)) (node (lf 15101075617) (lf 139101174472891) (lf 56631493189671) (lf 3227975))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 15503843527) (lf 1153054011597390000)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 12396644407632502292496) (lf 140753999085758)) (node (node (lf 155037179789339) (lf 16644751446) (lf 155037179789339) (lf 155037179789339)) (lf 106115288719541) (lf 14698569883) (lf 3227941)) (node (lf 29140078370853) (lf 35738356211759) (lf 197919140266024) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 1712265) (lf 1859763)) (node (node (lf 12147925139) (lf 116560447045686) (lf 12147925139) (lf 12147925139)) (lf 3691421747) (lf 1728595) (lf 141304224555201)) (node (node (lf 14832607387) (lf 16912449643) (lf 14832607387) (lf 14832607387)) (lf 106115288604825) (lf 15101305037) (lf 3326251)) (node (lf 56628003282983) (lf 12819292335) (lf 16980517101) (lf 3473761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 35738356260897) (lf 132507057627309)) (node (node (lf 11342520453) (lf 16644243480) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 1695949) (lf 16712130743)) (node (node (lf 14295441557) (lf 15772074038) (lf 14295441557) (lf 14295441557)) (lf 12282405043) (lf 14430150867) (lf 3187075)) (node (lf 990895282853200020) (lf 9150449853405433594024) (lf 16980353229) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 9445602263833815416992) (lf 132507191861423)) (node (node (lf 1216014783430647814) (lf 14362632278) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11745419407) (lf 14832738501) (lf 16980598971)) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (lf 103916265447589) (lf 14832803989) (lf 3408135)) (node (lf 53330676293657) (lf 35738222026805) (lf 1892579) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 14295801989) (lf 13577312604388730732592)) (node (node (lf 7674638247921714299016) (lf 11274838056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 14027448463) (lf 1153060609606779068)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 1843353) (lf 3375385)) (node (lf 15101075617) (lf 12953559221) (lf 13208364209916567142438) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 127008023109831) (lf 811059)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 123709085573265) (lf 17249050817)) (node (node (lf 14698111123) (lf 131956428636256) (lf 14698111123) (lf 14698111123)) (lf 106115288719513) (lf 68725718605909) (lf 3309863)) (node (lf 11611218085) (lf 12953575611) (lf 1007723) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 1441187619047702560) (lf 139104127393965)) (node (node (lf 11342651529) (lf 12080021539) (lf 11342651529) (lf 11342651529)) (lf 4228259887) (lf 1794255) (lf 16577781975)) (node (node (lf 14295670933) (lf 12885450816) (lf 14295670933) (lf 14295670933)) (lf 12282388627) (lf 14430134419) (lf 3260675)) (node (lf 10805797015) (lf 9150449853405299277976) (lf 192420978049102) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 57727112241161) (lf 680003) (lf 16040714415)) (node (node (lf 13892722831) (lf 1925155) (lf 13892722831) (lf 13892722831)) (lf 16040452239) (lf 14832738445) (lf 2072701)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 846777897163571364) (lf 5839052823) (lf 3211535)) (node (lf 1319057) (lf 68723839311925) (lf 15168209060) (lf 3506497))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 828759099802173576) (lf 14295801989) (lf 141303419363505)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 1071971074416623758) (lf 17249034431)) (node (node (lf 1261025489527668744) (lf 16644735060) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 1794139) (lf 3490073)) (node (lf 417827) (lf 12685058221) (lf 1108016365720846534) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009381) (lf 14027382981) (lf 2023651)) (node (node (lf 46730922074117) (lf 15772057652) (lf 46730922074117) (lf 46730922074117)) (lf 7084346957107568115856) (lf 132506252353741) (lf 17248952545)) (node (node (lf 10805797013) (lf 131956831289446) (lf 10805797013) (lf 10805797013)) (lf 136901614297241) (lf 68725718556749) (lf 3457321)) (node (lf 99517413499013) (lf 12953575599) (lf 2056427) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 106115557171377) (lf 62129856897071)) (node (node (lf 13758505101) (lf 12885426211) (lf 13758505101) (lf 13758505101)) (lf 4228243471) (lf 5436448837) (lf 17249018041)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 51132995510293) (lf 3350935)) (node (lf 87971266216078) (lf 12819341499) (lf 6510321697) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 1728707) (lf 62129856716849)) (node (node (lf 927837190414786694) (lf 16107462768) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 5436465223) (lf 1711436586065559612)) (node (node (lf 12282159239) (lf 16107044931) (lf 12282159239) (lf 12282159239)) (lf 846777897163456660) (lf 1843415) (lf 3522833)) (node (lf 12953329817) (lf 11658900734477227950124) (lf 57731273482279) (lf 3195205))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 876591) (lf 56630687883271) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 62128917192781) (lf 1153058960071049406)) (node (node (lf 12416393365) (lf 14362173526) (lf 12416393365) (lf 12416393365)) (lf 9076626847213796245654) (lf 745499) (lf 3293467)) (node (lf 1466531) (lf 9298023808194401697964) (lf 1108016365720617126) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 1630345) (lf 2056403)) (node (node (lf 10182981059645083369476) (lf 105565330604086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8855301943827497287824) (lf 15101206673) (lf 141304224751841)) (node (node (lf 12684845205) (lf 16108052592) (lf 12684845205) (lf 12684845205)) (lf 101716973658265) (lf 139103053766869) (lf 3244331)) (node (lf 6641602578041397330052) (lf 12819325111) (lf 62129722466349) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 9445602264933595545776) (lf 132507192058063)) (node (node (lf 13758734477) (lf 1597603) (lf 13758734477) (lf 13758734477)) (lf 12819243183) (lf 7315628109) (lf 8389615675)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 3514795)) (node (lf 104463940632718) (lf 16845889723) (lf 17248821409) (lf 3211583))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 1459208065340948484) (lf 13577312605488510992464)) (node (node (lf 97316511015053) (lf 16912769148) (lf 97316511015053) (lf 97316511015053)) (lf 62125695672361) (lf 909391) (lf 141304224653501)) (node (node (lf 7896026202252887867526) (lf 16912449603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036711974) (lf 16711950549) (lf 3227925)) (node (lf 10805780625) (lf 12685107381) (lf 61029808136231) (lf 3293511))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 13893165191) (lf 1007715)) (node (node (lf 12013756563) (lf 105565196386356) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 12396716465226540220432) (lf 137455464202430)) (node (node (lf 1269907) (lf 138552827412566) (lf 1269907) (lf 1269907)) (lf 101717107974313) (lf 1126020867820241050) (lf 3309861)) (node (lf 29139809902597) (lf 1432179870104240174) (lf 197919610052648) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 114362498449544) (lf 1728691)) (node (node (lf 14295408787) (lf 117659958689846) (lf 14295408787) (lf 14295408787)) (lf 3959857203) (lf 5839167571) (lf 141303956250817)) (node (node (lf 12684894357) (lf 16913358972) (lf 12684894357) (lf 12684894357)) (lf 136902151184553) (lf 16980386013) (lf 3408175)) (node (lf 30239321546759) (lf 1564855) (lf 16175177933) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a350c5e70d41 0x12124c3c1210246 0x26262cd84d70b16 0xe944c5c5850d91) (w 0xd443398358931b 0xd6641a87fa86a3 0xf3c19b498f8e96 0xd524c8c10b03de)) (q (w 0x7a419b4993860e 0xa040c149958216 0x198428c499784fe 0xfc413249998d66) (w 0x12ac05043e787ce 0xbf4078831a8957 0x267642587e09337 0x1d1c4cfc84b0f1d))) (q (q (w 0xbf40a483411343 0x20fa4d2c0f11347 0x26a63fc89a79082 0x26ae033806b000d) (w 0x17424d6c2af016d 0x5224d7c6730cfa 0x17f436149b1823e 0x26d64ce87469367)) (q (w 0x1b0a4dbc2fd0681 0x13fc28d49b98d46 0xcd412283309377 0x57c07e8182848b) (w 0x1acc4d38822937b 0xe0c46249bf8c7e 0x1b844dc49c19242 0x271633686c29387)))) (q (q (q (w 0x271e479854111c9 0x272649085411225 0x272e2a58543129d 0x221c4e6c54110f1) (w 0x151c4b449cf9396 0x151443e49d18a96 0x1b1a4e9c9d1110e 0x1f524eac6a30dce)) (q (w 0x24824ebc7e11096 0x1ea24ecc969037a 0xe044e049db9082 0x1bb4370892293bb) (w 0x278641c87c493bf 0x27044ee837d11b1 0x277642587f69383 0x20b6392882d0cd5))) (q (q (w 0x278e1bb837b11b1 0x1e1a4f2c40104c9 0xfcc36c49e7906a 0x2614373892093d3) (w 0x20a43f249eb93be 0x267c3c149ed9016 0x27c61ff835093df 0x27ce34683ff06a9)) (q (w 0x1fe44fac8410fad 0x27e62fe85aa93ef 0x1ffa4fdc4610ba9 0x27fe3d789fd9002) (w 0xc72500c9db0f09 0x221a501c7190f0a 0x2704436887306fe 0x281e41a87d8940b))))) (q (q (q (q (w 0x23ca504c8470d6d 0x278e4f188c10706 0x1e9a505c6a30d89 0x267c3d34a0d9096) (w 0x652508c33f141f 0x19cc1984a13835a 0x285e16d8264942b 0xcfa50cc54b11e5)) (q (w 0x65a149c2970526 0xbf418e4a1b835a 0x287e2fe86ca943b 0x1f2a510ca0f0821) (w 0x964242877b0fe6 0x17ac31282649447 0x289e1858330944b 0x1092514c4630035))) (q (q (w 0x1df2515c1b707e6 0xd523bec2590e2e 0x84c1a84a2d8d1a 0x672518c3eb145f) (w 0xf4c3634a3387e6 0x28de13b8264946b 0x6a51cc8410f09 0x242a49ec8bb127a)) (q (w 0x1b2a51dc36b0706 0x1e2a51ec5870c06 0x29063ee8a3f9002 0x291628e8a43863a) (w 0x152c4ae4a4785fa 0x27dc2cd4a498a76 0x292e187801a93ef 0x992526c3d30661)))) (q (q (q (w 0x28042094a4f87ee 0x27de4fb851e94a3 0x1a62529c8010fb9 0x1a6252ac6830dc2) (w 0x10d45144a5786f2 0x296617482509453 0x296e0e981d50499 0xfbc1f2827d04c9)) (q (w 0x297e425880694bb 0x2986338867f06ad 0x124a531c6a50abd 0x19a428e4a658af6) (w 0x29a63bd825894cf 0xd5a535c57f1469 0x85434884651496 0x14440b3855e9497))) (q (q (w 0x1c9440385c094db 0x29be0de8a32900f 0x75c44a869306ad 0xc1c5264a7183aa) (w 0x29ce174824e949b 0x29d60e083cd084d 0x16ba53bca0f081d 0x210a53cc03d0076)) (q (w 0x280418d49e793ce 0xb1c374895a94f7 0x17c42d64a7d8826 0x24c0614a7f83b6) (w 0x21bc1b188709503 0xdbc1bd88dc9507 0xa7420e4a839506 0x1bb44894a85854a)))))) (q (q (q (q (q (w 0x276e4ed883e950f 0x2a263c288410ed5 0x104c3b688350f55 0x2a3625486109517) (w 0x1a02547c4450b5d 0x1c844244a918d5a 0x19a418d4a938d6e 0x2a5e0d7819c952b)) (q (w 0x1c2a54cc6a30da9 0x1c3bb8a9b9066 0x2a7e21d85aa953b 0xa0c3084aa18be2) (w 0x942551c5ab0b5e 0x2a96308827d0506 0x992553c1650315 0x20d43b64aa987a2))) (q (q (w 0x2aa2412c8251557 0x2a6c3e34aa98782 0x1b7a54dc485000e 0x1b3c1aa4aad8cf2) (w 0x1ada367c30f0d02 0x1e3a557c59b1352 0x1e3c1a149dd93ba 0x113c5514ab18e4a)) (q (w 0x2ad617e83189567 0x16aa55bc3070665 0x2a843594ab98be2 0x58c2af4abb8a32) (w 0x58c2bd855e957b 0x2b0630485aa957f 0xcfa561c6090b59 0xf541324ac585fa)))) (q (q (q (w 0x161c5324ac78786 0x2b260f585ac94cb 0x38a38ac7170e29 0x194c54647178616) (w 0x16b412885af04fa 0x992546c37903d6 0xccc19883f504fe 0x6a565c3071326)) (q (w 0xcc40858acd81fa 0xebc4378a83060e 0x1a02567c339074a 0x2a7c28c4ad1861a) (w 0x2b4e40087e6953f 0x1ed421f4ad58f2a 0x12143e187b58e0e 0x1aa4249849515af))) (q (q (w 0x220c34283ff0dbe 0x2a8a56cc8751102 0x1c343e38485092a 0x21c429889870e16) (w 0x146c21d802915b2 0x1c6c3f087d90a32 0x10d441e88430e4a 0x220c2e585cd08a2)) (q (w 0x117443a888110d2 0x21e4444856b09fe 0x21ec2c5858d0a82 0x2b3419b498788c2) (w 0x9941bc81e31322 0x21bc15283f90442 0xe941d78acf0dbe 0x75435986b90d36))))) (q (q (q (q (w 0x11c455c49919106 0x15ac4c38991159f 0x172c02f84351112 0x1bb443986850b9a) (w 0x289a4c3c54110f2 0x265400d899181fa 0x2b661868264944f 0x261a526c10b1499)) (q (w 0x16ba4c3c6e90dc2 0x1a943404adb83b6 0x124c307826495bb 0x1b2c36386a50d4e) (w 0x1aca532ca65158e 0x10ec2d74adf9572 0x2b8e0d8819c95c3 0x10824d4c9a90b35))) (q (q (w 0x11c42d74ae587c6 0x1a642e58ae7847e 0x1b72574c9870d0a 0x100c1c28aeb8692) (w 0xa9436e4aed862a 0x2bbe02f81d50442 0xda45418aed10e5 0x17345748aef0672)) (q (w 0x261e4c386850d32 0x1f6438d88430d65 0x103a574c51b1507 0x124a500c31b1402) (w 0x196c32b84c30c0e 0x2b9c11044c3886a 0x1a1436e82a50d32 0x172c2e6805f03aa)))) (q (q (q (w 0x196c13e865495cf 0x2b9c575869895db 0x1ad2573c5cd0d0a 0x1aac1324aeb9572) (w 0x104c4ed86b495df 0x2b541a14af1875e 0x2bd62a088fc95e7 0x1ad257bc5411195)) (q (w 0x1c843a84af98bea 0x10941e483e68ea3 0x1a6257dc1b1084e 0x281c4214afd8d0a) (w 0x10ec359851f15ff 0x2c062d685af0be2 0x1f7435b86610a35 0x1e2c38d871f1086))) (q (q (w 0x6c421047878f0e 0x1c3438580069607 0x1c6c3ec851a960b 0x1adc18d88430cd2) (w 0xda434c4b078f0e 0x1acc550851e9613 0x2c2e0ed85b29543 0x19a428d4b0d8be2)) (q (w 0x2c3e3c287d7063a 0x1ada588c1610331 0x198c1a14b13874a 0x2c5e036814c962b) (w 0x2a4258cc1150689 0xebc5834a918a1a 0x12743594b1b81e2 0x1c1c40a85f8963b))))))) (q (q (q (q (q (q (w 0x2b3258fc4850f86 0x2b641aa4acd8076 0x147a590c1d50436 0xc1c1974b2381ca) (w 0xd661ac876c964b 0x2c84186839f0d01 0xe7e10d81d504ca 0x1e5a3b6c7210ee1)) (q (w 0xc2c00d47718e42 0x9923cbc331132a 0x5840c44b218422 0x28760788a1c964f) (w 0x9623c6c7210f19 0x17c43594a9d953a 0x2cae0f88b249653 0x2c3a596c363156d))) (q (q (w 0x76c5704b2f81e2 0x3c43eb8b2f0a3e 0x198c3c3831a95c3 0x2c6c1d780f1165f) (w 0x2cc646288c11637 0x1b7a599c77704b1 0x1a6c19f8b3587b2 0x1e3c42186b30cc6)) (q (w 0x1f543ec87250e36 0x146c33086b2966f 0x2ba259cc7d5107a 0x121259dc6630cd2) (w 0xf1c5134b3d8f8e 0x2d061dc8264967f 0xefe1e783bf04c9 0x2d0e1bc87978f2e)))) (q (q (q (w 0x1ae25a2c91d077d 0x198435b4b4793b6 0x1f5c41f85191693 0x20a44134b4b8e32) (w 0x191c5a6c7fd104f 0x1ba44c14b4f8b36 0x19e419a4b518dc2 0x1aa455e4b53946a)) (q (w 0x2d5e16e826496ab 0x2d663c288410e91 0x1e143eb8a670639 0x191c390882a96b7) (w 0xec19847218f62 0x2d7e13f833096bb 0xc721cfc1f1073d 0xdfc34c4b6181e2))) (q (q (w 0x37e06f831296c7 0x1b225b2c3631649 0x1eac2084b678c16 0x2dae1b1899296d3) (w 0x2b825b6c60b0b59 0x26840a64ae19082 0x27d43a44b6f868a 0x1c1c382800696e3)) (q (w 0x2dce0b1819e8e0f 0x662513c379144d 0x1f5c28d4b7582be 0xdd44914b778e32) (w 0x2cfc542822096f3 0x6840d38923078e 0xb1c5a84a8583aa 0x248c108841311b6))))) (q (q (q (q (w 0xcc41d283c7077e 0x1a64542814901ca 0x2dee4bf81d50d0a 0x13e423784ed1545) (w 0xa7443381af0196 0x236c110806d054e 0xd0c17d8b7b06f2 0x1c7c3a387a70f2a)) (q (w 0x14c43f087e70e4a 0x114421a890d023e 0x172c02f81f903aa 0x11be03184ff12fe) (w 0xefc5b28acd0661 0xe7a566c30706c6 0xec00d80db01ae 0xc1c2e58b650662))) (q (q (w 0x17c4bf868506c6 0x1a021cfc43503aa 0xe5c1cd8b6b01ba 0x7d40f8801b04ca) (w 0xc1c238839f0b5e 0x75434284350436 0xe6e4bf85cb00be 0x5340d38b791509)) (q (w 0x14c43f087250e8e 0xe6c486846f023e 0x261c02f8451086a 0xe6e230895f09fe) (w 0x14c41cfc99d0f05 0x11be27f811f143a 0x1d343b7c8290edd 0x26ac0a78235150b)))) (q (q (q (w 0x12143e3870d0e16 0xb1c22e8493092a 0x1b7c36e86a916a2 0x14c408c858d0b16) (w 0x7e43428451086a 0x22f44bf897d0b9a 0x1c125bcc1a7127e 0x15a4382c0070f6a)) (q (w 0x1ed6033806b0232 0x5225bdc1190e09 0x2c3c5ad814f0f6a 0x1f8c39287190e8e) (w 0x248c0d38b790fc2 0x8541b4834911b6 0x22f4228846f121a 0x11be07884ff127e))) (q (q (w 0x47c4d889b50a61 0x6bc0cc47b589fe 0x1124249801b02ce 0x53c036886708ba) (w 0x14743eb87190e92 0x16bc2d6843b0952 0x8541a5834911b6 0x10d40d387b5121a)) (q (w 0x172c02f81d508a2 0x76c07884ff12fe 0x257c1cd88f508de 0x1f8a0b3c98708c2) (w 0x1ed4298859715c2 0x248c1b4890d023e 0x13fc2e5845102ce 0x23d4078846112be)))))) (q (q (q (q (q (w 0x1a620b3c9870736 0x2b86342846f93be 0x1474033806b16f5 0x1d1c3ea814f0292) (w 0x15a40d380f109fe 0x13fc1ff8b7896b7 0x1ed4486821511b6 0x2de622880f1034e)) (q (w 0x1c9438c8b5b161d 0x2b6c5bc87e10fc6 0x1ed4486821511b6 0x59c2388ae1034e) (w 0x11441cd88f501e2 0x11844af89870b96 0x14c20b3c93f117a 0x47c17e839b95e6))) (q (q (w 0x2b8637688f695b7 0x13fc2b58b1b15b6 0x17841398a2295e7 0xc0c1ee86b30d6e) (w 0x162c24b81cf0cc6 0xd0c1a2842b0b1a 0x20f43ca85190b36 0x1c9438f87d50fee)) (q (w 0x47c29887e10fce 0x2c3e0d384ff0ad6 0x8dc5adc6390b35 0xb1c38c876b0ff2) (w 0x7ac28c88c30fae 0x16ac2d6843b03b6 0x2de6484856b0be2 0x230c34b82110f2d)))) (q (q (q (w 0x1c08e814d00ce 0x26243e3870d0e16 0x134c07280e901de 0x1fe43ec859b0a36) (w 0x210c38c871b0e92 0x23e427f81d5107e 0x1e5e4828893120e 0x289c11082a50dbd)) (q (w 0x1ae435983a50d36 0x23744848b790f2e 0x17c0ea8685086a 0x13fc2b585cb0b9a) (w 0x11440fc8b0f034e 0x35c36747978dd2 0xcc401d801b01b6 0x1b3e183836316ca))) (q (q (w 0x103c08a83d916d5 0x1c643a487a90292 0x27ca587c51b0fae 0x2bba5bcc30706c6) (w 0xd3c36f8aef8bde 0x394596827f16f2 0x75436783a5161e 0x1b3e34d86de869f)) (q (w 0x1ea438c883f0d6e 0x20fc55d4b0f8826 0x110456f4abb8fae 0x26ac08e804c96f7) (w 0x146c07480ef000e 0x2dec421871b0fb2 0x1c9c3d48411052e 0x1dec12c8abb0e32))))) (q (q (q (q (w 0x1f2c38687130e16 0x124c24a84850f8e 0x162c36f869b0d52 0x2c3c1d883a90b1a) (w 0x230416383ff08ba 0x23b444788ef11e2 0x85410d834f11c2 0x1a1421a86e90f2e)) (q (w 0x172c2e6805f03f2 0x69c228856b09fe 0x1e5e10d8acc869f 0x1f1e28d8b710291) (w 0x237a55dcb710a35 0x86c376891d159a 0x198c56f4acd83aa 0x1e5428c83430876))) (q (q (w 0x1c9438f87d5107a 0x47c29887e10fce 0x2b3427f86ed11ee 0x17c0fc8435069e) (w 0xd3e228856b0b96 0x2b360e581cf16c1 0x2b3a56fc6a90dbd 0x14443404acf8b96)) (q (w 0x110400d8493061e 0x16bc22485e908ba 0x75434284350b5a 0x1a6c0ed85cb00be) (w 0x2b3c59d86b316c2 0x1c6c38f88430f16 0x2bcc28d87d90fba 0x114427f834f01e2)))) (q (q (q (w 0x24521a7c56b03f2 0xd3c2b58b1b0dda 0x1f764c3846115ce 0x2bce1bc81d5167d) (w 0x1c43f688370e51 0x136c28080230b22 0x166c28d851f0972 0x1fe43ec811b029e)) (q (w 0x1c6438d83430e92 0x1c9441f88430f1e 0x256c55c8b390d66 0x24540d3856b0dd2) (w 0x146c55c8b368fb3 0x2cea3f6c56b0cc2 0x2bcc3f687d91572 0x1a1421a822908e2))) (q (q (w 0x172c2e6805f03f2 0xd3c3ee88e70ad6 0x261c230816715ce 0x53c08b89aa8fb3) (w 0x20fc55047ed8292 0x1fb43a487190fae 0x9643bb870d0e16 0xb1c58783b10752)) (q (w 0x24a42b586e912b6 0x24540d38957114a 0xa2c15286ed0d9e 0x23fc3ec8221119a) (w 0x173402f81d50d0a 0x59c573834f0b96 0x10d43cb898708c2 0x239c4ac805f03aa)))))))) (q (q (q (q (q (q (q (w 0x59c573834f0fba 0x1e5a367c98708c2 0x2d0c110479783aa 0x2ab419847d983aa) (w 0x2ae435c47ed854a 0x29f43d48719107e 0xe941e38915034e 0x14623f6c4710fda)) (q (w 0x198454f4aa18876 0x1f5c35c86b70be2 0x14045504a9f907e 0x24a424c84851572) (w 0x2c543594aa192ae 0x1342cd84c11542 0x1c6c391878f0ff6 0x5343a3874b0e4a))) (q (q (w 0x1f2c4d580070236 0x1dec38687130e16 0xec41d482590eee 0x15ac3eb883f153e) (w 0x69c4ab88a51252 0x1f5e08d814c8e37 0x1c3438589ab000e 0xec41d482590eee)) (q (w 0x1c643a487a914fa 0xdd448a81a70e36 0xa2c10888cd0fda 0x3bc3cb88ff0fb2) (w 0x239c36780e501d2 0x22944ab89590fba 0x114421a834f1252 0x173402f81f90d0a)))) (q (q (q (w 0x2b9c23089870b96 0x277a0b3c1670ad6 0x58c249434f8d5e 0x1c2e41a874a8d9f) (w 0x1c6e0a4870d8f56 0x1d2e0b1830d0745 0x1b5a3bbc6e102cd 0xa9453247d98d46)) (q (w 0x241c3eec6a30dae 0x1fee1a487d88fdb 0x1fea483c3d90689 0x1a640ea87ed0d0a) (w 0x11742e684350d0a 0x1f723f6c1670eee 0x1f623eec1d512b2 0x1c7c3ca834507b2))) (q (q (w 0x13fc08f85310fce 0x173422e84350fba 0x59c34287770fda 0x11440fc898708c2) (w 0x24541b488fe82cf 0x173415287d88e3f 0x252c53247778d0a 0x75421a845d0a82)) (q (w 0x1f823bbc77702ce 0xbf41a147dd941a 0x1fee23089428fdb 0x16aa3bbc6e10eed) (w 0x19a41a149ab8882 0x113c2d74a0d8a62 0x1e3c3f08a0c94cb 0x28360d8841c8fc3))))) (q (q (q (q (w 0x104c53ec70d0299 0x2a8608f87e0953f 0x2622549ca930f61 0x1c943fb859b0972) (w 0x289a4c4c11f0fc2 0x289e0ea8211077e 0x104c1d883a904b1 0x1c9438987a70ef6)) (q (w 0x47c4c487e10f96 0x114416384611286 0x69c4a489251142 0x1dee374894c8e27) (w 0x254457381f90e26 0x1c4e4c3877702ce 0x6340c380970d9d 0x2b9a4c4c85b035e))) (q (q (w 0xe944c44ab98dd2 0x524209806d01ca 0x1c943a387a7029a 0x11744a1811f0fc2) (w 0x2ae44a682c708c2 0x88414587130ac2 0x1e5c47e8a271196 0x7542288435034e)) (q (w 0x252c4c3805f03f2 0x2b9c54381670a82 0xc62389c1670a82 0x1e0c41e86b514fe) (w 0x1f845438725075e 0xbf456d811f0cc2 0x2b9c2018a868e4b 0xb1c578479782ce)))) (q (q (q (w 0x232c3cb8913034e 0x2b9c39288fd042a 0x7e42e5877712a2 0x59c38988e508a2) (w 0x1b7a3cbcacf130e 0x1e5c34d87e187fe 0x1c9447e85cd0d0a 0x172c3bb895115ce)) (q (w 0x1c4c472845103f2 0x53a389c98702ce 0x1c4c3bd472581da 0x59c3fd816715ce) (w 0x1c4e0af818682cf 0x3220b3c54102cd 0x198c35b4777812a 0x1e1441f877b8636))) (q (q (w 0x1e163fc87198e32 0x1d4a3cbc7a9081d 0x28fc18d4753906e 0x4540ce47fb8e9e) (w 0xc3c340483f829a 0x57c07149878a16 0xc3c51fc0ff1313 0xfe436f4a7f8a16)) (q (w 0x211c3c5877a9573 0x2b3e4ff859a8ef7 0x59a56dc07d0189 0x212c3b441678a96) (w 0x1bd432d478f8f1e 0x2bce0d6819c95e3 0x164424289e10fdd 0x27860498ada8b23)))))) (q (q (q (q (q (w 0x1b7a1ccc39907ad 0x98c355822107ee 0x1aac55c43d783aa 0x2de15380b69573) (w 0x1ffc40087af0825 0xb1420947ff8b36 0x2b5656a853095b7 0xf145a04347868e)) (q (w 0x2c3e0fa8332878b 0x31c11a806d10bd 0x16ac2d784b103b6 0x2cde4f7831a962b) (w 0x283e2088a0f0689 0x1b3a59fc3630d31 0x10d40ce81990996 0x2d0625485ac8d9f))) (q (q (w 0x209411d4b438b5e 0x124c30689aa96f7 0xf5c36f82650d52 0x17c21a868503aa) (w 0x1bac4b285cd0b96 0x1174114816715ce 0x25121ebc3ff0436 0x2df60b380f10a82)) (q (w 0x2a8a5bfc71b0825 0x11c44258769162a 0x254c550847708ea 0x25942e5845108c2) (w 0x24042a5887d058e 0xf5c11082a7053a 0x259c37086ed122e 0x75411481f90dd2)))) (q (q (q (w 0x59c57386eb00be 0x2df459b834287af 0x25ac0fc83af05fa 0x240437689170dc2) (w 0x59c1eb88cf042a 0x23a22e5cae70dd6 0x10d408f85cb144e 0x854480896500be)) (q (w 0x1bac0b383d7119e 0x254c0b389d315ce 0x11840b38ae70dd6 0x172e57f86b687af) (w 0x289e1e28b2b04c9 0x2a8629886650b81 0x108421382e107cd 0x2c5605a819a95cf))) (q (q (w 0x32a2e5c5cb0a35 0x169c2ea4b7d815a 0x2540c64b818d0a 0xa8c13c82f29707) (w 0x2d925c2c4250842 0x9925aec30716ba 0x1eda5b2c3bb0792 0x27b429847b79072)) (q (w 0xfa45134b878b8e 0x1712513c35307c6 0x169c2e84b898cca 0x200440685c49717) (w 0x2d923f3c7e70cce 0x2036212842707d2 0xb5c1328b6515c9 0x1702572c80d05c6))))) (q (q (q (q (w 0x1f9c1a34b8d8cbe 0xb8c1f343478a62 0x202a3f3c421084e 0x41419b480b9052) (w 0x2e4614e8424971f 0x14c25c9c21b06a5 0x2e242984b9589fa 0x2e5e1f182649713)) (q (w 0xcda5ccc1610745 0x1b125cdc02f0062 0x13fc4aa4b9d8bfa 0x1bf45354b9f928e) (w 0x28de14f8a369743 0x14625d1c0530ba9 0x19d436b4a839506 0x2e9e33e832e974b))) (q (q (w 0xcca5d4c6890ba9 0x1c540034bab8cfa 0x2eb634485d08e2b 0x10825d7c27d0b61) (w 0xd4a5d8c3a507b2 0x6725c8c3e91722 0x2a40654bb3815a 0x2ede1fe8a4e976b)) (q (w 0x2ee61ec86130dad 0xd5a5ddc2a906a5 0x2ef61838993054a 0xcca5dfc6911325) (w 0x184c36f4b5f96be 0xb1c16288629783 0x1ec63d987b09787 0x6325e2cbb71325)))) (q (q (q (w 0x9dc1784bc7806e 0x2b2e5de8aca9793 0x133a5e2c68d1789 0x16c1a94bcb815e) (w 0x26ae2ff89aa979b 0x25c25e7c2a315dd 0x18945774bd18bb6 0x1b625e9c6dd0db2)) (q (w 0x198c34d834107b2 0x2f5e2f98ad697ab 0x27ca5ecc7b10821 0x2f4a5edc307025a) (w 0x1a2430e8ab913ca 0x2f7633a85b093cb 0x2bbc13283f90db1 0x1b6c33686dc97bf))) (q (q (w 0x1b7626689ac8db7 0x2da01cc0390955 0x75411240b780ae 0xc4e0eb8312844b) (w 0x18c2236c43508d9 0x10dc28944ab8bd6 0x8860ea82208a27 0x88a113c1d5044d)) (q (w 0x17a4308422383aa 0x7de0e981f68c23 0x37a318c68716d5 0x1a1c59f40df8742) (w 0x26b61b08bda8743 0x17ea51bc1d3146d 0x17842fc45fb8bc2 0x82e0e6820a8bf3))))))) (q (q (q (q (q (q (w 0x116221fc42b087d 0x178c30c4459885a 0x186e2f1861a8c33 0x7822d2c5e50b49) (w 0x4dc51841e18396 0x2cfe44c8b449463 0x27825a2c36316b9 0x98426141bf837e)) (q (w 0x130e2f48aa484c3 0x292a367c1b30d9d 0x17845eb49e1886a 0x1c4638880069497) (w 0x1a384c709000d 0x1c7401640078e1e 0x1c3e391804c805b 0x352026c7270099))) (q (q (w 0x1cec06a471d8e72 0x1c8e3b9825881ab 0x962393c77504b1 0x1dfc14d42598ef2) (w 0x1ce63e184848537 0x121239dc7c50909 0x1f2c24247738f92 0x12163e684848eeb)) (q (w 0x19aa2d2c8050b49 0x20c43354779905e 0x1a8641d86a08cd7 0x1c72387c84b0e1d) (w 0x210406a471d9096 0x1de6420877881ab 0xb239ac8290e69 0x20d4335402d9052)))) (q (q (q (w 0x1d3e400874e8cd7 0x1c8a39bc7b30e6d 0x20dc39c4723906e 0x1c2641c87088e73) (w 0x1cea393c8390e4d 0x20cc39f473b9072 0x1d76419875c8e7f 0x1ef23b2c8330ec9)) (q (w 0x20cc408477f9066 0x1e40d80068f67 0x1dca12cc81b04b1 0x1fcc39647739036) (w 0x1cc63f987308e5b 0x1ee23abc7f30ead 0x1fcc3df47b98fe6 0x1efe3f987f08f7b))) (q (q (w 0x1dd2388c7f30e21 0x1e943d147758fe6 0x1d863d287608f47 0x6a3a1c7a50e85) (w 0x10dc00d448d891a 0x10ce219801a886f 0x6a3d2c89b0035 0x10a400d47c3926a)) (q (w 0x10d621a801a8853 0x6a21cc4390035 0x124400d44898912 0x1f16464801a8923) (w 0x6a3e4c9270035 0x250400d47cb9222 0x1fc649c801a8f9b 0x6a3f9c92b0035))))) (q (q (q (q (w 0x24cc00d480191f6 0x204643b801a900b 0x6a40dc92f0035 0x216400d482991c6) (w 0x6600c84928037 0x124a417c89f0925 0x54249400f801e 0x124e459882e802b)) (q (w 0x1e9206fc1d701bd 0x22c43e147a58392 0x10a644e84288f87 0x28c221cc1d90871) (w 0x7442d2482f86ca 0x1f1644687c48b4b 0x1f2a3e4c8a30f91 0x22fc3e647cb9132))) (q (q (w 0x1fc645b87f08f9b 0x20023f9c8a70fe5 0x22b44024801912a 0x20464358810900b) (w 0x20a240dc8ab1035 0x214400d48299122 0x20c62158a4a8037 0x77c18082ff1539)) (q (w 0x24f2419c3210636 0x25ec00780150032 0x20de38c87a8906b 0x20e609781291279) (w 0x85441dc6910ba9 0x212e14386c69083 0x21460f5830b0665 0xcca42ccbb71459)))) (q (q (q (w 0x8542e841e983d2 0x8f4412864690ef 0x2f3a412c06d09b6 0xb24412489b84f2) (w 0x22765288318904b 0x108416a82e1172d 0x13b4066489f884e 0x140c2808a9a9167)) (q (w 0x238e5b8851e9193 0x299c18d48fb829e 0x2c1a488ca3913ea 0x1a8c36c4927965e) (w 0xb8416a82649257 0x24ce08b8b04925f 0x24d626984d70909 0x2a7249cc3091731))) (q (q (w 0xb1c20949418606 0x7340e582369463 0x1a942868abe9497 0x299e3a8882a94a3) (w 0xc2c287813301c5 0x2192071c0fd02be 0x2a6e45d897b125e 0x49609280070e89)) (q (w 0x17ea3a2c1c310a9 0xd02552c775102e 0x2c1e08b8abf860a 0x24aa597c5630a31) (w 0x1a9c3634b5d8d16 0xedc12c879a96d7 0x1e0038740876f 0x17123a0c1af10ad)))))) (q (q (q (q (q (w 0x12b4363479b8402 0x5400c87ca972f 0x7fc1a14bcf801e 0x24c04080cc97af) (w 0x2f86373892a97b7 0x108a5dac0751769 0x13940664be387e6 0x24c040800f17cb)) (q (w 0x2fa604a80c297cf 0x53a5f5c4d70b35 0x46c49942318462 0x2fb62b5859a9267) (w 0x17842f386b512f9 0x1e663cc83b497df 0x1e625f8c3ed0839 0x9643d047998e72))) (q (q (w 0x108a5f9c39307be 0x179c3594bf587b2 0x2fe634f86b697ef 0x24f25fdc68b0dbd) (w 0x24f25fecbdb176a 0x14625ffc1330272 0xe32600c42f0856 0x300e19b8335060e)) (q (w 0x2f8a602c1b117c5 0x1ce43e74c078de2 0x1b8c54c47cf89be 0x302e1ff892a9813) (w 0x1ae25fbc5e117ed 0xea45fc426b84d6 0x1e00380f6981b 0x53a607c1b1180d)))) (q (q (q (w 0x1d1a608c06b01de 0xf6419f470f8e1e 0x1fac07485729827 0x15ce59e8773160a) (w 0x11fa60ac61d0db5 0xfc2194c1789f2 0x1f5e03387d69833 0x34e07480d30a35)) (q (w 0x1c0a135c26d04d5 0x306e36c86df0c3a 0x8f260ec22b0685 0x306260fc14f150a) (w 0x24745e74c1983a6 0x24241768854979f 0xf443028a0a9843 0x308e00c843487a3))) (q (q (w 0x309624b84991331 0x6c45e982e30845 0x1972613c6f107e6 0x532614c6b30be2) (w 0x18742e84c2b931e 0xad415e8a68985b 0x30c637183d0985f 0x6400780150fe5)) (q (w 0x6bc5fe4c3392b2 0x1e863d083e097fb 0x14ca61ac6750dbd 0x140428c4c378a0e) (w 0x1c2c3d5840e9873 0x30f6386814e9877 0x30fe2c3857b1069 0x2f4a620c7511821))))) (q (q (q (q (w 0x20d2621c6f107ce 0x13ac41a4c45892a 0x1a9c3624c4789c6 0x2a641568bde9893) (w 0x10421e8c3d116ba 0x2dc428c4b5d987a 0x5460c4c3d829a 0x313633a85d09897)) (q (w 0x313e374861d0daa 0x59c36a86750b9d 0x313e3748c4f0c3a 0x2f4a407c771101d) (w 0x26841a24c518802 0x2cbe2808b2e98a7 0x282a62ac13b13e5 0x2a140a64c578dc2))) (q (q (w 0x166a62cc23b150b 0xb5c1324c5b89b2 0x19ec2ea4c5d85c6 0x15ac4864c5f8a66) (w 0x116c2318c2298c3 0x6400a87f09847 0x267c1a04c6392ee 0x40421a4c658f4e)) (q (w 0x17d45a3841298cf 0xaa41104b478762 0x2da2634c5d50b9e 0x8045074b698e16) (w 0x31b61d286b898d7 0x315a637c2ad0955 0x158451a4b97972e 0x31561838c5498e3)))) (q (q (q (w 0x1b5a639c5970d65 0xb64577826507f2 0x2b40644c7585ca 0x189420086d698ef) (w 0x2e4e1fd8b9298f3 0x196a63dc0a90185 0x2bc41a4c7598ea 0x10fc3dc881698fb)) (q (w 0x81c19f48178bf2 0x8241a14c7f87ba 0x2ccc38889331903 0xb042094c8394d2) (w 0x321e1068352990b 0x1b7c644c6130b85 0xf5c2e84c8b8cbe 0x1ad21ebc6830b9e))) (q (q (w 0x1a343ec4c8d875e 0x32462898680991f 0x324e3f288270c7d 0x2e8a64ac5f10b65) (w 0x17fc32e4ba380a2 0xaa42e68222992f 0x2b40ca4c9980be 0x108452e86c49937)) (q (w 0x2d3a52ecafb079a 0x166a64ec2cb09b6 0x28aa5a6c645169a 0x2eac2d74c9f8de2) (w 0x328e268847e9943 0x1b7a4d4c9a90d71 0x2540664ca58dba 0x32a633785ae994f))))))))) (q (q (q (q (q (q (q (q (w 0xcda652c6791949 0x7c42d64cab83e2 0x59c2e84cad8c02 0x169c2d641678b9e) (w 0x32c63748698995f 0x17c4659c5a70b55 0x2d2c35c8cb58876 0xa740614cb7934e)) (q (w 0xab45dd4cb9815a 0x4c409b87c49777 0x32f60888b0e9977 0x18c265fc21f1701) (w 0x2f361838687179a 0x88a660c6f50d31 0x16144ea4cc380b6 0x169c0b349d5879a))) (q (q (w 0x27146604cc58d0a 0x27b42e249c58bfa 0x331e341892a93db 0x1072664c10b161d) (w 0x1b62665c1bb125e 0x297c5504ccd8dda 0x26742984aa1933a 0x2cae1e78b2a999f)) (q (w 0xec4135c26b0825 0x2c1c103894099a3 0x146a4a0c3450682 0x14c22a9c5510aa6) (w 0x169c3404cd3823e 0x335e17e831a99ab 0x1462471c8e30291 0x15ac6004cd993ea)))) (q (q (q (w 0x336e1e686c69803 0x1e9a66ec1a70291 0x10b46694ccf999e 0x290418d4cdf885e) (w 0x338e31286da99c3 0x339636d82af0339 0x14aa589cb130669 0x13ec2d04ce7888a)) (q (w 0x33ae22e85ce99d3 0xcda676c6890c52 0x187436a4cef83d6 0x188c36d4cf18d12) (w 0x33d614181f699e7 0x33de218842d0f35 0x1b1266dc6e719b5 0xf2e30586a30796))) (q (q (w 0x339a67cc6a314d5 0x182c62b4cfb8b0a 0x33fe3d8841299fb 0x29aa680c6a318f1) (w 0x14e449446f78dee 0x340e0db842094d7 0x56a682c0f10f69 0x331a683c1b50112)) (q (w 0xf4c4704cc78dc2 0x337c3f4878d1336 0x31942074d09874a 0x1682686c3af1a17) (w 0xebc4cd4d0f838e 0x344e09c85329a23 0x7da68ac5fd0b59 0x3c428e4d178c1a))))) (q (q (q (q (w 0x1a6268cc42b085e 0x19d41eb4d1b86f6 0x347e19385ac9a3b 0x31be36a8c6f0db1) (w 0xf9c20e4d218d06 0x349632684229a47 0x11942d382171751 0x349e095815a9753)) (q (w 0x3122694c4f50b41 0xa7c32c4c498bfa 0x34ae14486108cb3 0x1472696c5a70b5d) (w 0xec457c4ce199c2 0x34be143861095f3 0x33522afc5750abd 0x151449d4cd58d0a))) (q (q (w 0x24940d38d049a63 0x23842a08875121e 0x1a6452b838306fe 0x34c449688f9085a) (w 0xf646634d058d06 0x34d60d384111a67 0x24fc1ba890f058e 0x249468c8c0111c2)) (q (w 0x3466698892d0a82 0x1a1449885db19ed 0x27d44058d190d32 0x1fa43f187e50f62) (w 0x23e42a5887519be 0x1912498cd05118e 0x24c45354cf7858e 0x341641386429263)))) (q (q (q (w 0x21d460089d719bd 0x23e42a0854b124a 0x24fc4ebcd31125a 0x24c653589310dc2) (w 0x275e29c89d71251 0x29ae37a86a31739 0x150443a89251a12 0x23e44eb893f0a96)) (q (w 0x14e44948931126e 0x24c61ba869891f3 0x24de35183d31739 0x195a4ebc4e30cb5) (w 0x3402600c65d098a 0x1b8c1e84d018dc6 0x195e313865687a3 0x16aa47cc8f91275))) (q (q (w 0x33d633d85af19ea 0x33fa684c2150499 0xffc1ad4cff858e 0x34c6349835a9a33) (w 0x1a8c2fe86e30d85 0x1f8634687e09a6f 0xd5a69cc54b1275 0xf645ec4d3b842a)) (q (w 0x7ac07d833297b3 0xa0614081f69a7b 0xe8a68cc68d1a31 0x7ac55b4d3f82d2) (w 0x14a42d74d4186be 0x350e043824c8a53 0x28126a2c3af081d 0x26c26a3c8f7023e)))))) (q (q (q (q (q (w 0x643e44d4981e2 0x352e4a58015001e 0xefc49cc3f91271 0xb9416c826515de) (w 0xf6c0688a9c9a9b 0x34619f8c7f0686 0x2a760f58309065d 0xd4a50bc2cf142d)) (q (w 0x1a242e74d4f8d22 0x127c2a884849aa3 0x2b463488ad0893f 0x9fc01fc03f03ed) (w 0x19d46a9c5ad0b56 0x1bd42fe8a1f0d86 0x355e2d388409aab 0x1c525e5c4e51795))) (q (q (w 0x2d2a6acc0eb01e6 0x644084d5b8ad6 0x3576441800f002a 0x99413e82890191) (w 0x2a6420083f9098a 0x357e0578683198e 0x40628581010e2d 0x1c5e27084e90029)) (q (w 0x992647cbb7191d 0x1b0c1438d61872e 0x3c6314d638d8e 0x4b41a84c6392ee) (w 0x359e045815a9acb 0x1b126b4c60d0b61 0x7826b5c675079a 0x1c443ae812317ae)))) (q (q (q (w 0x1ae26b6ca691666 0x13342554d6f84e2 0x35bc18c4d71855e 0x35be4d38a390766) (w 0x22825c8c6791721 0x35c3d24d738a82 0x293a5a2cb450662 0x2aa41978a4f83e2)) (q (w 0xc1c45781c907f6 0x29343d24d7586c6 0x35d43188bcd01ae 0x4c43d24a4d86c6) (w 0xc1c5e68a4d161e 0x29361b18d750c62 0x35c09b810b0f49 0x30ee61d81488f4b))) (q (q (w 0x27f435c8b5b1495 0x1eac3d789a71556 0x222c16384130f52 0x15ac37488b51a82) (w 0x69c1d085411142 0xcc41d285451152 0x22f41b183070f4a 0xf1c44b47a5949a)) (q (w 0xc1c02d8b450f4a 0x22bc0e48a2706c6 0x225c1b18687060e 0x7241df47a58f4a) (w 0xd8c3438bbd115e 0xb145ae4a278f4a 0x7245274a4b80da 0xc1c513832f115e))))) (q (q (q (q (w 0x18c41b18687177a 0x152c43447a58f4a 0x1e9645c87a5144f 0x53a526c21b1715) (w 0x19fc1994a4f80da 0x2d162a288b89557 0xd0a5adccfd17bd 0x1a0c52b4b5d823e)) (q (w 0x2ef634186989717 0x24dc6908d5f18ad 0x7241e981af0d46 0x534036884f115e) (w 0x47c1a187950e9e 0x225c0d381cf039a 0x2ef41bd886906ea 0x2d144548b8b1116))) (q (q (w 0x229267ec7a51126 0x33f667e8d218a72 0x2d6a6afc1f116d9 0x1a1466283d30c56) (w 0x22a445781c919fa 0x1a243ec4b45968a 0x2d1445c4b5b8c3a 0x2d1437088b8968b)) (q (w 0x1b7c33b8532968b 0x35d60728b0099fb 0x35de34186eb0d31 0x7440e784ff0ef1) (w 0x73c0e68b5c9af3 0x24c26bdca2716bb 0x1e446bd4d7d8dda 0x224c2a088a11af2)))) (q (q (q (w 0x35e629c88a50f4a 0x166c21d80631945 0x27f42288519029a 0x1e541cd89f50e9e) (w 0x47c5ae81a70f22 0x15ac51381cf039a 0x15046bc88a10cc2 0x224c3418d7d112e)) (q (w 0x22945a288bd0f4a 0x7362a288a90a72 0x130a3d2c56b1375 0x22962d685af0952) (w 0x2a724ddc1b71a45 0x22e21dcc3710772 0x1dc0ad41cd839a 0x150445c4a27825e))) (q (q (w 0x188c4eb48a19142 0x2d16558876893af 0x1a62691c1ed04a1 0x18741eb4d798dda) (w 0x35fe2a588b89af7 0x72c50e89ef16b9 0x22a20e5c1cd111e 0x294c28d856b0a8a)) (q (w 0x3c427f8acd0f16 0x35fc43481cd111e 0x56a450c8b91142 0x15a45f549ef811e) (w 0x2fae3718b9c96bb 0x360645c86871611 0x1a6433681b714b9 0x22f445c88af0392))))))) (q (q (q (q (q (q (w 0xe040e588691142 0x360444981cb10d2 0x35fc4344a5d9172 0xdb434c41cb8396) (w 0x6bc5be4d7f8d0e 0xb1c42788b509f2 0x2b1c031806d0566 0x22a40d3814f0826)) (q (w 0x3c445781c90a8a 0x28e43d4878b0e9e 0xe940e6888f159a 0x1a6c28d85610d8e) (w 0x1e0c3c5882d14a6 0xdbc43480f1159a 0x13fc0e881cf0d32 0x224c6bf888b0d0e))) (q (q (w 0x22e445088bd0396 0x7344478a5d112e 0x228437088bc8393 0x7266b988b90392) (w 0x340a0e5ca030f21 0xb445be41cd86fa 0x7463488a4c839f 0x22e2427c30d1731)) (q (w 0x249a0e4cd210392 0x222e1d788698ad6 0x1e0a447c5870d85 0x13dc5ed48939562) (w 0x72445c4897838a 0x21d669c88748393 0x34aa218c4310b49 0xd8c5e645a58962)))) (q (q (q (w 0x22a666f88749143 0x2d6a1e5c6e70795 0x1a0c6be48af8dc6 0x22e63448cb0916b) (w 0x59a45ec689189d 0x1a445c941678d0a 0x29763418ccc949b 0x24da4e2c6f51389)) (q (w 0x178424f49378dc6 0x2b361bb8d3c893f 0x2e5a513c36b144d 0x17845524b5b8d46) (w 0x292e0d18a4a954b 0x306a5a3c2c3168d 0x96c17c4b938d12 0x19bc2eb42f785ee))) (q (q (w 0x1a0c65842f98ba6 0x175e1858acc8ba7 0x3092566c6e116b5 0x1a2c1e84b5b8ade) (w 0x2364046886487a3 0x236403d893c972f 0x158c2b48484979b 0x309600c8c4a9837)) (q (w 0x80e10180670471 0x2a62382c1c90e09 0x1bbc6744c4b8dca 0x32c6172865c989f) (w 0x146c520ca410641 0x1b0c3628561074a 0x30c46808bde999b 0x337e48e88990d06))))) (q (q (q (q (w 0x33a6352857b1469 0x337a681c5391229 0x4642984cdf8dea 0xffc36c4d218a0a) (w 0x302e3468c0a9a57 0x934128829d16ad 0x24325abc1eb153a 0x34e647a8889135a)) (q (w 0x34f603b82130499 0x1fbe39d87ef0b1d 0x14aa088c11118cd 0x14ca633c11108e2) (w 0x14626b9c68b0a1a 0x1c5438284850ace 0xc141a14d7d8392 0x2c7428c4d818242))) (q (q (w 0x360e4d389f50ade 0x3d26c2c2950c35 0x3d60e487070e7a 0x1b7a39ec37713dd) (w 0x1b8454c4d878c56 0x48409180f49b13 0x15f42d04d8b823e 0xa5432244ef89de)) (q (w 0x13842d0428d851a 0x19141368aa4852b 0xec435b4d8d8c7e 0x32160d18c849b1f) (w 0x103258ac4011629 0xa146b04c6598ca 0x286c0c281870556 0x1f0422c42858332)))) (q (q (q (w 0x13c4273800e8557 0x13c63728c0a89cf 0x20ca6b0c67b0a55 0x72438348338392) (w 0x1c260e487088e0f 0x1c52464c1c91191 0x72458247158392 0x1c460e48710960b)) (q (w 0x1df2534c1c914d1 0x724599477d8392 0x1c8e0e487229667 0x962393c1c90e4d) (w 0x72409242598392 0x288e0e48a22824b 0xeda617c1c9185d 0x7242b943b78392))) (q (q (w 0x1e0e480068ae7 0x24ca5f9c1c917e5 0x72464149338392 0x25060e489409907) (w 0x3562068c1c901a1 0x7246b64d598392 0x1dc109824e8393 0x364637a8d7e9adb)) (q (w 0x364e07c81031279 0x1d9e38887670415 0x288a6cac71114d1 0x2802160c7cf0582) (w 0x169c43b4d9781e2 0x3666383872890ef 0x1c443af407180e2 0x1a0c6c44d9b83c2)))))) (q (q (q (q (q (w 0x3c00a881a9b3b 0x12126cfc9650032 0x15ec6ae4da18e2a 0xf6c6174da38b0e) (w 0x170a6d2c40f0826 0x369e52f83430cce 0xc41244da98ee2 0xa1c0c64dab849e)) (q (w 0x7545904dad8512 0xc6c0138d9a9643 0x9f42114d9b8632 0x7cc2d94daf850e) (w 0x96612c87a09b63 0x2cf23d0c35f1649 0x2b62592c58d0b16 0xd441aa8ad9841a))) (q (q (w 0x21626d9c36d0d0e 0x2c3a42cc35115b2 0x1b7a56cc10906c2 0x1a4469d4b0f976e) (w 0x19d433e83a29a77 0xbf408f83409b6b 0x21de34888769b6f 0x36e62e8805f0b9d)) (q (w 0x36ee59e877f08b1 0x2b126dec46b1a25 0x17d45114dbf8402 0x1bb434186d69b83) (w 0x328e2288ca29b87 0x330e1a98cc306a9 0xc626e2c0e519cd 0x1b411d4a899512)))) (q (q (q (w 0x372638a849e9b8f 0x334a155c7150555 0x16aa6e5c3430cd2 0x56a01fc5ad007e) (w 0x15c5794dcd8206 0xe9419a4dcf80b6 0x17b42f48ac89ba3 0x35961b58d649593)) (q (w 0x374e34185eb1b11 0x37561d383ad0ef9 0xd60c48035030d 0x1ba6ebc56b1635) (w 0x48c5c44d999b32 0x69c2084b8988ae 0x56c0ba8a1a9bb3 0x5d6054812b018a))) (q (q (w 0x286e34e85670d65 0xcba6edc68d1a55 0x185c5114ddd8ce6 0x37862a0894a9bbf) (w 0x1b5253bca771b6d 0x378e2f585ef0d06 0x2cd42084de58dda 0x13fc28c87df0f62)) (q (w 0x252c2b5853912b2 0x235421d82c70a82 0x17a42f78ac90b56 0x17b42f58dd312fe) (w 0x69c34186e912ee 0x24746f186eb12ca 0x17a62a588831bca 0x17a44778dd71bc1))))) (q (q (q (q (w 0x374c4bf8de5123a 0x1bac4b2854b1106 0xf646db45e99bc6 0x17b617f83188bd7) (w 0x30e22f7c303067d 0x4c451f48838ace 0x49246ac50b061e 0x7fc58240d381a6)) (q (w 0x47438a41259666 0x1ac58248ef8232 0x1a7c1d586b4923b 0x25661af89929297) (w 0x25961d882c30819 0x35124bbc5691445 0x1fac2b8497f834e 0x15c625d849b0ee6))) (q (q (w 0x10923b9c2bb14d1 0x372a3f5c36507d6 0x264e08f8049008e 0x18fa51fc4f70b41) (w 0x25ea564c9350be6 0x2dc0ce45e98bd2 0x2cd627f8d8292f7 0x722239c4730b65)) (q (w 0x41439e4c3987ba 0x372e32f85c28e7b 0x316a6e9c0831b99 0x48c5824c5b8ada) (w 0x2e261048b889bc3 0xf742038b5d1445 0x262618789889bc7 0x52a6f2c0f31609)))) (q (q (q (w 0x8ea6f3c067023a 0x37a622c80490096 0x37ae25f84b90c89 0x14c26f6c04900e1) (w 0x37be477871508ae 0x67402b82a70445 0x6cc68c83ff1be3 0x132c054846c9be7)) (q (w 0x2a626fac47f0196 0x1b6a6fbc61d0d12 0x1a8c5d04df98dde 0x37ee036823c9743) (w 0x1ad26fec0670295 0x10ac3824dff8d3e 0x1c1624d87049c03 0x52c25d802315ad))) (q (q (w 0x5840ca4e038a62 0x126c2a98e02832b 0x380e27f851b0a3a 0x1e741da825307bd) (w 0xf7e38487110f3e 0x309e61383c917a5 0x1f6267cc6e519f1 0x1f66344862b0802)) (q (w 0x37fa702c6ef1a51 0x19f41ad4dff8752 0xd9c1f683549c0f 0x336e3518cda9c13) (w 0x992705c21f0ba9 0xd5c1f183e903aa 0x8f2706c5e906aa 0x313a707c01f004e)))))))) (q (q (q (q (q (q (q (w 0x17944164c4f838a 0x10045d94e118bce 0x12dc25e863e9c27 0x7741d68320896f) (w 0x38560548060897b 0x385e30e85a71aa1 0x1472704c68d1c11 0xd6a382c51b0e0a)) (q (w 0xadc5994e198d1a 0x159c59e4e1b857e 0x17f42d94e1d8ade 0x17b61d585ec9c3f) (w 0x29a710c5bf0c7d 0x198c35940a7852e 0x38961b983369c47 0x191a713c1b31a51))) (q (q (w 0xdc1404e29893a 0x24d471484848503 0x75c0ea83529c53 0x38b660588f69c57) (w 0x30b634485a71859 0x38be34683ed0db1 0x171a718c49d15ad 0x19d42d54e338402)) (q (w 0x1a243158c4a9c6b 0x2afe0908abe9897 0x191a71bc60b03ed 0x80422c4e39858e) (w 0xf9e2f483e69c77 0x2aca132c5e904c9 0x17a45654ab38bd2 0x2bee2f48afa9597)))) (q (q (q (w 0x2b1a546c5e91519 0x17a41df4ac78bd2 0x2a8e2f48aa2877f 0x2d921e2c5e90789) (w 0x17a43674b658bd2 0x20362f4880c8d9f 0x27923f3c5e90fcd 0x17a451b49e58bd2)) (q (w 0x2ede2f48bb6946f 0x2f7a554c5e91551 0x17a45e24bdf8bd2 0x3e2f4800e978b) (w 0x2b9a44fc5e9113d 0x17a44974ae78bd2 0x562f48014925f 0xf4200cc5e90031))) (q (q (w 0x17a45f343d18bd2 0x310e2f48c4297cf 0x31d262ec5e918b9 0x17a45724c758bd2) (w 0x308e2f48c2295cb 0x358a665c5e91995 0x17a46474d638bd2 0x285e2f48a16991f)) (q (w 0x1c5a6a6c5e91a99 0x17a45ab47178bd2 0x139e2f484e696af 0x26ea142c5e90509) (w 0x17a461249bb8bd2 0x36ce2f48db2984b 0x2c82587c5e9161d 0x17a442c4b218bd2))))) (q (q (q (q (w 0x20b6181882c8bd3 0x3d6014887501e9 0x75445b8c2d1159 0x17e613985f890b3) (w 0x20a2416c69f1059 0x4dc1a84e3d801e 0x390625d87ee9c7f 0x2c3a721c3dd14d1)) (q (w 0x644004e459776 0x643e64e47801e 0x6400a88049c93 0x6c43a04e4b801e) (w 0x115c1048b868e83 0x10ac5ae8ad6970f 0x303c3128b649c9b 0xfcc37882e90db6))) (q (q (w 0x285c577884e9c9f 0xfcc5f882cf05b6 0x18041f34bf18362 0x6400a8e3c9ca3) (w 0x109c16d83e69c7b 0x366a72ac4211ca7 0x18042d94e579ade 0x31b419a4e5983ce)) (q (w 0x16bc2d9867d0be2 0x17a61ff85e898db 0xffc4f986790db1 0x67272dc68d025a) (w 0xffc4f98d07194a 0x289e3468a27025a 0x163e24084830b1d 0xf9c652ca170839)))) (q (q (q (w 0x3c00c87c49a0f 0xf9c50b84249cbb 0x10841f18a169cbf 0xf4c6774e61884e) (w 0x31e45ef4cef81ca 0x338e2008ce29cc7 0x398c33983311552 0x992732c6a31862)) (q (w 0x182c5054e678802 0xc2451286de9cd3 0x3c44384a258cf2 0x102736c8dd1cd7) (w 0x6b45134e6f8126 0x39c61d786b8944f 0xc62650c1eb1941 0xebc35b4e738cc6))) (q (q (w 0x392273ac88910de 0x1032724c00f002a 0x39de18c8d9b04d2 0xd0c1ee85bd0415) (w 0x29a22dec52f0682 0x23a273cc3a7075a 0x163a73dc87d01e2 0x39cc35b47f58fea)) (q (w 0x39963718e649ce7 0x39f60eb81d30665 0x1b6c73fcd710339 0x2f7c132868907f2) (w 0x33962008ce49d03 0x3912741c4010db5 0x23c2722c6a30d1a 0x361a742c88501e2)))))) (q (q (q (q (q (w 0x399a6c3c6890802 0x7640f386df1572 0x3a1e2d585b30cde 0x367a740cce51d01) (w 0xdac5134d9f8af6 0x3a261d68a22944f 0x34b2745c1eb0f41 0x2edc6434e8d83d6)) (q (w 0xc1c1e78b3f190f 0x1fba59fc8990d1a 0x3a3e2a8856b0ade 0x39541dd83c91cbd) (w 0x2b40614e5f8de6 0x3a4e032814c9d23 0x992097c12f145d 0x92c517c2d305be))) (q (q (w 0x2540b082649d2b 0x3a5e563818d030e 0x78272fc1b31cbd 0x5846524e998eb6) (w 0x3a6e0d28856994b 0x1c1274ec4c90da9 0x28bc4eb47058056 0x3a86312865a9d3f)) (q (w 0xa1239ec1ad0e79 0x78c3d04ea382c6 0x83c05880609d4b 0x6341688ac69d4f) (w 0x3aa62768097019a 0x1b1a755c15f0509 0x129423f4ead9552 0x2042758c4c31d5f)))) (q (q (q (w 0xc72759c0fd0216 0x29a275ac51d0e0a 0x91a75bcd9b074e 0x285c2114eb9809e) (w 0x2b1275dcb6502c2 0x361630d8d8507ba 0x3972382c7050641 0x547234e5d802a)) (q (w 0xf8e1f182649c8f 0x191275ac9f51d69 0xa441054ebd8c2e 0x66275fcd81157e) (w 0x341a760c19b00aa 0x3b0e0c38d0782c2 0x107425782e70141 0x341c1f38ec30306))) (q (q (w 0x12be1098e3e8143 0x7ac1dc8a1704a1 0x1de03b8d268773 0x992693c1271d55) (w 0x394c0e64e3f8d4e 0xf8e1f483e2839b 0xfa609881371035 0x394e07480ef0e29)) (q (w 0x349a755c42b15ad 0x85c1264ec3802e 0x3b1e47785309d8b 0x992572c70115c9) (w 0x28da764cbb71622 0x4bc69e8d6d07ea 0xfd613781e0825f 0x203451bc2cf16c9))))) (q (q (q (q (w 0x2cb445d4d3d9cc2 0xefa6b6c1d31122 0x321e1988b5f190e 0x398609b81311279) (w 0x321a765c54511e5 0x23ca643c3070d1a 0x102766cd411aee 0x7b4767c5b30b4a)) (q (w 0x2ef43748ed18892 0x27cc0988829010e 0x23cc1ff8cc7095e 0xa8c13b82649da7) (w 0xd340438dab049a 0x36ae1878829061a 0x214c16584db1699 0x27c410a8d71152e))) (q (q (w 0x1ba430988f11b56 0x3b4c33c86d90dbe 0x12bc0d388f50ad6 0x289c1ff886f198e) (w 0x321c47988e90d0e 0x394513cd6d1d9a 0x2f1641c8bc4952f 0xc1c19883c7167d)) (q (w 0x1bb46bf4b3f81ca 0x2cfc4798c8791be 0xefc7524a97952e 0xd4459fc3fb176e) (w 0x24f410988bb1cc2 0x35066a080fd0216 0xefc1068b3f06a5 0x206a59fc687060e)))) (q (q (q (w 0x2cfc7454d6d8a8a 0x2cfc1ff8e2a967f 0x66a59fcd410d0e 0x7946a14d419ae2) (w 0x44c01d8d429b57 0x289c28a80d7025a 0x328c2cd4ea5967e 0x27d44ce87f90a62)) (q (w 0x69c2b5851b0faa 0x35dc37088e911ea 0xf4081886f1afe 0x3a941098829005e) (w 0x13fc08a8a2701ae 0xbe59f88f3152e 0x20a2651c54511d1 0xbc4f84d779b56))) (q (q (w 0x3a961338a229b57 0x197c766c5a31601 0x6bc6b880c49da7 0x214c36f809b010e) (w 0xffc33c830f0226 0x27cc51384d109b6 0x146c4fa87f90b36 0x69c47a88f10ad6)) (q (w 0x21bc47486e10dd2 0x17a42a585451afe 0x14540178dab042a 0x1a1c4488a9709fe) (w 0x23cc6438b3f11e6 0x11b423f402f967e 0x2a5e0f38b6c944f 0x2cfe1b6835f11e5))))))) (q (q (q (q (q (q (w 0x13c09f402f805e 0x49c095893c990f 0x3b5631085d09b57 0x24e276bc5751069) (w 0x313249cc26515de 0x8443448d870c56 0x14745b889b0989b 0x324c6694b7189fe)) (q (w 0x1fbc25d84b9097e 0x13dc16e8bfc897f 0x27b64f68cd29927 0x219276cc7511361) (w 0xa946fc4edb8196 0xefc16982490552 0x14449e42d39176 0x28bc07e82510492))) (q (q (w 0xb4c54e8337132a 0x91a169c1eb1176 0x1b7c04182a90546 0x37e603b8401127a) (w 0x91a76ec6110b65 0xaa4151819d190e 0x19e46c386df1ae2 0x7ac42883330ce6)) (q (w 0x3b0449e42478802 0x91c07e810b02ee 0x22ec1df81b30802 0x321e4b482478a5a) (w 0x27d43a78ad31c05 0x82a760c7910f2a 0x12d43b284ab0b6a 0x24e41338a231666)))) (q (q (q (w 0xa8c75c819c9dbf 0x6cc36f8edf0162 0xf641ed83dd03f2 0x10c76083410686) (w 0x3f417d8679127a 0x3774197899501ca 0x151c4438c87066e 0x8a42b7856705a6)) (q (w 0x7ac45d890b11f2 0x17cc3f74c8792d2 0x1adc35c8deb0d3a 0x209c4238409080e) (w 0x3b043ed8a530682 0x39417d851b0f8e 0x26041238337065e 0x321c2a3888705a6))) (q (q (w 0x7ac48588f909fe 0x20c49e424792d2 0x175c082807702b6 0x45408f88870372) (w 0x91e4858969048e 0xefc2eb81ad1bf1 0x19e433988bb066e 0xb4e0f581050666)) (q (w 0x100451287030db1 0xefc1e786730cf2 0x1f1c07283370666 0x13fc1698887034e) (w 0x100c35781eb1176 0x221a169c56b0b26 0xb4c08a811f0e7a 0x91e017890b048e))))) (q (q (q (q (w 0x22ec1148bcd0771 0xf1c19b80fd132a 0x91c169c92103d6 0x175e17d832e848f) (w 0x261239ec3d30682 0xf4c5c74c8799f2 0x37e63058264971f 0x36325c7c1eb171d)) (q (w 0x165441383d91782 0x15a43a6873d0976 0x1f1c66e8ec10f6a 0x37744c080e50b16) (w 0x1a8c1e98937066e 0x221c4c284ff034e 0x321c4b48b8f05a6 0x26140f5890b11f2))) (q (q (w 0x1cf65b6826485a7 0xb4c08f8b8f110d 0xbc4858247130a 0x2a745d3873c848f) (w 0x934128829d1552 0x1cf60f5808f05a7 0x1c5254ec62b07ad 0x2e3e2c684851712)) (q (w 0x16b46eec4a90c21 0x2c145924eb98b5e 0x3b862a582469dbf 0xb4a771c7b11055) (w 0x210a169c1eb14b6 0x394c242466b8cd6 0x3b9602582aa94b7 0xd1a773cb691361)))) (q (q (q (w 0x3b121a3c4570412 0x1b8452b4ec580f6 0x78c1324ee98d06 0xefc19883370612) (w 0x267452f8b8e9dd7 0x3bbe4c9814c9ddb 0x1dc43a8899d1ca6 0x26a4424883d126a)) (q (w 0x69c2c5856b0d72 0x15ac3e34ef1823e 0x3bd637689189de7 0x34ba77bc15f0335) (w 0x2a3277cc5ad0882 0x32845d58efb88f6 0x3a3277eca5703d6 0x170a746c5a71df6))) (q (q (w 0x370277fc617040e 0x1ec5464dc18be6 0x7ac1d28ba71d66 0x1adc34e8dc09e03) (w 0x3c042c68f038d72 0x211c746887f1dfe 0x1f545298a5f105a 0x3bf40728ed30a36)) (q (w 0x1a0c2e98a57110a 0x21c4444887d0ad6 0x15140f588f909fe 0xccc3398efc9e03) (w 0xefc2eb4efd83d6 0x9340fc820f0686 0x3f4085881b00f6 0x2404455811f1d82)))))) (q (q (q (q (q (w 0x170a2ebc0e511f2 0xe940fc86b90c6a 0x21540468b57049a 0x3a342cd890309b6) (w 0x242452f87f9108e 0x174c3ea89f514a6 0x15ac5de8ed30a36 0x39427f8895121a)) (q (w 0x151477e85d7034e 0x30d45464b5783d6 0x1f341a2807b07b2 0x3f408586130b7e) (w 0x1a0c52b85951b1a 0x11fc04688668b7f 0x166c21d84d109b6 0x2d744b985bf11c6))) (q (q (w 0x174c52b89831d1a 0x267c41388030d06 0x1d442c6858b08a2 0x3bcc3da87470e9a) (w 0x69c5ab811f19ba 0x23e427f8f010bae 0x3bf4072854503d6 0x21c07e881a8b7f)) (q (w 0x22ac48b83b900f6 0x264403d87cc8baf 0x248c1e383b9132a 0x23da1dcc56b117e) (w 0x3bec2d748e3916a 0x370435c83a5174e 0x297c41688471dfe 0x1f54529858d0b16)))) (q (q (q (w 0x3a3476989190a36 0x22d452b891f1246 0xee447186830ba6 0x3bf407285bf0bae) (w 0xbc47c84ff0a8a 0xee60f582471dc2 0x39f465088510865 0x91c77483b88b7f)) (q (w 0x15d42be8018848f 0x175e1238a188773 0x2972416c2471d95 0x28dc210485187e6) (w 0x1bb41f98afb0362 0x2e3c6dd48e39122 0x5346698b5d1326 0x1d444ce8a5f0ff2))) (q (q (w 0x1f7c3ea89f50ee2 0x25024cac11f09fe 0x10143b888eb068e 0x2a8c5a788030b4e) (w 0x125424b8b5d1de2 0x146421d8ad71062 0x174c4788b47132a 0x162c07480ef0b1a)) (q (w 0x238c46f81a71de6 0x47c41688e90ad6 0x13fc47a85d710de 0x91c46e88f311f2) (w 0x91c4798a55005e 0x26e04d8040848f 0x175e2b081b31c09 0x1104416cb551069))))) (q (q (q (q (w 0x12d42d685b30cf6 0x260425f87ef0be2 0x221c0f584ff0bae 0x15bc2b0837912d2) (w 0xde448588f90ace 0xacc5cb824a897f 0x8a4207840d0346 0x52c011851c8baf)) (q (w 0x28de5b4814c91c7 0x2c4e17d86631625 0x212428c8e310d65 0x37442eb4b578fbe) (w 0xd141a081f905f6 0x31b22ebc7b10ee2 0x1f7c42485190876 0x24e22ebc1eb0bae))) (q (q (w 0x21941258c9305a2 0x2f341a281a303f2 0x3f40858ec10f8e 0x13fc2eb80e50652) (w 0x7ac08f88bb0452 0xde444383711242 0x15d431188348653 0x1bbc70284ef0db6)) (q (w 0xcd41858c9298db 0x13dc0e783bf1272 0x22ec1148865172e 0x10fc61e41cf8366) (w 0x1efc388858f00ca 0x68c5a38a690f72 0x39407480ef039e 0x37ac78141cf92d2)))) (q (q (q (w 0x101c2048827108e 0x146c3e387db14a6 0x13fc6368981039e 0x25a40d983d9110e) (w 0x12fc19483db07ba 0x7ac08f88f912d2 0x242c44383711242 0x3942eb41cf86f2)) (q (w 0x47c27f81a71de6 0x320c15543298ad6 0x334c5898cd11326 0x1d444ce8847029a) (w 0x1f5452987b10ee2 0x26a225fc11f0fbe 0x125c24e867d1ba2 0x146421d8ad70b5e))) (q (q (w 0xca41ed83dd097e 0x39407480ef0b1a 0x69c2b5858b1de6 0x248447c84ff039e) (w 0x242c443811f06e2 0xe20e7c1eb06f2 0x83c125818d05a2 0x112449e8bcd0366)) (q (w 0xc2c5b685af04ca 0x15fc19a867d0612 0x22ec11480e507a6 0x321c4b4403983d6) (w 0xca631786de841f 0x19cc33f8b55106a 0x163e2c9854c897f 0x14541bc81cf041e)))))))))) (q (q (q (q (q (w 0x91c4f1802f0a5a 0x328c47941cf8452 0x1d9a2ebc1cf041f 0xd146698b8f0096) (w 0x1e9c4cf899d14be 0x103c14580e901de 0x1b1c1d28ac71876 0x158c47a86970d46)) (q (w 0x13fc2b0856b0ad2 0x175c0d3889111f2 0x47c479837f11be 0x8a412389e310de) (w 0x1ee60e7802f11ba 0x2cd447586631905 0x1fe42d382bb0ee2 0xea45518b4f1006))) (q (q (w 0x3bc424a849716ba 0x146421d883115ae 0x16344788995168e 0x3bc07486af0b16) (w 0x13fc0d3811f1de6 0x2f546c789408f7f 0x1f7c5298771108e 0x26566288bde9283)) (q (w 0x250428c843b1cb2 0x1ba445e88eb068e 0x23e477980ef0f7e 0x13fc3dc86831122) (w 0xdfc46f81a7023e 0x91c4f1886f11e6 0xbc0e788dd0452 0x64c0c143478bae)))) (q (q (q (w 0x214c04681af0186 0x9f414488f1193a 0x2b1c62b85f10c0a 0x21bc0d3889101ca) (w 0x10045ef87c70802 0xd1c47a86e1198e 0x69c44884ff0f72 0xdfc46f85d70d06)) (q (w 0x91c4f1886f023e 0x23cc01788dd0452 0x331c47a40c3839e 0x2e1c38841938ad6) (w 0x23ac133861314d2 0x1ba445e8bd30db6 0x3bcc07480ef0f7e 0xf740c98cc711ea))) (q (q (w 0x1a0c06183d907b6 0x47c46f85d7034e 0x224446e886f06fe 0x91c4f181cf11e6) (w 0x8a427f802f11f2 0x30e109893c805f 0x3a7a0c9c57d1dad 0x3814636819307f2)) (q (w 0x16ca0e7c8bb0366 0x2e72123c5ff0882 0x164c4e843479552 0x294c4238e708baf) (w 0x14c425b8e8e8f73 0x1e0c3c4899d104e 0x12dc3f747bf8636 0x21144ce88270a62))))) (q (q (q (w 0x1efa25bc4ff107a 0x13fc25b8c8d0cc6 0x159c2b780f1075e 0x121225bc02f1636) (w 0x3b046db47bf91de 0x194c2d94845823e 0x21c0f6844904a2 0x25066b88aac90a7)) (q (w 0x35940ce8355042a 0x1a341ff812d0372 0x35c436f41b98dde 0x11242d94aad833a) (w 0x2db67308b1383da 0x45449d84b70be2 0x27cc4a0819c970f 0x250634683ff0366))) (q (q (w 0x355c10a8d4313c1 0x2e1c2f481e71282 0x1bbc4c081b9110e 0x6e64c288bb0b26) (w 0x11fa4a0cb751279 0x16405980150882 0x3b224f0c93d179a 0x132c306846d189a)) (w 0x1124589847f0d9e 0x8a44f08009010e 0x57c0b1819d1176 0x1b3e0d983ff0332)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,128450877253388956818538501),(23,6235476935654773530676),(26,990895282853200005),(28,9335169517711827214357),(31,1062973768954380456),(38,125730867955240634914242567),(56,19948751844240868136501252),(59,6789163015433339699335),(77,7231902889799566033029),(80,3914970574576477838236887897243780),(83,1216014784571498502),(91,113260906021007),(97,9150409312211687325828),(104,3456759802610970310560007358970267057571020804),(105,56494056015493839418056447216622551044),(106,126033542186047456325828627),(111,100067639189659),(113,14429888659),(122,2545884882548090355718),(128,959366236768223379),(136,7859209291242790887558),(146,17613609726801645310645872814238875652),(151,828762948092764295),(179,1121527164602957921),(186,62870931742439904950419591),(201,136354543149262),(202,855786744276238478),(220,2865988803847673246768973614247258778499719233),(223,936832844864536709),(228,3456759799952514301659015063176339587286056964),(229,1400648624526098452),(230,633883637721715633571864248473),(231,1153057860223770793),(232,130857387352239),(240,1315075283132653572),(244,6789217068525546537093),(251,810742502202318980),(257,89464348038143194538647559),(261,10847144907794660253702),(263,12080382004),(272,819750800968704134),(273,1035923583082487942),(274,1035927981128999046),(275,1035927981531652230),(280,84626615338611193600483348),(290,6936791021115222950025),(291,16174915748),(300,3910993502292410744876),(304,77380144857956366622785709),(306,102266259734690),(309,940931148534558564588571697184),(320,98967322140813),(322,66496897544545099547066516),(326,13577312602188096593959),(329,1396146124410445839),(330,1153045214430617760),(333,125732343802867218601263118),(341,30830486412040401280090116),(352,152464114477142015958780054190553332850734),(361,1139511872942579848),(379,1080969475564830864),(380,130857387475110),(393,837769598330101906),(404,1126035160665931951),(419,77380587633869974356213922),(423,141304224751680),(424,855785096552431766),(428,2892073),(460,9298023808193998979227),(461,26297162157928486757777430),(463,2810165),(464,140754199961781),(475,37480611392548597437677612),(476,123709890871443),(479,103915996954786),(482,869298644079460514),(485,16980123821),(488,1139543211305771170),(491,136905171460322),(495,1338797509208871199600474637516804),(497,869299743725289634),(499,106115691282594),(500,1008906931979452512),(506,1315084628981489668),(532,80273342496835),(536,27381252195),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,124804368744580),(543,178125984538628),(556,1468229558850871302),(566,1035945575865442438),(567,1121531559494516800),(569,129755728085129),(578,15053020595190753755202),(580,923326993851793540),(582,932334193106534532),(584,986377388634980484),(585,119860593524899),(591,1837528577592639554),(597,1080995317645164718),(599,855785096552456327),(603,15438504994708146813872987410365514969952809066518),(606,11363487112520941248532),(607,75567014301878964316430511),(609,76171182140342292813521032),(627,1013429776952729733),(631,1153054010859167904),(632,16980385975),(649,981902380739747986),(660,124259109470357),(681,186923084324884),(687,1126023616599310490),(696,307041169819187842248480432194),(697,168797668150216573936684183442075429158916),(711,1117010369560379489),(712,3911115114877123395650),(722,138554573168781),(734,51513548110227388200939499374778843142),(735,6789217063576334811268),(741,37783433282889047305846804),(745,16712081592),(747,1843353),(756,6789226072426266509462),(757,11437841561061196996633),(758,1387177408666705956),(759,1396149973305188390),(764,1639371844329504829),(765,1639378441399271468),(776,1135039063399170220),(780,1648379043718479918),(781,1648378493358686254),(792,1121500773102297238),(811,9445818463005751771311),(812,77380144857966262831538351),(821,1715938534814793778),(848,1837536825943212090),(871,74961702814824859878891670),(877,17181819070),(878,131401304367238),(891,1139548161390158005),(898,462835196014521888904536679894824343715846),(899,1751936540138848260),(900,1769950938648330244),(901,3449113),(902,2629913),(903,84929621543246900267909127),(904,1823994134176776196),(905,990895282853150867),(906,1842008532686258180),(907,123709689569415),(908,15385147558008749203476),(909,1445673074249875476),(910,124824616366432827151122451),(911,9187442420738211446838),(912,11843318661460032880688),(913,1751958533056086060),(914,10330415389651463372805),(915,1769972931565568044),(918,3318029),(920,3318031),(922,3481873),(923,3547409),(924,14352044320389790793794),(925,14499618272979467206722),(926,9334881263145614327961),(927,3252501),(928,10805051408),(929,3350805),(930,869294794445602832),(933,9224358429639392583863),(935,3514649),(936,3547417),(937,3186971),(939,3318043),(942,3252517),(944,3350821),(946,3252519),(947,252559716987521837668862312452),(950,3547433),(951,3481897),(952,3547447),(953,122105677222655503525879852),(954,14942340130748496445506),(955,7674638263316085088398),(956,1878068121400131634),(957,15790975927630359339028),(958,1842030525603495980),(959,3252551),(962,13023964316573926596628),(963,11400650838089163833364),(966,3547445),(967,2548009),(971,1873533183275270176),(972,17614096554156082120664081284723015724),(973,108202698242201285109932073),(976,846777347407683748),(977,3350847),(978,12544348973408069525524),(984,3547457),(985,3252585),(986,26297272838392927807021076),(987,3219781),(988,12581242467603137962037),(990,3318087),(991,2150158273491163044391430960373764),(993,80273342496875),(994,756685010740740136),(995,27808430166941764950343700),(996,954843394345042004),(997,864771401797632064),(998,1134987379439861884),(999,277330608654923736974124138512),(1003,10330424401798990340103),(1004,140754468790447),(1006,2810177),(1008,16779165879),(1011,77380144655277889709949088),(1013,9445602261084499419296),(1014,1396146124611698710),(1015,3911142138673910874178),(1016,1080944183911415920),(1017,963850593599782998),(1018,27381203021),(1021,1265544484197122068),(1023,29319845686888028388589600),(1024,819735405523927094),(1026,1035908187637710950),(1027,15237506058024618049606),(1029,3481959),(1030,77378373727311667630719136),(1031,2941239),(1032,684627416702812184),(1035,4132561606656395673604),(1037,1008886589873487968),(1042,279807093712985176152765308945),(1043,3481969),(1044,810728206269186100),(1046,1117013667961487564),(1047,106115154387079),(1048,37783101318059662709923844),(1049,51177427936563469212387987541813526534),(1050,136354073264332),(1051,11843372695856515293204),(1052,1116993323170717828),(1053,1040455772025577638),(1055,84631817856426059711586312),(1056,1040455772025577641),(1058,2150150845246021637388257730961428),(1061,9445872513899875238061),(1063,1126004373065261239),(1064,16779256001),(1065,1157557607734780037),(1068,10939662438),(1076,4612122914324513988628),(1082,548888),(1083,130857387352233),(1089,1531292598890307652),(1093,4612122914324849532948),(1095,1153060609606910157),(1097,1391642524783001622),(1099,123706870472837),(1101,1130534910794539170),(1102,19647258416744840498020384),(1103,633883637721715641268445642897),(1104,1121500773102297223),(1106,76171182090791700789493896),(1108,188022327369783),(1111,139104396042430),(1113,7563957791725995524232),(1114,16711688373),(1116,136905372786872),(1118,136905372786785),(1124,262468981064678267941168398340),(1130,14295687315),(1137,841883854657747412419073966085),(1143,15089828501747556081668),(1148,1491011),(1149,27808430103891370167140360),(1155,1396220891536605206),(1160,15384967400829514850324),(1166,119988322751631005075972102),(1171,4612100396326377136148),(1173,140754468913342),(1175,869296994543485073),(1176,1153058410314866869),(1177,14647012062339038109700),(1178,123314603042287727034376258),(1179,16980517045),(1180,846776247426318498),(1182,136349240836228),(1184,9150440832460135645316),(1189,1711436585125765173),(1196,9076653868811761819798),(1202,11806479219254303899693),(1211,17614238568165740802326436309092384812),(1213,7600914334117495226512),(1215,96718677692073663508422681),(1219,9224480046622218576019),(1220,945856537129287827),(1221,1139548160517644476),(1222,1139548160517644349),(1223,2892057),(1224,103366442524819),(1225,103374594950219900188172295),(1226,1153056760711708834),(1227,779213455983067284),(1228,114860497212369227316109380),(1229,11363577188362450542617),(1230,3383639),(1231,3383607),(1232,2547993),(1233,18740379584583234373206036),(1234,25691961310803128658108438),(1235,3416445),(1236,37782916796576829731733536),(1237,16175087821),(1238,12282405017),(1239,130857387319462),(1240,10330568524683647590420),(1241,1153060609606951132),(1242,2810137),(1243,1396149973036736534),(1244,140754468831452),(1245,58337607600936672474448025),(1246,846776246486589580),(1247,309521886228302930912586989648),(1248,101715093749800),(1249,139104932954332),(1250,1139547611097432248),(1251,12080283700),(1252,12885590080),(1253,1253460),(1254,136899398893592),(1255,688152),(1256,1253472),(1257,786456),(1258,16980287681),(1259,140753663287472),(1260,136350247157824),(1261,3121473),(1262,2892087),(1263,141303955292224),(1264,74961444533352142635827240),(1265,101715093651496),(1266,1153054011261550754),(1267,3121461),(1268,140754267586753),(1269,17247993920),(1270,2109625644049759195788039638269977),(1271,6789163015433339715732),(1272,101167352037526),(1273,101167352135830),(1274,3416405),(1275,29319845709414273399390228),(1276,139104396001476),(1277,1108012517094514854),(1278,3514721),(1279,2892097),(1280,19647332235247982129446932),(1281,1878030185027371028),(1282,101709120864280),(1283,3449173),(1284,1927609368179343420),(1285,140754468831420),(1286,869299194305118384),(1287,19647332212727234408218646),(1288,1445689568937787430),(1289,855768601864618126),(1290,1112492474403037332),(1291,869296994543542434),(1292,12080848948),(1293,1711436585126027349),(1294,11363577185613537116185),(1295,1153060609002799292),(1296,1400655222401269792),(1297,262470492037476332793191841836),(1298,74357830092726669264912546),(1299,69521130771166710578872454),(1300,968383332164452484),(1301,1153027619828400281),(1302,855785096552530070),(1303,1085469776657326242),(1304,11806425149670160670752),(1305,106113610727566),(1306,1153060609606779061),(1307,19647332181193240051105800),(1308,3416373),(1309,101716168220726),(1310,1153060609002676412),(1311,1153045214430232721),(1312,1535760461839237140),(1313,1535756613347213332),(1314,25692699239112873404039188),(1315,25692699239113973116993556),(1316,1253462),(1317,2398355975300804935697),(1318,1040432681274720431),(1319,10330361346455935025169),(1320,16980336855),(1321,3514709),(1322,16980582584),(1323,1153058410314768553),(1324,8892199939422498881672),(1325,2150158272886700134584116373004294),(1326,137455665160382),(1327,3383655),(1328,950360688727212182),(1329,1139531666702352538),(1330,124259109470341),(1331,3023129),(1332,1819512527466643500),(1333,139104932995260),(1334,137453719216275),(1335,123708011364494),(1336,968375085894385718),(1337,8892199939422498898056),(1338,9445872482560236716185),(1339,215421214167891416914290016281),(1340,15167824005),(1341,1445688469291941908),(1342,1445673074249875464),(1343,117110270509203),(1344,6493974569610265034885),(1345,37783433354950489835978820),(1346,1337586683192983560),(1347,1157562007659642944),(1348,1337602078235050020),(1349,1337604827483865120),(1350,77682782190773638266167432),(1351,15168348324),(1352,9076816018191838306482),(1353,1445724208050700348),(1354,1387154318989631508),(1355,139103388934313),(1356,140754468913390),(1357,1116998822943662096),(1358,136904701657263),(1359,19647258394216945212899336),(1360,124825649627337670324174870),(1361,1135039062660972740),(1362,37480722203628425615786028),(1363,8117414171976418877580),(1364,1139514621721690274),(1365,950360688592978068),(1366,75566940604988955676639382),(1367,37783433305410893599178784),(1368,1860016886029533206),(1369,9298240001319292731525),(1370,1387141674270367780),(1371,828762948898160788),(1372,16510730427),(1373,1265562078530912276),(1374,137453719216338),(1375,1396163717401862163),(1376,139103389196484),(1377,139103389196452),(1378,1396149973036736550),(1379,139100905914530),(1380,555401969838358686657089450962574560043074),(1381,74355727132377067843403924),(1382,139104932700348),(1383,1445708812874547232),(1384,9224412492627606724791),(1385,3514711),(1386,1400667318371532822),(1387,32039854985043497856811012),(1388,824258249557745797),(1389,11806208974137992675345),(1390,9335160511064878760114),(1391,135255903920318),(1392,1157562005646213174),(1393,106115623993486),(1394,72846082535910472508784800),(1395,77378373745326614956474513),(1396,37783433354950489835978772),(1397,14020543417295574089788),(1398,1153054011731607725),(1399,138000387637410),(1400,9335174030111373131952),(1401,104463873523854),(1402,136901412159542),(1403,136900472635432),(1404,14020088513050473668653),(1405,1153027619828400290),(1406,140754200355000),(1407,3121493),(1408,68310359903299754909147156),(1409,1153027620231151800),(1410,1787965337157812228),(1411,1396149973036507155),(1412,1153058410314866871),(1413,15839297573),(1414,13154230309),(1415,9224480053217274986658),(1416,104466155307158),(1417,15839076485),(1418,113811198836890),(1419,10330361346455935041553),(1420,1396198901773951014),(1421,4612100396326712680473),(1422,14020088513049064480837),(1423,277331515939624790701357154348),(1424,1040433780048076967),(1425,1531305793096949828),(1426,14610298741270619193410),(1427,990895284665188492),(1428,1711498158918287452),(1429,101167352160429),(1430,1121496924677243028),(1431,1531277205727518788),(1432,475423382946137693177195593753),(1433,1783483730447679532),(1434,15385147574503235821645),(1435,1400652473018236948),(1436,15200680126069894455316),(1437,4612172457770383466516),(1438,14610298737421724516418),(1439,101717107875892),(1440,124258572869796),(1441,15168282788),(1442,1337599329254555670),(1443,4612194975767178092576),(1444,1711436584052219964),(1445,15385147558010427047996),(1446,279807698175895011507852148768),(1447,279807093712985204193264795680),(1448,141303955292272),(1449,77380587498732848476881044),(1450,14765744338),(1451,588028701701532246917672383888047896805380),(1452,2531609),(1453,14021056788617746849869),(1454,12987016787981436035104),(1455,828761849185280148),(1456,11363577184513824161817),(1457,1153058410314866857),(1458,106115557081250),(1459,1139548159443697837),(1460,1265547233580154912),(1461,1153060607593251003),(1462,1117022462242267287),(1463,18740379517029239962648584),(1464,26297272829385728552280084),(1465,120409275154574),(1466,104464343285907),(1467,1878051627853299732),(1468,136901480063126),(1469,13614165527149926465544),(1470,7674638264415596716168),(1471,19647258394216945212899348),(1472,136904701427878),(1473,8117414164280642797713),(1474,5192891141994123632034088530215056),(1475,22655316126870632536730413959375501995819871510553),(1476,108211478896886720403791879),(1477,140754199945385),(1478,13208422760010325221446),(1479,32704912707004907159116139902454473025210839875588),(1480,633901169285962898889598427296),(1481,76171551124778208997146814),(1482,1540347076876484630),(1483,136348636086288),(1484,1126004373065261234),(1485,846777897163235461),(1486,1153060609606951100),(1487,1035945576267300947),(1488,139103321989301),(1489,1108012517093875847),(1490,1153056760510832830),(1491,1022420481855627428),(1492,15503532167),(1493,1022418282630906004),(1494,130857387704486),(1495,1017921279804940452),(1496,9445602261633180622909),(1497,855780147206471825),(1498,936845490254913671),(1499,105015642783906),(1500,1153058960070008895),(1501,9076874545743393079471),(1502,17181909176),(1503,8523251547150365401238),(1504,137455463809135),(1505,1080943079768596521),(1506,614073876825574466371124928644),(1507,8117414159882596286597),(1508,8855301943827497287845),(1509,130855776862353),(1510,1116972981131706408),(1511,981897982156210240),(1512,1117019159009239081),(1513,9445840983751526809762),(1514,11438134382452713906198),(1515,11437229051169969717255),(1516,1950163646374346784),(1517,936845490254913669),(1518,138004548583588),(1519,1153056756215414946),(1520,139104731275454),(1521,1153027620096835744),(1522,7637744768020833730696),(1523,8043699247229109936261),(1524,6494033124651959435400),(1525,139105000104124),(1526,12987070831176964505632),(1527,208924121587772),(1528,7121289990349184639138),(1529,3910998008641286946860),(1530,9445602263833278414911),(1531,208915598762076),(1532,1711436584052031547),(1533,137454927143102),(1534,1117007068609527953),(1535,136353871487108),(1536,1153054011597381808),(1537,614076294861681134167680811156),(1538,140750441906352),(1539,1085473625686278304),(1540,139104731668718),(1541,17181941943),(1542,1711436584052072507),(1543,132504104698032),(1544,10330559509787811454981),(1545,1396220891536703526),(1546,140753663484094),(1547,1085476375001964680),(1548,108312969494662),(1549,123314344747336099095494722),(1550,93693780387184392930508809),(1551,257506036793989633953746812936),(1552,7121262964898364047376),(1553,8043748802220791185540),(1554,981897982156251301),(1555,9445840983751728283810),(1556,940911810001611834206425399388),(1557,1589788262325731336),(1558,16175128742),(1559,14905446628855839596585),(1560,139104395632813),(1561,981902380337037398),(1562,135255903985854),(1563,1108003720128938134),(1564,28317776281210997301187328081914540599108975083524),(1565,19647332235236435579551764),(1567,139104865722574),(1568,15975263196342934249477),(1569,1108018012437708962),(1570,136354073264205),(1571,136355616866513),(1572,1153060609002537147),(1573,139103724904623),(1574,15503581353),(1575,132506252443793),(1577,1265545583842869270),(1578,118209849516213),(1579,139104932954300),(1580,257506036793998641153001570312),(1581,12987070831176427241489),(1582,1085473625552068770),(1583,9076838533989810880662),(1584,9297978721614351212598),(1585,1080983771162443888),(1586,19647332235249081641205782),(1587,66498779337645340180627590),(1588,74357461319984127709347974),(1589,255035295425001063863829135382),(1591,9445859000902171279566),(1592,1153060609606459485),(1593,14020088513050138386465),(1594,77380329338918898320556177),(1595,7674638264415596716172),(1596,1153058960071073967),(1597,6493974569610130817159),(1598,1117012568046706831),(1599,11437445232199360462895),(1600,11437445226701466550279),(1601,3456759802610970293228846808983953707041439748),(1602,11806208974138261053457),(1604,13208945174268498165798),(1605,886440635068712026972437143590),(1606,14020088513050138124341),(1607,9445872507299181199522),(1608,619044376919506660841263349906),(1610,13154680941),(1611,1153054009718317232),(1612,131404995559591),(1613,7010550965915685666961),(1614,279807093712985204192258031633),(1615,1085473625417842841),(1617,136901278040116),(1618,477902286077393007962693566619),(1619,7674638263316085088392),(1620,16577495204),(1621,846777897163530388),(1622,132506319233197),(1623,15839584420),(1624,9445818463005818855569),(1625,15839584452),(1626,15503040581),(1627,15385624957713340080188),(1628,6457112614906776092808),(1629,824251100920053800),(1630,959367887847833733),(1631,1121523314097315975),(1632,1139547611433148600),(1633,609136019573626447386241253544),(1634,136905171460193),(1635,16980582590),(1636,101167217918085),(1637,58337681405932864185581713),(1638,5192923331761277002917761473871892),(1639,1445703314645237782),(1640,114859759342597481028755488),(1641,12617964804669589348377),(1642,1126036811544150194),(1643,1387141674270367764),(1644,1878051627853299780),(1645,16980345025),(1646,10330613566177009647636),(1647,9335174030108285902912),(1648,25692699239116721896177684),(1649,17181843631),(1650,140749233717398),(1651,120960574963860),(1652,140754468692149),(1653,1108016365720846543),(1654,15503999183),(1655,1139511872942579733),(1656,140754267545831),(1657,140753663287486),(1658,950367285595668612),(1659,111225344864159681416273961),(1660,16980385973),(1661,139102516822164),(1662,9076870059187202670742),(1663,15975389310328519335968),(1664,139104731668655),(1665,136902083264576),(1666,15680241429891399680048),(1667,477901681466855204862901354651),(1668,8523224525001905701000),(1669,19647332235249081641074710),(1670,309504657153557798708773650454),(1671,1153045214430625985),(1672,93091900179186579986096153),(1673,1108003719927611527),(1674,139104396001444),(1675,8744680027829260558468),(1676,100617260679318),(1677,1153058410314768537),(1678,138005421342951),(1679,1062973769558466741),(1680,1540278906014343187),(1681,828759099801927813),(1682,633898146713357608616604434592),(1683,8117297063543035822227),(1684,1153054010859290784),(1685,140754267586743),(1686,15503753380),(1687,1135039063399170237),(1688,7932955736241568268438),(1689,16980582463),(1690,96723400743121268901281817),(1691,16980517084),(1692,1134975279442591768),(1693,8523224525002509721750),(1694,77378373727311667160957088),(1695,9224227824150620029075),(1696,8855513642148115513498),(1698,11806479192865823432736),(1699,58035265456512438152527895),(1700,84628017489329076144701465),(1701,981901280825409620),(1702,1085467027878199441),(1703,8523251547150365376678),(1704,130857387704518),(1705,1062973769558425768),(1706,9335174030110164943016),(1707,127006882062505),(1708,15089819494550180372486),(1709,15385147560759206117436),(1710,981897982155882520),(1711,139103388999853),(1712,1022438075987951764),(1713,77380587633858430155210914),(1715,6789122479188201341073),(1716,1017926228882333860),(1717,1153060608667312321),(1718,1121476580557750368),(1719,15385147558008279416877),(1720,131957436235919),(1721,120410953269398),(1722,68310360011387797246804053),(1723,455616342502237248585534062644),(1724,136905708019896),(1725,136905372786914),(1726,462804790350056342200316504162916678811652),(1727,140754199961769),(1728,1396163716931960851),(1729,15385147574503101579341),(1730,906265804603555089398026919989),(1731,16779108527),(1732,139104933036270),(1733,26296571794562482562048004),(1734,61147003104704681136571173945312116802),(1736,1139547611097129129),(1737,136349710721158),(1738,262463237744553761983627837444),(1739,210469454010749894714980565017),(1740,19948161548430509430849540),(1741,6247145584145743035067464222392326),(1742,16980582638),(1743,9335061429123425075296),(1744,262470492037476332790507159556),(1745,1139532215585275928),(1746,1000352269719158943043713048608),(1747,1022632168259496368033604354070),(1748,1072180899670766655730818007062),(1749,136349710737540),(1750,1067474069577007252),(1751,9445800424966601416864),(1752,129755526832261),(1753,75262642858011976906588310),(1754,1022421581635739802),(1755,11437373172956055117849),(1756,1108016365720846471),(1757,262474119257666047147430658054),(1758,1108012516356276359),(1759,11437445230550093045801),(1760,2535581007852476998544656895000622),(1761,1126036812013772990),(1762,120960574963733),(1763,89464347790445215167488017),(1764,32946660030213411013967876),(1765,13208422760010325221414),(1766,6789122479188201242757),(1767,104464813072519),(1769,6789163015433339715717),(1770,15089914069593136472110),(1771,4612122914324849532953),(1772,11806353092076257017881),(1773,17181917367),(1774,1135039063399112876),(1775,18777597050402363529304283675741339692),(1776,119989097627488584571437060),(1777,263407994123709837068228209976017072538662900454580268),(1778,119989023840511190087385094),(1779,10330568516986596392967),(1780,807226369962101599172454383657),(1781,1657386792259280944),(1782,21460868448531279285133316),(1783,8296352310013454361379438493581316),(1784,8486358050205779361942),(1785,8486515684439812800662),(1786,569517103277352646072343863432),(1787,140754468872423),(1788,1139541010336301218),(1789,89464347790445215033270289),(1790,10330361342607443001351),(1791,1711436585125814331),(1792,342311506039324676),(1793,56831393532348856878730946588411346964),(1795,9076820505846399418518),(1796,869295345343078550),(1797,9076838540037124972679),(1798,74356059178275094828253334),(1799,10920940892388331790341),(1800,227056332455986),(1801,96218006077585),(1802,7305658333200229924999),(1803,16175128774),(1804,855784546461073558),(1805,14610330271413866733609),(1806,119688268305299409180672066),(1807,139104395755684),(1808,911158025053409146512668680231),(1809,1711436585126035507),(1810,7121289988698641997972),(1811,140753663434972),(1812,555401969594952438438998576675246869856304),(1813,1107989974287311011),(1814,1153060605713186870),(1815,140754267152567),(1817,108202919607636518030991401),(1818,16846258372),(1819,9335119953376042066052),(1820,111225344855152482161532969),(1821,98530332310453589293457414),(1822,981897982156111924),(1823,1139548706112372898),(1824,3911142138673776615490),(1825,122105418783589787358388268),(1826,76471347316701020504293538),(1827,981897982156128310),(1828,1135026966690889852),(1829,1035947774888738918),(1830,58488323989294119146948471849461481476),(1831,132504104542370),(1832,1085497815277756578),(1833,15089819494548301324294),(1834,77378373745326615426252960),(1835,567642165837492077691192826380495274262534),(1836,132504305901737),(1837,140749837885593),(1838,981897982156013608),(1839,1013416031379857570),(1840,136351724003460),(1841,9445859000902237913250),(1842,9335137969974447194260),(1843,105015844110498),(1844,140754468438189),(1845,6715299436706505596949),(1846,6715425574331791884309),(1847,7231862348606625349765),(1848,14020088505352482988085),(1849,114859316620739711664037924),(1850,940910598825037211316523638808),(1851,435612606275438937280907693534607654928390),(1852,14905446628856040955950),(1853,8264952076524132671509),(1854,101167217795220),(1855,8855513642148115513494),(1856,9445813924218732282006),(1857,17181819055),(1858,8855247886883912065045),(1859,1126030764565627049),(1860,17614096554156082120668584884350394414),(1861,103366375415977),(1862,9482761497897508184233),(1863,4612163451120884760642),(1864,6494042131851214160008),(1865,10330320810210796642311),(1866,72844643581776435227148424),(1867,76472675441733133845823633),(1868,1747420847360221188),(1869,7084198295981418356761),(1870,1153058960070795463),(1872,1153054009718079663),(1873,66499000482380000225575060),(1874,428359293447726618612752400430),(1875,7305698876042572267655),(1876,5131994385304842168997379719700616),(1877,3911115110478942609412),(1878,77380587633858429484122274),(1879,1067465824917815432),(1880,623994324093657047728676741256),(1881,815235105438089240),(1882,69292256472921256682627201400486117382),(1883,4505169775592842214909403513905675749149523974),(1884,1135039062660710564),(1885,633883637795457573870428749979),(1886,111225344837137533896097839),(1887,767611684168205080125381959686),(1888,770030744179842629739735072788),(1889,990879889220599955),(1890,1040432680335081607),(1891,1012738318503120918144163717124),(1892,6752292051881731293334),(1894,49570570839711810090344468),(1895,76171181955672715442585733),(1896,9298239969978848706693),(1898,9076883578784056729766),(1900,15975272211238770384916),(1901,74961075454363176883257360),(1902,9298239989223523713188),(1903,262472607989702051718334824452),(1905,3023169),(1906,30830486412040402689474564),(1907,215421214167868895066453123092),(1908,139104932503721),(1909,6789217066326523396244),(1910,4605248180502201430216288426319477242811531268),(1911,6937351691901245574968838457573383),(1913,309514329408786528776199782420),(1914,1157562008867749952),(1915,104464343261326),(1916,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c27084e91069 0xffc0d9819902c6 0x221c3778981170e 0x164c29681b906d6) (w 0x28e472b41b9930a 0xc646068c388d9f 0x1e344d38d6f0682 0xebc3f487e30ee2)) (q (w 0x1e3473b4b8785fa 0x1e3472b4c398f62 0x14c261ec7e90fc6 0x175c4434c519c82) (w 0x1d3c5298e028baf 0x31b63c1878b133a 0x221c0788c879336 0x324e1d7893b0a8e))) (q (q (w 0x324c650c11f13a5 0xbc4c281b91216 0x47c64341b98b26 0x15140dc4c8781e2) (w 0x7b42248ca88373 0x3ac2c58b8e9927 0x12ec7724b8f81e6 0x350e27f85310686)) (q (w 0x221c6d5815510a5 0x23c12848539bae 0xdac2f482df03ce 0x7b44f04d659176) (w 0x58c0af8e95188e 0x7e40cc819d02c2 0x1e441a0834307b2 0x2e1c29884570d9e)))) (q (q (q (w 0x22ec49d822909fe 0xebc49380f301d6 0x1ee428c4d8f85fa 0x2d5a3dcc4970932) (w 0x171c32f833d1872 0x1864241852f0b82 0x1e444048c7f171e 0x30f4367881f0b1a)) (q (w 0x8a46c781231ab2 0x3cc07586331276 0x6b404783af124e 0x375c44384ff0ad6) (w 0x99230cc02f05fa 0x8442388e591572 0x1a2430e8c2d1c2e 0x3594485861912e2))) (q (q (w 0x25a46eb888710a6 0xbc45d89850e06 0x350a429c1b90806 0x1b444d74b5785fa) (w 0x26be10a8d3b06a2 0x1ffa64ec1a91939 0x5223ffc1a90596 0x12ec7474d3b96b2)) (q (w 0x17c458983e89b1f 0x259c2a5887d096e 0x214c1b681150ba6 0x206a25bc1b9125a) (w 0x19f418785af0892 0x79c1ff89f3095e 0xdb425b88ab0bd2 0x289a25bc1b910a6))))) (q (q (q (q (w 0x34242618487094a 0x7b404384491626 0x4b409881371022 0x375c1b6852d0ba6) (w 0x37462a58852944f 0xc3c2d784491021 0xffc4f984af0cfa 0x374443585e903ce)) (q (w 0x12dc5138dd706da 0x31b225bc02f10a6 0x39ec43e831b023e 0xc5448082fd13a2) (w 0x23e401783af0372 0xa7411349d1896e 0x289e128824d044f 0x12141a185f31c41))) (q (q (w 0x35643c88823126a 0x15ac11484570d9e 0x380e01780eb05fa 0x269c6ad88311ce1) (w 0x3cc0758b570f22 0x16342b583af124e 0x162c7018b578b16 0x3cc5c385310b1a)) (q (w 0x1ba4493888501d6 0x214c27f8dd110e2 0x15ac25b88f9075e 0x45401789d11bae) (w 0x38860fc83429c0b 0x2e1c298858b1c05 0x249c07980eb09fe 0x380e017856b075e)))) (q (q (q (w 0x24d4529869d1411 0x380c0918d591afa 0x3ac27f84d709a6 0x15ac1d7892701e6) (w 0x16347014a09805e 0x21242048c389c07 0x2c942f98e710c8e 0x2c143fc88230b36)) (q (w 0x8a470181230d9e 0x249c07980eb05fa 0x2824017856b075e 0x57c05488108813) (w 0x6bc7688199033a 0x136c3ff4a09811a 0x33143688a09109a 0x1ba4442840910fe))) (q (q (w 0x152c438892701ca 0x27442b58dd71c0a 0xbc1d784b711f2 0x4dc3e644b790a6) (w 0x2b5c00e87ff8262 0x27d428e893f0b1a 0x1f1c0a485690e92 0x274607884ff022a)) (q (w 0xc3c2d784490f99 0xffc4f984af0cfa 0x274445f85e903ce 0x374444481a70b16) (w 0x25ac429802f06da 0x2b5a429c1b9096e 0x163450e85690056 0x2dc42c58c6d0f8e)))))) (q (q (q (q (q (w 0x222407881a7023e 0x24fc429890d1ba2 0xbc27f84b712d6 0x21c76841b98372) (w 0x6e43798920896f 0x15bc2b38a2290a7 0x214e2a2885293a3 0x245a504c5f11625)) (q (w 0x6e442989690dda 0x22ec1d28bf090a7 0x282435c4bf186ca 0x294c730884717e2) (w 0x4b444380f10a36 0x28264c2856b09fe 0x3b424dfc613137d 0x221c6d5808f02a6))) (q (q (w 0x54e0dc89210de2 0xd0c6e8c29117e5 0xecc3b88db71c07 0x381628d89270fbe) (w 0x242c17e815301e2 0x26142b584ff1412 0x24840178853022a 0x15c21941538372)) (q (w 0x17c412685b31626 0x282618f86b903b6 0x282650483a51949 0x394652cbf1124d) (w 0x281449081b713de 0x26142b588870452 0x66406c8a089c63 0x23c07288bb033a)))) (q (q (q (w 0x211c718890b05fa 0x146c3ef8a530f1a 0xfcc0db89ef01ca 0x221c4c2856b09fe) (w 0x214c0a98229140a 0x3660dc8921005e 0x19e435b8c8b12e1 0x27cc5f881f9042a)) (q (w 0xfcc4c2868d13e2 0xecc1468bf29413 0x35244cd83430b32 0x242c5f8c2fd1b6e) (w 0x1d443b881531412 0x1f5452f87df0f1a 0x294c42387db104e 0x15ac27f80f10a36))) (q (q (w 0x3643788981130a 0x6e4490802f10a6 0x47c652890a82a7 0x26142b580f102a6) (w 0x2484017885301b2 0x166414641538372 0x36dc6a4834317e6 0x242c1d982fd023e)) (q (w 0x26040a98365124e 0x1dc43a888270de2 0x3c428d87df0fb6 0x248401784ff01b2) (w 0x214c4c2856b0372 0x54e2a5887281b3 0x3ac2504c1b901b2 0x1f2c0438b130892))))) (q (q (q (q (w 0x36437481370262 0x2fc447b4c8b8372 0x2fc41b68c8a97e3 0x247c08a853108a2) (w 0x1d443b880d90dd2 0x1f544ce87df0f1a 0x3c428d87db104e 0x248c2b5802f09fe)) (q (w 0x322e0dc8a0910a6 0x7942d7847b1149 0x12bc33e830f0f96 0xdb42f483ff13e6) (w 0x6e406c86e91132 0x47c5f841e59916 0x1e3441381e511ee 0x1f7c3ed87710ea2))) (q (q (w 0x247c50480f10a36 0x13fc491856b0dd2 0x36442981b9005e 0x7962a588848373) (w 0x166a429c54b1111 0x6e2452c1a509b6 0x2c4206cc0d90dda 0xdac72d41b987f2)) (q (w 0x27940aa8a269413 0x22ec58981ed0c02 0x4b46d5812b011e 0x36ac49380e51da2) (w 0x15ac01783af01b2 0x196a4f2c08f130a 0x187461684750482 0x27bc30c89711c2e)))) (q (q (q (w 0x242c49380e5035a 0xbc1d780d91aca 0x18664f289850ad6 0x3cc0758b8716ad) (w 0x27961d7856b124e 0x162c5928d851591 0x1e44411881f0b1a 0x48c3678d59160a)) (q (w 0x3ac079840913ca 0x282448582fd124e 0x274c2b586191302 0x24ec06c8229110e) (w 0xbc4c28921075e 0x28261fd835a8c33 0x242a5abc1cf12d1 0x322e36c8bf187fe))) (q (q (w 0x2d545bf8671023e 0x20d40d182cb0d52 0x13dc27084e910ca 0x2c6c2b081b30b42) (w 0x3644b48b571302 0x18640788985075e 0x18646eb802f1242 0x18664c2802f1242)) (q (w 0x6dc50b83bb0399 0x281444388bb1456 0x186420180d90452 0x242c1d2899a839b) (w 0xba43f58c070777 0x146c3ef878d0362 0x25a42b584ff01e2 0x28ae275865c942f))))))) (q (q (q (q (q (q (w 0x3644c281cf142d 0x73e01781cd0c32 0x1aa45aa867113d1 0xa542d084e9106a) (w 0x3aec0cd4295837a 0x64c31784cd142f 0x1b6c0de88bb052a 0xa5630c80d907e6)) (q (w 0x6ec3f583bb0845 0x229443283f305ce 0x1f7c4fa878d0ff2 0xa544b4856b0a36) (w 0x73407881cf1302 0x36401784ff0c32 0x3646bf81cd930a 0xa562c989d2839f))) (q (q (w 0x146a1ddc5450399 0x26745298cd31b1e 0x2dda30cc7830f16 0x18623f5c7910ac2) (w 0x152c43e461989fe 0x32961c18bbc96af 0x19ac73a4d6590e2 0x1d8c3c885bd17aa)) (q (w 0x14c422b87090d9e 0xbf418a84ff170e 0xebc49380f301d6 0xbac300865c8b7b) (w 0x33944268bdf09f2 0x1ee42cd81a10352 0x1b3c3fc8809171e 0x16f408a8123187a)))) (q (q (q (w 0x21fc20486831d0a 0x249c075854b10d6 0x2d5c2b58d6505fa 0x36418a822909fe) (w 0xbc1d788f9039a 0x16f61c18afc8813 0x2b24592466b90e2 0x2c1436788230b16)) (q (w 0x22144f281230e2a 0x33142d38d7b0c26 0x249c07580f30b7a 0x2d5c2b5866b05fa) (w 0x36411484090b6a 0xbc1d788f9039a 0x240430c899a8813 0xebc20480f11bae))) (q (q (w 0x73c47c83bb005e 0x10240a981cc8813 0x19ae1d98dd08c33 0x1864078811f1c09) (w 0x23dc48b82fd0ad6 0xbc27f81cf0812 0x214c0e641cf8776 0xf744bb4409839e)) (q (w 0x12ec2c583ad074e 0x1ed464389a50f8e 0x2434367c11f0c33 0x102407881a71afe) (w 0x73c4b5893f1246 0x36401784ff0776 0x75412441cf839a 0x11dc12743bb83a6))))) (q (q (q (q (w 0x2ef2204c2151082 0x7340e7837f01b2 0x7362a2890081b3 0x73e22b84531b41) (w 0x374c07c812f1279 0x4be09681ad13de 0x289a3b1ca391d69 0x7b43dcc5af0b4e)) (q (w 0x4b46d5812b0892 0xb2c2084977811e 0x11d403049e58352 0x279443281750152) (w 0x5d60d68ac503f2 0x79c2d6867d13e5 0x17a645d85e90c16 0xc513c56915ad))) (q (q (w 0x27d43b1851d0a36 0x1b2430488349593 0x58c0bc81770166 0x5d41ec8199033a) (w 0x162c56487a90f22 0x2604351893b0b1a 0x1b944b482fd0dc6 0x5d602180e509fe)) (q (w 0x158c0ae87530eb5 0x3541d683a703c2 0xc7428d80030242 0x28e44fa87630636) (w 0x24f2001c4ff05fa 0x374c4f780f902ea 0xbc04785e91216 0x36435789eb12ee)))) (q (q (q (w 0x10320bac887035a 0x2bc06541798e42 0xc741d681e08ea7 0x2bc62247638636) (w 0x6640ce8a2302c6 0x25de49d83d907b6 0x58c1598be71279 0xa1475484110086)) (q (w 0x73c15588651a4e 0x27942b085690b2e 0x2b4c3d385190a62 0x1e443ca899f13ea) (w 0x22ec49d84ff0682 0x162c2c681ad011e 0x1f6c4138646850b 0x2ccc28c85f70586))) (q (q (w 0x2c1460d8935090a 0x2e1e07980eb1ab2 0x1a0436f85a71ae1 0x2e1c021893d1926) (w 0x37c0b1815f0a26 0xf6c1ee8199033a 0xc5428a828507b2 0x14b417e81ad1276)) (q (w 0x1a8c2c5858d09fe 0x3ac07280d91302 0x20d2142c02f01e6 0x3a1c5e586bd1d46) (w 0x18fc298861308a2 0x1e4c3ca882715a6 0x260435181ad1176 0x58c63e4b8f8dc6)))))) (q (q (q (q (q (w 0xd041ec8199033a 0x127464e8865171e 0x145c56b849509ae 0x3cc0aa82850876) (w 0xbf40d6893b01ca 0x28144438a3b06d6 0x13fc017822902ea 0x1b8c4c0858b0b1a)) (q (w 0xd02142c0d913a6 0xe9c3b887f91bc6 0x33843ef89f5075a 0x289a56bc2fd0a3a) (w 0xc28d8a278002 0x3a1a5c7c4ff13ea 0x12543048d8d0c26 0x58c26884c7106a))) (q (q (w 0x11440cc819d08fe 0xd04298815507b2 0x2e3c3c887e31046 0x1abc1428ad70876) (w 0xbf40d6808f1276 0x5d450288871476 0x163427f802f0452 0x1b8c4c086a30b16)) (q (w 0x2e1a142c0d913a6 0xcfc61c828d074e 0x1f7c3b8893505fa 0x306c28c87db104e) (w 0xf745c3428d9ab2 0x1de2146c28d07b6 0x1d9c21882550d42 0xeb4161817884ab)))) (q (q (q (w 0x9541038eb682f3 0x95638882fd1472 0x349c23a8ea71279 0x7b435e8df504ca) (w 0x92c74385b503ce 0x18fc15986131b0a 0x7e412a88231c52 0x22ec3578229067e)) (q (w 0x23c0dc86a305fa 0x5e421d881f035a 0x24ec49a8485093a 0x166a12ac6e31302) (w 0x27f46cd8e290816 0x1e4c3ca8a39104e 0x8a40bc82550f22 0x3274432893505fa))) (q (q (w 0x260449d8485093a 0x2b413241798dc6 0xf744bb819d04ce 0x3274432817907b2) (w 0x306c242828d093a 0x24ec07280f31ab2 0x26042c5858d1176 0x48409180d90dc6)) (q (w 0x6b414281150372 0x28ec01789d309fe 0x5d4502852d110e 0xb4413241798452) (w 0x21940fc824b05ba 0x95645d89e5067e 0xeb41d381db1bc6 0xbf449d8ce1148e))))) (q (q (q (q (w 0x79c7098264851b 0x22ec4f2825510ca 0xb0c05c8864867f 0x24f451184d10152) (w 0x10f4011802513c2 0x96051893b003a 0x2c1471482c31665 0x58c0af80250e2a)) (q (w 0xf6c1ee8199033a 0x208c146833f07b2 0x1ea43c887330ff2 0x4840dc81790006) (w 0x260414281150246 0x3642c6858b0dc6 0xbf40d6808f1276 0x28144438a3b13a6))) (q (q (w 0x13fc017822902ea 0x2e635789ea804b 0x5d606c86e512d1 0x5d20bccb5d1dbd) (w 0x50429685150b1e 0x14b42c74025804a 0xe6a0bac5150282 0x1212142c20908ae)) (q (w 0xf6c721428d896a 0x19c4317882c8817 0x2b1c20086d90db6 0x22ec36186c70c12) (w 0x11243dc44318d46 0x55421ec1ed0106 0x302c4438dab0256 0x992263c02501b2)))) (q (q (q (w 0x33940dc8ac71cd2 0x22ec06c81ad098e 0x1df2263c887004a 0x28bc32b46a18516) (w 0x3002399c3c3158e 0x17f43998c49145e 0x364278890a8e67 0x1c1448847b992d2)) (q (w 0x104c3d48a3913ea 0x110471a86c28e0b 0x5d43dc482d8c12 0x153c2b847b9898e) (w 0x20d45b887b50f8e 0x219427484e10346 0x1abc27f8a3f0b42 0x25a40d9811f1276))) (q (q (w 0x25de07889690afe 0x25dc30cc1a70c31 0x36427f87b9023e 0x131c07880251276) (w 0xb3c50b44c7805e 0xf3472784231ae2 0x2f8434486db0362 0x24843dcc8bb07e6)) (q (w 0x9606c8025098e 0x3624f0c08d04a1 0x21c250bc0250dc2 0x2ddc3c84a3f8a96) (w 0x2b5e6bf81cc948f 0x28fa5b8c54b10fd 0x28fe50b80251afe 0x2f7a5bbcac70d8d)))))))) (q (q (q (q (q (q (q (w 0x169c3158a97112a 0x1a0c6bf8903198a 0x3640128a1715ae 0x1f542978806970f) (w 0x15842d1851b0f8e 0x184c1328d63152e 0x24ac6c483f90802 0x2254351868309fe)) (q (w 0x2b5c0d38b871afe 0x940178a3f01e2 0x2f7a403ca1701b2 0x31e456386c50c0a) (w 0x2b5e4358a3f8d46 0x2e1e06f815f1921 0x1b145c7c60b17bd 0x2f8643586a3158e))) (q (q (w 0x1a0c5f08401198d 0x9406c8ca517c3 0x13fc30c4be7942e 0x47c078833911f2) (w 0x154c2b88cd28c33 0x27d4569851d0a36 0xf646db87910f2a 0x3c430c86831256)) (q (w 0x201c19c88f917ce 0x364357802f09fe 0x108206cca17004a 0x21ac1e681b107ce) (w 0x21cc34c866f152e 0x285c1148a050a96 0x201e0d88e548ae3 0x26946db8597148d)))) (q (q (q (w 0x1a8c34186d907b2 0x23dc502c0f109fe 0x35fc52a837f1a8e 0xf344034a478452) (w 0x201e50b85451156 0x201c569c545122d 0xbc50b8571148e 0x15c45238ad2900f)) (q (w 0xbc403837f142e 0x36dc3f58d628ae3 0x201e2a5886c8fd7 0x146a142c1230509) (w 0x11441cd4a439486 0x291e2e885cf03f2 0x21ac36c83cb07cd 0x2f9e2a586830d46))) (q (q (w 0x156436c839d0d01 0x1b1c3058bcf04ca 0x1a8c44c8a0b159a 0x54a1cecac70d06) (w 0x1be40a94be797ce 0x69458b4be797ce 0x30060d28a4e962f 0x233a61cc0f11089)) (q (w 0xaa41a84c3d8a8a 0x7ec0ee8bf2988b 0xd0c1a08c87143a 0xbf447c8ec118da) (w 0x31b60788339023e 0x31f61e583e71255 0x321e63686f9112a 0x24c2502c11f1409))))) (q (q (q (q (w 0x224463e4c918df2 0x2fca652c6f91922 0x1be44f44ce183f6 0xda446e4ce58d46) (w 0x3b041a14d2786ea 0x1a0c4f44d4785fa 0x23126b2c6f90d46 0x15c45f38d6518da)) (q (w 0x20cc1458ac68ae3 0x2b1c1fe892a9067 0x1a8c44c891f173a 0x18a4315839c97cf) (w 0xe7644c85a7198a 0x1abc2b889df1c59 0x39a45ef45719aca 0x31b649584011552))) (q (q (w 0x35942b888df1132 0xf9a1a7c683069e 0x29d4505842104fa 0xe041e685718382) (w 0xd3c48d86f91162 0x281458489049133 0x246c37c88991102 0x32444764899869e)) (q (w 0x22661a7891b1132 0x1e440a58c1d1439 0x38443bc87470f06 0xda4469890505fa) (w 0x3c42f285e706fe 0x22642a289628bcb 0x19721a7c683069e 0x35ac2d58c5d08f2)))) (q (q (q (w 0x2f822f3c5fd1892 0x281446148998df2 0xe0444c8369190e 0x329437c869906fe) (w 0x62a53ac1531133 0x281447b418f831e 0x281652b8d7f11be 0x247c66f8be70709)) (q (w 0x246450288c50bb6 0x5044ef8699073a 0xd3c357889914ea 0xd3c6728ad2869f) (w 0x9fc0fb434f8d06 0x22666a98b9c873b 0x23b4482811f0bc9 0x2ef427f837506d2))) (q (q (w 0x246c37c854b1102 0x2c4132434f869e 0xdc35e818c8bcb 0x24f24efc5af0b56) (w 0x2146e64a05843e 0x112408189de94eb 0x2c2603c815a93bf 0x2f9e2d58e370b5d)) (q (w 0x16ba60ec0791279 0x1752624c44903ea 0x18ac2e84c8780b6 0x11240f68d2c9923) (w 0x337e45d85e6994b 0x22ec0db81551d01 0xf2e66f88870796 0xf2c45d8571110d)))))) (q (q (q (q (q (w 0x2e61e680b9069e 0xf6461c83eb1215 0x24ec4bc81b10842 0x15c60088c688797) (w 0x8a41e58c0b0715 0x2e41a788f30282 0x14545d0854c8797 0x1f525d0c1410a5a)) (q (w 0x337e28d87df1b52 0x2e41a78ba10795 0xf2c3dc88d88797 0x5d405c43cb869e) (w 0xd3c1e586fd12d2 0x6845fa40b9879a 0x28741fa899a82eb 0xfac71543cb8eb6))) (q (q (w 0x1bf65ac832087eb 0x32423adc5611575 0x1ee634482651642 0x248255dc4411581) (w 0x2bf205cc34f0172 0x1b1a1a7c54b070a 0x18141324ac18af6 0x2c861fc82648c0b)) (q (w 0x2df2578c2d915e1 0x27c41a4b7d85b2 0x2e860c3818d02c6 0x21460e4bf5987e) (w 0x324630f8cea983b 0xe12427c84f04c9 0x33ae34c8ce58a96 0x1b0466680f115ad)))) (q (q (q (w 0x18946474ad789fe 0x2b5e56b86c29aa7 0x354e56383d51aa5 0x19726b2c6270ca9) (w 0x16b423c8d6b84ee 0x354c5054d89807e 0x216437a85fd1b1b 0x19bc44c4d8f8c66)) (q (w 0x226637a85fd0cda 0x170c23c86130ca9 0x8ac11986670b66 0x1aec56b831b03b6) (w 0x69c0a78a6b074a 0x1e343a880b90bfa 0x146c3ea8a5f0fbe 0x1bd46aa856109fe))) (q (q (w 0x1aee44c8cc106de 0x17f435d886b1b19 0x2264660836f0dea 0x29ae6c485aa8d77) (w 0x19d45ce83a51065 0x24b4455896314d6 0x12f437a85fd0a8a 0x1e3435d89d31bce)) (q (w 0x13fc28d87df0ea2 0x2e46c78d550ac2 0x2e743138ac68d77 0x29ac27186750caa) (w 0x1aec078886b1b46 0x33046aa85fd06de 0x72235dc6f51132 0x36fc63f8d8107b6))))) (q (q (q (q (w 0x1f7c0ee81df0ee2 0xbf427f851b1486 0x1aec67541c98402 0x1bd444c80b90806) (w 0x19d46a98b9c8d77 0x2244419c38514d6 0x226466086bb1432 0x17f405c84030dea)) (q (w 0xfc6b585ac8d77 0x1b142bd8675188e 0x16b250cc5fd0d96 0x20d256bc03f04ee) (w 0x161c2bd8c471aca 0x2b1c01f86751366 0x22ec2fe8a1907aa 0x20ca35dc6e30d76))) (q (q (w 0x17f444c8cc10a96 0x1aec46c888d0dea 0x399a35dc0b90806 0xa240c1483387f2) (w 0x226627280c48513 0xbc250cc62b191d 0x323e06680c50542 0x18242538b0b1999)) (q (w 0x302c1c2482d905a 0x2e42018a550a96 0x10ac48887a89617 0x5e2215c7050826) (w 0x4643a887f91822 0x1f1c3ef89f5023a 0x37e20bcc4ff0a36 0x152c5f047058d4e)))) (q (q (q (w 0x182c5638c56999b 0x33ae663840117be 0x2dfc08e81190855 0x2edc427442b89fe) (w 0x190a427c6c90c16 0x289c28e42998532 0x289e4fa8ac90a36 0x2d741ee83db1d11)) (q (w 0x2c2a564c4110826 0x152c7424b0b8dc2 0x223e304888e9aa7 0x2b1a6b2c0670299) (w 0x1b2a6b5c6c70fb2 0x1c1656386c70e0a 0x39e2504c21b1411 0x15fc3824d898576))) (q (q (w 0x74631581d09b1b 0x20d26c7c1a702f1 0x18241328bb70e96 0x358a3a5c6c90c16) (w 0x1f6441a892b0af6 0x1a2435188bb105a 0x16aa416c5a719da 0x15ec2c385ad184a)) (q (w 0x6e413246bd8d7a 0x744563874a9b9b 0x37323a5c6a31176 0x277c3058dab1b0e) (w 0x1af435188bb0d92 0x277e0d685a719da 0x277c35f83d5007d 0x242c30c888707ab))))))) (q (q (q (q (q (q (w 0x20b467686bd0e96 0x2e447989790b4e 0x377a35ecb0b09fe 0x39fc3f046bf8c2a) (w 0x182425f8e448e97 0x213c1ff86c904b6 0xe3c4858561074a 0x50430c8d8f0856)) (q (w 0x22ec49d89790806 0x23cc46c8981058e 0x2c2c05c86bb0d46 0xffc096874a8857) (w 0x1ea43fc8ac88e97 0x1d2c48582fd144e 0x10ac44381ad0b1a 0xb1c49d89790b16))) (q (q (w 0x13fc47988d91302 0x1aec58586a30d7a 0x25c259442b8172 0x1824220858709da) (w 0x242c2cb81c8905b 0x6840d388870e96 0x236449d89790856 0x1a8c35e897111e6)) (q (w 0x72658580b90d76 0x274c27889771215 0x25a437289790172 0x2c2c47981c90857) (w 0x30fc1ea84308393 0x3c444385a719da 0x3421eacb0b11e6 0xc5c1d682370f1e)))) (q (q (q (w 0xc62218c20105fa 0x28e406886bd83ba 0xbf43d387a9133e 0x774544478f8402) (w 0xf740378b330476 0x104c20681a907b6 0x1c1c39484310f1e 0xbf41008285160a)) (q (w 0x1a8c0d6874a8863 0x25c42ed84311216 0x24ec4bc84ff07aa 0x2e435d8981058e) (w 0x221c07580f311b2 0x2c2c47981c901e2 0x23cc0e480f113a6 0x1a4450441c99616))) (q (q (w 0x3842ae851287ab 0x3861868ad10746 0x2b62218c6130fc1 0x1bcc4f4455d860e) (w 0x10be21788c88d77 0x317a394c68d161d 0x21d46cc478f8d1e 0xaae21682aa9193)) (q (w 0x2b9249cc3bf1271 0xd9469e4977838e 0x26be1b689ae93bf 0x3baa1bbc3770e79) (w 0x39f4565473d9cfa 0x289e2168dba9413 0x3702512c6731449 0x10b40e74a898bc2))))) (q (q (q (q (w 0x10b63718a3e839f 0x309a35fc5e30d7d 0x6c46834a3f87e6 0x2b660028ebe9597) (w 0x12fa050c1b10141 0xe4c1ef44bf8cf2 0x2b962178d7c87bf 0x2642454c8a91a85)) (q (w 0x75c5124b0f87a6 0x309e07c8ec2944b 0x12fa51fc6f1147d 0x1b845f044bf8802) (w 0x213e563884e97c3 0x295262fc6851981 0x34f65858d0786c6 0x358a6a1c5610f8d))) (q (q (w 0x31a2625c92b1896 0x640078493086a 0x169c674888f002a 0x1a8c37083d70c52) (w 0x358a6bec6850b4e 0x34f46be4d439a86 0x847764d7d9616 0x360411b823b16ba)) (q (w 0x27d43b8876d0ff2 0x146c2c587df0faa 0x363e2ed820109fe 0x3666370868318d9) (w 0xab46a14dbb912a 0x22b40d38d9d1256 0x1a0c05c84ff12c2 0x350e08f86e10d46)))) (q (q (q (w 0x1d1c495899f120d 0x241e08f80b919ba 0x13fc66f86131b39 0xd1a66fc201023e) (w 0x176c6ce89670c4a 0x241c45586a319be 0x31c434186e10402 0x1bdc37086a31a86)) (q (w 0x33321a3cdbb0d46 0xd1e1a386f78dc2 0x1a0c1a3888d18d9 0x2c2c6be8d3d0dc2) (w 0x17f468f8b9c868f 0x31c62208c249617 0x3762666cec10689 0x1b846754cdf8576))) (q (q (w 0xdb4675c8950d06 0x186269ec34714aa 0x2b346cf46199c22 0x31343148ac71ac6) (w 0x22ac3518d9d1256 0x7e44834d438d0a 0x1ed42d384510baa 0x34f405c8d43034e)) (q (w 0x350e37083470d0a 0x1b1c6d186291531 0x1a8c37087d9158e 0xe0c3428d4310d6) (w 0xbf430c4d43868e 0x16ec017461989fe 0x23b44758683120e 0x33743da87470c32)))))) (q (q (q (q (q (w 0x186608f80b9034e 0x24ac1ec84010fd5 0x23a445586830d46 0x1bdc37084ff0c32) (w 0x151469e83471a86 0x1a9c302461994aa 0x181656386c70d96 0x189e27186270cb5)) (q (w 0xd1e1a38ee90c31 0x21c230cc45f08fd 0x2e1a3f5c38306da 0x18bc41a490782c6) (w 0x58c364884f0c12 0x22ec0ce819f02e6 0x2e1e35187e107fe 0x34f629685150a99))) (q (q (w 0x19e41ad4d43868e 0x164c2154d7d8cda 0x10ae1a388f31a86 0x7241b58347025d) (w 0x1b8c6fb412f8856 0x367e33a86c89a87 0x18a40818c3f030d 0xf0c0dc8ab91b56)) (q (w 0x1a2454b89070f72 0x1a8c0d688bb0b4e 0x1b8c3998c3e8787 0x2b226d1c8bb1a6e) (w 0xc6c20284070b16 0x76c0dc878d04aa 0x158428d8a430fbe 0x13fc17e89791276)))) (q (q (q (w 0x24f212ac0b9068e 0x19bc6498a970bca 0x6746b886df080b 0x309c0dc833f07b2) (w 0x1a8c0d688bb04aa 0x1fe43c887a9011e 0xbf414280030b1a 0xf0c4b882291276)) (q (w 0x260428a852d0856 0x25a427f81c91b46 0x2e4479812f1216 0x16ec2984255868e) (w 0x1f8c12a81150686 0x8a449d80030f22 0x25a41e18971050a 0x10ac0e48979098e))) (q (q (w 0x2e417e85150a5a 0xd1c097890b11e6 0x151c215400389fe 0x4b42f440038006) (w 0x2edc5d98ec8825f 0xcfe40785c484ab 0x2c2c2d6832d1cc9 0x398c33785fd173a)) (q (w 0x1b8c35188bb1862 0xcb61a380031302 0x158442782a90fc1 0x25e40bc86a31176) (w 0x69c1838d191276 0x25a400189ad110e 0xcb41a3890b09e2 0xd1c08a88d90172))))) (q (q (q (q (w 0x101e3148bca82f3 0x8ec11b80211191 0x2d42008af28857 0x58c30588351272) (w 0x6340c386c90962 0x158408283d3035a 0xe8a0c3c6a31176 0x9941fc830902da)) (q (w 0x2aec41a8d871552 0x5b62d38ced1abe 0x1a8c45d85db12e2 0x1a8c45d816c8747) (w 0x6a43b6842a82db 0x13fc28d8d8f0fbe 0x25c41fcc201058e 0x32840c383a302da))) (q (q (w 0x47c0908123110e 0x24ec4bc811502f2 0x2e41a388d90006 0xe8c3204179865a) (w 0x20541f082530bf6 0x121439c86130f46 0xe4c2c6858b0fc2 0x1ebc4018dd916ba)) (q (w 0x1d3c3a88b7f104e 0x25a40d381490e9a 0x1abc4d684f1110e 0x1a8c001893b12f2) (w 0x242c19680b9058e 0x5e41a388d9068e 0x182425f893884a7 0x7d43648dad066a)))) (q (q (q (w 0x36ac1e981ad020a 0x1a8c45d8561030e 0x10ae2ed8236830f 0x24e46c389710402) (w 0x2d74511826704de 0xf6c1ee876f1006 0x3b9c5bf874d0ea2 0x24ec4bc81a719ba)) (q (w 0xfe2137c2c71176 0x267452f8d811712 0x146c3ef87d50ee2 0x5b44b8820109fe) (w 0x9bc44383a3030e 0x24ec4bc858d0b16 0xd1c46c86a30006 0x94c0bc832d0172))) (q (q (w 0x94e67c896882f3 0x5e61a3800302f2 0x22ec1bb85931a79 0xd1c0bc800304df) (w 0xcb6558874682f3 0xd1c001817904a5 0x5e60b181988007 0x11fa129c1df0639)) (q (w 0x199c1cd434780a2 0x28da1bbc11f13da 0x11fa1d1c06d0346 0x36ea1fcc14d00c6) (w 0x31b2263c1c91a0e 0x13c63708683116e 0xd140a6822f0c81 0x1eb44cf870b104e))))))))) (q (q (q (q (q (q (q (q (w 0x184c20887a70f56 0xb1c6638a9907b2 0x47c0d386e10d06 0x17c405c893709e2) (w 0x13c637083d31416 0x1a0c278886b18d9 0x346c0e484c70dc2 0x131e37086830392)) (q (w 0x1b843418c6d0391 0x201a263c4c7111a 0xabc5c344f18282 0x1a8c49c8e610dbe) (w 0x22ec5db868d07a6 0x125461f84be855f 0x394c36f84850c5e 0xc2402182650802))) (q (q (w 0xcc42c6858b127a 0xabc1c68a151322 0xf4c60181f103ea 0x1a8c00180e5110e) (w 0x25e40e480b90806 0xabe26388bb1276 0x12fe45d8e831271 0x6a426d8acf13c9)) (q (w 0xca620083288b8b 0xc1c2ae8b5f1789 0x5b22f4c8bb06c2 0x1daa0b6c1c9098e) (w 0x362c0148e0f19b2 0xa8c178473989fe 0x22c06280cb012a 0x2d3426884db10ca)))) (q (q (q (w 0x25c42ed86131ae2 0x2882407c98111b2 0xbec36f834307b2 0x3d428c48158ce6) (w 0x267452f8d811712 0x1dac3b489f5133e 0x205419a81db046e 0x39427f8739101e)) (q (w 0x50449d83150806 0x176c10082c7035a 0x1ce64c088d912e2 0x254407c0af1131) (w 0x39ba44ccbf5102b 0x6746d5844903ea 0x226449c8401015a 0x1ce40d488650116))) (q (q (w 0x6b41e988bb0d46 0x3940e485e91216 0x5b40c380b90006 0x131c0e48937055e) (w 0x169c31483d682db 0x7244558d98830f 0x16820b6c16d12d2 0x15140b641c98366)) (q (w 0x2d4730819c855f 0x20d41c681b3176e 0x19e40fa86090662 0x28d46748b530d96) (w 0x23cc12d840307a6 0x3c42bf8d8d0172 0x5b400180e5110e 0x5b2157c2af1176))))) (q (q (q (q (w 0x1b941578141052a 0x1c2c777416d82da 0x1eac14ac99f133a 0x15ec00c42af8f4e) (w 0x61c3ec88290e0a 0x223c4488ca51752 0x162c0e744c78d46 0x26744fe8cd316ba)) (q (w 0x17a627f87a70f5e 0x15841a089dd0b35 0xe941db86c7072a 0x18f469986af081e) (w 0x17a469a82c30576 0x10b46a984c711d6 0x39b408f86a30d06 0x2e40d380ef1afe))) (q (q (w 0x5b4017889101d2 0x1b8400180f111da 0x15140018e7b17c2 0x33bc00143b78a96) (w 0xede0b683b706f2 0x10b61db8d4312e1 0xa146ac88130bbd 0x8a427f8633085a)) (q (w 0xbf44bc80251276 0x3c4443816d1476 0xf0a012c3b70006 0x221c296816d0a2a) (w 0xedc00188f301e2 0x306c2e288648787 0x2b1c132858d1132 0x25e407283d90802)))) (q (q (q (w 0x5b404788bb1276 0xc0788887035a 0x101205cc0b9076e 0x6640ce8aad02be) (w 0x35640aa81b90172 0x1a8c1e18971050a 0xdac45d893b09fe 0x5b451d82fd035a)) (q (w 0x23cc078888712d2 0x941db89810006 0x221a012c3b711e6 0x5b400180f1025e) (w 0x10f46d540b9876e 0x2e40d689ef00ee 0x3c4443816d01ca 0x941db800311e6))) (q (q (w 0xb0c15d877c804b 0xedc137816c80ef 0x961db8969004a 0xc47980f10bad) (w 0x9205cc025076e 0xc0b680b90072 0x19f41aa4003876e 0x9843dc40258cde)) (q (w 0x2dac1324039945e 0x18745d640b99552 0x10e2097c1d503b2 0x55600a8019001e) (w 0x1ee20b6c6750d8d 0x2edc6a7867d061a 0x34ec18e4261842a 0x35aa137c3010232)))))) (q (q (q (q (q (w 0x29aa180c6a30dc2 0xede2d386f50bfa 0x150447e86e11815 0x142441a43c38006) (w 0x744676826515a2 0x2a3c2d582830d46 0x22ec2d38abb088a 0x10164858003129e)) (q (w 0x1012216c53d12d1 0x1d470a43c38786 0x101610f8465026e 0x2f1a21ec98f0291) (w 0x11145478be70076 0x6841e685a70b0a 0xc29e894e898f 0x1a8c42589b88bbf))) (q (q (w 0x75c0ea83568bd3 0x103c6c4841083af 0x24c086818c8d8f 0x64427380c48d97) (w 0x2bc0ce419182c6 0x1c162d38a8e89cf 0x2bf214fc29f04c9 0x299239cc37f0df2)) (q (w 0x9fc13247b983da 0x24c0d981909027 0x1a243728c4a8323 0xfcc49546e58d46) (w 0x1c4e07f87129097 0x1b92447c8bb0dc9 0x15fc447853f1146 0x1614180453f8006)))) (q (q (q (w 0x33744b489451156 0x104a180c003023e 0x15fe1d6832104d2 0xc061e1853f0601) (w 0x1d9410580010ec5 0x69c2bf8b330eba 0x8a42da897912d2 0x1d3c3d787491472)) (q (w 0xd0c6db83dd07b6 0x1d1c4cf853f05fa 0x331c1e1811f0602 0x1d1c4cf8db707b2) (w 0xc4e483c30602 0xc061bf8afc8417 0x82c39c89d5129d 0x82e00189c70006))) (q (q (w 0x162c6c289350c85 0x207c19c88f90b1a 0xb1c209898d0be2 0x22bc3be86a31302) (w 0x36dc1ec83db07ba 0x267c41387af097a 0x1d1c3a6874f1472 0x25a40d38cdd0e92)) (q (w 0x253c46c89210bbe 0x47c2da800312f2 0x14fc370834e8a7f 0xd3e10583c30672) (w 0xf644f586891255 0x1abc3a3899f1b6e 0x131c0a4453f8806 0x47c001894f0a7e))))) (q (q (q (q (w 0x82e1a783c30416 0x82c37c86851095 0x82e00189c7069e 0x1d9456c434f910e) (w 0x27321e1cb330e22 0x82e105834f0006 0x2dda1a7c003139d 0x14fe3ec84c78b0a)) (q (w 0x124c00a80190865 0x10ca227c44f0896 0x293442745df888e 0x12415546e58cfe) (w 0x1d8e08e8d648ebb 0x161435285091579 0x207e0ee82348ecb 0x14fa425cac11a95))) (q (q (w 0x2864263453f8d46 0x131e35185850bd2 0x1d72447c4511729 0x14aa3aec5310b1a) (w 0xd4433f821f0bbe 0x38ac2c28a7f145a 0x6322efc3ff0d12 0x27470c8ac7031e)) (q (w 0x10d441a86d10c56 0x210467685d108ca 0x19fc33d850b0a12 0x1614344821519f6) (w 0x14aa0c7c8bb098e 0x177c73084470dca 0xe3c45d85850d46 0x82c4ea80e5031e)))) (q (q (q (w 0x2e643078264831f 0x20d4563898b088f 0x291c67686d10c56 0x19fc27e867b0a12) (w 0x14fc34486a319f6 0xbf408f80e51176 0x253c105818f1216 0x82e2a0818f8006)) (q (w 0x212a263c6291b39 0x1f642638ac7159a 0x82c37086a31146 0x38f20c7c18f0006) (w 0x63c479420b8b02 0x22442f48bde8a57 0x14fc2bb820a8a7f 0x1b8434484c70fb2))) (q (q (w 0xc0c788e50a56 0x131e0d78e968417 0x312105c20b069d 0x48c5eb434f8152) (w 0x5245ac8cd68a57 0x177e3fd81488a7f 0x17a6338867f06a5 0x3672307c11f162d)) (q (w 0x1bf40a746e58c46 0xd0c332833e8dfb 0x38842ea433f8736 0x7646bd88ac8ccb) (w 0xddc334833e8ff7 0x21061f98cf2867f 0x2a5c517865704c9 0x195e2fe86750d4e))))))) (q (q (q (q (q (q (w 0x17aa1f8c3f10db5 0x47c19f45eb8ee2 0xfc2425c201067f 0x11a42ec43f18c5e) (w 0x36da234c62d043a 0x19d468f45d9966e 0x26cc4e28a1f1aaa 0x124c21b462d8bfa)) (q (w 0x16602c819c9133 0x2c82456c62515e1 0x992457ccf319c6 0xb0c20542d985b2) (w 0x23ba464c413081e 0x1ac39249b980d6 0x271622f8bca8e4b 0xfe24eec0af15e5))) (q (q (w 0x339a1fcc4510a5e 0x3782192c681064a 0x11c58241218242 0x1144297866493d7) (w 0x1dd473c88c88ccb 0x3b4073871493db 0x1d4e272875293df 0xd6a50cc44508fd)) (q (w 0x19f43378025047e 0x74c0ec8a8e943f 0x19fc6e2831c9443 0x14245aa4a2f85f6) (w 0x28de1d28a0a946b 0x2ccc38881211901 0x2a8251dc3db0816 0x171a521c11d08ae)))) (q (q (q (w 0xcf652f8aa1067a 0x4fa523c2c91bf5 0x43c673405b80b6 0x29fe10c893c949b) (w 0x173454bc4c90955 0x19dc6be85330552 0x2a8634686d90db6 0x128c2ce855b0b11)) (q (w 0x1676066818d0306 0x26be1b689af1779 0x25e455ec53912ad 0x2a5654a851a9583) (w 0x492564c0f10291 0x17c4646412583f6 0x173c02f8220959f 0x19cc5cc4ad98ba2))) (q (q (w 0x19bc551466d8cda 0x2bce771864295e3 0x239a590c05f06b5 0x352a59bc8e50006) (w 0x147a5a9cc330006 0x1d44077814f0046 0x2d563fc89f51006 0x16ca51ac5791469)) (q (w 0x119c6a84b6b888a 0x7c0a444678c52 0x115c19f401f829a 0x7c38a4b778412) (w 0x1eac4cf870b160e 0x27ac0a64b878f4e 0x1d445838345003e 0x121462d88030ee2))))) (q (q (q (q (w 0xae4599877d0b1a 0x103c20883b10752 0x36824f5c11f0b16 0x7c0a68c5b008e) (w 0x27f458383450b1a 0x1eac3d7899f0e16 0x47c2c589eb0f4e 0x2e562058c6493d7)) (q (w 0x34fa5cec6a30d91 0x1af21dec6a7077a 0x159424246bd8766 0x114011842e9753) (w 0x5240a7851f0a36 0xae415d87ce975b 0x1df440c85fa8573 0x1f3e5b2818c8bf7))) (q (q (w 0x2ece34f869d1511 0x2b6a5e2c3af0819 0xcc2614bc78346 0x198c56785b28067) (w 0xebc190831b03b6 0x176617e85d8959f 0x2f5e0ea81d90ba9 0x2f86453868f08c2)) (q (w 0xeea249c5750925 0x1abc75c43bb85d2 0x2fd60ec81d304ba 0x302e435854b1175) (w 0x2faa249c57d0925 0x133467e4beb8d46 0x132e0ce868b0996 0x1a62613c0eb1bc9)))) (q (q (q (w 0x74c5a14c318dfe 0x9742d6861103b2 0x24f212ec1d903a6 0x2d0e0098017001a) (w 0x1fca5fac63317e9 0x2a3c45180030a72 0x74c009800d002e 0x2d0c45f81d983b2)) (q (w 0x15043e44bf597ea 0x5c00680031897 0x307a632cb430026 0x97260fc1a7058e) (w 0x13fc779425d83b2 0x31966328be098db 0x2d0a0ecc1d91685 0xe7c669425d84ba))) (q (q (w 0x2d0e09d8d18873f 0x320616581a30825 0x343a527c1a3149d 0x11c0a54c938de6) (w 0x33662b386b69943 0x2324674c3b10815 0x33e617e8d0c99df 0x1c4267dc5391279)) (q (w 0x2d9267ec0e901de 0x18cc5514d07815a 0x1082686c4330872 0x226e36d84251136) (w 0x24f2687c0950305 0x2d4c6864d1b8a82 0x12242488cfb1a36 0x31a2248cbf5091a)))))) (q (q (q (q (q (w 0x9dc5d74b538d0a 0x1aac01c8d50975f 0x33c430e86750d52 0x198429840398dde) (w 0x3436276847e99e3 0x12940fb803108fd 0x347e55185ab0506 0xc6418d80f303c1)) (q (w 0x1a699c3a705fe 0xce447c8abf1b6e 0x34ee00784909a6b 0x1c5c00c8d3d98c6) (w 0x1d41a7471789d2 0x13fc1cf899a9a7f 0x1ae44ed8a30873f 0x198c33485ca9a87))) (q (q (w 0x2b6a18fc787063e 0x269c73945cb8352 0xa3c1f047879472 0x2a16542823c95b7) (w 0x1fb26a7c56d0b35 0x354608f87ed8402 0x5325f2c1c317c9 0x2d6608f8ab516b2)) (q (w 0x30c634383691861 0x16aa6a9c1611b69 0xb545b24d658bfe 0x10ae163842a9ad7) (w 0xc36706830d04c9 0x20ea643cc8718d1 0xeac0924d858b4e 0x289e25d8a269b13)))) (q (q (q (w 0x19142f98b2509b9 0x20743e9861b0c82 0x12ec6f487bd0efe 0xa442988201045a) (w 0x1c69a85051b02 0x8b60358067023e 0x1e0408e8e930599 0xa3c53487270e22)) (q (w 0x632166c413081e 0xd021ccc1850732 0x269c56744dd9c06 0x169c1eb461b8f1a) (w 0xad615a8dd887af 0x13fc28c8b351c01 0x1a6c36c464593ea 0x1ec420883d90c8a))) (q (q (w 0x30bc07481a71006 0x27d427f851b19fa 0x269c60688ed11c2 0x2d6c59246458ad6) (w 0x239c3b186450b36 0xe3c34b86950a72 0x100c11488ed11c2 0x69c608856b0282)) (q (w 0x1462322c9a713ea 0x13fc28d80e91c02 0x23c234ac9f50ad6 0x174c59984110532) (w 0x1ff41d887b1104e 0x12742cd89a91006 0x2c14322869516b6 0x146467e80e9185e))))) (q (q (q (q (w 0x153427f87630a36 0x50447688e111ce 0x69c60885930a2a 0x15ac4d38c0d13ea) (w 0x19163038a2a8533 0x116e611845b001d 0x99234acb850dad 0x14e459b4727855a)) (q (w 0x1e064e388f50a2a 0x197432d82870e4d 0x12a40194727872e 0xce0f685ad0b5e) (w 0x23cc3dec6ed1779 0x2b5c13e8bde8fa7 0x169c3158b650846 0xfcc376868307ae))) (q (q (w 0x2e940b3481d8362 0x2d942114a2b8d06 0xdfc448881c970b 0x20f240ec8f30fa6) (w 0x1ada5d2c8491b52 0x2d9414586b91766 0x9f456b4bb3874a 0x1b645ef8675177b)) (q (w 0x2e945d984230546 0x1a0c44888e10c26 0x15ac0d883f3023e 0x80437689c70f02) (w 0x2074475884b08a6 0x21bc693837f1182 0x239c47987d30702 0x23cc37683f30db6)))) (q (q (q (w 0x5842568188903b 0x169413e82650c22 0x18ac5b2842315ae 0x176c4758a2b0b4e) (w 0x22441f981b1103a 0x230437687810d5e 0x18cc47987d306fe 0xc0c092420f841e)) (q (w 0x38f435488508fa7 0x207647984e309d6 0x38f4312864515dd 0x1aa462e89d70cb6) (w 0x207442888910d56 0x23cc376820f11e2 0x1642107c8f30a72 0x140440ec4d309ae))) (q (q (w 0x2ece269859093af 0x66a611c2c91b8d 0xb5c5b24d2782c6 0x2bec0d887e78fce) (w 0x20346b5889e95f7 0x227e2758c96901b 0x66a69ac43d0b35 0x16ca683c41d1a0e)) (q (w 0x350436f4d6b9a5e 0x47c1ff88dc9b17 0x27ae0d389ea9b1b 0x288a6c7c6011965) (w 0x27fc6404d998b1a 0xa475549ff914a 0x36863458c7c9b3b 0x368e28c8d9d0a35)))))))) (q (q (q (q (q (q (w 0x14ca373c6e71b41 0x12ca6d0c67f069a 0x30226d4c443013a 0x339a604c6230d16) (w 0x28626d6c50b01fe 0x368a6dac07b08be 0x3226d1c4ff0b16 0x2d9459340c98152)) (q (w 0x31ba593c2d5125e 0x1bc460a4dbb8d52 0x358c1568a98982b 0xa7a54cc6a30db2) (w 0x34fa14fc39704f2 0xf940ca4d6389da 0x38020cac1af125e 0x370628e851b0936))) (q (q (w 0x371634884651c15 0xd6c1cb8bb701c1 0x5c18385a70d22 0x143c285867704be) (w 0xd241984dc781ba 0x621a4c307072e 0x16b425486111922 0x2efc1e083270b5e)) (q (w 0x97c2d3869101c2 0x374287850b0cee 0xd246e34bbf8a22 0x1a021a4c0db177e) (w 0x169c183834915de 0x97c13180170d22 0xa1c07e83348693 0x86c13281f10b5a)))) (q (q (q (w 0xd2400b83070b4e 0xd6c3698680977f 0x174418380d701b6 0x36e34885a7177e) (w 0x7c42d682870669 0x99409883d4977f 0x5c1a480db177e 0x371206dc3070b4e)) (q (w 0xc3f943498b4e 0xd2606d83490f92 0xd22648cc65117d 0x10d21a4c5a71892) (w 0x75410f8dc79892 0x169c34885d10b9e 0x371460c41d581b6 0x122c3088aa30b5a))) (q (q (w 0x1a4457786810a26 0xd2406d83070b4e 0x10ca1a4c1d50c3a 0x2efc2d7803d1b8a) (w 0x36c18385a703e2 0x19241d0893c9ba7 0x374c1a44ddf8b56 0x20ec02e8dc68693)) (q (w 0x169c1a4821b07aa 0x22ea1a4c0db060e 0x22dc2d686490742 0x7541a481d317ea) (w 0x299421941d58b4e 0x10d40fa83498b5e 0x169c2e885cf043e 0x1a440ea8a2101b6))))) (q (q (q (q (w 0x1fc624887f087ab 0x16ba1a4c34903ea 0x1a040f88bbf0a46 0x1741ad86d3176e) (w 0x169c1a4821f1076 0x75451080db060e 0x377a10fc3d50d22 0x87c6e28c49088a)) (q (w 0x36c2d381d507aa 0x1a442358e0a83ab 0xf0430f8610843f 0x113419a85ad001e) (w 0x169c219803d1832 0x16bc0fa8cfa8783 0x374c1328a910782 0x17542e78bd70436))) (q (q (w 0x87c06d83070d22 0x75423085a703aa 0x7562868adc81b7 0x96210fca7d1461) (w 0x35a21e0c2bb0586 0x42c3f843d583e2 0xc43d452381fa 0xc466461f90f2)) (q (w 0x113c2d546819196 0x253c001895c8d23 0x1a4468b8d2c8da7 0x32ca227c5a7089e) (w 0x2e8c23284411d5e 0xe3a348c5a70d0a 0x20ee1ad8351060e 0x288a45bc4451b1d)))) (q (q (q (w 0x103c35c828f0932 0x22ee6688c0d0826 0x124253ec7631609 0xcdc0fa83310616) (w 0x3dc65083449523 0x1cfe39f8933160a 0xec4206826d0d69 0x1036520851c84db)) (q (w 0x13fc08f8ad50689 0x2b560b0819a9483 0x216256ecb270199 0x1fec12e485997ea) (w 0x4be097825c8ff7 0xfc2420c6f11081 0xeec12e43f18de6 0x2e8e3548e2e8777))) (q (q (w 0xef252cc37f14b1 0x76439943bd87ca 0x179e37d85e687cb 0x17ea0ecc1d90cad) (w 0xa7c39345e18bc2 0x195e12e8e808bf7 0x2c9a12ac1af04a9 0xb141d146fb8386)) (q (w 0x9be073826e8747 0x95e16082570571 0x23d215ccbf71175 0x1e1a160c88901e2) (w 0x10ec28b8e71161a 0x367228bc3af134e 0x1c9e28c851b17ee 0x2f4a0e4c5750391)))))) (q (q (q (q (q (w 0xec46424733976e 0x1cce34687329177 0x1c9a586cb350e4d 0x34f2593c9a713ea) (w 0x1ada59ac16302be 0x394a2a8c69d0aa2 0x53c0a68bbf8236 0x2fd622485ae97af)) (q (w 0xe561ca83930681 0x27ee34785a713f5 0x622650c0971ac5 0x8045134d17812a) (w 0xd0c669856f0ace 0x267c4ce851b0a56 0x13fc3a4874713ea 0x34f607882fd023e))) (q (q (w 0x1042513ca2719a5 0x33f46178da519d2 0x1d443d887631362 0x1ac077814a99d3) (w 0x262e563898a9ac7 0x1e624f0c2e713c1 0x1acc1ca82730be6 0x29e40ad42738d6e)) (q (w 0x1f843e686dd00fa 0x27cc02b8679061e 0xffc0ce802513e2 0x26141b781ad025a) (w 0x1e660d68178872b 0xbf41a08bb10635 0x2ec62a0895094f3 0x35a603681a318b1)))) (q (q (q (w 0x144a6c7c3631411 0x33d4551800b0916 0xd7c0f44d9d8cf6 0x58c2af41e9860e) (w 0x157e07381ce86bf 0x26126d2c36d0ba5 0xffc56c4dc78a8a 0x187434486db19c6)) (q (w 0x13fc669885295b3 0x47c4294dd3930a 0x1d8c5ae8a5a9bbf 0x162c2c681a719ba) (w 0x1d443fb8ddf10a6 0x11446e987e9133a 0x169c49f897d16a6 0x2614662861d1306))) (q (q (w 0x236c4918dc712d6 0xf645b94a5b921a 0x222408f81a7141e 0x17540fc80570a96) (w 0x1a442328e49190e 0x236c49182c714b6 0x260c2d381870d06 0x25ac4c28cc50c3a)) (q (w 0x190a52dc90d1b8e 0x146c5ae8aa50b2a 0x27d44138803097a 0x1d243a687511472) (w 0x1fe45ae44bd858e 0x23bc6e0848513ea 0x2b243b18c110232 0x69c2c5858d097a))))) (q (q (q (w 0x152c47a82c11112 0x21444918a5b01b6 0x236c27f893f12fa 0x331430e89830c26) (w 0x12f66e3896b130a 0x392430684411965 0x61c45f8aef0d52 0x25ac662862b097a)) (q (w 0x31d225ec9851b8e 0x2dbc036886709f2 0x248c0d38683117e 0x47c6e3896b116a) (w 0x26141d0890d0402 0x296c1ec86da94b7 0x296e4c2854b1112 0x2f7c36c86751959))) (q (w 0x2dce4c28683117e 0x1b423c8cb110cd 0x18040f88b6f0b66 0x18945b98bdf07b2) (w 0x69c08f820114b6 0x22d41d08923121a 0x1a0c6e3896b117e 0x296e4c2854b1112)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,25389877416323669033009156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1261025489527685125),(18,1022421581367271574),(22,128450877253388956818538501),(23,6235476935654773530676),(25,9298240001317346287749),(26,990895282853200005),(28,1085494518890176674),(31,1062973768954380456),(38,125730867955240634914242567),(44,896320790190014599),(45,7896026210499292225682),(56,19948751844240868136501252),(59,15089945617330784911409),(77,7231902889799566033029),(80,477901681466855204862901256324),(83,1216014784571498502),(91,113260906021007),(92,77380587498728999716487330),(97,9150409312211687325828),(100,7674638256168252833927),(104,3456759802610970310560007358970267057571020804),(105,56494056015493839418056447216622551044),(106,126033542186047456325828627),(108,6235476935654773530689),(109,15503646901),(111,100067639189659),(112,5071174397523272421231499501068471),(113,14429888659),(122,2545884882548090355718),(128,959366236768223379),(136,7859209291242790887558),(144,14647106643980540108804),(146,2150098843603716459575852614696964),(151,1892515),(169,136902083084312),(170,124809201172684),(179,1121527164602957921),(182,1153060608063275196),(186,9445602263833277620257),(188,120409275236502),(195,16711999695),(199,76473081297118850762317849),(200,8301732974134400450693),(201,136354543149262),(202,7121240438656440869006),(220,12550668438),(223,936832844864536709),(228,140752589643984),(229,1400648624526098452),(230,136901412257846),(231,262474421489161483201370275844),(232,15503646895),(234,9335160511064878801074),(235,1107986675685154966),(236,9445872514449899380905),(240,1315075283132653572),(242,136905304703000),(244,824258248953725061),(251,810742502202318980),(257,89464348038143194538647559),(261,1139537711398584407),(263,12953485364),(271,279794096136858633875023380488),(272,819750800968704134),(273,1035923583082487942),(274,1035927981128999046),(275,1035927981732978822),(278,1240298252897607265697068277161569427606763057904320868917114835173385),(280,84626615338611193600483348),(290,6936791021115222950025),(291,16174915748),(297,11363433067675876753413),(298,824253300681654417),(299,18611342099260499994968268333807779889),(300,3910993502292410744876),(302,1966243),(304,8523224525002107068578),(306,102266259734690),(309,940931148534558564588571697184),(310,114859759342613973703311405),(311,3209972179399069605907),(313,284378076547286409490466085451161140408574501391335446),(320,98967322140813),(322,3800421137435417001991),(324,8744603462786767601812),(326,15053475467550016503874),(329,1396146124410445839),(330,1042470337879146586326182313991),(332,567637515344859180490571600216141955670041),(333,125732343802867218601263118),(335,105016045478050),(341,3763487110841554223108),(343,97019507005258390101475335),(346,96717644530288697423503385),(348,517282369375186869726752533728843304239136),(352,9297969744653746610197),(358,1961803823414759016182111563419314597774636487886028029956),(361,1139511872942579848),(364,8892168410377017901201),(379,1080969475564830864),(380,130857387475110),(384,1153058409308233897),(390,609124836788429574634028155030),(393,837769598330101906),(399,37782326446705681499455508),(402,619044376919515667490628083877),(404,137455463948463),(406,1265541735216627734),(414,1022571721747150195295640870967),(415,31435871731111196889497625),(419,936857587298918535),(420,72543888064565304504762502),(423,7674566190327542120583),(424,855785096552431766),(428,2892073),(431,137454054760658),(443,257522661221316976361771155481),(458,138550747275388),(460,623988277804270929959900577932),(461,26297162157928486757777430),(462,851279296895164548),(463,26297272838395678129823769),(464,140754199961781),(465,2398355975300804952081),(475,9335174030110903140520),(476,123709890871443),(477,106115221495971),(478,1139516821147631763),(479,103915996954786),(480,34156065406625514898505777),(481,36997716954740925359774937684648262051865944965124),(482,869298644079460514),(485,960734560909759639418044620804),(488,1139543211305771170),(490,1017926228882399405),(491,16712057063),(495,163427430323348531806663131140),(497,869299743725289634),(498,1153060609002692777),(499,106115691282594),(500,1008906931979452512),(504,123708951240879),(506,1107991623554752675),(508,84632482101312065888321561),(514,127005875118215),(515,127007486165137),(516,8523413676736950698153),(517,14905446628856175190060),(518,25692699239116721896062996),(532,80273342496835),(533,89464680079549715785760804),(534,16644743264),(535,32039670540121858879045636),(536,16778715247),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,124804368744580),(542,1589788262325731348),(543,178125984538628),(547,5132068671379934140420398895186082),(551,571994192466255513928947007620),(556,1468229558850871302),(557,981902929958592674),(563,127008761372879),(564,9076838540037728886919),(566,1035945575865442438),(567,1121531559494516800),(569,129755728085129),(578,15053020595190753755202),(580,923326993851793540),(582,932334193106534532),(584,80273342496881),(585,123709890871459),(591,1837528577592639554),(597,1080995317645164718),(599,855785096552456327),(603,1135039058835308677),(606,9298199437030835544149),(607,1153057860022083756),(609,76171182140342292813521032),(611,9335043388883439091857),(613,968387732090126486),(622,767554863252613549362604507158),(627,932349587208978577),(631,1153054010859167904),(632,136900473200680),(649,981902380739747986),(651,126035128763687424691183637),(657,131953543258246),(660,124259109470357),(661,11437373169107428777991),(671,18135916674775919785852948),(680,208915598630972),(681,186923084324884),(686,100617461899397),(687,17614360255194815450199061698120425476),(696,74357461319984127709347987),(697,168797668150216573936684183442075429158916),(703,96725429056282854917668884),(711,1117010369560379489),(712,3911115114877123395650),(718,5111692163522885444530095497773192),(722,138554573168781),(734,1153058409308037273),(735,6789217063576334811268),(738,4169401060404111065105),(741,11806353092076122742801),(745,16712081592),(747,16644841496),(748,26296424243129542303227924),(751,18135842874288826065534996),(752,4575283464424686731308),(754,837764099563708551),(755,1139543209829433506),(756,950363987329343654),(757,15975740603193746694169),(758,1387177408666705956),(759,1396149973305188390),(764,1639371844329504829),(765,9445818447611515347106),(770,9445872508950931685538),(775,84628386433217748785111057),(776,1135039063399170220),(780,936862535100989575),(781,130881605440615332731854868),(783,1139528367697231896),(787,1153054009650970799),(790,9445872513350387859624),(792,1121500773102297238),(802,1153054009516753069),(811,1153053457546215574),(812,77380144857966262831538351),(818,767597181818255693534821015602),(821,37782842860965802996572199),(822,135802438254779),(832,1139528367697362984),(840,136904701485191),(842,42540367076657262849410783290076692624),(848,1842068461975978028),(861,137455464095937),(862,11363757328498919055401),(863,279808000370424893023302664236),(867,1000352269977598010409617891360),(869,8117526762517664243845),(871,1182071539537567012644603484763447148583002132),(873,139104865665236),(877,17181819070),(878,131401304367238),(882,139104932995279),(883,139102650900642),(891,16980582424),(893,8117436684477937098892),(894,18135842811238431282331656),(898,15503892644),(899,1751936540138848260),(900,1769950938648330244),(901,3449113),(902,2629913),(903,84929621543246900267909127),(904,1823994134176776196),(905,990909028627644563),(906,1842008532686258180),(907,1080987620258488526),(908,15385147558008749203476),(909,1445673074249875476),(910,124824616366432827151122451),(911,9187442420738211446838),(912,11843318661460032880688),(913,1751958533056086060),(914,10330415394599735599109),(915,7708157486396675288924312371314764),(916,1126030761008660642),(918,3318029),(920,3318031),(921,1153054008040325282),(922,3481873),(923,3547409),(924,1139547610426122409),(925,14499618272979467206722),(926,828761848916811924),(927,540419911934569628368545229349737048719364),(928,10805051408),(929,3350805),(930,869294794445602832),(933,9224453027221464154265),(935,3514649),(936,3547417),(937,932341890627543176),(939,3318043),(941,1265632997030903828),(942,6936836653536546730996887590084612),(944,3350821),(945,10330568516987066195975),(946,16980336853),(947,252559716987521837668862312452),(950,3547433),(951,3481897),(952,3547447),(953,122105677222655503525879852),(954,14942340130748496445506),(955,7674638263316085088398),(956,1878068121400131634),(957,15790975927630359339028),(958,1842030525603495980),(959,3252551),(960,136901278269492),(962,13023964316573926596628),(963,15385147558008749203492),(966,3547445),(967,1040449724711485590),(971,1873533183275270176),(972,120409275179158),(973,108202698242201285109932073),(976,846777347407683748),(977,3350847),(978,12544348973408069525524),(984,3547457),(985,3252585),(986,26297272838392927807021076),(987,3219781),(988,124259109511301),(990,16711688376),(991,2150158273491163044391430960373764),(993,80273342496875),(994,756685010740740136),(995,27808430166941764950343700),(996,954843394345042004),(997,864771401797632064),(998,1134987379439861884),(999,66498041305732462838710412),(1001,2150098842696874520912291057254404),(1003,10330424401798990340103),(1004,140754468790447),(1006,2810177),(1008,16779165879),(1011,77380144655275690216931488),(1013,1121498023382663192),(1014,11437445226701668032534),(1015,3911142138673910874178),(1016,131951194325124),(1017,963850593599782998),(1018,27381203021),(1021,16711442534),(1023,1135007721545826428),(1024,819735405523927094),(1026,1035908187637710950),(1027,136900472274968),(1029,3481959),(1030,77378373727311666691178641),(1031,932333093527847048),(1032,684627416702812184),(1033,851282595832701090),(1034,932340241360101512),(1035,4132561606656395673604),(1037,1008886589873487968),(1038,34156065550755548260606018),(1039,89462466222551896017911816),(1042,279807093712985176152765308945),(1043,3481969),(1044,810728206269186100),(1046,16980222097),(1047,106115154387079),(1048,37783101318059662709923844),(1049,12819202210),(1050,136354073264332),(1051,11843372695856515293204),(1052,1116993323170717828),(1053,5030646706240392600735480630411414),(1055,84631817856426059711586312),(1056,16174932161),(1058,2150150845246021637388257730961428),(1061,31435871731111196889522201),(1063,9335178522162437144738),(1064,16779256001),(1065,138555176222744),(1068,1335398),(1076,4612122914324513988628),(1082,548888),(1083,130857387352233),(1089,1531292598890307652),(1093,4612122914324849532948),(1095,1540347084392816662),(1097,1391642524783001622),(1099,123706870472837),(1100,65894242622850078675615876),(1101,77380513590160463412609184),(1102,19647258416744840498020384),(1103,140753663271088),(1104,1121500773102297223),(1106,12987016787981905371153),(1108,56830784619348350871457587738250985476),(1110,9335174030109359595665),(1111,1153054009650938018),(1113,7563957791725995524232),(1114,16711688373),(1115,132506655039661),(1116,136905372786872),(1117,11806479192864682352657),(1118,136905372786785),(1124,1000352269977598010409483690016),(1130,14295687315),(1137,841883854657747412419073966085),(1143,15089828501747556081668),(1148,1491011),(1149,27808430103891370167140360),(1155,619044376919488645341228990619),(1160,15384967400829514850324),(1166,119988322751631005075972102),(1171,4612100396326377136148),(1173,140754468913342),(1175,869296994543485073),(1176,1153058410314866869),(1177,14647012062339038109700),(1178,123314603042287727034376258),(1179,16980517045),(1180,99517480665250),(1182,136349240836228),(1184,9150440832460135645316),(1189,1711436585125765173),(1196,9076653868811761819798),(1202,11806479219254303899693),(1211,8892344059559383851170),(1213,7600914334117495226512),(1215,96718677692073663508422681),(1219,9224480046622218576019),(1220,945856537129287827),(1221,9335178530960543432866),(1222,1139548160517644349),(1223,2892057),(1224,103366442524819),(1225,103374594950219900188172295),(1226,1153056760711708834),(1227,779213455983067284),(1228,114860497212369227316109380),(1229,11363577188362450542617),(1230,3383639),(1231,3383607),(1232,2547993),(1233,18740379584583234373206036),(1234,25691961310803128658108438),(1235,3416445),(1236,37782916796576829731733536),(1237,16175087821),(1238,12282405017),(1239,1121523313090568342),(1240,10330568524683647590420),(1241,1153060609606951132),(1242,2810137),(1243,1396149973036736534),(1244,123615875086324775648419849),(1245,58337607600936672474448025),(1246,846776246486589580),(1247,591773122211789248687122382928),(1248,101715093749800),(1249,139104932954332),(1250,130855776428167),(1251,12080283700),(1252,12885590080),(1253,1253460),(1254,136899398893592),(1255,688152),(1256,2535563671855448907461402672087084),(1257,786456),(1258,16980287681),(1259,279806488991771436402753544258),(1260,136350247157824),(1261,3121473),(1262,932349586739216529),(1263,9445602261084029599904),(1264,869295894495002769),(1265,101715093651496),(1266,11806425167262682431505),(1267,3121461),(1268,140754267586753),(1269,20771337609743961784390301034488209425),(1270,3568273057008844520987282489614878585668354080),(1271,15089733919008555704326),(1272,101167352037526),(1273,101167352135830),(1274,3416405),(1275,29319845709414273399390228),(1276,139104396001476),(1277,15503909030),(1278,3514721),(1279,34155733486830477711187985),(1280,19647332235247982129446932),(1281,1878030185027371028),(1282,9150625492690382504068),(1283,3449173),(1284,9076626847213997441172),(1285,140754468831420),(1286,869299194305118384),(1287,19647332212727234408218646),(1288,1445689568937787430),(1289,855768601864618126),(1290,1112492474403037332),(1291,9482387620504831451221),(1292,117111948624008),(1293,1711436585126027349),(1294,11363577185613537116185),(1295,8375677594009993519254),(1296,1745059),(1297,262470492037476332793191841836),(1298,1085471975949099180),(1299,56826647007790112698964401251512688646),(1300,968383332164452484),(1301,9445854492903893090401),(1302,855785096552530070),(1303,11364185258433106583588),(1304,11806425149670160670752),(1305,106113610727566),(1306,1794261),(1307,140754468831293),(1308,3416373),(1309,28317776302992558027903688022702974432708674076676),(1310,1153060609002676412),(1311,135256105033890),(1312,26297272838396777641328665),(1313,124825649627337670323806215),(1314,25692699239112873404039188),(1315,89464680084040120937947153),(1316,1253462),(1317,2398355975300804935697),(1318,120960574963893),(1319,10330469437794794242065),(1320,16980336855),(1321,3514709),(1322,16980582584),(1323,1153058410314768553),(1324,9187564022331767816328),(1325,633901471332896285623549878313),(1326,137455665160382),(1327,3383655),(1328,950360688727212182),(1329,1139531666702352538),(1330,124259109470341),(1331,3023129),(1332,1819512527466643500),(1333,9445818463007026872488),(1334,137453719216275),(1335,123708011364494),(1336,968375085894385718),(1337,8892199939422498898056),(1338,828750302635278469),(1339,215421214167891416914290016281),(1340,51513832452707052363546631250911608852),(1341,1445688469291941908),(1342,8052809885368284702762095066890244),(1343,9150409315510222209156),(1344,6493974569610265034885),(1345,37783433354950489835978820),(1346,257506036793989633953746829320),(1347,1157562007659642944),(1348,309519165997544756919495245870),(1349,1337604827483865120),(1350,77682782190773638266167432),(1351,15168348324),(1352,6936804533561963102321),(1353,1445724208050700348),(1354,102770058275970783923052564),(1355,1080995317645107374),(1356,1153060609338343586),(1357,1116998822943662096),(1358,136904701657263),(1359,19647258394216945212899336),(1360,9445813947860111515798),(1361,1135039062660972740),(1362,37480722203628425615786028),(1363,8117414171976418877580),(1364,1139514621721690274),(1365,950360688592978068),(1366,75566940604988955676639382),(1367,37783433305410893599178784),(1368,1860016886029533206),(1369,9298240001319292731525),(1370,1387141674270367780),(1371,828762948898160788),(1372,16510730427),(1373,16980394189),(1374,16710983766),(1375,1396163717401862163),(1376,876630),(1377,139103389196452),(1378,1396149973036736550),(1379,139100905914530),(1380,10330559516384881221654),(1381,58337607600934473249865883),(1382,139104932700348),(1383,114859316940513427484745748),(1384,9224412492627606724791),(1385,136902083346496),(1386,104466155307150),(1387,1062973768954421416),(1388,1153054011261993128),(1389,1432179320012849201),(1390,544756488549360165234882478216),(1391,135255903920318),(1392,1157562005646213174),(1393,106115623993486),(1394,56494725384528361937416607972364173316),(1395,77378373745326614956474513),(1396,37783433354950489835978772),(1397,14020543417295574089788),(1398,1153054011731607725),(1399,138000387637410),(1400,1135042911891194052),(1401,11843318662559812943920),(1402,136901412159542),(1403,136900472635432),(1404,14020088513050473668653),(1405,1153054008711512226),(1406,140754200355000),(1407,3121493),(1408,68310359903299754909147156),(1409,1153027620231151800),(1410,1787965337157812228),(1411,1396149973036507155),(1412,6789122479188201341063),(1413,77380587633869977376202933),(1414,567654133250253927687893169769896221491278),(1415,139100570427539),(1416,104466155307158),(1417,15839076485),(1418,113811198836890),(1419,10330613552982870114321),(1420,1396198901773951014),(1421,4612100396326712680473),(1422,14020088513049064480837),(1423,277331515939624790701357154348),(1424,74356280566225577106915463),(1425,1531305793096949828),(1426,14610298741270619193410),(1427,1032479775090476386691347759180),(1428,1711498158918287452),(1429,101167352160429),(1430,1121496924677243028),(1431,1531277205727518788),(1432,475423382946137693177195593753),(1433,1783483730447679532),(1434,1080977173958058118),(1435,1139528367697461300),(1436,15200680126069894455316),(1437,4612172457770383466516),(1438,14610298737421724516418),(1439,101717107875892),(1440,124258572869796),(1441,118209782366374),(1442,1337599329254555670),(1443,4612194975767178092576),(1444,1711436584052219964),(1445,15385147558010427047996),(1446,279807698175895011507852148768),(1447,279807093712985204193264795680),(1448,141303955292272),(1449,75264155684695099590377606),(1450,13023815693936053395461),(1451,136904230830104),(1452,215419702752330945951726510088),(1453,14021056788617746849869),(1454,12987016787981436035104),(1455,828761849185280148),(1456,11363577184513824161817),(1457,1153058410314866857),(1458,106115557081250),(1459,1139548159443697837),(1460,1265547233580154912),(1461,15839436964),(1462,1117022462242267287),(1463,18740379517029239962648584),(1464,136904633532440),(1466,104464343285907),(1467,3837386685925652897799),(1468,136901480063126),(1469,13614165527149926465544),(1470,8892267488468502978696),(1471,19647258394216945212899348),(1472,136904701427878),(1473,8117414164280642797713),(1474,77378373754329416970027168),(1475,8296300305348318085153005750108166),(1476,108211478896886720403791879),(1477,140754199945385),(1478,13208422760010325221446),(1479,9445872511700851605666),(1480,633901169285962898889598427296),(1481,76171551124778208997146814),(1482,8194355942810861777645007886712854),(1483,136348636086288),(1484,1126004373065261234),(1485,846777897163235461),(1486,139104060407996),(1487,1035945576267300947),(1488,74961518311344329976971412),(1489,140752186777783),(1490,115154243070420634778779670),(1491,1022420481855627428),(1492,1010196854899879905402200621122),(1493,1022418282630906004),(1494,56497869158019043824780075127055523860),(1495,124257968726189),(1496,138555176222804),(1497,279806488991789451350884581442),(1498,936845490254913671),(1499,105015642783906),(1500,1153058960070008895),(1501,9076874545743393079471),(1502,1017912483711918248),(1503,123615801299356177391607829),(1504,137455463809135),(1505,1080943079768596521),(1506,11806479192865823432752),(1507,11806208974137992618001),(1508,8855301943827497287845),(1509,130855776862353),(1510,1116972981131706408),(1511,981897982156210240),(1512,1117019159009239081),(1513,9445840983751526809762),(1514,11438134382452713906198),(1515,1012719580079057849254460727304),(1516,1950163646374346784),(1517,936845490254913669),(1518,138004548583588),(1519,1153056756215414946),(1520,15503482966),(1521,1153027620096835744),(1522,7637821338010592051336),(1523,9335070422577039343748),(1524,6494033124651959435400),(1525,16980517052),(1526,12987070831176964505632),(1527,208924121587772),(1528,16644562998),(1529,3910998008641286946860),(1530,15167946885),(1531,208915598762076),(1532,1711436584052031547),(1533,137454927143102),(1534,1117007068609527953),(1535,136353871487108),(1536,10330613552982870097937),(1537,614076294861681134167680811156),(1538,140750441906352),(1539,1085473625686278304),(1540,139104395911375),(1541,1335320),(1542,1711436584052072507),(1543,132504104698032),(1544,10330559509787811454981),(1545,1396220891536703526),(1546,132506654875838),(1547,1085476375001964680),(1548,108312969494662),(1549,123314344747336099095494722),(1550,136349710696585),(1551,2292169806059659504054935750869000),(1552,7121262964898364047376),(1553,89464680084040121072164881),(1554,981897982156251301),(1555,14647097636781151133702),(1556,940911810001611834206425399388),(1557,1589788262325731336),(1558,16175128742),(1559,14905446628855839596585),(1560,136905372475575),(1561,981902380337037398),(1562,135255903985854),(1563,1108003720128938134),(1564,262469585601321000657746305049),(1565,19647332235236435579551764),(1566,136900472733736),(1567,139104865722574),(1568,15975263196342934249477),(1569,1108018012437708962),(1570,8818399452329718177942),(1571,136355616866513),(1572,15168086149),(1573,1121476580557750356),(1574,15503581353),(1575,132506252443793),(1576,6936846556754740262150859125178390),(1577,1265545583842869270),(1578,118209849516213),(1579,139104932954300),(1580,257506036793998641153001570312),(1581,12987070831176427241489),(1582,1085473625552068770),(1583,1139547611097522360),(1584,9297978721614351212598),(1585,1080983771162443888),(1586,16980435107),(1587,66498779337645340180627590),(1588,74357461319984127709347974),(1589,255035295425001063863829135382),(1590,309514329482587015869920100372),(1591,9445859000902171279566),(1592,119860593467557),(1593,14020088513050138386465),(1594,77380329338918898320556177),(1595,7674638264415596716172),(1596,1153058960071073967),(1597,6493974569610130817159),(1598,1153060609338122402),(1599,11437445232199360462895),(1600,11806425149670160539665),(1601,3456759802610970293228846808983953707041439748),(1602,11806208974138261053457),(1603,74357461319984127709347991),(1604,13208945174268498165798),(1605,1153058960205332534),(1606,14020088513050138124341),(1607,4868293345967529398097962876371080),(1608,15503483004),(1609,123709823779009),(1610,13154680941),(1611,1153054009718317232),(1612,131404995559591),(1613,7010550965915685666961),(1614,34156139369260889183625233),(1615,1085473625417842841),(1616,112710680453255),(1617,136901278040116),(1618,15503532165),(1619,7674638263316085088392),(1620,16577495204),(1621,846777897163530388),(1622,132506319233197),(1623,15839584420),(1624,9445818463005818855569),(1625,15839584452),(1626,15503040581),(1627,15385624957713340080188),(1628,6457112614906776092808),(1629,824251100920053800),(1630,959367887847833733),(1631,1121523314097315975),(1632,1139547611433148600),(1633,609136019573626447386241253544),(1634,136905171460193),(1635,16980582590),(1636,101167217918085),(1637,58337681405932864185581713),(1638,17614035724255409253484599085698826260),(1639,1445703314645237782),(1640,114859759342597481028755488),(1641,12617964804669589348377),(1642,1126036811544150194),(1643,1387141674270367764),(1644,14020088513048997437500),(1645,16980345025),(1646,10330613566177009647636),(1647,96718234970215894479134745),(1648,262462633466178955449605627943),(1649,17181843631),(1650,9187343341552852697256),(1651,120960574963860),(1652,4828281494279376103629624057510669823911395353),(1653,139104932511798),(1654,15503999183),(1655,8194885799283518799185743884771360),(1656,1540298698364862486),(1657,140753663287486),(1658,950367285595668612),(1659,111225344864159681416273961),(1660,37781330218940160975044630),(1661,118207298977924),(1662,14942245541958624911366),(1663,15975389310328519335968),(1664,139104731668655),(1665,136902083264576),(1666,15680241429891399680048),(1667,477902285929783022727573225617),(1668,8523224525001905701000),(1669,19647332235249081641074710),(1670,923346788416626824),(1671,6936754982421592703121),(1672,93091900179186579986096153),(1673,1108003719927611527),(1674,139104396001444),(1675,8117414164280642846865),(1676,100617260679318),(1677,117107787350148),(1678,138005421342951),(1679,623994323687828678106798162085),(1680,1540278906014343187),(1681,828759099801927813),(1682,633898146713357608616604434592),(1683,120409275236494),(1684,1153054010859290784),(1685,140754267586743),(1686,15503753380),(1687,1135039063399170237),(1688,7932955736241568268438),(1689,762659318920865376213167079464),(1690,29319845686869884097708052),(1691,16980517084),(1692,1134975279442591768),(1693,8043708269820587851889),(1694,5699666615675685070290609437483033),(1695,936836693155217543),(1696,8855513642148115513498),(1697,309519165960660268824102510624),(1698,11806479192865823432736),(1699,17614035724255408995221174854510362644),(1700,84628017489329076144701465),(1701,981901280825409620),(1702,1085467027878199441),(1703,12987070831176628936736),(1704,93695551441256352915464217),(1705,124807321977019),(1706,9335174030110164943016),(1707,127006882062505),(1708,15089819494550180372486),(1709,15385147560759206117436),(1710,981897982155882520),(1711,139103388999853),(1712,1022438075987951764),(1713,10330559509787341668357),(1714,132506319429828),(1715,6789122479188201341073),(1716,257511174986999934456344789009),(1717,9298239989223523852452),(1718,1121476580557750368),(1719,15385147558008279416877),(1720,131957436235919),(1721,120410953269398),(1722,68310360011387797246804053),(1723,455616342502237248585534062644),(1724,136905708019896),(1725,136905372786914),(1726,1130507972356915350),(1727,140754199961769),(1728,1396163716931960851),(1729,15385147574503101579341),(1730,127006882062502),(1731,16779108527),(1732,170158797070203461017491916287379673071620),(1733,75566940604988955676639386),(1734,7047466931922221080599),(1735,9187586534833151721620),(1736,1139547611097129129),(1737,136349710721158),(1738,262463237744553761983627837444),(1739,210469454010749894714980565017),(1740,2150175605558739445819580415852588),(1741,6247145584145743035067464222392326),(1742,623994323245169878979963158696),(1743,1139540463332327612),(1744,9076766467048917590183),(1745,841831266827361103904365985868),(1746,136905372393641),(1747,1022632168259496368033604354070),(1748,1062970472298815621),(1749,136349710737540),(1750,14765695123),(1751,9445800424966601416864),(1752,129755526832261),(1753,75262642858011976906588310),(1754,959381083732123783),(1755,11437373172956055117849),(1756,1108016365720846471),(1757,9445840983204455735502),(1758,1108012516356276359),(1759,11437445230550093045801),(1761,1126036812013772990),(1762,127008761110663),(1763,16913277052),(1764,32946660030213411013967876),(1765,13208422760010325221414),(1766,783720904035401878),(1767,104464813072519),(1768,3910998008641286930471),(1770,15089914069593136472110),(1771,4612122914324849532953),(1772,11806353092076257017881),(1773,17181917367),(1774,1135039063399112876),(1779,10330568516986596392967),(1780,807226369962101599172454383657),(1781,1657386792259280944),(1782,21460868448531279285133316),(1783,8296352310013454361379438493581316),(1784,8486358050205779361942),(1785,8486515684439812800662),(1786,569517103277352646072343863432),(1790,10330361342607443001351),(1791,1711436585125814331),(1792,342311506039324676),(1795,9076820505846399418518),(1796,869295345343078550),(1800,227056332455986),(1802,7305658333200229924999),(1804,855784546461073558),(1805,14610330271413866733609),(1806,119688268305299409180672066),(1807,139104395755684),(1809,1711436585126035507),(1810,7121289988698641997972),(1811,140753663434972),(1813,1107989974287311011),(1817,108202919607636518030991401),(1820,111225344855152482161532969),(1821,98530332310453589293457414),(1822,981897982156111924),(1823,1139548706112372898),(1827,981897982156128310),(1828,1135026966690889852),(1829,1035947774888738918),(1830,58488323989294119146948471849461481476),(1832,1085497815277756578),(1833,15089819494548301324294),(1836,132504305901737),(1837,140749837885593),(1838,981897982156013608),(1839,1013416031379857570),(1840,136351724003460),(1841,9445859000902237913250),(1844,140754468438189),(1845,6715299436706505596949),(1846,6715425574331791884309),(1847,7231862348606625349765),(1848,14020088505352482988085),(1849,114859316620739711664037924),(1852,14905446628856040955950),(1853,8264952076524132671509),(1861,103366375415977),(1862,9482761497897508184233),(1864,6494042131851214160008),(1868,1747420847360221188),(1869,7084198295981418356761),(1870,1153058960070795463),(1872,1153054009718079663),(1874,428359293447726618612752400430),(1877,3911115110478942609412),(1878,77380587633858429484122274),(1879,1067465824917815432),(1881,815235105438089240),(1886,111225344837137533896097839),(1888,770030744179842629739735072788),(1890,1040432680335081607),(1891,1012738318503120918144163717124),(1894,49570570839711810090344468),(1895,76171181955672715442585733),(1898,9076883578784056729766),(1900,15975272211238770384916),(1901,74961075454363176883257360),(1902,9298239989223523713188),(1908,139104932503721),(1911,6937351691901245574968838457573383),(1913,309514329408786528776199782420),(1914,1157562008867749952),(1915,104464343261326),(1916,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dce08f82011a8d 0x1ccc33a860114d5 0x261434188bf1a56 0x23d41608b73121a) (w 0x2d442a5888914b6 0x12f44b985db1306 0x236c4c2893f12fa 0x23bc62087de94d7)) (q (w 0x351e2a589849883 0x2dca25ec4bd12e5 0x12f46a388890582 0x23d446d893f12fa) (w 0x28ee63f8a3a91eb 0x26126e0cd471111 0x1d726e9c63316a2 0x358c66e814d01d2))) (q (q (w 0x1d760d3811f09fe 0x20ac2b485731db1 0x114c5bb8cf7169a 0x24fc2c584ff06ee) (w 0x69c62c806b12fa 0x12f4100811f058e 0x236c6e3896b14d6 0x33de2208d0c8ae7)) (q (w 0x343635481631b15 0x31456a809504c9 0x39245e584cd0c5e 0x362e45f81af1a1a) (w 0x15cc55186131869 0x33dc6c584d108f2 0xf64031806d10ce 0xb1c0d38a0f18b2)))) (q (q (q (w 0x260c34188b51246 0x114408f85b511ea 0x371c4b584ff06ee 0x236c4c28a6b0402) (w 0x374c52d4377897a 0x12f446d88f506ee 0xbca1bbc98510a6 0x108413c86951722)) (q (w 0x11ba179c3ed084a 0x261449183690d0e 0x1e0225ec377121a 0x26141bb890d0742) (w 0xe86319898516a2 0x15ce374861d1455 0x1b6234ac3ff0db5 0xd1c11148538d52))) (q (q (w 0x11042d58e071932 0x214c72484eb0bfe 0x33cc2b986950c4a 0xd1e34386e907fe) (w 0x1f1c22185610965 0x181c08a87ff04f6 0x69c1a384eb0c8a 0x22241608cf31c92)) (q (w 0xe541ff873310a6 0x25ac27f88bf16a2 0xddc48686871b8e 0xe8418a8633130a) (w 0x6bc540427b897a 0x3164031806d10ce 0x1ffc14e82a703f2 0x69c6618353022a))))) (q (q (q (q (w 0x236c69c83ff13e6 0x1e0418383630d0e 0x36c3c04347921a 0xd1c4c28377121a) (w 0x25ac4c2837714d6 0x9ec4c182c71b8e 0x39321a3c4bd11b6 0x27d4401851d0b1a)) (q (w 0x53c0ef87490ea2 0x69c2c584ff183e 0x16345ae87be86ef 0x27d43a887f91592) (w 0x163475543958fbe 0xe5428e851b0ad2 0x69c2c5837700d6 0x25f46a388890582))) (q (q (w 0x25ac53584ff127e 0xc5413d89831b8e 0x9ee46d84bd068e 0xf742b487af13d9) (w 0x26943e3874f0b1a 0x162c27f811f1362 0x190a160c0f1034e 0x2a942ee82bb0c2e)) (q (w 0x15fc3d98d331446 0x209c3d78b250ec2 0x15a42ca8c1b1472 0x1f1c3a4874d0e9e) (w 0x13fc49f897d1592 0x69c2c5827b0452 0x25ac2c68dc101e2 0xcc3e643479b8e)))) (q (q (q (w 0x4541aa8025061e 0x1a1c1ff84af068e 0x248c160890d06da 0x25f449f896b1306) (w 0x371c6e0827b130a 0x100c341846e8583 0x2614160834786fe 0xd1c49142c184f6)) (q (w 0x26144be82c101b2 0x13fc36742c184f6 0x24321a3c1a701e2 0x24fc4be83471b4a) (w 0x9ec4c28dc712d6 0xb021a3c2c11b82 0xd1c491837f0ba6 0x3b12160c98504f6))) (q (q (w 0x1cf449c852303c6 0xde47468afc868f 0x2a341df8ba686ef 0x944126829d117e) (w 0x26143c081eb06f2 0x1e021cac27b0582 0x9ec16089851716 0x1ec29185be8743)) (q (w 0xde41d08395010e 0x261413d82c10f02 0x9ec3c083790ba6 0x60a13dc9850582) (w 0x306060892f02ca 0x16aa160c57919cd 0x1d8a1cac4411d5e 0x394c47780670e1e)))))) (q (q (q (q (q (w 0x310477943a181de 0xa4414b83a10a36 0x1dd45118c2f1bb2 0x163427f81a7090a) (w 0x1a6c69543a18b16 0x1acc374868311ba 0x126447888f319d2 0x211c5f68b5d181a)) (q (w 0x1f7c4fa8a530ff2 0x11be0d388e111da 0x200c3fc87510531 0x11bc28c849717da) (w 0x2cdc13d84ff034e 0x368a14cc8e511ce 0x239c14c88ed0b1a 0x394c0a4446f91ca))) (q (q (w 0x16342c5852f090a 0x33443b18c0d0742 0x294c3d88751108e 0x9ec14c846f0fbe) (w 0x238447688e5166e 0x53a14cc8e7034e 0x353a237c1491372 0x16342c58485126a)) (q (w 0x14542b582988933 0x12f60d38bec8533 0x16fe30b81fd0b85 0x15144e3829911d1) (w 0x83c46f87810a5a 0x2dbc6f68a408b87 0x191471e4607823e 0x33cc5e9885305be)))) (q (q (q (w 0x1a5634188910dd2 0x1dc43a8899d1ddd 0x33f424c88030fee 0x23c45a3840b0efa) (w 0xf641ed83dd0d2a 0x15ac3e385c31182 0x1e0408f81a709fe 0x23b446e820f11be)) (q (w 0x11c61546cf91c2 0x2ccc3be8b050932 0xea41818d0a8e1f 0x37641558cce8ec3) (w 0x1c3c15d8207040a 0x163407480ef0c0e 0x15ac27f87c7168e 0x47c0d3876113d6))) (q (q (w 0x27f45c384988e1f 0x283c3d782050f7f 0x69c08f82bb1bb2 0x47c3df87ae840b) (w 0x7c387873e8f7f 0x200c3b88751157e 0x2594599877d0932 0x47c0d387610b86)) (q (w 0x83c46f88dd040a 0x170e47688e10f02 0x1e9c3d582950f7d 0x238447681a70b86) (w 0x47c10788df0f02 0x47c157429591ba 0x170e10c8264855f 0x238a387cbbb1985))))) (q (q (q (q (w 0x2ccc5348b0519fa 0xc14181833b04da 0x82410385b70ef2 0xb62136c9a713ea) (w 0x164c65142d985ca 0x16de67e8a688677 0x1cfe2b584ff0a31 0x32c23bcccb50d65)) (q (w 0xcc41447ff8c02 0x190c67e87729053 0xec44fa88270a36 0x2d744d487f90ffa) (w 0x69c2b584d70be6 0x12147298ef28ee7 0x162c0d384ff0ee6 0x135c5038da28ee7))) (q (q (w 0xea46068aaf1086 0x69c2b587730d3e 0x3bc07486068d3f 0xffc46e87c713d6) (w 0x1a7c478869507b2 0x114c2dd85b90a5e 0x13fc2b588e108ae 0x23b414c88c1005e)) (q (w 0x239c2a5886f034e 0xcec47489c70a72 0x16e63c0820f11be 0x1dc43a88bd504d9) (w 0x1fa43f18a410f62 0x36341ff853111ba 0x2384374869507b2 0xa64460802f0d06)))) (q (q (q (w 0x21bc27f85b911da 0x239c10788df0a96 0x23a43c089c70a72 0x2d746d1402f8676) (w 0x1f8c4ce89f50fee 0xc3c414426d8b1a 0xdb44f98025095e 0x14c446e81151b1a)) (q (w 0xbc478826d19a6 0x13fc2b586af0b72 0x21bc14c88c1034e 0x1e0410788df0a96) (w 0x239c4e3833b11d2 0xa52017c8ed0a72 0x271c19d88e90d9e 0x152c437853911ce))) (q (q (w 0x12bc0988d76852b 0xffc10a89af04c2 0xa64460889106da 0x152c437802f11d6) (w 0x23a43c08539138e 0x83e10788df0676 0x83c14a88bd11e1 0xbc475833b11d2)) (q (w 0x9f4239402f91e6 0x9840f382491a12 0x2e8a107c2151aae 0x2bbc56842618de6) (w 0x12b4551429584ca 0xcee09d8aa08533 0x11ce17684f91769 0xbca257c0871a45))))))) (q (q (q (q (q (q (w 0xbce3798e5f101a 0x36ea2dcc3dd0e45 0x584665448f891e 0x126c58e46958306) (w 0xf9c1e28caa8d3f 0x169c65643c587de 0x1c8e34488528d9f 0x14a65d38529066d)) (q (w 0x1bee5b286fb1d21 0x2d923b9c8330335 0xf9c56a43ef87de 0xba3c0c92f05c2) (w 0xc143e9482981b6 0x219e29c895a8fa7 0x21be4af827b12a1 0x2532448c8b5005d))) (q (q (w 0x47c53c48bf8a82 0x23044ef89089183 0x242246ec25d06fe 0x1dc412e88c1101a) (w 0x15ac28d87df0f1a 0x13fc4b3800304f6 0x20364a680f112b6 0x266c35e8ce10685)) (q (w 0x242417e811f1b6e 0x3004431880d06d2 0x1d443c688dd11ae 0x15ac28d87df0ee2) (w 0x3c4001827b09fe 0x14e42a0895b129a 0x259c44289750806 0x218e2b5851a901b)))) (q (q (q (w 0x152c2a286ed1019 0xa94409480d9122 0x17ec23e8a7314b2 0xeec2128427072e) (w 0xa9637f837f05d2 0x1bfc21283ef084d 0xeee0788868872f 0xe5e37f87e7072d)) (q (w 0x230444a868707e9 0x1e943ef87710f1a 0x229c078800304f6 0x150429c83971146) (w 0x2dcc42c43ef8dfe 0x23e4458888d112a 0x38446e843f581e2 0x47c6db83b30686))) (q (q (w 0x1dc427f82fd19ae 0x1e943ea87df0f1a 0x2d945f1442781e2 0x308427c865b0c4a) (w 0x109c4618c0110aa 0x1e943ef875107ea 0x19721fac0f10806 0xbb427c84231ca2)) (q (w 0xf9c6928dc28cb7 0x16cc2d786010cea 0x69403688fb0876 0x229c37f865b10ba) (w 0xe940ed82a5119a 0x15ac0788cd7143a 0xbb427c8c288cb7 0x300428d885d0cc2))))) (q (q (q (q (w 0x1e343a78a531092 0x233438f865b0f16 0x1bfc201856b07ea 0xfd60788369054a) (w 0xf3400188a70bcd 0x183a1e6c3f510de 0x80442d83431342 0x15cc211894705da)) (q (w 0x232c1f9811f0dfe 0x3a821fac2fd054a 0x2c5c42d8b6509f2 0x8041a187950e9e) (w 0x105c20a8573128e 0x23f417e811f07ea 0xf3445189431196 0xfbc1b482a50dfe))) (q (q (w 0x14e4448880d0a82 0xfbe30e83d6879b 0x359420b8d5318b9 0x21046ae8441113e) (w 0x21ac37f83f310a6 0x152c1e685d30d06 0x30c40e643cd901a 0x1c221fac80d079a)) (q (w 0x2f6c3ac881b019e 0x6ac17684f908e6 0x379c0a5806d10be 0x25ac69e8d631a92) (w 0x251408f80f10006 0x233c29c854112a6 0x23e41fa854512c6 0x274c20182a51862)))) (q (q (q (w 0x6c4448880d079a 0x230c21388ca8357 0x1d12152c8cf119a 0x1e943ef87511802) (w 0xf3620180f1084e 0x27121fac49d102d 0x24c37d44158c5e 0xd7401744738102)) (q (w 0x12760d5898086bb 0xd422b9c2e30c89 0x339a2f3c051009e 0x375c0e646458ac2) (w 0x55c438837f11ee 0x196e017854111fa 0x16ac37fc47118d1 0x7dc08982830022))) (q (q (w 0x1d162d386850076 0xf423885710225 0x1a1432d87451a5a 0x15c62a081570b4e) (w 0x11bc49a8ad91211 0x1d443fc859b0b16 0x1f7c4fa856b034e 0x34b421d851d039a)) (q (w 0x295c19588f71186 0x39427f857106ea 0x241447c85a70d0a 0x23f40ab88710d2e) (w 0x14e447f41578a82 0x6841cc415782ae 0x16943088d43095a 0xbc1d7803f0be2)))))) (q (q (q (q (q (w 0x16b414382888657 0xcac0d68287932e 0x241c2b5892701ca 0x243401783af11fa) (w 0xa2646188f71212 0x162c2c685f3164d 0x13fc5188d430f52 0x3a470043998ad6)) (q (w 0x14643b18c1116ba 0x27d438589fd0f4a 0x13fc3d487ab0f5e 0x59424845718ad6) (w 0x12b4348818b04ca 0x34b455185a503e2 0x1464072843b1966 0x31242b584ff0f4a))) (q (q (w 0x11ba0b2c3bf0b4e 0x23da32dc4991ca6 0x2d8c3f5802f1bae 0x24343428afd14ae) (w 0x2b823a2c1cd19d6 0xbc2a588711bae 0x1f9e6eb88708eb3 0x23f43a28e8d0eb1)) (q (w 0x1d160e68ceb121a 0x1d123accaf30825 0x100c67247458a82 0x12b40c247eb8e8a) (w 0x2b5c72381610b4a 0xfcc2118853125e 0x1f7c3a88c0110aa 0xf341dd87a5074a)))) (q (q (q (w 0x21c42a088fd1cda 0x23fc3f588f70702 0x230c44a85a70d0a 0xfbc0c3802f0e8a) (w 0x24340ab8697039a 0x1f9a0abc53919d6 0x14e42a088fd0512 0x2bf437686cd11ee)) (q (w 0x243434283ef02ae 0x169c0e6816719d6 0x2bd20abc02f0e8a 0x1fe432d41858ad6) (w 0x1f7c4fa80430ea2 0x10ec238851916a6 0xe82144c4ff11f2 0x12543488c6908a2))) (q (q (w 0x15c41d482891546 0x1a144848399168e 0x230c48288f90b4e 0x243447e853911fe) (w 0x21c40d3874519d6 0x169c6bd81cd0a96 0x55c45a88f70a82 0x734675890d030a)) (q (w 0x61629c886e82af 0xdb46bf864f0811 0x152c43c42898b4e 0xf3629c887a8743) (w 0x62204c5171695 0x261c3548187089e 0x113e06d85a70d0a 0x1446354851119a9))))) (q (q (q (q (w 0xa540fb80dd1b65 0x32cc696860d176e 0x74428880190882 0xc3c06d85a7030e) (w 0xfe308803e81bb 0x371406ec0dd0fe1 0x14461f7825d0b4e 0x22144c18dd71299)) (q (w 0x375c195886c8a2f 0xcae01784030ad6 0x36740f981d10529 0x329429c844917ea) (w 0xfbc12e85110a82 0x190a288c0db0b4e 0xb1c26d8a4f14ce 0x15c40d7885c8ae3))) (q (q (w 0x100c23a8c8f01e2 0x250c078857110ba 0xe9407045718c26 0x9943ac86a707ee) (w 0x175423f821b09a2 0x187c16381a70ae2 0xc42f885390d02 0x2fd4659828103e6)) (q (w 0x59c30986850892 0x169c288820b18ca 0x319406e80db005e 0x3862d38dc50a22) (w 0x1444070836d14a9 0x144406d820b10ce 0x3862a0854b02ae 0x14440708d91076d)))) (q (q (q (w 0x1e92070c15701b6 0x183414a416781e2 0x2f3c2208cb31b3a 0x52c3a0811502f2) (w 0x244c078825d0b4e 0x7440c380db005e 0xdb4107421b87fe 0x24c5e4859c876f)) (q (w 0x7442d38bf50076 0x1d041d28dc501ba 0xedc10d83bb00c6 0x1d443fc88a510ae) (w 0x15ac0b387df13ea 0x82c49185411226 0x169c06d802f0282 0x54c296891f04ba))) (q (q (w 0x3840ab83ef1a06 0xda43768afc81bb 0x3760ab80dd01c3 0x17c410dc6631919) (w 0x1e3442385ad0636 0x10343ef8a5303b6 0xebc07884ff0a3a 0xfde2a2896a876f)) (q (w 0x112c559844f0fe1 0x169c21d83b7128a 0x38448b80db005e 0x347c69640e187ee) (w 0x36c2d38cbf01c2 0x2c2a0851281c3 0xa0c0fb848b052a 0x169c6598d2d1546)))))))) (q (q (q (q (q (q (q (w 0x11c40e8825d01b6 0x14e42a2887d01c2 0x254a070c15701ba 0x14e407082958a8a) (w 0x254a070c54b01ba 0x82c14a43b78006 0x36c29c80e10a96 0x335206dc15701ba)) (q (w 0x38635680dd8ab2 0x83a06dc3ef01b5 0xdb443b828904ba 0x376206dc15701b6) (w 0x1c4c24841578e36 0x1bb4180420f8d96 0xc0616587588513 0xdbe1b7836910e5))) (q (q (w 0xc6a206c3b10ef9 0x1e34423821b8436 0x113e1d787df14a6 0xcc2179c1c705e5) (w 0x27f424c448b877e 0x252c03b45118e2a 0x1ea442484990826 0x1e2c51c878d13fa)) (q (w 0x1262289c3af034e 0x11bc24c45598e2a 0x122e072848a8ae3 0x193e2be8575001d) (w 0x196e2bd85871a95 0x9ec340cdd7084d 0x264c0a546a78006 0x267c4ce874f144e)))) (q (q (q (w 0x1e0c3c5856f0ace 0x47c078899b1636 0xc13d83af09fe 0x199418282aa8d5b) (w 0x379c6b18cd30976 0x1f7c3ea8751133a 0x23e42da8ec10a3a 0xaae08f84ff0672)) (q (w 0x1c4e0ed843b1a59 0x162c13986631151 0x1e9466980e90976 0x27d44d3899d1ac6) (w 0x1fe43fb87710ea2 0x13fc19c88f91006 0x9ce08f800304f6 0x1c6e00187a504f5))) (q (q (w 0x1d1673c840b19bd 0x14a23d2cc2f1bb1 0x16b4696844b1a5e 0x347436f444b8b4e) (w 0xd1c2d38a9c8a53 0x109c01783791172 0x1fec4e4800304f6 0xc6a213c0db0b6a)) (q (w 0x1e2c6db83430cd6 0x19ae17e811f0f2a 0x9a43be84990599 0x1e9c18c8bef0826) (w 0x28e44d3874f13fa 0x69c3c88795133e 0xb361d780ed01ce 0x1df4646849f0d6d))))) (q (q (q (q (w 0x269c4ce8bef19e2 0x1d243a382690b1a 0x12c0a68b59153e 0xb341a18767008e) (w 0xebc53b83dd07b6 0x69c08f833911f2 0x12e07680e705fa 0x9a6296854110dd)) (q (w 0x36c11484270096 0x50418a818f0b6a 0x1a1431485288097 0x125451a8e48859b) (w 0xb342c6858b0eea 0x23e44be886f0816 0xc540c7852d0672 0x267c6db83d90282))) (q (q (w 0x36c08f8cdd0e8e 0xb341d78cd6859b 0x1d3c51c87af0afe 0x47c0258cdd0e92) (w 0x12e21381a701b6 0xb361bc81eb0895 0x25344a4877d0931 0x103c1ee83db059a)) (q (w 0x1ebc0d3833911f2 0x1c6c3a888030e9e 0x47c66e874913ea 0x1a841a342cd81b6) (w 0xd1e4a689490932 0x12643be83dd0409 0x8160d3833911f2 0x1cf4198867d1539)))) (q (q (q (w 0xea41a38379021e 0xce447c82cd074a 0x22e40d385b50ff6 0x1d444018ee906f2) (w 0x33743a489f50e36 0x22fa166c0db023e 0xb341d88b7f0586 0x33743a489f50e36)) (q (w 0x22e40d380db023e 0x1ebc13542cd86f2 0xec43a4874f134e 0x27f41ed820484d7) (w 0x23e43d782af0f7e 0x1d821a3c1a70672 0x2afc038444b87b6 0x7c19c88f913d6))) (q (q (w 0x1dc43a8814d1326 0x8143fb899d1006 0x127e08f81a70896 0x127c1ee83c30815) (w 0x26740a6801f1326 0x200c3fb87710ea2 0x112c19c88f9040a 0x1cf21e1c11f034e)) (q (w 0xb340728379189a 0x3ba413442cd805e 0x109c025802f059a 0x22f4442404b8512) (w 0x1ba40f242698b7a 0x152c4e6426984d2 0x109e483819e859b 0x302c2a480391109)))))) (q (q (q (q (q (w 0x16f443e403996ae 0x4ac09384908a53 0x1b3448381ad0332 0xcc1eb8e8d0da2) (w 0x36c19c86850b4e 0x21f41c182cd0a2a 0xe431986af0a52 0x15244a940338a8a)) (q (w 0xcc1fb80030c3e 0x249a019c2cd0a2a 0xe62b583af0812 0x2f141ee858d1511) (w 0x1a7431d80390f52 0x1adc60686b901b2 0x15ac19c88f917ee 0x1c4c28c40d9875e))) (q (q (w 0x210c3c68a070632 0xebc13480d91092 0x13fc06d856b05fa 0x187c1bb40d9859a) (w 0x9a62a582cd0a2a 0x21cc13480d9005d 0x187c444887b0512 0xcc16685150a96)) (q (w 0x3662f88cae8067 0x2d5a019c5390065 0xedc4a242698a8a 0xd043e983448513) (w 0x1b6a1c1c33911f2 0xecc6c443b78c52 0xfde18c833911f2 0x1a1437c89310415)))) (q (q (q (w 0xf362a58873079a 0x18a46ae84951649 0x14ac61383f310a6 0xbf419c88f90f22) (w 0xbc29c887b198a 0x21b444086851262 0x150443c88730066 0x10264e9854b01b6)) (q (w 0x1acc0c5869b120d 0x2a8c2f885a5095a 0x14641d2843b1966 0x10244fa89a7196e) (w 0x15ac319833901ca 0x14e443d85a709fe 0x21cc0d586851262 0x150443c83cd1112))) (q (q (w 0x10262a580db13a6 0x6c42208daf0c21 0xc740ed8d2d0b5a 0x1c6c3ef878d07e6) (w 0x14e443d85a70812 0x24c443c802f05fa 0x18cc06d86850a82 0x152c43981ab079a)) (q (w 0x152c43986ed13a6 0x684143832a879b 0x15ac493839901ca 0x1a142a089cf120e) (w 0xebc2d3887b10da 0xc541c28afd0d9a 0x100c01980db0672 0x331431986af079a))))) (q (q (q (q (w 0xa4c14d432b93a6 0x134c51183dd03f6 0x190c50d8e2309ae 0x209c42380d91bfe) (w 0x294c13381f10ee2 0x24e43ef87db13ea 0x18cc44088f902ca 0x150443c856b0c26)) (q (w 0x36c19c8c0b0d5e 0xcc43683cd058e 0xbc4e98cc50c56 0x101a06cc87b0656) (w 0x2bb4419416588ba 0x3641f7888483f7 0x2d0469640d98a96 0x36629c80d88527))) (q (q (w 0x2b3418480e11ab9 0x357c5548ead04ca 0x1b8452a862b070a 0x169c66281870d46) (w 0x36c19c854b1112 0x100c60589d30066 0x2aea019c0d9079a 0x10040cd40d98b4e)) (q (w 0xefc687429b815a 0x3f40af829b1272 0x60c04a89388657 0x5469d43998536) (w 0x267451343cd98c6 0x350c28287a70ada 0xec42fa87151462 0xce447c82050932)))) (q (q (q (w 0x47c0d3858b0896 0x3602203c06700d6 0x3374003822d045e 0x1d443b6899d104e) (w 0x200c3fb87fd0ee2 0x1ac033806d080e 0x1e08f833911f2 0xec4116c8030409)) (q (w 0x1c0a6821f0ea2 0x2262003c1a70896 0xf0c46d422f801e 0xf0e46988cd11ae) (w 0xf32116cce90459 0xee62be83b90aea 0xa4a1e6c0190799 0x102c1d142938b4e))) (q (q (w 0x10c063871110be 0x99c13e80ef01d2 0x11c430882ab16a6 0x169421d847908f6) (w 0x1a142d68d2d0526 0x258c2d3833911f2 0x233c06d8033023e 0x15c5c044078a8a)) (q (w 0x34b4203847116a6 0xbc19c893903e2 0x151406d88ab0b4e 0xddc01744078c56) (w 0xddc20383d686ef 0xa246bd8545128a 0x169c2a2891712a6 0xa2644885410a72))))))) (q (q (q (q (q (q (w 0xf5e07283c515c5 0x22fa117c015045d 0x188471f440787de 0x331464886cf1616) (w 0x219c62f86f50b4e 0xa2401786af0006 0xfbc4334409880e 0x267c205838288bb)) (q (w 0x125c3a3826b0eea 0x200c28c875d0b36 0x25d467487df0fd2 0x3bc2c688bd11ae) (w 0x112c2c587c70096 0x23e42da811f09fe 0x69c06d856b0672 0x145420481850066))) (q (q (w 0x101e22e8289080e 0x6ac20383ef123d 0xe0c2fa8e22880f 0x11e41a743838682) (w 0x1a4403a80951546 0x312431584911272 0xa2401785a7198a 0xcac203863304ba)) (q (w 0x9cc45288570e82 0x9742da891b118a 0xbc45a86af0c66 0x101c06d80330ad6) (w 0x26743ae42738512 0x1026424883d0ea2 0xf0c2048bf70459 0x9cc0d3844b168e)))) (q (q (q (w 0xce447c85b50ad6 0xa2420386af0c66 0x36c019811f0a5a 0x232c4a48006845b) (w 0x101c2da822d1392 0x36c019811f0512 0xddc2a0802f116a 0x1abc1bb40078d5e)) (q (w 0x1f5c608842e845b 0x1eac4d3870b0e4e 0x1dd42058dd90f52 0x9ce0d3833911f2) (w 0x135c2f98d050ff9 0x2d742c8437796ba 0x1fe445a8915034e 0xbc19c88f913ea))) (q (q (w 0xa2406d8033080e 0xf0e0038539157a 0xb1c5a3837704e5 0xf5c28f4273834e) (w 0x321c55180570876 0x1fc423286911702 0x24541ba83c71322 0x312446683c304e6)) (q (w 0xbc19c86850a72 0x1abc203863304ba 0x184c2d380db0066 0x2af4144822d198a) (w 0x14e44664273800e 0x18ec21f8a8286ef 0x1cbc11a82390f6e 0xa5c14980a503b6))))) (q (q (q (q (w 0x1144264804d079a 0x19c0ff8c69068a 0x1a1402180010236 0x169c06d86330672) (w 0x1c1168377198a 0x1a74280854f0906 0x22943b5879104e6 0xa2420380330ff2)) (q (w 0x3a40778ae4809b 0xf7415a406790c6 0x2963ce8a69076a 0xc1408b85570e39) (w 0xce447c80a50e22 0xe44315826483ff 0x7fc035802c846b 0x2294052872d0122))) (q (q (w 0x29467e81db0906 0x16b421d81f1046a 0x1adc2f885f51966 0x1f6c52988471436) (w 0x1fe402680670faa 0xbc19c88f90f52 0xcc203863304ba 0xa2466285a701b6)) (q (w 0x1c1168377157a 0x9cc34e85010906 0x2cbc65a8a1a805b 0x9cc01689f5134e) (w 0x10c37f402d8512 0xf74508404d8672 0x49453480a5076a 0x19e3ce833911f2)))) (q (q (q (w 0x99415484711701 0x13467e80670722 0x147c334850301de 0x16b421d81f10a32) (w 0x1a142f885f51966 0x974017833911f2 0x169c06d80330c66 0x27d41bb8abd198a)) (q (w 0x101c003822d196e 0x2a9c248404d8512 0x10c0fa85a5095a 0x32cc55183d504ca) (w 0x10ec3158e011a5a 0x146407280e901de 0x134359866110c6 0x27d44d38cb7074a))) (q (q (w 0x18cc12e802f0066 0x33142d384070d5e 0x13601684810512 0x1fe425e88b51a05) (w 0xcc01684d3009a 0x1c1448407005e 0x150429c8942805b 0x1342b5802c809b)) (q (w 0x612003c289000e 0xb600385150dc2 0x9941e6830901c1 0x2aec0c3862b0172) (w 0xb42d38cc51abe 0xa240178515030a 0x1c203863304ba 0x1f643428b8e805b)))))) (q (q (q (q (q (w 0xbc3ec8aa918ae 0x1b84203863304ba 0x1e003802d1762 0xe12016c5410309) (w 0x36c19c8a5510a2 0x1c0198141062a 0x15ec1e640678d46 0xf646cb83a5159a)) (q (w 0xcc3428cc71532 0x1fec06d800705fa 0x69c31486e10b6a 0x63c48a8cc50066) (w 0xcc0a08007062a 0x19c39c85390c66 0x1c18a818f009a 0x219a033c0330282))) (q (q (w 0xc540c78067117a 0x19e00380330282 0x1c18a818f0529 0x19c29c80330282) (w 0x15ec2c383cc80cf 0x2961d38a008123 0x2e62bb85810799 0x1992070cdd71285)) (q (w 0xe7c4cd8783133e 0x126c513412585fa 0x154c4b18a450a36 0xbf434084ff0a56) (w 0x1e0c4ce899f01e2 0x61650e878b14a6 0x22940ed89e110b9 0xdfc3c687f9143a)))) (q (q (q (w 0x24543ef89f50356 0x15ac6eb80f110c6 0x36c4a98943119a 0x14e42a085450066) (w 0x7fe0038067005a 0x15144a2804b1195 0x285a025c0330a82 0x2ccc5b187b30bba)) (q (w 0xebc1d983ab122e 0x169c1a18291024a 0x258c4678ec1108a 0x47c02580f10d02) (w 0xce447c86850b6a 0x151401980db05fa 0x12e0038067005a 0x2b2c08980d70331))) (q (q (w 0xe940f380a107ce 0xdfc1dd8b010362 0x169c6528661122a 0x7fc2b58dd701e2) (w 0x2f844a98943119a 0x1c18a81410096 0x14e42a085450066 0x147a025c067005a)) (q (w 0x1e3452988490ef2 0x2c040ed831d0f16 0x3c42b580db05fa 0xcc2a089430b4e) (w 0x14e42a28953000e 0xfa050c067005a 0x70c14985ad1b5e 0x300450e885d03b6))))) (q (q (q (q (w 0x1f7c3a8878d07e6 0x1bb4050866110c6 0x169c48a81ab0c66 0x254c4a18dd701e2) (w 0x151401980db062a 0x19c01685390a82 0x2860258229000e 0x34b42d3843b0555)) (q (w 0x61434081db12c6 0x1c34285b501e2 0xb42a2803301b6 0x35e050804b00ce) (w 0x6844e481950195 0x183c0a48cdd10b6 0x15c1a187950e9e 0x2e046348c8703f2))) (q (q (w 0x1a1423c847108f6 0x8a400382fd0672 0xcc050811f0096 0x15144a288a301b6) (w 0x44e2a080d70b4e 0x11440a48cf118e5 0x31a44ce874f1092 0x243c1878b0f1a)) (q (w 0xa0c0ed81f7063a 0x44c6598d2d0be2 0xbf418a83390d0a 0x8a40038067005a) (w 0xcc050811f0096 0x169c2a2894501b6 0x3732016c54101ae 0x331445181af0c56)))) (q (q (q (w 0x150406b8545128a 0x1e341fb83428227 0x109a092c2fd0ee2 0x1b74315883315de) (w 0x2c004813f0226 0x50419c868503ee 0x228c1148539062a 0x169c2a28945198a)) (q (w 0xcc025854101ae 0x62a005c0db000e 0x44483831301ba 0x11c46128c690d52) (w 0x9fc65981870882 0xa04005825f0506 0x14e418a83390d0a 0x169c06d804b0452))) (q (q (w 0x1c01680e50a82 0x16945de80c68017 0x183c42d83ef007e 0x15c1a187950e9e) (w 0x11ec5c08c6903f2 0xa4c2d6847908e2 0x25142d3800b1a5a 0x8a4050811f01ae)) (q (w 0xc5419c86850096 0xcc06d800705fa 0x1e03385410a8a 0x2fb2005c1b1072d) (w 0x263c452402d887a 0x28c201fcc010067 0x31ba025c3af068e 0xde401740679d3a))))))))) (q (q (q (q (q (q (q (q (w 0x31e2b08b1a8143 0x16e206bc2010855 0xfec11140db87b6 0x1f14187835506ae) (w 0x9f46d840dd9976 0x6161e3802e8227 0xba0c3c6330355 0xa94017418b86ea)) (q (w 0x1454201836906ea 0xc46d88070a5a 0x2c0a0cac54515ee 0x22d401783bb074a) (w 0x236c40383f3032a 0x1bb42a288cf0006 0x2b9a0cac37715ee 0x4cc5ba41ff8dda))) (q (q (w 0xba116c1b107e6 0x27d45864235949a 0x303a139c4ff134e 0x8242db427f98ba) (w 0x2efc2424289840e 0xa5e2a882b88527 0x8143ba856d168d 0x1d443d7880319de)) (q (w 0xa961ed81a70e9e 0x18e431a8a4311a1 0x165446c86b3000e 0x1d1c4d3899d19e2) (w 0x13fc57b42ab8e92 0x231c46989351bde 0x37646ff83e0856b 0x171c30b86370c6a)))) (q (q (q (w 0x1f943d889a71016 0x24d43d187e90fc6 0xc1415a88d8860b 0x124023800516ee) (w 0x2362023c8c711a6 0x11c15ac8d1000e 0x15ac1368530808f 0x69c46980f709fe)) (q (w 0x1ad2002c11d000a 0x1ea44ce89a719e2 0x1207bc4130f4e 0xaac0a480f7075e) (w 0x4742c589350e86 0x18f446988c7034e 0x1602488d70c72 0x162c15580470299))) (q (q (w 0x47400081a708ae 0x115c15a4047856a 0x11c002814d0556 0x69c3198001023a) (w 0x11e087802e800b 0x1b5a024c8c5075e 0x2de207bc6250cb2 0x363a087c8c3022a)) (q (w 0x45408f88c30d0e 0xbfc1478d9884db 0x15fc2b2897f0826 0x28e438c87af0636) (w 0x69c1d787490e9e 0x19400284de851f 0x1d443fb814d097a 0x1cec3f4899d0fa2))))) (q (q (q (q (w 0x16345928b050a62 0x162c07780e9039e 0x69c598826d0f8e 0x234c46384f110da) (w 0x234424a8195118a 0x236c2b584ff000e 0x14e446685411196 0x5244d8810e800b)) (q (w 0x1f7c3a881a71662 0x15ac0ca88c50e36 0x414017410f919a 0xad61d789268557) (w 0x21b4082c105005e 0x15ac00280e5021e 0x236c29c85411196 0x412002c195118a))) (q (q (w 0x65446288db0ad6 0x41c465410581ca 0x18c40174105820a 0x43c51a88ca820f) (w 0x5bc0ce430581ca 0x29dc4614313833e 0x2cc18983d907fe 0x69c08680ff0f8a)) (q (w 0x23141828e5d008e 0x43c4658049119a 0x1c62182c19501ca 0xdd63a4828f0ada) (w 0x231446988c7008e 0x43c4658049119a 0xc12024c19501ca 0x3940248149022a)))) (q (q (q (w 0x1260ca88c5034e 0x21b4024852d06ed 0x12600288db020a 0x41626b85f31351) (w 0x53a182c30b005d 0x2bda147c1a7051e 0x201a185c8db0ad6 0xdde0ca88c5034e)) (q (w 0x33f43b8899d1325 0x102c40187f7029a 0x2d1c24f8205054a 0x2eec56f4205823e) (w 0xd8c183848b07f6 0x654446810f1662 0x181a152c68710da 0xf6413389eb0512))) (q (q (w 0x235c37486d91cc6 0x163434186a9040a 0x3a413688c30896 0x43c59882a501de) (w 0x13c443685411196 0x234c4638e5d0a9e 0x23440ca88c5111a 0x33ca152c8cd000e)) (q (w 0x188c37484e303f6 0xffc24f88c283f7 0x3721bcc8d307b2 0xd8c18388a11992) (w 0x112c10240dd800e 0x2d1c1bc80dd1186 0x162c46288d3118e 0x1a0c0ca8b3104da)))))) (q (q (q (q (q (w 0x3740fd88d681bb 0x12d4446886d021e 0xddc15284f1119a 0x1402485390616) (w 0x1ba4679400591b6 0x160028af68093 0xba06ec3ff10a5 0xf3c017410f86e6)) (q (w 0x7be0f7802e832b 0xba0f1c1e3005d 0xcbc01741fb86f6 0x9b6199802e840b) (w 0xba152c331005d 0xcd4017430b86c6 0xcc619b802e865f 0xba199c9bd005d))) (q (q (w 0x3f4017410b8216 0x3ee07d802e81fb 0xba084c109005d 0x914017433586e2) (w 0xcde1b0802e848b 0xba183c307005d 0xc2401743238646 0x7ae0f5802e8613)) (q (w 0xba0f8c1f1005d 0xc541c741f583ea 0xd8e18a838a86c3 0xe221b8c3150709) (w 0xc541c34373862a 0x7de18a81f686ef 0xba193c327005d 0x2824017437987a6)))) (q (q (q (w 0xe161df802e86f7 0x37a1c3cb2d005d 0x2e6c01740df862a 0xe2e4d6802e8713) (w 0xba1c7cb5f005d 0x2e9c01743919552 0xe9e5d5802e872f 0xba071c0e3005d)) (q (w 0x300c01743b587a2 0xf0e450802e877f 0xba1e3cc55005d 0x332401743cf9656) (w 0xf4e498802e87a3 0x35521eac937005d 0x40401743d7862a 0xf8618a8cf48203))) (q (q (w 0xba1f7cab7005d 0x319c01743f79a9a 0x446088802e880f 0xba204c7a1005d) (w 0x256401744278aba 0x10be18a8e7a8857 0xba21eca25005d 0x24e4017445d9d66)) (q (w 0x122e4c8802e8907 0xba24dce8b005d 0xb4c017449f942a 0x137e774802e85a7) (w 0xba278c31517cd 0x12fc0174529961e 0x1526624802e897f 0xba0c7c315031d))))) (q (q (q (q (w 0xc541054325864a 0x155e712802e8417 0xe722aec3151a3d 0xc54140439d862a) (w 0xc561a4802e8503 0xba1a4ccad005d 0x2a4401745238a46 0x15de65e802e8aeb)) (q (w 0xba2becaab005d 0xf1401741e983d2 0x1606367802e878b 0xba195c32b005d) (w 0x19a45b0402f8732 0xe6601180210a3a 0x251a2c3c4f30199 0x3022d2c94f000e))) (q (q (w 0xbb412e82d516ca 0x16de08d8dfc8183 0x12ca2dcc5a717e9 0x39ba2dec0970882) (w 0x198434f45c78206 0x146c28f85031c02 0x62c4cd871e8a07 0x160c1e645dd8806)) (q (w 0x35842d846078af2 0x229c3418c7c8c3f 0x15ac18f46218df2 0x15042a2894312a6) (w 0x50c0358c830726 0x8dc11c82bf056e 0x24a44ab81ab0bb6 0x1e243b7862112be)))) (q (q (q (w 0x267c1a18117158a 0x8040c582fd0f06 0x1c4aa837f119a 0x140a15fc4030e3e) (w 0x151402689530ad6 0x15ac28f41438286 0x1514026895301e2 0x139c61984951c02)) (q (w 0x8ec164885d0376 0x1dbc3c688490286 0x214c08a85db0f12 0x2b1434186ed07b2) (w 0x45c08d82bf03be 0xbf43c1899f0686 0x25541bf88cd0402 0x294c201871f000e))) (q (q (w 0x62c310895f0f16 0x3b464141438356 0x1d3c2db8502857f 0x1e443ca89f5134e) (w 0xb845778dc2863f 0x139c602828b0956 0xf6408a8bf30dda 0x2b141a1885d0362)) (q (w 0x254c2b5831f007e 0x28741d281df0a8a 0x15044a185dd01e2 0x255410088a712ae) (w 0xdfc46686bd000e 0xbf4310895f0286 0x18cc201871f0316 0x3b412941438356))))))) (q (q (q (q (q (q (w 0x94e0a187bc8317 0xc7e453800b12b5 0x2552255c1170e21 0x242a281c5a50006) (w 0x184c3ac45dd8402 0x18c641b8a308c43 0x120a270c4e10e2d 0x95231bc3851706)) (q (w 0x57c244463b9cc2 0x6740cc88350152 0xffc7308d0d09ce 0x3bda244c25d0d1a) (w 0xe9c2d7463d8366 0x134426d8eda8cb3 0x1a163458c368ccb 0xe121d4c3a90819))) (q (q (w 0x412017c02f0536 0x269c10d429b8ada 0x127448f421b9472 0x12760d984ee881b) (w 0x2fa213dc00304f5 0x97e12f88651536 0x13be51c89f51529 0x50e0a1838110f5)) (q (w 0x3a621c0c1eb0b65 0xca456340db81b6 0x1a8c36186c50122 0x24540a1831e8123) (w 0x1a4615b8ebc863f 0xf8421b84e31b69 0x1114510850b045e 0xb0602382c0886f)))) (q (q (q (w 0xc843c380e50c89 0x142c284822e8c8b 0x1a7e08f853e845f 0x1236246807b0c31) (w 0x214c350c6490dbd 0x144027835a8d6b 0x2d413246c388fe 0x1b1631184cf1572)) (q (w 0x16ca367c05d1641 0x398a37cc60103e2 0x19bc61a46a18d42 0x10de28484368dff) (w 0x160c2bc832902a9 0x1bfa0aac6750906 0x1b3c36147138c46 0x1b3e389846c8d87))) (q (q (w 0x2884389cbb70d85 0x19f42228ca90df2 0x28844194717951e 0x310a38fc4450df2) (w 0x111465486f91442 0x1cb602386588e4f 0xe3424686b50029 0x1c5c38f87270e5a)) (q (w 0x150c51080110012 0x16cc1238ca90a82 0x1c5e5478675088a 0x1b3c35a86c51069) (w 0x219235ac6751066 0x288435a46c597fa 0x1c1465486f90a6a 0x150438b85b3048e))))) (q (q (q (q (w 0x1b5235aca8f088a 0x19443258ca90cea 0x111454786b50b66 0x1ad65db86d68ca3) (w 0x138c623822f0581 0x3862160c54109d6 0x398446a848314fe 0x7d41838541176e)) (q (w 0x288422286f90ca2 0x133c22f82248d9f 0x33b405a86530562 0x16ac4d58835097e) (w 0x120c3128a351066 0x1be432881eb1442 0x8962a086cf088a 0x89433781551ac1))) (q (q (w 0x111437c8a21008e 0x804616897082ab 0xb040aa422583f2 0x25fc1ec86a082ab) (w 0x17c473888490f62 0xb0462189208583 0x2a3c2d986750c02 0x273c2228a211952)) (q (w 0x158429e89690a2a 0x5542a08585130a 0x160c42088348ca3 0x1b122bcc5410af2) (w 0x95c4858c5b11aa 0x21243c685ed156a 0x166c15984d10572 0x1fe42c6858b0826)))) (q (q (q (w 0xebc0d387870f52 0x19440ed85791392 0x18cc2b08585130a 0x25e449d8515139e) (w 0x15044ae853d12d2 0x95a2bcc1550a6a 0x1e3443285ed18b6 0xae446a884917fa)) (q (w 0x16342c584130b36 0x24ec3c387a90ff2 0x104a15cc3af12f2 0xebc0d3897f15b6) (w 0x13f40768ec68ca3 0x1c2c322832107f2 0x1ea43d5899d1472 0x257449d84450f4e))) (q (q (w 0x25a44e781a70a6a 0x5541d7853d0a82 0x17b21fcc5151392 0x194458f8dff13ce) (w 0x2ff443283f9190a 0x1cec242879f11aa 0xebc4bc893b0b1a 0xae42b685650672)) (q (w 0x14544e489cf034e 0x18cc29a895d02aa 0xae629e854112d2 0x339c6b089ab045d) (w 0x2ff21fcc579088a 0x142c5fe465181fe 0x2c92328c65119ce 0x1a44fe8b0518b6)))))) (q (q (q (q (q (w 0xc8437e878b00ca 0x138c43283f901ca 0xebc4bc893b09f2 0x273c4e481a704de) (w 0x257429e89690a2a 0xfe60aa85350a82 0x339c23f899d111d 0x2ad407280630f06)) (q (w 0x242c08f853f16b2 0x15e429a895d088a 0x15044b489cf034e 0x27240aa83af0a7a) (w 0x2baa271c3f90a2a 0xc6432286630cf6 0x5542228a39134e 0x104c15982b88633))) (q (q (w 0xfe427183190f52 0x27240d38155075e 0x15044b48515139e 0x34dc4c242b98a7a) (w 0x76c2bc85410572 0x107c0bf84248633 0x1bea0bfc3e306ca 0x18c21188650302)) (q (w 0x52c0d081a507b2 0x1e2c3a7869f0bb2 0x60608f80e50642 0x1d3c6db81750291) (w 0xe943c1878b133e 0x47c17e8181063a 0x339c072817f1216 0x273c510889f086e)))) (q (q (q (w 0x257429e89690a2a 0x15042bc81db0a6a 0x7b42228e5902aa 0xc64378831905d2) (w 0x6c40b1818882eb 0xd8c1f686c3188e 0xbf40e58dbe82ff 0x6061ec83eb1216)) (q (w 0x36b449e817f1419 0x19bc13b839d0502 0x60430085ab0cfa 0x3940fb88b712e2) (w 0x5d446c83e119ce 0xc6422285790a86 0x5d62a0815503b6 0x7cc67386711885))) (q (q (w 0x288418c81750076 0xd8c20f41758af2 0x189432686c316ca 0x5fe37886d70c96) (w 0x219427c82ed0ca1 0x25a428a89cf034a 0x6062bc853d0a82 0x43449e83e702fd)) (q (w 0x19d46548a2101fe 0x35842d986010cfa 0x15e42228175151e 0x5fe2a081550a86) (w 0xdd42c6846f0909 0xb041d785650ada 0x23640bf89c9034e 0x24ec28a89cf1442))))) (q (q (q (q (w 0x257429e896912f2 0x261465481550a6a 0x180433a85411c3e 0x2a3c6b080e50b66) (w 0x5fe2bc844502ea 0x1214010c02111dd 0xdd42c6828f0292 0xb041d785650ada)) (q (w 0x273c51089c90572 0x25a44bc893b0a2a 0x55429a895d0a7a 0x150470f89851952) (w 0x3942d986010cea 0x11140ba8a8f1ac2 0x36b406141898af2 0xf8c1b28353095e))) (q (q (w 0x19f465485411442 0x16cc3008579151e 0x5fc174844502ea 0x5240fc832c8187) (w 0x36b40868bcd0496 0x30c485811f05fa 0x14544e7818905d2 0x150429a895d02aa)) (q (w 0x5d45478d6101ca 0x5fc1148579088a 0x69c0c089208187 0x14f44e789690186) (w 0x10b2061c5150a82 0x150c4438921034e 0x58c1f3819a82ab 0x328403a83cd04be)))) (q (q (q (w 0x6840618a210152 0x10b40d2886502aa 0x83a0bac543110e 0x18620bfc7f108e6) (w 0x5fc03a817509ca 0x30c4c084451442 0x69443281550342 0x5d62a18887085a)) (q (w 0x1394057878117f9 0x30c51081750c0e 0x69443281550342 0x5d62a18887085a) (w 0x68451087810195 0x181c05784e502aa 0x219406181751b5a 0x150c443842d034a))) (q (q (w 0x6063bb877282ff 0x1394057817f0182 0x3fc0af8dad0c0e 0x10b40d2886502ea) (w 0x30c51081a102aa 0x6020aac543110e 0x181c23e815f015e 0x1fc407f8dad0182)) (q (w 0x30c510808100ea 0x13c1f983128183 0x3fc086893d0166 0x2cc0278a3281ff) (w 0x2a8c26686fe82eb 0x111449e815f0336 0x20fa0bfc4870186 0x1d4439b80bd0146)))))))) (q (q (q (q (q (w 0x17c430f40a3910e 0x20ac45286470ac2 0x25c42ed80a31006 0xc446c87050592) (w 0xfcc4ea817f010e 0x5d429e896909b6 0x221c0618981088a 0x219403181550a86)) (q (w 0x612051c0ff0182 0x24f40c6807b073a 0x2a3c2d580310962 0x11146738d61045e) (w 0x30c05186071b5a 0x2aec2ae8a8e817b 0x1ec02980c3088a 0x181c6d6810d127a))) (q (q (w 0x2f402380c30146 0x14c2788aa280a7 0x24f403d8047088a 0x181c6d680bd021a) (w 0x1772029c0c30146 0x1d343b7823b1a32 0x25c44b485db1802 0x14c33e85a70a7a)) (q (w 0x2f3402780510592 0x2f4072810d127a 0x219405186071b5a 0x221c06189810182) (w 0x3162029c0630a86 0xd5c485811f0402 0x2f345e183610bb6 0x1d4027807b00a2)))) (q (q (q (w 0x248403189810022 0x27cc4854011910e 0x87c0258361022a 0xebc4bc88870452) (w 0x27fc5cb404b9242 0x26141d78b470096 0x248403185610b0a 0x4449e404b910e)) (q (w 0x12c6d68d61021a 0x14d429e895d12d2 0x30c4c08543088a 0x25c433e866f02aa) (w 0x161455140118b4e 0x8a45e68dad0b06 0x16ac018828303ee 0x30c2228011151e))) (q (q (w 0xe0469782448023 0xefa025c0c3088a 0x402027c5a91a5e 0x76c542811502be) (w 0xb1c2ed804f0b66 0x169c4b8804b11b2 0xc142c185851546 0x30c4c084451b5a)) (q (w 0x18c0aa8543110e 0x28e00880471242 0x24f408f87131215 0x76c0f88031150a) (w 0x13c16385db0b66 0x169c025897111b2 0x16145518af10cfa 0x26042228a210b06))))) (q (q (w 0x5542a188870186 0x14d44ae892100c6 0x28c23e8011008e 0x25c42ed88248097) (w 0x17c45e685d510ca 0x19c403a805103b6 0xc5454785ab0a92 0x28c0258d6119ce)) (q (w 0x288429e847712d2 0x150c4438981088a 0x460618011008e 0x4600881b100a5) (w 0x120c19283290c0d 0x7c433c867d0cfe 0x614198849f054a 0x12e0618a21008e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,1135044006570106920),(3,2040039),(5,1121528811319918754),(7,119860593524869),(8,16644743305),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1261025489527685125),(16,123615875086322576625164297),(18,1022421581367271574),(22,309514329408777521576945041428),(23,5977465740494602641460),(25,10367579129515149041681),(26,990895282853200005),(28,15385147560759206092853),(31,34155733486817281222803473),(35,14295408692),(36,136905372590270),(37,117110941876276),(38,16710811732),(44,896320790190014599),(45,7896026210499292225682),(51,9445859000902171279559),(56,19948751844240868136501252),(59,15089945617330784911409),(72,9445872511701053440162),(77,7231902889799566033029),(80,136901614182452),(82,19647332230744382502076436),(83,1216014784571498502),(91,113260906021007),(92,1139542661952872654),(97,1974485),(99,8154023877266649817113),(100,7674638256168252833927),(104,3456759802610970310560007358970267057571020804),(105,56494056015493839418056447216622551044),(106,126033542186047456325828627),(107,89464680079549716725309476),(108,16980435149),(109,262462935697606831461552660484),(110,140753998930103),(111,100067571884085),(112,529902414494705247877689942041),(113,14429610036),(122,2545884882548090355718),(123,77380476935391137280688303),(125,84122639949876),(126,10000425012),(130,37783101264017566625923104),(131,1121500773102043188),(132,84122639835188),(133,10000310324),(135,106115288473652),(136,7859209280796557885492),(137,107764019208325),(144,14647106643980540108804),(146,71947000835518941093781409164471451652),(151,1892515),(161,1121513967912951894),(169,136902083084312),(170,16644743201),(171,240180014953544966570481205268),(178,15503843473),(179,102763306790158905553362969),(182,1153060608063275196),(188,120409275236502),(194,12953559092),(195,16712081601),(197,11363433067675876794373),(199,9335092916379678318617),(200,8301732974134400450693),(201,136354543149262),(202,12684992564),(213,16711688304),(220,12550668438),(223,936832844864536709),(228,140752589643984),(230,136901412257846),(231,262474421489161483201370275844),(232,15503646895),(234,9335160511064878801074),(235,1107986675685154966),(236,9445872514449899380905),(240,1315075283132653572),(241,95119098552372),(242,136905304703000),(244,824251650474549300),(245,11342749748),(247,95118829854772),(248,11611185204),(250,11074052148),(251,774711505958502453),(253,136901614051380),(255,75262753561001013900738705),(257,89464348038143194538647559),(258,846777896962129972),(261,1139537709519003701),(263,66498779238544705485586545),(269,126035128867268016761905172),(271,279794096136858633875023380488),(272,819750800968704134),(273,1035923583082487942),(274,1117025202430353447),(275,1035927981732978822),(278,14429986963),(279,117112150016204),(280,84626615338611193600483348),(282,120960574963764),(291,16174915748),(297,1121513967912140825),(298,824253300681654417),(299,18611342099260499994968268333807779889),(300,3910993502292410744876),(302,1966243),(303,74960522038530166714597392),(304,123709756547255),(306,102266259734690),(308,16710893592),(309,10367633169960086642720),(310,828760198978109492),(311,3209972179399069605907),(313,1032479776197290041062290268238),(317,8322211925),(319,1085473625686360226),(322,3800421137435417001991),(323,1017908634280214676),(324,17614360242809067532637432951517421589),(326,15053475467550016503874),(327,170158797699022537960076802108947137986568),(329,17614096571487847502513097820594167829),(330,136903559741526),(331,63144820480369490601386560679655735328),(332,9298240007367479238852),(333,4612194978516762591264),(335,105016045478050),(338,846777896961998900),(341,10268876852),(343,11843201538727830822919),(346,4612100396326712680468),(351,28317776302989068642130713966038496449290116964370),(358,16710795288),(361,1139511872137003060),(364,1085469776657268881),(377,74357793356871106209177762),(379,1080969475564830864),(380,130857387475110),(384,279807698323392388059113979921),(386,12013690932),(387,12282388532),(388,12550823988),(389,136901614297140),(390,609124836788429574634028155030),(393,104463672189070),(394,72543888064554858070458420),(399,1121513962476322880),(401,101716839407668),(403,103916265316404),(404,137455463948463),(405,729671110430433332),(406,1265541735216627734),(407,846774597487591476),(408,846777896022474804),(409,846764700742025268),(410,106115288604724),(411,101717107744820),(413,1153053460432142519),(414,1022571721747150195295640870967),(415,31435871731111196889497625),(419,53337808911876694850844180705544863769),(420,132506319167540),(423,7674566190327542120583),(424,855785096552431766),(428,2892073),(430,106115288719412),(431,137454054760658),(432,9150449853404493840437),(433,9150418326557834805301),(439,1121498024322269208),(440,7084382990302365024309),(441,9150449853405433364533),(442,382498151756744576894617449053242312040468),(443,9150449853405433495605),(444,16980090932),(445,9076626847211917049908),(448,129755526799412),(449,517280707840244136899670424706059063181316),(450,103915527094324),(451,1121496923536261172),(452,846777894210412596),(453,12282175540),(455,828760199582089268),(456,1139514621251829812),(458,124258572877960),(459,1022420481855488052),(460,841892317138354110433968857093),(461,26297162157928486757777430),(463,26297272838395678129823769),(464,136903425425432),(465,2398355975300804952081),(467,1022418281489924148),(468,15089999660526313381934),(474,1139543211305615412),(475,140752992198846),(476,131956496638158),(477,4612122914324513988633),(478,1139516821147631763),(479,614076294861622585172696399924),(480,34156065406625514898505777),(481,1121500773101920308),(482,7121303501146657292340),(483,118209849516084),(485,960734560909759639418044620804),(486,131956026753228),(487,101167352094772),(488,101167016222772),(489,1153058410314866740),(490,16980516916),(491,9335174030110164844597),(495,163427430323348531806663131140),(498,1153060609002692777),(499,106115691282594),(500,1008906931979452512),(503,828762947757178932),(504,123708951240879),(506,504463086280081412),(507,1085464827848171572),(514,127005875118215),(515,66498779337645338905329716),(516,846777346602336308),(517,14905446628856175190060),(518,16107044928),(522,113811198713991),(531,100615582687284),(532,80273342496835),(533,9076653868810956357684),(534,16644743264),(535,8264825944947502260245),(536,16778715247),(537,887298196832829572),(538,896305396087570564),(540,124804368744580),(542,1085471975814823988),(543,178125984538628),(547,5132068671379934140420398895186082),(549,4611978784842451255318),(551,12581242467601325924372),(556,1468229558850871302),(557,981902929958592674),(558,684629065969598488),(563,127008761372879),(564,9076838540037728886919),(566,1035945575865442438),(567,1012719580152844817852717539348),(577,95669055668276),(578,15053020595190753755202),(580,74962256289190919764320388),(581,103366442246196),(582,62871780454805679409086596),(583,1153056760645075163),(584,80273342496881),(585,123709890871459),(588,8276094665860639745236720230613024),(589,103366375317556),(590,140753663434957),(597,122406174453910658544091140),(603,1135039058835308677),(606,106390084249001693230407705),(607,1153057860022009908),(609,76171182140342292813521032),(611,9335043388883439091857),(613,968387732090126486),(622,767554863252613549362604507158),(623,139104932405300),(624,131956496613585),(627,932349587208978577),(631,15384998935372755279892),(641,1139537163924963430),(648,583945313115939300434293363241300890009604),(649,420609776993893792452482816803828606083097),(651,623994323171112632275012427829),(657,131951395651636),(660,139100570148916),(661,11437373169107428777991),(676,15167692852),(680,208915598630972),(681,186923084324884),(683,7121289979352054923316),(684,479138344104290253687573984152316280881156),(687,17614360255194815450199061698120425476),(696,3925312291963820732886496538083328540830539796),(697,1153054009516892333),(698,6936804515419081547828),(699,959367887646138420),(702,950360687451996212),(703,96725429056282854917668884),(704,132506654711860),(707,72845344589573133771571336),(711,1117010369560379489),(712,3911115114877123395650),(718,5111692163522885444530095497773192),(722,14227914836),(731,10330424401798520537095),(732,15503491205),(734,1062970472298815633),(735,108203030288100962167283753),(737,6863013048720970498183),(738,4169401060404111065105),(739,7231862351355404419205),(741,11806353092076122742801),(745,16712081592),(747,16644841496),(751,18135842874288826065534996),(752,4575283464424686731308),(754,837764099563708551),(755,855785096552194183),(756,950363987329343654),(757,15975740603193746694169),(758,1387177408666705956),(759,1396149973305188390),(764,1639371844329504829),(765,9445818447611515347106),(770,9445872508950931685538),(771,131956228137166),(775,84628386433217748785111057),(776,1135039063399170220),(781,130881605440615332731854868),(783,8707854111820072910996),(784,591769494917672928305574445088),(787,1153054009650970799),(790,9445872513350387859624),(792,2535581002713029497046704324870164),(795,66497340275413366030344244),(797,9150409313860619214980),(798,123707810013326),(807,123709890871429),(811,1153053457546215574),(812,882806693041438772),(813,1139532215988371540),(818,614071458125209349542170599505),(821,8681180827412480528035263201615892),(822,135802438254779),(832,37782510923167361879416857),(834,118211795796118),(840,111225344837137533896089641),(842,3914975527546003489704087989133452),(847,26296350433634148407255060),(851,3579060210200169848857),(854,262474119147017101854177140761),(858,77380476935389484456181922),(861,137455464095937),(862,11363757328498919055401),(863,279808000370424893023302664236),(867,1000352269977598010409617891360),(869,8117526762517664243845),(873,139104865665236),(877,17181819070),(878,131401304367238),(882,139104932995279),(883,139102650900642),(891,16980582424),(892,132504305901620),(893,544751954929962657785800917128),(894,18135842811238431282331656),(895,15973769406),(898,15503892644),(899,1751936540138848260),(900,1769950938648330244),(901,3449113),(902,2629913),(903,609138741132487128346504085672),(904,1823994134176776196),(906,1842008532686258180),(908,15385147558008749203476),(909,1531277205459083284),(910,124824616366432827151122451),(912,11843318661460032880688),(913,140752992297150),(914,10330415394599735599109),(916,1126030761008660642),(920,3318031),(921,1153054008040325282),(922,3481873),(927,12544348973408069525572),(928,10805051408),(930,549949476356242711411546253550623777980441),(933,9224453027221464154265),(935,3514649),(936,3547417),(937,932341890627543176),(939,3318043),(941,1265632997030903828),(945,10330568516987066195975),(946,16980336853),(950,3547433),(951,3481897),(952,3547447),(954,14942340130748496445506),(957,15790975927630359339028),(958,1842030525603495980),(959,3252551),(960,7121240438657111957646),(962,13023964316573926596628),(963,15385147558008749203492),(966,3547445),(967,1040449724711485590),(971,1873533183275270176),(972,120409275179158),(973,108202698242201285109932073),(978,8194885793540530675556662273974297),(984,3547457),(986,26297272838392927807021076),(988,124259109511301),(990,16711688376),(993,80273342496875),(995,27808430166941764950343700),(996,954843394345042004),(997,864771401797632064),(998,1134987379439861884),(999,66498041305732462838710412),(1003,10330424401798990340103),(1006,2810177),(1008,16779165879),(1011,450656118093146690296769593397),(1014,11437445226701668032534),(1015,3911142138673910874178),(1016,131951194325124),(1017,963850593599782998),(1018,27381203021),(1023,1153054009718055057),(1024,819735405523927094),(1026,1035908187637710950),(1029,3481959),(1031,932333093527847048),(1032,684627416702812184),(1034,932340241360101512),(1037,1008886589873487968),(1038,34156065550755548260606018),(1039,89462466222551896017911816),(1043,3481969),(1044,15503646772),(1046,16980222097),(1047,106115154387079),(1048,37783101318059662709923844),(1049,12819202210),(1050,136354073264332),(1052,1116993323170717828),(1053,5030646706240392600735480630411414),(1056,16174932161),(1061,31435871731111196889522201),(1063,9335178522162437144738),(1064,16779256001),(1065,140753998930110),(1073,12544348973407935283220),(1075,136905304703062),(1079,138552828133500),(1082,548888),(1089,1531292598890307652),(1093,4612122914324849532948),(1096,16711688244),(1097,1391642524783001622),(1099,123706870472837),(1101,77380513590160463412609184),(1102,19647258416744840498020384),(1103,140753663271088),(1106,12987016787981905371153),(1110,9335174030109359595665),(1111,1153054009650938018),(1113,7563957791725995524232),(1117,11806479192864682352657),(1124,1000352269977598010409483690016),(1130,14295687315),(1143,15089828501747556081668),(1148,1491011),(1149,27808430103891370167140360),(1160,15384967400829514850324),(1166,119988322751631005075972102),(1171,4612100396326377136148),(1173,140754468913342),(1175,869296994543485073),(1177,14647012062339038109700),(1178,123314603042287727034376258),(1182,136349240836228),(1184,9150440832460135645316),(1189,1711436585125765173),(1211,8892344059559383851170),(1213,7600914334117495226512),(1220,945856537129287827),(1221,9335178530960543432866),(1222,1139548160517644349),(1226,1153056760711708834),(1228,114860497212369227316109380),(1230,3383639),(1231,3383607),(1233,18740379584583234373206036),(1235,3416445),(1237,16175087821),(1241,1153060609606951132),(1242,2810137),(1243,1396149973036736534),(1245,58337607600936672474448025),(1247,591773122211789248687122382928),(1248,101715093749800),(1249,139104932954332),(1253,1253460),(1255,688152),(1256,2535563671855448907461402672087084),(1257,786456),(1258,16980287681),(1259,279806488991771436402753544258),(1260,136350247157824),(1261,3121473),(1262,932349586739216529),(1265,101715093651496),(1266,11806425167262682431505),(1268,140754267586753),(1269,20771337609743961784390301034488209425),(1270,3568273057008844520987282489614878585668354080),(1271,15089733919008555704326),(1272,101167352037526),(1273,101167352135830),(1274,3416405),(1275,29319845709414273399390228),(1276,139104396001476),(1277,15503909030),(1278,3514721),(1281,1878030185027371028),(1282,9150625492690382504068),(1283,3449173),(1285,140754468831420),(1287,19647332212727234408218646),(1289,855768601864618126),(1292,117111948624008),(1295,8375677594009993519254),(1296,1745059),(1297,262470492037476332793191841836),(1300,968383332164452484),(1302,855785096552530070),(1303,11364185258433106583588),(1304,11806425149670160670752),(1307,140754468831293),(1308,3416373),(1309,3456759802611396243640586916833859183545827332),(1310,1153060609002676412),(1311,135256105033890),(1312,26297272838396777641328665),(1315,89464680084040120937947153),(1316,1253462),(1317,2398355975300804935697),(1319,10330469437794794242065),(1320,16980336855),(1321,3514709),(1322,16980582584),(1326,137455665160382),(1327,3383655),(1328,950360688727212182),(1329,1139531666702352538),(1330,124259109470341),(1332,1819512527466643500),(1334,137453719216275),(1335,123708011364494),(1336,968375085894385718),(1338,828750302635278469),(1339,215421214167891416914290016281),(1341,1445688469291941908),(1342,8052809885368284702762095066890244),(1347,1157562007659642944),(1348,309519165997544756919495245870),(1349,1337604827483865120),(1351,15168348324),(1353,1445724208050700348),(1355,1080995317645107374),(1361,1135039062660972740),(1366,75566940604988955676639382),(1368,1860016886029533206),(1370,1387141674270367780),(1372,16510730427),(1374,16710983766),(1376,876630),(1377,139103389196452),(1379,139100905914530),(1380,10330559516384881221654),(1383,114859316940513427484745748),(1385,136902083346496),(1386,104466155307150),(1390,544756488549360165234882478216),(1391,135255903920318),(1394,56494725384528361937416607972364173316),(1396,37783433354950489835978772),(1398,1153054011731607725),(1399,138000387637410),(1400,1135042911891194052),(1404,14020088513050473668653),(1405,1153054008711512226),(1407,3121493),(1408,68310359903299754909147156),(1410,1787965337157812228),(1411,1396149973036507155),(1412,6789122479188201341063),(1416,104466155307158),(1417,15839076485),(1418,113811198836890),(1419,10330613552982870114321),(1420,1396198901773951014),(1421,4612100396326712680473),(1425,1531305793096949828),(1426,14610298741270619193410),(1428,1711498158918287452),(1433,1783483730447679532),(1434,1080977173958058118),(1436,15200680126069894455316),(1437,4612172457770383466516),(1438,14610298737421724516418),(1439,101717107875892),(1441,118209782366374),(1442,1337599329254555670),(1443,4612194975767178092576),(1444,1711436584052219964),(1445,15385147558010427047996),(1446,279807698175895011507852148768),(1447,279807093712985204193264795680),(1450,13023815693936053395461),(1453,14021056788617746849869),(1454,12987016787981436035104),(1457,1153058410314866857),(1458,106115557081250),(1459,1139548159443697837),(1460,1265547233580154912),(1461,15839436964),(1462,1117022462242267287),(1464,136904633532440),(1465,17614360247766570382570033666983141396),(1466,104464343285907),(1467,3837386685925652897799),(1469,13614165527149926465544),(1470,8892267488468502978696),(1471,19647258394216945212899348),(1474,77378373754329416970027168),(1476,108211478896886720403791879),(1478,13208422760010325221446),(1481,76171551124778208997146814),(1482,8194355942810861777645007886712854),(1483,136348636086288),(1484,1126004373065261234),(1486,139104060407996),(1487,1035945576267300947),(1488,74961518311344329976971412),(1490,115154243070420634778779670),(1492,1010196854899879905402200621122),(1494,56497869158019043824780075127055523860),(1495,124257968726189),(1497,279806488991789451350884581442),(1499,105015642783906),(1500,1153058960070008895),(1504,137455463809135),(1507,11806208974137992618001),(1509,130855776862353),(1512,1117019159009239081),(1513,9445840983751526809762),(1515,1012719580079057849254460727304),(1516,1950163646374346784),(1517,936845490254913669),(1518,138004548583588),(1519,1153056756215414946),(1522,7637821338010592051336),(1525,16980517052),(1526,12987070831176964505632),(1528,16644562998),(1529,3910998008641286946860),(1530,15167946885),(1531,208915598762076),(1532,1711436584052031547),(1533,137454927143102),(1534,1117007068609527953),(1535,136353871487108),(1536,10330613552982870097937),(1538,140750441906352),(1539,1085473625686278304),(1540,139104395911375),(1541,1335320),(1542,1711436584052072507),(1545,1396220891536703526),(1546,132506654875838),(1547,1085476375001964680),(1548,108312969494662),(1549,123314344747336099095494722),(1550,136349710696585),(1553,89464680084040121072164881),(1555,14647097636781151133702),(1559,14905446628855839596585),(1561,981902380337037398),(1564,262469585601321000657746305049),(1565,19647332235236435579551764),(1566,136900472733736),(1567,139104865722574),(1570,8818399452329718177942),(1573,1121476580557750356),(1575,132506252443793),(1576,6936846556754740262150859125178390),(1577,1265545583842869270),(1580,257506036793998641153001570312),(1581,12987070831176427241489),(1582,1085473625552068770),(1584,9297978721614351212598),(1589,255035295425001063863829135382),(1590,309514329482587015869920100372),(1591,9445859000902171279566),(1592,119860593467557),(1594,77380329338918898320556177),(1595,7674638264415596716172),(1596,1153058960071073967),(1597,6493974569610130817159),(1599,11437445232199360462895),(1600,11806425149670160539665),(1601,3456759802610970293228846808983953707041439748),(1604,13208945174268498165798),(1605,1153058960205332534),(1609,123709823779009),(1610,13154680941),(1611,1153054009718317232),(1613,7010550965915685666961),(1614,34156139369260889183625233),(1615,1085473625417842841),(1616,112710680453255),(1619,7674638263316085088392),(1628,6457112614906776092808),(1632,1139547611433148600),(1635,16980582590),(1637,58337681405932864185581713),(1638,17614035724255409253484599085698826260),(1640,114859759342597481028755488),(1641,12617964804669589348377),(1643,1387141674270367764),(1644,14020088513048997437500),(1645,16980345025),(1646,10330613566177009647636),(1649,17181843631),(1651,120960574963860),(1652,4828281494279376103629624057510669823911395353),(1653,139104932511798),(1654,15503999183),(1656,1540298698364862486),(1657,140753663287486),(1659,112713230590088),(1660,37781330218940160975044630),(1661,118207298977924),(1662,14942245541958624911366),(1663,15975389310328519335968),(1664,139104731668655),(1667,477902285929783022727573225617),(1670,9076879074634203906208),(1672,93091900179186579986096153),(1673,1108003719927611527),(1674,139104396001444),(1675,8117414164280642846865),(1676,100617260679318),(1677,117107787350148),(1680,1540278906014343187),(1683,120409275236494),(1684,1153054010859290784),(1687,1135039063399170237),(1688,7932955736241568268438),(1690,29319845686869884097708052),(1691,16980517084),(1695,936836693155217543),(1696,8855513642148115513498),(1697,309519165960660268824102510624),(1698,11806479192865823432736),(1704,93695551441256352915464217),(1708,15089819494550180372486),(1709,15385147560759206117436),(1710,981897982155882520),(1712,1022438075987951764),(1713,10330559509787341668357),(1715,6789122479188201341073),(1716,257511174986999934456344789009),(1717,9298239989223523852452),(1718,1121476580557750368),(1719,15385147558008279416877),(1720,131957436235919),(1721,120410953269398),(1722,68310360011387797246804053),(1724,136905708019896),(1726,1130507972356915350),(1727,140754199961769),(1728,1396163716931960851),(1729,15385147574503101579341),(1730,127006882062502),(1731,16779108527),(1737,136349710721158),(1738,262463237744553761983627837444),(1739,210469454010749894714980565017),(1741,6247145584145743035067464222392326),(1743,1139540463332327612),(1744,9076766467048917590183),(1747,1022632168259496368033604354070),(1748,1062970472298815621),(1749,136349710737540),(1750,14765695123),(1752,129755526832261),(1755,11437373172956055117849),(1756,1108016365720846471),(1758,1108012516356276359),(1759,11437445230550093045801),(1760,16912449560),(1762,127008761110663),(1764,32946660030213411013967876),(1765,13208422760010325221414),(1767,104464813072519),(1770,15089914069593136472110),(1771,4612122914324849532953),(1772,11806353092076257017881),(1773,17181917367),(1774,1135039063399112876),(1780,807226369962101599172454383657),(1781,1657386792259280944),(1783,8296352310013454361379438493581316),(1784,8486358050205779361942),(1785,8486515684439812800662),(1786,569517103277352646072343863432),(1792,342311506039324676),(1796,869295345343078550),(1800,227056332455986),(1802,7305658333200229924999),(1804,855784546461073558),(1805,14610330271413866733609),(1806,119688268305299409180672066),(1807,139104395755684),(1811,140753663434972),(1813,1107989974287311011),(1817,108202919607636518030991401),(1820,111225344855152482161532969),(1821,98530332310453589293457414),(1829,1035947774888738918),(1833,15089819494548301324294),(1837,140749837885593),(1840,136351724003460),(1844,140754468438189),(1845,6715299436706505596949),(1847,7231862348606625349765),(1848,14020088505352482988085),(1849,114859316620739711664037924),(1852,14905446628856040955950),(1869,7084198295981418356761),(1874,428359293447726618612752400430),(1877,3911115110478942609412),(1888,770030744179842629739735072788),(1894,49570570839711810090344468),(1895,76171181955672715442585733),(1898,9076883578784056729766),(1902,9298239989223523713188),(1913,309514329408786528776199782420),(1914,1157562008867749952),(1916,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2362027c53512b9 0x7ac3f483a519fe 0x14842be8cd3054a 0x55411a867f09fa) (w 0x12c49080c31302 0x150c443853512ba 0x242c530823480a7 0x114402e805f00a6)) (q (w 0x3584285831480a7 0x28840298111080e 0x2f42029c0c3088a 0x17c471c839108d2) (w 0x16ac2688aa3079a 0x1114510847f072a 0x28c43d688270022 0x2484061898102aa))) (q (q (w 0x24f446c83a50096 0x15f42bb82a503d6 0x19ec28585090a42 0x8d402986710cfe) (w 0x15dc73089f280a7 0x135c0e7405d860e 0x267c4fe8d810b36 0x28c43d387af0b16)) (q (w 0x2d1406b405f8402 0xcc415281db05f6 0x3164035805f074a 0xb1c2ed884b0402) (w 0x2e414c405f823e 0x25c42d38ced0b56 0x111402e890b00be 0x14c2b0815512f2)))) (q (q (q (w 0x30c4c0804b1242 0x150c443853d12d2 0x130a025c04f008e 0x23641c082d3095a) (w 0x30c22280530096 0x149c197404b8022 0x1762568d2f00a7 0x174029c6c100a5)) (q (w 0x7ac1c08a8f0cfa 0xcba02ec0c3088a 0x30c0298d2f008e 0x16143084053895a) (w 0x12b4061805303e2 0x19f41918a8e80a7 0x2194272860680bf 0x166c401876d148e))) (q (q (w 0x25c42ed856109a2 0x1fc2051c98112d2 0x242c303845f11aa 0x28c23f84511096) (w 0x25c429a85db12ba 0x16cc2d381db03ea 0x111402f80530b56 0x150c44380c31302)) (q (w 0x14f4025801102aa 0x20ea029c05d11b2 0x7d411b81f91cc2 0xf641d2832f03b6) (w 0xe3416384111462 0x23644b885db1242 0x1d3c3d7874d0ede 0xc0c48e8e1a80bb))))) (q (q (q (q (w 0xd0c6c082370472 0x2ddc08f820103b6 0xd740c2890b065e 0x1d344cf876f00ba) (w 0x221c4bc893b0e8e 0x17646c89710bb6 0x8bc36f862f0905 0xf9c0e1818d012e)) (q (w 0xcbc30781f110ca 0x19c41ae81851216 0x219202fc67f0cee 0x17c1c68b170c76) (w 0x14d44ae867100ba 0x150c44381550096 0x30c4c088d91442 0x19fc19781f503e2))) (q (q (w 0x28e029804719ce 0x2edc1ad8b990b85 0x7c449e80a3022a 0x142c33b832f03ea) (w 0x19fc02e805f071a 0x11c67388d90ce2 0x554029853512ba 0x28840618981110e)) (q (w 0x350a051c5430096 0x17c44138e390b2a 0x28c42d889850f5a 0x28c1d2832706f2) (w 0x176c02e805f1242 0x12c0aa8a2112e2 0x14d44ae8543110e 0x11146b080c31302)))) (q (q (q (w 0x11c673867f0ce2 0x8ba025c8d900a6 0x36e423f8395098a 0x1114510831508ca) (w 0x17628586710186 0x17402581eb151d 0x11140238ce71ac2 0x11e21680530022)) (q (w 0x1ae435b86351719 0x942618b6c8097 0x3502029c3ed06ca 0xfcc49e86ff02be) (w 0x12dc58280430362 0x39407680e7167a 0x14c485869f0b16 0x261408289791276))) (q (q (w 0x288a029c5a71302 0x47c22583dd0b16 0x1c0c5a38c8b14ee 0x2bc433a80531242) (w 0x25e449d84451546 0x221c08285930022 0x26044c280470a86 0x14e0aa842d0186)) (q (w 0x1eac592870b14f9 0x18c451880ed01ce 0x37bc6f4405d820a 0x166c3308cf10c72) (w 0x1dbc40186b90d6e 0x1d343a889a7133a 0x23bc3b187490e8e 0x1dfc07680e7160a)))))) (q (q (q (q (q (w 0x1dec3a7846e80bf 0xb243a988648147 0x6c4051805f0566 0x12d42c58b25090a) (w 0x25e402e8921020a 0x257402988d91276 0x181c2c184b50a6a 0x440aa8543110e)) (q (w 0x261421680c31302 0x27ba029c561008e 0x286202ec46f0ec6 0xfcc37f84c9098a) (w 0x30c00884451546 0xebc49086070b06 0x11c4c280c300a6 0x21943a0820e80a7))) (q (q (w 0x361c0d887ce80bf 0x28e2c988331726 0x28a05cc05d0931 0x1fc40868ce70cee) (w 0xe5425884651b5a 0x1c1455185ab0506 0x442228a210b4e 0x28e21680530186)) (q (w 0x2f602e89b51bdd 0x2f4060c58d0909 0x15940868ce709fa 0x5544bc893b0ada) (w 0x14c29a895d130a 0x28c4b88887085a 0x74023854311b2 0xecc3488d94817b)))) (q (q (q (w 0x1e1c41387630bda 0x1fe43fe87510f1a 0x176c24c89351006 0x1dbc10140ff84de) (w 0x40602e87150e9a 0x291c1d283af00bd 0x200c3fc876d0f0e 0x7405e81010932)) (q (w 0x176c4bc893b0012 0x25c4061898111b2 0x221c216826f0146 0x14d44ae89850a86) (w 0x17e0aa804700a6 0x14d44ae858b0859 0x17439280fe817b 0x2b7405f878081ff))) (q (q (w 0x1d042688dad17fa 0x291c2cd892110ca 0x1e1c3b78803075e 0x3fc3a4874d0ea2) (w 0x5544bc893b1442 0x14d44ae89850022 0x150c443842d00a6 0x260446c85db008e)) (q (w 0x2f405189710186 0xecc15b877c81ff 0x1dbc190823d0bda 0x1d34076806b1472) (w 0x9bc02e87150e92 0x36b43f880430182 0x17c05e80ff0ada 0x26140aa89791276))))) (q (q (q (q (w 0x14d44ae8887085a 0x176c023854300a6 0x25c4061898111b2 0xc5c118405f8146) (w 0x15b42f986b9169e 0x16342c58935090a 0x1fe43a889a700ba 0x1222035c5db1006)) (q (w 0x19ac3a0890b0d96 0x25e41d283af062e 0x157c38c40bd90ca 0x229426b80bd0096) (w 0x25e42c589710b36 0x187a025c9a71302 0x252c18d85f101ca 0x165434840bd85fe))) (q (q (w 0xeac05e40c18bb6 0x209c02580c10efa 0x1d3c51c89a714be 0x1743a487470e9a) (w 0x7740ef806b0932 0x23642ed805f03b6 0x5544bc893b088a 0x30c4c08985008e)) (q (w 0x25c42a18887085a 0x14c29a895d0146 0x5243a7866a8097 0x1fc4417890b023e) (w 0x2b3c4908dad021a 0x5544bc8a39134e 0x221c02389850186 0x12c29a895d0a86)))) (q (q (q (w 0x14c2228d6101ca 0x524010849880bb 0x1743a487f9029e 0x26140aa89791276) (w 0x14d44ae80c31302 0x3942a18887085a 0x11140ed8a8f1ac2 0x11b450c402180a6)) (q (w 0x30c2618487094a 0x2c4c730802480bb 0xfac1b2805d0b56 0x28c29a8011088a) (w 0x2edc50f405d8096 0x2dac58981e71cc2 0x12c2228a210b56 0x36b425b893c80bf))) (q (q (w 0xebc289832101ca 0x30c4c0805d1242 0x25e42a188871276 0x25744c2842d008e) (w 0x8402580530a6a 0x346202ec05f0be2 0x4dc4908513145e 0x17c402e882f0426)) (q (w 0x26044bc893b00be 0x221c216804b0186 0x25744c280210a86 0x12e02380530a6a) (w 0x1a7c3c580ed0a21 0x156202ec26f156a 0x7e3a789fd003e 0xd0c18e8291057d))))))) (q (q (q (q (q (q (w 0x7c3ca878b136e 0x9bc02e83ab0766 0x280a02ec11f05fa 0xd0c673879101ca) (w 0x174142820909fa 0x12c48582fd023e 0x24ec06189810042 0x11c4c2815512f2)) (q (w 0x25c42a18887085a 0x14c29a895d0146 0x139405d88648043 0x93c24684a10566) (w 0x236405383cd0b36 0x804398849509ae 0xd0c20589ed03f2 0xbf408f89a307ba))) (q (q (w 0x1114510890b06e6 0x7400889791276 0x16340c789710002 0x1d942c28dad0b16) (w 0x1d3439a8747133e 0x28e42bf87511006 0x1d3c3d781550e92 0x10b401089d51242)) (q (w 0x221c07680c31302 0x339a000c0470a86 0xc4c008cd190cfe 0xffc4278d710432) (w 0x30c5108e610fc2 0x16146d6893d0d46 0x47c66e404b8042 0x2484025890b0002)))) (q (q (q (w 0x84216818f13aa 0x150c44380ed003a 0x82000c04f008e 0x2754010404f8b0a) (w 0x3543ab815c80a7 0xf6c51d840b0a0a 0x162c4cf82fd1346 0x1d3c3d7857f0e8e)) (q (w 0x1760a487491472 0x35842f487b906c1 0x1f8408682a919ce 0x2884730884f07fe) (w 0x13c0238543088a 0x242c02fc0210d46 0x14c490805d00d7 0x840c78971022a))) (q (q (w 0x10b4000853512ba 0x221c4bc8155008e 0x1d12051c93b0a86 0x10c38888c9075a) (w 0x1e9c02f890b027e 0x248428580e70002 0x13c0728ce713aa 0x25e40aa842d0a6a)) (q (w 0x28c06189811276 0x840238543110e 0x219473c8300814f 0x131c17e8c7f0be2) (w 0x17c194890b1316 0x24d43888495079a 0x14c46f78457039e 0x29c4cf899d0b16))))) (q (q (q (q (w 0x19c407380011442 0x275449085090cee 0x13c0728ce709fa 0x25740c78971022a) (w 0x25e40aa842d0a6a 0x28c06189811276 0x840238543110e 0x267c6db806a80bf)) (q (w 0x184c36f83d913aa 0x150c443804700be 0x19c4010853512ba 0x28c0728ce70cee) (w 0x182c419406b809e 0x1ac3d3840f131a 0x17c30986df07b2 0x19c433b89d51242))) (q (q (w 0x13c05180e519ce 0x17e01081551442 0x2ff4035c4e50799 0x263415988650c12) (w 0x5542078dd913ca 0x24840618981085a 0x16146d68543110e 0x372432140a38042)) (q (w 0x136c1658065114a 0x2ab430981af10ca 0x39c67386710dbe 0x16340a4814d01ca) (w 0x10b400081551276 0x25740c780c31302 0x1fdc3a3805f0a6a 0x221c02389211042)))) (q (q (q (w 0x28c1ec85850a86 0x1e9c01087650d46 0x39e4640886480cb 0x213c556828b035e) (w 0x47c388890b0d1a 0xf64032811d0232 0x24ec51086a30146 0x30c4c0800112f2)) (q (w 0x17c29a895d031e 0x221c02389210f4e 0x843b285850a86 0x42032c02113aa) (w 0x12c427810d0552 0x13c02f8a210fc2 0x2574010818f0d46 0x150c44380470a6a))) (q (q (w 0x17dc31086de8023 0x121449a82c3075a 0x339c38a8c830ce2 0x39407383d90412) (w 0x26dc1a18c7f07b6 0x12e2c682fd00ba 0x1a8c02580111215 0x25e449d804f0b16)) (q (w 0x2604216800102aa 0x840c789710186 0x1944cf853512ba 0x221c02380531242) (w 0x8fc54740018a86 0x19fc68c835506c2 0x150c2228ce71ac2 0x5bc2c283ff0d1a)))))) (q (q (q (q (q (w 0xffc6b88aad033e 0x30c351868d0fc2 0x17c0108047031e 0x408f890b00a6) (w 0x150c443853512ba 0x463778cf28003 0xcba023c1ef065d 0x1bd4316404b83e2)) (q (w 0x14e2a088d8809f 0x1abc46c80051879 0x233429c88d8800b 0x14c465800504f6) (w 0x14e60c85ac800b 0x14ca02ec1f5065d 0x17e349850f026a 0x3aaa030c0b300c1))) (q (q (w 0x146428d849701de 0x147c24b8bac80cb 0x12e41d782968147 0x2f6591832e814f) (w 0x2b1a060c27304f5 0x13ac3018a3d01ee 0x3fe1be800481ab 0x40641a80071c95)) (q (w 0x34c2082c6090799 0x43609e821907f6 0x3362088c49b0009 0x46c38341358d3a) (w 0x318447e413d822e 0x4f43c683ca829b 0x166c0168803027b 0x556078833911f2)))) (q (q (q (w 0x5be4fa89a71331 0x2faa0bac6690f8d 0x16141eb417f874a 0x8a443d80f11286) (w 0x22b456341819492 0x1bf4036885d09f2 0x15144a981a7114e 0x2fac0bf8a4910f6)) (q (w 0x322432a41898302 0x11e440482330456 0x168c4a184ef11f6 0x16b42b0843b0a4a) (w 0x76c2fe804f0b66 0x25540bf81810312 0x254c0d386f5000e 0x292443d82290a8a))) (q (q (w 0x7ac002404f87aa 0x345463885aa82ff 0x1bd433a86a503b2 0x90c66041818bfa) (w 0x387c2d58c970cde 0x17f437a84a70946 0xf942bd8c328313 0x1bd40c089b30312)) (q (w 0x18cc18f804f000a 0x2924129887a809f 0x10441ec892a8303 0x14163882b0f62) (w 0x21ec0d3804f12b6 0x1b840c089151492 0x28c427787a88313 0x282c4e183a50ac2))))) (q (q (q (q (w 0x182c35a418f8dc2 0x63c2f886410c26 0x1b8402680f10312 0x69c52a830b0d46) (w 0x1c4aa85db114e 0x2454027895b058e 0x14524887b0302 0x1a62027c2950d0e)) (q (w 0x1b843418a4906e2 0x39a2027c181009e 0x331c20088330722 0x13e453804f0dc2) (w 0x20cc6cb860b146d 0x69c3708cc707b2 0x50c47f891505fa 0x137c6bf894312a6))) (q (q (w 0x229c2a085450d32 0x1a0c0278a4910f6 0x3c42ef404f8dc2 0x62612880048303) (w 0x42608481f50aad 0x63e07d83050549 0x9b20e5c67d0549 0x9ea07dc0fb060a)) (q (w 0x329c24141d98e7e 0x2c220eecb7d07ee 0x194c2d541df8256 0x1fc421989bb0842) (w 0x6dc0ef81f1078a 0x155c0e9810f0396 0x426084810f031e 0x422087c001129d)))) (q (q (q (w 0x2d8a084c2ab030a 0x29720c7c6830dda 0x120e5c6ed1136 0x114c4e8418f831e) (w 0x7ae126800483a7 0x3a101c10b065d 0x2f94066855b0946 0x106420d818d0306)) (q (w 0x8341c2420f8126 0x2cfc1838e2b06a6 0x24c0188cb88433 0xe1c1c788110906) (w 0x41c1a9845d0262 0x1a34183830b0786 0xe2c426888707fe 0xc660581a10352))) (q (q (w 0x1b6a0c8c0810321 0xc2c37581e90e1e 0x1a34183810b110e 0x4c409b881107fe) (w 0xd6a018c03110fa 0xffc018842b1be2 0xe2c34681a1060e 0x7a61838df28063)) (q (w 0xc1c0f48b3f13e5 0xffc083896883d3 0x7a601881a703d2 0xfa4183834b07a1) (w 0x120c1c280468457 0xd4c1858968808f 0xffc34683070456 0x120c0f184088457)))))))) (q (q (q (q (q (q (q (w 0x8647158353041a 0xffc3468307167e 0xfdc1858bfc83c7 0x13ec36d84930e1e) (w 0x1fc43778011189e 0xffc34683070036 0x214c007401b83c6 0x8663778011093a)) (q (w 0x3c32784e90b41 0x8bc3178046845f 0x11e085800d0db6 0xbda02ec10b00b9) (w 0x2d41588b150322 0x34366805d070a 0xe140f783be80bb 0x3402e83290906))) (q (q (w 0x343402384030216 0x11e0d081410432 0x110c020808110c9 0x193c04e818d064e) (w 0xc2c1a58047001e 0x343408581e3060e 0x4dc098801b0432 0x69c0f4822b0d1a)) (q (w 0xffc0d080310346 0x4dc098801b07a2 0x69c0f4822b060e 0x6e41480310346) (w 0xc642681a710bd 0x1060d181a910f9 0x196a023c43b1105 0x14c4fc405d8b0a)))) (q (q (q (w 0x1f3421c87f10bfa 0x27627a84e080a7 0xef20c6c0071de9 0x1a3406e41918622) (w 0xc6020803081bb 0x3282020c6731b41 0x4c44c441e3835e 0x59e0b3827a83d3)) (q (w 0x16fa0f7c07d0b8d 0x75c18642198bb6 0x8ae345899483af 0x1e02117c5db0d21) (w 0x5c19542318362 0x86e1d7821a8467 0xba11ac1bb0df5 0x6bc31b402f835e))) (q (q (w 0x24612e8090846f 0x55a11cc1bb1a0d 0x6bc34a4157834e 0x8fe0778398847b) (w 0x12121c2fd1729 0xb74002424585b6 0x93e16f8004849b 0x12128c2cf0009)) (q (w 0xba4002425385ce 0x9ce1b6800484df 0x12140c37f0009 0xcd4002429186ca) (w 0xa5e1758004852b 0x1214cc2d10009 0x22400242418482 0x23604680048113))))) (q (q (q (q (w 0x12047c08f0009 0x1fc00240838106 0x1ce039800480ff 0x1203dc07b0009) (w 0x2cfc00242b986d6 0x8361068004857f 0x12108c2110009 0x8540024217842e)) (q (w 0x79e0f38004842b 0x120f6c1ed0009 0x84c0024087810e 0x28605080048427) (w 0x12124c2490009 0x8a411040058496 0x88e11482228443 0xbba0fbc22903ed))) (q (q (w 0x8a41c6424b8452 0xb0e11482f08583 0xd8a167c22906c1 0x8a41b842d18452) (w 0x8a6114837685a7 0x16ba16dc3af06e9 0xa0c0fb42dd82fe 0x305a16fc5ab0b5e)) (q (w 0x152c49e42e7811a 0x4bc21a85ce85d3 0x4be21c87f10c3a 0xd4420e820d16c9) (w 0xa4409d83eb14e2 0xa44212420d8672 0x4ba177c26f05d7 0x12440d5412f8d12)))) (q (q (q (w 0x1f246eb8d6c85e3 0x14c17488111a36 0x1a1c139869885ef 0xbc417b87ca8603) (w 0xc2c2e942f1927a 0x73a17bc7f105e2 0x7646698bed092e 0x3bc3ef87e91006)) (q (w 0x112c7798ce901d2 0x69c08f858b09fe 0x20042e980a1039f 0x206c0d587cb05ee) (w 0x12443e184290a8a 0xba440887f100a6 0x312c003880505e2 0x33ec3f94053927a))) (q (q (w 0x132c4bd405380a6 0xbde09d8d1907fe 0x2f5a181c2970b0d 0x14ca186c3dd16d2) (w 0x16cc2d6866f08e2 0xc462d9844917fe 0xc564bc800712d9 0x39c218bc00716e1)) (q (w 0x9ec52443198ad6 0xc7e53d88c88637 0xc8e0f684491d9d 0x294c3c688471ce5) (w 0x18245ce43258fbe 0xca60548222864f 0xbaa195c29918ed 0x1ec02942eb87da)))))) (q (q (q (q (q (w 0x4841214335810e 0x1a742f98b3d0eea 0x4861d786b70d72 0x184c3338c1317f5) (w 0x267c52f8e330f36 0x7b453242438402 0xb1c63543438b4e 0x62411381ea86a7)) (q (w 0xd561098052844f 0xd5e4f989f1061e 0x57c0b085e500a5 0xfba1adc199033a) (w 0xc3c704436182fe 0xd8e25d8530861f 0x17ba094c129061d 0xaf615e8c2f0816))) (q (q (w 0x3612187c54b12d1 0x1cc63d4365842a 0xdb63458a3e86d7 0x3b521b8c3f31829) (w 0x6402943738422 0x1972007c00f002a 0x16ca00ac601049e 0x914132401982fe)) (q (w 0x1b6c21186ab0c56 0x11345ee424f8db2 0xf320f9c60d03e6 0x2e121bac3b70e46) (w 0x2b41944377838e 0x182c0f385ac8653 0x9f4141818886fb 0x1a341ff8aac8507)))) (q (q (q (w 0xcee1ff833a86ff 0x36a03bc0770909 0x5e40074027804e 0x19245fd40db8996) (w 0x1be433a822b1066 0x170200cc2dd0032 0x2ac1e642dd88aa 0x2ae06480cb012e)) (q (w 0x3a064c12b0db9 0x1bbc008838190a6 0x340098052870f 0xa44179400d802e) (w 0x8d403f8cfa8027 0x8e40be817b06d6 0x5e0e18253083a 0x302452880d5001d))) (q (q (w 0x35634586a30dc6 0x213c5ce862f0209 0x1f84528817302e2 0x1f846b8819f0d46) (w 0x1c0c19d410586fe 0x29d407c835482fb 0xffc096815b06a2 0x3e60d6808f0572)) (q (w 0x6d43cc84e7001d 0xbce2248e6e8473 0x344a1aac3d910a5 0xcc433f852308c6) (w 0x2054419436b840a 0x6bc12e86d918de 0x10ec33e80bc871b 0x1ae205ec5b30b5a))))) (q (q (q (q (w 0x387409a8b3d0be6 0x269c5a48862871f 0x33ea1c8c56b13ea 0xe661298bdb0156) (w 0x1aa12ec25d0dcd 0xb72035c39909da 0x20c432f8e010c2a 0x4d435c86b70be6)) (q (w 0xb764d3856b1ab6 0x21f21ccccf701b5 0x7b42dc430f861e 0x1b243688446873b) (w 0x175417c867d02da 0x5b656386a30d12 0x4ba17cc7e71201 0x3321dec07b010e))) (q (q (w 0xefe0d78095049a 0x16e4097c217025d 0x10ec0b743c393f6 0xdcc241416f8be2) (w 0xdce34485a70b02 0x85c03981391c29 0xa64158421788d6 0x18ac1088401015a)) (q (w 0xff462287288423 0x2a5c020429984b6 0xa641a88a2d17f6 0x33ec23b805e8083) (w 0x2da02fc08100ea 0x132c0ce8d7d0652 0xac61ff813b06fe 0x6746e782a70445)))) (q (q (q (w 0xdfe3a5812d1afa 0xf163f88a291a25 0x2b921e5c081041d 0x100c0be43d781d2) (w 0xf1600683c482fb 0x15d2025c1950095 0x20417943e18a46 0x6141f042f383ea)) (q (w 0x14c182804a87c7 0x18ac23284830a46 0x152434485d10baa 0x7bc17443e58b4e) (w 0xe1411b8333094e 0x78c06680c50542 0x22c0d682ab012e 0xbe0b1802e83df))) (q (q (w 0xc62174c247001d 0xfd2199cd6f07ea 0xe446ad86b90052 0xe1a014c56b134e) (w 0xbf435e4387893a 0xfbe1d58bf88723 0x1c4467e811719b9 0xbc208bc33911f2)) (q (w 0x2a40af80cd00fa 0x66404f84f305b2 0x8e40dc819d04aa 0xe1a03ec1af025a) (w 0x33634686ef07fe 0x1ce039807f0fe1 0xb6604381ed0311 0x75a175c6f105d5))))))) (q (q (q (q (q (q (w 0x75e12282510276 0x1072178cd9f1a29 0x16ca07fc1c101fe 0xae4443438783da) (w 0xbfc05242b984e6 0x118410a816c814b 0x95455680db04b6 0x4ec3518693035e)) (q (w 0x221a06dc00d07fe 0xfd629c816d8a76 0x1e3408b857f0815 0x1b1a1fcc7b10ea2) (w 0xfee3d88751022e 0x24c04a883306b5 0x27d411f43fd801a 0xc343d489331472))) (q (q (w 0x1dc51186c702ae 0x158c60d8775167a 0xeb407880a50ad2 0x55e17e81a71b2e) (w 0x8fe3ba8dd5063d 0x2444190802b1d55 0x2924443402b9472 0x37540158796861b)) (q (w 0xae2b485631836 0x20d206ac00d01a9 0x365c25a83a5064e 0xc6c528888702ae) (w 0x24ec4bc86af0ac2 0x55e17e80d51302 0x1782190cc5319b9 0x209c05d864304ea)))) (q (q (q (w 0x279426087ad0e6a 0x1f8443286130596 0xac05284d301b6 0x55c48583f501e2) (w 0x25e42b486af0ac2 0x1a8c06a89811276 0x158c11f8c1a8057 0x2272052c2fd0ad2)) (q (w 0x16cc16583a503b6 0x18242208865173a 0x12d441a8981105a 0x294444380f1014a) (w 0x1abc2b082fd0636 0x2964c0893b12f2 0x3409d86a30209 0x118410a878e8177))) (q (q (w 0x294485813b0176 0xae06a802b07b2 0x29601583dd02ad 0x1a8c05dc00d109d) (w 0xac14580a51216 0x69c0b6402b8ac2 0x43c015c5390056 0xac296804c814b)) (q (w 0x844a7402b814a 0x36e4c2856b014b 0xc7a015c5390056 0x3c417e81810956) (w 0x41617e81810236 0x2920abc2730ba5 0x6062b585390d5e 0x35cc0ea834d01bd))))) (q (q (q (q (w 0x119c007850d14c6 0x1a3c2d380d913f6 0x1d4456440d988c2 0x25c206fc82b022a) (w 0x15840c0898501b2 0x7560af805281b3 0x2b1c5bf81150531 0x85600686a3074a)) (q (w 0x184c02080df0c81 0x2e743948bb70be2 0x3c40d3821516ce 0x242a020c00d0d46) (w 0x37ac41080410486 0x176c35185910976 0x15842968981058e 0x6044c2893b12f2))) (q (q (w 0x100c0158141059e 0x44a785690ac6 0x261406a80d90b6a 0xae29c816d0302) (w 0x106527870d178d 0x25a206cc1ed17e9 0x14e401580df8a6e 0x5b622483868057)) (q (w 0x6064b9856b128d 0xefc056819104c9 0x2e5c1298bfd0cca 0x6c426884db10ca) (w 0x158466d4215801a 0x36c29c802b1242 0x14a015c53912d2 0x141c3478dbd0686)))) (q (q (q (w 0x24c03f823481b7 0x8d600681b10d96 0x345a106c1b10419 0x1a1211fc3c90386) (w 0x6c45ff805300b2 0xaa02cc3f3045a 0x34009402b8a6e 0x24c03f8be48027)) (q (w 0x6c4057819d17fe 0x2d5409e407f84a6 0x3c42cd8d351006 0x9941f38c9a827b) (w 0x4cc0af8191047e 0x6944328b9700d6 0x6c45288215027a 0x344c0893b0056))) (q (q (w 0x221c29a894f12d2 0xf9c046825e8267 0x69443280af00fe 0xac0d88215027a) (w 0x14d44a789811276 0x4cc61f888712d2 0x75c1064133801a 0x4f648582910d26)) (q (w 0x2d540aa41338266 0x1fc303415597da 0x21941f98059046a 0x94c5fe4059834a) (w 0x55426884db10ca 0x260429a894f045a 0x1cc035407f8056 0x21941f9822d1a1a)))))) (q (q (q (q (q (w 0x261403f81a1034a 0x1a2c44389690266 0x36e11680da80ff 0x6743c7806b016d) (w 0xfcc2308d730996 0xb2035c1b1045a 0x1ac08a87c713ae 0x3c4296822d077a)) (q (w 0x25e401580db129e 0xb644389811276 0x7e464a8ab11671 0xec0358005022a) (w 0x2d94127820f007a 0x1cc00b80f100a6 0x8b412982170422 0x164432894f07e6))) (q (q (w 0x1fc01681a1034a 0x221c01582fd0d16 0x344b48133130a 0x341b64017827a) (w 0xfe200bc017005b 0x34d44018b550236 0x69c2e284db114a 0xcac132403b81e2)) (q (w 0xff40dc84d1077e 0x745aa8bff0b36 0xfea01ec00d035e 0x154c3e387df0236) (w 0x166c26985910a02 0x16607881a716ba 0x1b1c564811b022d 0x16440187b10ea2)))) (q (q (q (w 0x140449a4059834e 0x2ccc4998d350f8e 0xf6c1ee83ad1baa 0x14b401e8059020a) (w 0x219407881a71276 0xac4bc89810076 0x44a7803b172e 0x260444389790056)) (q (w 0xee4b480171242 0x2d742cd85011765 0x1d444fa88030a36 0x27d4069403d8e92) (w 0x95202cc7f916aa 0x166c43284d1077e 0x1140318059114a 0x4ec01e8ac9029e))) (q (q (w 0x24ec4bc802b0a5a 0x253c00680f11216 0x69c4c0803b0002 0x25a444380171242) (w 0x11606a89848077 0x14d44a780599bae 0x25a4443803b1242 0x27d45724017802e)) (q (w 0x35c411089fa8077 0xb541188ab90152 0x70c168841d1996 0x1ae00683f30d16) (w 0x4ec02f84610731 0x70c1f9806b0562 0x9744c283bb074a 0x253c078803f10ca))))) (q (q (q (q (w 0x221c01589210002 0x17e4c0801712d2 0x32c04a82ad0585 0x1394267880f033a) (w 0x6bc41a845b015e 0x18c4168a51001a 0xf4564814f022a 0x100c49d89790a5a)) (q (w 0x69c078803f10ca 0x261400b802b1302 0x221c000894f1bae 0x27a200bc96900be) (w 0xb400b402b8d16 0x44a780591242 0x14dc4b48887002e 0x16cc0898610802f))) (q (q (w 0x21c191402d85b2 0x17e006826480b3 0x2bba035c00d07cd 0x341c24073801a) (w 0x21e0068bde80ff 0x24ba057c00d17a5 0x3462e40cb801a 0x36e0068c7481a7)) (q (w 0xfda082c00d1995 0x3451f4113801a 0x4ce0068bb68237 0x25da09ec00d0905) (w 0x34302414f801a 0x646006825482ab 0x20ca0d2c00d0bf5 0x3414f41d7801a)))) (q (q (q (w 0x8460068732841b 0x8f210ac00d15f5 0x341184217801a 0x8ae006822a8443) (w 0x2a0ffc00d03fd 0x3413f400b801a 0x8c60068236845b 0x72a11ac00d1451)) (q (w 0x340ee41cb801a 0x8de00688ae83bb 0xdda11ec00d06b5 0x3400c423f801a) (w 0x90e00683728033 0x7ba127c00d07c9 0x3401741ef801a 0x95600683b4805f))) (q (q (w 0x852006c00d00f9 0x14ec00b407d85a2 0x8f412280fe802f 0x7f45bd40ff82ee) (w 0x75a0bbc22f056e 0x35e2048c0910c16 0x1aac06541fd8502 0x103a015c02b180a)) (q (w 0x1ec438c8787004e 0x2d1c2cd88030ff2 0x17c40b64027875e 0x5e29c801682db) (w 0x97e47e82f91219 0x9964a38dd712e5 0x9d61a583290339 0x9fe4c280010da5))))))))) (q (q (q (q (q (q (q (q (w 0x1abc0104281802e 0xfcc1ba42918502 0x261434080a48533 0x29600b895d1216) (w 0x1bcc64984e90531 0x17ac3ef42999242 0x15841dc851b076e 0x253c07884ff0532)) (q (w 0x221c00b895d0a7a 0x2944b489210de6 0x25c410588871216 0x82052c01712ba) (w 0x5c4ae89710416 0x82e00b85930a9a 0x27e04f860d0965 0xb7a009c6890025))) (q (q (w 0x110435d807303e6 0xdd400985a703a2 0xfb410589690de6 0x24844b88689014a) (w 0x35c4693809c8027 0x71c37986db1926 0x25e449d8c3907b2 0x257434089690b6a)) (q (w 0x1584148894f002e 0x221c00982811242 0x146c529866a814b 0xa444a780f109fe) (w 0x221c4bc8281014a 0x163a052c01712ba 0x2eba0e3c0170522 0x3984043823f0892)))) (q (q (q (w 0x19d41dc8a6f07e2 0x1b6c6ed8c931ae2 0x274379868d07da 0x242c0e3896904c2) (w 0x248400985b5014a 0xa046eb810e8027 0x522052c8870026 0xbfc1e041f385b6)) (q (w 0x82e2ef8c3b16fe 0x662130c7210825 0xa4608a811f17e2 0xe7c14cc4530fdd) (w 0x1ca14fc27b075e 0x2b46d487e104fa 0x203c06288351ae2 0x122444b80810126))) (q (q (w 0x68c6868865013a 0x242c105868d07fe 0x25e449d8971053e 0x159c2b780f11302) (w 0x2c6c0d98561075e 0x25a400b895d04f6 0x8c1b18eaa855b 0x14743a487e30296)) (q (w 0x13fc078844f0436 0x9ec58d85670ade 0x16cc0f68e608047 0x2e5c1df84710322) (w 0xb0a0c8c86506ca 0x39845fe84491b62 0x20d40cc86a914da 0x17c40c885bd166a))))) (q (q (q (q (w 0x2c6c2b081d10046 0x2194202816507fe 0xebc078820b0346 0x1ab4485898104f6) (w 0x100c4ae89790b6a 0x68c43284f7002e 0xab42da86ad0416 0xebc078898112f2)) (q (w 0x5c4ae827b0366 0x23bc146402392d2 0x1fc45fe801d016e 0xa9c02b82230482) (w 0x2ab433c8d7d145a 0xa440af89791276 0x242c1ff819d0d1a 0x27a0b2c115023e))) (q (q (w 0x17c3f888350892 0x169c0e88dc519da 0x57c0b1809d02ca 0x47c14881b91216) (w 0x25a40d98023022a 0x15842b3856f014a 0x9ec00988871636 0x5c4ae8001129e)) (q (w 0xfac58880d28027 0x30c4a740238362 0x242c00986a7013b 0x27e00b895d110e) (w 0x8fc31381931a51 0x296009826f0e02 0x253c05283d91871 0x25744bc893b0186)))) (q (q (q (w 0x5c4858013110e 0x25a44ec870100fa 0x1f64908013013e 0xbaa04fc0c30025) (w 0x1f4009826f0362 0x39845ba40a59242 0xbb40dd8bdb17fa 0x1d44600886509f2)) (q (w 0x253c07881670fbe 0xfac00980a5013e 0x2574443892100fa 0x189c41a409f802e) (w 0x296380823f113e 0x39840a5875b0069 0x5840368023022a 0xbb4069841710ca))) (q (q (w 0x13d40a781c9014a 0x3c41f5870105de 0x4c29e894f09fe 0x2764443801712ba) (w 0x248403e809f12d2 0xd60d381f28047 0x261436985851a6d 0x15b43c28c5a80fb)) (q (w 0x27e0348b05164a 0x257434f80cd1215 0x4c03e83af110e 0x71c4b48023002e) (w 0x14f44a7888701e2 0x1682052c1c712d2 0x5c03e81a1018e 0x253c37784f50046)))))) (q (q (q (q (q (w 0x4c0e389690a7a 0x2ff2009c0a5110e 0x182011c4f9052e 0x29d407f406188be) (w 0x6dc047815b0332 0x36ac081805880fb 0x270435783f300fa 0x29649082810026)) (q (w 0x2704052826f193d 0xb72052c9210026 0x1fb43c887931016 0x249c07980eb0bb6) (w 0x1e4429540c78ad6 0x2c947558c271ab6 0xbf42b5892701e6 0x1b7207fc58d0b16))) (q (q (w 0x349c6d5812b041e 0x20d43cc885315be 0x25e449d80ff092a 0xd9c48583f3036e) (w 0x15ac49380e50026 0x169c676801712ba 0x242c06389710d12 0x31e087801306ce)) (q (w 0x112476781db0249 0x56c35c8dab1092 0x39407580f30be6 0x25e449d892701fe) (w 0x25744c086af0026 0x364a092c56b002e 0x4b40ad83511b9e 0x31c00981251216)))) (q (q (q (w 0x6dc4c0810f07e6 0xfcc5ba40c78026 0x36ac3f88013036e 0x4c063808500f2) (w 0x1e605282811242 0x28e41c880290139 0xd9c48587ed0f22 0x8544b886330026)) (q (w 0x29403c86f106e2 0x1f203cc9210502 0x2704009811507e6 0x1f603c89210026) (w 0x216170841b0cad 0x17c0ed843b0135 0x56455a85190fe2 0x1e3450380b3016a))) (q (q (w 0x57c4248843106a 0x6740dc838f092a 0x24ec2c680ff0332 0x249c07284ff12f2) (w 0x253c00987990ad6 0x5c4ae89810042 0x16341c7409b8d5e 0x2760ec8a53108e)) (q (w 0x249c61383f30135 0x24ec010894f0ad6 0x6dc091807d022a 0x257403c83671216) (w 0x1abc0098921002e 0x40c0c1409b8502 0x105c0fb803702c2 0x227c123857301a6))))) (q (q (q (q (w 0x21041f98799106a 0x4c0db809b0de2 0x1f403c81151242 0x1f62b589ca806f) (w 0x26e4ae827b1395 0x39453a81df1281 0xfcc010894f124e 0x45403e86af036e)) (q (w 0x4c00b809b0026 0xde01b80791242 0x8f203ccdab0479 0x32456a406b80d6) (w 0x85a03ec1b90dbe 0x6e402a80bf1b26 0xfcc20e81050442 0x19b408d409b8382))) (q (q (w 0x1f2052c3f3045a 0x914039805f0cda 0x270420e825304a2 0xfcc00981b7074a) (w 0x1ac432340739242 0x1e443c980c1104e 0x185c19e882080fb 0x36fc2978bf3045e)) (q (w 0x253c2b5807d0fda 0x162c4bc85db0042 0xb241d986af0b1a 0xdc00b895d00e6) (w 0x2f04321402189b6 0x209c060869b0d62 0x1b7203ec7910f26 0x2dc2e885d508ca)))) (q (q (q (w 0x2ce34485a719da 0x1f40ce811509b9 0x844b886890166 0x136c000894f0ad6) (w 0x162c4bc88650592 0xfcc00981b70b1a 0x1cc17e83b31242 0x8601b801712ba)) (q (w 0x8e41fe80851165 0x1f604583f3036e 0x30140c181610195 0x5446d583cb0126) (w 0x1f60db809b00fa 0x4b41a88a751409 0x242c1b3812906fe 0x1cc13f807d0042))) (q (q (w 0x4c00b81b707e6 0x260401b83a51242 0xb5c33680868043 0x301c11683f305c6) (w 0x248400981c10de2 0x8601b83a50042 0x17c41a80990605 0x664056816902d6)) (q (w 0x2240da89dd033a 0x104c4ed8120806f 0x1ea44f64073875e 0x162c01384d70072) (w 0x2d1c2c680730576 0x9ec2b582b501e6 0x25744858001129e 0x8449d8979002e))))))) (q (q (q (q (q (q (w 0x9c1638072804f 0x25e449d8b470b1a 0x8448582b501e6 0x5c4ae827b0ad6) (w 0x762013c001129e 0x95c4218497140e 0x104c2cd83db014e 0x15ac3d487f91a8a)) (q (w 0x16342c5827b075e 0x269c1998b4a80e7 0x15ac15a80f3075e 0x24ec013807300fb) (w 0x8448582fd12f2 0x2574000894f04f6 0x11e46b54027802e 0xefc0f3859d09da))) (q (q (w 0x36ac32b83fd049a 0x1ce04581ad00b2 0x8a409281151acd 0xad407283af00e6) (w 0x242c13d856b035a 0x2194045895d129e 0x1c0c00980270352 0x1b4c01084030b26)) (q (w 0xda039c0170002 0x8c1df812703ae 0x1162011c4f90116 0x4543e085310fda) (w 0x8a42958d671ab2 0x100c49d858d0046 0x6b415a80e509fe 0x6a443280130ad6)))) (q (q (q (w 0x1f43f18791004e 0x253c13d80730c66 0x257448582fd0002 0x20d2011c021002e) (w 0x173460e886519ee 0x88c0f485cb0c52 0x373c15480e50f52 0x1a6c6be82b50182)) (q (w 0x1b6c36c82b90cee 0x1c0c1d780dd1cb6 0x253c369827b0ad6 0x16341ff812d0002) (w 0x164c00981410b16 0x5c4ae80210806 0x4a013c0230d1a 0x1f201bc02301f2))) (q (q (w 0x172c3d480c10cc6 0x162c2c6800d10ca 0x15ac01386330026 0x253c13d8037075e) (w 0x5c4ae80210002 0x3142006c02307fe 0xad43f1856f0ace 0x8613d84ff0436)) (q (w 0x344b485470025 0x4e2a58880801b 0x8e3438a870d31 0x2e2013c2730a82) (w 0x1ebc385803793fa 0x21ea039ca310f56 0x151400640859492 0x335c08f88928113))))) (q (q (q (q (w 0x257a045c2fd0402 0x1504006404f809e 0x266272800e8127 0x1a0c37080911255) (w 0x34027827b12a2 0x32048c093002e 0x741ab409b8a96 0x232415789ee803b)) (q (w 0x1dd424283af0d3e 0xfac0d881ca814f 0x1d3c01b40b586d2 0x2de3de8872806f) (w 0x7f448b86a71225 0x3844a940bf8d06 0x31e13289608183 0x7fa064c18f0019))) (q (q (w 0xeec42e83a50386 0x15ac0a180c9007e 0x254c4a1891501e2 0x24c048800d002e) (w 0x2fc01388fc8193 0x7b467b802c804f 0x14c402984510892 0x23408a81370262)) (q (w 0x9406c8356805b 0xffc139802d004b 0x22940c788f710ae 0x1f544fa899d0ff2) (w 0x13fc35381670ad6 0x24c357800d004e 0x21a013c0c90122 0xb660282d505c2)))) (q (q (q (w 0x29a2045c08b074a 0x514388893502ee 0xfbc04580e713de 0x183c2c5885b0b2e) (w 0x1d3c01b83910316 0x1e543418a39134e 0x35445bb8a870f22 0x244c492894905fa)) (q (w 0xde00389470bb6 0xdc47e83690045 0xda40ff40239226 0x246448188610362) (w 0x1bb40164037800e 0x1082016c8550d06 0xfcc01683690dda 0x1a6c218402d8362))) (q (q (w 0x8bc5448ae90c7e 0x15ac27f858b0b32 0x243c47b80b90bb6 0x16345fb8037005a) (w 0x1d4441387f9108e 0x294c01f83a50756 0xeec3ef87db13ea 0x1a9c07881670ad6)) (q (w 0x24400680270046 0x2402011c0c90126 0x10bc0c78b73016a 0x24b44b18945122e) (w 0x504064802312c2 0x8e049800d000e 0x9e006818f02a5 0x185c10c8dcb1d99)))))) (q (q (q (q (q (w 0x36fc18e8bf303b6 0xecc3b8878d14be 0x1c6c49387df0faa 0x80417e85db0ad6) (w 0x17cc34d89be805b 0x2c9442886db126a 0x21d41f986ed0b16 0x309c18b85db0026)) (q (w 0xbf4142802d1ab2 0x4c18b856b09fe 0x5c04280930742 0xb6006809110ea) (w 0xb4438836f016d 0x9c0a9800d0a96 0x8e0068023061e 0x252404f801d00e1))) (q (q (w 0x1a7c47e8273124a 0x47400680930122 0xd414781150232 0x24c6eb89251292) (w 0x2441d781a70536 0x16342c580a6803b 0x9e1d781a70536 0xb61ab813100a5)) (q (w 0x2c94582804300b2 0x3941d781a70536 0x9cc00e80e701da 0x2524492802711fa) (w 0x24c00b80c10d5e 0x24400680231bae 0x69c4a4892500e6 0x8c06083af1bae)))) (q (q (q (w 0x7600b80910126 0x2c6c2b3856f053d 0xffc1398024804f 0xfa40b68020804b) (w 0x258c4968025022a 0x110430d4021801a 0x37ac007882b1046 0x6bc68687ef096a)) (q (w 0xb1c2ed804110be 0x240434383ff0042 0x2c6c2b78567004e 0x24b44b18945085e) (w 0x50406080c7003a 0x1abc0068007002e 0x24401183af0126 0xd5c09b802c803b))) (q (q (w 0x8c44589ce8043 0x96048801d061e 0x366c0ed82671db9 0xe3c424878d156a) (w 0x1abc21f8481092a 0x309c17e80f301d6 0x27421d8d590f76 0xebc17e8285184e)) (q (w 0x82013c4ff0122 0x1abc12f827300b2 0x9401380e50126 0x273c0068091062e) (w 0x21d400b830f010a 0x342a58023003a 0x4e00e800d0026 0x2a240ec8aff07dd))))) (q (q (q (q (w 0x166471c822f1062 0x208c518858d0b16 0x176c43a83af0f52 0x862b582b501e6) (w 0xc6409a858d1061 0x841d789a71ab6 0xc5c00982b501e6 0xc3c04289cf0ad6)) (q (w 0x3400b8023003a 0x7620680138122 0x259c00e809b0a2d 0x4c04980910d5e) (w 0xaf4037881e8027 0x1dac39585cb01a2 0x1c4438487a90f22 0xbf4142820100fa))) (q (q (w 0x3ac6eb83af09fe 0x224009401d81e6 0x1e0c708829e8027 0xce417e8d1111f2) (w 0x2c6c2b3856f09fe 0x24540a1800a8043 0x2e0068013002e 0x8e00b80931285)) (q (w 0x13c00585450181 0x8c28a8017001a 0x6ac06189128017 0x8e00680130c66) (w 0x9600981870019 0x245c353815711ed 0x8c012800b0026 0x552012c089001a)))) (q (q (q (w 0x1a0c3728d0100ba 0x34009809312a2 0x163475280ae804f 0x124429800f092a) (w 0x112c2c583d907ba 0x25140d3868319f2 0x4c01380931292 0x2c08f88f9004a)) (q (w 0x24c47e4027801a 0x341808089004e 0x240401080c6804f 0x9ec6eb80030a2a) (w 0x34003800b004a 0x3418080270112 0x86009800d0dd2 0x18cc0d582d30ba5))) (q (q (w 0x504010800d0026 0x7dc040847e804b 0x91c22082e508da 0x374007889f03c6) (w 0x1c00b83ff0092 0x3437480250042 0x215c013c01309f2 0x59c3ef87511802)) (q (w 0x6ac01180f10042 0x2c00680130c66 0x4c31981ab15a6 0x3dc125400b801a) (w 0x26ac2ff82770cea 0x84013889f048e 0x13ac00584030d0e 0x3741ff8049001e)))))))) (q (q (q (q (q (w 0x4c012800d0dd2 0x166a010c9cf0017 0x10fc17384970062 0x9c418c40238876) (w 0x294c192884703c2 0x37d2012c56b075e 0x166c0d08031052e 0x8c24b847508ee)) (q (w 0x940ec8ae50876 0x1c4438a875f0f76 0x3ac079858d050a 0x21c415a87f905fa) (w 0x274c139856b0072 0x9ec43a85d30a8a 0x5c042802109fe 0x21cc440800710fe))) (q (q (w 0x2c00986330356 0xb9444f4023801a 0x3743118211001e 0x172c42684f901b6) (w 0x1ba4341801d1cd6 0x15ac01c82b50f52 0x21d40118089061e 0xebc440800710fe)) (q (w 0x4c31981ab10e6 0x214010827b001a 0x2e04d80170016 0x3637983f30db5) (w 0x2aa009c4ed0131 0x5e5ed805300ea 0x2ea200ec0130196 0x4c00b40218ada)))) (q (q (q (w 0x8e338835e802f 0x16b2012c25100bd 0xd8c71d4027872e 0x2c142828d811a42) (w 0x47c19c88f90efe 0xd65ff806a805b 0x9240f5820d0bcd 0xde0058213057e)) (q (w 0x201ccd2f0b59 0xea413040018a82 0x24d2010c5950042 0x846a18b4f0752) (w 0x267c6d340219512 0x14c04182268083 0x221c084892080bb 0xd2433e804a80bf))) (q (q (w 0x152403c406b8016 0x2c0eb81ad0dfe 0xaac035813d0c4a 0x4ba037c8870016) (w 0xa0c0134071873a 0x2c0bf818904f2 0xbd40da8656804f 0x1c402e812b004e)) (q (w 0x23c0c481eb053a 0x278c005817f01f6 0x429686d30e06 0x17600585930806) (w 0x7c40fa81d700f1 0x2d32039c00b035a 0x6a426d85c51772 0x162203ec6790ce6))))) (q (q (q (q (w 0xbc118801303de 0x1fc197807d10ca 0x2c15585930002 0x2264d381348107) (w 0xcbc3fc86bf074a 0x2d1c5a685f307b6 0x32742e2807d0b36 0x2c2b581a909b6)) (q (w 0x4c0df807880fb 0x1f4432802f015a 0x1cc041825b0802 0xaac163852d0da6) (w 0x253c13d856b035a 0x3772039c00b0002 0x20c2d685af04b6 0x164c20187031302))) (q (q (w 0x1e40f8865680f3 0x25c42d385491b56 0x9ec2b581ad00e6 0x14b43698703129e) (w 0xb1c2c984030002 0xa1a039c00b1302 0x12a4080861102c6 0x284a03cc5ad0b5e)) (q (w 0x75c153821d03aa 0x36ac03c81f1027a 0x169c1278ced0a92 0x1b4c03985db12e2) (w 0x6b415589810a5a 0x1bc02e800b0002 0xc3447c890b110e 0x14a02ec00b00be)))) (q (w 0x2c0c2848b0712 0x9bc124818900a2 0x146005817f052a 0x349c0cd815f0039) (w 0x3b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,213),(1,16979255381),(2,792724804889280552),(3,2040039),(5,53),(6,15973753025),(7,14631420108),(8,132506252337342),(9,14631444625),(10,1153054009718054952),(11,8855419036867113402513),(12,1085485720850038824),(13,100609676443681),(14,72542670475876396889677966),(15,4783680005045774749157731231672740740323229702),(16,93546427826572505372372838615196416471605654323535904),(17,137455531204827),(18,869296994543566888),(19,101166680703016),(20,126035128885300009135210540),(21,1153039715060383889),(22,8052963457331545359738197434744836),(23,120406456541236),(24,1008889889078911009),(25,10367579129515149041681),(26,9150553440594238374020),(27,851280945893924904),(28,9298240001318688628900),(29,69288544843958177214115750927562489860),(30,46691425526702990848718667932028370964),(31,34155733486817281222803473),(32,124825649627337668176429078),(34,136355616841852),(35,1531332183590658133),(36,136905372590270),(37,97868145918004),(38,16710811732),(39,136903559970902),(40,16174817320),(41,9798992004),(44,1135039057425899560),(45,7896026210499292225682),(46,136351656452120),(48,932336392398241927),(50,6896281736338511092681136528801817),(51,9445859000902171279559),(53,16174653588),(56,127004801384488),(59,2292174755704676234238833057022001),(61,9195020328),(63,12685000756),(66,14362001432),(67,140753998561452),(68,1878069770197835836),(78,65799321372360281159317382891661967420),(80,136901613223976),(81,56497869158019043824793587025449263124),(82,16174817468),(85,594277112988789785409853915271),(89,15503327375),(93,1139548159443656878),(94,102767402377213166832230452),(102,16175079607),(106,16980517079),(107,89464680079549716725309476),(111,16644759648),(113,14429610036),(122,2545884882548090355718),(126,10000425012),(131,1121500773102043188),(133,10000310324),(134,968374537145409671),(135,2031700),(136,103366374359080),(137,132503030603828),(139,8215069165220513699564082417418244),(153,12819292332),(154,1711436583985127484),(158,11678351412),(166,9298113876332685008950),(183,15385652018895737552981),(186,27808430027330176501858324),(188,120409275236502),(190,76171477301769268245225537),(191,11073388584),(192,9298194957618987671645),(194,12953559092),(196,828759099466383400),(198,141303955112000),(201,136354543149262),(202,12684992564),(210,1153054009718202557),(213,16711688304),(230,136901412257846),(231,170158797820741757708019516983358532165657),(233,170158797820731854187705256459707433205804),(235,1564844),(236,1531277205459083332),(238,8892267480221159063604),(241,13758505095),(242,136905304703000),(245,828753601908244520),(248,11611185204),(250,11074052148),(253,136901614051380),(257,846774597487468596),(258,846777896962129972),(271,279794096136858633875023380488),(273,1035923583015108649),(274,1117025202430353447),(277,140753663353004),(281,87970796412980),(282,118210855846020),(283,140753663287468),(289,132506653720616),(291,16174915748),(295,131956898840628),(298,139104395911220),(300,3910993502292410744876),(302,139104328802497),(304,279807093712908628154850344992),(308,16710893592),(309,10367633169960086642720),(310,828760198978109492),(314,569509848873826179163698110505),(317,8322211925),(324,17614360242809067532637432951517421589),(329,17614096571487847502513097820594167829),(330,106115287646248),(332,262474421710535928932416938050),(333,4612194978516762591264),(338,846777896961998900),(341,10268876852),(343,11843201538727830822919),(344,8855473101504662208553),(351,101717106917416),(352,9150449853405433364521),(353,8855301943827497320489),(358,16710795288),(372,132505782567076),(376,9335137998564366975140),(377,81373592330292),(379,968374537145286800),(386,12013690932),(387,12282388532),(388,12550823988),(389,136901614297140),(392,1117022464390086820),(393,104463672189070),(394,876646),(400,240180014953576495066407682068),(406,1265541735216627734),(407,846774597487591476),(408,846777896022474804),(410,9799016488),(411,101717107744820),(413,140753596244151),(415,31435871731111196889497625),(419,53337808911876694850844180705544863769),(420,132506319167540),(423,7674566190327542120583),(425,279805581116707001826910928918),(426,140753998929983),(428,2892073),(430,106115288719412),(432,828762946682650664),(437,74357793311832361156247604),(444,16980090932),(445,9076626847211917049908),(446,139103388934184),(448,1153056758363160766),(449,517280707840244136899670424706059063181316),(453,12282175540),(454,77380476935390587121705096),(455,8032775075259019681438149892390972),(458,124258572877960),(459,1022420481855488052),(461,26297162157928486757777430),(465,2398355975300804952081),(467,1022418281489924148),(468,15089999660526313381934),(476,131956496638158),(478,127003392024616),(479,936843839980765224),(481,1040449722429620264),(482,9076879066387262357636),(483,118209849516084),(486,131956026753228),(487,101167352094772),(488,101167016222772),(489,1153058410314866740),(490,16980516916),(491,462804790350056340991316852513456605151236),(495,163427430323348531806663131140),(496,8855283933274593697844),(497,8855306451272730550324),(517,14905446628856175190060),(518,16107044928),(522,113811198713991),(531,100615582687284),(542,1085471975814823988),(549,4611978784842451255318),(558,684629065969598488),(578,15053020595190753755202),(581,103366442246196),(583,1153056760645075163),(606,106390084249001693230407705),(607,1153057860022009908),(641,1139537163924963430),(657,131951395651636),(660,139100570148916),(676,15167692852),(680,208915598630972),(696,3925312291963820732886496538083328540830539796),(712,3911115114877123395650),(722,14227914836),(731,10330424401798520537095),(738,4169401060404111065105),(741,11806353092076122742801),(745,16712081592),(747,16644841496),(764,1639371844329504829),(775,84628386433217748785111057),(776,1135039063399170220),(798,123707810013326),(812,882806693041438772),(863,279808000370424893023302664236),(873,139104865665236),(891,16980582424),(892,132504305901620),(901,3449113),(904,1823994134176776196),(909,1531277205459083284),(910,124824616366432827151122451),(928,10805051408),(936,3547417),(945,10330568516987066195975),(950,3547433),(952,3547447),(954,14942340130748496445506),(978,8194885793540530675556662273974297),(984,3547457),(986,26297272838392927807021076),(995,27808430166941764950343700),(1003,10330424401798990340103),(1006,2810177),(1008,16779165879),(1018,27381203021),(1023,1153054009718055057),(1029,3481959),(1038,34156065550755548260606018),(1044,15503646772),(1052,1116993323170717828),(1065,140753998930110),(1073,12544348973407935283220),(1075,136905304703062),(1079,138552828133500),(1096,16711688244),(1106,12987016787981905371153),(1117,11806479192864682352657),(1148,1491011),(1149,27808430103891370167140360),(1230,3383639),(1231,3383607),(1235,3416445),(1237,16175087821),(1256,2535563671855448907461402672087084),(1257,786456),(1269,20771337609743961784390301034488209425),(1273,101167352135830),(1274,3416405),(1275,29319845709414273399390228),(1278,3514721),(1287,19647332212727234408218646),(1297,262470492037476332793191841836),(1304,11806425149670160670752),(1312,26297272838396777641328665),(1317,2398355975300804935697),(1320,16980336855),(1321,3514709),(1327,3383655),(1332,1819512527466643500),(1334,137453719216275),(1349,1337604827483865120),(1353,1445724208050700348),(1374,16710983766),(1376,876630),(1377,139103389196452),(1394,56494725384528361937416607972364173316),(1398,1153054011731607725),(1404,14020088513050473668653),(1408,68310359903299754909147156),(1410,1787965337157812228),(1411,1396149973036507155),(1418,113811198836890),(1420,1396198901773951014),(1426,14610298741270619193410),(1428,1711498158918287452),(1437,4612172457770383466516),(1441,118209782366374),(1443,4612194975767178092576),(1446,279807698175895011507852148768),(1450,13023815693936053395461),(1453,14021056788617746849869),(1454,12987016787981436035104),(1459,1139548159443697837),(1467,3837386685925652897799),(1471,19647258394216945212899348),(1476,108211478896886720403791879),(1483,136348636086288),(1487,1035945576267300947),(1488,74961518311344329976971412),(1490,115154243070420634778779670),(1494,56497869158019043824780075127055523860),(1509,130855776862353),(1516,1950163646374346784),(1526,12987070831176964505632),(1531,208915598762076),(1533,137454927143102),(1534,1117007068609527953),(1535,136353871487108),(1542,1711436584052072507),(1553,89464680084040121072164881),(1561,981902380337037398),(1581,12987070831176427241489),(1590,309514329482587015869920100372),(1596,1153058960071073967),(1599,11437445232199360462895),(1601,3456759802610970293228846808983953707041439748),(1614,34156139369260889183625233),(1635,16980582590),(1638,17614035724255409253484599085698826260),(1640,114859759342597481028755488),(1641,12617964804669589348377),(1646,10330613566177009647636),(1649,17181843631),(1652,4828281494279376103629624057510669823911395353),(1653,139104932511798),(1654,15503999183),(1662,14942245541958624911366),(1670,9076879074634203906208),(1674,139104396001444),(1683,120409275236494),(1695,936836693155217543),(1710,981897982155882520),(1713,10330559509787341668357),(1716,257511174986999934456344789009),(1720,131957436235919),(1722,68310360011387797246804053),(1729,15385147574503101579341),(1760,16912449560),(1772,11806353092076257017881),(1804,855784546461073558),(1806,119688268305299409180672066),(1811,140753663434972),(1833,15089819494548301324294),(1840,136351724003460),(1869,7084198295981418356761),(1888,770030744179842629739735072788),(1913,309514329408786528776199782420),(1916,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc240c480270049 0x6141f1820500f6 0x96005829502fe 0x26142fe837905e1) (w 0x44a785610ad6 0x2f202fc00b02fe 0x2c4fa89a71652 0xcc41cb8d7480df)) (q (w 0x15c31184ce80e7 0x14c11a800f00c2 0x112419a854f17fe 0x14b400c80e30b22) (w 0x2c0bf824712f2 0x102c15788ba8033 0x1f1c3ba84851ca6 0x47c27f858b13d6))) (q (q (w 0x25e462d801912ba 0x253c25e84b909a2 0x260402f8001034e 0x2c0d781dc8033) (w 0x644328b9700c3 0x253c25e84d11302 0x3a443140198002 0x198c3308c7f1906)) (q (w 0x90c1d2897100de 0x26040bf89790052 0x253c4d38c0d13ea 0x269c668800b0002) (w 0x1fe45aa87b10ee2 0x17c0d380191006 0x66000894f1302 0x3454014c67b0621)))) (q (q (q (w 0x9ec4c2895d0bfa 0x5fc02889210032 0x2c4c08001129e 0x261412a895c8033) (w 0x44a7856b04f6 0x2c03940518016 0x2c418982a480bf 0x14c5ff843d00e7)) (q (w 0x7c40fa813d03ae 0x14b42c8855500be 0x122c4bc8001129e 0x112c511405f8016) (w 0x162c4f5826b07ba 0x23e44ae811f0c1e 0x1e60d3890b12f2 0xe942aa8a930b95))) (q (q (w 0x1e4296805f0b22 0x12e44bc88f918b6 0x100c1608051034e 0x44a784bd0282) (w 0x8cc5fe405f80ba 0x17c4328113035e 0x44a784bd09a2 0x242c47c805d0032)) (q (w 0x1e9202fc00b1302 0x45c6068cd10816 0x1ec43a889a70fae 0x69c40187f916aa) (w 0x44a7805f00f3 0x23e400c805112f2 0x6602e890b1302 0x13641d182931495))))) (q (q (q (q (w 0x261406a895c80a3 0x44a7801904f6 0x17e435b40199302 0x614052405f8d66) (w 0x260400c89210016 0x5240ba832c8033 0x19ec10183c480fb 0x2c071866f0cfa)) (q (w 0x9631980248107 0x4f4007862f17f5 0x2c3518a5103ae 0x1b245b386090117) (w 0x26144ae86a306f2 0x253c2b0856b04f6 0x22a046c00b0002 0xde40418ac306fa))) (q (q (w 0x253c13d898512ba 0x22e005817f0002 0x10ec34e881d13ed 0x14ca047c5af1602) (w 0x23c33a867b00ce 0xf41e18cdd022a 0x18cc296868b01c6 0xf600581a702fe)) (q (w 0xf44ae811f18d9 0x164c04586af0e06 0x18cc4bc8001129e 0x2340128921034e) (w 0x19e319808a807b 0x19ec1ca8039065d 0xf1419a82350cfe 0x1640bf868b01c6)))) (q (q (q (w 0x7c3ca40398016 0x14c1ec80430682 0xbec33c83050db2 0x7e005811f0ce6) (w 0xe94209829b00ed 0x162c2c6801f065e 0x257408f83470896 0x1c0c02c8b470072)) (q (w 0x39407480670d5e 0x253c2c9808d007a 0x5fc31989790002 0x640128921034e) (w 0x2c47c805d1216 0x2c0c28082803f 0x2c2a483c48073 0x75c039813c807b))) (q (q (w 0xdac1e281f10cfe 0x14a41f080090272 0xde4345825d0582 0x253c13d898512ba) (w 0x7c00c86330002 0x26005805d0282 0x1662d7816f0b59 0x25409e82a3097d)) (q (w 0x21945fe81af1a7e 0x22941f0848b09a2 0x1e41608703097a 0x242c4bc85930806) (w 0x50400f80190c66 0x242b586af00ba 0x19e0058001129e 0x106c00b850d0079)))))) (q (q (q (q (q (w 0x38c015803906d6 0xae00581b10d16 0xf7c0ae8b3b0e39 0x2c941c783930be6) (w 0x358c01683830eaa 0x1d444ce88470b6e 0x1f7c3ea8a530b1a 0x13fc38d8ec10b16)) (q (w 0x2194015895d023e 0x242c4bc88f9007e 0x17400f80190c66 0x44a780090ad6) (w 0xae00580671242 0x27201cc6330079 0x10c1a0802d07be 0x14c3c887e30876))) (q (q (w 0x15ac2a480590b5e 0xe44ae800b023e 0xbec33e867f060a 0x3bc074832f0ce6) (w 0x25e447c802b01ca 0x17400f80191216 0x19c000894f0012 0x6c401a402b8016)) (q (w 0x2194056801c805b 0x74019860e803b 0x4f4131802d12ba 0x6c401581f103ea) (w 0x242c033892107e6 0x17400f80190c66 0x44a780090ad6 0x2242c8401d8016)))) (q (q (q (w 0x2d743d4834709a6 0x1e45a38a3117da 0xe940c28921034e 0x23e4004856b003a) (w 0x242c4bc8001129e 0x2c02e801f0032 0x2437b8dc08013 0x762a580088033)) (q (w 0xd240eb82370701 0x104200fc00b1356 0xacc018800f06aa 0x197403087b10c46) (w 0x11e423d87df15da 0x180437c8247017a 0x31e403f813d03e2 0x1a0c374801f0cea))) (q (q (w 0x6ac2c9801d10e6 0x6400482cd0ad6 0xae00481e50016 0x2c00083d512a1) (w 0x9ec29c804e805b 0xb6004802d0067 0x2c01ac0a10ba5 0xf631186d48073)) (q (w 0xf644298441001d 0x1ac072803d0642 0x19d463c813d0df2 0x2c08f8201003e) (w 0xe434186e9009a 0xfe00085a51226 0x30cc1ec854f00a1 0xf436c824710ba))))) (q (q (q (q (w 0x21c33a81f10ffe 0x134425c8ce3003e 0x15ac55e8079097a 0x1a0c01c81ab007e) (w 0xf600585390dd2 0x1be419784790349 0x19f404386d903e2 0x39400f8ce30cea)) (q (w 0xf408f84ff0f8e 0x15ac0d386830dd2 0xf600581ab007e 0x3943ff8e9b00f9) (w 0x2c37c806b08f2 0x4f433a8c788087 0x10c026c00b003e 0x245408f86830dd2))) (q (q (w 0x246401c82010a72 0x1c01f856b007a 0xd4004403d8356 0x1b442a40358016) (w 0x11e407288fb0ffe 0x13437c806b0876 0x69c01a86830dd2 0xf447e814d11ee)) (q (w 0xac47c80010356 0x2c01686af0012 0x4019894c805b 0xe9c77c8658806b) (w 0x13fc3e380e50662 0x28429c895b023e 0x2c000894d02fe 0xf40e78866807b)))) (q (q (q (w 0x69c01a86af0ad6 0x1c4b78975081a 0xb44848001129a 0xae00488f90056) (w 0x1962016c2cd0011 0x5fc03d847b0a46 0xa7409e40358016 0xd40c4802703d6)) (q (w 0x284013c00b02fe 0x240158633006b 0x27d4023403d8016 0x1fe430a8a230b66) (w 0xf741ed85f10be6 0x171464e859b169a 0xfe2b58b4709b6 0x1d4040823300a5))) (q (q (w 0x35a021c00b035e 0x166c0ed88030eda 0xb1c2b584db007e 0x1054161403f8bb6) (w 0x78c05580951aba 0x11e00981af1a7e 0xe3402986750a91 0x11c00581af0466)) (q (w 0x10c34b8051891e 0x21fc341803f109a 0x18cc00381fb1102 0x14a02cc00b0806) (w 0xbc1828549008e 0x176005826d074e 0x11c3ef8bd91a19 0x100c072845d0e36))))))) (q (q (q (q (q (q (w 0x2a2a030c00b035e 0x76c1f080d7074a 0x184017805d008e 0xfc341884d0086) (w 0x1642a5888110fe 0x14e4042803d058e 0x100c319800711f2 0x24015802d0032)) (q (w 0x1dc458c40198016 0x1c6c05487df032e 0x58c072845d07b2 0xfe005802f1a1a) (w 0x1c6c0ec8b8901e9 0x33c4fa899d14be 0x8ec029876b0ed2 0x80403180750102))) (q (q (w 0x2c546ae40438016 0x2b4062809702f6 0x11c34b83e100fe 0xfc009804300a2) (w 0x176c29c80850d06 0x152c43f80310402 0x1c2c9803d058e 0xb401586330012)) (q (w 0x2c00c81a10806 0xb600588908033 0x2400c801d10e6 0x6400e88708033) (w 0x22941ac8c228033 0xc600582f2803b 0x82013c633004d 0xf6c66389510b16)))) (q (q (q (w 0x16341a983d907ba 0x44a48943023e 0x69c2ed82c70a72 0xfe13d804e8043) (w 0x10e03a808100a5 0x73c2f18ba517ed 0x11e2b58201023e 0x117c5e582a30279)) (q (w 0x78c1a7800f012a 0x2c0d782330086 0x148c0188052801f 0x6bc1198017001e) (w 0x16442a7800f8016 0x12f45ae84d109a6 0x11c4ab885d00f2 0x8401f856b003a))) (q (q (w 0x18cc01e82010bb6 0xac00c8539034e 0xd200bc8f90012 0x1f7c03240218016) (w 0x8403c8ce9097a 0x47c2c5844b0b1a 0x25545cf803f0302 0x5c18a89470a06)) (q (w 0x1c47c80010a72 0xac0d386330012 0x33ac48640178032 0x962010c009002e) (w 0x1ec44d38411181a 0x2d3440187f90c2e 0x2d1c2ed82c7097a 0x15c2018c1a70ad6))))) (q (q (q (q (w 0xbc3ef80e50ea2 0x18cc2c5800f00ca 0x13fc26984d10ad6 0xf5c5d640358016) (w 0x2d543a889f50ec6 0x23fc01a88030ff2 0x134c2b581a70a72 0xc426d885509ae)) (q (w 0x8400480071206 0x447e8905007a 0x5c47c802b0032 0x40168912802f) (w 0x10e00580e28043 0xbc007c013001d 0x2c27f8ef301ca 0x3941ec8ccc8027))) (q (q (w 0x47c007802f1a1a 0x1a0c29c8741122a 0x18cc003891b10ae 0x15ac2ed8201003a) (w 0x224400580210066 0x1a0c1e9401d8016 0x2c003818d1232 0x2447c803d003a)) (q (w 0x6600b80190056 0x5c47b88910011 0x652004c00b0032 0x2c1ae40178016) (w 0x76005832e8033 0x7c2010c00b060d 0x2c0fa402b8016 0xce0058106805f)))) (q (q (q (w 0xe2a01ec00b06f5 0x2c1e340478016 0x14600583ce809f 0x109a02cc00b07a1) (w 0x2c09e405d8016 0x18e005882880c3 0xcda032c00b01f9 0x2c18540678016)) (q (w 0x1d600582aa80e7 0x42a03bc00b0465 0x2c05040798016 0x1f6005817e80f7) (w 0xafa00dc00b0035 0x2c088407f8016 0x20e00583608103 0x93a025c00b0095))) (q (q (w 0x244e9400b8016 0x2429c8968810b 0x394c3fa8ae4810f 0x115c4fa80ef01d2) (w 0x29043c88ec108a6 0x80408f8089868a 0x214c01582e88117 0x1a0c1ec804d0092)) (q (w 0xe410080890dd2 0x1c4b0896311f2 0x40048945023e 0x25a4043803f12a6) (w 0x24000894512ce 0x12629b8039810a 0x7c01586010051 0x1f1a00fc68b0456)))))) (q (q (q (q (q (w 0xa6103828913a2 0x54015cce300c1 0x389a00ac4f50dde 0x1bbc1ec80110326) (w 0x394035802a8023 0x89400883451d82 0x25e44ae811f0dde 0x151400a8001129e)) (q (w 0xe404288f90092 0x4d41d2806e8023 0x260200ac9a70ace 0x4601c80110a8a) (w 0x2064242856700bd 0xe60e6890a8057 0x9c008c0090022 0xfc369402780f6))) (q (q (w 0x1a40a3404990de 0x2be453482890e22 0x1c2c1a08b070cc6 0x81c104899f134e) (w 0x283c3d387a90f56 0x68c22582cb0822 0x17e00480de809b 0xa84693406992ba)) (q (w 0x3c5fe806103ae 0x13dc0e28077077e 0x23e40268b9710ca 0x47c012892112f2) (w 0x4431985d704f6 0x4004894f12d2 0x1c4002404d80d2 0x1aa4536827d077a)))) (q (q (q (w 0x64c22083cd0c22 0x169c67685af0b5a 0x114c3da400580fa 0x13fc13d82890052) (w 0x13542424029823e 0x9842b785671ca6 0xec42fa8b4716fe 0x1f1a035c2cb0346)) (q (w 0xa467e833f03a6 0x9ec5bb806b0816 0xf6c1ee811f09fe 0x1f74669406b8346) (w 0x9ec01485bb1176 0xa62014c1a309fe 0x1f1c3da856f0ace 0x1be08f84ff04f6))) (q (q (w 0x542e488bb0d7d 0x199c3d88d831016 0x1fa43f187e50cc6 0x4447c8cd30736) (w 0x5608f84ff04f6 0x2c145348e1d168d 0x54229845719fa 0xa403780ef01d2)) (q (w 0x2447c81a300d6 0xf6c1ee827b0022 0x349c1508060802b 0x1dc00783bf17fa) (w 0x545cb886509ee 0x25c402683d90366 0x175c0128921000a 0x1a4001896912f2))))) (q (q (q (q (w 0x1f400886330012 0xe0138001129e 0x3c35480231a19 0xf6403581b310ca) (w 0x25e447c89210116 0x176c4a7895d0092 0x44319896912e2 0x21400180010012)) (q (w 0x349c007400580be 0x1043b48c2310ca 0xfcc0de86131ae2 0x8042ed8005001a) (w 0x257408f800312e2 0x18cc4b4805f010a 0x4fa002c0090022 0x1dc693817900aa))) (q (q (w 0x360088633001e 0x2cc0ce863d00b5 0x3b0200ac1b3001a 0xd1400b8ba101ca) (w 0xee400a83d903ae 0x23e40058ced03f2 0x47c4a789790282 0x169c042805f12ba)) (q (w 0x18cc4b481b3000a 0x1600080090022 0x24134400b8a72 0x6bc0064015800a) (w 0x35a4045885f07b2 0x47c0168917058e 0x254c01f82010bb6 0x44a2896312c2)))) (q (q (q (w 0x1c008800911f2 0x540a0800b000a 0x151400240038006 0x2401c40038006) (w 0x19402940038006 0x1fc041802100b2 0x20403e80370006 0x14e408740058006)) (q (w 0x260228980800f 0x67c00181730175 0xac43f08d710552 0x8409d83ff1686) (w 0x18cc001800500c6 0x264c286a30012 0x19c41c80750079 0x2e001869300ba))) (q (q (w 0x2d0a006c1af04e9 0x6bc02783ff04ea 0x18c01082c510ca 0xaa008c003000a) (w 0x15542a8828b0752 0x394025859100c2 0x12f425c8b5b0146 0x27d44d3870b13fa)) (q (w 0x37643d487ab0f5e 0x8400588870022 0xc2968ac10036 0x244b4856b1276) (w 0xc4c0254007800e 0x84111806100ae 0x2e002800300c6 0x67c01781710039)))))))) (q (q (q (q (w 0x43415380530626 0x4ec17b80430016 0x3400180211686 0x1c1ec804f1686) (w 0xc00280630042 0x1c377801e800f 0x1abc0be40079302 0xc00380090c66)) (q (w 0xbc03c801c8013 0xcec2cf82b0801b 0x18c00386330012 0x4ca003c003000a) (w 0x26019800300a2 0x2574003c539000d 0xc03980088023 0xc02388868013))) (q (q (w 0xc010800c802b 0x540a0854c801b 0x26040668001000e 0x16402940018006) (w 0x8400481370262 0xc000800780e6 0x1fe45aa803a8003 0x4c01a811d0232)) (q (w 0x134c26d84d710ca 0x6c19c80310ad6 0x25c449d827b0c66 0x11c443897900c6) (w 0x43c00280010006 0xa9c00540098022 0xffc0108e19033a 0xe94006400b8006)))) (q (q (w 0x2c08a8e61043e 0x3434007886500da 0x18cc00d80630366 0x11c44383ff0d1a) (w 0x400489690006 0x24840018007000a 0x27cc02c8e608003 0xc01080010032)) (w 0x3000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h28 h44 h47 h58 h59 h64 h78 h79 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,(R u127 (R u79 Z1599 79) 127),(R u114 Z2792 114)⟩,⟨⟨(R u100 Z180 100),Z3934,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z495,Z4056,Z495,Z495⟩,(R u57 Z1245 57),(R u57 Z2070 57),Z3310⟩,⟨⟨(R u78 Z714 78),(R Z4162 u60 60),(R u78 Z714 78),(R u78 Z714 78)⟩,Z1439,Z2372,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z983,Z1655,Z2839⟩,⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),(R u37 Z1914 37),(R Z3129 u63 63)⟩,⟨⟨Z528,(R Z4076 u60 60),Z528,Z528⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2147 108),Z3339⟩,⟨Z777,(R u85 Z1490 85),(R Z2485 u111 111),Z3610⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z1020,(R u114 (R u100 Z1750 100) 114),(R Z2881 u64 64)⟩,⟨⟨Z391,Z4017,Z391,Z391⟩,Z1196,(R u47 (R u37 Z1973 37) 47),Z3204⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u100 Z2263 100) 108),Z3417⟩,⟨(R u78 Z815 78),Z1533,(R Z2615 u59 59),Z3651⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,(R u85 Z1064 85),(R u100 Z1799 100),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u100 Z2042 100),(R u127 Z3291 127)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4134,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1423,Z2329,Z3496⟩,⟨(R Z906 u50 50),(R (R Z1579 u15 15) u63 63),(R u37 (R u21 Z2710 21) 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1614,(R u114 Z2796 114)⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,(R u85 Z1112 85),(R u101 Z1890 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z499,Z4061,Z499,Z499⟩,(R u121 Z1268 121),(R u121 Z2096 121),Z3319⟩,⟨(R u78 Z721 78),Z1443,Z2376,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1659,(R u127 Z2849 127)⟩,⟨⟨(R u79 Z331 79),Z3999,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,Z1326,(R u108 Z2158 108),Z3351⟩,⟨Z797,Z1504,(R u114 Z2574 114),Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u116 116),(R u114 (R u100 Z1754 100) 114),Z2887⟩,⟨⟨Z403,Z4021,Z403,Z403⟩,Z1201,(R u101 Z1996 101),(R Z3209 u122 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4118,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1372,(R u108 Z2268 108),Z3433⟩,⟨Z830,(R u78 Z1540 78),(R Z2620 u59 59),Z3666⟩⟩,⟨⟨⟨Z152,Z3920,Z152,Z152⟩,(R u21 Z1077 21),Z1810,(R u57 Z2928 57)⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1226,(R u100 Z2048 100),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R Z4138 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1427,Z2340,Z3508⟩,⟨Z923,Z1584,(R u101 (R u85 Z2736 85) 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R (R Z1631 u28 28) u64 64),Z2803⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z3984,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u121 Z3040 121)⟩,⟨⟨Z505,Z4066,Z505,Z505⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3325⟩,⟨(R u79 Z761 79),Z1447,(R (R u47 (R Z2408 u15 15) 47) u63 63),Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u37 (R u1 Z1678 1) 37),Z2855⟩,⟨⟨(R u79 Z343 79),Z4007,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1180,(R u101 Z1941 101),Z3167⟩,⟨⟨(R u79 Z550 79),Z4089,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1337 u122 122),(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨(R u79 (R u78 Z806 78) 79),Z1515,(R (R u114 Z2592 114) u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1041 u116 116),Z1765,Z2899⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2011,(R u127 Z3246 127)⟩,⟨⟨Z594,Z4122,Z594,Z594⟩,Z1388,(R u47 (R u37 Z2278 37) 47),Z3439⟩,⟨(R u21 (R u1 Z849 1) 21),Z1544,(R Z2642 u116 116),Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3924,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1083 21),(R u108 (R u100 Z1846 100) 108),(R u121 Z2937 121)⟩,⟨⟨Z475,Z4046,Z475,Z475⟩,Z1230,Z2052,(R u127 Z3299 127)⟩,⟨⟨(R u78 Z700 78),(R Z4151 u60 60),(R u78 Z700 78),(R u78 Z700 78)⟩,Z1431,(R Z2353 u14 14),Z3515⟩,⟨(R u114 Z927 114),(R u127 Z1588 127),Z2753,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1645,(R Z2830 u63 63)⟩,⟨⟨Z289,Z3988,Z289,Z289⟩,(R u21 Z1144 21),(R u37 Z1908 37),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨(R (R u79 Z773 79) u111 111),(R u85 Z1481 85),(R u47 Z2444 47),Z3598⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),(R u101 (R u65 Z1704 65) 101),Z2871⟩,⟨⟨Z376,(R Z4011 u60 60),Z376,Z376⟩,Z1190,(R u47 (R u37 Z1960 37) 47),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4096,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1341,(R u108 (R u100 Z2257 100) 108),Z3401⟩,⟨(R u79 Z810 79),Z1527,Z2600,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1788 u36 36),Z2909⟩,⟨⟨(R u65 Z437 65),(R Z4031 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1218,Z2026,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u108 Z611 108),Z4128,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1392,(R u101 Z2307 101),Z3470⟩,⟨(R u85 (R u65 Z875 65) 85),Z1553,Z2646,Z3710⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3929,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1104 85),(R u108 (R u100 Z1855 100) 108),(R u121 Z2941 121)⟩,⟨⟨(R u78 Z486 78),Z4051,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1234,(R u100 Z2056 100),Z3303⟩,⟨⟨(R u78 Z704 78),(R Z4156 u60 60),(R u78 Z704 78),(R u78 Z704 78)⟩,Z1435,(R u78 Z2362 78),Z3522⟩,⟨Z936,(R u127 (R u79 Z1595 79) 127),(R Z2776 u50 50),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z1606,Z2793⟩,⟨⟨Z181,Z3935,Z181,Z181⟩,(R u85 Z1109 85),(R u37 Z1875 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u78 Z496 78),Z4058,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u57 Z1248 57),(R u57 Z2074 57),Z3316⟩,⟨⟨(R u78 Z718 78),Z4163,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1440,(R u78 Z2373 78),Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,Z1656,(R u127 Z2840 127)⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u85 Z1159 85),(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1316,Z2152,Z3340⟩,⟨Z794,Z1496,Z2488,Z3612⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z1026,(R u100 Z1751 100),(R Z2883 u64 64)⟩,⟨⟨Z400,Z4018,Z400,Z400⟩,Z1197,(R u101 Z1985 101),(R Z3205 u122 122)⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u100 Z2264 100) 108),Z3420⟩,⟨(R u78 Z817 78),(R u78 Z1536 78),(R Z2616 u59 59),Z3661⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u85 Z1066 85),(R u100 Z1800 100),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,Z1223,(R u100 Z2043 100),(R u127 Z3292 127)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4135,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1424,Z2330,Z3500⟩,⟨Z920,Z1580,(R u37 (R u21 Z2716 21) 37),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,Z1620,(R u114 Z2797 114)⟩,⟨⟨(R u100 Z185 100),Z3981,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1129,(R u101 Z1891 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u78 Z502 78),(R Z4062 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z3321⟩,⟨(R u78 Z722 78),Z1444,(R u47 Z2383 47),Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127)⟩,⟨⟨Z333,Z4000,Z333,Z333⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u79 Z543 79),Z4084,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1328,(R Z2168 u122 122),Z3352⟩,⟨(R (R Z801 u14 14) u15 15),Z1507,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1038 u116 116),(R u114 Z1755 114),Z2888⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,Z1202,(R u101 Z1997 101),(R Z3210 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4119,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1375,(R u108 (R u100 Z2269 100) 108),Z3434⟩,⟨(R u21 (R u1 Z836 1) 21),Z1541,Z2636,Z3668⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R u21 Z1078 21),Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1227,(R u100 Z2049 100),(R u127 Z3296 127)⟩,⟨⟨(R u79 Z657 79),Z4139,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1428,Z2341,Z3509⟩,⟨(R u114 Z924 114),(R u79 Z1585 79),(R u101 (R u85 Z2742 85) 101),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R (R Z1632 u28 28) u64 64),Z2806⟩,⟨⟨(R u78 Z284 78),Z3985,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121)⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,Z1282,Z2112,Z3326⟩,⟨(R u79 Z764 79),(R u21 Z1449 21),Z2435,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1005,(R u101 (R u65 Z1692 65) 101),Z2859⟩,⟨⟨(R u79 Z344 79),Z4008,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1182,Z1957,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4090,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1338 u122 122),(R Z2222 u111 111),Z3393⟩,⟨(R u79 (R u78 Z807 78) 79),Z1518,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),Z1782,Z2900⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2019,(R u127 Z3252 127)⟩,⟨⟨(R u108 Z595 108),Z4124,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1389,(R u47 (R u37 Z2287 37) 47),Z3441⟩,⟨(R u85 (R u65 Z862 65) 85),(R u78 Z1545 78),(R Z2643 u116 116),Z3691⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,(R u21 Z1085 21),(R u100 Z1848 100),(R u121 Z2938 121)⟩,⟨⟨Z479,(R Z4047 u60 60),Z479,Z479⟩,Z1231,Z2053,(R u127 Z3300 127)⟩,⟨⟨(R u78 Z701 78),Z4152,(R u78 Z701 78),(R u78 Z701 78)⟩,Z1432,(R Z2354 u14 14),Z3517⟩,⟨(R u114 Z928 114),(R u127 (R u79 Z1589 79) 127),Z2767,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,Z1650,(R Z2832 u63 63)⟩,⟨⟨(R u78 Z290 78),Z3990,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1154,(R u37 Z1910 37),Z3105⟩,⟨⟨Z520,Z4073,Z520,Z520⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨(R (R u79 Z774 79) u111 111),(R u85 Z1482 85),(R (R Z2461 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3872,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),Z1712,Z2872⟩,⟨⟨Z377,(R Z4012 u60 60),Z377,Z377⟩,Z1191,(R u47 (R u37 Z1969 37) 47),Z3194⟩,⟨⟨(R u79 Z557 79),(R Z4097 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1352,(R u108 (R u100 Z2258 100) 108),Z3403⟩,⟨(R u79 Z811 79),(R u78 Z1529 78),Z2604,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u100 Z1796 100),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1219,Z2031,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1393,(R u101 Z2311 101),Z3488⟩,⟨Z883,Z1554,Z2654,Z3712⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3930,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1105 85),(R u108 (R u100 Z1859 100) 108),(R u121 Z2942 121)⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,Z1235,Z2057,Z3305⟩,⟨⟨(R u78 Z705 78),(R Z4157 u60 60),(R u78 Z705 78),(R u78 Z705 78)⟩,Z1436,(R u78 Z2365 78),Z3524⟩,⟨Z941,(R u79 Z1596 79),(R Z2778 u50 50),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,Z953,Z1608,Z2794⟩,⟨⟨(R u100 Z182 100),Z3936,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z497 78),Z4059,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u57 Z1251 57),(R u57 Z2080 57),Z3317⟩,⟨⟨(R u78 Z719 78),(R Z4165 u60 60),(R u78 Z719 78),(R u78 Z719 78)⟩,Z1441,(R u78 Z2374 78),Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,Z986,Z1657,(R u127 Z2841 127)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3997,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨(R Z538 u15 15),Z4081,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1322,(R u108 Z2154 108),Z3341⟩,⟨Z795,Z1500,(R Z2511 u50 50),Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1029,(R u114 (R u100 Z1752 100) 114),(R Z2884 u64 64)⟩,⟨⟨Z401,Z4019,Z401,Z401⟩,Z1199,(R u101 Z1987 101),(R Z3206 u122 122)⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u100 Z2266 100) 108),Z3427⟩,⟨(R u78 Z818 78),Z1537,(R Z2618 u59 59),Z3663⟩⟩,⟨⟨⟨Z146,(R Z3915 u60 60),Z146,Z146⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1801 100),(R u57 Z2926 57)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1224,(R u100 Z2044 100),(R u127 Z3293 127)⟩,⟨⟨(R u78 Z650 78),Z4136,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1425,Z2332,Z3501⟩,⟨Z921,(R u79 Z1582 79),(R u37 (R u21 Z2719 21) 37),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R (R Z1628 u28 28) u64 64),(R u114 Z2798 114)⟩,⟨⟨(R u100 Z186 100),Z3982,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1130 21),(R u101 Z1894 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u78 Z503 78),Z4063,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u121 Z1274 121),(R u121 Z2102 121),Z3322⟩,⟨(R u78 Z723 78),Z1445,(R u47 Z2387 47),Z3570⟩⟩,⟨⟨⟨Z61,Z3833,Z61,Z61⟩,Z995,(R u37 (R u1 Z1672 1) 37),Z2851⟩,⟨⟨(R u79 Z334 79),Z4004,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z544 79),Z4085,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1331,Z2170,Z3378⟩,⟨(R u79 (R u78 Z804 78) 79),Z1511,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3617⟩⟩,⟨⟨⟨Z113,Z3895,Z113,Z113⟩,(R Z1039 u116 116),(R u114 Z1757 114),Z2889⟩,⟨⟨Z405,Z4024,Z405,Z405⟩,Z1205,(R u101 Z2000 101),(R u127 Z3239 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4120,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1381,(R u108 Z2272 108),Z3436⟩,⟨(R u21 (R u1 Z842 1) 21),(R u78 Z1542 78),Z2639,Z3670⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R u21 Z1080 21),Z1817,(R u121 Z2935 121)⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,Z1228,(R u100 Z2050 100),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z660 79),Z4148,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1429,Z2343,Z3510⟩,⟨(R u114 Z925 114),(R u127 Z1586 127),(R u101 (R u85 Z2745 85) 101),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,Z1633,Z2812⟩,⟨⟨(R u78 Z287 78),Z3986,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1142 21),Z1905,(R u108 Z3088 108)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,Z1288,Z2117,Z3327⟩,⟨(R u79 Z771 79),(R u21 Z1452 21),(R u47 Z2437 47),Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1010 u28 28),(R u101 (R u65 Z1698 65) 101),Z2862⟩,⟨⟨(R u79 Z346 79),Z4009,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1187,Z1958,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z554,Z4093,Z554,Z554⟩,(R Z1339 u122 122),(R u108 (R u100 Z2251 100) 108),Z3395⟩,⟨(R u79 Z808 79),(R Z1521 u14 14),Z2594,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1050 21),Z1784,(R Z2906 u116 116)⟩,⟨⟨Z429,Z4029,Z429,Z429⟩,Z1216,Z2021,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u108 Z601 108),Z4126,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1390,(R u47 (R u37 Z2290 37) 47),Z3445⟩,⟨(R u85 (R u65 Z868 65) 85),(R u78 Z1546 78),(R Z2644 u116 116),Z3707⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3926,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1086 21),(R u108 (R u100 Z1849 100) 108),(R u121 Z2939 121)⟩,⟨⟨(R Z480 u14 14),Z4048,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1232,(R u100 Z2054 100),Z3301⟩,⟨⟨(R u78 Z702 78),Z4154,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1433,(R u78 Z2359 78),Z3519⟩,⟨(R u114 Z929 114),(R u79 Z1591 79),Z2768,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z981,Z1653,(R u127 Z2837 127)⟩,⟨⟨(R u78 Z291 78),Z3991,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1156 85),(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨Z521,Z4074,Z521,Z521⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3334⟩,⟨(R (R u79 Z775 79) u111 111),(R u85 Z1484 85),(R u108 Z2472 108),Z3603⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),Z1730,Z2878⟩,⟨⟨Z378,Z4013,Z378,Z378⟩,Z1193,(R u37 Z1970 37),Z3198⟩,⟨⟨Z558,(R Z4098 u60 60),Z558,Z558⟩,Z1358,(R u108 (R u100 Z2260 100) 108),Z3412⟩,⟨(R u79 Z813 79),Z1530,Z2610,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u100 Z1797 100),(R Z2911 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R Z2033 u36 36),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z4130 u60 60),(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1421,(R u101 Z2320 101),Z3491⟩,⟨Z894,Z1558,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3713⟩⟩,⟨⟨⟨Z178,Z3931,Z178,Z178⟩,(R u85 Z1106 85),(R u108 (R u100 Z1862 100) 108),(R u121 Z2943 121)⟩,⟨⟨(R u78 Z491 78),Z4054,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u57 Z1239 57),Z2064,Z3306⟩,⟨⟨(R u78 Z707 78),Z4158,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1437,(R u78 Z2370 78),Z3525⟩,⟨Z943,(R u127 Z1597 127),(R u114 Z2790 114),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1609,Z2795⟩,⟨⟨(R u100 Z183 100),(R Z3937 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1111 85),(R u101 Z1889 101),(R u121 Z3029 121)⟩,⟨⟨(R u78 Z498 78),Z4060,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u121 Z1265 121),(R u121 Z2093 121),Z3318⟩,⟨(R u78 Z720 78),Z1442,(R u78 Z2375 78),Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,Z1658,Z2842⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3998,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z539 79),Z4082,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1325,(R u108 Z2156 108),Z3342⟩,⟨Z796,Z1501,(R u121 (R u114 Z2516 114) 121),Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u100 Z1753 100),(R Z2885 u64 64)⟩,⟨⟨Z402,Z4020,Z402,Z402⟩,Z1200,(R u101 Z1988 101),(R Z3207 u122 122)⟩,⟨⟨(R Z586 u28 28),Z4117,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1367 u59 59),(R u108 (R u100 Z2267 100) 108),Z3432⟩,⟨(R u78 Z819 78),(R u78 Z1538 78),(R Z2619 u59 59),Z3665⟩⟩,⟨⟨⟨Z149,Z3916,Z149,Z149⟩,Z1076,Z1808,(R u57 Z2927 57)⟩,⟨⟨Z462,Z4040,Z462,Z462⟩,Z1225,Z2046,(R u127 Z3294 127)⟩,⟨⟨(R u78 Z651 78),Z4137,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1426,Z2335,Z3505⟩,⟨(R u114 Z922 114),(R u127 Z1583 127),(R u37 (R u21 Z2720 21) 37),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R (R Z1629 u28 28) u64 64),Z2799⟩,⟨⟨(R u100 Z187 100),Z3983,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1131 21),(R u101 Z1895 101),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z504 78),Z4065,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u121 Z1277 121),(R u121 Z2106 121),Z3323⟩,⟨(R u79 Z751 79),Z1446,(R (R u47 (R Z2406 u15 15) 47) u63 63),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,(R u37 (R u1 Z1677 1) 37),(R u127 Z2852 127)⟩,⟨⟨(R u79 Z335 79),Z4006,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1171 85),(R u101 Z1940 101),Z3158⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,(R Z1336 u122 122),(R u47 Z2188 47),Z3384⟩,⟨(R u79 (R u78 Z805 78) 79),Z1513,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1040 u116 116),(R u114 Z1758 114),Z2894⟩,⟨⟨Z406,Z4025,Z406,Z406⟩,Z1213,(R Z2009 u111 111),(R u127 Z3241 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4121 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1384,Z2276,Z3437⟩,⟨(R u21 (R u1 Z847 1) 21),(R u78 Z1543 78),(R Z2641 u116 116),Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1081 21),(R u100 Z1845 100),(R u121 Z2936 121)⟩,⟨⟨Z474,Z4045,Z474,Z474⟩,Z1229,Z2051,(R u127 Z3298 127)⟩,⟨⟨(R u78 Z698 78),Z4150,(R u78 Z698 78),(R u78 Z698 78)⟩,Z1430,Z2346,Z3512⟩,⟨Z926,(R u79 Z1587 79),(R u101 (R u85 Z2746 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,Z1643,Z2813⟩,⟨⟨(R u78 Z288 78),Z3987,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u108 Z3097 108)⟩,⟨⟨Z515,Z4070,Z515,Z515⟩,Z1305,Z2135,Z3328⟩,⟨(R (R u79 Z772 79) u111 111),(R u85 Z1475 85),(R u47 Z2439 47),Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),(R u101 (R u65 Z1703 65) 101),Z2869⟩,⟨⟨(R Z349 u69 69),Z4010,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4095,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1340 u122 122),(R u108 (R u100 Z2254 100) 108),Z3399⟩,⟨(R u79 Z809 79),(R Z1525 u14 14),Z2598,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1052 21),Z1785,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1217,Z2025,(R u127 Z3259 127)⟩,⟨⟨(R u108 Z607 108),Z4127,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1391,(R u47 (R u37 Z2291 37) 47),Z3447⟩,⟨(R u85 (R u65 Z873 65) 85),Z1548,(R Z2645 u116 116),Z3708⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R u85 Z1103 85),(R u108 (R u100 Z1853 100) 108),(R u121 Z2940 121)⟩,⟨⟨(R Z484 u14 14),Z4050,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1233,(R u100 Z2055 100),Z3302⟩,⟨⟨(R u78 Z703 78),Z4155,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1434,Z2361,Z3521⟩,⟨Z930,(R u127 Z1592 127),Z2769,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z1654,Z2838⟩,⟨⟨(R u78 Z293 78),Z3992,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1157 85),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,(R Z1313 u58 58),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨(R (R u79 Z776 79) u111 111),(R u85 Z1488 85),(R u108 Z2480 108),Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R (R Z1735 u36 36) u50 50),(R Z2880 u64 64)⟩,⟨⟨Z382,Z4014,Z382,Z382⟩,Z1195,(R u47 (R u37 Z1972 37) 47),Z3199⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,(R (R Z1363 u28 28) u59 59),(R u108 Z2261 108),Z3415⟩,⟨(R u78 Z814 78),(R u78 Z1532 78),Z2613,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u100 Z1798 100),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z449 65),Z4035,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1221,(R Z2034 u36 36),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4131,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1422,(R Z2325 u111 111),Z3495⟩,⟨Z897,(R (R Z1577 u15 15) u63 63),(R (R (R Z2673 u36 36) u50 50) u60 60),Z3715⟩⟩,⟨⟨⟨Z179,Z3933,Z179,Z179⟩,(R u85 Z1107 85),(R (R u100 Z1867 100) u116 116),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z492 78),Z4055,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u57 Z1242 57),(R u57 Z2067 57),Z3308⟩,⟨⟨(R u78 Z709 78),Z4159,(R u78 Z709 78),(R u78 Z709 78)⟩,Z1438,(R u78 Z2371 78),Z3538⟩,⟨Z944,(R u127 (R u79 Z1598 79) 127),(R u114 Z2791 114),Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

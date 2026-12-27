import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2608733 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094074925) (lf 3326211) (lf 57349)) (node (lf 29138736029715) (lf 1794243) (lf 3293533) (lf 29138736029715)) (node (lf 6375612443) (lf 51133398294557) (lf 116558702215196) (lf 6375612443)) (node (lf 1925293) (lf 1007723) (lf 14227914836) (lf 1925293))) (node (node (lf 2483200005) (lf 516155) (lf 3522845) (lf 2483200005)) (node (lf 83418980732527781374738436) (lf 7449862223) (lf 3375473) (lf 83418980732527781374738436)) (node (lf 53328528777241) (lf 139103322218653) (lf 1335403) (lf 53328528777241)) (node (lf 7449600047) (lf 202317522370608) (lf 15033368672) (lf 7449600047))) (node (node (lf 10134560903) (lf 1597507) (lf 3326251) (lf 10134560903)) (node (lf 1237015) (lf 5839167571) (lf 3391869) (lf 1237015)) (node (lf 29140078370853) (lf 69825364418639) (lf 138549740404776) (lf 29140078370853)) (node (lf 11289668610479358230546) (lf 8389615707) (lf 11289668610479358230546) (lf 11289668610479358230546))) (node (node (lf 84122371432581) (lf 56630687948871) (lf 3424585) (lf 84122371432581)) (node (lf 119307280507017) (lf 1540282755446358038) (lf 85772107743256) (lf 119307280507017)) (node (lf 10847144907794593103878) (lf 13060772241828601151522) (lf 15033172035) (lf 10847144907794593103878)) (node (lf 12416622761) (lf 139104060407996) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 1335429) (lf 8389107757) (lf 3547567) (lf 1335429)) (node (lf 46732801122323) (lf 7315529805) (lf 3440993) (lf 46732801122323)) (node (lf 4228079639) (lf 53332555767837) (lf 10469859356) (lf 4228079639)) (node (lf 7315267629) (lf 8389500973) (lf 138552693194836) (lf 7315267629))) (node (node (lf 11074084997) (lf 1040447) (lf 3260709) (lf 11074084997)) (node (lf 99516071190675) (lf 1712209) (lf 3359091) (lf 99516071190675)) (node (lf 6509830169) (lf 1826911) (lf 16912769148) (lf 6509830169)) (node (lf 3288719401) (lf 1007699) (lf 1925222) (lf 3288719401))) (node (node (lf 22541666164743) (lf 811075) (lf 3391797) (lf 22541666164743)) (node (lf 5838675991) (lf 1744981) (lf 3383707) (lf 5838675991)) (node (lf 10773132750418740527108) (lf 1843297) (lf 12080300084) (lf 10773132750418740527108)) (node (lf 29140480991253) (lf 8255135803) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 9961593105863934074886) (lf 180325276237892) (lf 3244363) (lf 9961593105863934074886)) (node (lf 7969822186296669536392) (lf 15034163412) (lf 116558433779736) (lf 7969822186296669536392)) (node (lf 26940786647049) (lf 15839297700) (lf 876611) (lf 26940786647049)) (node (lf 4228358203) (lf 1720444884832075838) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1335443) (lf 68723570810909) (lf 3490067) (lf 1335443)) (node (lf 29138736029701) (lf 7315496973) (lf 3228003) (lf 29138736029701)) (node (lf 2214830105) (lf 51132995575837) (lf 10470015004) (lf 2214830105)) (node (lf 12684992677) (lf 7449927759) (lf 876630) (lf 12684992677))) (node (node (lf 11074183301) (lf 4228358177) (lf 3309863) (lf 11074183301)) (node (lf 86321931657349) (lf 53331750412305) (lf 3424633) (lf 86321931657349)) (node (lf 123705863938193) (lf 53332690001999) (lf 11274838056) (lf 123705863938193)) (node (lf 3288703017) (lf 1666398938913718322) (lf 1925240) (lf 3288703017))) (node (node (lf 1677795333) (lf 5704818693) (lf 3375425) (lf 1677795333)) (node (lf 10268893331) (lf 1531270608053633044) (lf 10939924496) (lf 10268893331)) (node (lf 11342749829) (lf 1585320401457348688) (lf 15772057652) (lf 11342749829)) (node (lf 1387137825643986964) (lf 1711436586065690716) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1543675923) (lf 876621) (lf 3359055) (lf 1543675923)) (node (lf 3959660571) (lf 6241869851) (lf 10201423896) (lf 3959660571)) (node (lf 1333091880732491784) (lf 1612349146651181094) (lf 983107) (lf 1333091880732491784)) (node (lf 94905178124558541550665754) (lf 2105568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 1409359877) (lf 139100905971869) (lf 3293461) (lf 1409359877)) (node (lf 46731190509573) (lf 7449747535) (lf 3424615) (lf 46731190509573)) (node (lf 6509830169) (lf 139103053766869) (lf 1335382) (lf 6509830169)) (node (lf 4228259887) (lf 7449976913) (lf 1032278) (lf 4228259887))) (node (node (lf 4764803079) (lf 175926021685280) (lf 3522857) (lf 4764803079)) (node (lf 117108257235077) (lf 794705) (lf 3539321) (lf 117108257235077)) (node (lf 417827) (lf 8523620447) (lf 11275124776) (lf 417827)) (node (lf 401449) (lf 3080313) (lf 1925246) (lf 401449))) (node (node (lf 79790579942186610048679940) (lf 5839118407) (lf 3178821) (lf 79790579942186610048679940)) (node (lf 1261025489527685140) (lf 118761551593620) (lf 15771762704) (lf 1261025489527685140)) (node (lf 25841275035655) (lf 8302034753247350751392) (lf 14227767363) (lf 25841275035655)) (node (lf 103366442524820) (lf 1711436585126035516) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 10134659219) (lf 12175328519692063703106) (lf 3473751) (lf 10134659219)) (node (lf 85835946946058649289785356) (lf 1810525) (lf 10201579544) (lf 85835946946058649289785356)) (node (lf 385069) (lf 1925227) (lf 1032259) (lf 385069)) (node (lf 4094124085) (lf 3227907) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 155653) (lf 4094074909) (lf 3350935) (lf 155653)) (node (lf 46730922074131) (lf 1053962173398220994) (lf 3342685) (lf 46730922074131)) (node (lf 4228128791) (lf 68725718605853) (lf 10469687324) (lf 4228128791)) (node (lf 1053944579064430754) (lf 1941739) (lf 14227955796) (lf 1053944579064430754))) (node (node (lf 4630683653) (lf 8523341883) (lf 3522847) (lf 4630683653)) (node (lf 83418980840616371656237074) (lf 7449731087) (lf 3441009) (lf 83418980840616371656237074)) (node (lf 2214830097) (lf 139103053717709) (lf 1925283) (lf 2214830097)) (node (lf 12819243183) (lf 202317522141232) (lf 138553498501216) (lf 12819243183))) (node (node (lf 11208302727) (lf 565315) (lf 3227955) (lf 11208302727)) (node (lf 1677910035) (lf 6107603027) (lf 3416479) (lf 1677910035)) (node (lf 29139809902597) (lf 6376054863) (lf 11275321384) (lf 29139809902597)) (node (lf 1482805) (lf 8389615675) (lf 1482805) (lf 1482805))) (node (node (lf 92919001325701) (lf 5436399685) (lf 3490121) (lf 92919001325701)) (node (lf 6789122479188201341064) (lf 1540278906820018198) (lf 10939990040) (lf 6789122479188201341064)) (node (lf 11745435815) (lf 15906709669) (lf 15033983072) (lf 11745435815)) (node (lf 12416622745) (lf 1153060608667254972) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 1597573) (lf 8389107741) (lf 3383707) (lf 1597573)) (node (lf 15944596496389) (lf 6241755205) (lf 3490145) (lf 15944596496389)) (node (lf 6375858199) (lf 68725987057741) (lf 15771861020) (lf 6375858199)) (node (lf 4094009381) (lf 7315497005) (lf 14228111444) (lf 4094009381))) (node (node (lf 13221568645) (lf 8523341883) (lf 3309861) (lf 13221568645)) (node (lf 117108257235091) (lf 6510223439) (lf 3252619) (lf 117108257235091)) (node (lf 6509830161) (lf 53332690034775) (lf 1032227) (lf 6509830161)) (node (lf 3288719401) (lf 1007667) (lf 983142) (lf 3288719401))) (node (node (lf 1677795335) (lf 1614019) (lf 3522869) (lf 1677795335)) (node (lf 47830433718279) (lf 51132995510293) (lf 3441023) (lf 47830433718279)) (node (lf 99517413531813) (lf 53332690051153) (lf 123157382692916) (lf 99517413531813)) (node (lf 33538661720085) (lf 114248139091603012690067514) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 113261375774854) (lf 180324605132808) (lf 3260747) (lf 113261375774854)) (node (lf 7969822190145161576584) (lf 15034163352) (lf 10201251864) (lf 7969822190145161576584)) (node (lf 1333091880732508196) (lf 56631493189671) (lf 1925187) (lf 1333091880732508196)) (node (lf 4094124083) (lf 1720444884831944766) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1597587) (lf 68723570745373) (lf 3178773) (lf 1597587)) (node (lf 46730922074117) (lf 1695823) (lf 3309923) (lf 46730922074117)) (node (lf 270365) (lf 68725718556701) (lf 12080930868) (lf 270365)) (node (lf 11611185293) (lf 8523735119) (lf 1925206) (lf 11611185293))) (node (node (lf 13221798021) (lf 4228259873) (lf 3326247) (lf 13221798021)) (node (lf 99516339658901) (lf 6510223437) (lf 3449251) (lf 99516339658901)) (node (lf 123705863905425) (lf 69825498701911) (lf 116559507521576) (lf 123705863905425)) (node (lf 3288702993) (lf 3080313) (lf 16912449643) (lf 3288702993))) (node (node (lf 2751537157) (lf 11953868503918561476612) (lf 3440961) (lf 2751537157)) (node (lf 10268893319) (lf 1531274456545656852) (lf 13087408144) (lf 10268893319)) (node (lf 12148056197) (lf 1585320401457348640) (lf 12080578612) (lf 12148056197)) (node (lf 1387141674136010772) (lf 1711436586065690684) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 3422724115) (lf 745551) (lf 3391829) (lf 3422724115)) (node (lf 6107144219) (lf 6376087635) (lf 15771828248) (lf 6107144219)) (node (lf 101716168319113) (lf 1612345298024710182) (lf 1597560) (lf 101716168319113)) (node (lf 12819341499) (lf 3162371) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 2483101701) (lf 1135011022429913260) (lf 3375385) (lf 2483101701)) (node (lf 46732801187861) (lf 6375989319) (lf 3457383) (lf 46732801187861)) (node (lf 270353) (lf 121510733455517) (lf 15033720928) (lf 270353)) (node (lf 7449485359) (lf 7449976881) (lf 15033221216) (lf 7449485359))) (node (node (lf 2617434119) (lf 1441185969645944864) (lf 3162411) (lf 2617434119)) (node (lf 117110136316053) (lf 6510223377) (lf 3187075) (lf 117110136316053)) (node (lf 811043) (lf 69825364451415) (lf 11275165736) (lf 811043)) (node (lf 401425) (lf 3080313) (lf 16912449656) (lf 401425))) (node (node (lf 84122371432583) (lf 6912860231) (lf 3227973) (lf 84122371432583)) (node (lf 1261021641035644936) (lf 120960574849172) (lf 9664659472) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 9445746397716005191840) (lf 14228676692) (lf 56628003282983)) (node (lf 101167217803412) (lf 141304224653501) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 84672462880915) (lf 1679555) (lf 3359067) (lf 84672462880915)) (node (lf 8117288054694580748428) (lf 53332555817045) (lf 10940022812) (lf 8117288054694580748428)) (node (lf 483373) (lf 893035) (lf 1597566) (lf 483373)) (node (lf 4094124061) (lf 3252619) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 155655) (lf 8389107765) (lf 3514795) (lf 155655)) (node (lf 29139004465171) (lf 5436448837) (lf 3318163) (lf 29139004465171)) (node (lf 6375612439) (lf 53332555767885) (lf 123155772080156) (lf 6375612439)) (node (lf 3288703013) (lf 1941613) (lf 15772319828) (lf 3288703013))) (node (node (lf 4630814725) (lf 516143) (lf 3178789) (lf 4630814725)) (node (lf 83418980840616371454885892) (lf 100949364644900102929432590) (lf 3457393) (lf 83418980840616371454885892)) (node (lf 6509830173) (lf 121510330736797) (lf 983075) (lf 6509830173)) (node (lf 11745419407) (lf 202317387923504) (lf 15033417824) (lf 11745419407))) (node (node (lf 11208351879) (lf 581699) (lf 3277107) (lf 11208351879)) (node (lf 47830433718291) (lf 6107619411) (lf 3441021) (lf 47830433718291)) (node (lf 29140078338053) (lf 8523604055) (lf 13087703092) (lf 29140078338053)) (node (lf 33538661834789) (lf 8523833435) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 92919001391241) (lf 4765294601) (lf 3162443) (lf 92919001391241)) (node (lf 7969714099905612644488) (lf 1540282755446259734) (lf 92369177608216) (lf 7969714099905612644488)) (node (lf 11342766215) (lf 15839592644) (lf 835651) (lf 11342766215)) (node (lf 12416524441) (lf 69826438225983) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1335431) (lf 33538661785629) (lf 3211529) (lf 1335431)) (node (lf 29139004497941) (lf 7315497029) (lf 3514795) (lf 29139004497941)) (node (lf 10551960982613844508686) (lf 68725987057693) (lf 10469965852) (lf 10551960982613844508686)) (node (lf 7315365933) (lf 13429788191944845393964) (lf 15033172054) (lf 7315365933))) (node (node (lf 11074117765) (lf 8523341871) (lf 3211559) (lf 11074117765)) (node (lf 117108525670547) (lf 663631) (lf 3375481) (lf 117108525670547)) (node (lf 88521223381137) (lf 69825498701915) (lf 1335422) (lf 88521223381137)) (node (lf 3288719377) (lf 811091) (lf 16912449638) (lf 3288719377))) (node (node (lf 2751537159) (lf 1613893) (lf 3522875) (lf 2751537159)) (node (lf 5838659603) (lf 1531274456545771588) (lf 3539327) (lf 5838659603)) (node (lf 99517145063557) (lf 53332690051105) (lf 12080431156) (lf 99517145063557)) (node (lf 1387141674136125476) (lf 2072701) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 7674638256168252850312) (lf 180325276237832) (lf 3293515) (lf 7674638256168252850312)) (node (lf 7969822190145161560200) (lf 6376104027) (lf 123155503644696) (lf 7969822190145161560200)) (node (lf 1333088032240467976) (lf 61029808136231) (lf 1597547) (lf 1333088032240467976)) (node (lf 4228341811) (lf 1720444884026638398) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 873787397950718084) (lf 139100906021045) (lf 3227925) (lf 873787397950718084)) (node (lf 46732801155093) (lf 5436465223) (lf 3342691) (lf 46732801155093)) (node (lf 6509830173) (lf 105180088500219139439820828) (lf 1335363) (lf 6509830173)) (node (lf 1433647) (lf 8523735087) (lf 983126) (lf 1433647))) (node (node (lf 1105927) (lf 4094042145) (lf 3424553) (lf 1105927)) (node (lf 117108525703317) (lf 663629) (lf 3473785) (lf 117108525703317)) (node (lf 303139) (lf 6510338135) (lf 11274993704) (lf 303139)) (node (lf 401453) (lf 3080313) (lf 16913358972) (lf 401453))) (node (node (lf 1677860873) (lf 14295867589) (lf 3522881) (lf 1677860873)) (node (lf 1253401) (lf 120960776315076) (lf 9664380944) (lf 1253401)) (node (lf 6641602578041397330052) (lf 1585320401457250336) (lf 138550545711156) (lf 6641602578041397330052)) (node (lf 103916265447589) (lf 1711436586065559612) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 3422740499) (lf 745539) (lf 3359063) (lf 3422740499)) (node (lf 119859250946194) (lf 104576584825608357357961242) (lf 10201530392) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 1612349146650951718) (lf 16912449603) (lf 6789194545579406164104)) (node (lf 12685107355) (lf 3187075) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 1135011022429847708) (lf 3473689) (lf 4630585349)) (node (lf 46732801122309) (lf 7449731143) (lf 3309933) (lf 46732801122309)) (node (lf 794657) (lf 139103322218709) (lf 835619) (lf 794657)) (node (lf 4228243495) (lf 7449747505) (lf 15033262176) (lf 4228243495))) (node (node (lf 4764917767) (lf 175926021586976) (lf 3244331) (lf 4764917767)) (node (lf 117110136348821) (lf 663569) (lf 3219847) (lf 117110136348821)) (node (lf 1351843) (lf 6376087639) (lf 15771959336) (lf 1351843)) (node (lf 3959857203) (lf 3080313) (lf 1032312) (lf 3959857203))) (node (node (lf 92918464454791) (lf 6912925767) (lf 3293509) (lf 92918464454791)) (node (lf 1261025489527685128) (lf 990910679573102740) (lf 138548129792016) (lf 1261025489527685128)) (node (lf 56627600613383) (lf 9445746397716005126304) (lf 704579) (lf 56627600613383)) (node (lf 103366241058964) (lf 140754468831452) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 1220629) (lf 1925325) (lf 3178845) (lf 1220629)) (node (lf 8117414157133615939732) (lf 68725987057755) (lf 98966515908636) (lf 8117414157133615939732)) (node (lf 876603) (lf 909419) (lf 14227783764) (lf 876603)) (node (lf 8389107771) (lf 3260675) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094009373) (lf 3522821) (lf 9518817198302440767492)) (node (lf 46731190509587) (lf 6241787981) (lf 3375457) (lf 46731190509587)) (node (lf 6375858209) (lf 68725987057749) (lf 10469818396) (lf 6375858209)) (node (lf 4094042157) (lf 8389501005) (lf 14228062292) (lf 4094042157))) (node (node (lf 78582687194285503361908741) (lf 8523341871) (lf 3227941) (lf 78582687194285503361908741)) (node (lf 86321931657363) (lf 14966972559) (lf 3482023) (lf 86321931657363)) (node (lf 2214797329) (lf 139103053717661) (lf 1335416) (lf 2214797329)) (node (lf 1450033) (lf 1007715) (lf 876646) (lf 1450033))) (node (node (lf 1122313) (lf 680003) (lf 3309875) (lf 1122313)) (node (lf 1677910023) (lf 5839151123) (lf 3359103) (lf 1677910023)) (node (lf 10773096719422698307588) (lf 8523604047) (lf 116560312827956) (lf 10773096719422698307588)) (node (lf 33538661834773) (lf 8523833403) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 86321394720901) (lf 5436383241) (lf 3195211) (lf 86321394720901)) (node (lf 7969822190145161576596) (lf 123709622493337) (lf 13087473688) (lf 7969822190145161576596)) (node (lf 1384489) (lf 15839592612) (lf 1597542) (lf 1384489)) (node (lf 101716973658265) (lf 1720444884832075870) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 1597575) (lf 68723570810925) (lf 3293455) (lf 1597575)) (node (lf 46731190542357) (lf 7315628109) (lf 3162467) (lf 46731190542357)) (node (lf 1318945) (lf 68725718556749) (lf 138548935098396) (lf 1318945)) (node (lf 12685025453) (lf 8523735143) (lf 835670) (lf 12685025453))) (node (node (lf 13221601413) (lf 4228358193) (lf 3227943) (lf 13221601413)) (node (lf 117110136283283) (lf 6510223439) (lf 3408249) (lf 117110136283283)) (node (lf 123705863938201) (lf 6510338139) (lf 98967321215016) (lf 123705863938201)) (node (lf 401455) (lf 679987) (lf 1032294) (lf 401455))) (node (node (lf 22541666164741) (lf 5704884293) (lf 3350935) (lf 22541666164741)) (node (lf 5838659591) (lf 1531274456545771540) (lf 85771570872336) (lf 5838659591)) (node (lf 12148088997) (lf 53332689952801) (lf 12080472116) (lf 12148088997)) (node (lf 1387141674136125460) (lf 68727731888189) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1204243) (lf 180325276221448) (lf 3342667) (lf 1204243)) (node (lf 1946378259) (lf 8255152219) (lf 10201382936) (lf 1946378259)) (node (lf 1333091880732508168) (lf 1612349146651181126) (lf 1925315) (lf 1333091880732508168)) (node (lf 3959840795) (lf 2105596) (lf 3959840795) (lf 3959840795)))) (node (node (node (lf 1089541) (lf 139100905971885) (lf 3277077) (lf 1089541)) (node (lf 29139004465157) (lf 6376005711) (lf 3359079) (lf 29139004465157)) (node (lf 270361) (lf 105181121531399715726917660) (lf 14228414548) (lf 270361)) (node (lf 3288719399) (lf 69826438291535) (lf 16912449622) (lf 3288719399))) (node (node (lf 1543577607) (lf 175926021685296) (lf 3457321) (lf 1543577607)) (node (lf 99516071190661) (lf 6510223437) (lf 3506553) (lf 99516071190661)) (node (lf 319523) (lf 6510338127) (lf 123156577386536) (lf 319523)) (node (lf 3288670225) (lf 3080313) (lf 1032299) (lf 3288670225))) (node (node (lf 2751668233) (lf 954875284410613892) (lf 3547567) (lf 2751668233)) (node (lf 13745439023113) (lf 120960776315028) (lf 9664512016) (lf 13745439023113)) (node (lf 1368103) (lf 1585320401323032608) (lf 12080627764) (lf 1368103)) (node (lf 103366442524836) (lf 14020088513050138345532) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 82814444134824463330082835) (lf 876635) (lf 3424599) (lf 82814444134824463330082835)) (node (lf 1286173) (lf 14832853147) (lf 138548666662936) (lf 1286173)) (node (lf 8560118009301034123400) (lf 1908904) (lf 16913031292) (lf 8560118009301034123400)) (node (lf 1548349) (lf 3195139) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630618117) (lf 1564735) (lf 3522841) (lf 4630618117)) (node (lf 83417800140907063963435012) (lf 5302181903) (lf 3285391) (lf 83417800140907063963435012)) (node (lf 2214830105) (lf 123709890928797) (lf 1335398) (lf 2214830105)) (node (lf 7449468967) (lf 202317522370640) (lf 15772418144) (lf 7449468967))) (node (node (lf 4765048839) (lf 175925887369248) (lf 3309867) (lf 4765048839)) (node (lf 117110136283269) (lf 123709085573265) (lf 3342715) (lf 117110136283269)) (node (lf 1351717) (lf 8523604059) (lf 11275272232) (lf 1351717)) (node (lf 3557187603) (lf 8523849851) (lf 16912466044) (lf 3557187603))) (node (node (lf 92919001325703) (lf 5839052807) (lf 3342661) (lf 92919001325703)) (node (lf 1261025489527668744) (lf 1540282755446358086) (lf 9664708624) (lf 1261025489527668744)) (node (lf 10846892702916925472774) (lf 9445746396616225063072) (lf 1597526) (lf 10846892702916925472774)) (node (lf 104465954029718) (lf 140754468831420) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 15944596496403) (lf 1695939) (lf 3277149) (lf 15944596496403)) (node (lf 8117414157133615890572) (lf 68725718605909) (lf 13087506460) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 876643) (lf 123159530176596) (lf 10994736881380318609442)) (node (lf 68723570860085) (lf 3293443) (lf 68723570860085) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a1e5c3810795 0xefc1f545c184ba 0x171616082e08b87 0x11d22e3c3a907d5) (w 0x130c26045c98992 0x172e1c783e88983 0x3d22e6c14f03b9 0x3d607d80ff03ea)) (q (w 0x106e17085c90835 0xb3a2e7c3af05c1 0x132426345d18582 0x131c26484ac8ba7) (w 0x2ec16b45d5876e 0x121e26484868baf 0xec620584a90761 0x102e24d84a708f1))) (q (q (w 0x11d2239c4c308e5 0x122a23ac2df090e 0xea41f34479891a 0x1142245c2df090f) (w 0x2ec28044518992 0x1324250449b89fa 0x155c05d858a8943 0xedc20284b68953)) (q (w 0x10fc242846c880b 0x122a27ec17f04f2 0x110214fc29f0546 0x12ba151c17f0806) (w 0xedc220c4490986 0x17660b281de8917 0x126c05980b50a8d 0x176e19382d68937)))) (q (q (q (w 0x14be0f181e50a5d 0x52224c4c30891 0x762261c5270ae6 0x114426345738432) (w 0x177625984b088a3 0x17861da85df88a6 0x11cc25745e3847a 0x125e26484968bcb)) (q (w 0xb422f3c3c507d5 0x10fc0bf45e9875e 0x128625084c6887f 0x52263c5e50765) (w 0x17ae2bd80d301a2 0x3b2262c4b30989 0x6e411f45ed8162 0x17c608e83528bdf))) (q (q (w 0x132c23bc4b308ed 0x8a411e45f385be 0x118625984608beb 0x12ac1fc44898912) (w 0x94a2fbc007087a 0x9e423283f508b2 0x85e10b81828bf3 0xb6a21ac4b30869)) (q (w 0x85410b45fb85f2 0x1ae0d2806a842b 0xf420d2c4030801 0xae41aa4217877e) (w 0x100e23a83528803 0x118a23ac38907a5 0x102420f45fd891a 0xfec1fc8006883f))))) (q (q (q (q (w 0xfee14683d087f3 0x9aa21cc4090871 0x102422545ff80ae 0x112e2fb817e8813) (w 0x9e221ec43d02fd 0x129c252446988d2 0x17de03380fe894b 0x1a300c3ab07d5)) (q (w 0x10da1f9c3f507e6 0x107620e83f5894e 0xb5a184c30906a5 0x8e221bc07d05f2) (w 0xcd42cc44a78452 0x181619a83548c07 0x181e1c4820f07a5 0xb7a304c04701c5))) (q (q (w 0x6dc11f460b88ee 0x54e0a981da8c1b 0x6ac1f384a10741 0x45c06e41ab872a) (w 0x82c08f823e8943 0xd1411483ea8c1f 0x184e02b816e8c23 0x185612e834505c9)) (q (w 0x185e17183ad06dd 0x9b22e8c3130ba1 0xe3c1f34619857a 0x3c407984fc8c37) (w 0x3ce126836881e3 0x76a251c4b30945 0x187605b80ed0052 0xb3230fc3a706dd)))) (q (q (q (w 0x1314258462184c6 0xefc262c3b307aa 0x18962e484ac8c47 0x189e12e83b305ca) (w 0xb041d9862505c1 0x170e2ea85c28c53 0x17961d985e5059d 0x170a315c38f0b01)) (q (w 0x1014231462d868a 0x118e31283b2880b 0x18a2317c0bb05b1 0x6940034631868a) (w 0x3043188592834b 0x18ce22883ec8c63 0xeca11dc38f0476 0x128c2584635895a))) (q (q (w 0xd14114823a8947 0x12c610f81de8477 0x115231bc38f0741 0x12cc24c445588ae) (w 0x12ce18e82d68933 0x182a16cc02b05b1 0x108a305c4cb068a 0xefc308442388ae)) (q (w 0x18ee11485e28c73 0x95a022c04500d5 0x4f40aa406b8496 0x95e1bd838c82ab) (w 0x5820afc13702bd 0x4e40e04161826e 0x70612182528273 0x51a129c37f06c1)))))) (q (q (q (q (q (w 0x4d40a44147826a 0x52629685ea826b 0xa7a1b0c0c90c29 0xffc003429f8682) (w 0xfde1fb8006871b 0x9a003c3fd000d 0x104403b4027880e 0x5fe21d817e80ef)) (q (w 0x4e21fec4430271 0x111c09c43ff888a 0x7c622681f08273 0x9e2203c46504f1) (w 0x11ac13c441188ce 0x110e23682788877 0xa9213cc46f04f1 0x11ec17a42a588e2))) (q (q (w 0x1116248825285eb 0x94a223c49504a5 0x123c129444d8926 0xf2e25f83ca84a7) (w 0xbd2152c4c90549 0x123403b42f58992 0x108622b842080ef 0x7c2013c457004d)) (q (w 0x12ec0bf41f188ae 0x101e25d840682ff 0xfda129c4bb04a5 0x12f420843f7897a) (w 0x105625584148823 0x10ba213c4ab084d 0x12ac22d442f8956 0xff625583fc88af)))) (q (q (q (w 0x10a2222c4ab0889 0x127c0034429893e 0x10ee24f843a800f 0x1062207c485081d) (w 0x121422e4419890a 0x1176242848088b7 0x110a1c6c4850719 0x113c2194443890a)) (q (w 0x113e2b780148867 0x5213fc27f0029 0x15b400a424b8496 0x906120801488cb) (w 0x5213dc27b0029 0x156c00a42818502 0x11ae2bb801488cf 0x52236c57b0029))) (q (q (w 0x159c00a446f8abe 0x11ee273801488e3 0x52240c5630029 0x134c00a44858a8a) (w 0x5627f8014891b 0xa0a009c0130505 0x3c141400b8016 0xa0e291844e801f)) (q (w 0x902227c52108c9 0x4ec22342418a2a 0x113609d844c888f 0x1112129c13b04a5) (w 0x145c23344458276 0x119e294846a88cb 0x11ba235c52d08d9 0x147c238446d8a32))))) (q (q (q (q (w 0x11c6271847a88df 0x121223dc51b0901 0x134424644818a26 0x5627d8014890b) (w 0x112a246c5e1047d 0x73c0a181bf037a 0x344125448f83a6 0x11040e7449181a6)) (q (w 0x53c0ed4441876a 0xedc2ef82388927 0x123224fc229092b 0x80c24f44ab8406) (w 0x12f612e854c8977 0xb94163825f07f1 0xcf422144bf85c2 0x6ec2f144c98686))) (q (q (w 0x11cc2f481ce89a3 0x57422544d38892 0xcb42f3444b82b6 0xabc15b8278865b) (w 0xade1978352855f 0x139e1bd837d0741 0x95e221849d04ad 0xef41fac3f50969)) (q (w 0x12760038416877b 0x11aa27dc07f0719 0x13fe2dc800b001e 0x145e1f082f9059d) (w 0x14661bd837d073d 0xdec1c083d30b65 0xf0e1e183d48a47 0x15160cc819b07d1)))) (q (q (q (w 0x156e0cc819b07d9 0x2921e1c1fd0785 0xf41b9449d893a 0x107c25c455f8076) (w 0x159e1dc80dd0ac7 0x15b61c0837d07cd 0x15be11183c707d5 0x3e22bbc5630775)) (q (w 0x15c136457b83f6 0x179e11182388bbf 0x17ae0fe82210471 0x119a30ac02102d9) (w 0x17f425b463d817e 0x8f2320c26f0c7f 0xf1c1f44643844a 0x179e0fe85e68c8b))) (q (q (w 0x191e0d481b1087d 0x4c005800f08d9 0x122413746498b26 0x115411c448986aa) (w 0x18ce319823c8c97 0x13fa0acc15902dd 0x37227fc5b90026 0xefc1f3441d883a)) (q (w 0x190e0d686428c9b 0x193e14c829506dd 0x131219bc33706a9 0x8141e946518752) (w 0x195623c84b68ca7 0x77a184c1250611 0x2cc0ec46578182 0x179616085e48cb3))))))) (q (q (q (q (q (q (w 0xae41d9865506a9 0x196e2e485c08cab 0x96e1c8825b06dd 0xce432ec38f07d9) (w 0x104076465f8452 0xf1c27e466181ce 0xfb41f5829d072a 0xf1e2e485d305be)) (q (w 0xb44137807d0c11 0x181608e86048c13 0xf9a331c0bf02a5 0x32c0d246658726) (w 0x11a413c84bf018a 0xa7e14f82a48ccf 0x174c2e4839304b2 0x102e205836e854b))) (q (q (w 0x185a334c24d05a9 0xfa230bc5c9092e 0xb3a335c3bf0baa 0x17b2179c2ed05e6) (w 0x4841ab45ed80c6 0xc2619983088243 0xb8a2ebc2e70bad 0x18fc135466d88c6)) (q (w 0x19be04d81ce8c7f 0x1014121824504d5 0x19c60db823c880b 0x73a339c1170479) (w 0x2d42ed467580fa 0xbde17b82d68cef 0x8e233cc38f0cd5 0x18fc1d9467b822e)))) (q (q (q (w 0x11d610484748c7f 0x19f60dd82bd0745 0xe8a33fc46108a5 0x47411f46818372) (w 0x49609284aa8d07 0x8e2342c33506a5 0x6e411b4687823a 0xf841c283a48d13)) (q (w 0x91c122866c8d17 0x15741a282de8cdb 0x1a3e05d81da8d1b 0xd62348c5d30c21) (w 0xefc34846938652 0x12ee08984ba8d23 0x172412382450d19 0x15c41dd8579095a))) (q (q (w 0x53c05481da8d1b 0x1a5e09780e28d2b 0x55234cc42f02c1 0x78424941938326) (w 0x29c05884648d37 0xa3c1768278814f 0x55601981548d3b 0xdbc1b9819f02bd)) (q (w 0x22404e81a486e7 0x3c00984708d3f 0x1ea350c4f30016 0xba4073407b815e) (w 0x195619a86548d47 0x118c17085d50b8d 0x3622eac3450452 0x174c32f45778aee))))) (q (q (q (q (w 0x14741c783708cbf 0x12b424b813b026e 0x4de29585250766 0x4ee1db856301bd) (w 0x175228ec11f0aed 0x121c17045258192 0x14ae1468268890f 0x1a122b1c26306a1)) (q (w 0xae430245d58232 0x1a9611483ec8d0b 0x1952245c48b0399 0xcc0354655823a) (w 0x1a9e0f280e280d7 0x1112226c2490899 0x92422344458492 0x9261248252888f))) (q (q (w 0x1a52129c37b0d39 0x46c321469583ce 0x95e1bd82568c87 0xa9615683410549) (w 0xab617d830504f1 0xc1609b808b09f5 0xb8a249c0af0925 0x13ee12e82c7018a)) (q (w 0x196234ec25d06dd 0x974171465983ce 0xfcc209809e8d53 0x61409a46ab826e) (w 0x180e19c86028d5b 0xf82320c6410765 0x67c1d146af8642 0xea433246b1832e)))) (q (q (q (w 0xf1419d83e68ccb 0x32419e82e08d67 0xcec1a084fc8d6b 0x32425046b7826e) (w 0xd5414383528943 0x3c609b80f08d73 0x112a247c137091d 0x4dc1f9444b826e)) (q (w 0x1e09b800687e7 0x6921fbc13707ed 0x4dc1fc41a5826e 0xe3609b838c87f3) (w 0xa8a21fc137087d 0x4dc21e42a3826e 0x5fe09b817e887b 0x13f225fc137097d))) (q (q (w 0x4dc32344fd826e 0x127609b849c8c8f 0x199a1e3c137078d 0x4dc34f4667826e) (w 0x1a7e15584fc826f 0x43233dc2290cf5 0x192c266406980d2 0x10f4217815e821b)) (q (w 0x2c007847a899b 0x9e223dc59f0026 0x11f418a464b834a 0xa5c1cf46bb880e) (w 0x12b42e9839307ce 0xb7a1c9c4b5094a 0x111a35ec34104b2 0x1afe12e825f026e)))))) (q (q (q (q (q (w 0x75a360c0c707f1 0x1c435541d783c2 0xcc419584688d87 0x2dc0f181528d8b) (w 0x19be101866e8d8f 0xb82364c24f0c95 0xd9a365c3450192 0xe0c13e836500d6)) (q (w 0x9f6222846880d7 0xfd61dc83f502dd 0x1e6075807901d9 0xa0e06880d30505) (w 0x3ca222c3bf0b95 0x17f40b8826f027e 0xee425c84b70872 0xef40b840f38706))) (q (q (w 0x1ae1bb806a877b 0x3b2366c38909f9 0x15c07946cf8172 0xf761c183dc81e7) (w 0x6041b3815506c9 0x8a411b41558706 0xd9e18f835c8303 0x1a72368c6af0a15)) (q (w 0x145a369c5cb074e 0x82c2c285b50582 0x764285807d0176 0x7dc1c181e70cb2) (w 0x196610484fc8a2f 0x128236ac1170919 0x3242e246d780ae 0x1b6602b81708b8b)))) (q (q (q (w 0x164a32bc21f0cad 0x4fc0e646db84ba 0xdcc1c684308dbb 0x17ce2f9861a8dbf) (w 0x132c1d684990d39 0x9741c7861b0be6 0x69422f81c08933 0x191611186448be7)) (q (w 0x199614a866505bd 0x554357c2190d5d 0xe0c35741558706 0x142c1bb81548d5f) (w 0x17d4279859f023e 0x16c41dd84b908aa 0x1aa0aac53d0372 0xe8c19482a906ce))) (q (q (w 0x142c2d4838f0c36 0x12b42e9810f023e 0x13cc1dd84b5094a 0xefc29e81b90b62) (w 0x5542da83ef0c76 0x16c429e859f0372 0x3ce07985b080d7 0x13f20aac05701b5)) (q (w 0xe64079436785e6 0x13c1c640f389e6 0x1abc2a843ef81be 0xfc41ee46e18a16) (w 0x4a41a4835305f2 0x164a1eec4f30b6a 0x11e41ee86e38666 0x1ac2d883bb096e))))) (q (q (q (q (w 0xf9c1cd80f287bb 0x16c41dd84ad0ba6 0x1962079c339077e 0xde42e181ab03d2) (w 0xc2c17e83930ad6 0x130407983d107a6 0x16c41df83bb095e 0x14f403583dd0dc6)) (q (w 0x464200406b8b72 0x3ce1dd84b708f2 0x32c0d2411989e6 0xbf434f41ab818a) (w 0x10061c785a887bb 0x12d425286598746 0x16a234fc5b10776 0x1b8e2e983c50c36))) (q (q (w 0x199c048814503a5 0xad42b5837909fa 0x1abc2a8869f0cca 0x167c08f82310a16) (w 0x12e42048223044e 0x12b437185d30b92 0x5162d884f30776 0x199e10082070dc1)) (q (w 0x199433382b509f9 0x1b8c0a2823f0cb2 0x11542e485d3094a 0xeec25c84ad096a) (w 0x16c42cf856b06f2 0x5162dc8223044e 0x12b42e9840107d9 0x5142dc85b1076e)))) (q (q (q (w 0xdc20a2c5930b6a 0x121c1d380cb099a 0x15bc2d4838f0c36 0x125c2e4816706f2) (w 0x1ac1db84ad0ba6 0x6bc2dc85b109e6 0x1ae0a28593036a 0xe416380190939)) (q (w 0x15dc0a2c2050416 0x32411f82e505c2 0x11542b581170942 0x17242e284b9083e) (w 0x16c403583b7095a 0x641fc440189e6 0xb842bb8039058e 0x17ac064843d05ca))) (q (q (w 0x11542b583790942 0x12b42e484b9083e 0x1ac2d884f3076e 0x100411981af036a) (w 0xb840a280d886f3 0x1284064823905ca 0x17241bc85c5022e 0x12e42568455083e)) (q (w 0x13cc035856b076e 0xefc30d406b8b62 0x1ae0358592828b 0x1aa170c1b5046d) (w 0x16e41a285b10232 0x46612f83f880d7 0x164a1bcc2030da1 0xa1c1d2406b80d6)))))))) (q (q (q (q (q (q (q (w 0xf44143839e8803 0x129425784c1070e 0x88c21f4487896a 0x187c2e5449d844e) (w 0x14f428b84a689e7 0x12bc0dc845508e6 0x16c41dd85e30972 0x1abc285811300d6)) (q (w 0x142e2da85930452 0x145e1da86910959 0x142e2c985b10a16 0x8a411b81f706f1) (w 0xe0c0f2853d0372 0xed425c845500d6 0x16c42cf850b0aa2 0x12c42e543798b6a))) (q (q (w 0x1a741ba83a702ae 0x125c2d4838f0db6 0x16c41da84ad0ba6 0xb7401580ec8707) (w 0x161418e82e70172 0xde41c186310506 0x167c2da85b100d6 0x13640dd863a8057)) (q (w 0x16c4035810f0266 0xae2c9859f0056 0x164c01585170b61 0x197c256402b8b72) (w 0x16a42d8802b0776 0xe9c1b8402b8b72 0xa0e14c84fc80d7 0x28621e84150141)))) (q (q (q (w 0xeec25c84550d0d 0xde60dc868286e3 0xe8a158c2b109f9 0x12721c1c2a1052e) (w 0x1b0a258c48d040e 0xb0431482df007a 0x1a341dc84ad0b92 0x45c064857689b3)) (q (w 0x5f41ff83b08a17 0x11fc18b43ff8702 0xdfc1ff453d8876 0xbfc1e084c487ff) (w 0x5c40cb81608aa3 0x6ac156456b82da 0xb3c1a683310aee 0xee425784730582))) (q (q (w 0x164e01f816c8b0b 0x5ee09a817b0271 0x4d40b7817902c1 0x5520bcc56b0d5a) (w 0x10ac0bc41558192 0x167e1fb838d085a 0x1b5a2d4c24f04f1 0x16c61dc84b9083e)) (q (w 0x16d60b686ad02dd 0x16e6171826501b5 0x16141a6801d01bd 0xb4416784b9083e) (w 0xee425784730582 0xb042dc82d08b0b 0x11cc25c841f0192 0xee425685c9095e))))) (q (q (q (q (w 0x17160dd83a48b73 0x187e2d885250a85 0x18c61bd83810ca5 0x15bc32384b10bc5) (w 0x19661b683ec8963 0x4e213bc277062d 0x10bc0bc465f871a 0x19962038469084a)) (q (w 0x94333c1b902e1 0x10cc0bc4683803a 0x2cc0f185728d0f 0x111c21286868d23) (w 0xbbc33242498492 0x167c03a82490762 0x94412c864a8493 0xee432d84ac888f))) (q (q (w 0x964124465b8582 0x10e425682c104a2 0xf414583b90972 0x172416f865b04ca) (w 0x18a416083b9095a 0x11cc16782d10d1a 0x92616083b9095e 0x76232dc1b909cd)) (q (w 0x1a1e0fb866583c6 0x129432d469f8166 0x924356c3b9096a 0x9840ad84fc8493) (w 0x1a6634c843c8d5f 0x192a368c6910a21 0x1b5e04c83010622 0x5c230ac0190c29)))) (q (q (q (w 0x13da36dc0190042 0x8a432c46e183c6 0x6c421e842f0ad6 0x8436d816d0352) (w 0x1b6a32cc03d0032 0x10e426c86e38372 0x1b5a26cc3b90972 0x26400383ff04b2)) (q (w 0xf4038868d09b2 0xee425685c905be 0xec226cc6290582 0x1362372c38106fe) (w 0x70c373c2490c3e 0x12c608984b08dd3 0xe342e981c307fe 0x172416f803d000e))) (q (q (w 0xb7c01e86c30d1a 0x11cc16680230d1a 0x18a403886e9095e 0xb0430f81c30492) (w 0x1e1dc84ad0b92 0x74a1ffc25d0ad5 0x10f2374c1410402 0x72c100816b033e)) (q (w 0x191c114823707da 0x27404483f9071a 0xe34258419f8d1a 0xf434686590d86) (w 0x9242a7856f00e2 0x12e421c80070c3e 0x12b42e482df0ba6 0x1e31482c10772)))))) (q (q (q (q (q (w 0x12c60a0818703a5 0x12c6258855b0879 0xfac14e83c504f1 0x9940b8465987da) (w 0x1964116843d0282 0x102421c856f0962 0xb4414585d30972 0xfe42578473059e)) (q (w 0x172416f803d034a 0x18a416083b9095a 0x12b42e9856d0d1a 0xa7429e44b18772) (w 0x1bae1f583ed078a 0x12c631480cd0961 0x10f4217861b0ad5 0xeac0de8187032e))) (q (q (w 0x7440e9817102da 0xb442588143003a 0x11cc25c84090872 0x172416f803d095e) (w 0x174c2b686290582 0xfb2258c3b9095a 0x15bc0cf43ed872a 0x15b425c843908aa)) (q (w 0x172416f803d0ba6 0x18a416083b9095a 0xf141d8419f8962 0xb0412784470d7e) (w 0x67c00344b18112 0x67e011859e800f 0x15aa1ffc26507fd 0x5b421e86af085e)))) (q (q (q (w 0x191c11282368adb 0xec40de81c5087a 0x974223844d05de 0xb040a183f9071a) (w 0x71601e828b0d1a 0x1a341fb842d07fd 0xbc4034459f807a 0x8d42b6840f04e6)) (q (w 0x65c32381b7045e 0x167c00e816d02e2 0x7140e881d3037a 0xf4145868d0dd2) (w 0x1024211843908aa 0x11cc16782d10972 0x12b42e482df095e 0x1a631482c10772))) (q (q (w 0xc5c23e8259080d 0x97413e41c58516 0x7141e783b104b2 0x33403441c58516) (w 0x12d4252865b0c52 0xec2034c2490772 0x1a3416082ef0d7e 0xbbc1e541d18392)) (q (w 0x8be0e683b103f2 0x11a2138c27104ed 0x10f2139c30f05fe 0x67a13bc221044a) (w 0x9ba0cfc25d04ca 0xc5c11b828702d2 0x5040e581d104ee 0x1a3409b84830136))))) (q (q (q (q (w 0x8940b041698596 0x71c323816b046e 0xb040b4822f037a 0x1afc12e868d026e) (w 0x1a3409b848304e2 0x10e422a84ad0136 0x12dc2fe84b90812 0x10b41c683f90766)) (q (w 0x1c401e809d07ee 0xa7434041618d1a 0xc3c2918279052a 0x5841e682050aa2) (w 0x12d425284af0982 0x1a3401e81370766 0xf24323823682c3 0x1b941d8844704ee))) (q (q (w 0xffc0a081c90396 0xfe416086bf049e 0x2741fb842d071a 0xb3401e868d00e2) (w 0x115425682c102c2 0x12bc23984b90872 0x12b42e482df0766 0x1c31482c10766)) (q (w 0x1364166400780d2 0x187c34682c1033e 0x12e421c806900e2 0xb7c01e84af08e6) (w 0xb041d984ad0b92 0xe92003c0070c52 0x5861428069851a 0x18120b4c5a90599)))) (q (q (q (w 0xb042e482df04c6 0x4dc32d82ac83a3 0x1a340e882cd05a2 0x12dc23c84af08e6) (w 0x18a401e84b5094a 0x12b42e482df04b2 0xb320e8c2c10772 0x744003422f8ac6)) (q (w 0x74621c8666800f 0x67a138c0070dcd 0xb7c01e80710d1a 0x10e423985c9059a) (w 0x18a425c84af095a 0x1c12482c10772 0x97c223400784e2 0x33c09b419f849e))) (q (q (w 0x93c0cf827905c6 0xd0c19e80890582 0xb8c01c85928493 0x9e409b8271819e) (w 0x9f61608343067a 0x80c2558107046d 0x95c1d2834b0a7a 0xb4417986e90516)) (q (w 0x6e41c1865b059e 0x14f41478400852b 0xcf412482cd053b 0xbbe04d83830582) (w 0xa720c9c02d0325 0x9e214ec38305da 0x95a034c2af00d2 0x12341a783a5051a))))))) (q (q (q (q (q (q (w 0x4dc13881410396 0x12b42e4843900d2 0xa540dc83830cb6 0x12bc23984b5094a) (w 0xee425c84550812 0x9c2034c32b0582 0xd3409b848d0396 0x10e403482cd055a)) (q (w 0xe0c32d84ad0b92 0x12d425282950372 0x115420484af08e6 0xbbc16083b90972) (w 0xb040dc865b052a 0x102422a80070d1a 0x172425784730972 0xee425a84a5095a))) (q (q (w 0xa5606782e280d3 0x9b2157c68d0491 0x8340e942ef809a 0xe0c13c420d8282) (w 0x1ba424781a50352 0x73c0df81d30286 0x134323815885e3 0x1a020acc44309fa)) (q (w 0xbc40ac82970542 0x1ba40e78523037a 0x9e20acc3cd040a 0xdc13642f18686) (w 0xde14d829705c6 0xb3c179830f02b1 0x12e420484390d1a 0x11cc25a84a50982)))) (q (q (q (w 0x56616083b9095e 0xf5c1bd828d04f9 0x7240e383ab0596 0x1a3413e42ff8d1a) (w 0xb34291827d861e 0x10e40e481c705fe 0x12b42e484c10972 0xee42578473079a)) (q (w 0xaba0e3c1590582 0x71c16086e50b92 0x1a40ac83b9095a 0x4dc17841c9800e) (w 0x13413542af8d1a 0x41c24642f184be 0x115417fc1b9046e 0x9f40e583b90972))) (q (q (w 0x71c37281c9059a 0x12e421c800702b2 0x11cc03484ad0b92 0x1a616083b9095e) (w 0xb8c354826502f1 0x1d60d2807502b3 0x11fc18b811301f1 0x7ac19a868d0876)) (q (w 0xc00f813903de 0x9e4215843100ea 0x10e42e4868d0886 0xa2c17984b90842) (w 0x12bc23982cf05a2 0xe1a182c10772 0xbba07cc42b02f5 0x3e4221829b052e))))) (q (q (q (q (w 0xc002800104e2 0xb3c16882f30516 0x12dc21c84730bfa 0xb041dc84b9095e) (w 0x1a400385c90d1a 0x1da001c6ad0c6a 0x15ea03bc0ef019a 0x56c0d8864701e2)) (q (w 0x7c2b5816d02e2 0x1dc0d28025003a 0x9e429e84310226 0x1a341a1828b0886) (w 0x12e42108439096e 0xbcc00184ad0dca 0x11cc16782d1000e 0x7e16083b9095e))) (q (q (w 0xb8a03bc25f0529 0x3be02685b50076 0xdc221842b04be 0xa2c00f80378002) (w 0x11cc16882f3059e 0x1b9425b85fd095e 0x10e425685c90006 0x1c03483b90972)) (q (w 0x1c19a82c10d1a 0x21c17886d68007 0xa7200fc2cb0a7a 0x196c0dc801f0622) (w 0xbb425b85fd0686 0x1a341dc84b5094a 0x3440698466803f 0xd0c01b864a81e3)))) (q (q (q (w 0x10c40ac40f9867a 0x132401b80710856 0x4e619e802301f2 0x196c0acc1b902c2) (w 0x172425c84390d1a 0x129425b85fd095a 0x11cc00f82cd096a 0x7e16083b9095e)) (q (w 0x197c0ed813f04e1 0x13c437281e300e6 0x172403e868d02fa 0x58604386d682b7) (w 0xc034801f000d 0x9ba001c007066a 0x6e41d2401f8032 0x5e6015818282db))) (q (q (w 0x2a0bdc02b0429 0xac007400b8056 0x4e0158012801f 0xa00fc287003d) (w 0x153a015c167079a 0xa6c077415b82b6 0x104c20b84070852 0x14000809f02b6)) (q (w 0x1792002c5c90d1a 0xa3409c409f860e 0x82c0ad82cd07b2 0x1c16080990626) (w 0x10e42d8868d00d2 0x12bc26084730972 0x12dc2fe84ad0b92 0x1a077c1670772)))))) (q (q (q (q (q (w 0x10e4346806902b2 0x17f425685c90972 0xb3425a84a5096e 0x59c1dc84af08e6) (w 0xdac22641398582 0x191c09a83b102d6 0xbfc0fe8209079e 0xa6c1398443084e)) (q (w 0x1aac361807305c6 0x16c434680690582 0x172425c843908aa 0x1c17683b9095a) (w 0x14371830f02ce 0xb0409c82ed061e 0x10e42d88069000e 0x59c1dc84ad0972))) (q (q (w 0x1a1c291400581de 0x16c400284f10a9e 0x12bc260802b00d2 0x1603e81670772) (w 0x33403a81c505c5 0x3e413c842b0862 0x172401b83430992 0x12b403482ff0d1a)) (q (w 0x17f425c843908aa 0x1c17982d1096e 0xb3c18785d1013e 0x12bc23982c1000a) (w 0xb42003c1670772 0x12bc23980050d06 0xb041dc84b90872 0x1a7c2844007800e)))) (q (q (q (w 0x1c278854f0a46 0x130401580690b62 0x12bc23980050ba2 0x59c00181670772) (w 0x160b082d08007 0x1e001861f09c9 0xdca015c2490599 0xe417140378abe)) (q (w 0x6ac06e8039834a 0x1a616081290106 0x1a03ac3ab0399 0x1282003c1e303c2) (w 0xb0404180c90072 0x7e4100843e8073 0x1a6c00185428107 0xf5204fc5e500fa))) (q (q (w 0xac16740ef80ea 0x12bc25684730b92 0x3e60ca817a8057 0x4bc09984d1099d) (w 0xac1dc4129821e 0xb0404f85790aae 0x1a604980688057 0x161204fc14f03ad)) (q (w 0x24c01c406980d2 0xac17682790a16 0x24e06985d88073 0x6f40c2822509f9) (w 0x19bc0e9848d092a 0x26c1d984b90812 0x4d618881130406 0x16e209cc425028d))))) (q (q (q (q (w 0x32428e4159812a 0x13e4059869a82b7 0x107c2e483430072 0x155c1d984b9095a) (w 0xc3c2bc80030a86 0x5f601583130a22 0x3340c1c6a90b5d 0x1dc2bc825107f2)) (q (w 0xabc16841958582 0x11cc2e4819500ee 0x9cc1d984af095a 0x15e417682c10686) (w 0x5f60be802b061e 0x107c19880690559 0xee425685c90972 0x14f414582d080d3))) (q (q (w 0x3dc2b9834300fa 0x15e401582ed0582 0x1e003817d0b7e 0xdd40af80f9013d) (w 0x741fb85af085a 0xa6c15080cb018a 0xe4168857701be 0x1444188808f023e)) (q (w 0xc2a182c1000e 0x107c0be85bf0a5a 0x172425784730972 0x1a41dc84ad092e) (w 0x1e015857909f2 0x13e400381590aad 0xb0403b8160800f 0x65416840398af2)))) (q (q (q (w 0xecc16084af08e6 0x15e417684690072 0x16fc01586d10622 0xd0c231800702fa) (w 0x14441a181348073 0x16942bc82ed025e 0x1c01c85570c06 0x3040c140698056)) (q (w 0xb041dc84ad0b92 0xa1c145860880ef 0x4d40f285790a7a 0x15e417682c100ee) (w 0x17f425784730c06 0xe42ab83b9096e 0xc2a1817d000e 0x1e1a180690056))) (q (q (w 0x8ba015c10f0d45 0x12dc23c84af08e6 0xecc25685c905be 0x3c00a40398582) (w 0x152a005c00b0026 0x1a54242400f8d36 0x4e02f806500c6 0xb0412c819f0009)) (q (w 0x6cc13b40058602 0x20c08d848d0472 0x9742d740698c86 0xee425685c905be) (w 0xd14003c2c1000e 0x23e066819e80ef 0x21c0b081a502d1 0x94436440878132))))))))) (q (q (q (q (q (q (q (q (w 0xb7c12e85388133 0x172400182c100ee 0x1a07cc3b3095a 0xa1c13741358a2e) (w 0x1b0c00f86ea82b3 0xf1404c8087059a 0x12bc23986110452 0x91425b85fd0ba6)) (q (w 0x1c409a82df007a 0x172416086bd0c52 0x35400383b3095a 0xaec009401f80ee) (w 0x3a408780190912 0xba435186c30596 0x7c1a483090072 0x30425b84790592))) (q (q (w 0x18a416f803d048a 0x3e40f380d500ee 0xecc25685c90582 0x143754013800e) (w 0x1631c8229019a 0xd5200cc03d048a 0x98c00c83490056 0x4c2f282d10516)) (q (w 0x174c25784730592 0xb0416f84b708f2 0x3041d984ad0b92 0x79c00380770c52) (w 0x174c002401381f2 0x172416f803d048a 0xb441458629095a 0xecc25784730582)))) (q (q (q (w 0x1814003807d0bca 0x4c03e82d104c6 0x12dc23c84af08e6 0x1724160807705be) (w 0x13ba002c3b3095a 0x174c29282290cba 0x1dc00283b3095a 0x172416f84bd000e)) (q (w 0x1dc1d982c1095a 0xfa41cd8236800b 0x8141e98607093a 0x151411b4013877e) (w 0x7e1ca83a08033 0x1a432c805902b1 0xfe40d2840d0452 0x27401e83f7071a))) (q (q (w 0xb4416f80950112 0x11cc2e485d30bfa 0x12bc25684b708aa 0xecc34686290972) (w 0x1400380030582 0x8a4375400380ee 0xd2414582430976 0xb7c2e98005000e)) (q (w 0xb041d984ad0b92 0xae001813500ee 0x9742cd82fb011d 0xb7c01580030486) (w 0xb041d984ad0b92 0x11a2001c0770c52 0x42417a402b885e 0x12c404c86590756))))) (q (q (q (q (w 0x224166824f0d7a 0xb7c01e81370ba6 0x12b416082cf0b92 0x1dc00383b30c52) (w 0x1400184c70d1a 0x1614382688007 0x12b42e9834507cd 0xc1be83810766)) (q (w 0x18e2001c0030b6e 0xe1c36640078c16 0xe9414c83a08073 0x661138018807b) (w 0x7a02cc11701b1 0x94269401f835e 0x1de19a85f080d3 0x1e12e82c1000d))) (q (q (w 0x9742e083a70815 0xfe413b40878932 0x23e114865c8113 0x14f200dc01b03a5) (w 0xe3c0434099856a 0x1660648058810f 0x5ba024c04901b9 0x20a026c04d02ba)) (q (w 0x5040e64083835e 0x2c605885f681d3 0xb041a280870b55 0x2d405340f98b7a) (w 0x24e0f28092814f 0xe2084c2c50d69 0x139c14e403986f6 0x4de029864a826b)))) (q (q (q (w 0x13f20acc11709e9 0x1ac2e54161878a 0x3e600180f882d3 0x3620b7c2f900ed) (w 0x5f616380c50836 0xb72056c0ad0bb5 0x15c09d40318062 0x45608a84e08307)) (q (w 0x20e11c80830479 0x5e20a1c1430ad5 0xbe42ea41798346 0x7ec103843e832b) (w 0x7dc11a868a833f 0x71e0de81ce838b 0x8040e98185047d 0x75e06b866c8393))) (q (q (w 0x79e122824705bd 0x12fa024c0cb0091 0x492067c3f9019e 0x87c09441258372) (w 0x79402f809301d6 0xf141e3412981a6 0x8c415a83eb0b8e 0x3d20f5c5d3038a)) (q (w 0x8040f5402f805e 0xd14114863b046e 0xbdc017849081eb 0x3f405682dd01ce) (w 0x6e40c0402f816a 0x7ae1d682de81fb 0x11ea02ac05509b5 0x4520f7c3190646)))))) (q (q (q (q (q (w 0x8f208ac3530baa 0x5f41f741fb8352 0x89c0fd417d860a 0x12dc23c807683f7) (w 0xea40434207876e 0x6e424640878932 0x8be05d82da842b 0x692121c6550b49)) (q (w 0x5ac042809702ba 0x9e412b8141041a 0x18dc35983a30512 0x12e42048439071e) (w 0x12d425284ad0ba6 0x17840c04085876a 0x14dc0dc824303ee 0x44c25540978caa))) (q (q (w 0x166a0c0c1b90283 0x6e412183850c6e 0xed425a84a50a6e 0x2142cd41a58caa) (w 0x6941f181ef0526 0x25c2ce8561079a 0x195429b81b90486 0x7be05d8664810b)) (q (w 0x67c1f2804902f9 0x8f40fd823f0742 0x12d422a841f094a 0x13b408f83bb0972) (w 0x16742b0838503de 0x2142a583df0372 0x195429b8243012e 0xc9c0d283e28093)))) (q (q (q (w 0x25c32a80490a0a 0x12fc06680ce8093 0x974334826a810b 0x9a400e81c0812f) (w 0x15a40bf401d84da 0x32c0a3842507e6 0x74c0cc81bd037e 0x8e40e780d90392)) (q (w 0x1154101808d091a 0xedc25c8409083e 0x33400d80de819b 0x102420f8203011a) (w 0x17fa00dc3b70972 0xea42e0408d84ba 0x174c2e48611068a 0xeec067c4ad019b))) (q (q (w 0x5f61a28086828f 0x8dc08181070c4d 0xfc40244103847e 0x67e0f1868e8093) (w 0x10420d2c1ab08bd 0x10b431b83a30512 0x89c266815f036a 0xe9c01d85cb0446)) (q (w 0x1a7430b83750d66 0x14ec2a182a5071e 0x174c24b825d0a62 0x4cc34985c08357) (w 0x1a0426f83ad0552 0xd920f7c67d0d3a 0x5b41348385049a 0xb1c2af81368407))))) (q (q (q (q (w 0x189c04b83ad058a 0x4cc1ac83290b82 0xaa415a82bd09be 0xb9c0f783910406) (w 0x17ca04bc25d063a 0x5c415a815d004a 0x23409bc5df0c26 0x57612e84fb00ae)) (q (w 0x6e40ae809709f1 0x172425c843901f2 0x12dc2fe84ad092e 0xeec25a84a50cb6) (w 0x12940d580cd0d1a 0xddc1dd84ad096a 0x3d42a640978092 0x6e42d38565063a))) (q (q (w 0x12d425285af095a 0x14e41dd84b908aa 0x13bc2eb8049012e 0x14940248097063a) (w 0x13e2024c0970b5e 0x2fc23840978952 0x97427d86de817f 0x6e08f801a819b)) (q (w 0x3b407580b90291 0x79417380650266 0x1444097802e81eb 0x46c08184ab03ee) (w 0x79407a84df0376 0x115427c852d05ce 0xc7402483b50972 0x18da017c1470486)))) (q (q (q (w 0x10b40da84110716 0xdd401d815f099a 0x125c12e82a50c2e 0x88c2e9838f0d66) (w 0x2ec007403b844e 0x12401784ed0a96 0x25c259400f8caa 0x128c01d409785ce)) (q (w 0x125c34e837f0766 0x1b4a01dc635071e 0x18d41c784970ba6 0x59c07c80970076) (w 0x124007802f0d1a 0x3c0be84f8801f 0x91c1d680cc801f 0x1284354804b00a2))) (q (q (w 0x107c0b3802f8192 0x12b424b85c90972 0x3e00780490776 0x4bc05685ed08dd) (w 0x79417385070252 0x19542cd85af0976 0xee007804909de 0x13bc01d85d70a99)) (q (w 0x1954007859b063a 0x149400785ae8077 0x44406e400f8076 0x32406d403b8192) (w 0x172424b80cc8093 0x2b615c8518812f 0x3361bf837d06dd 0x3d6327829703d5))))))) (q (q (q (q (q (q (w 0x4462a380f90a91 0x47e0bb836302e9 0x4a600780f908c9 0x872074c20f01d1) (w 0x126c0ec415d83ea 0x57e0e181f70416 0x8da043c333010d 0xcec2e04167840a)) (q (w 0x3c2bf4177858a 0x81424541ab81f2 0x152400781108387 0x144c24d81dc8223) (w 0x4f40fb82050416 0xb1417682de83d7 0x16145800483df 0x40a101c20b0929))) (q (q (w 0x101c22c801d073a 0x1434e82df0542 0xf641d383a90782 0x974290851507a6) (w 0x130425c84550006 0x12b424b85c9095e 0x14a41d984b70bfa 0x24008800d0252)) (q (w 0x43c08582028207 0x1aec28d82e706b2 0xbe40f7834b0652 0xe9c1d684c505be) (w 0x148428a836f0c2e 0x9a407a82890552 0x40c1c28369049a 0xc232813d03d6)))) (q (q (q (w 0x172424b84b70bfa 0x4a429483b3095a 0x9740048011001a 0xda412682690732) (w 0x97409e8103070a 0x12dc2fe800303d6 0x147c09485290766 0x3400480110a4e)) (q (w 0x44004846d09c6 0x81434440f5801a 0x4f610880148207 0xe3c22286570c2d) (w 0xc7c16e41eb8ba6 0x6ec093823e8407 0x3d4292852c824f 0x3400880090986))) (q (q (w 0x34008800908da 0x3619c80f28013 0x11ec175819505a9 0x11e400184650496) (w 0x9fc32483b3096e 0x130c004828104f6 0xeac262401188e2 0xbc23740f38882)) (q (w 0x125c2e484b9083e 0x9fc32483b3095a 0x130c004828104f6 0x1f4024402f88e2) (w 0x1194125831f05b6 0xecc25c841f0006 0xa0413d827f0c92 0x12602b84c30012))))) (q (q (q (q (w 0x44024803b0029 0x107c238802f00ae 0x9fc32483b30972 0x130c004828104f6) (w 0x7412e846e8023 0xd441c386c508ae 0xc120844f07a2 0x11e42fe84af0982)) (q (w 0x4a423383b3096e 0xa0413d827f0c92 0x7615c84c30012 0xc3400580a705b5) (w 0x1194125801d05f2 0x192409484670006 0x24140827b04fe 0xb52005c0110986))) (q (q (w 0x44005847b05ce 0x1924261800308ca 0x92c140827b04fe 0x4f41ea401d8012) (w 0x120400e82f9063e 0x2c23d82e70c5e 0x130400184650496 0x4a423383b3095e)) (q (w 0xa0413d827f0c92 0x2e00884c30012 0xf641c286dd06d1 0x102412580150422) (w 0xecc25784c10972 0x9fc324812908ce 0x130c004828104f6 0x130a00ec00b0756)))) (q (q (q (w 0x9ec13f8649040e 0x80a017c0090502 0x29c017847b05ce 0xc232824b003a) (w 0x9ec13f86490986 0x7600880090502 0x18bc173807708f5 0x1194125801d0902)) (q (w 0xecc25b84790006 0x9fc32484c30022 0x76004828104f6 0x130c00184650bf6) (w 0xa0413d827f0c92 0x120433a80090496 0x7417c83cf045e 0x1024008800b0756))) (q (q (w 0xc1d984650972 0x1924261812908ce 0xa04125827f04f6 0xea4171400b8012) (w 0xe410983d28023 0x2dc236401d8546 0x34c236402f8152 0x2ec0ec403b81a2)) (q (w 0x29e05986968093 0x2de02f806308d9 0x1124337809b0bd1 0x4ac30640f588e6) (w 0x112426080ee8253 0x6dc08d823e81df 0x14402580968257 0x4f620e8170812f)))))) (q (q (q (q (q (w 0x656159830b06ad 0x74a018c0330061 0x12bc10280ef086e 0x94a101c4b90812) (w 0x1232106c3730866 0x1620c6c18d0312 0x67421f838d00e6 0x5ac027867303da)) (q (w 0x15e42db827102e2 0x6e4027c3af027e 0x12e421c841f08aa 0x16641db84ad0b92) (w 0x12bc26084750b7a 0x162c00785bf076e 0x1661d585bd0b32 0xe3406584c90b9d))) (q (q (w 0x8fc11c8199087e 0x2441478117031a 0x6fc0de81d301de 0x150c0a78557040a) (w 0x4fc2bc85b700b2 0x12e42048455095e 0x16fc1db84ad0b92 0x16f42cc858b001e)) (q (w 0x31403980d880b3 0x6a411a843d07fa 0x2f42e68543009e 0x7f410585570a22) (w 0xf4c32981f70412 0x11542db83ab00b2 0x130425c8439083e 0xedc25685c9095e)))) (q (q (q (w 0x16642c5800f0b7e 0x10e436c404f8b7a 0x150c02cc3b70972 0x82c28880bd0b9a) (w 0x4fc0e1855703ee 0x1664027800f0b7e 0x16f436a858b0b7a 0x1cc0dc854280e7)) (q (w 0x13c0e18557029e 0x162c00785bf027e 0x1ea027c5bd0b32 0x98416f407382ba) (w 0xc0c21f84fd0992 0x13142d78189051e 0x16dc1d583af07a6 0x172425784c10af2))) (q (q (w 0x11aa03dc3b7095a 0x534024814900e6 0x1ec0e185570296 0x4fc0f280930bd6) (w 0x87c07b804f09f2 0x12e422a82390332 0x16fc105848d076e 0x16f42cc858b001e)) (q (w 0x1cc10a854280e7 0x166400785bf0416 0x12e2039c5bd0b16 0x1942a183b703a2) (w 0xef203dc047027e 0x24e0238543036e 0xedc24982030aad 0xaec3018354818b))))) (q (q (q (q (w 0x31417385a50197 0x11ac1db84b708f2 0x137c049817300be 0x16fc09f802900f6) (w 0x392014c599001e 0xb9c097807b8292 0x12dc23c80cb0b4a 0x31601480b5076e)) (q (w 0x6cc0d680a103a5 0x123420481bd037e 0x8141db84b90386 0x31400b814d0aae) (w 0x13e42df813f0b6e 0x162c2cc800f009e 0x5e03985110b7a 0x2860a881490d4d))) (q (q (w 0x2d400b84df025a 0x13e403985110052 0x5e2c585bd009e 0x1ee05a82e700f5) (w 0x52407181e30325 0x75410d40c5816a 0x3ec07f81f50322 0x2d40a480e3018a)) (q (w 0x166403d85a502de 0x82417e82b0818b 0x1dc30286b90c86 0x180c26f812b0bd6) (w 0x16dc097812d0b4a 0x1da065c5990af2 0xedc25b84790bf6 0xc7c01840338066)))) (q (q (q (w 0x31401985a505ce 0x12dc22a84790196 0x5c2a183b70972 0x1cc28880b50052) (w 0x3c02784f90b7e 0x5e2de858b0b32 0x64410d81d502a5 0x43c07d80ff03ea)) (q (w 0x1692014c02d016a 0xa418f802d823a 0x1ec0164029801e 0xc62cc8029021e) (w 0x28c1468291004d 0xa4c20c8443071a 0x13fc32383c104e2 0x3bc1ec84c50ca2))) (q (q (w 0xbe4192831b0786 0x3dc02785790b6e 0x12b42e484af0982 0x12e421c8171046a) (w 0x166400785bf076e 0x5c09f85bd0b16 0xb5c173802c804f 0x16c235806f004e)) (q (w 0xc4023809309be 0x13e409f80b50052 0x16f42c58599009e 0x1442013c543002e) (w 0x5c01380298226 0x2d408780a0804f 0x46c26f40298052 0x5c013802900ca)))))))) (q (q (q (q (q (q (q (w 0x5e02784f90b16 0xb5a013c2850381 0xc7c16b40298636 0xc608d8670805b) (w 0x17d2019c13106bd 0x55c0f5404f822e 0xd140a2405b86ea 0x1be1d984ad0ba6)) (q (w 0x7401c831507a1 0x10ec23f822d0456 0xd1c19f83bf04f2 0x19ac085864c803b) (w 0x14402583f880e7 0x1de08985ee8097 0xe3c24b85d309e5 0x24e19c86a480f7))) (q (q (w 0xb62050c11d093d 0xcbc27e40a38172 0x9b4013826a8173 0x3160258566804f) (w 0x1192065c2ab066d 0x5e206cc0d301a2 0x3a2072c1f3031e 0xda074c4750756)) (q (w 0x172417282df075a 0x31c0444037892e 0x3740d880898186 0x12e422a841f047e) (w 0x3be08b83b9092a 0x18fa07dc0c30d81 0x18e42a1412b80ae 0x5261a286328263)))) (q (q (q (w 0x52e27480f909d5 0x5362c380f90b29 0xd5205fc0af017d 0x54635c835307ba) (w 0x82411b818907a5 0x85c144852a82a7 0x17f425784c1000a 0x2fa002c3b3096e)) (q (w 0x4b405840bf8176 0x2160f380848163 0x25a08ac3350229 0x15c077409780ae) (w 0x3e4007858081df 0xa6414b864c82bb 0x5be102848c82d7 0x14ca0a4c2290291))) (q (q (w 0xdd20b9c541001e 0x16ea0bcc19d0342 0x28c07841898006 0x1b82051c0e701da) (w 0x2ec05140d581aa 0x28e0f185a305ce 0x137411485e10061 0x15042df80a30266)) (q (w 0x2ec34d85a30b76 0x1240fb80a08063 0x16fc2dd803101aa 0x16240c485968063) (w 0x100a018c0310143 0x154a051c32b058a 0xc3409040d58a2e 0xaac1aa40f18572))))) (q (q (q (q (w 0x155406a85488243 0xdd206ac5530222 0x5e42f181970336 0x4461dd84ad092e) (w 0xb9206ac0d50aad 0x189435441898192 0x61c141418f8766 0xcb42b786b906aa)) (q (w 0x11e425380930ab6 0x12b425b84550ba6 0x8a408e85e30972 0x61e14583fa8127) (w 0x162a0c8c0af0c79 0x65e2cc81938006 0x106021804103bd 0x10e2c780030b01))) (q (q (w 0x16320cdc15d0b1d 0xeac32941a18356 0x6ae10482a28353 0x140a0d4c1a9039d) (w 0xca0d6c50101f2 0x114422240338642 0x24a0d9c2290cf6 0xc0b940938672)) (q (w 0xde12e803682e7 0x28a05ec0bd01a9 0xcc409040a385fa 0xc9412a82dc8243) (w 0x2ce05980d48387 0x7461ca85450745 0x7562d9800f0b05 0x8fc329818500e9)))) (q (q (q (w 0x9ba03ac201031a 0x3520c2c187056a 0x76406a418783b6 0x2ee05d80d4831b) (w 0x3520ecc1dd01a9 0x2bc06a40a98152 0x76e0f080d4815f 0x3520eec1e301a9)) (q (w 0x86406a414f829e 0x5ee0bd80d483c3 0x3520f1c61d01a9 0x1a6c06a41e78bae) (w 0x7b634a80d483d7 0x3520f9c6c701a9 0x27c06a41f58d22 0x57e0af80d4813f))) (q (q (w 0x352053c0a701a9 0x2fc06a40498092 0x80e33180d4817f 0x352018c03101a9) (w 0xbc06a419f833e 0x3560c880d4805f 0x6460f2803b01c5 0x12bc04e806903a5)) (q (w 0xb2034c4b90812 0x7f40d5402d85ce 0x112426081a8813b 0xee0f9803a8353) (w 0x14d42cc81b90c75 0x2cc2818113013e 0x6360fb8595031a 0x140a049c093076d)))))) (q (q (q (q (q (w 0x43c08980e30166 0x6ac24f85988357 0x7b405b818d0b2a 0x34c0178186816f) (w 0x140a017c14f016e 0x11c1fa40b78226 0x77c2818157014e 0x8fc2c6821f0246)) (q (w 0x11540db8129046e 0x29e2ca83b50972 0x38c09f80470ccd 0x10e4059812d030e) (w 0x29c26a83b50972 0x63401785350076 0x1dc281403b8b2a 0x14d41da84b908aa))) (q (q (w 0xec2ca818d005e 0x4fc064813c805f 0x12b42e981308077 0x1de29a8173076a) (w 0x29e31c82290219 0x133203bc0770a7d 0x89c1f6403f807e 0x744358806a821b)) (q (w 0x12b42e98497071e 0x9e2035c4b5094a 0x19f2091c33f068e 0x89c35b4129871e) (w 0x11140a284870c8a 0x11d425685d3071e 0x4b61df84af0982 0x13c434683b509de)))) (q (q (q (w 0xd0414f413189f2 0x174c2e4816b072e 0x4c609884f6827b 0x4c6098800f0295) (w 0xe3c24b85d302d1 0x19ac1c784ee82af 0x1da0b4c4f9043e 0x32c05c409f813e)) (q (w 0x3e42cc40b982a2 0x53c03b41518b16 0x1a409c81cc829f 0x6d411a860102fe) (w 0x4340b683a50466 0xca415485990ade 0x43c2c8835b0066 0x12b42e984b90812))) (q (q (w 0x1632019c4b5094a 0xecc1c28033023a 0xaf42e240338b2a 0xfac100816080d3) (w 0xe542b78229046e 0xad41ae83290b32 0xe841d2803d0552 0x1154087855d0b22)) (q (w 0xba425685d30972 0x129403484d50066 0x16541c283b3096a 0xa9c036410d8592) (w 0x47a09cc2bf06ba 0x4e4036804503ca 0x10a022c07700ca 0xe7c1648599071e))))) (q (q (q (q (w 0xe142ca80450552 0x6e408784b5094a 0xcc174810d034e 0x135416481170296) (w 0xecc25a84a500d2 0xce05b8595070a 0x66a022c0650321 0x6e42cc806d8c6e)) (q (w 0x16541d984b5094a 0x1160228076816f 0x3fc0a58067016e 0x1354164807d012a) (w 0xf6c25a84a500d2 0x3d4281810f070a 0x165401983b3095e 0xf415c809880cf))) (q (q (w 0xb4411a81c50586 0x3d403384d305a6 0xe142ae8591079a 0x12d425284af08e6) (w 0xfaa033c5950766 0xf427e83c505e6 0x8d411881f90402 0x1b42ca403d803e)) (q (w 0x6d41b3860080db 0x6f41c9806d0466 0x7c01e81cf0756 0x10242ae85910b32) (w 0x174c25784730972 0xecc25a84a5095a 0x19c1c2824f0b2a 0xf603e8044803f)))) (q (q (q (w 0x5c40e580fd0b31 0xf40dc816d04ce 0x26c0a585030162 0x1354033801f012a) (w 0x115421c84a500d2 0xf6c1d984b9096a 0xb2408783850066 0x774017401f8b2a)) (q (w 0xf605481868067 0x1da022c49700b5 0x2d4016405b80be 0x47408b84ec805b) (w 0x19e08981ac80bf 0x184267406985ce 0x344089811b002a 0x43c073866101da))) (q (q (w 0x5405d8066802b 0x16aa00ac1dd00d2 0x1e2de8587000e 0xbc003862d032d) (w 0x7aa030c2e703ba 0x1a033c0150166 0x1840178233077a 0x61c09f806700ee)) (q (w 0x77408780e705ce 0x540fa80310166 0x7cc0054007808e 0x2a023c0d101a6) (w 0x34407081dd03c6 0x1e087800701a6 0x43c003804701c5 0x1e0ee80150166))))))) (q (q (q (q (q (w 0xedc2cd80cf0b19 0x47400ac5a50b42 0x4c42754007800e 0x562023c007022e) (w 0x542003c047000e 0x22c0774047801e 0x3e40ea40618306 0x1a6102815e80cf)) (q (w 0x62036c2050351 0x98409e4019877e 0x19603280768117 0x1da031c06300ed) (w 0x79403b405d80ba 0x2660ed8076812b 0x1da04dc16300ed 0x5d403b40a982ca))) (q (q (w 0x2c617e82b680ef 0x3ca024c1dd0091 0x68c0ef40b3840a 0x15430c40b58136) (w 0x5f42d5405589b6 0x10d427d8136816f 0x23402b825d08ee 0xec0ec40bb88c2)) (q (w 0x19fc093403b817a 0x16f202ac4db00aa 0x10403b81a70476 0x34c00540418152) (w 0x13a203cc07901d6 0x50a067c4f7001e 0x10bc042800100a6 0x66c28b85ac80a7)))) (q (q (q (w 0x164400e408582fa 0xe3c33c8145090e 0x12b42e984af0982 0xb8200ec3bf076a) (w 0x1b3c03c40d38402 0x3860a7819e80f3 0x16840d0806f0b45 0x38e0a7818680df)) (q (w 0x71a037c06f0b35 0x41424a40ed83fe 0x17240c785c10216 0x1692077c3b7095a) (w 0x1a42f7406f80de 0x2a034c00703ba 0x1da031c05b00c6 0x20a02ec0a900ba))) (q (q (w 0x16ca041c089071a 0x14bc01740f38c62 0x6d40288088805f 0x1254246813b0aee) (w 0x31421e40f5822e 0x1d404080910112 0x45c07a8221044a 0x130425c840908aa)) (q (w 0xe2044c3b5095e 0xeb4162865304b6 0x130407782210752 0x125c12e8179095e) (w 0x1a7201cc3b3095a 0xeb40b386530736 0x115407780390752 0x125c25784c10972))))) (q (q (q (q (w 0x125201cc3b3095a 0x22610281170112 0x1d40cc81950171 0x4741b88221091a) (w 0x6c4104848c80eb 0x15dc06180828173 0x12e420484550392 0x37c06380510776)) (q (w 0xeec25c841f0aee 0x8f4112809c80a3 0x9e42218647091a 0x115405885eb0196) (w 0x12dc23c81950972 0x82c03040838772 0x674225869880c3 0x8f436d81e90316))) (q (q (w 0x6e42f786130db2 0x940e040b18306 0x30e004817a804b 0x18a004c00901c9) (w 0xe3c02240ab8156 0x11dc365404584ba 0xb041a281450996 0x165405b85bc818b)) (q (w 0x21e04385aa818f 0x1e2031c0d100c5 0x31a032c13300ca 0x11c2cc400d801a) (w 0x15e404480c70b7e 0x12d425280ad001a 0x159a006c0c70766 0x20421e804b01f6)))) (q (q (q (w 0x34c0fc81af0122 0x8a424f863b00a2 0x31c1d984b908aa 0x16942b0859d008f) (w 0x24a006c05f001a 0x13b427880518d1a 0x36063800d09f2 0x140a02fc19b0b59)) (q (w 0x11a044c50f001e 0x16442cc81170aba 0x8ac08081f0808f 0x12e40ff81bd0ade) (w 0x2b61df84ad0ba6 0x11c0ae80850b7d 0x3c2df40cb818e 0x17240658361032e))) (w 0x31c02383b3095a 0x197 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,572025880273592390),(3,426017),(4,12819341489),(5,9798992004),(6,15033630773),(7,139102516093015),(8,1540298698364862486),(9,1000371018179327176932072439861),(10,1835104),(11,11073994836),(12,14094753694022233456687),(13,4464503908145035452441),(14,314474553374925536367747956802),(15,76473302838155436353822753),(18,1459212463857246245),(19,12102523324816919953412),(20,986407079945412756),(21,10884056434532395089986),(22,123709353599129),(23,84118411313192),(24,138548733771828),(25,10268360756),(27,15238334719805694337064),(28,37783396438941594225705013),(29,35394508869518340020967168556124020744),(30,828752501658509364),(31,32039153918680209994088487),(32,31572897269343962448522644162148106272),(33,14228070502),(34,15237839337042903621719),(35,5771796505),(36,117110606078004),(37,1787965337627672585),(38,1333122117772058631),(39,175930383663129),(40,69827109404769),(41,983027765271100899545273770025),(42,648584321737130009),(44,544961945942655001),(45,84121834545192),(46,6789194542829217570856),(47,8322490470),(48,309521583738395415001283403801),(49,84122774085672),(50,68010047306130619572035624),(51,68177841971287),(52,11806605326642215026729),(53,1697926885419909167),(54,1878069771338424340),(55,15033172055),(57,14093884498194371297303),(58,517287690242774682778867953177288954576949),(59,6789194543930004275240),(60,7969952807728964640904),(61,1860056472005165118),(65,37783396452457890665799712),(66,8523817047),(67,69827042222167),(68,959352490859372572),(69,15237582630763155349583),(70,12101528030948404568089),(71,210015244574814),(73,572023680243867714),(74,12416393256),(75,124825391345890243123552265),(76,12415565864),(77,11745419304),(78,1842040974185308206),(79,12616892456),(80,16913170556),(81,4612122917624860950560),(83,572025877991751712),(84,11208286248),(85,959350843269783592),(86,13909417057453114564641),(87,117107988783156),(88,53175123724252844287034467904559136774),(89,563016480049242132),(90,828759649960509480),(91,8523808855),(92,563016476895027232),(93,1042376646128257075647577661465),(94,117108525670452),(95,959348643239198744),(97,139100905914420),(98,4686036001306335420441),(99,120),(101,8321933337),(102,196819762864198),(103,5608368711287790272536),(105,175926021627949),(106,9298118361792853803060),(108,954847243776589908),(112,117108256440360),(113,101165002293288),(116,14020912673427523215401),(118,1387177408666705940),(120,1585335794820947993),(121,208924121587765),(124,712789),(129,1441220604396478505),(132,188022595969049),(136,544992184458666016),(138,12987210473002788159575),(140,14647106646730057334788),(144,1585320400987480096),(145,15053115179580162408514),(146,544988884782882845),(148,202318663180305),(149,544974042382540825),(150,113945944534681756392677442),(154,911161349156650691078725697564),(160,66524010643485),(162,1720444885033345118),(163,69827109380183),(164,572017631654445088),(166,1736824),(167,11073388584),(168,1736830),(169,14020966716627682312237),(170,1261055727171215380),(171,1860056472005099558),(173,544983385614000148),(180,860271100101074968),(182,202317387923497),(183,563016477431955488),(187,1540300898462031959),(192,66524010586141),(193,544958097047887892),(194,14021002745424701399048),(195,101166076821556),(196,1540282755446259737),(199,544992185599803414),(201,116556689252439),(202,1585335794821341216),(203,14228111481),(207,117108995465268),(210,11990775497364351410180),(214,14228357148),(217,572025879065493529),(225,972894631258988692),(235,4464503915840610148361),(236,103365100077108),(240,139100905775156),(243,1013430876732858420),(247,1540282205959020614),(249,10268745780),(253,1441221702901375008),(257,117110337478708),(259,66526963794007),(262,487302462251557303297562401978346656563206),(315,217710416355372),(316,15053020595190753755202),(337,1842030525603495980),(432,1540300898461999129),(444,175928370495529),(514,8120721416),(516,3547445),(522,3252501),(527,3547417),(535,3252519),(540,3547433),(542,1783483730447679532),(554,3547457),(557,3318085),(558,3318109),(564,14610298737421724516418),(569,3416405),(572,3514721),(586,66524614721568),(587,3383655),(591,69827109027872),(594,3481969),(605,69827108970525),(608,3416445),(609,80273342496888),(610,563017031751532604),(638,262470492037476332793191841836),(691,544953148775776264),(693,89471357796387604540751878),(699,544953148775776276),(728,66526292287513),(737,572025880273731646),(740,3383639),(741,1720444884832018494),(745,3383679),(750,3449209),(755,1441221708136013856),(759,175925887311904),(764,262470492258846274375257702404),(766,3514697),(775,1441220603456757785),(778,1333088032240345093),(779,15237506057473788264470),(784,12544200348022960955463),(785,572025880273715260),(787,544992186069606422),(789,116556756279380),(792,208915598762037),(797,69827108929568),(800,66525822746632),(802,210015244632123),(808,563016480049487932),(809,1711436586065690677),(811,101166210342935),(827,1139529467276009625),(834,23623114839),(836,175926021685289),(838,67),(848,981897982155882520),(857,1720444884026613847),(860,1585320401457225760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2608733,get4 s2608733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2608733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1acc02583990c81 0x10f4012831504ea 0x4c00c845b08ba 0x12b42e984b908aa) (w 0x130431882050006 0xe2406383b3095e 0x6fc00d85af070e 0x1b405981cf03a6)) (q (w 0x3b42578349040a 0x31c1d984b90812 0xecc25c841f02aa 0xeb404b4013818e) (w 0x3242bc818f01b6 0x4c2e480c706c2 0x12e420f800d0196 0x31c02383b3095a))) (q (q (w 0x11a408c826a801b 0x31c00181850bf2 0x31c0eb84048027 0x16bc04280c68037) (w 0x25c0094025808e 0x63c0088343075a 0x12bc26080c90312 0x33425b85fd0b92)) (q (w 0xecc256849704ba 0x12b42e48109018e 0x9a009c0c70766 0x4c0124027834a) (w 0x24404080cb0036 0x9a006c047001a 0x34277401381ae 0x9600684ea8037)))) (q (q (q (w 0x9e34682050071 0x31c00d8003019e 0x9da006c00d004a 0x164200dc10700a6) (w 0x24c063402580ce 0x12e25d80c6808f 0x31c0dd811b02dd 0x39c05580ea80a7)) (q (w 0x14c26b4067801a 0x17c173809500ca 0x163c006806f0086 0x18c0334053818e) (w 0x1d2031c00d00f2 0x115420484c108f2 0xedc25c84af096e 0x31c34685a700a6))) (q (q (w 0x9c0634053840a 0x484015402780a6 0x47401b86b903de 0x943468335040e) (w 0x11e425685c904ba 0xae06383b5096e 0x4bc28781bb0281 0xb9c032806309ba)) (q (w 0x17c04a802b002a 0x31c007800d004e 0x14201bc5990057 0xac01b80518b22) (w 0x1a340234053818e 0x19409484d4808f 0x1294029858d05ce 0x25401b83b5096a))))) (q (q (q (q (w 0x31c015858f001a 0x51c06381930057 0x9e063802700be 0x48c05681530545) (w 0xefc3468229093e 0x12e422a8205018e 0x164401bc4af0982 0x115400c84c5061e)) (q (w 0xedc25685d30972 0x16641df857d040a 0x51406380270056 0x163c1db84ad0ba6) (w 0x14e01380c70b32 0x31c01380510b31 0x1ac09a862080a3 0x172c01f83a9035e))) (q (q (w 0x23c0ab807b01a6 0x15f434684bb0452 0x11cc25c84550b22 0x191425a84a5095e) (w 0x163c0298051071e 0x16641db84ad0ba6 0x9e063802b004e 0xa3c11480370b85)) (q (w 0xefc10286530c46 0xae25784c1018e 0xe141f081f706f1 0x115419382b902da) (w 0xeec25a84a50972 0x5406380270b2e 0x494063857d0112 0xde0638027002a)))) (q (q (q (w 0x165c00682e70ced 0x140a01bc0370afa 0xde2cc80370096 0x164400a804702a1) (w 0xf8201fc0370592 0x18ec34481f7003e 0x12e422a81510452 0x9c06381b9076a)) (q (w 0xdc16481ad0642 0x5440258597007e 0x20a00fc0370592 0x164406380270d1a) (w 0xde00a801f023a 0x3401b802d0a05 0x174c00c802a806f 0xed425c84ad08aa))) (q (q (w 0x31c1028037032e 0x31a00cc01f0b22 0x9c0dc80190282 0x11e434280148033) (w 0x31c00c83b5096e 0x31c0068089005a 0x1a3401c801a801b 0x3a425685c90872)) (q (w 0x40c25784c10812 0xed425c84550bde 0x640638027040a 0x12bc26080f3001a) (w 0x31c00c800f076a 0x3606380270302 0xc00680850b15 0xca006c0c70032)))))) (q (q (q (q (q (w 0x660068031001e 0x16f200dc00d01c1 0x79a00fc595010e 0x3400f8015063a) (w 0x6600680310032 0x8e42bb80a90cad 0x38c0fb807d01aa 0x11540038099013e)) (q (w 0x6427b83bb0972 0x8c009401f801a 0x2340c1825d01ba 0x17f425c841f00ae) (w 0x17c00f83bb096e 0x13dc1648597000e 0x4e00685750032 0x4c007801909d5))) (q (q (w 0x125432b8576803f 0x1c015c09b004f 0x38c0fb80c300fa 0x4c00f8099013e) (w 0x4fc02c401f801a 0x3405e81e103b2 0x10e402680b0805b 0x60c25c807f08aa)) (q (w 0x140c0dc855d0776 0x6e4003805f005a 0x6400f84eb004a 0x3e0068013001e) (w 0x16f400780b70b29 0xbc275400f801e 0x2bc0c34013801a 0x2a405f4019801a)))) (q (q (q (w 0x264071816903be 0xf4a00fc00d001e 0xeb432882a1041a 0x63c01a86170022) (w 0x7dc05f862704ba 0x27c07180c109de 0x125c00d801f0132 0x12bc25684c10b92)) (q (w 0x34009868d001e 0xcc2754011876e 0xc3408a401b801a 0xb24034401f89c2) (w 0x341db84b908aa 0x2742f74025801e 0x65408880a304f2 0xa435080070526))) (q (q (w 0x12e422a80bd0386 0x3c1db84b708f2 0x94277825d09e2 0x7c006868d0022) (w 0x4400a802505d6 0x6c1db84b708f2 0x188c00b4015801e 0x1240fb81e705f2)) (q (w 0x5e00682c9033e 0x5dc00285e709f9 0x172425c84550116 0x97408883b7095a) (w 0x1a3400380b909f2 0x5c277800d09e2 0x6c008800f002a 0x460dc860e800b))))) (q (q (q (q (w 0x3c42cc855d0039 0x11e4164858f0a06 0x38c05e83b7096e 0x56006800f0132) (w 0x26428380450a21 0x1f400a815b001a 0xedc25680e3017a 0x560068099001e)) (q (w 0x4ac2b5836d00e5 0x401180210c2a 0x1c420a842f014a 0x7ec2f38567087a) (w 0x164400381830172 0x174c25c843908aa 0x3402b83bb095a 0x3dc00782c90003))) (q (q (w 0x5e0028599002a 0x1c03080010a21 0x5c006868d0b22 0x1400a800f0592) (w 0x600280150b62 0x1240fb80a7001d 0x13d42ca80070b7a 0x172002c00d0002)) (q (w 0x1c02a80410012 0x16540fb84c304ba 0x26404f80190406 0x1400085ab029e) (w 0x42ca4015801a 0x7dc01d850c802f 0x2ec22985ef0022 0x3c16480070372)))) (q (q (q (w 0x16ac00a80570ae2 0x340028001002e 0x1600680c28003 0x53a007c00d03e5) (w 0x340034011801a 0x560068098800f 0x27a00bc00d0079 0x340714019801a)) (q (w 0x3c00b800a801b 0x4a005c0150022 0x2d403b40138006 0x3c00580d900b6) (w 0x26c00a80110002 0x3c01384e8801f 0x7dc002809b0b0e 0x54006807d0032))) (q (q (w 0xed2007c001000e 0x160c2c3858b025a 0x16242c0857d0ab2 0x12007c001001e) (w 0x534050801b0056 0x640fb800101f2 0x1c00a800d00fa 0x6cc0cb4005801e)) (q (w 0x7dc00080130086 0x36002800f0032 0x2a4020800900ed 0x54008800b00b6) (w 0x16ac003801903ee 0x3a004c00d0b2a 0x16542d58005018a 0x16f4006800909ea))))))) (q (q (w 0xc2de4005801a 0x18aa001c0010b16 0x1c000814901f2 0x1e00281b90036) (w 0xe00380030035 0x114c2ee83b70299 0x6e40018001009e 0x8151000a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h36 h44 h52 h56 h58 h59 h64 h91 h96 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2608733 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1511 32),Z3327,(R u1 Z3 1)⟩,⟨Z462,(R u101 Z1898 101),Z3747,Z462⟩,⟨(R u15 Z728 15),Z2336,Z3950,(R u15 Z728 15)⟩,⟨(R u85 Z1064 85),(R u37 (R u21 Z2720 21) 37),(R Z4117 u115 115),(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 (R u15 Z1556 15) 32),Z3458,(R u1 Z43 1)⟩,⟨Z481,(R u37 Z1972 37),Z3826,Z481⟩,⟨Z790,Z2371,Z4007,Z790⟩,⟨(R u21 Z1144 21),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4138 u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1659,Z3525,(R u65 Z116 65)⟩,⟨Z512,(R u57 Z2067 57),Z3874,Z512⟩,⟨Z894,Z2399,Z4032,Z894⟩,⟨(R Z1256 u27 27),(R u57 Z3111 57),(R Z1256 u27 27),(R Z1256 u27 27)⟩⟩,⟨⟨Z178,Z1782,Z3654,Z178⟩,⟨Z600,(R (R Z2193 u44 44) u59 59),Z3918,Z600⟩,⟨(R Z962 u27 27),(R Z2511 u50 50),Z4085,(R Z962 u27 27)⟩,⟨(R u91 Z1422 91),(R (R Z3209 u122 122) u125 125),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1515 32),Z3339,(R u65 Z22 65)⟩,⟨Z469,(R u37 Z1908 37),Z3760,Z469⟩,⟨(R u15 Z736 15),Z2342,Z3955,(R u15 Z736 15)⟩,⟨(R u21 Z1080 21),(R u56 Z2768 56),Z4122,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R u15 Z1563 15) 32),Z3493,(R u65 Z64 65)⟩,⟨Z488,Z2011,Z3833,Z488⟩,⟨(R u32 Z796 32),Z2382,Z4014,(R u32 Z796 32)⟩,⟨(R u32 Z1187 32),(R u57 Z2924 57),(R Z4149 u115 115),(R u32 Z1187 32)⟩⟩,⟨⟨Z149,(R u37 (R u1 Z1678 1) 37),Z3564,Z149⟩,⟨(R u15 Z519 15),Z2117,Z3881,(R u15 Z519 15)⟩,⟨(R Z908 u50 50),Z2435,(R Z4040 u107 107),(R Z908 u50 50)⟩,⟨Z1296,(R u57 Z3124 57),Z1296,Z1296⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3665,(R Z323 u5 5)⟩,⟨Z615,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3929,Z615⟩,⟨Z1001,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4091,Z1001⟩,⟨(R u21 Z1449 21),(R (R Z3233 u59 59) u64 64),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1519,Z3408,(R u65 Z31 65)⟩,⟨Z473,(R u37 Z1915 37),Z3769,Z473⟩,⟨(R u15 Z778 15),Z2347,(R Z3960 u127 127),(R u15 Z778 15)⟩,⟨(R u85 Z1107 85),(R u56 Z2812 56),(R Z4127 u107 107),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1609 32),Z3505,(R u65 Z69 65)⟩,⟨Z496,Z2020,Z3860,Z496⟩,⟨Z818,Z2387,Z4020,Z818⟩,⟨(R u32 Z1193 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4157 u124 124),(R u32 Z1193 32)⟩⟩,⟨⟨(R u36 Z156 36),(R u36 Z1727 36),Z3614,(R u36 Z156 36)⟩,⟨(R u91 Z541 91),(R (R Z2141 u44 44) u58 58),Z3899,(R u91 Z541 91)⟩,⟨(R u114 Z925 114),(R (R Z2456 u44 44) u64 64),Z4045,(R u114 Z925 114)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1876 37),Z3680,(R u1 Z408 1)⟩,⟨(R u15 Z621 15),(R u37 Z2285 37),Z3934,(R u15 Z621 15)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2616 u52 52) u59 59),(R Z4097 u124 124),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1470,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1545,Z3418,(R u1 Z37 1)⟩,⟨Z477,(R u37 Z1961 37),Z3787,Z477⟩,⟨(R u15 Z784 15),Z2361,(R Z3998 u107 107),(R u15 Z784 15)⟩,⟨(R u21 Z1131 21),(R u56 Z2862 56),(R (R Z4132 u107 107) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3515,(R u1 Z92 1)⟩,⟨Z500,(R u56 (R u36 Z2028 36) 56),Z3864,Z500⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z2392 15),(R Z4027 u115 115),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4161 u127 127),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z162,(R u36 Z1770 36),Z3632,Z162⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2167 u105 105) u122 122),Z3913,(R (R Z588 u28 28) u44 44)⟩,⟨Z942,Z2483,Z4081,Z942⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z3184 u58 58) u64 64),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R Z1888 u5 5) 37),Z3721,(R u65 Z434 65)⟩,⟨Z692,Z2329,(R Z3939 u127 127),Z692⟩,⟨(R u21 Z1044 21),Z2700,(R Z4101 u127 127),(R u21 Z1044 21)⟩,⟨(R u32 Z1501 32),Z3321,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1512 32),Z3328,(R u1 Z5 1)⟩,⟨Z463,(R u101 (R Z1904 u69 69) 101),Z3749,Z463⟩,⟨(R u15 Z730 15),Z2339,(R Z3951 u107 107),(R u15 Z730 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R u85 Z2736 85) 101),Z4118,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1557 32),Z3467,(R u1 Z44 1)⟩,⟨Z482,(R u37 Z1974 37),Z3828,Z482⟩,⟨(R u32 Z791 32),Z2372,Z4008,(R u32 Z791 32)⟩,⟨(R u85 Z1157 85),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4139,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1666 1) 37),Z3557,(R u65 Z117 65)⟩,⟨(R u15 Z513 15),(R u57 Z2070 57),Z3875,(R u15 Z513 15)⟩,⟨Z897,(R u15 Z2400 15),(R Z4033 u127 127),Z897⟩,⟨Z1288,(R u57 Z3112 57),Z1288,Z1288⟩⟩,⟨⟨Z181,(R u36 Z1819 36),Z3658,Z181⟩,⟨Z612,(R (R Z2194 u44 44) u59 59),Z3921,Z612⟩,⟨(R u91 Z967 91),(R u114 Z2580 114),Z4086,(R u91 Z967 91)⟩,⟨(R u91 Z1423 91),(R Z3210 u122 122),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1516 32),Z3341,(R u65 Z23 65)⟩,⟨Z470,(R u37 Z1910 37),Z3762,Z470⟩,⟨(R u15 Z743 15),Z2343,Z3956,(R u15 Z743 15)⟩,⟨(R u21 Z1081 21),(R u56 Z2769 56),(R Z4123 u127 127),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u15 Z1569 15),Z3495,(R u65 Z65 65)⟩,⟨Z489,(R u36 Z2016 36),Z3854,Z489⟩,⟨(R u32 Z797 32),Z2383,(R Z4015 u127 127),(R u32 Z797 32)⟩,⟨(R u56 Z1189 56),(R u57 Z2925 57),(R (R Z4151 u115 115) u124 124),(R u56 Z1189 56)⟩⟩,⟨⟨(R u36 Z150 36),(R u101 (R u65 Z1692 65) 101),Z3570,(R u36 Z150 36)⟩,⟨Z521,Z2135,Z3883,Z521⟩,⟨Z920,Z2437,Z4041,Z920⟩,⟨Z1305,Z3129,Z1305,Z1305⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3666,(R (R Z352 u69 69) u79 79)⟩,⟨Z616,(R (R (R Z2274 u100 100) u107 107) u124 124),(R Z3930 u107 107),Z616⟩,⟨(R (R Z1011 u28 28) u52 52),Z2610,Z4092,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u21 Z1452 21),(R (R Z3234 u59 59) u64 64),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1520,Z3412,(R u65 Z32 65)⟩,⟨Z474,Z1958,Z3773,Z474⟩,⟨(R u32 (R u15 Z780 15) 32),Z2348,Z3984,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u85 Z1108 85),(R u56 Z2814 56),(R Z4128 u107 107),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1614 32),Z3506,(R u65 Z71 65)⟩,⟨Z497,(R u36 Z2022 36),Z3861,Z497⟩,⟨Z821,Z2388,Z4023,Z821⟩,⟨(R u32 Z1196 32),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4158,(R u32 Z1196 32)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1737 u50 50),Z3616,(R u36 Z157 36)⟩,⟨(R u91 Z546 91),(R (R Z2143 u44 44) u58 58),Z3905,(R u91 Z546 91)⟩,⟨(R u114 Z929 114),(R (R Z2458 u44 44) u64 64),(R Z4047 u124 124),(R u114 Z929 114)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z3180 u58 58) u64 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1879 37),Z3708,(R u1 Z414 1)⟩,⟨(R u15 Z622 15),(R u37 Z2287 37),Z3935,(R u15 Z622 15)⟩,⟨Z1029,(R (R Z2618 u52 52) u59 59),(R Z4098 u124 124),Z1029⟩,⟨(R u85 Z1475 85),Z3317,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1548 u96 96),Z3432,(R u1 Z38 1)⟩,⟨Z478,(R u37 Z1969 37),Z3789,Z478⟩,⟨(R u32 (R u15 Z785 15) 32),Z2362,Z4000,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u21 Z1133 21),(R u56 Z2863 56),(R Z4134 u115 115),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u32 Z1630 32) u64 64),Z3517,(R u1 Z102 1)⟩,⟨Z501,(R u36 Z2029 36),Z3866,Z501⟩,⟨(R u21 (R u1 Z849 1) 21),Z2394,Z4028,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4165 u124 124),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z172,(R u36 Z1771 36),Z3635,Z172⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2168 u105 105) u122 122),(R Z3915 u124 124),(R (R Z589 u28 28) u44 44)⟩,⟨Z943,Z2484,Z4082,Z943⟩,⟨(R (R Z1338 u89 89) u122 122),Z3199,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1890 101),Z3733,(R (R Z455 u89 89) u105 105)⟩,⟨Z719,Z2330,Z3942,Z719⟩,⟨(R u21 Z1046 21),(R u37 (R u21 Z2710 21) 37),(R Z4102 u127 127),(R u21 Z1046 21)⟩,⟨(R u32 Z1503 32),Z3322,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1513 32),Z3337,(R u1 Z9 1)⟩,⟨Z465,(R u37 Z1906 37),Z3756,Z465⟩,⟨(R u15 Z731 15),Z2340,Z3952,(R u15 Z731 15)⟩,⟨(R u21 Z1077 21),Z2753,Z4119,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 (R u15 Z1561 15) 32),Z3488,(R u1 Z45 1)⟩,⟨Z484,Z1983,Z3829,Z484⟩,⟨(R u32 Z793 32),Z2373,(R Z4011 u124 124),(R u32 Z793 32)⟩,⟨(R u85 Z1167 85),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z4140 u127 127),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1672 1) 37),Z3559,(R u65 Z126 65)⟩,⟨Z516,(R u57 Z2076 57),Z3876,Z516⟩,⟨Z900,(R u15 Z2401 15),Z4037,Z900⟩,⟨Z1293,(R u57 Z3117 57),Z1293,Z1293⟩⟩,⟨⟨Z184,(R u36 Z1822 36),Z3661,Z184⟩,⟨Z613,(R (R Z2195 u44 44) u59 59),Z3922,Z613⟩,⟨(R u91 Z970 91),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R Z4089 u115 115),(R u91 Z970 91)⟩,⟨(R u91 Z1428 91),Z3231,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1517,Z3352,(R u65 Z26 65)⟩,⟨Z471,(R u37 Z1911 37),Z3763,Z471⟩,⟨(R u15 Z748 15),Z2345,(R Z3958 u124 124),(R u15 Z748 15)⟩,⟨(R u21 Z1085 21),(R Z2778 u50 50),(R Z4124 u107 107),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u15 Z1573 15),Z3500,(R u65 Z67 65)⟩,⟨Z492,(R u56 (R u36 Z2017 36) 56),Z3858,Z492⟩,⟨Z814,Z2385,(R Z4016 u127 127),Z814⟩,⟨(R u32 Z1190 32),(R u57 Z2926 57),(R Z4152 u115 115),(R u32 Z1190 32)⟩⟩,⟨⟨(R u36 Z151 36),Z1712,Z3596,(R u36 Z151 36)⟩,⟨(R u15 Z525 15),(R (R Z2138 u44 44) u58 58),Z3886,(R u15 Z525 15)⟩,⟨Z923,Z2439,(R Z4043 u115 115),Z923⟩,⟨(R (R Z1310 u28 28) u58 58),Z3158,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z404,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3668,Z404⟩,⟨Z617,(R u37 Z2278 37),Z3931,Z617⟩,⟨(R (R Z1013 u28 28) u52 52),Z2613,Z4093,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u21 Z1458 21),(R (R Z3236 u59 59) u64 64),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1533,Z3415,(R (R u65 Z34 65) u69 69)⟩,⟨Z475,(R u37 Z1959 37),Z3774,Z475⟩,⟨(R u15 Z781 15),Z2351,Z3991,(R u15 Z781 15)⟩,⟨Z1129,(R u56 Z2815 56),(R (R Z4130 u107 107) u124 124),Z1129⟩⟩,⟨⟨Z88,(R u32 Z1620 32),Z3510,Z88⟩,⟨Z498,(R u56 (R u36 Z2023 36) 56),Z3862,Z498⟩,⟨(R u21 (R u1 Z836 1) 21),(R u15 Z2389 15),(R Z4024 u107 107),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4159,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u36 Z159 36),(R u114 Z1755 114),Z3619,(R u36 Z159 36)⟩,⟨Z565,(R (R Z2164 u105 105) u122 122),(R Z3908 u107 107),Z565⟩,⟨Z930,(R (R Z2460 u44 44) u64 64),Z4048,Z930⟩,⟨Z1325,(R (R Z3181 u58 58) u64 64),Z1325,Z1325⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1882 37),Z3716,(R u1 Z420 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z2299,(R Z3937 u124 124),(R (R Z670 u69 69) u79 79)⟩,⟨Z1036,(R (R Z2619 u52 52) u59 59),Z4099,Z1036⟩,⟨(R u85 Z1481 85),Z3318,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1550 u96 96),Z3436,(R u1 Z39 1)⟩,⟨Z479,(R u37 Z1970 37),Z3816,Z479⟩,⟨(R u32 (R u15 Z787 15) 32),Z2367,(R Z4003 u115 115),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u21 Z1140 21),(R u56 Z2869 56),Z4135,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3521,(R u1 Z103 1)⟩,⟨Z504,(R u56 (R u36 Z2030 36) 56),Z3868,Z504⟩,⟨(R u85 (R u65 Z862 65) 85),(R u15 Z2395 15),Z4029,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u57 Z1242 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4166 u124 124) u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨Z173,(R u36 Z1773 36),Z3639,Z173⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2169 u122 122),Z3916,(R (R Z590 u28 28) u44 44)⟩,⟨Z946,Z2485,(R Z4083 u107 107),Z946⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z3205 u122 122) u125 125),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z459,(R u101 Z1892 101),Z3742,Z459⟩,⟨Z720,Z2332,Z3944,Z720⟩,⟨(R u21 Z1057 21),(R u37 (R u21 Z2716 21) 37),(R Z4114 u107 107),(R u21 Z1057 21)⟩,⟨(R u32 Z1504 32),Z3323,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1514 32),Z3338,(R (R u1 Z18 1) u5 5)⟩,⟨Z466,(R u37 Z1907 37),Z3758,Z466⟩,⟨(R u15 Z734 15),Z2341,(R Z3954 u115 115),(R u15 Z734 15)⟩,⟨(R u21 Z1078 21),(R u56 Z2767 56),(R Z4121 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z61,(R u32 Z1562 32),Z3491,Z61⟩,⟨Z486,(R u101 Z1999 101),Z3830,Z486⟩,⟨(R u32 Z794 32),Z2374,(R Z4012 u124 124),(R u32 Z794 32)⟩,⟨Z1182,(R u57 Z2923 57),(R Z4148 u115 115),Z1182⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z3560,Z141⟩,⟨(R u15 Z517 15),(R u57 Z2080 57),Z3880,(R u15 Z517 15)⟩,⟨(R Z906 u50 50),(R u15 Z2402 15),Z4039,(R Z906 u50 50)⟩,⟨Z1294,(R u57 Z3118 57),Z1294,Z1294⟩⟩,⟨⟨Z284,(R u36 Z1831 36),Z3663,Z284⟩,⟨Z614,Z2262,Z3927,Z614⟩,⟨Z989,(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z4090 u115 115),Z989⟩,⟨Z1434,(R (R Z3232 u59 59) u64 64),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1518,Z3388,(R u65 Z27 65)⟩,⟨Z472,(R u37 Z1913 37),Z3765,Z472⟩,⟨Z777,Z2346,Z3959,Z777⟩,⟨(R u85 Z1104 85),(R u56 Z2811 56),(R (R Z4126 u107 107) u115 115),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1608 32),Z3501,(R u65 Z68 65)⟩,⟨Z495,(R u56 Z2019 56),Z3859,Z495⟩,⟨Z816,(R u15 Z2386 15),Z4017,Z816⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u57 Z2928 57),(R (R Z4153 u115 115) u127 127),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z155,(R u36 Z1723 36),Z3613,Z155⟩,⟨(R u15 Z530 15),(R (R Z2140 u44 44) u58 58),Z3896,(R u15 Z530 15)⟩,⟨(R u114 Z924 114),Z2444,Z4044,(R u114 Z924 114)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3168,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z406,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3670,Z406⟩,⟨(R u15 Z619 15),(R u37 Z2284 37),(R Z3933 u115 115),(R u15 Z619 15)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2615 u52 52) u59 59),Z4094,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u21 Z1464 21),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R u21 Z1464 21),(R u21 Z1464 21)⟩⟩⟩,⟨⟨⟨Z35,Z1544,Z3417,Z35⟩,⟨Z476,(R u37 Z1960 37),Z3784,Z476⟩,⟨(R u32 (R u15 Z783 15) 32),Z2353,Z3996,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u21 Z1130 21),Z2823,(R Z4131 u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3512,(R u1 Z90 1)⟩,⟨Z499,(R u56 Z2025 56),Z3863,Z499⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z2391 15),Z4025,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1199 32),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4160 u127 127),(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1760 u100 100),Z3620,(R u36 Z161 36)⟩,⟨Z567,(R (R Z2166 u105 105) u122 122),(R Z3911 u115 115),Z567⟩,⟨Z936,(R (R Z2461 u44 44) u64 64),(R Z4049 u127 127),Z936⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z3183 u58 58),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z429,(R u37 Z1885 37),Z3719,Z429⟩,⟨Z671,(R u101 Z2311 101),Z3938,Z671⟩,⟨Z1040,(R (R (R (R Z2698 u100 100) u115 115) u120 120) u124 124),Z4100,Z1040⟩,⟨Z1500,Z3319,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1553,Z3439,(R u1 Z42 1)⟩,⟨Z480,(R u37 Z1971 37),Z3823,Z480⟩,⟨(R u32 Z789 32),Z2368,(R Z4004 u115 115),(R u32 Z789 32)⟩,⟨(R u21 Z1142 21),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4136,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3524,(R u1 Z104 1)⟩,⟨Z505,Z2046,Z3872,Z505⟩,⟨Z883,(R u15 Z2398 15),(R Z4031 u124 124),Z883⟩,⟨(R u57 Z1245 57),(R u57 Z3106 57),(R Z4167 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨Z175,(R u36 Z1774 36),Z3641,Z175⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2191 u44 44) u59 59),(R Z3917 u127 127),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z957 u27 27),Z2487,(R Z4084 u107 107),(R Z957 u27 27)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z3206 u122 122) u125 125),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z460,(R u101 Z1894 101),Z3746,Z460⟩,⟨Z723,Z2335,Z3948,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2719 21) 37),Z4115,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1507,Z3325,Z1507,Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

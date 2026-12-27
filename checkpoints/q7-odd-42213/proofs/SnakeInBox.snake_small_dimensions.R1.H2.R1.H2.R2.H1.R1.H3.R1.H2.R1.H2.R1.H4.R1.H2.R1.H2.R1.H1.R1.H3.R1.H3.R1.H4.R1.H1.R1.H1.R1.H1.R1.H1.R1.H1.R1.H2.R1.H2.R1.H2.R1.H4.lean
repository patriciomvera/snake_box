import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2533797 : Store4 := (node (node (node (node (node (lf 57349) (lf 1080961229026295952) (lf 68725718491165) (lf 3227943)) (node (lf 95118293082253) (lf 8389107765) (lf 56631493189671) (lf 125354526933016)) (node (lf 6375858207) (lf 127008023109831) (lf 1957999) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 62127843434569) (lf 140754200477880) (lf 136354743648356))) (node (node (lf 4630585349) (lf 3557179428) (lf 16980353181) (lf 3162443)) (node (lf 12147990675) (lf 4228341791) (lf 9076870067985174806694) (lf 117658213859356)) (node (lf 204817) (lf 936859236700815496) (lf 62129789829200) (lf 109963377180726)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 68727664902204) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 7010591510958326464662) (lf 14967038159) (lf 3244399)) (node (lf 30238650343447) (lf 680003) (lf 128108474212521) (lf 14362001438)) (node (lf 55528894341157) (lf 1794243) (lf 1007715) (lf 15435874371)) (node (lf 12684992677) (lf 1728709) (lf 16040845503) (lf 12684992677))) (node (node (lf 40134926082057) (lf 1116994424628740264) (lf 6913040483) (lf 117657408552976)) (node (lf 118209782145171) (lf 15369543813) (lf 68727060930637) (lf 14362632278)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 1728691) (lf 123159664394326)) (node (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 141303956250849) (lf 8781505959783715618958)))) (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 123709890977949) (lf 3195179)) (node (lf 44533509398537) (lf 68723570810925) (lf 56631426072614) (lf 131951596797976)) (node (lf 6509813789) (lf 7896134315035445444742) (lf 13503516619794991923246) (lf 100067638165556)) (node (lf 26940786663433) (lf 62128917192781) (lf 8389615707) (lf 138553901154406))) (node (node (lf 1155205) (lf 12416622757) (lf 53332690034775) (lf 3342667)) (node (lf 1286297) (lf 34638576148511) (lf 128108608659625) (lf 15771861020)) (node (lf 303139) (lf 1044949476249731208) (lf 132507192107241) (lf 126456051843126)) (node (lf 1433773) (lf 132506252353681) (lf 1153060609606910172) (lf 1433773))) (node (node (lf 13355835527) (lf 9076653869361651826838) (lf 6510338129) (lf 3187075)) (node (lf 30238650327059) (lf 1728707) (lf 136904835670185) (lf 876574)) (node (lf 99517413531813) (lf 6241787981) (lf 811059) (lf 16107044931)) (node (lf 15906218125) (lf 52232641470535) (lf 1153058959534047422) (lf 15906218125))) (node (node (lf 92919001325703) (lf 12819341499) (lf 1876069) (lf 138548129792016)) (node (lf 1253401) (lf 56630151028807) (lf 139104396091621) (lf 1335403)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 16712130775) (lf 131955757547606)) (node (lf 7583703087) (lf 14967087323) (lf 3195139) (lf 7583703087)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 15101305037) (lf 3326251)) (node (lf 936845489248256140) (lf 139100906021021) (lf 128108608413863) (lf 10469269532)) (node (lf 6509813777) (lf 43985364631620) (lf 16175194287) (lf 117659824472116)) (node (lf 26391030841352) (lf 132505178595529) (lf 16980598971) (lf 16912449643))) (node (node (lf 13221798021) (lf 34088551858198) (lf 52232641437727) (lf 3211615)) (node (lf 12147990661) (lf 12819292335) (lf 136904835915977) (lf 286750)) (node (lf 1351843) (lf 876635) (lf 141303419347153) (lf 13422362691)) (node (lf 1417261) (lf 6107619411) (lf 1153060608667254972) (lf 1417261))) (node (node (lf 1122313) (lf 136901614297269) (lf 141302345490641) (lf 9663922192)) (node (lf 47830836371463) (lf 55530236715013) (lf 876643) (lf 16912449566)) (node (lf 125906229502117) (lf 14027432133) (lf 2023651) (lf 16913031292)) (node (lf 7449468967) (lf 47834259308566) (lf 17249050865) (lf 7449468967))) (node (node (lf 92918464454789) (lf 16845889723) (lf 55531914428452) (lf 92369177608216)) (node (lf 120409073885339) (lf 56630687883271) (lf 139104396091565) (lf 16912769148)) (node (lf 127005338443943) (lf 14966989007) (lf 2023607) (lf 15033262176)) (node (lf 7583703081) (lf 16846151899) (lf 3326211) (lf 7583703081)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 123709890863261) (lf 3227973)) (node (lf 1269907) (lf 139100905906333) (lf 9076870068535266394278) (lf 100066027552796)) (node (lf 6509797401) (lf 114912455614661) (lf 131407143362735) (lf 131953475846196)) (node (lf 101716168335497) (lf 123709085556937) (lf 2072701) (lf 101716168335497))) (node (node (lf 2617434119) (lf 101717107957927) (lf 123710025162959) (lf 3244397)) (node (lf 810733705035399300) (lf 4161241136) (lf 132506789388489) (lf 12214255646)) (node (lf 1351717) (lf 1794253) (lf 8892402629997261095088) (lf 15033172035)) (node (lf 11879686309) (lf 1728659) (lf 17248936159) (lf 11879686309))) (node (node (lf 22541666164741) (lf 136901614280873) (lf 1153045214564942032) (lf 100065222246416)) (node (lf 118207768879251) (lf 125907840344261) (lf 1925347) (lf 12215148598)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 2056403) (lf 126457259802696)) (node (lf 12819226791) (lf 999917328870719638) (lf 17248952545) (lf 12819226791))) (node (node (lf 110512261177481) (lf 8389107771) (lf 1044961022799544484) (lf 13087473688)) (node (lf 14832345229) (lf 113812943986823) (lf 139104127393965) (lf 13087604776)) (node (lf 127005875364007) (lf 13893165199) (lf 2039929) (lf 138553498501216)) (node (lf 132503030849681) (lf 68725987057755) (lf 3178789) (lf 132503030849681))))) (node (node (node (node (lf 548869) (lf 1080961228892078224) (lf 12839366271999406604316) (lf 3309863)) (node (lf 112710479126669) (lf 8389107757) (lf 61029808136231) (lf 126454038577176)) (node (lf 52231030431767) (lf 118211393151111) (lf 62129856897103) (lf 126455112319016)) (node (lf 1384489) (lf 62128917192783) (lf 136905708339384) (lf 138553766936676))) (node (node (lf 4630814725) (lf 4026966052) (lf 139103053652125) (lf 3195211)) (node (lf 1286291) (lf 4228309039) (lf 132506789404901) (lf 123155772080156)) (node (lf 6509764625) (lf 8560226109437932765320) (lf 62129789829168) (lf 117659958689846)) (node (lf 8560118005452542083208) (lf 132506252353737) (lf 68727664771132) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 9076653869361651925158) (lf 1008928926708973774) (lf 3285391)) (node (lf 47830836387863) (lf 811075) (lf 136905372803273) (lf 15033171998)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 1007699) (lf 15436636262)) (node (lf 11611185293) (lf 1810629) (lf 1153058960071049438) (lf 11611185293))) (node (node (lf 79790579942186610048679940) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 118209782145159) (lf 8412634141899923931268) (lf 68727060930605) (lf 15033720928)) (node (lf 56628540153895) (lf 5436465223) (lf 1126035161941164210) (lf 125358687682646)) (node (lf 1450033) (lf 6376104027) (lf 1157563659344281824) (lf 1450033)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 16980353243) (lf 3244331)) (node (lf 792713258540826760) (lf 68723570810909) (lf 60480052314150) (lf 136349643374616)) (node (lf 253977) (lf 8486430125394151096454) (lf 16175194343) (lf 12080144436)) (node (lf 26940786647049) (lf 62128917192777) (lf 8389615675) (lf 16107044971))) (node (node (lf 11074117765) (lf 846777897163571364) (lf 53332690001999) (lf 3178845)) (node (lf 12147957893) (lf 34638307647519) (lf 136905372803303) (lf 131951865233436)) (node (lf 319523) (lf 647245) (lf 141303419363565) (lf 131953610063926)) (node (lf 1532077) (lf 8855446076609906966728) (lf 1153060609606910140) (lf 1532077))) (node (node (lf 11208417415) (lf 9076653868811560468630) (lf 53332622934096) (lf 3219847)) (node (lf 47830836371475) (lf 1859779) (lf 8855486620552901755048) (lf 1925150)) (node (lf 125905692598437) (lf 6241755205) (lf 679987) (lf 16107724912)) (node (lf 3288719399) (lf 47834326425623) (lf 1153056760510791870) (lf 3288719399))) (node (node (lf 110511187370119) (lf 12685107379) (lf 59930162274341) (lf 85772107743256)) (node (lf 1677901832) (lf 56630687899719) (lf 132507057823949) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 16712130743) (lf 138552827412566)) (node (lf 62125695672361) (lf 14832853203) (lf 3227907) (lf 62125695672361)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 16980386013) (lf 3277119)) (node (lf 936845489248256136) (lf 103915996946589) (lf 127008828350631) (lf 10940022812)) (node (lf 794655) (lf 40136872591368) (lf 132507191861423) (lf 123157382692916)) (node (lf 26391030824968) (lf 114912858284177) (lf 2056411) (lf 136355548954736))) (node (node (lf 1105927) (lf 30239925518358) (lf 12913153249393756454942) (lf 3318163)) (node (lf 1286277) (lf 105015844192430) (lf 136904835915945) (lf 1335326)) (node (lf 1368227) (lf 12175328519692063703106) (lf 141303419347121) (lf 13423370312)) (node (lf 3288703013) (lf 5839151123) (lf 17249034479) (lf 3288703013))) (node (node (lf 22541666164743) (lf 101717107875993) (lf 1153045214564942032) (lf 10939924496)) (node (lf 47832447049751) (lf 11953832472922519257092) (lf 1007723) (lf 11275624488)) (node (lf 125905692565637) (lf 14832771277) (lf 2023635) (lf 117661166649416)) (node (lf 4228243471) (lf 51682885550102) (lf 17249050849) (lf 4228243471))) (node (node (lf 92919001325701) (lf 9224227824150620029082) (lf 130307766132933) (lf 98966247473176)) (node (lf 119857237680274) (lf 98531217785703672605851654) (lf 139104127590605) (lf 98967321215016)) (node (lf 100616656707719) (lf 16040730831) (lf 16577781975) (lf 15772418144)) (node (lf 62125695639569) (lf 14967070875) (lf 3350935) (lf 62125695639569)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 139103322218653) (lf 3293509)) (node (lf 1466515) (lf 851282596235411612) (lf 8781695141208057757862) (lf 10469531676)) (node (lf 237585) (lf 110514274869385) (lf 8855513644349823500462) (lf 138550545711156)) (node (lf 101716168319113) (lf 132505178579145) (lf 68727731888189) (lf 101716168319113))) (node (node (lf 4764917767) (lf 105015777091751) (lf 15101321431) (lf 3309933)) (node (lf 1237015) (lf 1597507) (lf 132506789388457) (lf 548894)) (node (lf 29140078370853) (lf 1695939) (lf 9445818464107209818288) (lf 15033983072)) (node (lf 12685025453) (lf 14698602707) (lf 17248936127) (lf 12685025453))) (node (node (lf 40133852209157) (lf 136901614280857) (lf 140752589668560) (lf 9664225296)) (node (lf 100615582834823) (lf 15369576645) (lf 2056427) (lf 1335363)) (node (lf 1368103) (lf 15906611405) (lf 2056371) (lf 13422649416)) (node (lf 16040452263) (lf 1108007568553951382) (lf 141304224751857) (lf 16040452263))) (node (node (lf 110512261243017) (lf 68723570860085) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 2080595991) (lf 127008023060679) (lf 8855504637150434525356) (lf 109962437656616)) (node (lf 127005338427527) (lf 16040845519) (lf 141303956185273) (lf 126459138850916)) (node (lf 97318390276241) (lf 68725718605853) (lf 3227941) (lf 97318390276241))))) (node (node (node (node (lf 155655) (lf 1466419) (lf 15101305051) (lf 3326247)) (node (lf 918828892453707908) (lf 8389107741) (lf 60480052543558) (lf 10201423896)) (node (lf 2080612377) (lf 127007486173319) (lf 62129856897071) (lf 131952670539816)) (node (lf 26940786663461) (lf 53331750395977) (lf 140754200363192) (lf 15435915366))) (node (node (lf 1122437) (lf 12685058227) (lf 9298167940976811278492) (lf 3244363)) (node (lf 1482899) (lf 4228309023) (lf 136904835916005) (lf 125354795368476)) (node (lf 794649) (lf 1044945627757707400) (lf 62129789599792) (lf 123157516910646)) (node (lf 483373) (lf 123709085524113) (lf 68726725247036) (lf 483373))) (node (node (lf 13355786375) (lf 9076653869361651925142) (lf 1843297) (lf 3342703)) (node (lf 47830433718279) (lf 1614019) (lf 136905372803241) (lf 15301640222)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 1007667) (lf 1925187)) (node (lf 15906218149) (lf 14765670596) (lf 1153058960071049406) (lf 15906218149))) (node (node (lf 79791760533807327459983364) (lf 4228358203) (lf 15504023779) (lf 125353990062096)) (node (lf 819738705199775878) (lf 1630279) (lf 68726792429645) (lf 15302156388)) (node (lf 56627600613383) (lf 6376005711) (lf 2040055) (lf 126458199326806)) (node (lf 3288719401) (lf 8255168603) (lf 3162371) (lf 3288719401)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 14832853149) (lf 3260715)) (node (lf 936828446616682632) (lf 103916399665309) (lf 128108608643271) (lf 138548666662936)) (node (lf 6509813785) (lf 8486466157489704943750) (lf 132507192058063) (lf 13087703092)) (node (lf 26391030841380) (lf 62128917192721) (lf 2072827) (lf 16108052592))) (node (node (lf 1351813) (lf 1499191) (lf 53332690001951) (lf 3244381)) (node (lf 1253509) (lf 11732412989545260630046) (lf 132506789404873) (lf 136349911810076)) (node (lf 417827) (lf 876621) (lf 132507192107217) (lf 136351656640566)) (node (lf 1532079) (lf 8855446076609906966672) (lf 1153060609606779068) (lf 1532079))) (node (node (lf 13355901063) (lf 101717107974313) (lf 123710025212113) (lf 83572547584016)) (node (lf 47832446984211) (lf 1613893) (lf 893035) (lf 16107044894)) (node (lf 125906229469349) (lf 7315497029) (lf 67076786634802) (lf 16644595832)) (node (lf 4228243495) (lf 51682885648454) (lf 1126035162746568894) (lf 4228243495))) (node (node (lf 110512261111943) (lf 12685107355) (lf 59380406698052) (lf 10200793112)) (node (lf 12416393367) (lf 47833655336967) (lf 132507057823917) (lf 16107462768)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 2023655) (lf 125359358771296)) (node (lf 7583703085) (lf 16846135515) (lf 3252619) (lf 7583703085)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 15101304989) (lf 3350935)) (node (lf 936845489248239752) (lf 139100905971885) (lf 131407143297191) (lf 92369446043676)) (node (lf 1946361873) (lf 43985364631560) (lf 16040911055) (lf 125356405981236)) (node (lf 101716168335525) (lf 132506252353743) (lf 2056379) (lf 138554572243056))) (node (node (lf 2617319431) (lf 34088551759894) (lf 123710025195735) (lf 3309923)) (node (lf 1482909) (lf 4228358193) (lf 128108608430249) (lf 11274616862)) (node (lf 1466531) (lf 1695949) (lf 9445818464107210014928) (lf 14362001475)) (node (lf 4094009381) (lf 1761491) (lf 17249034463) (lf 4094009381))) (node (node (lf 40133852209159) (lf 136901614297257) (lf 123709958095056) (lf 92368640737296)) (node (lf 47832446984199) (lf 11953940561512599404548) (lf 1941739) (lf 12080021539)) (node (lf 125906229436549) (lf 15906513101) (lf 2023603) (lf 123158724870216)) (node (lf 7449600047) (lf 423386199232135190) (lf 17249018097) (lf 7449600047))) (node (node (lf 110511187370117) (lf 1548349) (lf 1062977070778040516) (lf 100065759117336)) (node (lf 1286173) (lf 118211393167559) (lf 139104127590573) (lf 100066832859176)) (node (lf 127005875314855) (lf 14966972615) (lf 16577781943) (lf 131956428636256)) (node (lf 7583703057) (lf 9224371956933029675162) (lf 3178761) (lf 7583703057)))) (node (node (node (lf 1089541) (lf 32988906012708) (lf 16980353229) (lf 3342661)) (node (lf 12147957907) (lf 1564735) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 6509797393) (lf 128107132035271) (lf 1974385) (lf 12214362166)) (node (lf 6789194545579406164104) (lf 114912724066449) (lf 68726792364093) (lf 6789194545579406164104))) (node (node (lf 4765048839) (lf 105015777091735) (lf 15101321423) (lf 3162479)) (node (lf 30238247673875) (lf 565315) (lf 136904835899593) (lf 1597470)) (node (lf 29139809902597) (lf 1794255) (lf 9445818464106941382832) (lf 15301640259)) (node (lf 11879686285) (lf 14430134419) (lf 17248805055) (lf 11879686285))) (node (node (lf 40134925950981) (lf 136901614182553) (lf 140752589652176) (lf 13087408144)) (node (lf 118207768879239) (lf 13490495621) (lf 1941613) (lf 1597603)) (node (lf 30239724216359) (lf 14832738445) (lf 1859795) (lf 131954818023496)) (node (lf 16040583343) (lf 1108003719927611542) (lf 141304224751841) (lf 16040583343))) (node (node (lf 6198790635083801870468) (lf 4094074925) (lf 1062977070777794724) (lf 117657945423896)) (node (lf 4228112407) (lf 118210990497927) (lf 9298240007368015970476) (lf 117659019165736)) (node (lf 127005875298439) (lf 16040714383) (lf 140754200477928) (lf 15772450916)) (node (lf 132503030833321) (lf 68725987057741) (lf 3309861) (lf 132503030833321))))) (node (node (node (node (lf 548871) (lf 3691421747) (lf 139103322218715) (lf 3162411)) (node (lf 113261375774854) (lf 33538661785629) (lf 60480052543526) (lf 15771828248)) (node (lf 253981) (lf 127008023044231) (lf 13503521126143666798638) (lf 138549740404776)) (node (lf 22542605918217) (lf 62127843418185) (lf 2056315) (lf 131956831289446))) (node (node (lf 11074084997) (lf 12685090997) (lf 1826911) (lf 3293515)) (node (lf 12147990681) (lf 4228243487) (lf 128108608659657) (lf 126454307012636)) (node (lf 794641) (lf 1044949476249747592) (lf 62129655382064) (lf 125356540198966)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 139104127525053) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 9076626847213796245654) (lf 53332690051153) (lf 3252619)) (node (lf 47832447000599) (lf 1630403) (lf 132506789159081) (lf 15435874334)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 811091) (lf 1597547)) (node (lf 15906349229) (lf 1761367) (lf 1153058960070918334) (lf 15906349229))) (node (node (lf 92918464454791) (lf 4094124083) (lf 8634112179769926238370) (lf 126453501706256)) (node (lf 963853893275631750) (lf 47834058006599) (lf 110016382146554406048989228) (lf 15436374118)) (node (lf 56628540137479) (lf 7449747535) (lf 16712130791) (lf 15772336214)) (node (lf 62125695688745) (lf 4501428942933745877018) (lf 3187075) (lf 62125695688745)))) (node (node (node (lf 1597573) (lf 3691405331) (lf 139103053766813) (lf 3309867)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 131407277777095) (lf 10469228572)) (node (lf 253969) (lf 1646665) (lf 16175194319) (lf 109963242962996)) (node (lf 22542538801160) (lf 123709085573321) (lf 16980599003) (lf 16644923512))) (node (node (lf 1613957) (lf 34088551858214) (lf 52232909938719) (lf 3342685)) (node (lf 1482905) (lf 12819325111) (lf 132506789404841) (lf 138548935098396)) (node (lf 811043) (lf 647235) (lf 141303419347177) (lf 138550679928886)) (node (lf 1053944579064430754) (lf 1728595) (lf 1139548160517701820) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 101717107974297) (lf 141302345490653) (lf 85771570872336)) (node (lf 30238650327047) (lf 55530505183301) (lf 909419) (lf 16643981342)) (node (lf 125905424130181) (lf 7315628109) (lf 2056439) (lf 16912449603)) (node (lf 3154436111) (lf 51682885648406) (lf 17249050873) (lf 3154436111))) (node (node (lf 84122371432581) (lf 12819325107) (lf 59380406698020) (lf 10939990040)) (node (lf 101165338640520) (lf 56630687948871) (lf 139104396091597) (lf 16644333688)) (node (lf 100617059377319) (lf 14027448519) (lf 2023639) (lf 126458870415456)) (node (lf 3288670225) (lf 14832853147) (lf 3293443) (lf 3288670225)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 139103322218701) (lf 3178821)) (node (lf 1237139) (lf 139100905971869) (lf 9076870068535266394310) (lf 98966515908636)) (node (lf 237593) (lf 43985364615176) (lf 16040911023) (lf 126455917625396)) (node (lf 92919941079177) (lf 123709085573265) (lf 16846119099) (lf 138555109113976))) (node (node (lf 4764803079) (lf 105015777091763) (lf 15101321435) (lf 3178861)) (node (lf 1482885) (lf 516157) (lf 136905372803301) (lf 12080021534)) (node (lf 1859747) (lf 1679555) (lf 9445818464107210014896) (lf 14362894422)) (node (lf 7315234853) (lf 1794259) (lf 17249001711) (lf 7315234853))) (node (node (lf 40134925950983) (lf 136901614297241) (lf 140752589668572) (lf 98965710602256)) (node (lf 100615582834835) (lf 13758963909) (lf 1958123) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 2056419) (lf 125357748158536)) (node (lf 4058562945784431820814) (lf 1108007568553951430) (lf 17249018081) (lf 4058562945784431820814))) (node (node (lf 110512261111941) (lf 4094124085) (lf 1062977070778040484) (lf 10201096216)) (node (lf 6241624093) (lf 127007486189767) (lf 130307497500845) (lf 11274838056)) (node (lf 127004935774343) (lf 16040714439) (lf 16577650871) (lf 136354475212896)) (node (lf 132503030849705) (lf 1810525) (lf 3293449) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 4026966066) (lf 14832738461) (lf 3227975)) (node (lf 1253523) (lf 4228341815) (lf 9076870068535266164902) (lf 109961632350236)) (node (lf 794653) (lf 1044949476249747652) (lf 62129856946225) (lf 13087719478)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 68727664902236) (lf 8560118009301034123428))) (node (node (lf 9597689991) (lf 101717107859607) (lf 14967070935) (lf 3211631)) (node (lf 47830433718291) (lf 581699) (lf 136904835899561) (lf 13422362654)) (node (lf 55528894308389) (lf 1925327) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 15906250925) (lf 1810643) (lf 16846282943) (lf 15906250925))) (node (node (lf 40134926016521) (lf 833265998702641304) (lf 1859683) (lf 109960827043856)) (node (lf 118209782161559) (lf 15369609413) (lf 68727060930661) (lf 13423108168)) (node (lf 56628003282983) (lf 15906480269) (lf 1859763) (lf 138551887888456)) (node (lf 16040452239) (lf 1108007568553853078) (lf 141304224686305) (lf 16040452239))) (node (node (lf 86321394720901) (lf 4094074909) (lf 1892455) (lf 123155503644696)) (node (lf 6375596055) (lf 127007083520135) (lf 9298226494919463764140) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 1712209) (lf 1153058410315186360) (lf 131956697071716)) (node (lf 132503030833297) (lf 68725987057693) (lf 3211559) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf323ccc2eb0799 0x9223cdc2ef0856 0xf5a120c2410aaa 0xf4a124c56f0882) (w 0x157c24c479d85d6 0x15642e145558aaa 0xbc171455f8aa6 0x163c2d483c509d2)) (q (w 0x152c1e7479f876e 0xbc051801a8f43 0x81c11847a3878a 0x16a23d3c0d30f4b) (w 0x15bc1ed47a98b1a 0xf642a983de8f57 0xf7e21c82f507b3 0x1ea23d6c27f043d))) (q (q (w 0x118424247af8b9e 0x1ece2b285808f63 0x15f23dac58d0b59 0x159c25887b78b9e) (w 0x1eee26084748f73 0xf123dec2fb07b9 0x16342d547bf85ae 0x1f0e2e987b48f83)) (q (w 0x1a523e2c4c30b09 0x1a5a3e3c6ad04ba 0x73c11747c9815e 0xe8c22e41cf83a6) (w 0x1f2e103822083a7 0x16c23e6c0af0e11 0x2bc38c47cf89d2 0x183c31986268fa3)))) (q (q (q (w 0x16023e9c1a70666 0x29400d47d58ad2 0x1f6626485828faf 0x18423edc2fd0035) (w 0x912308c1a70be6 0x5cc12047dd8ae2 0x1f862a484708fbf 0x1f2214bc2970b59)) (q (w 0x107c1a147c98152 0xd4419347e3881a 0x1d3400d47e5864a 0x13bc2d846ef8dde) (w 0x163414b474d8846 0xabc0d747e78842 0x15942e7857e8fd3 0x1f6e16387da8fd7))) (q (q (w 0x69a3f6c4dd0b61 0xfbc22b460f8c1e 0xa5e20d829687df 0x1af635986bd0035) (w 0x1fbe36080dd01b2 0x4d436c8577048d 0x81c3d647f18266 0xffc14585a28fe7)) (q (w 0x1f8e3f187a28feb 0xa2c3fbc207043d 0x1fee09f82228ff3 0x168a3ebc0b70fad) (w 0x2cc00d47fd87fe 0x6a3ffc7e30772 0x200616380ad013e 0xf6a401c1130d81))))) (q (q (q (q (w 0x41c3364805876a 0x19cc1288674900f 0x95c12d87089013 0xa9415c48099012) (w 0x137c23b86809017 0xffc2d2880d89ba 0x173c2ea868d0d12 0x654335867304fe)) (q (w 0x1a1c33887e304b2 0x159c2c183b50266 0x203e09f821c832b 0x200602781331001) (w 0x1a04408c2db08f1 0x1a02409c139027e 0x49c32648158ff6 0xe7616b8329073a))) (q (q (w 0x81c409828b0439 0x6641ce48178ce6 0x1a320ccc8170ce2 0x168a0ccc1990b9e) (w 0x4cc3eb439d8a8a 0x9fc4098222902f 0x66433a82550ce2 0x666339857d0b06)) (q (w 0x161c2c787f50d19 0x204e14e822e8feb 0xfa42e648198b9a 0x86416e826f078a) (w 0x158c11c809b0036 0x6641a183b70fea 0x1ffc33588170ce6 0x159c16382f70b06)))) (q (q (q (w 0x1254248804f0266 0x17320ccc6870926 0x81c40c426f8476 0x56c13782dd8cea) (w 0x10b4336426f8b06 0x1ff434647f5879a 0xdd413785870f6e 0x13c16383c70612)) (q (w 0x25c00d426f84fe 0xfc41e283db005e 0x97a3fec3b507da 0x1ff42b188178472) (w 0xed40ca83430306 0xb1c137867d0602 0x124c24a804f0266 0x15f42c181990d0e))) (q (q (w 0x9be33984910ace 0x97a2dac5b50af9 0x158c2da83db047e 0x6541da8183102e) (w 0xb1c13783350612 0x15f40cc8493009e 0x65624885670b06 0x168a11fc2a50cd9)) (q (w 0x4e4406426f8502 0xe2c0f8818d0a4e 0x1ff6089866c8b6b 0xfdc210826f0d19) (w 0xb1c2ac85870f46 0x19ac339804f0266 0xdd42e6426f832a 0x8e42b183b50612)))))) (q (q (q (q (q (w 0x13c163825f0476 0xc241da87e28473 0x8ee0278133058e 0x8e23d1c2cd0621) (w 0x160c24984950306 0x66413784910ace 0x19c40ba82dc8473 0x9bc11d83750472)) (q (w 0x56c33981950cd6 0x159c0cc8687092a 0x1a242da868c832b 0x19ec0ad85cf0baa) (w 0x160c12c86710afa 0x124c2488567032a 0x81c11741958332 0x8e62c685c28333))) (q (q (w 0x2430586470bd5 0x11e40e284fc8477 0xa540d7426f88ea 0x137c293428f851e) (w 0x124e1c5831085bb 0x149a24ac2070439 0x13cc23a45b583e2 0xa4414c81ae8fc7)) (q (w 0x203609f84708523 0x158a2f8c5f30be1 0x8540d745f3842a 0x14f40df8534902f) (w 0x206e2b3857c9033 0x206427f481d8922 0x16540d744ff8a6a 0x1840f88190903f)))) (q (q (q (w 0x1841c583149043 0x209603083149047 0x8ca413c2e51045 0x138c2d04829840e) (w 0x17b42f580089057 0x17b626f87628bd7 0x8aa416c0610625 0x5c40d7422b8422)) (q (w 0x8ee11d81a682e3 0x69a417c4dd0b3d 0x1504236460b8c16 0x189631283329063) (w 0xa36149828d035d 0x1e0a149c4df0b49 0x17543ca48338b9e 0x94411548358b9e))) (q (q (w 0x20e627a8476906f 0x17962f385e50011 0x207a2f3c0c707a1 0xa9411a44db89b6) (w 0x20ee2c685c4903f 0x12442b382590b05 0x20fe1708478907b 0x63a420c54b07a1)) (q (w 0xb1c3ff4843827e 0x2423ffc04f0266 0xe7410f48458102 0x2126140821e908f) (w 0x212e14083ff108d 0x21220cac1250329 0x814122484d840e 0x210e0308842909f))))) (q (q (q (q (w 0x21461dc82170ac5 0x87a429c1070d6d 0x1bc04648558a8a 0x215e12b858280df) (w 0x160a42cc4910ace 0x47c357485b84ba 0x217e12e858490bb 0x167a430c2a50331)) (q (w 0x1fc037486389be 0x219606983d280df 0x1ae20cac8010329 0x96c2c148018226) (w 0x21a6030819090cf 0x1c4c140880b0d85 0x219c3ba81f10ef2 0x12442b388590e4a))) (q (q (w 0x175c0ca85d50b9e 0x42c361480b903a 0x1754410877490b3 0x202c33f82f70eaa) (w 0x20742eb819502b6 0x21ae01383289043 0x1dcc08b87ff0d45 0x20742eb880b0cfe)) (q (w 0x1b0a3ffc821032a 0x20f437f480b854a 0x65440e85d70ffe 0x20f608386c29043) (w 0x1de4410884d0e25 0x1bfc0ba87250b9e 0x65440e85d70ffe 0x8842a4846e8fff)))) (q (q (q (w 0x14f41aa8536903b 0x5c00980e68a7b 0x20862a3848481cf 0x119424e486d87a2) (w 0x6ba437c567094a 0x10e41eb48718a2e 0x21d6016883690e7 0x15dc07083bd07b9)) (q (w 0x21e61da83dc90ef 0x160a43dc0e10ddd 0x13c123487d897a 0x151c244487f809a) (w 0x1f5e16387d69103 0x160a441c4650931 0x7640c048858962 0x221e0b1848a8303))) (q (q (w 0x91c122887f0301 0xf520c0c0df07ba 0xe6422e42458a96 0x16aa445c4171113) (w 0xe5422d488d89ba 0x60406f87f0911f 0xe5421c845a8303 0x224626f85a08fe3)) (q (w 0x160a449c02501dd 0x90a44ac567094a 0x22041e8489782f2 0x226620985b09103) (w 0x117244dc0450939 0xd7c042489d86aa 0x17c62f88008913f 0xf62450c56d0931))))))) (q (q (q (q (q (q (w 0x10ec1ec48a3886a 0x229e0df847a914b 0xf42454c17d048d 0xac43f448ab85d6) (w 0x22b60ed82428fd3 0x15c42c682b10b8a 0x225e2ba8896915f 0x1222458c43b0f55)) (q (w 0x22d617588b388c2 0x22be10888af051d 0x11e02180470115 0x136a45bc1bf08ed) (w 0x22e62e585c70a22 0x22ee3af82850d3d 0x22f636880d30e5d 0x17262e4854f0b95))) (q (q (w 0xc3210cc1350431 0x135c28d430d858e 0xc2e163830a8a37 0xc22233c2cb08cd) (w 0xb141714309858e 0x5fe099817e85c7 0x13f227dc4d509f5 0x4c40ac44d589aa)) (q (w 0x55e098815682b3 0x160a27ec5690af9 0x133427345cb8ad2 0x5a6095816889cf) (w 0x5aa0b6c12b02d9 0xaf416a412b8256 0xb5615f82f282d7 0x141a0a2c1290289)))) (q (q (q (w 0xaf416942f3899e 0x141e267850885a7 0x51a231c4d108c5 0x159c44241478252) (w 0x207e069881e8a13 0x6023cfc3410f3d 0x17bc0044181845a 0x262f480088bdf)) (q (w 0x69a2f4c607034d 0x18340d346078c12 0x18263108332834f 0xcca306c6230665) (w 0x18a419946218c4e 0x118e31a84628667 0x17a2311c6490c79 0x192430445e98c92))) (q (q (w 0x2632580088c13 0x1832303c64b0c0d 0x191c2fd460d8c96 0x180632386008bf7) (w 0x187a30cc6470c31 0x190c0d3461f8c8e 0x17de31985f6834f 0x17ba30dc6330c35)) (q (w 0x18cc31045ef8c66 0x181630a86048c43 0x6a19dc33b0035 0xb1400d42c98592) (w 0x18563a3801a858b 0x6a15dc2bb0035 0xb2c00d42c7858e 0xcde19b801a8597))))) (q (q (q (q (w 0x6a1a0c3410035 0x1cfc00d46278df2 0x18ce399801a8c53 0x6a31ac7510035) (w 0x1cdc00d463d8e96 0x191e38f801a8c87 0x6a324c7430035 0x1cec00d464b8cf2)) (q (w 0x1be6386801a8cf3 0x6a32ec65d0035 0x641a1401b8d3a 0x1a7636e83428033) (w 0xd0a007c00f0685 0x1bac34e4015802a 0x119e09b84668687 0xaea30ac6e90c29))) (q (q (w 0x4dc16542bb8db6 0x4be09784628597 0x18a2231c6d30c4d 0x1b7c31946278dca) (w 0x18ce37886348c53 0x190a31ac6ed0c79 0x1b64323463d8dc2 0x191e37386488c87)) (q (w 0x19e2324c66f0c95 0x1b5c37c464b8dc6 0x194e329865c8cf3 0x1e7a00dc6930035) (w 0x15dc0c0465d8672 0x1a7609f881c8303 0x87236bc2a50f4d 0x1aba36ec13f0fc2)))) (q (q (q (w 0x8ea36fc27f0502 0x4f4370c20b0412 0xca2374c223043e 0x1bae1d184b905b6) (w 0x3c00a80190ddd 0x34c11846ef8f1e 0x15d424e46f9854a 0x14d238fc1750e1b)) (q (w 0x5229ac4eb073e 0x16b2399c437087a 0x1cee27d8737838e 0x17aa39fc7e90fb9) (w 0xf3c1e983b305da 0x10c4217862085db 0xa0414286968863 0x1cee39d85a88e87))) (q (q (w 0x1d1e21e839508a5 0x1d2e1e283570e75 0x1d464488545101d 0x8ea18bc38b062d) (w 0x171a11dc15f02ca 0xe24199478f8b1a 0x133c291479f8706 0x83c11847dd899a)) (q (w 0x152c11840bd817a 0x22160b18488903b 0x16b245fc2f90641 0xbd4124435b86b6) (w 0x230e20e87be9183 0x11ae0c9846b0a4d 0x8ca03fc07f0129 0x137c23648c582c2)))))) (q (q (q (q (q (w 0x134c2d08790918f 0x16243cf48c9899a 0x2336269859e9197 0x1732467c58b0b45) (w 0x57c24348d18ade 0x38c43d48d38a0a 0x15cc17d83d690f7 0x235e2e8823891ab)) (q (w 0x236615f82bd1059 0x2012466c4cd1199 0xec24448db8ade 0x2376230846e8077) (w 0x11b201dc0390075 0x20c42d048df88c2 0x6400a86269063 0xb341e248e1801e))) (q (q (w 0x23960c3823291c7 0x1a3a473c17d0495 0x6416348e98842 0x188431d84e691d7) (w 0x3c00a863c91db 0xab231ec7670032 0x155c2e642ad8c26 0x15dc43d83da8c27)) (q (w 0xbf407183dc8ecf 0xb44189487b8aee 0x23c6230847091df 0x1bba46ac3b511a9) (w 0x13f2377c3910736 0x21d40ac48f38baa 0x1b120acc2510456 0x173c3e048f5854a)))) (q (q (q (w 0x23e61bb85cc91ef 0x23ee05d82e507c1 0x23ae17a82fd11d5 0x1e3400c80150c69) (w 0x23fe2c4859e91fb 0x127424b81db02fd 0xc9c3f283ac83b7 0x119e26c84669203)) (q (w 0x23da26cc1dd0a35 0x9d4446435b86b6 0x240e1de82c8911b 0x1ea227fc50f09fd) (w 0xb72482c4ef083a 0x9442c042dd83e2 0x22bc0ac49078aca 0x71441b415984a2))) (q (q (w 0x163445781590b56 0x15f20acc2510b9e 0x11b22d5c5650baa 0x8c2167c2cf09ca) (w 0x30606084e5854a 0x121241bc35705c5 0x11b21b3c36706c6 0xbca457c2bd0586)) (q (w 0xc4439849098c7e 0x90a485c2bf057a 0x10fc1eb490d82de 0x1ffe3ff8498921f) (w 0x1682488c565092e 0xddc18549138502 0x160248bc48f122b 0x175c3d949198bba))))) (q (q (q (q (w 0xd7407c80849237 0x23404981bd0052 0x2161ba830c8053 0x2462049c5711075) (w 0x13a42d440f98ad6 0xd762ba88a8837b 0x170a418c4df1061 0x10c44d48a9922e)) (q (w 0xa4e14082929137 0xb2248cc0df07b5 0xdd4185491d80d6 0x24861ee83db123f) (w 0x1212491c569077a 0x3ba174c50305d2 0x159c2bf492581ba 0x125c0ca84988aff))) (q (q (w 0x12942328474924f 0x22b60ee88ac9253 0x159c2528465124d 0x2fc06285f09257) (w 0x24b6312833305da 0xf12463c461118d 0x15943c7492f876a 0x24ce16d83c49263)) (q (w 0x158a49ac0e310f1 0xa043a8493788ca 0x24e601783c48ea3 0x1aea49dc4c3122d) (w 0x114a49ec3d101a6 0xafc249493f8746 0x44c35d4493857a 0xb0415f893c9283)))) (q (q (q (w 0xdfc1d2890a927b 0x250e1d48458874b 0x1aea457c4df115d 0xbdc24b49458216) (w 0x15b428585c285ef 0x25064a08738928f 0x252616082bf07a1 0x143c4a5c43d0b91)) (q (w 0x6400782ba929b 0x23c609f88f0929f 0x254615e82bf0625 0x20324a9c57307b9) (w 0x55a406c2c3057a 0x15cc3de4955838a 0x255e45987408f7b 0x19da4acc4210b5d))) (q (q (w 0x163414b4945928a 0x256e16d847c852f 0xf723ecc25d0fb1 0xf6a4aec3db06ea) (w 0x130c2d5495f8ad2 0x24c62e7893092c3 0x257a4b1c4b11035 0x58c43049658882)) (q (w 0x25a6280848492cf 0x25ae2b384ab0af9 0x15f24b6c4a51035 0xf5a4b7c5d70aca) (w 0x1341ed4971876a 0x15a41da897387ae 0xdc41dd801492eb 0xc9c3f283dd07b2)))))))) (q (q (q (q (q (q (q (w 0x1f96021804b0ad2 0x55a4bbc5e10af9 0x22bc39e497989ee 0xb0415f83cc915f) (w 0x170c26c85c692f7 0x230a4bec56509b3 0xe44194497f876a 0x260e17f83249303)) (q (w 0x26162a7855912e5 0x2a438587f30d35 0x1c7638e8945015e 0x1cd24a2c37f1215) (w 0xfcc1f749879292 0xfce20a845887df 0x253a4c4c43b08a5 0x13524a7c745002a))) (q (q (w 0x119423c498b8392 0x263e21e894e931b 0x264621b859307e9 0xf144c9c5590b51) (w 0x20aa4cac35106aa 0xeec4b9482b8506 0x266604f82ba932f 0x26524cdc4b30b05)) (q (w 0x7c4292499586a6 0x1ef61de87bc933b 0x15a40ed87e50939 0x266217dc4b105f6) (w 0x119417d47e5815a 0x266626188f285f7 0xe4425c82db063d 0x144c29b499f85ea)))) (q (q (q (w 0x14de08f87388a27 0xf6403583710641 0xc2c1eb49a181ba 0x269616d892e9347) (w 0x20124d3c3bb07b5 0x1c744d4c57701be 0x26ac1ba88789357 0x26ae38e857701be)) (q (w 0xeec1ed83e90789 0x15dc06f89ab129e 0x104429b494f8e3a 0xed405483c50d36) (w 0x255423a4537929e 0xca24a7c55d08f2 0x3fc35d49558746 0x1cd415f83cd07a2))) (q (q (w 0x3ba160c2c10a6e 0x144077453780d6 0xae235dc73112a2 0x37c4c34735853a) (w 0x177c3e749878176 0x18c2fb86028f9f 0xc0c4808902d2 0xe38e822d000e)) (q (w 0x163427485d10b51 0x18e0e882f2800f 0x255a044c5cf0b01 0x1b720c4c15b02ea) (w 0xf122fbc6f70502 0x174c3d446dd8826 0x13744d5c41312af 0x11b616182bd08da))))) (q (q (q (q (w 0x90242bc56b10ad 0xb6c35d47358e6a 0x1ccc22a46bb8582 0x196c1d287e50786) (w 0x2544249805f0e72 0x1d1435d82530dee 0xb6c39882df0e3a 0x1c2a1d2c8af0582)) (q (w 0xaf412782530bee 0xc39a43c38e3a 0x1224485815b03a2 0x1cc43a08951090a) (w 0xb0c15f84c7095e 0x622001c0e90e3a 0xae20c4c71d057e 0x9040cf829d03c6))) (q (q (w 0xaf423881390312 0x1bdc001871d0586 0xf0c1d28749101a 0xc057870a8007) (w 0xa0414287c88007 0x1aec39e40038006 0x15c438e41898006 0x1d0414e88e6833f)) (q (w 0x62c10284890572 0x1f94111821f030e 0x1c2c14082c3057e 0x94c37b8951049e) (w 0xc39e82db0e62 0x67c38e81890582 0xd5c21b898e8007 0x16342e987a90b8e)))) (q (q (q (w 0x71c3f485710826 0x104c2e987c30f52 0xb0438e87450db6 0x261c4a080030e9e) (w 0x1ec07740038e3a 0x62e0e181568313 0x67e00188d90ced 0x176419a839509fd)) (q (w 0xf6c1838902857b 0xc3215fc57307b2 0xc7c1948377008a 0xe962b684968583) (w 0x126424d85730611 0xd3c1f183328787 0x124e2ba85f288e3 0x142c24dc56d093d))) (q (q (w 0xc60188156893f 0x121424481d102d1 0x17ce232871e89ff 0x49e09381130ca1) (w 0x19222fbc1250ff9 0x1a1c00780150032 0xe3c1cc80148cb7 0x24e3f480928d77)) (q (w 0x31c36dc7a10461 0x71c13481ae8def 0x23f2385c5ad0b52 0x87a38fc78d001e) (w 0xeec48746e18dc2 0x13dc23d47358ade 0x17ce25485f28e7b 0x51a3a0c4110f7d)))))) (q (q (q (q (q (w 0x17bc2fd80d5118a 0x146a2fdc60f0c16 0x16023a2c1df06fa 0x1d26128856b0bae) (w 0x1ac23a7c0df07b9 0x1a4605a8691020e 0x20e2358c1791105 0x15b441d478d82a2)) (q (w 0x109c2e447bf8a16 0x15641f047e58a02 0x220e12d8580901b 0x1264457c3770611) (w 0x239e1aa847491b3 0x160a47ec50b1221 0x1fb2481c56b04aa 0x4b411047ed84ea))) (q (q (w 0x4a634886d50252 0x117207cc25701f1 0x9fc10e412d86e2 0x1ac62ba86b08d23) (w 0x1ef236ac4ab11f9 0x13c42d847bd81b2 0x23f61d4845a8b63 0x19da485c3f71271)) (q (w 0xb0c09740038006 0x19de1af898a825f 0x1efa487c3b512bd 0x159404447bf8ba2) (w 0x25062ec87468113 0x2592493c567124d 0x159c49b4951876a 0x24d62bb893492bf)))) (q (q (q (w 0x1972238c4cd08e1 0x44491465d8816 0xd6e2c6835a9247 0x80a15ec33f0579) (w 0xd6a100c2010352 0xd7c27d42038b9e 0xd6e0a18220867f 0x250a4b2c5d30471)) (q (w 0x58c45a49438bb2 0xecc05f83d0930f 0xbac242498b85d6 0x3aa4d6c461131f) (w 0x1df447049af818e 0x16342b885628efb 0x1a40b981a291c3 0x183431884328347))) (q (q (w 0x18c60e885068867 0x16924d8c2eb0621 0x158a4d9c4df07fe 0x1a3a2dbc5b70b66) (w 0x193a4dac651023a 0x4464da81090222 0x15b425084d710e1 0x4b6096845689af)) (q (w 0x1492438c5cf0471 0x11624dac1cb03a2 0x1ba24dbc38f087a 0x4a411d46e98252) (w 0x179609485e48477 0x17c2004c1290011 0x4a42f545f18252 0x17be09485ee8bd7))))) (q (q (q (q (w 0x1842307c1290c1d 0x4a430546118252 0x17a609485e88c17 0x69a303c1290c0d) (w 0x4a417641a78252 0x1f4e09487d285db 0x1b82496c1291259 0x4a42fd46e18252)) (q (w 0x17ee25f89028253 0x26e62f786030255 0x240a4ddc5ef0c1d 0x12a424c49038966) (w 0x14e24dec46502ea 0x17f229cc1c50372 0x18040b449bf8bde 0x159443841698c16))) (q (q (w 0x27061c5852490e3 0x6400780150c95 0x17c419947738ee6 0x271609f82209387) (w 0x100a0b8c13302e1 0xa6a315c6090c56 0x8aa0d6c1a9035a 0x10a431249c7849a)) (q (w 0x5bc40b49c98856 0x8c20b7c2410e7e 0x64a39fc207018e 0x15d44de4817827e) (w 0x272e0228308937b 0x26ba4e6c4a30931 0x21fc25049cf80c2 0x81c0b1822e93a3)))) (q (q (q (w 0x275604b80ee93a7 0x15a44ba83b51345 0x138e27187d293af 0x17124ecc1631051) (w 0x152c2f349db8ada 0xc423a49dd8466 0xecc2a6403188ee 0x33606683ce93bf)) (q (w 0xb1a22ac41508a9 0x179a017c02f0132 0x24e204cc0c7103a 0x207620985e7876a) (w 0x1a1e365810b0d0d 0x15f24f0c2810571 0x82c11d49e38bae 0x4f40c9423b8412))) (q (q (w 0xbc406a888093cb 0x279e03081929103 0xc2a4f4c6110c89 0x4e410e49eb809e) (w 0x27be28287d293db 0x27c62b582570b01 0x137c4f9c13f11b9 0x13fc2f7860293eb)) (q (w 0x1e642a3898e8c07 0x27e62a5879893ef 0xae24fdc0490615 0x4e423d49fd83e2) (w 0x2806016815693ff 0x872501c3f90895 0x18740b54a058412 0x17a431b4a078be2))))))) (q (q (q (q (q (q (w 0x182c0b085ea8c6f 0x16241f1859e9413 0x2fc06285f09417 0x162c13d85a0941b) (w 0xa0c0f682b8941f 0xdc01a89dc8507 0x178c2e14035818e 0x41c05486a8806f)) (q (w 0x1be2343c6cb0d0e 0x1aa621680d30f42 0x121a365c1671101 0x872243c1cd03aa) (w 0x61615c8199030a 0x14e02980c501d5 0xf42062c5d30f1d 0x220650685f105e2))) (q (q (w 0x63c0c981cb02d9 0x72e2c585a0831f 0x88a508c5210f15 0x88a509c13f04fe) (w 0xa5a50ac27d0282 0x19fc335868d0ba6 0x10dc32d42978ce6 0x72e13c81ca942f)) (q (w 0x153213cc17d0939 0x63a50cc4d309a2 0xdac2904a1b8bfe 0x9f4111436b86c6) (w 0x11941d24a1d8276 0x4ba1d2c4a30a16 0x4be17382eb0c42 0x182a173c5710495)))) (q (q (q (w 0x28120f5c1eb03ce 0xa9c305462184f6 0x169c23d4a058542 0x287e2a2859e8b4f) (w 0x28862e985d10ee9 0x11ec015c02b0315 0x4ec14382228317 0x119428589cc850f)) (q (w 0x155c23a49cd8ada 0x289625184749447 0x27fa513c4f502ad 0x11945124a2989ba) (w 0x6be34381ae944b 0xa32148c6870521 0x1a1c137428d8d0e 0x1fa634387e884df))) (q (q (w 0x3a147c687051d 0x1a1c00a400f8d0e 0x663438018802b 0x562399c6870e65) (w 0x1a1c47541598d0e 0x1c2e343870a91d7 0xbea049c6870125 0x1a1c35d42fb8d0e)) (q (w 0x5c634381708d77 0x19e20b7c68702dd 0xa8c3074687801e 0x3c00c86429457) (w 0x28be00c8632945b 0x3c00c80150c8d 0x6400a86869463 0x3c00c84628d0f))))) (q (q (q (q (w 0xee01d84fe9467 0x263227fc2810b49 0x54517498d8952 0x9f43074a2f801e) (w 0x14042e4460f84ee 0x28de0a6898c946b 0x1932486c7e91219 0xa443da4a39821e)) (q (w 0x36c3ef4a3b8ba6 0x7dc0fe81ae8fbf 0x20ec1bd8442947b 0x1fa40b744438f1e) (w 0x6400a801a82df 0xa3c2d64a3f801e 0x28405886489483 0x17643ca40a18cd6))) (q (q (w 0x28840de40b18ba6 0x28ca510c58d0eea 0x545164a33802a 0x290e2828524945b) (w 0x6f425d84e91445 0xd261a483109447 0x1fa246cc8d90939 0x676121819d0376)) (q (w 0x20e23dac5cf0f69 0x177c0de48398296 0x13a425d8476948b 0x11dc1ab84d4948f) (w 0x80c27d88f69493 0x266e2b3899a9497 0x2592271c4e109c5 0x11f2526c5150ada)))) (q (q (q (w 0x682527c4eb05b2 0x11e245bc14b116e 0x21fc1634a518aa2 0x29563cf844a94a7) (w 0x117231bc63709cd 0x35c1234a57873e 0x59e0b389ba94b3 0x28ea4ddc29f1455)) (q (w 0x14544de441b8836 0x28ee14885ac9457 0x1bb60988a470dd9 0x16342e2837b0f1d) (w 0x22be45781da8f1f 0x1a72523c2870dd1 0x55a34ec2230fda 0x289c23c47ed8382))) (q (q (w 0x12c24e4a2788ea 0x127628b84988097 0x6400780150c51 0x6bc0b8849c8c53) (w 0xb643f141718ada 0x3c607883f4893b 0x24a17bc50d05ed 0x143614882990a22)) (q (w 0x1a8a3f1c5290125 0x2c0ab4a5b822e 0xc40dc847694bb 0x1f8e27887e294bf) (w 0xa4604985170521 0x20ea530c5170125 0x227439d451b8a36 0x17bc307489d8b52)))))) (q (q (q (q (q (w 0x13cc21185a894c7 0x29961aa873a8847 0xa6a28dc78f0a35 0x1e3c50b426984d2) (w 0x299653285a8942f 0x27ba358c5170d61 0x4ec10e49ef8a06 0x15e02b819094cf)) (q (w 0x293a3efc2530fbd 0x94c0d14a4f8972 0x1bb609b86ec8347 0x143217bc4ad05ed) (w 0x14bc3f1450d8ba2 0x4be161812e8a5f 0x27ba271c4cd09c5 0x1f1427d47e3899e))) (q (q (w 0x24e417185ad038e 0xf141ab858508e6 0x153c20985a90aa6 0x4ba239c5dd0b02) (w 0x17744b1412f89a2 0xe1c02e89c289f7 0x5164df81448b0b 0x1f1612e82550ce9)) (q (w 0x156e2a7855b0495 0x161618885850625 0x882283c9e90a0d 0x49433549bf827a) (w 0x145448849c3823e 0x25aa4f4c465094a 0x15943db49ef8bb6 0x29a617f82c68f6f)))) (q (q (q (w 0x22820b7c25302dd 0x228609981370a16 0x5400c800f0595 0x29b608586ce94d7) (w 0x1ad234ec13f0d39 0x50c3704a6f8216 0x1ad250aca150446 0x17742be4a718226)) (q (w 0x29d608586cc94e7 0x1ada53bc10b0d89 0x4943924a798216 0xe2c280852494f7) (w 0x20fa53ec92b03e2 0x1cdc3d44a7f805a 0xa7442747378b1a 0x270433d484f843e))) (q (q (w 0x63e09e818e9383 0x20422f7c13d0bdd 0x11ea540c465094e 0xab2541c4f305be) (w 0x107451f41a7834e 0x16b2156c4210816 0x2a1e2c68a8591d2 0x42c544c1250d85)) (q (w 0x11940a7883e9517 0x1acc0e38290951b 0x16342e985a90d1e 0x42c08b84130f86) (w 0x106c39b8a60838f 0x2a2a148c4130ba6 0xadc50a41c7838e 0xade15b821e8837))))) (q (q (q (q (w 0x50c1ad82d10fc1 0xd6e08586b88287 0x41c33541c7838e 0x19d433682910fc3) (w 0x92a148c1c70cde 0x87a50ac7e9042a 0x1ff433f42098412 0x71e0e38291151f)) (q (w 0x17fc1d98a190c0d 0x6d4132812b1372 0x1fdc0e6801f006a 0x1f2c39f8233135e) (w 0x31c116871d040e 0x81c3e588e5006b 0x11fc4d78a79018e 0xa9439f412b838e))) (q (q (w 0x81c37c866c84cb 0x4ac33981c70523 0x8cc01e83d28257 0x47c33541c781aa) (w 0x181e2108a3a8bff 0xb12472c1ef0325 0xb7c1a180150032 0x2450d42e185c2)) (q (w 0x26be1a383128013 0x4a609f813b0251 0x4a24dcc10b0d1d 0x4a6116871d040e) (w 0x108439b8a610c0d 0x3043614a1b8b1a 0x1d36286874c9477 0x1bda530c1130d9d)))) (q (q (q (w 0x9b414d46f7854a 0x29e61d883ce84db 0x3462f580d105d9 0x16d2066c3b30199) (w 0x16a422e84dd06fe 0x2a4e08386ce9523 0x19560f881f50ca9 0x2a5604f80ad0c95)) (q (w 0x1392396c7f70e59 0x9fc3514a97840e 0x3544624a998fee 0xb2416286dc81ab) (w 0x5400780190686 0x1174096865d073e 0x74e2ef841303a6 0x1b0a171c2e30db9))) (q (q (w 0x81c40745df8f4e 0x102c1db83c48cbb 0x12b41ba8308918b 0x4cc09b88a10942) (w 0x151c1e644ad8026 0x3ce07982729143 0xd0c139c3b70ac5 0x1b1a09bc135026e)) (q (w 0x9ac2b146a98d52 0x1c39b84670536 0x1efc221840b076e 0x6ec29d426b8b1a) (w 0x9fc34c41bb89e2 0x16b4303826a8537 0x110c41d840b0a22 0xdc40dd426b8b1a))))))))) (q (q (q (q (q (q (q (q (w 0x34c063866c8377 0x6a40d582b28887 0x14461348a4a8353 0x13cc00c800f0171) (w 0x24e441b83c48c0f 0x130c2be47bf8b52 0x27cc446880e8987 0x163c170488d840e)) (q (w 0x16aa0dec1bd1446 0x27cc3b74a23896e 0x2806500847a9537 0x1b8c2b887e904d5) (w 0x24c0dd8238953b 0x1b0a0ddc50f0ae2 0x10dc4a34a9f8dae 0x2a8e20980069543))) (q (q (w 0x1a8c05781170cfd 0x2a7c3924aa58fce 0x2a9e41e86a2953f 0x28ec33f4aa98842) (w 0x2a743928713040e 0x1f9c52d4a3b8e6e 0x28ee33f83c71476 0x2a76205841d0ee5)) (q (w 0x20e451e8513035d 0x12ec27485570b22 0x1af408586488a27 0xb8a51ec0af0b23) (w 0x6f2171c4131272 0x1f9443641bd8a26 0x1f9616486dc8a27 0x264405780a904d9)))) (q (q (q (w 0x9b620987c3076e 0x1282555c2c50789 0x5ee28c817b060a 0x2272182c50110d9) (w 0x1aaa28cc4130b1a 0xa7451a4aad822e 0x266063809910da 0x9b438fc12d0e3d)) (q (w 0x2e2557c4130e6e 0x6a42884ab1812e 0x2ad62108a5a9567 0xb8a55bc78f0ee5) (w 0x156436e42e38ab2 0x2dc44c85ad106e 0x14bc4d54837844e 0x29944ca82e28a5f))) (q (q (w 0x264c36e42e38826 0x181e20982e10c0e 0x5444cc3430591 0x28c05985590846) (w 0x181e17086070dba 0xf4a4c9c43d1499 0x2660638099084e 0x1bfa4cacaa50e25)) (q (w 0x9d41114a4d94e2 0x4fc46e84dd0f82 0x44c3624aa5949a 0x2a96552876d1573) (w 0x9fc2d684210d4d 0x2aee381880f04ea 0x203c13a827f1509 0x1be4362858d0d6a))))) (q (q (q (q (w 0x6ec3e04a85840e 0x11bc1db84dd1462 0x4fc102854911c2 0x1c0c3738abb0e52) (w 0x816482858d08ce 0x13c421080930535 0x163413a87c10b5a 0xa6c3fd8a4c8537)) (q (w 0x15b44a3850b095a 0x2a142c683c7040a 0x47c3524205954a 0x1dec3938a1b0537) (w 0x2a14102876d0dca 0x47c3474205954a 0x44c35b87e708df 0x2392102c205132a))) (q (q (w 0x2d433544ad80be 0x44c23744f18ce6 0x814003842108df 0x14745548a208dcb) (w 0x6ba102c6e5040a 0x47432641f983f2 0x1f9c34746e58cd6 0x238608986cc8dcf)) (q (w 0x2396089811f150d 0xb8400c82cb0b4d 0x10742058015001e 0x71c2f7821c8b4f) (w 0x71e4dd80cd040e 0x299a10ec20511c1 0x1ae20e3c1c7040e 0x148c280883b0ae2)))) (q (q (q (w 0x23a40f887a909ba 0xa743ee8003038e 0x71e35b81f10572 0x109c2248a351339) (w 0x47c0898125038e 0x9d40f882b9053a 0x1ad408f81130dce 0x69a0e3c21d0226)) (q (w 0x71c472421d83aa 0x1c922f7c83d038f 0x148c28080930fee 0x17bc35187e70e26) (w 0x1b8c3d4873709ba 0x8143ba81f104ea 0x71c55481c70dfe 0x163455485ac840b))) (q (q (w 0x71e2e881c7040a 0x342102c1250ce1 0x88a065c2ed0196 0xbbc3d840d181ee) (w 0x2a435542ed8a06 0x1b9e25383288bdf 0xf4a3d4c55d08f5 0x1e6417585470076)) (q (w 0x44c054868e87a7 0xca241dc5f7023e 0x20f616d807b0982 0x1e1626789ad0f09) (w 0x239626684cf1421 0x22d430681d11211 0x5aa3c2c785135a 0x8618a83110042)))))) (q (q (q (q (q (w 0x23a601086191391 0x1282484c0b50d1d 0x157424e49958aae 0xa54486828e9377) (w 0xa562b88211049a 0x1a0a408c4c11021 0x29a4192490d8256 0x2a3403d809f05b6)) (q (w 0xd541a884749423 0x4c450843ab8756 0xf042b14a119502 0x16342b681710426) (w 0x544dd88c282e3 0x2314192836f061a 0x230e16d807b107a 0x9a24ddc00f0591))) (q (q (w 0x9ac0dd85a70382 0x174400387c10842 0x147437684e90ae2 0x6ee0e981c6800f) (w 0x70634a81070d69 0x296a0e3c2eb1059 0x4043ce426b816a 0x1e622d3c2b901fa)) (q (w 0xe1c3f183b1085e 0x16bc26e85b50a46 0x169c13a827704fa 0x1ce436185b583e2) (w 0x20ec3b787750b1a 0x9fc2d386c29437 0x7c450d84210d46 0x1c4c41d876f0eea)))) (q (q (q (w 0x6ec41d86ff0eaa 0x1b0c085867e9437 0x29c08386a29443 0x9ac41d867f0d86) (w 0x286e41d8a1b1463 0xb8e20982e308b9 0x1a3a526ca1b0376 0x1a7a534c10b022e)) (q (w 0x9b45194a85822e 0x26ac39b84f3025a 0x2aba519c6710826 0x2a42543c9ab09e6) (w 0x104c5438aa58b1a 0x19b42c685b49553 0x2aa434486730006 0x1d722dac4131466))) (q (q (w 0x104c2da86fb154a 0x30c18280928b6b 0x1cdc04c86b50dea 0x1bee17586d30826) (w 0x1adc0b2813d140d 0x1b340f888690326 0x71c412810b068e 0x262c37d819f00c2)) (q (w 0x29342da846905d6 0x1afa0b2c1bb1436 0x16d40b286fb8216 0x5965268a1b0376) (w 0x2a922daca870d11 0x28cc2da8a078826 0x29340b287e714d2 0x253a0b2ca1b0376))))) (q (q (q (q (w 0x174c0b245b5815a 0x174c50341659436 0x1c0e38187870fcf 0x5960dd8a1b02ca) (w 0x104c2c685d31139 0x6ec41d86ff113b 0x1aec2e9845c940f 0x24cc04f88c50592)) (q (w 0x1b4c0568a0705b6 0x59441d86ff0826 0x281e53786708da7 0x152424346d38da6) (w 0x9fc10f82b9148e 0x1c4c351803303e2 0x2b405780a90c96 0x27c41d87710e72))) (q (q (w 0x6ec3ba86d30cfe 0x1f4250dca8b1076 0x2a943bf86890d3a 0x6ec3698a1b0826) (w 0xc7a3e8ca1b0ba6 0x1b32519c329008a 0x174c209810b154a 0x286c36981bb0fa2)) (q (w 0x15642098a908fa3 0x231438f84131266 0x13cc0dd86d305b6 0x59449985590b52) (w 0x174c3e88a1b0826 0x6ec38141659436 0x59641d81650ede 0x2a9a0ddc10b0d8d)))) (q (q (q (w 0x1c0e33f86d38152 0x74c44e471f9076 0x51244ec71f0fa3 0x237c15c81b30046) (w 0x1f0c26e827511ba 0x19220a2c4131356 0x2ad451d41b3816e 0x286e41d80e90ba2)) (q (w 0x28ee1c8839b001d 0x4cc36c80e705cd 0x74c50d40e7826a 0x16c4774133913a) (w 0xade10382b6826b 0x121c3d882f10835 0x262c30142e788c2 0x2d455642f185d6))) (q (q (w 0xf942a6441b8e32 0x3341078a190866 0xb4c30b85e50766 0x237c17583450046) (w 0x137404c873b11ba 0x118441d89ab0ba6 0xbb4365893d0826 0xa9415b858d0836)) (q (w 0x266099889d1516 0xb9c280809306b5 0x83c08586c8841f 0x227420985d30e6e) (w 0x2a2c14e809901ce 0x83e1e3889d01d2 0x1f0c35b82950d71 0xa74073810b0826))))))) (q (q (q (q (q (q (w 0x26410783c701d2 0x22740b28a8b08da 0x24c3a280908133 0x48435986b90ca2) (w 0xcfc15c81e30216 0x1f0c39b8a6504ea 0x104c2c689ab0ba6 0x4cc545873f01cf)) (q (w 0x512107c099113a 0x39c05e86cb08da 0x60c5458099041e 0x29dc099889d02ca) (w 0x1c54f4099913a 0x2912003c21b078e 0x14743768413037a 0x202a003c5d1000e))) (q (q (w 0x130446140bd9076 0x40c18285cc81cf 0x281430083d3084e 0xa7417585a703da) (w 0x149c1c384308207 0x256430084dd07a6 0x9f430786a3140a 0x40c13a82b504fe)) (q (w 0x1c942b886c3054e 0x1dc40018183017a 0x177a05ec58d1076 0x1f7c54a41039076) (w 0x1a8c14c89588267 0x1fa427a86c3020e 0x2f408187250266 0x1dd42c680e70eaa)))) (q (q (q (w 0x1c1e386e30cfe 0x1e0b280991076 0x104c3e182750fed 0xb841a187e4817b) (w 0x9b404f80ad002a 0x13cc20985d3025a 0x171a073c9ab09ea 0x39c33a8571142e)) (q (w 0x16344d585d309e6 0x40c3f486748207 0x39c27a866f017a 0x1e04c80071356) (w 0x1c4a05ec541131d 0x39c41d80071462 0x157440841038132 0x201c14b41339266))) (q (q (w 0x40c0a2c83b0b32 0xadc39f4007800e 0x263c2a4821e8207 0xd6c35980930a02) (w 0x174c3e1873704ea 0x2a2c081810b0826 0x23144db86068127 0x174c08586bf05b6)) (q (w 0x24c10d841301d2 0x24e04c80071516 0x42c35b81171211 0x1dba003c0070126) (w 0x24e003883b0fa2 0x24c41d80e70edd 0x1c0dd80070d06 0x20ec42c871e8127))))) (q (q (q (q (w 0x7c44f340998fa2 0x59608b86988207 0x6f633887e70d11 0x6f20f6c9cf1509) (w 0x1a4a0dec0b514d2 0x4aa107c0b5022e 0x2bc41d80930da6 0x4aa136c83b1442)) (q (w 0x9f604c809301ce 0xa5633881170d29 0x86c14a81ed0289 0x9f405a809901ce) (w 0x22b44e8414584da 0x19d4324857502f2 0x894113828f14d2 0x294049809908ca))) (q (q (w 0x5e613e80b5016e 0x5140bc87cf0379 0x264209827d01ce 0x83c337414584da) (w 0x9b413e80e7028a 0x9f413640e78132 0x28dc41c8170828b 0x39c0a284a908ca)) (q (w 0x4da0b8c0930132 0x5c42c6856d1326 0x514232814d1506 0x24c04c826d01ce) (w 0x1aec17f831e81cf 0x24cc46280a50592 0x5140aa826d0826 0x2a0416d84a70262)))) (q (q (q (w 0x24e049809901ce 0x1ab204cc13f0d21 0x43436740e7823e 0x1a0a0a2c68b026f) (w 0x49433d414d824a 0x5e6536868a82e3 0xe2c0f8846b062d 0x7b64b58518837b)) (q (w 0x1ab434581050d9d 0x83e21d83d6820b 0x2392112c43b1009 0x15fa136c78b0716) (w 0x9f62aa82410b76 0x90214ac4ab0b55 0x133c242429793d6 0x244c3c8429989a2))) (q (q (w 0x1d6a15ac4d3099a 0x134c489426d84da 0x1b5c36842b7899a 0xb9e429869685a7) (w 0x574504430584b6 0xf4e26e8912867f 0xc1618286df13f9 0xc142eb85d50ee9)) (q (w 0xc142eb86fe860b 0x25bc361430584ba 0xc162bd8305054a 0x1c921f2c5b50789) (w 0x95c182841b8bae 0x10c6089868e860b 0x1d7a235c46f0609 0x11b63bc87830dd6)))))) (q (q (q (q (q (w 0xd961b383651141 0x115a1b3c55104dd 0x2ec0754485880e 0x4840858650890f) (w 0x1346027824a8957 0x119a269c2f507ad 0x70c018448d891a 0x10e426941c388ee)) (q (w 0x13d62bb874e89a7 0x14661b780150615 0x1e2a107c56f041d 0x10ec062457f8fba) (w 0x129424b40c58ade 0x27322d3c56708ca 0x299a2dac3a5009e 0xfe419945df8512))) (q (q (w 0xb1c16483d687f3 0x15f449d83d68c07 0x183e25284788c0f 0x162e2c5858909c5) (w 0x4e42a283d308f9 0xf4e1408223043e 0x24cc2ae89ff0445 0x168c2d083f709ba)) (q (w 0x17844b545a185b6 0x1a5e140880e8d27 0x17543d946c9840e 0xec41f183cc8d97) (w 0xd261a5834887c7 0x37c4d4891f07b9 0x1aca367c3b50aee 0x34054801b020e)))) (q (q (q (w 0x1ace3378013002e 0x112a36cc28b0035 0xdbc18546ed8202 0x1cee20888888e6f) (w 0x2e20dec0610379 0x12944b74745882a 0x1d6e2c388908e9f 0x5c359810b0d79)) (q (w 0x115a006c013001a 0xd0a009c435080a 0xf5a3c5c411080a 0x15bc1eb47c38ad2) (w 0x10ec00682c9058e 0xb2416383dc8f9f 0x196c3f7856f001a 0x1f3c3b981250226))) (q (q (w 0x3419b833b0682 0x13243db47cf878e 0x341648aaa8fa3 0x1f7e2e784fc8fbb) (w 0x1f0a3f2c10d0d79 0x12c40ed47e78876 0xa2c42a85a08fdf 0x189a2d0c0a90036)) (q (w 0x16862d088538ea2 0x3416487451265 0x214e10d85a110a6 0xb1442986dd0c65) (w 0x149a429c00d0592 0x287c4e2488983e6 0x24c2d08632913b 0xcdc19d87cf0c7a))))) (q (q (q (q (w 0x19222d0c00d0682 0x214c3b985a10fca 0x341a083370676 0xcdc19d83410c52) (w 0x48c32945a1801a 0xcec09287728ca7 0x1f960068341066e 0x5042c484010fc5)) (q (w 0x283c44885a50a42 0x50614584df11ba 0xc7c19280790759 0x2a43f286488fc7) (w 0x1f3c31e8093084a 0x3419b833b0682 0x50431347e58fba 0xc84192837f0982))) (q (q (w 0x18cc00d80b900f6 0xaec3f286dd082a 0x18a416482c7058a 0x1f742d084630436) (w 0x341a083370676 0x1f8c03d87448283 0x50432384b5064a 0xb1c162851d0fba)) (q (w 0xcdc19d83410c52 0x1684231821b001a 0x12d608386bc8283 0x5060a08a3d0cf1) (w 0x266a2d0c5670fdd 0x6e4453425984b2 0x189e14588468373 0x18a61d88a0b0799)))) (q (q (q (w 0xfec35ec0a9147d 0x105436c86788dbb 0x112a3a2c3c5015e 0x1dcc1c587e38852) (w 0x162436e85a30e8a 0x24c31982c9058a 0xcdc19d87cf0c7a 0x16440a0800d0682)) (q (w 0x79c4da818c8dbb 0x12a4133846309c6 0xf2409786470a9a 0x186409c802105d6) (w 0x10ac4e4826f08f6 0x112c3be84dd09c2 0x147443185a30b3e 0xb1415d86150596))) (q (q (w 0x1f3c31e80930c66 0x341a083370676 0x4be0a0838b0dba 0x18cc09783ff0d79) (w 0xcec3e7863d0126 0x16440068341066e 0x105436c85a2825f 0x2bc33c87dd07ee)) (q (w 0x24c319812f0ee6 0xcdc19d87cf0c7a 0x4be2c8800d0682 0x137c3be89ed08f5) (w 0x6c14585a509ba 0x24c31982c50596 0xcdc19d87cf0c7a 0x4bc2a2800d0682)))))))) (q (q (q (q (q (q (q (w 0x19e20a0c5910152 0x5062c88141015e 0x166c057821f0cf1 0x164409785450282) (w 0x1f3c31e80930c66 0x341a0833b066e 0x50621c8972825f 0x9ca133c43512e5)) (q (w 0x174c24242738b26 0xf26473826e8577 0xa142d24463863e 0xe761ce880e890b) (w 0xbc602d805505e1 0x12522a6c28b0445 0x7c44f0459b8502 0x101420885188c2b))) (q (q (w 0xf5a30cc45708b6 0xdee2b9849706f6 0x3a025c04b03b5 0x21ca323c41f081a) (w 0x295a33cc5730602 0xa743d246bd8822 0x1b76232870c8db3 0x115219fc27b067d)) (q (w 0xd1c0b54745884e 0x1f3e21a89a682d7 0x1f761ca85e108a5 0x169a307c4650c1d) (w 0x169e23285650ffe 0x1f96016809b058d 0x2c03a86e70619 0x22448d87788dcf)))) (q (q (q (w 0x21c03747ef888a 0x8f424788a48fff 0x214e21d85c70b86 0x1f9c48b823d0b91) (w 0x214c2ac89851162 0x10ec2eb856b12c6 0x1d0c2d248539236 0x137c1fb84190e87)) (q (w 0x1c64343871508a6 0x181c1bb84bd063a 0x1c6c11e85c9122e 0x164c2c688b10fce) (w 0x175c2b58559130a 0x243a20cc91b0876 0x246c20c85c7047a 0x25bc21d85d70ad6))) (q (q (w 0xcd419e84248833 0x23ac17a800e8c0f 0xe841cb868690c7 0x217e25f885e90e7) (w 0x157c48b830309b1 0x10ec1ed83d90ab2 0x207c11a87110176 0x217c3798163054a)) (q (w 0x25b438b89f10e12 0x1adc2b284bd096e 0x18aa11ac5d712de 0x77c04343038696) (w 0x1c262b4897083bf 0x195a38bc87308b9 0x175c38b885f821e 0x10f435b86870822))))) (q (q (q (q (w 0x104c22b4717886e 0xfdc20a874290e7 0x21cc38d84df08ae 0x1c6438b82350e2a) (w 0x23f442f86b6846b 0x8d62eb8717046a 0x8d438981130d6d 0x1c56049871a846b)) (q (w 0xb84343841d0789 0x1594498878f087e 0x1c5e1da871b0b9e 0x8f4389882707b9) (w 0x1594339825f0832 0x1c3c38b82350de6 0x12dc25f84bd0e32 0x173c3ea84fd076a))) (q (q (w 0x110434342358e36 0x16b4294840b10e2 0x9a428882030f82 0x163412b80a90352) (w 0x1c6c2e787d509fa 0x10845594419846a 0x97c3e884c50f7e 0x173c3ea84fd0b1a)) (q (w 0x106411a83b50e36 0x158c24683dc8833 0x159420c8237047a 0x173c3ea84fd0b1a) (w 0x106611a83b50e36 0x1a1c4bf841d0f7d 0x1064498878f087e 0x16342b283b5046a)))) (q (q (q (w 0x1c4211ac71b0b9e 0x2e211ac2350e2a 0x245c3f344198016 0x123621d8559130a) (w 0x158a288c4b712dd 0x25c04d83db07e2 0x11942b983f1876a 0x15ce2758a248a53)) (q (w 0x1a1e39a89970615 0x17aa0efc37d03bd 0x24621bec05b00aa 0x16d418447118aee) (w 0x25a42e643a5874a 0x157e2af82488e27 0x1c2238ac37306de 0x10d44eb471786de))) (q (q (w 0x1f243394719867a 0xb9c07a86b70216 0x1d603a891c85cf 0x143c220856f11ad) (w 0x1ade2e889048ce7 0x254a038c07100fd 0x25c163407f860e 0x1d0e3848975121e)) (q (w 0xfd220cc0110831 0x1362017c3c5005e 0x16f412043f58b26 0xb84275836089b3) (w 0x1c2c0ee82388f1f 0x1d0a0eec58d0b8e 0x772385c3b51272 0x12a441c47bf8ba2)))))) (q (q (q (q (q (w 0x97434647c188ca 0xd8c1b247c98e0e 0x20ac2a285de86c7 0x62e0c5836086cb) (w 0x23e21b0c47f0f09 0x17a21bac30906ea 0x1daa3c2c2a70542 0xbfc13c46d78dae)) (q (w 0x20fc16242798aea 0xb1c0aa87d188f2 0x119424c849702fa 0x1f9e2ba800d014a) (w 0x55431ac12f0c69 0xf0423c41558fa2 0x16fc3f4856302a2 0x5f4386804d0496))) (q (q (w 0x294108846502aa 0x142c3f38575001a 0xec41e841558fce 0x185c30e8609141a) (w 0x8c0b583870702 0x7c441689e7104a 0x93c52c8a52870f 0x1d4a127c2110156)) (q (w 0x158e37e867d105a 0x93c2dfca750d11 0x128c2ba800d0922 0x93c503460982aa) (w 0x124425481f10e1b 0x18242ba8155001a 0x3402687d68fa3 0x1a34142866a8fcf)))) (q (q (q (w 0x2d445d819f070e 0x1f9c125829d0572 0x11a4049857f0e1a 0xb9425484a70422) (w 0x128c0068491049e 0x1f44304857502aa 0x188c3188522870f 0x5ac23d861709ba)) (q (w 0x209409c80230702 0x7c4166886913ce 0x1bf433e87530ac6 0x119423f8469070e) (w 0x93c17284a9094e 0x55400684910aea 0xc1c3eb424f8c12 0x19b2127c00d049e))) (q (q (w 0x10742d743879472 0x158e0a8873c8923 0x1fa4121822701e5 0x3410885750b2a) (w 0xcdc0be84d702fa 0x93c00680b7016a 0xb7c2b18339014a 0x9cc00a40f388ca)) (q (w 0x5f425082738a2a 0x119410880f3049e 0x36c1ae40f38aea 0xd7605b8634849f) (w 0x2940aa84a301e6 0x2a0c3f6849081e7 0x92c3f487c102ab 0x5f407984650aea))))) (q (q (q (q (w 0x11d2250c4f30b1a 0x158e27b84d785c2 0x52c2bfca15035d 0x15d4254898d0d62) (w 0x129413e887e8b2b 0x1340be857504ae 0x5bc0a581a284fb 0x158c00a416f8952)) (q (w 0x1ac42bf84650c6a 0x1340be800d0aea 0xd6450041a38c6a 0x236228808d06be) (w 0x8040468a830bc5 0x171410a81af03c2 0x1fa42ad824b0b9a 0x3cc232857502ae))) (q (q (w 0x9f40248045002a 0x5f4026800d02de 0x2360d1848f0c6a 0x5bc079846502a9) (w 0x5404684f7001a 0x18d4026817d0ab6 0x113c16f818a82ab 0x17140aa85e308a2)) (q (w 0x11942ba855b0b9a 0x9f4006816f01e6 0x68c247817d009a 0x18d400a808d09ee) (w 0x17c045866882ab 0x7c44f0875f0326 0x1b3408385ee80bf 0x19544f0405f80be)))) (q (q (q (w 0x17e02f87050e0e 0x195c38784ad0de5 0x4e4015808b00be 0x1194250847b0372) (w 0x5bc024804501e6 0x18d402682ff001a 0x8dc077402b89ee 0x55414e82df0056)) (q (w 0x1340228015011a 0x107c20c402b8c6a 0x24a202fc561078a 0x294c3f4826309ee) (w 0x15d4170805f0496 0x540be800d01e6 0xae0158635009a 0x13401582e10b29))) (q (q (w 0xae31a817d001a 0xb8426b89790c1d 0xcea02fc4a508ca 0x6ca046c09f015a) (w 0x1b9c0ab4155814a 0xb5c1cd832882df 0x64e25285a682fb 0x18e45980630f61)) (q (w 0x1c4a0d1c56f0449 0x2a720d9c5870a82 0x12a454641b98826 0x1e23f800683c3) (w 0x1f92100c4370575 0x2bc0aa41318262 0x8562608a1082ab 0x1c52112c3bb04cd))))))) (q (q (q (q (q (q (w 0xc041bd42378882 0x9f6220855e84cf 0x230a15dc3710e2d 0x25ec0654215842a) (w 0xbc603082f08197 0x2a821acc2d90ae5 0x22e21afc5d90b26 0x1fa21bdc5710fd2)) (q (w 0x3c31a43bb801a 0xb2427a864288a3 0x10ec4b9448f858e 0xe6418544a18ade) (w 0xcd4229898507ae 0x1aba185c5590a9e 0x7542454007800e 0x5ac189448b839a))) (q (q (w 0x220c11a44ad862a 0xdbc38486d689eb 0x11341a98405145e 0xf141da86d6889b) (w 0x22f4272435186a2 0x4b451784350ed6 0x96c38d820708ae 0x1b444f8872f0fde)) (q (w 0x1cbc368844d06a2 0x1fbc12d871b13e2 0x81c06086d086a3 0x175c1a8845a8183) (w 0x116a1a8c68d0876 0x25d43eb444d846e 0x8d421d86f10e12 0x30639783510182)))) (q (q (q (w 0x164c24688630f85 0x8f42e385c90ab2 0x175c2b4896f1236 0x10ec48780c10876) (w 0xd4c22d40c18de2 0x175c21d80c108ae 0x119453f805e8183 0x175c22b4235894a)) (q (w 0x27c4169872e847b 0x3043b5856509ea 0x42c36840c18bae 0x306060868d05a7) (w 0x24ca1a8c2cd11e1 0x76a246c3b7080a 0x36431943098612 0x44c36844e581ba))) (q (q (w 0x14de06e853689eb 0x150606c83bd1161 0x18341be89af0629 0xdf6179863f0c82) (w 0x8c22afc5d9127d 0x12cc4b745739082 0x7e60ff81f88aff 0x26ca0ffc57b1151)) (q (w 0x1524442457b850a 0x7141aa816e8b2b 0x183c494826f08c6 0x76e1ba81da82df) (w 0x118e0d784db0925 0x17a2199c3630665 0x10ac22542a38546 0x72444f43838706))))) (q (q (q (q (w 0xfd619e83f48393 0x218a249c37913f5 0x10f444743438686 0x10dc21e863c89b7) (w 0x8940a080148b4f 0x89604987528283 0x18d22e4c07f0c69 0x1fa2f4c81d013e)) (q (w 0x27431a45ef81ba 0x2cc0518634813b 0x64e28581928c13 0x1732306c27b119d) (w 0x7340b34623932a 0x59e10387a50466 0xb9a318c2f9063d 0xef40c04633816e))) (q (q (w 0x224c31a82170f7a 0x60606f85370312 0xc820c4c20b13bd 0x18d2021c04f0086) (w 0x1d02027c0e301c2 0x1f3c4314217876a 0xef62bb80e110ee 0x88a29bc435127d)) (q (w 0x2bc34641b7836e 0x18fe04987648c7b 0x183a320c0930ec1 0x195625284651492) (w 0x1f14252896f14f5 0x55c32a4657912a 0xcd419c82348cab 0x28b211ac03109aa)))) (q (q (q (w 0x440ed45638ac6 0x9bc2db82db0432 0x6ac2b18339076e 0x8d42dd85b308ca) (w 0x195c4b6856713d2 0x1c942528465124e 0xc120edc96d0baa 0x76c222825f0152)) (q (w 0x76e32b889512da 0x8a644a82291501 0x1bd44b68a7d0835 0x1cac11487210cae) (w 0x76e4b685d503b6 0x12e183804b00fd 0x14a451680a500bd 0xed402582670c86))) (q (q (w 0x159c23284a50cae 0x76c252846514fe 0x29fa025c4a50f6e 0x18d40edc4a508ca) (w 0x16cc232856710a2 0x64c4b68465124e 0x9e44e04229894a 0x1a2433881f10452)) (q (w 0x14042fd8857024a 0x64c2528465124e 0xc626a80308453 0x244a114c2290095) (w 0x175c51042358a8a 0x99e4b684a510ae 0x99a13cc0c10ef1 0x257a025c04b0452)))))) (q (q (q (q (q (w 0x13fa114c59707d6 0x49433a426787ee 0x159c392885b060b 0xc1e2bf89030966) (w 0xfae05980a3025d 0x1cac3a880930e5d 0x12c39383070dea 0x17a408f87248837)) (q (w 0x2a434c83b500fe 0x1c9c39587510e5e 0x1454180827c8a53 0x1c8c076852884fb) (w 0xd6c33a88090836 0x3b618386f50096 0x1cba20dc3a108b9 0x123a16ec08905ba))) (q (q (w 0xed403f80ad013e 0x12c16e872680ff 0x1c941c583070dea 0x3b428487210e56) (w 0xd6c3e6867485bb 0xb74239872f0ea2 0x1c9c39586f501da 0x1d24076c3070096)) (q (w 0xe2e12b891a85bb 0xb7417387510ce2 0x3b2294c30701da 0x12c29486810716) (w 0x8d611a821e8a53 0x158e26f85458502 0x14a4025857f94ee 0x16ce05a82e68a53)))) (q (q (q (w 0x1a922dbc4b112dd 0x14a417345bb8ea2 0x214c53942dd85ba 0x1a743b145298ace) (w 0x241c17385290dfa 0x3042ee84130126 0xc1c076804b05ba 0x4ac294876885bb)) (q (w 0x1fec38240f981f2 0xb9c07c80c10502 0x12c16e87490efe 0x272060c0ed060e) (w 0x1a24055c24f0156 0x225a07cc21104a2 0x4943ba42dd8562 0x1fea07cc0f90a53))) (q (q (w 0x1c143bf85fb8502 0x3b406080f905ce 0xc1c04980f98f2a 0x13c2e446438096) (w 0x1fe06f807e8b93 0x3e6025830701f1 0x1fe076800d00fd 0x108405189390b91)) (q (w 0x1a2408b86ab0caf 0x3b407c83b500fe 0x1a3207cc6430ed2 0x1a0433e87510256) (w 0x95c07c804b024a 0x814076825105ce 0x190e0768257060e 0x195a34eca130cd5))))) (q (q (q (q (w 0x1a3434e8657876a 0x12c33886810ea2 0xb9c12b80f9060e 0x190e32180ed04a2) (w 0x1a7613a84dd11ed 0x1724051857b0d29 0x137c13383b51272 0x190a133c7010e0e)) (q (w 0x2d434a45c9824a 0x1c0413382e70af6 0xc1c02580890e0e 0x99e2e480f901da) (w 0x243c1ee819509b1 0x3b42b383b50faa 0x227417341958b92 0xed449c83f702aa))) (q (q (w 0x1a32321c68109be 0x38c02786430112 0x3b4025819501be 0x49413385c901f2) (w 0x1a34054885c81c7 0x3e42e480890ea2 0x2a43524195824a 0x654340811f04cf)) (q (w 0x1bf20cac04b024a 0x2a434a46438126 0x190c38382050af6 0x65438080f901c6) (w 0xa320cac3070096 0x1c1c2bd869505ba 0x93c04e809310ea 0x8143808211001a)))) (q (q (q (w 0xffc242409d8dfa 0x8140de869e840b 0x15ec335420589be 0x2d4057829b040a) (w 0x18f204ec09d0a12 0x340ac809d024a 0x1724071819505ce 0x3e407683070096)) (q (w 0x2ae10880aa813b 0x4e4115828d14b5 0x34055867f0206 0x2ae37f821105ba) (w 0x2ae05585090ea9 0x38e049875104f1 0xb9c37f807f0ec2 0x3b407c876d0156))) (q (q (w 0x274060804b060e 0xb9c3a886fe80ff 0x3e418380ed0156 0x304025809d0eda) (w 0x195c50986a28207 0x4ae3bc812b0ec2 0x2ac173807f0206 0x12c3b680f901da)) (q (w 0xc1c060809d0dfe 0xb9c3a8812a80ff 0x1bfc03f825704a2 0x30407c809d0eda) (w 0x12e025830701da 0x1fe285855713b5 0x12a04ec5fb0e4d 0xa041ce40ab92d6)))))))))) (q (q (q (q (q (w 0x3b632389388183 0x12e02585d50155 0x17da055c42914f1 0x278c33f40f984ba) (w 0x12cc2b3825d01f2 0x37431a40f99336 0x25b441b825e8207 0x177427d841308e6)) (q (w 0xae2095c04b045a 0x2d43358285047e 0x1d4417381f10096 0x19c434986890d02) (w 0x4ac346874f01f2 0x1d6c2e3415981f2 0x5660ac867e832b 0x1b02102c5151295))) (q (q (w 0x1b1435a86cd01c6 0x65436640e38876 0x24c413c82810d8a 0xa9444182e701c6) (w 0x159c2eb829512da 0x12c405829d0096 0xb9a071c15901f2 0x1db43a88195815e)) (q (w 0x1dd40448279112a 0x2ada115c6ff052a 0x80c525840f0352 0x1a8c32e82750b5a) (w 0x81c11685670132 0x9e42e7858d0096 0xa543ba876d0ea2 0x8ac12d82e70dfe)))) (q (q (q (w 0x1edc4f082788133 0x96c1738099094a 0xa543ba81f10456 0x3e407181590dfe) (w 0x38e10381848133 0x6162ee896d03d9 0xafa0d4c28101c5 0x213417341038206)) (q (w 0x12c2b385d71106 0x56404c818504f2 0x12c4433816e8133 0xcfa0acc4650ace) (w 0x5be116871d0512 0x6164f482db02b1 0x29720d5c1ab0431 0x9bc184886709ee))) (q (q (w 0x12944f489290c1e 0x12c116856708ca 0x40c06c82be83db 0x8662dc81db0207) (w 0x297a115c7fd0131 0x14ac33b41bf837e 0x159c4b188670386 0x9ca0e1c4a508ca)) (q (w 0x14ac32a81ab8356 0x159c23b80af0afa 0x119407c804b045a 0x4404c892b094a) (w 0x5442cd82e6847f 0x55a0a8c1390096 0x159c11f815110ce 0x546252859901f2))))) (q (q (q (q (w 0x8b42b388af1221 0x11c480423f8096 0x159c44d82ff10de 0x49a023c4a508ca) (w 0x77c18c831b011e 0xc40df80470b42 0x219c4f4815905b2 0x12c11685670386)) (q (w 0x8ac2cc844501f2 0x26449584a508ca 0xce407c805e8063 0x2c0a88867066a) (w 0x8b42b38031115e 0x119411580f90096 0x1b5404c892b094a 0xc604c8ab908ca))) (q (q (w 0x654470875114e1 0x8ac07c80990062 0xa5436640318a3a 0xc604c80310226) (w 0xeac081800b0ffd 0x25b44f485170b72 0x1194252892b05f6 0x29c17387510d8a)) (q (w 0x1b3435a868f024e 0x3e4025822d0cda 0x47c01886b3088a 0x44c04c400b8132) (w 0xae2005c2950016 0xc60f8820304ea 0x1cd421f899703fd 0x1df447a8030808f)))) (q (q (q (w 0x16344b1804704fa 0x1c0441980890f6e 0x3e42b387830efe 0xc614a800b0096) (w 0xc4495821912d9 0xc63598099052a 0x195416f80110355 0x6140ed81ed047e)) (q (w 0x8b42b388670f6e 0x129423280f90096 0x17e0c980991256 0x17c3c180930ec5) (w 0x196a018c00b0062 0x6bc10182130452 0x97c3c6828f1482 0x16342e787eb0a2e))) (w 0x1194252892b13d2 0x8b401886810d1a 0x1acc04c80f90096 0x318016)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(3,702629718503645212),(4,2068969203979667413389927084244996),(5,136904700829720),(6,163),(7,119860593524869),(9,140752589643991),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,11953940563712092479558),(20,995409876590117000),(21,4868350302393597628638938247872644),(23,619037123143232545581432062086),(24,136904700624920),(26,3763527634444456624153),(27,623997346814250650898217566430),(29,88859848212345678522023959),(33,936859236566360199),(35,619045284351808691504917577913),(37,16711999542),(39,1080982120351064196),(41,47831507476487),(43,328789163828887559),(49,13503521121745284743238),(55,7674552683927042113669),(56,7674638261116860506245),(58,7785431311701242953865),(63,1153054011262001342),(66,1035950524204638342),(68,16980582584),(70,113810326364294),(73,2072663),(76,136904700592152),(78,8412535021466838016041),(80,815235104430587928),(85,53332421566486),(88,141302344679536),(94,554003234219024457),(96,563005484932964393),(98,139103322169534),(101,14647138180724011819012),(102,51682885427219),(104,51130847756317),(106,391843407506776071),(113,279256165937225769),(115,136349911810145),(118,115462546628741),(120,75566055071195379099197597),(121,127008962437301),(124,136904701190168),(129,72544072572557129944342660),(130,136349912072312),(136,10470162529),(147,1179745),(148,17614035657403322253988199937570127876),(149,9335174024612942250136),(150,140752589652175),(151,80273342496881),(152,109413420802182),(153,1031445274437165220),(154,454903699236659205),(155,136347495702553),(160,9076811512392852275335),(161,55530236583941),(162,136349643374689),(163,10773348923201055662084),(166,126454038577249),(170,12147802136),(171,810742502202318980),(178,100066027552793),(179,17614360195764928077464281604348329988),(180,262460819745340580137078677510),(181,1459221260285812740),(182,10847144912193109417990),(183,2535563662182935433296210846433284),(184,109961364119624),(188,16644243576),(189,9076838540037728886919),(190,1085495067304075400),(191,819750800968704134),(192,8855405539813737554073),(196,549493036447866899),(197,4787215711312213236697871265726632),(199,727939572700690847966047551493),(202,1253428),(204,34088551882790),(206,40877594701418502638571593429832450184),(207,4899495977),(209,15101255830),(211,32038858770779428822024222),(212,562984041973194793),(214,103915929854108),(215,102266259734690),(217,9076797987844235518022),(219,59927410679853),(220,139103053660256),(221,15435874329),(222,4169419077551936315417),(224,11275567144),(227,3800421132488487018521),(228,130302598029444),(229,8389492795),(231,30239925592079),(233,16980517089),(238,9445872511699845349538),(239,16040190086),(240,127008962322565),(245,14610330271413866733609),(252,1085469776657268881),(256,16980386011),(257,139104932700348),(258,1153048513301045438),(260,4027015221),(263,123709488251078),(266,76473118411317472434397337),(267,123709488210121),(270,33551602487808252008824862),(274,139102583849032),(282,68726724984885),(283,140751918473423),(284,1153060609338491102),(285,2150190453584401461496005454520324),(286,136904298971356),(288,855785096552431766),(290,423386198426673174),(292,118211594543302),(300,136904701288617),(306,391843407708020761),(307,125354594041884),(308,860291444757594268),(309,123157449801753),(310,131954817982561),(311,76171182117838041390874820),(316,138555176222816),(318,140752992264399),(321,68727060545581),(323,29140078370845),(328,684594975807545368),(329,563012082607030325),(330,16712081639),(331,569514685130579030131716055190),(332,7181492294),(337,14352044305545041469484),(342,139103053660188),(346,16912310325),(347,8389484597),(349,136903627776207),(350,9298244508218461790415),(352,72241878047169870420320452),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(359,563005485335814217),(361,16912449561),(362,12027736546106405347334),(368,125908712800453),(369,9445872508401713160392),(371,1474612),(372,508963389319012425),(374,508963389520404559),(376,255045269985431162929767718921),(377,1648379043718479918),(379,9076883578784056991945),(385,262472305979671133940831764508),(386,100065759469622),(389,633901168695811224612172914893),(390,1035945575865442438),(395,508960089106317320),(409,1010191112391524742975638306882),(411,923326993851793540),(413,932334193106534532),(416,986377388634980484),(417,8043748803320638677191),(420,51132458672198),(424,887265758219247657),(428,1085494519158907081),(429,12214255641),(430,131953543233670),(431,132506655138011),(432,2271884921785777626877429379833922),(433,56630687965263),(434,563012079385419817),(435,76171440408285519812329668),(437,62129655373895),(442,75566940487878873294815366),(445,9445818455307559731362),(446,152464945569180218110223820248575415361554),(449,508960090381541455),(451,10201727000),(453,136904298651801),(466,8892371100950370828488),(477,12819292332),(478,68010010372119423368839315),(481,589329584920792348176835461254),(484,76171182117838041390915780),(489,1044961020785696821),(492,122060220711062),(495,1013428127551529110),(497,51133398310982),(498,70126147137333933349601433),(501,10537189489),(503,140752589643931),(504,1108009767845683347),(505,1153045214564843677),(506,9445840983204455760091),(508,1010196854899879905402200621122),(524,98966516727943),(525,1153045214430601361),(529,9445872513899338244253),(536,10469777436),(537,262472306053458110236139733022),(545,83568722632727),(550,1153045214564901071),(552,8855419053362740609158),(554,123709957996701),(561,69823804956922690296709282),(563,15436906723),(565,9482761497894420971673),(566,76171218578922891765350472),(567,1278049),(568,15053034108739421585474),(579,10133643272),(581,56629546967087),(582,125909182669001),(583,64985740238497216365363254),(584,1139548160517578940),(585,126457260597391),(586,32989040255012),(589,1071984270166769830),(590,9335097462319832735945),(591,1085495069048881318),(592,123709488251015),(597,1179673),(598,11953940559863398596612),(602,80273342496797),(609,1153058410315260105),(616,74356280566225577106915463),(617,9076811512392852299977),(618,1135039063399170220),(619,8707908163813708087502),(620,9482630857770965188758),(621,140753663434959),(625,309519165997544756919495245870),(626,9298127371192272715900),(627,13429734148748914294828),(632,83566373601304),(634,16912449633),(638,140754200363223),(639,68726725247029),(643,33551602663459632861003820),(646,9335137972723360481437),(648,136905372770529),(649,77378262682007271071334422),(652,8486484173537817460935),(653,77380587615855029379383470),(660,131956428636185),(663,9335137996915435036834),(666,77380144857964065217847501),(667,77380144799410672321093833),(668,8892402627796626940069),(670,9445818464106941358256),(672,123709487784083),(674,8389492789),(678,68723033800733),(682,1071984270166614182),(685,1130507972356915350),(687,1085491220154384585),(689,68727060865077),(697,391851654649405462),(703,1026889442100944921),(706,153825243944818340661019213899207897399302),(709,37783470270965980770877486),(712,83572682702980),(714,463909248217538601),(717,68723168157732),(723,1013432526067826774),(725,16712081640),(728,9445872508950931800237),(729,1286196),(730,132506655170695),(731,136904701649097),(733,68914527665196939723743260),(735,16107372656),(741,136904768676024),(751,562979093835259945),(754,1751936540138848260),(755,14765711493),(756,9335133488917089820806),(757,1787965337157812228),(758,8412679136658873753686),(759,1040449725516685447),(760,1842008532686258180),(761,1040457421293019305),(763,1245281),(765,68726255165481),(767,85772108308504),(768,3252519),(769,74357129229031411410845828),(770,3350823),(771,1135030266232430748),(772,16107413638),(773,1783483730447679532),(774,68725651234869),(776,1842030525603495980),(777,1108016365452378302),(778,563012079989465129),(780,9445768917363543572679),(781,3318085),(783,3252551),(784,68723436593188),(785,74357719596932352993378470),(786,14610298737421724516418),(787,68725651185693),(788,563009333156831302),(789,262472305979671133941301526556),(792,8560226112736668975239),(793,1089588),(794,131951194325124),(795,277331515939669825596911108140),(799,139103657705574),(800,139103255052384),(804,684627416702812184),(805,1008886589873487968),(809,5387097861545668648985),(813,981897982155882520),(825,139104395911375),(828,1040455223410835663),(835,74357424408493128867758280),(840,29140413874205),(841,136905372786913),(843,563005482315694121),(846,139104931913789),(852,1035883995898503223),(856,1044962122512392367),(857,1335320),(859,16980517069),(861,1013429776953188487),(862,140753663434957),(868,563005482449936425),(869,16712081592),(871,8486470657789723353222),(873,15033639008),(876,105007051874326),(877,423386197889835030),(878,8560329707622524969126),(879,138548934582325),(880,262463237818372264577114095620),(882,702645114417979416),(884,262463237818372264577114382342),(885,1085493419378811016),(886,436899746759041055),(887,9150670547930928717944),(891,423386197419876377),(892,47832447205407),(893,13422362649),(897,15033171992),(900,136904097587398),(901,1121518367771648162),(904,999917328870596761),(908,9187514500331408646344),(910,1491011),(911,1835032),(918,1116992771199565877),(921,123710025072775),(923,1035942826683719814),(925,140752589529289),(927,391847256133115929),(929,1121518367435669636),(930,123709018054751),(931,1153054010859290831),(933,633901773896658357116427010258),(934,77380587593317786634698909),(935,136904701681889),(936,563012082606710825),(947,74961592138865116760277112),(953,1008926177124515936),(962,1751958533391613983),(965,123709890871459),(967,596756318056275521535634677900),(972,463922444504809545),(973,463924093772251215),(974,463922444504735766),(975,123314603042287727034376258),(976,51682885394454),(977,108307264643142),(978,34088551882774),(979,391847256133115935),(980,1062975420302393508),(981,122060220809366),(982,3557179421),(983,139104932954332),(985,17181909176),(986,139104932823228),(987,16980582632),(988,139104932913353),(989,8707894651363880632489),(991,9335160519311417376930),(995,6825997952935096811548),(996,9298280511169976664088),(997,3691421732),(999,1108009218089869462),(1001,262470492037476332793191841836),(1002,140754200223928),(1003,109413554995334),(1004,1121531560635736217),(1005,7933005284632488460420),(1006,9187564039927511089359),(1007,139104932921559),(1008,85772107767832),(1009,436899747497435216),(1012,105015642783906),(1014,851279296895164548),(1016,1153054010859249871),(1017,3691421725),(1018,5608247095405817937944),(1019,4026982453),(1020,68723168157725),(1021,55529364168745),(1022,10201341976),(1024,12214607926),(1025,14362091606),(1026,135254830145686),(1027,10200784920),(1029,123151745278007),(1030,9261373532570748764310),(1031,454896551270432809),(1032,1031448572972048548),(1033,105007051849766),(1034,8412399877743821791256),(1035,454892702644117512),(1036,9445818464106941382829),(1037,140754200363239),(1038,139103322169477),(1039,47832447107103),(1040,60480052420678),(1041,4169401049959085973529),(1042,360328107062009881),(1044,30240126844950),(1047,130300517498972),(1048,563012082606833724),(1050,141303955292272),(1053,97),(1054,1031438677367398553),(1055,1044961022799282309),(1057,3726571094801937383449),(1058,7674638263315883761806),(1059,68725651243061),(1060,8389042226),(1061,68725986730013),(1062,8389058613),(1063,74355727132360018768658485),(1066,8254881845),(1068,15033171993),(1070,138548935098465),(1072,30240126844959),(1073,8043748802220925706402),(1074,423386198426705951),(1076,328789163828887577),(1077,8560226109437798293637),(1078,495452589698629654),(1084,135254360244374),(1085,968389382095954055),(1086,1121531562515046584),(1088,1012666085185398941849200246788),(1090,463924642386993193),(1091,495452588557656105),(1092,508966136889810961),(1093,1153060607928934601),(1094,633901773896041289189075361833),(1096,563017031214735420),(1100,65894242622850078675615876),(1105,1013430327111630998),(1109,463918595878494230),(1114,463926292795432998),(1115,70126147164342885991891080),(1119,7674777890300112208007),(1120,118211594543305),(1122,16980336836),(1123,563012082741321796),(1124,16912310332),(1125,1010196855527141268650463993922),(1126,8389484636),(1128,1126030763626258622),(1129,508963389318750249),(1130,127008492937417),(1132,609136625549358436973267959942),(1133,14899929238),(1136,16107044961),(1137,14765670469),(1138,16107003984),(1140,17614299425299583302691257629165535298),(1142,2271899778577775274351287710793772),(1144,463926291520200745),(1145,136905372795095),(1149,9076798001593969074199),(1151,68726725247067),(1157,14093951069),(1158,9334863232799689334808),(1161,68727664902197),(1162,1076486768202145926),(1165,16711950520),(1168,74357424376962982666748038),(1169,9187514494832574906515),(1170,968375085223182471),(1174,17614177713508382658974751463701684228),(1175,14765711556),(1177,125908847050953),(1178,118210789040263),(1179,9224480049372071608498),(1180,14765670533),(1182,5839020087),(1184,132506252443855),(1185,1085491220154384529),(1186,14027391043),(1187,1153058959735447774),(1188,5839020054),(1190,1153054010859184318),(1191,70126147096801536703266948),(1192,136903627759766),(1194,8892375602350102446216),(1195,139104060448988),(1197,1062977070777835684),(1198,1108003719927685270),(1200,16712081609),(1202,1139545961628704990),(1203,463901001746030623),(1207,16712007905),(1208,135254830145734),(1209,1108007568553951367),(1210,136904097587335),(1211,1121531563320606945),(1213,6308945987),(1214,77380476948901386004447438),(1215,139102650998985),(1216,8892375592454497796232),(1217,8560329692229227577479),(1219,3800484190580187258921),(1220,1153045214430683344),(1221,463918595274121235),(1223,495452590436966473),(1224,1013430877135978650),(1228,136905372655817),(1230,62129789599785),(1231,1085493418707771593),(1232,64987400661665223802036359),(1233,609136020754357694537387278470),(1234,125908847091913),(1235,1108007568822427798),(1236,122060220588185),(1238,495452590638293065),(1240,463918595744276548),(1244,10469212185),(1245,65894242622850079749456006),(1246,1071983720276615337),(1247,29140413915141),(1249,10470228065),(1250,55528894382121),(1251,846777347407683748),(1253,963883583378350217),(1254,132506655170726),(1255,391853303446970393),(1257,463904850171043881),(1258,101165338615944),(1259,9187514498681872695496),(1260,463901001746030614),(1262,3210048751038498021398),(1264,68723637919792),(1266,238717171281231877),(1268,136904701681871),(1269,1035941177416278183),(1271,139104932995303),(1272,140754199961753),(1273,486445391383273513),(1274,4612194981816908029993),(1275,495452590168531017),(1276,463922444504735795),(1278,62126568210473),(1279,1062975421309026341),(1281,563003286044237904),(1282,1783483730783207455),(1287,68726724976693),(1289,55528894308381),(1294,3557138473),(1296,15033630816),(1297,16712081637),(1299,626467786025566774630070681732),(1300,1031448572636012581),(1301,1040457421896999081),(1305,1044949476249731207),(1306,140752388079727),(1309,1085487370991116421),(1313,508963388110798895),(1319,1085493418036633764),(1320,1112516666678870180),(1322,1010193228122421062065371955266),(1325,123155772080153),(1328,16643981409),(1329,262463237855265752722788368388),(1332,1277977),(1333,124809201172684),(1338,16107044889),(1339,15301640217),(1343,127558718603397),(1344,127008962584740),(1348,15032631321),(1349,1835033),(1351,15033630744),(1353,16643981341),(1355,30240126787606),(1356,1008892084880859189),(1357,69521499255630490960830505),(1361,139104396026081),(1363,15033663584),(1368,810733705035440260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533797,get4 s2533797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e04c800b09e9 0x18d2047c5cf03b9 0xed4056809f0bde 0x1a82053c05f13de) (w 0x26404980a9023e 0x1a8202fc0a700be 0x89c12f40998842 0x12c11685670b02)) (q (w 0x1a342e7805f01f2 0x196a053c05f0016 0x173c101827d008e 0x29c04487df0b1a) (w 0x17c34680930cfa 0x11e3dc800b0ace 0x81c34880a90d5d 0x2bc173813f0096))) (q (q (w 0x11c38380310d1a 0x26ea005c00b01f2 0xc61cc838f0d76 0x2a023c00f1131) (w 0x2c135805f824a 0x2a053c5b705ce 0x2be005812510b2 0x10ec3a140f98e9e)) (q (w 0x56608586c082a3 0x149a0c2c00b0876 0x1d0c2f6845306fe 0x3e400681f1030a) (w 0x1bf43b480af0bae 0x1a4c006815104b2 0x1bdc34740f9815e 0x2d621380b5022e)))) (q (q (q (w 0x3e20a8c23d015d 0x2c2228279016a 0x4ac0a880af0096 0x2bc12c800b01d2) (w 0xaca057c2e7016e 0x170c138855702f6 0x8b42b38733040a 0xd7205ac5150096)) (q (w 0x104405a8693014a 0x5422840b58bae 0x1a4c05280b5016f 0x1d8205ac411080a) (w 0x4943aa40f9824a 0x2c05a8a5a8257 0x17e17380af00be 0x129413789e905c1))) (q (q (w 0x6f4362415188ca 0x43435a86bf0d9a 0x54412c800b10b2 0x1084206841f052a) (w 0xb9c057805f016a 0x6405b405f814e 0x2be2148a02814f 0x97a023c015008d)) (q (w 0x159c40d85810966 0x2c074804b045a 0x2d62e7805f0436 0x2de205841d014d) (w 0x54636081070d41 0x81c092884904f1 0x2d4005804b00be 0x12e1cc80a68017))))) (q (q (q (q (w 0x115c0968437014d 0x42c33d405f8836 0x4b614f82a2816b 0x5ee2c7840b005d) (w 0x61600586190e11 0x2c2b2843707e9 0x6ae170892e8327 0xddc11c41bd816e)) (q (w 0x6fe2b784410492 0x170c29d8587105d 0x1bb407f87a48387 0x16c07541db8896) (w 0x7fe17a89a083db 0x211404580450e6d 0xf92045c4930102 0x10fc343420385b6))) (q (q (w 0x73c0eb4213867a 0x5260a482e6839f 0xb9a05cc21b0171 0x93417340a5814a) (w 0x84610882e683af 0x97a10cc21b04c5 0x86c13042278436 0x55e10d81568453)) (q (w 0xb9a115c21b129d 0x271c17342398fae 0x6b610d81ac847b 0x289a050c0a105cd) (w 0x86c134423f8436 0x93e10d890c849b 0x1fb2128c21b1561 0x3cc17342598436)))) (q (q (q (w 0x62e10d818a81e7 0x10620aac15505cd 0x86c101425b8436 0x86e09d82228407) (w 0x97e206841f014d 0x98624c853d14d5 0x98e34088310d11 0x180a025c38f0095)) (q (w 0xed440e809712e6 0x9a60d1843b0ade 0x9ae21b84091285 0x11ea137c3b51181) (w 0xf142ae80ad04b2 0x9c621d855e84b3 0x9ce00b82170779 0x9f6359848f0c91))) (q (q (w 0x21ec2f382710c69 0x1a3a138c273076a 0xbc00c42738516 0x2e41ef83d9002e) (w 0xed42a7893904a2 0xd0c1ee4017842e 0x134c0a080e50f9e 0xf7c4518014805f)) (q (w 0x15bc01740e585fa 0x85c13883b5005f 0x10d400b89a68283 0x29404b83df0032) (w 0x5e0a082170022 0xf1416280dd01c9 0x3a4056809f0d66 0xba072c217076a)))))) (q (q (q (q (q (w 0xed407280170146 0x6200bc21704e2 0x5c208840504de 0x3c163820e805f) (w 0xbc13780150f16 0xed400b84050822 0xbe2ca822e802f 0x15bc2c9843f0b85)) (q (w 0x50604986d081cb 0xba107c43b0899 0x28d4443402f82c6 0x2112017c02f053a) (w 0x8ca10bc37f010e 0x11d2067c161019e 0x58616c84eb0972 0xa0413f80990ed5))) (q (q (w 0x8be1a784e68133 0x8ce25c8a3b0651 0x54213fc1070d81 0x2a435041518152) (w 0x7440ea8198851b 0x7560f385250333 0xa3e05487f90d41 0x1884507813f045d)) (q (w 0xbe404641a5834a 0x27c00680750642 0x1fa4125422f85b6 0x3ba125c30d009a) (w 0xc34026824b0452 0x58c06988288453 0x62c27b82288497 0xc340218195077e)))) (q (q (q (w 0x12f4253822f008e 0xb6c41e83290642 0xedc2ae85610aa6 0x27c0068075076a) (w 0x62e1a984248087 0x12f4114c0e70eed 0xc40c58203045f 0x3404f83b70086)) (q (w 0x1bbc1aa84d4852b 0x20443ec87bb0296 0xedc2ae855305b6 0xdc401b429b8086) (w 0x2a414a403786e6 0xdbc00742958536 0x11c1c880368537 0xc42ac855306a6))) (q (q (w 0x27c1db800d0086 0x234a01bc2950af2 0xa1c10f86e90a92 0x1dd435187710516) (w 0x1b82143c6ff0ede 0x4ec09e854911a6 0x290a09dc223043e 0x1f8c271429583ce)) (q (w 0xe4c023429f8b3a 0x7cc3e9864f068a 0xa5414f8527015e 0x9ec14486a10f36) (w 0xdfc1d7813b0516 0x212c35386950d56 0x2be1bf828711ca 0x1abc3bc81090da1))))) (q (q (q (q (w 0x12e42538033015e 0x2b410180a90592 0xed40748003006e 0xedc00680430062) (w 0xdbc0234037813e 0x13043dd832506aa 0x1d41db855d05b6 0x2be021809f001a)) (q (w 0xc94115849d0535 0x96424841098aba 0x156402380b706aa 0x9642d74203876e) (w 0x1a8408e866084b3 0x10841da80930c82 0x198212cc55904b2 0x24c37e87691112))) (q (q (w 0x80c1c9825909ba 0xb6c01b81090972 0xc41bf8075076a 0x27c1db800d0086) (w 0x4ea018c195015e 0x18fc37e87690132 0x23941d686070126 0x1daa01bc37f06a6)) (q (w 0x10e3b086a11096 0x7cc14a829f0a4d 0x1aac3278383071a 0x212c13d86a70d2a) (w 0x4743574075908e 0x1de203ac0750cd2 0x10c03a8099850e 0xdc19082f9016e)))) (q (q (q (w 0x29a01bc03307ee 0x123420886bb117e 0x18d4035893305b6 0x1d601880ad013e) (w 0xa2057c393117d 0x211a014c3210092 0x10b436880498502 0x264014837f0896)) (q (w 0xdc05780b70086 0xcc1fb80e90006 0x129c4c1402980d6 0x2dc1f4818a806f) (w 0xbf40ff83d90642 0xa4021c06b01ba 0x2662f183f48053 0xd4c0c5836707d2))) (q (q (w 0xa42608215107a 0x1ac01b81950af2 0x27c31a80750086 0xc40548933015a) (w 0x11ac114402985b6 0x21f404c404387ea 0x29c1b383e90086 0xdc18e836f016e)) (q (w 0x27c31a807500d6 0xa416d80a9015a 0xde018893306a6 0x1ac01b822f0649) (w 0x27c31a80750052 0xde16d80a9015a 0xa401b822f0651 0x27c31a806b00ea))))))) (q (q (q (q (q (q (w 0xa605680a905b6 0xca418f806b058d 0x11b431386a2806f 0x1ac00a840b0222) (w 0xfdc054830f08d2 0xe9c1d1893306a6 0x2b425c80370722 0x654014800d013e)) (q (w 0x8fa021c2db0062 0xb2c192842500f6 0xe8c02182c70682 0xa425c803706a6) (w 0x6540548933015a 0xb6c006809f0062 0x29ac27484d68053 0x48c3274031884a))) (q (q (w 0x45434640378cd6 0x45433f40438cd2 0x10a035c6a30cc6 0x1ac01b80291096) (w 0xe9c1c880310816 0xb6c18f83530746 0x1a6201bc4b90052 0x1f2c39780439096)) (q (w 0xfb409889370aea 0xd6409c8425076e 0x24c303830d1502 0x1ae2228037078e) (w 0xb6c15683d30d5d 0xc203ac99f0972 0x12e416d897f118a 0x464346407b933e)))) (q (q (q (w 0xa403a884b00f6 0x46433e4075888a 0xa403580750d42 0x1d6209864080d7) (w 0x2a0404cc1390a99 0x1de43518607061a 0x2be0358075006e 0x55c03cc0790955)) (q (w 0x294423a8027038a 0x1bac25c82db0aa2 0x9c00c82c6816f 0x342328a8105ee) (w 0x91c3e58164804f 0x14e40ab819b032e 0x14cc04841098272 0x72403c807d08b6))) (q (q (w 0x25c04d810908fa 0x214014800d058e 0xb6c25c83a30582 0x2dc013830d06f2) (w 0x2bc375848d0822 0xf4c3464027806e 0x2bc3758025004e 0x12e401482db00ea)) (q (w 0x264527402780d6 0x94446d83e9084a 0x1a8c03d8779004a 0x1ac01380170052) (w 0x1ae04b88da806f 0x11f4296853101c9 0xfa40358341005a 0x1ec01b83290316))))) (q (q (q (q (w 0xb6c0068027002e 0x9e014825b0972 0x15741dc8a7f0171 0xa416d8027078a) (w 0x260400a40278972 0x8ac164816100da 0x2cc051855d076e 0x12e416d800d078a)) (q (w 0xe44318402d804e 0xe9c3294037802a 0xb1c324864b063e 0x1054014800d0146) (w 0xb420f840d006e 0x1ae16d84b9004e 0x103403580250465 0x9e16d8027005a))) (q (q (w 0xe8c018402d8b66 0xcec164831f078a 0x12e400682c7066e 0xb416d8027014a) (w 0xdc1cd8a328063 0x9c31982db0062 0x1b9433f40318972 0x1a8c08a8662806f)) (q (w 0xb401480370222 0xd0451983a7091a 0x29400684b90c66 0x9e01882db004e) (w 0xb61dc83b7008d 0x184a018c04d09a1 0x1fa42e240378aa2 0xbbc41083cc808f)))) (q (q (q (w 0x2532026c42b0a06 0x2a40e0406b8bb2 0x1e635a810b0ce2 0x61203dc1bf0379) (w 0x1f600b843b0bae 0x822042c565011d 0xc2c28c408f84ee 0x2462ac83d708a6)) (q (w 0x25ba04bc00b0e31 0x174c1714099897a 0x16b204dc30f03a6 0x2962c6851b035a) (w 0x1a22057c2a90f4d 0x5cc0aa40b78a52 0x3962b882110486 0x1040a4819d0479))) (q (q (w 0x15c407282470fd2 0x3960b982110cde 0xd2c308862f0805 0x13fc0e581e90b12) (w 0x98c2fb89e11226 0x6c434285b30502 0x19ac28e866f0fd2 0x19b434084df020e)) (q (w 0x13c4024109853a 0x1e44de81e10b82 0x14742b8829d0c2a 0x22da088c10901e6) (w 0x52c4088a2b1396 0x1e40ba84a90be6 0x3cc23281110c2a 0x19bc3f4829d0212)))))) (q (q (q (q (q (w 0x19c10b831481e7 0xb4471405180a2 0x2541bf83a11362 0xbac20a808100a2) (w 0x28c19d40518d06 0x211404a8071007e 0x4cc33d8051072e 0x52c33f8081082a)) (q (w 0x7d403c81130c9a 0x278430a866b03c6 0x1fa4158829d020e 0x146079866d0cde) (w 0x19e0eb80e502a9 0x1e44fe828509e1 0x14614e805100ce 0x13fc08985890605))) (q (q (w 0x41c33585b31226 0x1a0426f88c705da 0x19b4342800300a2 0x9f2028c0f30d06) (w 0x92405180ed126a 0x19fc20a82710116 0x78c0fa85f70c9a 0xa741da85b313c2)) (q (w 0x3cc33787e9045a 0x19b43f080510cfa 0x10f41fb81c280a3 0xfc04381df0e8e) (w 0x17640408845012a 0x78c33f864d0752 0x19ac15c85f7021e 0x282033c66d020e)))) (q (q (q (w 0xea44228095007e 0x19ac04085f70cfe 0xa0433681070c9a 0x1fa4028868900ce) (w 0xa742b882b10cde 0xabc087864d03f2 0x144344866d0cde 0x19e551809a807f)) (q (w 0x1e2038c9150b99 0x364491406980d2 0x1d2c2d440818016 0x1c9c0148720810f) (w 0x5ac1e585848117 0x75430b88290702 0x4fc09485e502de 0xecc10380d5027a))) (q (q (w 0x1fdc3e5827b0762 0x56c4ee40958006 0x31c24b849905ca 0x25fc0bd88628143) (w 0x13c2072c2fd076a 0x29a40ca866d020e 0x45c40340ed8b66 0x3cc4dc866a81e7)) (q (w 0x4462fb8a208213 0x19fa08ac46f154d 0x6a08cc9c314b6 0x24c350401b896a) (w 0x48e0cf8730823b 0x29e21f8441014d 0x1e2098c5d91311 0xe8c0254133898e))))) (q (q (q (q (w 0x4ee21d85a68097 0x275a0a4c5d70325 0x15bc10941618016 0x5ae005897c82cb) (w 0x141a081c00d0205 0x15c4023416f899e 0x5ee2668636808f 0x23620c2c4cd11d9)) (q (w 0x4f4094418b8ada 0x2462a780908253 0x1e20c9c25d00f1 0x7ec03c4197898a) (w 0x6760fe80788337 0x1e20cfc4bf00f1 0x12ec03c41ad8992 0x6f625480788363))) (q (q (w 0x1e20dfc4c100f1 0x95403c41c1895e 0x7260fb80788387 0x1e2039c07300f1) (w 0x94c03c406d80da 0x5de0bb80788397 0x1e20bac17500f1 0x53c03c414b8296)) (q (w 0x1de03b8078829f 0x1e20b9c17300f1 0x60c0bf40798342 0x55e0c1815682ff) (w 0x8620d0c1830995 0x60c11341d38306 0x756267837c8307 0x11d423c81c502ad)))) (q (q (q (w 0x15a40c9858282af 0x6e054801a838b 0x23ca0bfc1d902fd 0x6c2c841d7832e) (w 0xec4440864483b3 0x262c175836100c6 0x77e0a5807880c7 0x6be0ce81c9035d)) (q (w 0x7620e4c5d10e99 0x36e4ea80ef01b6 0x63a0f0c0930d19 0x1804065800100ba) (w 0x32e13d820880bb 0x78e05980a303b1 0x7a620284110cb5 0xed443c895d052d))) (q (q (w 0xe400441f38aee 0x50c075820b0476 0x210c030813f138a 0x9042de85808013) (w 0x1c4412b83dd13d6 0x4fe2b2800b01be 0x16042be81a10325 0x67c0e241438016)) (q (w 0x1dc03681d8833f 0x137c0058a9a80db 0x6860d6858280ef 0x37c0f941c58326) (w 0x1ee1da807a83e7 0x14042a4881311a1 0x7d60b18887110a 0x7de44888550329)))))))) (q (q (q (q (q (q (q (w 0x5de17f81770935 0x6f4232814f107d 0x3260648a62829f 0x68206dc0ad01b5) (w 0xed449041a18386 0x104022887883f3 0x11601187ca8083 0x7ee1e88369079d)) (q (w 0x3fe45580ff0f31 0x7f60ba81bd0db9 0x27920d0c56b0341 0x10fc3b9405980b2) (w 0x1b8c35b81b903ba 0x1de4320856f0ce6 0x4cc28581768373 0x7fe27287aa82ef))) (q (q (w 0x3c00a801903b1 0x77420b8407001f 0x662d8837a802b 0x6c4276819d0a7d) (w 0x10ec25089a283bb 0xd8c03142038ade 0xbc41678135062a 0x1e22031c46105d6)) (q (w 0x10dc22c4135909a 0x1af40074209880a 0x24b2009c7f10026 0x1e642a583b1137e) (w 0x115c202804a8423 0x85621e800e8427 0x3a109c21308b5 0x1cec109843d086e)))) (q (q (q (w 0x1a403981d88427 0x1de42e881b880d3 0x244c17484e280e7 0xa842a185470762) (w 0x6e6175848b01fe 0x2784489851f131d 0x3fc0dc85430a8e 0x6e6277800e81ff)) (q (w 0x1f2a0b4c1d102d1 0x7e0228317003e 0x3c21f840f0031 0x174433981c90a1a) (w 0x1b44086868c8033 0x4361cf800e808b 0x5621d85d30029 0x2ec172880d0b8d))) (q (q (w 0x274c4ec802f053a 0xaac0e7402f8ade 0x81c0ae819903ce 0x1e9406480e28333) (w 0x33c43082a502ba 0x13cc4ab40c9840e 0x164c33c800e819f 0x4ec22d40e38ab2)) (q (w 0x174c100888b0096 0x76c2ce836a8393 0x187c3cf849505aa 0x182c3088129012a) (w 0x276443280cd079e 0x10b40cc80af0156 0x81c2ef80d501a6 0x5bc2718522812b))))) (q (q (q (q (w 0x5740b18369085e 0xa0c2b986db041a 0xa9406986f9103e 0x162c29140af83e2) (w 0x120417784830312 0x141d9816d07aa 0x87c01e8244800b 0x4374403d8bd6)) (q (w 0x1804002803c819b 0x1ca43888682800b 0x27342da817e807b 0x35610385de81a7) (w 0x663c180190d49 0x15bc4b8897300e1 0x9d42484071876a 0x10741e283570fee))) (q (q (w 0x1c405d86d88253 0x15bc09480a707b6 0x1c92038c58d076a 0x213436841299002) (w 0x44e038811302bb 0x1c4089884d0ef1 0x25c2038c1950252 0x15bc4bf80a701ca)) (q (w 0xa040fb40e5801a 0x22e395808b0e5e 0x36400dc0ad0035 0xed42b7880512e6) (w 0x1b7c3fb81948227 0x3940ca808b0152 0x1c92038c071061e 0x1c4088408b860a)))) (q (q (q (w 0x5b630d802080e3 0x7ca0b7c9a90221 0x104077417f8396 0x15bc36781cb01be) (w 0x1f6a020c0710222 0x37c05683dd013e 0x15bc0068111076a 0x3a020c0710082)) (q (w 0x1adc33987bf0816 0x2a5c36840718ade 0x1bc09341898e5e 0x1cdc06c81d908de) (w 0x25c41ed89730926 0x1c0c08883b50ade 0x23433a406f9516 0x1fdc00683b50942))) (q (q (w 0x68c05d81890502 0x15bc4b8837712ca 0x49e48585a281b3 0x1a3402882810366) (w 0x26a4027803d0d12 0x68c1da80d9045a 0x25c41bb896505ca 0x1461da82030ade)) (q (w 0x1441da84a102a9 0x115453440518082 0x80c4b8836f00a2 0x1462b78041076a) (w 0x10602880170081 0xa044688587024d 0x26a41da868d007e 0x3660928a8e80a3)))))) (q (q (q (q (q (w 0x104081c0ad0205 0x2a3c42c80d9024f 0x56c31140d9824e 0x2ec3d28829053a) (w 0x15bc28a830107c2 0x15bc00a4155876a 0xd6c33a4015801a 0x21343464127824e)) (q (w 0x2ec42681888333 0xed433c80150346 0x5609380d90082 0x7a449c412782de) (w 0x42c059868e8367 0x68c02781b3022e 0x544d481270cf2 0x25c200ac3b50082))) (q (q (w 0xed42b784a10472 0x5600a80d9001a 0x3405980a30fb5 0x1bc1eb81150083) (w 0xf0a037c3b50ade 0x20a414e815b006e 0x17bc1ed80bb0462 0x81c46a83b50ade)) (q (w 0x20042fb803782aa 0x36600a81c10a16 0x1b0c08580370cfd 0x70428580d90e4a) (w 0xf5a01bc01500de 0xed42b789730472 0x44201bc037001a 0x5bc01b406f832a)))) (q (q (q (w 0x4e2ec8012806f 0x7d200ac015006e 0xde2b789d911f6 0x1142c6808b029a) (w 0x22e00a8113076a 0x1c943b7858d006d 0x541da808b0ef2 0x22e4268674806f)) (q (w 0xbc3b740d9824a 0x15e42f180d90e4a 0xdc2cc80150226 0x19b201bc103005f) (w 0x7c136871d0192 0x5401788d5006e 0xb9424383e0803f 0x15bc00f882300c2))) (q (q (w 0xc140b88015076a 0x16fc01788d5006e 0x5bc01b8a21006e 0xbe30b84ac803f) (w 0x7fc368801d0191 0x1c43c88015076a 0x1cbc022800d003e 0x3438e801f00e2)) (q (w 0x74089808a803b 0x6a200ec16f024a 0x5bc39240379016 0x743bc8015006e) (w 0x1bc006801f00e2 0x19d403885e8803b 0x341da84a10e5e 0xa740628188803f))))) (q (q (q (q (w 0x68c05d801f0f4a 0x150400d401f803a 0x6e1da84a10cea 0x4b409e8187005d) (w 0xb9415b85fb0b36 0x20a406a856f12e2 0x2ec00f801b0f4a 0x6e00a801d0346)) (q (w 0x6c00fc06101d5 0x740d180bb002a 0x15bc4b884a10472 0x6e006801d076a) (w 0x8e2017c00d04d1 0x6c390875f109a 0x25c41da84a1002e 0x3400e802f0ade))) (q (q (w 0xf433c81b28037 0x3840ec89a9045a 0xde1da84a10346 0x11fc101837700a1) (w 0x15bc4b88017006e 0x68c07081d9005e 0x6c00e83b50942 0x2ec00a801f01da)) (q (w 0x2d200ac01d0346 0x5400d86bf1352 0x44200ac01d002e 0x10ec38f401b8876) (w 0x20ec361810b002a 0x44200ac0150876 0x5d424f401d8152 0x267410e8614803f)))) (q (q (q (w 0xf60548144806f 0xf42ed819709f9 0x29c1ab87ae80a3 0x144006870b125e) (w 0x39c01ec3f7007a 0x21421f81b880a3 0x1be00686730f5e 0x29c05284f90499)) (q (w 0x1ebc04287b50b9e 0x1bc00685690016 0x3c23383f080df 0x7e44ae897f134a) (w 0xed4128825b0172 0xf4037805080e3 0x2a4345403d87ee 0xffc028c1250d5a))) (q (q (w 0x11da045c03d0f2e 0x13643ea40a5837a 0x17da05ac1c3009e 0x5cc0fc40b98152) (w 0x1fdc34c804f016a 0x24e405c85690016 0x34140870b076a 0x2d616b80a6809f)) (q (w 0x24bc05a83ff009d 0x13e00683f70e16 0x1b7c0bf87f70e5d 0x1a343ea80a90b7a) (w 0x2d402781250f92 0x2c1fb870b125e 0x75c045803d001a 0x2a4341403d8116))))))) (q (q (q (q (q (q (w 0x99c340404f8d4e 0xb7c51180a68117 0xb3402788f10116 0x34005870b125e) (w 0xfdc1ff8051024a 0x2a4037404f807a 0x14600581250d06 0x2142e78423014d)) (q (w 0x142042c00d0b1a 0x2c027878907ee 0x2a4022405194c2 0x173c0428086808b) (w 0xfdc02283b50b1a 0x1ba042c85d008b 0x13c022808507ee 0x23c400c404594c2))) (q (q (w 0xb3405484b70306 0x20d449784fd0faa 0x6600680f50a3a 0x112042c351125d) (w 0x13c53080510032 0x1c200cc3f7007a 0x15a400583b51272 0x96c12881f880e3)) (q (w 0x1e0c1da8939004e 0x1c62b4800b00e2 0x12dc2e5846b09f9 0x214038806f0f06) (w 0x13c01e801907ee 0x66022805114c2 0x4342f08537012d 0x3400d870a807b)))) (q (q (q (w 0x8dc048816a8037 0x52421d84530096 0x2a400d40458bae 0xe84007401b87ee) (w 0x2c022404f872e 0x114c3ee803c808b 0x2a9c2eb843b008a 0x7640348924807b)) (q (w 0x64c1da8939013e 0xfdc00d803c808b 0x38c4a3401b8032 0x4c42ec8203073e) (w 0x10ec25086091282 0x1ddc00b83b507ee 0x1ab200cc0190036 0x6c00c803d9526))) (q (q (w 0x6e144821a8033 0x14621a84390355 0x1be1da80b30ecd 0x1c634581370eed) (w 0x14ba042c2930f01 0x340464087801a 0x236006837a8117 0x11a048c00d08c5)) (q (w 0x340d74047801a 0xbe0178070801b 0xa04028806f0e59 0x1e5c0428071082a) (w 0x643c98105005e 0xbc0098070805f 0xbe04f80688027 0x4c01ec0a90079))))) (q (q (q (q (w 0x1462e7807a8027 0x44410185d7041d 0x1be00983b50016 0x4ba038c411001d) (w 0x1a407780dd015a 0x254409f407b8326 0x1ea042c3b501be 0x9e203dc8e10102)) (q (w 0x1ec3ba876d0526 0x64c0cf80190112 0x58203dc06f0026 0x11422789750116) (w 0x1ec0c985690b02 0x50a022c06f0026 0x5942b485cf00a2 0x2c09a40518016))) (q (q (w 0x1ec4b3815c80f7 0x214094405180a2 0x4c037807d00a2 0x2d41e24045808a) (w 0x9bc020825f0e12 0x4940cc4041876a 0x10454c81ad0f6e 0x4c02281ad12de)) (q (w 0x1edc0d0872e80a3 0x104021407b835a 0x1c92020c07b0342 0x6b44b780410342) (w 0x106009804500a2 0x97c30482bb1465 0x10e4d282db097a 0x1db2028c0170cfd)))) (q (q (q (w 0x1de00b877500ee 0x10e04c80430231 0x494072807704f1 0x17dc02840438086) (w 0x4c02280410086 0x10e2b481c48083 0x14602280290081 0x1dec3a880e50f11)) (q (w 0x1b4203bc00b0f0e 0x1d444f9880f0d3a 0x1dc10389670d8a 0x1d44072872e80ef) (w 0x60203bc0770e4e 0x1de021807704ae 0x10c07280c10f29 0x10402880770efe))) (q (q (w 0x660098019008a 0x10633986b7001d 0x64009899900dd 0x1e24364877a8087) (w 0x218436840458e52 0x1a5c362405182c6 0x146103805112ce 0x114028809d0e5d)) (q (w 0x2144798041032e 0x266400581651446 0x4e00980190086 0x29200cc0ab14a9) (w 0x6f424c404188ca 0xdd2021c46502ea 0x12642aa80310aae 0x11606b80688063)))))) (q (q (q (q (q (w 0x115c22e8437009d 0xf601e817880a3 0x1e0a034c5d90425 0x19f2037c68d0052) (w 0x110c4ec407782a2 0x1f60e1891a80f7 0x13c208821508b5 0x1962027c5d700a2)) (q (w 0x1fcc0a4804f0236 0x3ca027c115007a 0x454027803d0716 0x206132868e809f) (w 0x20433587c71235 0x4c350807d0d32 0x1f60278115007a 0x1a9c34c89670d1d))) (q (q (w 0xf4027807d0016 0x26e41c5866a80fb 0xf4027811500fa 0x1b1200ec01d009f) (w 0x17c255407d8052 0x7420a803d0bae 0x17c1c34081809e 0x20405484150bae)) (q (w 0x7600e804f007a 0xf400e81970b55 0x74365803c809f 0x17e02780e90306) (w 0x9c25b89770ea9 0x1db42f084c28103 0x3a040c0810eae 0x175426140858f1e)))) (q (q (q (w 0x1b0c28886c48113 0x22e01e8125003a 0x22a04bc1d10911 0x144328408b8216) (w 0x1a3c20a881703de 0x175402780610d86 0x45c085803d003a 0xeea028c1250116)) (q (w 0x22e035850f1032 0x22600580890eb1 0x15f404385fb04f1 0x2042ea84c30eaa) (w 0x17c2b58051009e 0x146092803d003a 0x11f202fc44711d1 0x52c276837f0f46))) (q (q (w 0x1da040c2eb03ba 0x27c439480130d52 0x175400580510d06 0x1ff2005c03d003a) (w 0x92c362408780a2 0x4c02880770e4e 0x21c51185d513e2 0x7401e804f0016)) (q (w 0x10a421583608133 0x2644c38800813b 0x14403b808713e2 0xf400e85d50026) (w 0x1a02005c00b009e 0x1d7a009c67b004e 0x1634446406f80de 0x1b243af40778e42))))) (q (q (q (q (w 0x1d5c12b872100ee 0x25843d980890cf6 0x742ea85651446 0x13c028800b007a) (w 0x10141f789908017 0x1af426d800f005a 0x2c381801d0bc2 0xc32005c03d00a2)) (q (w 0x1aba00ec31f1466 0x144c3ce402d823a 0x540ac403d85d6 0x63c2f5404f8016) (w 0x7344f040518c02 0x1de30581eb10d2 0x13c043c09305a5 0x1ca402087268113))) (q (q (w 0x27e09086668133 0x137433281390081 0xa042a281210446 0x26204fc09f0ac6) (w 0x88c26e84df0272 0x77a04cc2810a8a 0xac1db80910336 0x1ac428a89cb0022)) (q (w 0x6f402181fd0316 0x5d42b68465029e 0x27c0dd80990afe 0x13c1e3830f006a) (w 0x3dc20140118112 0xcb419888cd1192 0x2fc028862d00ee 0x6c4e7805301d6)))) (q (q (q (w 0x18418781230196 0x44422280110126 0x18aa008c089009e 0x13841f1854905d2) (w 0xa642a28049043e 0x1a6c015c28105d6 0x11140154035822e 0x1d144bd402b81ea)) (q (w 0xc3c01a802b128a 0x2240278111088a 0x5400540118022 0x460088a748057) (w 0x139c05f80510c71 0x15140758009069e 0x1840298049143a 0x5433e4009939e))) (q (q (w 0x1460058011006b 0x137c09c80410d01 0xa042a2822309ba 0x1a0c028824f0d1a) (w 0x2a020c0110d12 0x3fc3364061806a 0x1a240f0800300ef 0x10600880510082)) (q (w 0x19b204cc84f13f9 0x2bc33a409f8022 0x1a24020809f0006 0x44028824f0d1a) (w 0x40402e8a04814b 0x8b41b2861500bb 0x93c346809f014a 0x44342868900a2))))))))) (q (q (q (q (q (q (q (w 0x78402840418082 0x1dc028409f8022 0x1a240018041013e 0x19c3b540118022) (w 0x14601580f88083 0x14400580150081 0x1d82020c0870022 0xc400f4051802a)) (q (w 0x28414e807e803f 0xc6285856d0e7e 0x155c130819d008d 0x5d40218499057a) (w 0x17641af80310d72 0x1b1c0e0856d0a16 0x13c2cc80111512 0x22018c10b0082))) (q (q (w 0x13c0188123056e 0x4428e830f0082 0x186c02a84ac8013 0xc62fc85fd0bca) (w 0x1224455803902d1 0x8842a4854b131e 0xe61758299028e 0x1fdc0f681b502cd)) (q (w 0xa644c580c70f96 0x1222020c0cb05d6 0xa242a4898f02d2 0xc4c01182230442) (w 0xbac14c800100b6 0x6dc11a40018196 0x401880390512 0xbac065804100c6)))) (q (q (q (w 0x628e80871316 0xec41b6809703a9 0x1e74455886d0a8e 0xbca011c98b05d6) (w 0xec0e886050c8a 0x24f44a4898f0912 0xbac000832f0586 0x24008851d009e)) (q (w 0x1c05883f28003 0xf8c08b804900e6 0x109c1bf84490866 0xd8c0e383470422) (w 0x30c1758299104a 0x147418781230046 0x440048001009e 0x1e00580350003))) (q (q (w 0x7a004c0010522 0x15b40e08175007e 0x2433a401f8a16 0xf1c127868d003e) (w 0x441878683000e 0x17c4fc40098002 0xc1758847043e 0xc441a685a4803f)) (q (w 0x7a011c38507fa 0x78414080230d0a 0x2400382eb0002 0x1e642a5821e803f) (w 0xbac011801f013a 0x2400381e10502 0x4428e80010006 0x3c2808534803f))))) (q (q (q (q (w 0x234213843713ee 0x8e2ec81b10102 0x14040ad855b0b89 0x8c34089ad116a) (w 0x1764035803d0176 0xfc2b8801f0cfe 0x784008884d0cea 0x2600480070002)) (q (w 0xe54102808b01a5 0x20542ec83a50946 0x4418785f70cfe 0x7841408683078e) (w 0x7e00380010012 0x5ec01086290665 0x86308861d05d6 0x61431d836302d9))) (q (q (w 0x283c1a483e3034a 0xae2011c2eb0c1a 0x2f2018c1e50916 0xd2432285a305e6) (w 0x8c01086110656 0xb4411d402185d6 0x8447888b5101e 0xbac14080310036)) (q (w 0x2400381e1003e 0x147400080030d0a 0x5dc0f140018022 0x89404981c8800f) (w 0x2600580150c82 0x256a008c0150ea5 0xff41fc401b837e 0x10dc16b800e803f)))) (q (q (q (w 0x6c53b401d803a 0x88c26e84df0272 0x42c35f82810a8a 0x109c2cb80f08037) (w 0x1e41e6800f001a 0x5cc1e082e505f2 0x7640be8955064e 0x28c09983a300da)) (q (w 0x1ae434780b30d9a 0x152c09c81170d7e 0x12410f822307ee 0x2164140884d0216) (w 0x404481250036 0xaf42028070801b 0x6e09980270abe 0x44028801702b1))) (q (q (w 0x2c0008125001a 0x129c4358156801b 0x1b32010ca8108ca 0x17ec08586c5004e) (w 0x2242fd800c8047 0x3c04180848063 0xea413584151282 0x48408b865f0d3e)) (q (w 0x8c3ae80310eae 0x8e00680890002 0xfdc26e87a91265 0x153431382350272) (w 0x1d44362868f05b6 0x8c006808904e6 0x88c51482348063 0x1054499855d0502)))))) (q (q (q (q (q (w 0x1d4436282db0062 0x42c0118089001a 0x1e840fd84708047 0x152c10580bb0be2) (w 0x211c10f809900b2 0x7c41408053046a 0x401186fa8063 0xd6092876c8047)) (q (w 0x17ec01a8027016d 0x4ac011800d0112 0xc201ac0230002 0x74c39287390ae2) (w 0x8c2bc884d024a 0x3401a800b009e 0x5c33d400d8112 0x3403040178002))) (q (q (w 0x19fc00385fe8047 0x34000867b00d2 0x6c15e801c800f 0x19fc1d18093004e) (w 0x19ec0998023078e 0x17dc00680070002 0x1a0416d83d2800f 0x19ec00386890ac6)) (q (w 0x8c00681e10002 0x6fc2b186808037 0x433d81e10036 0x3400386890046) (w 0x6e006866c800f 0x5e00680170cfd 0x78400385fb0025 0x3400080170cfa)))) (q (q (q (w 0x12c16d8020803b 0x1a243a88681091a 0x19f40f08007003a 0x19fc000867b002e) (w 0xcc0324021801a 0x17d4002819107d6 0x1e145028109019a 0x3f4080810f054e)) (q (w 0x7c430a82810036 0xd9400086850006 0x19f40f0801d0d12 0x1ec003800d002e) (w 0x5c33e80210d06 0x782002c007001a 0x1c011800d0bf6 0x43448013002f))) (q (q (w 0xb943fa4013801a 0x940488323075e 0x1ac40ab83c902a6 0x129c23282db1502) (w 0x433d80170d02 0x4c2cc80050a3a 0x3401181e1000e 0x8c06581e0802f)) (q (w 0x3ec1f3401d801a 0x18443e980190762 0x7c47f4019885a 0x79c1c486110fa6) (w 0x1a1400185230a42 0x74002804d06ca 0x1c01181e10026 0x232c2254021801a))))) (q (q (q (q (w 0x1414308801f0b3e 0xd9434280030042 0x5c341801d009a 0x3400381e10026) (w 0x14011801b085a 0x162c00f80188043 0x63200cc4e10c22 0x234c0af845f13fe)) (q (w 0x8426e801903ce 0x1a0416d801d0036 0x5c34189f5009a 0x433d86850006) (w 0x7840098365000a 0x6003800d0046 0x433a80950cd9 0xc002800703c2))) (q (q (w 0x3400980230d0a 0x81c37c815c8003 0x1e054802c800b 0xbc077400d820e) (w 0x24c00240138002 0x115a00bc803000b 0x26c2e980cf0276 0x21343b0876b00ea)) (q (w 0x2c0028011002e 0x1414780008023 0x1dac4018008802f 0x14008830f002e) (w 0x36c0228012800b 0x2a400040098002 0x1a6408386b88023 0x2200bc0110027)))) (q (q (q (w 0x2600080170396 0x22009c0a90025 0x160058015000a 0x2601581410d81) (w 0x24015800d0001 0x4009884d0013 0x3603e86be8017 0x9fc015828d0001)) (q (w 0x1c00040138056 0x4421840078056 0x1a3a00ac0010da6 0x3a00bc011021e) (w 0x176426d86bd0412 0x5c327800f8752 0x5600a80110d56 0x3a400180ff00b9))) (q (q (w 0xd94005822d0002 0x5e00980050c2a 0x16ec014869f0d1e 0xad400380150022) (w 0x4c04980050002 0x4369811f000f 0x1fec083800c8023 0x1bc5098004801b)) (q (w 0x4c049800101d2 0x340004015800e 0x1400380150516 0x46c0838650801b) (w 0x3e008800f000e 0x3c3668107000d 0x1c3138008801f 0x189402b85ea8023))))))) (q (q (w 0x69c1058381039a 0x4f404787ad006e 0x441fd840101a2 0xc00b861503e2) (w 0x2c116800101d2 0x23240078365001a 0x1400380090516 0x7680130126)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h127 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2533797 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1233 u96 96),Z2349,Z3501⟩,⟨Z287,(R u32 Z1513 32),Z2610,Z3932⟩,⟨(R u16 Z734 16),Z1808,Z2806,Z4026⟩,⟨Z985,Z2017,(R (R Z3101 u108 108) u122 122),Z4145⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u106 Z2374 106),Z3661⟩,⟨(R u74 Z491 74),(R u32 Z1556 32),Z2646,Z3951⟩,⟨(R u32 (R u16 Z794 16) 32),(R Z1866 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4053⟩,⟨Z1038,Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1038⟩⟩,⟨⟨(R u65 Z116 65),Z1388,(R u127 Z2425 127),Z3821⟩,⟨Z518,(R u37 (R u1 Z1677 1) 37),Z2689,(R Z3971 u79 79)⟩,⟨Z901,(R u101 Z1898 101),(R u57 Z2923 57),Z4089⟩,⟨(R u85 Z1107 85),(R u106 (R u74 Z2152 74) 106),(R u127 Z3257 127),(R u85 Z1107 85)⟩⟩,⟨⟨Z161,(R Z1442 u96 96),(R u57 Z2490 57),Z3908⟩,⟨Z554,(R u106 Z1758 106),Z2767,Z3998⟩,⟨Z944,Z1957,(R u121 Z2944 121),Z4124⟩,⟨Z1180,Z2222,Z3307,Z1180⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2359,Z3519⟩,⟨Z372,Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u16 Z781 16),Z1813,(R Z2832 u63 63),Z4034⟩,⟨Z995,Z2025,(R u57 Z3111 57),Z4152⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u74 Z1328 74),Z2383,Z3670⟩,⟨(R u106 (R u74 Z498 74) 106),Z1565,Z2677,Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u108 108),Z2886,Z4058⟩,⟨(R u85 Z1060 85),Z2057,(R Z3205 u122 122),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1392,(R u16 Z2444 16),Z3866⟩,⟨Z524,(R u101 (R u65 Z1703 65) 101),Z2693,(R Z3975 u79 79)⟩,⟨Z920,(R u37 Z1907 37),(R u57 Z2927 57),Z4095⟩,⟨(R u85 Z1112 85),Z2181,(R u127 Z3261 127),(R u85 Z1112 85)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),Z2541,Z3916⟩,⟨Z565,Z1771,Z2790,Z4007⟩,⟨Z957,(R u37 Z1969 37),(R u121 Z3028 121),Z4129⟩,⟨(R u32 Z1191 32),(R u101 Z2304 101),Z3319,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),(R u106 Z2366 106),Z3525⟩,⟨(R Z403 u80 80),Z1536,Z2630,Z3941⟩,⟨(R u16 Z786 16),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 Z2841 127),Z4040⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2043,(R u121 Z3138 121),Z4158⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2400,Z3752⟩,⟨(R u74 Z502 74),(R u127 Z1597 127),Z2681,(R Z3961 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),Z2899,Z4079⟩,⟨Z1076,(R u57 Z2076 57),(R Z3210 u122 122),Z1076⟩⟩,⟨⟨Z141,Z1424,Z2469,(R Z3897 u79 79)⟩,⟨Z530,Z1728,(R u37 (R u21 Z2719 21) 37),(R Z3979 u79 79)⟩,⟨Z927,(R u101 Z1932 101),(R u121 Z2936 121),Z4100⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3292 127),(R u21 Z1142 21)⟩⟩,⟨⟨Z179,(R u85 Z1488 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3922⟩,⟨Z654,Z1785,Z2794,Z4014⟩,⟨Z969,(R u101 Z1986 101),(R u127 (R u121 Z3038 121) 127),Z4135⟩,⟨(R u32 Z1200 32),(R u101 Z2316 101),Z3327,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,Z2370,Z3635⟩,⟨(R u74 (R u65 Z437 65) 74),Z1546,Z2642,Z3945⟩,⟨(R u16 Z790 16),Z1845,Z2851,Z4046⟩,⟨Z1023,Z2048,Z3158,Z1023⟩⟩,⟨⟨(R u1 Z102 1),Z1369,Z2413,Z3813⟩,⟨(R u74 Z506 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2685,(R Z3965 u79 79)⟩,⟨Z883,(R u101 Z1891 101),Z2908,Z4085⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),(R u127 Z3245 127),(R u85 Z1103 85)⟩⟩,⟨⟨Z155,Z1435,(R Z2485 u80 80),Z3902⟩,⟨Z542,Z1750,(R u101 (R u85 Z2745 85) 101),Z3986⟩,⟨Z932,(R u101 Z1938 101),(R u121 Z2940 121),Z4107⟩,⟨(R u85 Z1166 85),(R Z2218 u108 108),(R u127 Z3298 127),(R u85 Z1166 85)⟩⟩,⟨⟨Z186,(R u32 Z1504 32),(R Z2591 u122 122),Z3927⟩,⟨(R u74 Z715 74),Z1798,Z2799,Z4021⟩,⟨Z980,(R u101 Z1997 101),Z3052,Z4139⟩,⟨Z1218,Z2332,Z3488,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1234 u96 96),(R Z2351 u42 42),Z3505⟩,⟨Z288,(R u32 Z1515 32),Z2613,Z3933⟩,⟨Z743,Z1809,Z2812,Z4027⟩,⟨Z989,Z2019,(R (R Z3102 u108 108) u122 122),Z4146⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2375,Z3663⟩,⟨(R u106 (R u74 Z492 74) 106),(R u32 Z1558 32),Z2674,Z3952⟩,⟨(R u16 Z795 16),Z1867,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4055⟩,⟨Z1039,Z2054,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1039⟩⟩,⟨⟨(R u65 Z117 65),Z1389,(R Z2430 u79 79),Z3823⟩,⟨Z519,(R u37 (R u1 Z1678 1) 37),Z2690,(R Z3972 u79 79)⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4090⟩,⟨(R u85 Z1108 85),(R u106 (R u74 Z2161 74) 106),(R u127 Z3258 127),(R u85 Z1108 85)⟩⟩,⟨⟨Z162,(R Z1446 u96 96),Z2511,Z3909⟩,⟨Z558,Z1761,Z2768,Z4000⟩,⟨Z945,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z4125⟩,⟨Z1182,(R u37 Z2278 37),(R Z3316 u96 96),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R u106 Z2361 106),Z3521⟩,⟨(R Z400 u80 80),Z1519,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨(R u32 (R u16 Z783 16) 32),Z1814,(R u127 Z2837 127),Z4036⟩,⟨Z1001,Z2028,(R u57 Z3112 57),Z4154⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u122 122),Z2387,Z3742⟩,⟨(R u74 Z499 74),Z1570,Z2678,Z3957⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z2887,Z4061⟩,⟨(R u85 Z1062 85),Z2058,(R Z3206 u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1393,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨Z525,(R u101 (R u65 Z1704 65) 101),Z2696,(R Z3976 u79 79)⟩,⟨Z922,(R u37 Z1910 37),(R u57 Z2928 57),Z4096⟩,⟨(R u21 Z1130 21),Z2185,(R u127 Z3262 127),(R u21 Z1130 21)⟩⟩,⟨⟨Z176,(R u85 Z1478 85),Z2560,Z3918⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1773,Z2791,Z4008⟩,⟨Z959,(R u37 Z1970 37),(R u121 Z3029 121),Z4131⟩,⟨Z1195,(R u101 Z2307 101),Z3321,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),(R u106 Z2367 106),Z3610⟩,⟨(R Z404 u80 80),Z1543,Z2636,Z3942⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2842,Z4041⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2044,(R u127 (R u121 Z3143 121) 127),Z4162⟩⟩,⟨⟨Z88,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2406 u63 63),Z3756⟩,⟨(R u106 (R u74 Z503 74) 106),(R (R Z1600 u79 79) u96 96),Z2682,(R Z3962 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2900,Z4080⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R u127 Z3239 127),(R u21 Z1077 21)⟩⟩,⟨⟨Z149,Z1428,(R Z2482 u108 108),Z3899⟩,⟨Z531,(R Z1734 u42 42),(R u37 (R u21 Z2720 21) 37),Z3982⟩,⟨Z928,(R u101 Z1933 101),(R u121 Z2937 121),Z4104⟩,⟨(R u21 Z1143 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3293 127),(R u21 Z1143 21)⟩⟩,⟨⟨Z181,Z1496,Z2579,Z3923⟩,⟨(R (R Z666 u69 69) u79 79),Z1788,Z2796,Z4017⟩,⟨Z970,(R u101 Z1987 101),(R u121 Z3039 121),Z4136⟩,⟨Z1201,(R u101 Z2317 101),Z3328,Z1201⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2371,Z3639⟩,⟨(R u74 (R u65 Z440 65) 74),(R Z1547 u96 96),Z2643,Z3947⟩,⟨(R u32 (R u16 Z791 16) 32),Z1848,Z2855,Z4048⟩,⟨Z1029,Z2049,Z3168,Z1029⟩⟩,⟨⟨(R u1 Z103 1),Z1372,(R u127 Z2414 127),Z3816⟩,⟨Z512,Z1659,Z2686,(R Z3967 u79 79)⟩,⟨Z894,(R u101 Z1894 101),Z2909,Z4086⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u127 Z3246 127),(R u85 Z1104 85)⟩⟩,⟨⟨Z156,Z1436,(R (R Z2486 u80 80) u108 108),Z3904⟩,⟨Z546,(R u106 Z1752 106),(R u101 (R u85 Z2746 85) 101),Z3991⟩,⟨Z936,(R u101 Z1939 101),(R u121 Z2941 121),Z4108⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),Z3301,(R u85 Z1168 85)⟩⟩,⟨⟨Z187,Z1507,(R Z2592 u122 122),Z3928⟩,⟨(R u16 Z725 16),Z1799,Z2802,Z4022⟩,⟨Z981,(R u101 Z1998 101),Z3096,Z4141⟩,⟨Z1220,Z2339,Z3491,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1235,(R u106 Z2356 106),Z3506⟩,⟨(R Z298 u69 69),(R u32 Z1516 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨(R u16 Z778 16),Z1810,Z2813,Z4030⟩,⟨Z990,Z2022,(R (R Z3104 u108 108) u122 122),Z4148⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u74 Z1320 74),Z2379,Z3665⟩,⟨(R u106 (R u74 Z495 74) 106),(R u32 Z1559 32),Z2675,Z3953⟩,⟨(R u32 (R u16 Z796 16) 32),(R Z1868 u108 108),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4056⟩,⟨(R u21 Z1046 21),Z2055,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1390,Z2435,Z3825⟩,⟨Z521,(R u101 (R u65 Z1692 65) 101),Z2691,(R Z3973 u79 79)⟩,⟨Z904,Z1905,(R u57 Z2925 57),Z4092⟩,⟨(R u85 Z1109 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u127 Z3259 127),(R u85 Z1109 85)⟩⟩,⟨⟨Z163,(R u21 Z1449 21),(R u121 Z2516 121),Z3910⟩,⟨(R Z559 u79 79),Z1765,Z2770,Z4002⟩,⟨Z946,(R u37 Z1960 37),(R u127 (R u121 Z3026 121) 127),Z4126⟩,⟨(R u32 Z1187 32),(R u37 Z2290 37),Z3317,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R u106 Z2362 106),Z3522⟩,⟨(R Z401 u80 80),Z1532,Z2623,Z3938⟩,⟨(R u16 Z784 16),Z1817,Z2838,Z4037⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2031,(R u127 (R u121 Z3132 121) 127),Z4155⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1341,Z2389,Z3745⟩,⟨(R u106 (R u74 Z500 74) 106),(R Z1579 u63 63),Z2679,Z3958⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1876 37),Z2888,Z4062⟩,⟨(R u85 Z1066 85),Z2061,(R Z3207 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1422,Z2463,Z3895⟩,⟨Z528,Z1712,(R u37 (R u21 Z2710 21) 37),(R Z3977 u79 79)⟩,⟨Z924,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4098⟩,⟨(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3263 127),(R u21 Z1140 21)⟩⟩,⟨⟨Z177,(R u85 Z1481 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3919 u79 79)⟩,⟨(R u74 Z594 74),Z1774,Z2792,Z4010⟩,⟨Z962,(R u37 Z1972 37),(R u127 (R u121 Z3036 121) 127),Z4133⟩,⟨(R u32 Z1197 32),(R u101 Z2310 101),Z3322,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),(R u106 Z2368 106),Z3613⟩,⟨(R Z405 u80 80),Z1544,Z2639,Z3943⟩,⟨(R u16 Z788 16),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u127 Z2849 127),Z4042⟩,⟨Z1017,Z2045,(R u127 (R u121 Z3144 121) 127),Z4163⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3773⟩,⟨(R u106 (R u74 Z504 74) 106),(R u32 Z1608 32),Z2683,(R Z3963 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z2906,Z4083⟩,⟨(R u21 Z1081 21),(R u121 (R u106 Z2093 106) 121),(R u127 Z3240 127),(R u21 Z1081 21)⟩⟩,⟨⟨Z150,Z1429,(R (R Z2483 u80 80) u108 108),Z3900⟩,⟨Z532,(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z3983⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z2938 121),Z4105⟩,⟨(R u21 Z1144 21),(R (R Z2196 u59 59) u171 171),(R u127 Z3295 127),(R u21 Z1144 21)⟩⟩,⟨⟨Z182,Z1500,(R Z2588 u122 122),Z3924⟩,⟨Z671,Z1796,Z2797,Z4018⟩,⟨Z971,(R u101 Z1995 101),(R u121 Z3040 121),Z4137⟩,⟨(R u32 Z1202 32),Z2325,Z3351,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2372 106),Z3641⟩,⟨(R u74 Z488 74),Z1553,Z2644,Z3948⟩,⟨(R u16 Z792 16),Z1850,Z2859,Z4051⟩,⟨Z1036,Z2050,Z3178,Z1036⟩⟩,⟨⟨(R u1 Z104 1),Z1373,(R u127 Z2416 127),Z3818⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2687,(R Z3968 u79 79)⟩,⟨Z897,(R u101 Z1895 101),Z2910,Z4087⟩,⟨(R u85 Z1105 85),(R u121 Z2106 121),(R u127 Z3247 127),(R u85 Z1105 85)⟩⟩,⟨⟨Z157,Z1440,(R (R Z2487 u80 80) u108 108),Z3905⟩,⟨Z547,(R u106 Z1753 106),Z2753,Z3992⟩,⟨Z941,(R u101 Z1940 101),(R u121 Z2942 121),Z4110⟩,⟨(R u85 Z1170 85),(R Z2220 u108 108),Z3302,(R u85 Z1170 85)⟩⟩,⟨⟨Z188,(R u32 Z1511 32),(R Z2593 u122 122),Z3930⟩,⟨(R u16 Z730 16),Z1800,Z2803,Z4024⟩,⟨Z982,(R u101 Z2000 101),(R (R Z3099 u108 108) u122 122),Z4143⟩,⟨Z1221,Z2343,Z3495,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1239 57),Z2358,Z3517⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨(R u32 (R u16 Z780 16) 32),Z1811,(R Z2830 u63 63),Z4032⟩,⟨Z992,Z2023,Z3105,Z4150⟩⟩,⟨⟨(R u65 Z64 65),(R u74 Z1326 74),Z2382,Z3668⟩,⟨(R u74 Z497 74),(R u32 Z1561 32),Z2676,Z3954⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z1869 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4057⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,Z3204,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1391,Z2437,Z3854⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),Z2692,(R Z3974 u79 79)⟩,⟨Z906,(R u37 Z1906 37),(R u57 Z2926 57),Z4093⟩,⟨(R u85 Z1111 85),Z2170,(R u127 Z3260 127),(R u85 Z1111 85)⟩⟩,⟨⟨Z173,(R u21 Z1452 21),Z2537,Z3911⟩,⟨(R Z560 u79 79),Z1770,Z2776,Z4004⟩,⟨Z956,(R u37 Z1961 37),(R u121 Z3027 121),Z4128⟩,⟨Z1189,(R Z2299 u173 173),Z3318,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),Z2365,Z3524⟩,⟨Z402,Z1533,Z2626,(R Z3940 u79 79)⟩,⟨(R u32 (R u16 Z785 16) 32),Z1818,(R u127 Z2840 127),Z4038⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2042,(R u121 Z3137 121),Z4157⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2395,Z3749⟩,⟨(R u106 (R u74 Z501 74) 106),(R u127 Z1592 127),Z2680,Z3959⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),Z2896,Z4063⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R Z3209 u122 122),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1423,Z2464,Z3896⟩,⟨Z529,Z1724,(R u37 (R u21 Z2716 21) 37),(R Z3978 u79 79)⟩,⟨Z925,(R u37 Z1913 37),(R u121 Z2935 121),Z4099⟩,⟨(R u21 Z1141 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3291 127),(R u21 Z1141 21)⟩⟩,⟨⟨Z178,(R u85 Z1484 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3921⟩,⟨(R (R Z616 u80 80) u108 108),Z1782,Z2793,Z4012⟩,⟨Z967,(R u101 Z1985 101),(R u127 (R u121 Z3037 121) 127),Z4134⟩,⟨(R u32 Z1199 32),(R u101 Z2311 101),Z3325,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2369,Z3632⟩,⟨(R u74 (R u65 Z434 65) 74),Z1545,Z2641,Z3944⟩,⟨(R u32 (R u16 Z789 16) 32),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u127 Z2850 127),Z4043⟩,⟨Z1018,Z2046,(R u121 Z3150 121),Z4165⟩⟩,⟨⟨(R u1 Z92 1),Z1368,(R u127 Z2411 127),Z3810⟩,⟨(R u106 (R u74 Z505 74) 106),(R u32 (R u16 Z1609 16) 32),Z2684,(R Z3964 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2907,Z4084⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),(R u127 Z3242 127),(R u21 Z1083 21)⟩⟩,⟨⟨Z151,Z1430,(R (R Z2484 u80 80) u108 108),Z3901⟩,⟨Z541,(R u106 Z1749 106),(R u101 (R u85 Z2742 85) 101),Z3984⟩,⟨Z930,(R u101 Z1937 101),(R u121 Z2939 121),Z4106⟩,⟨(R Z1154 u151 151),(R Z2217 u108 108),(R u127 Z3296 127),(R Z1154 u151 151)⟩⟩,⟨⟨Z183,(R u32 Z1501 32),(R Z2589 u122 122),Z3926⟩,⟨(R u16 Z687 16),Z1797,Z2798,Z4020⟩,⟨Z972,(R u101 Z1996 101),(R u121 Z3041 121),Z4138⟩,⟨Z1215,Z2329,Z3357,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u106 Z2373 106),Z3645⟩,⟨(R u106 (R u74 Z489 74) 106),(R u32 Z1554 32),Z2645,Z3949⟩,⟨(R u32 (R u16 Z793 16) 32),(R Z1865 u108 108),Z2863,Z4052⟩,⟨Z1037,Z2051,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1037⟩⟩,⟨⟨(R u65 Z115 65),Z1375,(R u127 Z2420 127),Z3820⟩,⟨Z516,(R u37 (R u1 Z1672 1) 37),Z2688,(R Z3969 u79 79)⟩,⟨Z898,(R u101 Z1896 101),Z2911,Z4088⟩,⟨(R u85 Z1106 85),(R u106 (R u74 Z2150 74) 106),(R u127 Z3252 127),(R u85 Z1106 85)⟩⟩,⟨⟨Z160,(R Z1441 u96 96),Z2488,Z3906⟩,⟨Z548,(R u106 Z1755 106),Z2764,Z3994⟩,⟨Z943,(R u101 Z1941 101),(R u121 Z2943 121),Z4112⟩,⟨(R u85 Z1171 85),(R Z2221 u108 108),Z3304,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,(R u32 Z1512 32),Z2594,Z3931⟩,⟨(R u16 Z731 16),Z1801,Z2804,Z4025⟩,⟨Z983,Z2011,(R Z3100 u122 122),Z4144⟩,⟨Z1224,Z2345,Z3500,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

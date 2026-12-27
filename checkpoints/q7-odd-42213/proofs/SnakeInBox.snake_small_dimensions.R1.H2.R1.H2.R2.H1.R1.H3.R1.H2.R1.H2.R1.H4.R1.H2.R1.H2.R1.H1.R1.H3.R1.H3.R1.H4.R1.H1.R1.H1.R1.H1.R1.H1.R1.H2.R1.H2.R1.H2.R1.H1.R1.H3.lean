import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691405331) (lf 17114587351) (lf 3326251)) (node (lf 7674638256168252850312) (lf 1432213954964701238) (lf 62129722662957) (lf 1179664)) (node (lf 1319057) (lf 15906513101) (lf 811059) (lf 139654889193596)) (node (lf 1532077) (lf 47834259308566) (lf 9445881521099733975230) (lf 1532077))) (node (node (lf 13221568645) (lf 103366241173668) (lf 15504023779) (lf 3227973)) (node (lf 3556941829) (lf 140200551833775) (lf 139104127393965) (lf 139649252048936)) (node (lf 99517145063557) (lf 14027448519) (lf 16712130743) (lf 99517145063557)) (node (lf 15906218125) (lf 6241869907) (lf 141304224686305) (lf 15906218125))) (node (node (lf 13355835527) (lf 1107989974220062870) (lf 1892455) (lf 3293521)) (node (lf 12282159239) (lf 15369609413) (lf 132507192058063) (lf 139650191573046)) (node (lf 10847144912193109426215) (lf 62128917192721) (lf 8389615707) (lf 10847144912193109426215)) (node (lf 11745419407) (lf 139103322218715) (lf 3326211) (lf 11745419407))) (node (node (lf 112161729912964) (lf 4094074925) (lf 136904835916005) (lf 3195245)) (node (lf 6241296397) (lf 745549) (lf 62129789829200) (lf 125359358771296)) (node (lf 22542605918217) (lf 14698602707) (lf 1153060609606910172) (lf 22542605918217)) (node (lf 11879702673) (lf 12913288357932669026382) (lf 3244315) (lf 11879702673)))) (node (node (node (lf 1204357) (lf 12148170899) (lf 53332690051105) (lf 3326257)) (node (lf 1812127763) (lf 1564859) (lf 68726792429613) (lf 126453501706256)) (node (lf 1351717) (lf 14832738445) (lf 2023651) (lf 1351717)) (node (lf 3288703013) (lf 8191327264458147414166) (lf 141304359002361) (lf 3288703013))) (node (node (lf 1105927) (lf 103366241058964) (lf 59380406698052) (lf 3227975)) (node (lf 1237015) (lf 17248542897) (lf 69826572574823) (lf 126455917625396)) (node (lf 125906229436549) (lf 14966972615) (lf 16577781975) (lf 125906229436549)) (node (lf 7449485359) (lf 6376087579) (lf 17249018097) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 8254890043) (lf 60480052543526) (lf 3293523)) (node (lf 2214780949) (lf 56630687948871) (lf 132507191861423) (lf 1884262)) (node (lf 96218610196615) (lf 123709085573265) (lf 17114833147) (lf 96218610196615)) (node (lf 8781505959783715618958) (lf 139103322218701) (lf 3227913) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 12685107381) (lf 136904835915945) (lf 3162479)) (node (lf 10805764239) (lf 1794253) (lf 132507192107185) (lf 138553498501216)) (node (lf 22542538801160) (lf 14832836757) (lf 1153060608667254972) (lf 22542538801160)) (node (lf 132503030833321) (lf 15101321435) (lf 3309861) (lf 132503030833321)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 53332488618016) (lf 3162431)) (node (lf 7748434236364146507923) (lf 17114325175) (lf 139104396091621) (lf 100066832859176)) (node (lf 55528894308389) (lf 6376005711) (lf 2056403) (lf 55528894308389)) (node (lf 7315234853) (lf 9076798001593970114710) (lf 141304358969569) (lf 7315234853))) (node (node (lf 1543626759) (lf 34088551858198) (lf 130307766132933) (lf 3195211)) (node (lf 5838659591) (lf 104466222547104) (lf 69826572574767) (lf 1490998)) (node (lf 30239724216359) (lf 16040714383) (lf 141303956185305) (lf 30239724216359)) (node (lf 4228243471) (lf 6510321755) (lf 3162371) (lf 4228243471))) (node (node (lf 1140924421) (lf 16845873339) (lf 131407143297191) (lf 3211615)) (node (lf 1476558856) (lf 1468229558850871302) (lf 140203773255855) (lf 2080894)) (node (lf 127004935774343) (lf 1080987069898670284) (lf 17114816699) (lf 127004935774343)) (node (lf 62125695688721) (lf 53332690034775) (lf 3162383) (lf 62125695688721))) (node (node (lf 13892968591) (lf 16980091061) (lf 136905372803241) (lf 3309935)) (node (lf 999903581619568782) (lf 5436448837) (lf 8892402629997261095088) (lf 138553766936676)) (node (lf 1044931881915957412) (lf 118761350267028) (lf 69827176546398) (lf 1044931881915957412)) (node (lf 16174686377) (lf 140202833862863) (lf 3227943) (lf 16174686377)))) (node (node (node (lf 4630814725) (lf 29140413874196) (lf 9445746397715736690848) (lf 3326271)) (node (lf 3556941843) (lf 12819325111) (lf 139104396091565) (lf 125355600674856)) (node (lf 10773348923201055662084) (lf 5302181903) (lf 1126035161941164210) (lf 10773348923201055662084)) (node (lf 12684992677) (lf 16711950553) (lf 17249067233) (lf 12684992677))) (node (node (lf 2582715319200744800263) (lf 855784546461073558) (lf 1062977070778040484) (lf 3342667)) (node (lf 10256777044238822162438) (lf 140750240481440) (lf 13503521126143398363182) (lf 126456051843126)) (node (lf 30239724199943) (lf 53331750412305) (lf 136905708339416) (lf 30239724199943)) (node (lf 12819243183) (lf 8389402717) (lf 3252619) (lf 12819243183))) (node (node (lf 92918464454791) (lf 1548349) (lf 9076843046387410583718) (lf 3162467)) (node (lf 119859250946194) (lf 127008023044231) (lf 1974385) (lf 131955757547606)) (node (lf 1035923583082487942) (lf 1522266157846519826) (lf 68727664902236) (lf 1035923583082487942)) (node (lf 11215841098488869093392) (lf 69825498701903) (lf 3227927) (lf 11215841098488869093392))) (node (node (lf 1771031555610981269512) (lf 1564735) (lf 1117024664621449384) (lf 3219847)) (node (lf 270353) (lf 7315497029) (lf 1007715) (lf 139653412798566)) (node (lf 483373) (lf 47834326425623) (lf 141304358887615) (lf 483373)) (node (lf 3691421747) (lf 14967070935) (lf 3195179) (lf 3691421747))))) (node (node (node (node (lf 155653) (lf 11289668611578937106450) (lf 17114587343) (lf 3178801)) (node (lf 1543675923) (lf 1432213954964701230) (lf 68727060930637) (lf 117657408552976)) (node (lf 15100813457) (lf 14832738501) (lf 679987) (lf 15100813457)) (node (lf 1532079) (lf 51682885550102) (lf 9445881521099197104318) (lf 1532079))) (node (node (lf 11074183301) (lf 103366241173652) (lf 15436906723) (lf 3342661)) (node (lf 12147925139) (lf 17114325175) (lf 1080994217999302828) (lf 100067638165556)) (node (lf 125906229469349) (lf 14966989007) (lf 17114783975) (lf 125906229469349)) (node (lf 1433647) (lf 8255152219) (lf 17249050865) (lf 1433647))) (node (node (lf 11208417415) (lf 9076653868811560468630) (lf 56631493189671) (lf 3342673)) (node (lf 14429642887) (lf 15369543813) (lf 132507192058031) (lf 1753174)) (node (lf 10847144907794660253702) (lf 12396644407632502292496) (lf 8389615675) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 16980353243) (lf 3350935) (lf 16040452263))) (node (node (lf 1216014781417381894) (lf 68723570810925) (lf 128108608659625) (lf 3244397)) (node (lf 6241624085) (lf 745551) (lf 62129789829168) (lf 126458870415456)) (node (lf 26940786663433) (lf 14430134419) (lf 1153060609606910140) (lf 26940786663433)) (node (lf 16174686383) (lf 12913288357382577635406) (lf 3178789) (lf 16174686383)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 53332622934096) (lf 3195187)) (node (lf 10134659219) (lf 17114325179) (lf 13429734148748914294828) (lf 131951059927056)) (node (lf 29140078370853) (lf 15906480269) (lf 2023635) (lf 29140078370853)) (node (lf 4094042157) (lf 9076798002144061571222) (lf 141304359002353) (lf 4094042157))) (node (node (lf 1543577607) (lf 1499191) (lf 59380406698020) (lf 3293511)) (node (lf 3691175955) (lf 17248542881) (lf 62129856897103) (lf 131953475846196)) (node (lf 810742502202318980) (lf 16040714439) (lf 16577781943) (lf 810742502202318980)) (node (lf 4228243495) (lf 14967087323) (lf 17249018081) (lf 4228243495))) (node (node (lf 1122313) (lf 4228341811) (lf 56631426072614) (lf 3342675)) (node (lf 1543675913) (lf 56630687883271) (lf 140203773452495) (lf 1966192)) (node (lf 127005338443943) (lf 132506252353741) (lf 16980599003) (lf 127005338443943)) (node (lf 1450033) (lf 16980353229) (lf 3326217) (lf 1450033))) (node (node (lf 11745239183) (lf 16980091067) (lf 136905372803301) (lf 3211631)) (node (lf 12819112087) (lf 1794255) (lf 132507192074417) (lf 139653010145376)) (node (lf 26391030841352) (lf 14564237461) (lf 2089087) (lf 26391030841352)) (node (lf 11879686289) (lf 123710025162959) (lf 3326245) (lf 11879686289)))) (node (node (node (lf 4630585349) (lf 33538661834789) (lf 9445746397716005191888) (lf 3211583)) (node (lf 1220629) (lf 1564847) (lf 132507057823949) (lf 1376296)) (node (lf 55528088969221) (lf 7449747535) (lf 2056371) (lf 55528088969221)) (node (lf 7315365933) (lf 15101272279) (lf 17249067257) (lf 7315365933))) (node (node (lf 2617434119) (lf 30239925518358) (lf 130307766132901) (lf 3244363)) (node (lf 5838921751) (lf 140750240579760) (lf 69826438291535) (lf 117659958689846)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 1153058410315186392) (lf 56628003282983)) (node (lf 7449600047) (lf 8389369947) (lf 3187075) (lf 7449600047))) (node (node (lf 2751537157) (lf 16845889723) (lf 9076870068535266394310) (lf 3293535)) (node (lf 2147663880) (lf 127008023109831) (lf 1144046262788341966) (lf 123159664394326)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 16846119099) (lf 127005875364007)) (node (lf 26941055115281) (lf 69825498701915) (lf 3211535) (lf 26941055115281))) (node (node (lf 1187857) (lf 16980091053) (lf 1117024664621465828) (lf 3342703)) (node (lf 999903581619536014) (lf 6241787981) (lf 9445818464107209818288) (lf 139653278580836)) (node (lf 1044931881915957384) (lf 120960373522580) (lf 69827176546366) (lf 1044931881915957384)) (node (lf 16174686353) (lf 15101321423) (lf 3260711) (lf 16174686353)))) (node (node (node (lf 9463472261) (lf 32988905898004) (lf 9445746396616225063072) (lf 3350935)) (node (lf 172037) (lf 140200551866551) (lf 139104127590605) (lf 126455112319016)) (node (lf 10773348927599370608644) (lf 7449862223) (lf 17114800375) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 136354476007638) (lf 141304224751857) (lf 15906218149))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 1044961022799544484) (lf 3178833)) (node (lf 12282159251) (lf 140750106263712) (lf 13503584177088541343790) (lf 131953610063926)) (node (lf 56628540203047) (lf 62127843434513) (lf 140754200363224) (lf 56628540203047)) (node (lf 11879702671) (lf 8389369933) (lf 3260675) (lf 11879702671))) (node (node (lf 79174032212100) (lf 4094124085) (lf 9076870068535266164902) (lf 3195235)) (node (lf 4093911061) (lf 117661570228358) (lf 62129856946257) (lf 136353804124246)) (node (lf 1035927981531652230) (lf 1761491) (lf 68727664902204) (lf 1035927981531652230)) (node (lf 11216124826914795126800) (lf 69825364451415) (lf 3277079) (lf 11216124826914795126800))) (node (node (lf 2951623176328392572936) (lf 69823216705591) (lf 1941613) (lf 92368640737296)) (node (lf 794657) (lf 5167947789) (lf 1007699) (lf 138554572243056)) (node (lf 483375) (lf 52232641372183) (lf 140204578824383) (lf 483375)) (node (lf 3959857203) (lf 17114587355) (lf 3244331) (lf 3959857203))))) (node (node (node (node (lf 141838207991812) (lf 12282405043) (lf 1843297) (lf 3211569)) (node (lf 3422724115) (lf 1432213954964668462) (lf 68727060930605) (lf 123154966773776)) (node (lf 1843361) (lf 15906480325) (lf 67076786634802) (lf 1843361)) (node (lf 12483674284) (lf 119311441649815) (lf 9445881518900173848766) (lf 12483674284))) (node (node (lf 13221666949) (lf 99517749035156) (lf 1876069) (lf 3162439)) (node (lf 12147925125) (lf 17114325167) (lf 1135039063399170220) (lf 1474612)) (node (lf 125905424130181) (lf 16040730831) (lf 17114783959) (lf 125905424130181)) (node (lf 3288719399) (lf 6376087635) (lf 17249050849) (lf 3288719399))) (node (node (lf 13355901063) (lf 4228358203) (lf 61029808136231) (lf 3162451)) (node (lf 14429905047) (lf 125358017388676) (lf 140203907735759) (lf 1835104)) (node (lf 10847144912193109417990) (lf 12396716465226540220432) (lf 8523833435) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 15101305037) (lf 3178761) (lf 16040583343))) (node (node (lf 1216014783430656015) (lf 8389107765) (lf 136905372803303) (lf 3309933)) (node (lf 414348759649124364) (lf 181425459019852) (lf 62129789599792) (lf 131956428636256)) (node (lf 26940786647049) (lf 14161584277) (lf 1153060609606779068) (lf 26940786647049)) (node (lf 132503030849681) (lf 123710025195735) (lf 3195173) (lf 132503030849681)))) (node (node (node (lf 9798992004) (lf 12282388627) (lf 53332622934048) (lf 3227955)) (node (lf 10403111059) (lf 12819292335) (lf 13429788193594314162220) (lf 139647641436176)) (node (lf 55528357437477) (lf 1695823) (lf 2023603) (lf 55528357437477)) (node (lf 7315267629) (lf 9076770979996205891734) (lf 141304359002337) (lf 7315267629))) (node (node (lf 2617319431) (lf 34638307581975) (lf 55531914428452) (lf 3342663)) (node (lf 5838659603) (lf 12685025441) (lf 62129856897071) (lf 138550545711156)) (node (lf 1026915284316102788) (lf 13893165199) (lf 16577650871) (lf 1026915284316102788)) (node (lf 3154436111) (lf 1810525) (lf 17248952545) (lf 3154436111))) (node (node (lf 1140924423) (lf 8254906427) (lf 60480052314150) (lf 3342685)) (node (lf 2214764553) (lf 1468229559387799623) (lf 140203773452463) (lf 2031736)) (node (lf 100616656707719) (lf 123709085556881) (lf 16980598971) (lf 100616656707719)) (node (lf 26941189333009) (lf 1135030266232520908) (lf 3195149) (lf 26941189333009))) (node (node (lf 13892722831) (lf 139100906021045) (lf 132506789388457) (lf 3244399)) (node (lf 14966595735) (lf 14631420108) (lf 9445818464107210014928) (lf 126459138850916)) (node (lf 26391030824968) (lf 120960776290500) (lf 69827243663423) (lf 26391030824968)) (node (lf 16174686381) (lf 140202833862871) (lf 3162407) (lf 16174686381)))) (node (node (node (lf 2483200005) (lf 32988906012708) (lf 9445746397716005191840) (lf 3277119)) (node (lf 172051) (lf 17114325167) (lf 132507057823917) (lf 117659019165736)) (node (lf 55528894275589) (lf 6375989319) (lf 1859763) (lf 55528894275589)) (node (lf 11879686309) (lf 16711885015) (lf 141304358904033) (lf 11879686309))) (node (node (lf 4764917767) (lf 34088551759894) (lf 130307497435301) (lf 3260747)) (node (lf 47832446984211) (lf 140750240579744) (lf 69826438291503) (lf 123157516910646)) (node (lf 30239321546759) (lf 1712209) (lf 140754200477928) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 68725987057741) (lf 3195139) (lf 4058562945784431820814))) (node (node (lf 2751602697) (lf 12550824091) (lf 9076870068535266394278) (lf 3318163)) (node (lf 2147647496) (lf 118211393151111) (lf 1080995317645164718) (lf 125358687682646)) (node (lf 127005338427527) (lf 6107619411) (lf 1144052860663316666) (lf 127005338427527)) (node (lf 62125695672361) (lf 53332690001999) (lf 3162391) (lf 62125695672361))) (node (node (lf 26939175837705) (lf 139100905971885) (lf 1080992019110461608) (lf 3252619)) (node (lf 999903581216882830) (lf 7315529805) (lf 9445818464106941382832) (lf 131956831289446)) (node (lf 1044931881915941000) (lf 120960776175764) (lf 69827176415294) (lf 1044931881915941000)) (node (lf 8855234388183685070992) (lf 17114603743) (lf 3309863) (lf 8855234388183685070992)))) (node (node (node (lf 10000343173) (lf 103915996995749) (lf 6913040483) (lf 3178821)) (node (lf 434197) (lf 17114325179) (lf 139104127590573) (lf 131952670539816)) (node (lf 99517413531813) (lf 7449731087) (lf 16712130791) (lf 99517413531813)) (node (lf 12684992653) (lf 1794139) (lf 141304224751841) (lf 12684992653))) (node (node (lf 11208302727) (lf 1107989974220161174) (lf 1062975421309026468) (lf 3211601)) (node (lf 14429642899) (lf 1613893) (lf 13503584176538181550126) (lf 136351656640566)) (node (lf 56628540137479) (lf 62128917192781) (lf 2056315) (lf 56628540137479)) (node (lf 16040468655) (lf 12839492374438441861196) (lf 3293443) (lf 16040468655))) (node (node (lf 5167521805) (lf 68723570860085) (lf 9076870067985174806694) (lf 3342691)) (node (lf 6241394709) (lf 126457663250566) (lf 62129856716849) (lf 138552827412566)) (node (lf 1384489) (lf 1794259) (lf 68727664771132) (lf 1384489)) (node (lf 11879702697) (lf 69825364418639) (lf 3293463) (lf 11879702697))) (node (node (lf 7674566190327676371080) (lf 69823216672815) (lf 68727060930661) (lf 98965710602256)) (node (lf 6509830161) (lf 7315628109) (lf 1007667) (lf 139654083887216)) (node (lf 163831125229612) (lf 51682885648454) (lf 9445881521099734106334) (lf 163831125229612)) (node (lf 3557187603) (lf 140202699579599) (lf 3260715) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 53332690051153) (lf 3244337)) (node (lf 5570207763) (lf 12819325111) (lf 68726792429645) (lf 125353990062096)) (node (lf 15100813457) (lf 15906611405) (lf 2056439) (lf 15100813457)) (node (lf 1417261) (lf 9076798002144061571270) (lf 9408965512754617893054) (lf 1417261))) (node (node (lf 13221798021) (lf 846776247694688404) (lf 59930162520101) (lf 3211591)) (node (lf 98966046916740) (lf 12819341473) (lf 1957999) (lf 117659824472116)) (node (lf 125906229502117) (lf 14027448463) (lf 17114783927) (lf 125906229502117)) (node (lf 4228259887) (lf 8255168603) (lf 141303956250849) (lf 4228259887))) (node (node (lf 13356032135) (lf 4094124083) (lf 60480052543558) (lf 3277139)) (node (lf 118209782145159) (lf 1630279) (lf 140203907735727) (lf 1867876)) (node (lf 100617059377319) (lf 132506252353743) (lf 8523833403) (lf 100617059377319)) (node (lf 16040452239) (lf 16980386013) (lf 3211529) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 8389107757) (lf 132506789404841) (lf 3342701)) (node (lf 414364152811913228) (lf 1695949) (lf 62129655382064) (lf 136354475212896)) (node (lf 26391030841380) (lf 14832836805) (lf 1139548160517701820) (lf 26391030841380)) (node (lf 11879686313) (lf 140202833862875) (lf 3227941) (lf 11879686313)))) (node (node (node (lf 1409359877) (lf 837769598330101906) (lf 53332622835744) (lf 3277107)) (node (lf 12013723795) (lf 1564855) (lf 13429788191944442740780) (lf 98967321215016)) (node (lf 29139809902597) (lf 5436465223) (lf 2056419) (lf 29139809902597)) (node (lf 4094009381) (lf 9076798002144061472918) (lf 17249067261) (lf 4094009381))) (node (node (lf 4764803079) (lf 34088551858214) (lf 59380406452260) (lf 3162443)) (node (lf 3691175943) (lf 17248428193) (lf 69826572574799) (lf 139650057355316)) (node (lf 1368103) (lf 16040845519) (lf 2039929) (lf 1368103)) (node (lf 7449468967) (lf 68725987057755) (lf 9482770506747171700960) (lf 7449468967))) (node (node (lf 2751537159) (lf 12819341499) (lf 128108608413863) (lf 3162463)) (node (lf 2147663892) (lf 1468220762757849094) (lf 131407143362735) (lf 2064508)) (node (lf 127005875314855) (lf 132506252353681) (lf 17114816731) (lf 127005875314855)) (node (lf 62125695688745) (lf 1826911) (lf 3293453) (lf 62125695688745))) (node (node (lf 113811198713999) (lf 12685058221) (lf 136904835899561) (lf 3285391)) (node (lf 14966595727) (lf 1679437) (lf 9445818464107210014896) (lf 131956697071716)) (node (lf 792726454291169416) (lf 120960776290452) (lf 69826438225983) (lf 792726454291169416)) (node (lf 11879653521) (lf 15101321431) (lf 3211559) (lf 11879653521)))) (node (node (node (lf 4630683653) (lf 32988906012692) (lf 9445746397716005126304) (lf 3309887)) (node (lf 3556941843) (lf 2089151) (lf 139104396091597) (lf 123156577386536)) (node (lf 10773132750418941878276) (lf 7449731143) (lf 1728691) (lf 10773132750418941878276)) (node (lf 15906250925) (lf 136904298930391) (lf 17249067249) (lf 15906250925))) (node (node (lf 4765048839) (lf 100617327796375) (lf 1062977070778040516) (lf 3293515)) (node (lf 47832446984199) (lf 1153025970829394080) (lf 13503584177088541540430) (lf 125356540198966)) (node (lf 56628540153895) (lf 62128917192783) (lf 140754200477912) (lf 56628540153895)) (node (lf 11879702695) (lf 6510321741) (lf 3227907) (lf 11879702695))) (node (node (lf 9740061023700435124228) (lf 16845856923) (lf 8781695141208057757862) (lf 3342687)) (node (lf 1270064576834265106) (lf 127007486173319) (lf 1144046262788145326) (lf 126458199326806)) (node (lf 127005875298439) (lf 5839151123) (lf 2072701) (lf 127005875298439)) (node (lf 62125695639569) (lf 69825498701911) (lf 3211543) (lf 62125695639569))) (node (node (lf 44531361882121) (lf 1135011022429913260) (lf 1117024664621465768) (lf 3187075)) (node (lf 1318945) (lf 6241755205) (lf 9445818463007429755056) (lf 138553901154406)) (node (lf 385069) (lf 1761367) (lf 69826371108926) (lf 385069)) (node (lf 1466419) (lf 140202699612375) (lf 3162411) (lf 1466419)))) (node (node (node (lf 11074084997) (lf 99517816152213) (lf 194620404039779) (lf 3195205)) (node (lf 3556941829) (lf 12819292335) (lf 130307497500845) (lf 138549740404776)) (node (lf 125905692598437) (lf 4058707078566841466894) (lf 16712130775) (lf 125905692598437)) (node (lf 15906349229) (lf 6376104027) (lf 17249050873) (lf 15906349229))) (node (node (lf 13355786375) (lf 1107986125593821334) (lf 1062977070777794724) (lf 3244369)) (node (lf 118209782145171) (lf 178125984538628) (lf 140203907735783) (lf 138550679928886)) (node (lf 10846928735012546469894) (lf 53331750395921) (lf 8523849851) (lf 10846928735012546469894)) (node (lf 12819226791) (lf 15101305051) (lf 3318163) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 8389107771) (lf 132506789404901) (lf 3178861)) (node (lf 4093812749) (lf 647245) (lf 62129722499121) (lf 139652339056726)) (node (lf 26940786663461) (lf 1728659) (lf 68726725247036) (lf 26940786663461)) (node (lf 97318524493969) (lf 12913153249393756520526) (lf 3326231) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 1432179320012849198) (lf 62129722662989) (lf 100065222246416)) (node (lf 6509830161) (lf 14027432133) (lf 811091) (lf 138555109113976)) (node (lf 1433773) (lf 51682885648406) (lf 9445881521099734106302) (lf 1433773)) (node (lf 3959873587) (lf 14967038159) (lf 3309867) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8e611c850d0481 0x15d2120c2050479 0xa540c247038a7e 0x13ec2ba47058516) (w 0x14941fe83868e0f 0x112c28082328e13 0x9f4098822e8e17 0x178c2fd811902fa)) (q (w 0x16c42db85b30b72 0x145422a470d800a 0x12a42b9470f8a1a 0x124401282c48e23) (w 0x152c2b0836d06de 0x13f4118471386ba 0x1c5e281837e8e2b 0x158238cc1f90461))) (q (q (w 0x142c1c7471b8a92 0x27410b43898712 0x17ce33785f2871f 0x1ba238ec5890e35) (w 0x158238fc59f0b56 0xa4c0c247218a0e 0x107422342898512 0x15242c785648e47)) (q (w 0x1b9e08286e68e4b 0x1592393c6790c61 0x9c439247298a92 0x1cb62c485328e57) (w 0x8e2397c2970b01 0xa8c11e47318546 0x14b411e47338a4e 0x1cde27d85708e6b)))) (q (q (q (w 0x15242b1473986fa 0x1ca62c687288e77 0x8ba39ec1e70309 0xaea0d6c1b1035a) (w 0x7e410c41b183e2 0x1d0624885688e7f 0x18da2dfc5bf0bb9 0x5f417285ff0caa)) (q (w 0x9cc26381848bbb 0x147c29b474384d6 0x1d1e29085368e8b 0x1d2605182090445) (w 0x1ce23a5c0a30019 0xaca18cc319063a 0x9c42b2431d83e2 0x5f42e186008e73))) (q (q (w 0x1d36293823c8c03 0x1d3e147814d0471 0x10b23a8c20d0479 0x15340c247538a02) (w 0x176633a85d88eab 0x6122efc5c30bbd 0xf5c2074757832a 0x53c295845a8eb3)) (q (w 0x1d760a382388eb7 0x5d214dc29b0309 0x11ec2b4475f83e2 0x1d8e2a285748ec3) (w 0x14da2ffc5ff02f9 0xf1c39447658a36 0x1da625485768ecf 0x1b0a3b5c52d047d))))) (q (q (q (q (w 0x9942ae476d85a6 0x1004368476f8772 0x1dce052874a8ee3 0x85a3bac47d0abd) (w 0xd6c1c5477783f2 0x1dee29f855c8ef3 0x14623bec1110429 0x13f42ae45538aa6)) (q (w 0x1e061eb837c8eff 0x19aa3c1c59f0a65 0x1e1625c82e50e4e 0x15f23c3c1f9045d) (w 0x19d42db47898a92 0x1e3600285fb0f17 0x10dc21d819b0949 0x1e4613a81848f1f))) (q (q (w 0x1e423c9c11102cd 0x1e2c319479184da 0x10423c5c2e5000a 0x36407a47958772) (w 0x1e5e161878e81eb 0x18ca3ccc1f90429 0x13e4215479b8cea 0x1e7e10282248f3b)) (q (w 0x17023d0c1110859 0x82404845c18b86 0xa640cc81848123 0x81412082250446) (w 0x170e10585188533 0x13b23d1c20b0309 0x14ca276c4f5032e 0x15440c247a5872a)))) (q (q (q (w 0x1ea605983828f4f 0x1ea23d5c1f90465 0x12142ad47a987ae 0x1ebe04e80d48f5b) (w 0x103a3d8c0a901a5 0x147429a47b38682 0x123dbc44f0f6b 0xaca2dbc5b90b6e)) (q (w 0x1b2a2dcc1bf036e 0x34a3dcc6c708fa 0xd842a947bb80aa 0x1ef605480ce8aa7) (w 0x1efe0a987a30479 0x6123e0c2050441 0x1e340be47c38296 0x17ee2fd817c8f1b))) (q (q (w 0x1ac23e2c501045d 0x10a23e3c693029e 0x18cc17247c989f2 0x1f2e13481848c67) (w 0x88a3e6c0230445 0xd0434047cf8332 0x1f4e27e85748fa3 0x16c62d985b10009)) (q (w 0xac22d9c28f0561 0x3ec20647d584b2 0x1f6605983808faf 0x34a3edc3cf0819) (w 0x24c06747dd815e 0x1f862a4857e8fbf 0x3523f1c1010d05 0x167c3db47e5813e)))))) (q (q (q (q (q (w 0xe0428182328fcf 0x1fae161843a8fd3 0x1f2a3f6c3950a71 0x8143cf82230332) (w 0x1fbe1dc85588f3f 0x85a3f8c53f0edd 0x2a411947f38efe 0x1fde13282168feb)) (q (w 0x1fee0fc87f9813a 0x33a3fec3ad0821 0xf5c20647ff813a 0x1b443b683b91003) (w 0x14e41ca82db01f6 0x113c023851d0b26 0x1a823b6c7e70d9e 0x14623f3c69507ae))) (q (q (w 0x1eda401c35f041a 0x11f42ac476d8eda 0x95c12a8518900b 0x1214131855a84ab) (w 0xb94393865084af 0x1f2a403c3e30e4f 0xe6429947cb84de 0x1db42d586ea9013)) (q (w 0xd6c1b8480b8f6e 0x1edc2c9880a901b 0x202e280842a8f6f 0xe6429b480f8432) (w 0xe0427f84469023 0xad40f087ca9027 0x10cc11048158572 0x14dc283850d0ac6)))) (q (q (q (w 0x7ac38244338a76 0x1d1240bc2b50576 0x6541104745872e 0x6560cb85630a26) (w 0x15c240cc06b0101 0x16ac408481b8952 0x11842108458903b 0x16ac3a2481f8a3a)) (q (w 0x20861f583868e8b 0x1f3610287cd0f81 0x1a02411c35b0719 0x1484408482580aa) (w 0x20a61fa8580904f 0x187a415c41d0891 0x20b631e861f8cf2 0x604103812d0441))) (q (q (w 0x114023823e905f 0x20ce08482289063 0x177241ac32b09ad 0x112a41bc4b3096a) (w 0x108422a483989fe 0x20f609b844c9077 0xae241fc4a91055 0x14fc2b8484183c6)) (q (w 0xaec0f682889087 0xfac20c4845856a 0x11f42ad4847868e 0x4bc054823e9093) (w 0x147423085389097 0x213e232853a909b 0xa24428c1b70571 0xa22429c26f0f96))))) (q (q (q (q (w 0x215615a82bb03d6 0xa240f0806b0391 0x215413787cb10a6 0xa340f6818490a7) (w 0x215e15a82bb050e 0xe0242cc1530475 0xf1c2b248399072 0xa1c0c2485b8b4a)) (q (w 0x217e1e3856890bb 0x218629382910475 0x158a3bcc3930ef1 0x6e43ab48638922) (w 0x219601f84588eaf 0x88c11482070ead 0x12a442147578576 0x21a628a822090cf))) (q (q (w 0x106a435c5150449 0xc2c030486d8602 0x17062e0800490df 0x78c15c81c509e5) (w 0x21ce29f855890e3 0x8ea43ac1e30f95 0x8fa428c28d10a2 0xa343e5487782ae)) (q (w 0xa6a43cc2bb0572 0x4a4112429b8542 0x9040df823e90f7 0x1f3c112487d840a) (w 0x4bc13c82388f9f 0x220625484e290ff 0x3ca419c2591065 0x70614f82390382)))) (q (q (q (w 0xa62441c41d0895 0x149c120429990fa 0x1e9c2bf48858522 0x1b2c0eb8680910f) (w 0x41414482b89113 0x2236021823a9117 0x612447c3c706dd 0x9da448c27304d6)) (q (w 0x15fa13bc17f0306 0x108422948938a26 0x225e1478238912b 0x15ca44cc4310ac1) (w 0x131c3d3489b8a7e 0x188244ec5850b02 0x215a3cdc2e50f36 0xaea43cc87910ea))) (q (q (w 0x10f244fc26f03da 0x1602450c5610a1e 0x228e3d38185053a 0x1d5e13887570569) (w 0x160e2c185070b09 0x1e922c2c5210481 0x148429a47a58a3e 0x1fb628f87ec914b)) (q (w 0x6523a7c0c10e9d 0x14ac3df419584ea 0x215608088548f7f 0x214a18cc3dd0631) (w 0x16f400248538202 0x16d62da80048b7b 0x5f2002c5bb0009 0x17e40be45bb8bee))))))) (q (q (q (q (q (q (w 0x5f62fe817c8bef 0x80a2fcc60d0405 0x182c10145fd8c1e 0x182e31782e48407) (w 0xb92306c63105c9 0x18dc172460f8c6a 0xb9631c82e48c5f 0xd62318c64906b1)) (q (w 0x192c1ac46358c8e 0xd6632283588c6f 0x107a31cc65d083d 0x196420f46458cb6) (w 0x184633b8610883f 0x17522e8c6770ba1 0x19dc2f645d58cee 0x189633b86248bdb))) (q (q (w 0x19a2323c6770c9d 0x19dc2dd46498cee 0x182e33b860a8b77 0x107a1acc67706b1) (w 0x19e42e6441f8cee 0x179633c85e48b9b 0x16d2325c6790cc1 0x19e42fb45b58cf2)) (q (w 0x80e33c82028bef 0x1912306c6790c19 0x19d42e446458cf2 0x179e33a85e68b93) (w 0x18822f8c6750be1 0x19d431446218cea 0x17e633a85f88c53 0x5f2002c66f0009)))) (q (q (q (w 0x19bc307417d8cde 0x173e32a85ce8c1f 0x1902315c6550c55 0x195432946418caa) (w 0x16f632a85bc8c9f 0x18c2317c6550c5d 0x186c30c46318caa 0x17ae30d85ea8c33)) (q (w 0x18222e5c61b0b95 0x1efc11c46098c36 0x194e17487128c37 0x203a32ac5010431) (w 0x44421746598222 0x4443a982148cb7 0x7f40fd878c8cbb 0x198610d8217021e))) (q (q (w 0x1162334c80b0429 0x19d60a7866f8a56 0x19de251819f0ac9 0x10b40c682f90bb9) (w 0x12a435446798856 0x48411247138d56 0x19de33b85608ea7 0x1e360eb805502d9)) (q (w 0xad40f081eb10b9 0xa3415c47bf8576 0x1efc44881e11017 0xaf615e8372901f) (w 0x217642484fd0ef9 0x882453c4a70ae5 0x20bc10388a98046 0x6540dc8185105f))))) (q (q (q (q (w 0x1d5e3ab82bb056a 0x182c089861d057d 0x156230ec42b0852 0x1042455c42b09f2) (w 0x66c25148ad867a 0x884458c307115f 0x141c28685630aca 0x15940cb87549167)) (q (w 0xe5429b47558ad2 0x15242c048b58a3e 0x1d5e1388756916f 0x88c011819b0259) (w 0x15a42b285130442 0x42409781669173 0x22ee10287c10476 0x20be103882f0445))) (q (q (w 0x22f60f581e10309 0x112245fc0ab0b6d 0x230620e84a9026e 0x9ec0b3810d0bfd) (w 0x1d8a461c27d045a 0xcf4172476387a6 0x11fc17248c5866e 0x231420784e707b2)) (q (w 0x17042de88c30ec6 0x33c029804f0156 0x15142b848c781aa 0x232e28985669193) (w 0x2322466c47f09c1 0x232626e88c507a6 0xf4c2b788cd05c9 0x1804464840f07b2)))) (q (q (q (w 0x151c30048cf84f6 0x1d8c26e88c50ae6 0x234e04d80d491a3 0x4dc41548d58b6e) (w 0x34c116816a91af 0x236e055878a91b3 0x103425383cf0af9 0x159423d83ad09c6)) (q (w 0x237629285490e76 0x103a46fc53d0ac9 0x230a470c4e50ade 0x14c02780ab0b7a) (w 0x176a461c8d9019e 0x22ea2edc0b9000a 0x199424748bb8a5a 0x2bc2e048e38c5e))) (q (q (w 0x239e02785c091cb 0x2ac11848e980a6 0x4c430085c103fe 0x5ac089810d026a) (w 0x80411848eb82da 0x23aa477c0ab11db 0x22ea474c8ef11d2 0xa3c11e48bb851e)) (q (w 0x14b410288eb818a 0x23ce09885fa91e3 0x33a47ac3d30819 0x22da425c1671096) (w 0x5ec14248f78a4a 0xa5c36042818502 0xc1c2514285851e 0x140c11848f98ac6)))))) (q (q (q (q (q (w 0x23f62a6856491f7 0x23d247fc29711ed 0x170446288f58762 0x13c02988c7012a) (w 0x231e46c86d10d8e 0x231e46388e10da1 0x1d8c46288e90d8d 0x14c2e048e18da2)) (q (w 0x6440b3816d026a 0xc6c17288e911c6 0x104420783b1076e 0x23bc47084e709ca) (w 0x1ac2463c557118e 0x44c15f48bb9176 0x22ea470c4290856 0x212a45dc0fb118e))) (q (q (w 0x1f0411181090126 0x2372425c52d040a 0x22ee07d88bb0b1e 0x33a463c09501c9) (w 0x112a46ec0ab012a 0x240620e88e9826e 0x1b0a481c2970b05 0xc1c2b248bb9176)) (q (w 0x241e052836e920b 0x111a484c0950b79 0x22ea485c41d0952 0x13f411748bb84e2) (w 0x243e09a8232921b 0x1382488c58f116d 0xa5c15b491388f6 0x245e47886b0922b)))) (q (q (q (w 0x246608088f10cfd 0x1ac245fc0af117d 0x180248dc1cb0b66 0x23244688571049a) (w 0x235248ec40f09ba 0x7fc1178163026a 0xedc17286330c02 0x73c46788ef11ab)) (q (w 0xf64208839f03aa 0x180248fc6c7081e 0x232646488d104f6 0x23460ea81cf123e) (w 0x247e1d687250da1 0xa5c45b49218822 0x1032491c6d10b1e 0x247e49183cf123e))) (q (q (w 0x14a437988d70df1 0x248426e891f0a4a 0x246e48d88d109bb 0x232446788d50821) (w 0xf642d986b311ba 0x73c0e5891d11ea 0x163c48a48c983aa 0x246c36a88c90dbe)) (q (w 0x232607d88bb0396 0x2344467c1d71231 0x234426e88ce91a3 0x75c07d88c90fc6) (w 0x239226ec2711176 0x35446e80d30136 0x22ee23e84288fc7 0x2312464c53f1091))))) (q (q (q (q (w 0x10442a082490c02 0x1852467c55f0ab2 0x235614188d182fa 0x150430e48e5848a) (w 0x1504403461d89f2 0x104248dc77b0aba 0x3ec1dc88cf09be 0x13740e781d50d9e)) (q (w 0xcf430e87ee89bf 0x187623e84e7066e 0x15723f7c1ff0a09 0x161a467c25f0a86) (w 0x1874363491d8a4a 0x137626e84df0d9e 0x137e05e80c30019 0x18760d381a90ae5))) (q (q (w 0x247e0d381a90aed 0x229a490c58f0e75 0x1c1447b48a78a7a 0x248e2d189210932) (w 0x13c069803302d1 0x12343258604924b 0x249e0c682f503b6 0x24a6305865f0919)) (q (w 0x24a2495c05302d1 0x243430e492d831a 0x2452486c1a7034a 0x12e42b8492f8b2e) (w 0x180a498c4f9083a 0x24ce0ed85bb8b76 0x13ca49ac017085d 0xa2424c8563114e)))) (q (q (q (w 0x1aec2d182b704f2 0x24de305863a914f 0x9ec1174939868a 0x14040c4815f1266) (w 0x24e41788429085e 0x14040af822e9277 0x24ea49ec429085e 0x229c49dc90d124e)) (q (w 0x246249fc3350396 0x9c4478893f1276 0x12360c6848c9277 0x24fe15f85c10c45) (w 0x44c3c54941802e 0x2bc4948941085e 0x814111478b8106 0x1e2e1e9878a9287))) (q (q (w 0x8ca4a2c2a3116d 0x3524a3c0d302c6 0x14c2178949802e 0x2ac05785b50226) (w 0x12344708501128e 0xd1431e861f0c96 0x16d432883e28c97 0x9c448c88a69297)) (q (w 0xf4c188893a914f 0x34c3c586b09233 0x1540e9833f01aa 0x74e18888f11232) (w 0x1e2e36089230d75 0x246613883cf11e2 0x23da325c3110c95 0x1b2c36882790b46)))))))) (q (q (q (q (q (q (q (w 0x192c17882f5127a 0x1b42325c3cf1232 0x192c03988891246 0xf3c208827103a6) (w 0x177c1724073881a 0x17ea0e9c9250172 0x1ca125c24b0bf2 0x15ca039c0fb09ba)) (q (w 0x22722fcc5470972 0x165c14882b304de 0x31c05f800c8c97 0x1ce03986ce9233) (w 0x248e0d381a50469 0x1044188825f0bb9 0x1dec0c5861d07a6 0x24ee29f8559090e))) (q (q (w 0x24f625c841d0a09 0x1226244818b0abd 0x253624488cf1265 0xd1431e82030a09) (w 0x34c0b48083084e 0x231a101c21101aa 0x18f42e685b500be 0x1736029804f068a)) (q (w 0x2bc2db863f0689 0x5a410180ab0226 0xea42ac85cd01a6 0xc444038541074a) (w 0x1736080892e8407 0x1562101c2030821 0x121e24382f10f92 0x25340bd81a50405)))) (q (q (q (w 0x3ec20884870912 0x20b641683448407 0x17f4213c4270a09 0x26c2db80af124a) (w 0xf8c2a083a50ab2 0x17fc0be85fb0c9e 0x34c0418211119e 0x80c02a81cd01aa)) (q (w 0x3ec20883111276 0x1f5c039848909ba 0x5f601a844a80e7 0x7fc2da80af128d) (w 0x7360ed89330c0a 0x8a2101c41d0855 0xc6c22344898f96 0x14c4a445fd862a))) (q (q (w 0x34c04185c08c9f 0x231e0b2811301aa 0x5f2497c2711285 0x249c215417d8066) (w 0x251c49181650a02 0xbc415f492381a6 0x252617a848c9277 0x198c311893b085e)) (q (w 0x1c024a6c5b70b82 0x12fc27a494f8802 0x24d6089893489eb 0x199c2d888c71255) (w 0x9c43e0492b8cbe 0x354049848892a3 0x254444287008913 0xc1c1fe82ec910b))))) (q (q (q (q (w 0x1c9439d878b0756 0xc1e35f86c104e2 0x1aea1d5c2910565 0x18324a9c6bf0b46) (w 0x68c0ed8605076e 0x4240c481650912 0x5e417e892892ab 0x10ba33cc6790856)) (q (w 0x16da494c2f705fa 0x15ca4abc633012a 0x12e40bc895984fe 0x1824338861d03b6) (w 0xb9431784f90c2a 0x24b4101842b0c1e 0xe7c20489551252 0x38403d460987b2))) (q (q (w 0x44c2ed803100f7 0x24a40e940318106 0x34c06a80830062 0xe7c1ec860900aa) (w 0xd62018c409080e 0x24f2043c3a1010e 0x15d42b8824b0626 0x151c0418649010e)) (q (w 0x24cc06980d50c06 0x8440c4816503b6 0x187c49d4087923e 0xc4c25c866b01c3) (w 0x10bc27c864f0ae2 0x249c04382030856 0x1222043c40f123e 0x34c054852d10fa)))) (q (q (q (w 0x13e433c41d380aa 0x90c13c87630aea 0x74c0848169025e 0x15419c80d30152) (w 0x247c07d840f010e 0x254c29682050062 0x16d2125c4dd00e6 0x34c30280af0156)) (q (w 0x6240b2811303b6 0x193c46d89468313 0x24b4215842f0a02 0x1ea0edc9251252) (w 0x2ac2da85d300ce 0x62406980d5015e 0xf640ed81650226 0x1ee2048407073e))) (q (q (w 0x15c433683130971 0x2ac27c864f0b6e 0x80c215842f124a 0x243449381891246) (w 0x252449888e08313 0x231c49586230ce6 0x1d8a203c2f302be 0x101c0b481db045a)) (q (w 0x34c05780ab03b7 0x103c0c480550672 0x92c486807b01f6 0x1ea125c07309ba) (w 0x21a018c031121a 0x159203dc40f0312 0x9c4043c2270a26 0x24c0e986bf0313)))))) (q (q (q (q (q (w 0x25320e9c05501aa 0x175405c4407926a 0x249420389490cbe 0x20c1d681d30212) (w 0x74e02a80d301aa 0x20c0e980af03b5 0x15419c80d301aa 0xc448f840f00f6)) (q (w 0x3ec125807309ba 0x1ee2a385748063 0x74e2c785a30df9 0x74c37d85970e01) (w 0x74c442830683a7 0x12fc2c141db8f62 0x1c0437b894f0497 0x129c46b43398df6))) (q (q (w 0x253c14b83390b06 0x35404981890e02 0xeb4084816503b6 0x24bc367416583a6) (w 0xc1c067809303b7 0xa1411e440783a6 0xc1c05482050a5a 0x10b2203c40703a6)) (q (w 0x33c28082011282 0x10264948925128e 0x198c2468941085d 0x2ac49489250b6e) (w 0x35404d80d50812 0xa0c0bc81cc8913 0x10ac280822f034e 0x144958615091a)))) (q (q (q (w 0x1224029805502c6 0x249449484090156 0xc407d8165080e 0xdca002c4dd00e6) (w 0x11ec2b0403186b6 0x103c189857082c7 0x1f242ad416587b2 0x1cc1dc800482f3)) (q (w 0x1ce24c812c800b 0x1b1a0e6c04f0fb9 0x14c0b64005800a 0x58411941138226) (w 0x101e29682408507 0x76c35844098d62 0x76e20480a90fbe 0x76c14687cb1095))) (q (q (w 0xa4c0ed44098772 0x159424c854d030a 0x254c35f82710ad2 0x13741dc84090d76) (w 0x5920edc3ad000a 0x1b442d1863311be 0x1b3c13887250d96 0x122613886ce8813)) (q (w 0xedc46e85b70811 0x73408983b90762 0xeb400284dd03b6 0x2a41c441db81f6) (w 0x16d405586b08813 0x180e084842e891b 0x246c0b5826711e5 0x16dc31f834500aa))))) (q (q (q (q (w 0x103418881cd11ba 0x1e2304c8cf0822 0x253c397406780ce 0xbc441640798e02) (w 0x15041f1460f9276 0x245a1f1c77b0aba 0x183230ac1670262 0xc44304828111ea)) (q (w 0x182a140c40d0822 0xa040da84b711ea 0x17dc30a81611106 0xb3c1f188cf04ce) (w 0x1894323864900c6 0x18f431d86110ba2 0x44c0278055068a 0x1044243840d0622))) (q (q (w 0xd14098806680c7 0x174c2eb863d0172 0x20c48d80df0b6a 0x34c06a816b0066) (w 0x1034188811300c6 0xce2031c411090e 0x9e420e86d111ee 0x21418382310a0a)) (q (w 0xe941d380cf03a6 0x16d4306848d07a6 0xc441a2863d079e 0x2ac461894a80cf) (w 0x584119822f0196 0xbd4214842f0a02 0x183c027806705c2 0x19e089831100aa)))) (q (q (q (w 0x19fc3c581f3114d 0xcd403386bf0d76 0x12244258055079e 0x2162a3857280cf) (w 0x74c36888ff00f1 0x19cc2fc85fa8197 0x35404187e30b6e 0x4dc09880cb01a6)) (q (w 0x143428986b111b2 0xcc089884b044e 0x354049816b01a6 0x12240b6810d0212) (w 0x18c18883cf00ce 0x1426e8411081a 0x126439d400583b6 0x12033c27500c7))) (q (q (w 0x1994245400581f6 0x1436340838c5e 0x130c0a98454800b 0x192c0f6889c8197) (w 0x37e2cb85270522 0x1b0a0edc40305d9 0x143c2c34005800a 0xc1e1ad83908503)) (q (w 0xce62cb87051139 0x7b40f18705110d 0x14441b643458b2e 0x122617a855887c7) (w 0x12360f98101056d 0x158a1e6c2eb0799 0x12642b144b78a9a 0x103226ec1850f22))))))) (q (q (q (q (q (q (w 0xee420645d3875a 0xf641e9862e8baf 0xf641e986328bf3 0xd6c1ca836e8c13) (w 0x183e06287328c17 0x138a308c5890e75 0x7143e54615897a 0x40442a8853102a)) (q (w 0x18ee19f84108c3f 0x7b60f681e30309 0x892033c0670e09 0xb1c1c8463f8a26) (w 0x187c34046478152 0x193e17884288c97 0x1352331c8a90445 0x23dc3c48665838a))) (q (q (w 0x20ac0af84e28cdb 0xd8c006415f8856 0x125c1e5871a8ce3 0x1bee035807e8cf3) (w 0x37a14fc29f10b1 0x1cc11040df8fb6 0x141c28685630cc6 0x1074254815e80e7)) (q (w 0x1cbe18282c482bf 0xb3a2fec5fd081d 0x4f41194037806e 0x17fc2fd85bd117e) (w 0xc4c18784468f17 0x7dc28245fd8bfa 0x1f6e1fb83868f63 0x11523eec191022d)))) (q (q (q (w 0x146c2b584530f6e 0x1f8e19582dc8f6f 0xf14415c3bf05d9 0x122a425c36d105b) (w 0x3ec2eb48538cbe 0x21f621a837290b3 0x1fc040801b00c1 0x1862c887648037)) (q (w 0x15822c8c47d09c5 0x7b440548838922 0x221642b826b1122 0x5e243bc52b10ed) (w 0xf4432488788fa 0x1d962c9876490cb 0x224415984e91241 0x1f8244ec7e1098e))) (q (q (w 0x168c44248a78b1e 0x22a62cf8536910b 0xb72461c3410821 0x231e1c6838b0652) (w 0x227c46cc7050569 0x1ce03988b291b7 0x4b611287cf0259 0x177246ec49d0acd)) (q (w 0x15d418b84b10a8e 0x10e246fc37d0aee 0x21ca470c495024e 0x119429a48f388fa) (w 0x1db422a48f78a3a 0x108421c48ff88a6 0x246e2358534922f 0x247e2308421086d))))) (q (q (q (q (w 0x2ec491c0c10019 0x249e0ab881e924b 0x814290888d0b09 0x22362cd891a8b0b) (w 0x2182033c0671139 0x224e0a984cd1126 0x138a0acc04302b1 0x118429a492b8396)) (q (w 0x167c45a492d8a3a 0x24d625785709263 0xc7a49ec1970565 0x1c8444643198632) (w 0x107445d431f8922 0x40445e82b08e43 0x25261cc8060928f 0x8fa407c107101d))) (q (q (w 0xf44206494b8182 0x108428c494d875e 0x256e1ca838a92ab 0x961b6802506dd) (w 0x1ffa4aec0fb0821 0x167c39c495f81f6 0x258e263858292c3 0x25962c181c701e5)) (q (w 0x259e29184bf0af9 0x160a124c2490fdd 0x1fbe26283f187e2 0x160a4b4c5290719) (w 0x100c2c1496b87ea 0x158a4b7c4c512db 0x25c624e854904e6 0xe324b9c1f9071d)))) (q (q (q (w 0x256a194c38b0652 0xc0c1b8495b8a3e 0xff44ad437186de 0xe1c022838a92eb) (w 0x147c1ad839512ef 0x25ee061839092f3 0xb124bec49f0255 0x160224bc491092e)) (q (w 0x8c2332c57d0cca 0x3fc3d9497f8166 0xb5616a83909303 0x1032274c4e9056d) (w 0x25da4c1c3ad01ee 0x15a24c2c5070a22 0x7e43fb486d90da 0x261e1fa84168fef))) (q (q (w 0x1ce225bc491096d 0x9641c749898b4a 0x262e4bb800c871f 0x12924c6c5110ac1) (w 0xd844bb498f833e 0x264e23485389323 0xe2a4cac2dd070d 0x166c29a499786c2)) (q (w 0x266e1e3836c9333 0x26761e3858d0e35 0x1cea4cfc14f047d 0x2a444b493d927a) (w 0x268e38b82329343 0xe241c582d90ce1 0x6f426b46718a52 0x48c1038220837b)))))) (q (q (q (q (q (w 0x1cf60ee873c934b 0x114a4d3c52b0475 0x14ac2e149a98a46 0x12fc291845a8b87) (w 0x9ec13e85dc9357 0x26be013812a935b 0x143c21c84370332 0x6bc09f41998ac2)) (q (w 0x19d209fc4470896 0x28c048444b8842 0x93c0c2409186be 0x93e2b28561033e) (w 0x1f6e29283610fb5 0x112a24fc49f0879 0xcc426a444b88c6 0xc3c16841c7838e))) (q (q (w 0x1d4e05287529363 0x1cca4a5c5271295 0x252e102894b0086 0x1d4a14fc52b053d) (w 0x54c41d4753840a 0x1cde39b837e9077 0x8924d9c05501a9 0x128c2b149b58a2e)) (q (w 0x148c3f049b78792 0x72c15949b9897e 0x129c1e785829377 0x161c2888390937b) (w 0x27062c988b4937f 0x270e29f83d70ae1 0x16024e2c5930a69 0x14943bc49c78a46)))) (q (q (q (w 0x9a44d249c98802 0x269607c80d484d3 0x227c3e587051081 0xcac16d484191b6) (w 0x2cc4d148db88aa 0x2736105823a9397 0x1d824e7c5210a71 0xc8c20d476184b2)) (q (w 0xc3c27d878093a3 0x14ac41d49d382ca 0x149c14888a69077 0xf261e4886c93ab) (w 0x21b61ad8393111d 0x25c24adc35b12b5 0x162c4dc49718b1e 0x26e628d89c48b17))) (q (q (w 0x23fa2e6c1f30b99 0xd6c4ba48ff8a3a 0xc7e2cd831e92eb 0x19b2329c3c30ca5) (w 0x165c420466d8a4a 0x224e29588929083 0xf32407c5a5101d 0x165c03343cd85ce)) (q (w 0x22762c7889c80cf 0x115e22b850908b5 0x121a22dc2a11125 0x44439f448785e6) (w 0x271608e89509127 0x24223d0c41d0f41 0x144443e49098136 0x21f62b28569010e))))) (q (q (q (q (w 0x18863198621057d 0x8ca4ebc1150431 0x11c44cc49d9826e 0x276e18285689333) (w 0xe024eec1371345 0x22924efc357015a 0x149c4a249e188e2 0x914123822e928b)) (q (w 0x69c3e28448848f 0x2cc06841a98352 0x15242c789c68f8b 0x126413a8568938f) (w 0x183432883e093c7 0x2d4100823287c3 0x11f43ce884893cb 0x279e1a086ca8f3b))) (q (q (w 0x102a4e8c9d10829 0x13924f4c3a1074a 0x24d24f5c1a5035e 0xe4c4cd493589f6) (w 0x20a614b882893db 0x1384272818d11c5 0x18d61d2863493df 0x10e02180470711)) (q (w 0x27c601d803f0711 0x10ac17c84810bb9 0xf6c2b849f3885a 0x1c542b949f58a8a) (w 0x27de31682d08e2b 0x10322c6c58d1289 0x273a4fcc40f05e6 0x166c4f049fb88de)))) (q (q (q (w 0x16f42fa814293fb 0x2806387823e93ff 0x171602b85b10b89 0x280e08c85bd0bd1) (w 0x229429a851b0d81 0x8cc2808448940b 0x4ec13e8786940f 0x14b405f838a9413)) (q (w 0xc0c4ed436386c6 0x276e08882188607 0x5c2505c743114d 0x1582506c173003e) (w 0x545014a0f8a26 0xada501c215042e 0x1aba508c19f032e 0x157427e853f042e))) (q (q (w 0x15c418884e09427 0xf443194a15895e 0xa6c2c34a1787aa 0x267e295899e9433) (w 0x25fa388c53f0e21 0xf5c381497f83f2 0x287601f82da9437 0x25ea50fc45f08a9)) (q (w 0x24dc1a1497b85b2 0x25e41ad8994926f 0x12142ee4a218a3e 0x2cc09b87aa9447) (w 0x1e4e09b8792944b 0x56611d81590479 0x8d2513c05502d5 0xb1c22b4a298ade))))))))) (q (q (q (q (q (q (q (q (w 0x28b61eb89ca9457 0x23224fbc5c113ed 0x26bc21b4a2f84b2 0xd5c28249af8872) (w 0x28ce161843c9463 0x229a51ac0b506fd 0x10407a48a78a46 0x207628e881c946f)) (q (w 0x23ee05988fb0fb1 0x924f6c35b13d9 0x20e251cc3c706b6 0x17ea41cc2cb016e) (w 0x28f608b8a3b8bce 0x3861a180e10c79 0x8d251fc50d0441 0x18043394a41826e))) (q (q (w 0x291625685dc9487 0x156a523c1110405 0x16f42fa4a498a7e 0x2936084821a9497) (w 0x1206240847f0bb9 0xae2020c04105b9 0x22fc2fd4a4f851e 0x294e011812a94a3)) (q (w 0x1f7621687dd0851 0x29561ec84b30ae1 0x16da0b5c1ab02d5 0x156252bc5fb026a) (w 0x231252cc541073e 0x296e206840f075e 0x170252ec2970565 0x1de252fc0ad0162)))) (q (q (q (w 0x298629680c507de 0x1fa20c5c18b0bb9 0x298e059802f005a 0x1382532c5f70bdd) (w 0xbce241855905e6 0x8d2532ca650285 0xd3c2794a67825e 0x25ae14b896a94d3)) (q (w 0x12a440d84f90891 0x18ee1da863a94d7 0x112209ec13d1071 0x34241cc1ab0366) (w 0x1392536c04f0162 0x1632537c31b0622 0xe8c282458d87ea 0x29c618b88428747))) (q (q (w 0x5a40b681a50289 0x9c42d288b8834b 0x271e14b89c694e7 0x9fa2a1c5430ab5) (w 0x169415d4a758366 0x21fc3b44a7784e2 0x55c22c487f94d6 0xa1c146818494f3)) (q (w 0x180a53ec23d14f7 0x21e2b4808708f6 0x180e007801502d9 0x29fe187831709c1) (w 0x1172540c54505c9 0x42c3864a838986 0x127421e4a8583f2 0x2a160888a84950f))))) (q (q (q (q (w 0x15d2024c0690091 0x26a2544c547048a 0x2a2e22f84bf0842 0x1f82546c5270485) (w 0x1562547c5270522 0x29344504a9189fa 0x2286248874104b2 0x293629382911221)) (q (w 0x2a4e08582610435 0x148c21084bf143d 0x149c1488580943f 0x1abc4a286a2952b) (w 0x10da54bc6af0b1e 0x2d44764a9988be 0x23b609b82d0816b 0x1aa254cc4211531))) (q (q (w 0x562354c6af138e 0x814293829110a2 0x2a6e0e582b0938f 0x157a060c0c10471) (w 0x1ab2419c8ab1066 0x7c452746ad952e 0x20ce23e8832949f 0xaec54bc26f0e09)) (q (w 0x1f2c46c4a9d8572 0x236654e81dd03ce 0x11b408f84950871 0x9a42a689b6823f) (w 0x7740ca873d0eaa 0x6561388a770362 0xaec15a82870e79 0x224439e880a8363)))) (q (q (q (w 0x258a0d8c1b104d6 0x5f409f4287854a 0x160c0e380f2827f 0x228c0c28523053a) (w 0xa76152896482fb 0x5f224ac4a70b05 0x11f4217417d853a 0x1cce0548732853b)) (q (w 0x163634f858d0d21 0x202e34f8a4d0d21 0x1ad2451c08b0019 0x16940ca4963820a) (w 0x169408281b0832b 0x26de0f3828892cb 0x9cc135873d1115 0x2a76258857294ef))) (q (q (w 0x293a54fc4b109c5 0x46410c4a4f8b5a 0x2a8e2f886329543 0x1162552c0bb0019) (w 0x115246dc46911b6 0x28740b94aa7906a 0x20d4195818503d2 0x11a43878675038a)) (q (w 0x8fc10585150472 0x11a43da41e98a42 0x130e2618454943b 0x13ca554c0b3019d) (w 0xf3c14344c98992 0x11c42d3853a850f 0x20163e488049557 0x2ab621c83050949)))))) (q (q (q (q (q (w 0x2a7a557c5b7142d 0x14744c94ab18c3a 0xf5416483829327 0x258428385349567) (w 0x4ec22449618b3e 0x120c5114ab5895a 0x139c18984e29447 0x115e2538456956f)) (q (w 0x1c3a46dc14f11b5 0x53c4cf82390af2 0x14e255cc4690e1f 0x6ac4724abb88de) (w 0x230a55fc233157b 0xaa44e648c381fe 0x148446d42a98e7a 0x9e407b82b491b7))) (q (q (w 0x115e1638456939b 0x204a51dca3b0231 0x76a560c0b10596 0xa2415a41db87f6) (w 0xaec4db82b49587 0x2a124dbc10514ee 0x6e43aa4a77821e 0xdfc054887e8373)) (q (w 0x2b164b88704950b 0x13ac1a24ac78b02 0x15fc19788b689d7 0x3fc3dd432f8a92) (w 0x153447c87548f77 0xadc45e81e103d6 0x22de07f89b283d7 0x1efc15c826b1179)))) (q (q (q (w 0x1ca3dfc28f0202 0x562039c59f04e2 0x8e247cc23b0b72 0x2a4c33049b38386) (w 0x86c3b086588cc3 0x2b0e0828ac28ec3 0x158c15984990511 0x1cf639e81729593)) (q (w 0x1162453c4cd114d 0x29ec4d34aa7954e 0x2b2e102814f138a 0x22441398705114d) (w 0x27164e28a7a914f 0x1982566c0b312c5 0x12dc0f64acf8346 0x2b460f28818896f))) (q (q (w 0x115a500c52b1401 0x117c48b4457825e 0x2b4e26a87e0922f 0x251256ac3cf1289) (w 0x29dc10a494583b6 0x2b6602780d295af 0x2912569c32f15a5 0xe4c51c4a458956)) (q (w 0x2b6e17b89409473 0x32a414c5991051 0x149c50c40cb8a56 0x28861ca8a209433) (w 0xb120d4c13b0351 0xc1429d8431004a 0x15841cc850b06da 0x16744088507078e))))) (q (q (q (q (w 0x26de2d289b695bb 0x90a56fc32108a5 0x27da570c5070a26 0x1cea571c4af0952) (w 0x290c25e4905920a 0x9b6136882e897b 0x20be2db8a170819 0x108423084cb0f6d)) (q (w 0x1cb628d872c8f6f 0x1e463c888fd0309 0x1d8247ec50f0ac9 0x7f410c47618222) (w 0x2b9605680ce9487 0xdf2573c0b1019d 0x18ac31789b10742 0x26c623d86588c5f))) (q (q (w 0x5122cec59d1011 0xf2c1764145805a 0x167c3da48098786 0x2ba6148832e8f6b) (w 0x1aa61e783d70d51 0x2bae1e78a4d0fcd 0x1c92576c59f0a69 0x8c1ba4aef914e)) (q (w 0xadc0f087548047 0xf5c52686d086eb 0x1b42578c40d079e 0x20644484af395de) (w 0xa3c0f9810106ea 0x103c19a86cb0d02 0x3540258af307ae 0x17044624819916e)))) (q (q (q (w 0xdf457bc35515eb 0x2be6207833713ee 0xcdc4fb8af70f01 0x2bcc3c0c3d7081e) (w 0x3540678053015a 0xeb4220881914da 0x224240cc69315e2 0x2154567c259159e)) (q (w 0x1a8c45b8a6d0cfe 0x206607d88190d22 0x2bc635586590ddd 0xf5c0e9833d105d) (w 0x2be2417c40d0822 0x103a579c5b7142e 0xf5c1728af793a6 0x74c1d883b70b82))) (q (q (w 0x2be41db8af295f3 0x33c02980ad105e 0x11042ab8a6d01aa 0x1f4c53a8570905f) (w 0x86c10c8a8909fa 0x1e0431780110c2e 0x27e4207802b066e 0x2b9406a80cf081a)) (q (w 0x1a3c575869d0d42 0xddc2d1858f105e 0x1b0230bc8190882 0x2b44a9858f0f02) (w 0x29b406a80cf00a6 0x11042ab86170d22 0x7dc12146179032 0x185e07d86168c5f))))))) (q (q (q (q (q (q (w 0x85c53d81530c5d 0x14ac12c82731122 0x1e060a981848c5f 0x27da0d2c10f0349) (w 0x7f438b8381062a 0x1b407947d38a06 0x126c160843c9033 0x1d540a98ae0905f)) (q (w 0x1b124a9c2b70aca 0x18bc4a949f78c2e 0x16941e380a9051e 0x16941e383748c5f) (w 0x1b1c24e8a7a92a7 0x96442f882512a6 0x1f4c10c82170222 0x110431780d100a6))) (q (q (w 0x1a4c3528a6d0b4a 0xaea317c9f7020a 0x33a0dcc2b50372 0x2b3c0dc80f7159a) (w 0x1ad453683c70b4a 0x185c31786910d46 0x53c55c81e88c2f 0x236c022867483d3)) (q (w 0x167c50e462f88d2 0x96c13085fe8fa7 0x86c12c85b291b7 0x6c4154816f0212) (w 0x33c06880f70096 0x1a940a7852b1342 0xf2c0ed45b38c2e 0xa142918aef1222)))) (q (q (q (w 0x16cc35846178d82 0x26860fd82168b67 0x1c542538a2b11f5 0x1c560598a670166) (w 0x298c0c7824514c9 0x8cc3e287770356 0x2cc0fc873f12fe 0x268c22b873693ef)) (q (w 0xa0c4fb44578f52 0x1a9405981f90e7e 0xa0e2d984410f8a 0x11061eb80b308ad) (w 0xbb222bc1110cd1 0x11411c45b38582 0x28ae17a84e28cd3 0x2b62141c09d0505))) (q (q (w 0xd5449c4a678162 0x1eec1bf8737062e 0x1a9253ac3d70706 0x7b44454a898506) (w 0x229256cc27304d6 0xdfa0f4c46903d2 0x28d2570c3db06aa 0x36c3be4a3586ae)) (q (w 0x9f4098878695d7 0x1a6034807c95e7 0x1a4456785a50371 0x2de05b890e80fb) (w 0x1974348c0930579 0x2842de465d8ec2 0x124448b490f8132 0xb16162899a922f))))) (q (q (q (q (w 0x1df246dc90f11b5 0x149c574490f83f2 0x2be605089d695d3 0x2bee1e1835d06d9) (w 0x1d7257ec09d1551 0x6c45268ad301da 0x2bc2569c2970a4e 0xf2c38d847b0936)) (q (w 0x1aec56989450d3a 0x3ec04e821115fa 0x2bfe059895e95e3 0xfec39287430b05) (w 0x25bc33c82ed1012 0x145c11d4679852e 0x1ef43ae450b8a16 0x27407d8afd0d82))) (q (q (w 0x1d0e13988910512 0x3ec57e82850565 0x19823dec1f10e86 0x274067809d0162) (w 0xa14246868c9603 0x3ec04e8afd116e 0x2c1607d8aa89607 0x22440d180fb1601)) (q (w 0x1a4432d4b0784b2 0x1e442838a828cb7 0x9c439c89e311fa 0x9c421288b28d23) (w 0x4dc0598a069507 0x25c40c282690d3a 0x134437a8a830dde 0x1aec2c18523094e)))) (q (q (q (w 0xbb44a28403065e 0x1aac39583c30796 0x1eea134c2970cf2 0x9a436849458166) (w 0x2a0e1cd836e92e3 0x282e13987051415 0x282c38284990c21 0xd0434344998a36)) (q (w 0x2c2624d82ec8d0f 0x352585c72f06d9 0x1ac43df8b0d904a 0x2bfc349809d01f6) (w 0xc7c1b38436961f 0x10cc03943678922 0x158a039c2710a6e 0x144c56448af915e))) (q (q (w 0x22e40f683690446 0x9b6138807304da 0x11ac446850906cd 0x22ba136c07304da) (w 0xda411182290a26 0x1cc13888b90796 0x274536866080e7 0x96444883678346)) (q (w 0x2b6408281b88cc3 0xdcc04988a0911b 0x10f452983729143 0x22440f684c8915f) (w 0xf9c4b344c984d6 0x9c415e808694a7 0x25ba043c7390a22 0xa541f842bd852e)))))) (q (q (q (q (q (w 0xf1c01282c492df 0x2b26253896c858b 0x2744b18a6d00f9 0x9644b985570b1a) (w 0x1a9452683c70e52 0x1cac4ce8b0907ce 0xd9c355407d878e 0x15944c482591122)) (q (w 0xd9e34e83c70a96 0x9c42878511115d 0x126c42f856104e6 0xf1c1b382ed0b66) (w 0x1636268896e86cf 0x1ca61e387291122 0x3cc078808d01b1 0xfcc1448071011b))) (q (q (w 0x9cc1358891020a 0x127456140d985d6 0xb5c22e40f190be 0x3c216bc4cf02aa) (w 0x2644a040d981b2 0x10742148777027a 0x4f604580a681e3 0xb12457c09d0ec1)) (q (w 0x14444cd42c58a22 0x1676283859c92c7 0x22662a5889915f5 0x217c2b2843112c5) (w 0x26344cd4431878e 0x258e1e385b31612 0xf1c2b284310b39 0x282c1d544318732)))) (q (q (q (w 0x1e421d5c52703e2 0x9ec2ff459d93c6 0x263613c89bc92df 0x8444cdca890d91) (w 0x26f65838b02933b 0x103c2fe88b71271 0xf5c07d809d11ea 0xbe420e84d9137a)) (q (w 0x1a4c3d081110406 0x1e86544869a85f3 0x19e436282f91339 0x267654486ec85f3) (w 0x25c217cc2f90d8d 0x260c3ab497189b2 0x5fc0f2801a9307 0x14440528b0a83cb))) (q (q (w 0x9c439c80870ad2 0x1a941cd80fb0ba6 0x25c41eb852f06ee 0x3dc3ab408785f2) (w 0x21c36242f9881a 0xe6e1db8410810f 0x1b1a2e9c09b14bd 0x1442e04087810e)) (q (w 0x2b9457382e51272 0x27e447a809d01aa 0x22da028c3d7081e 0x9c445c45d38ba6) (w 0x26f633c89bc8eaf 0x26f64de86790d5d 0x25c64de821112e1 0x2dc51a827b15ad))))) (q (q (q (q (w 0x3dc04649bd83f2 0xcd41938323081e 0x124445085b30992 0x1d042a5854d0a22) (w 0x220c29e857504f2 0x1a92191c97107ae 0xc8c3a0832784e2 0x2dc03d8a768647)) (q (w 0x7e451a89bd042a 0x3dc438889080f7 0x129c25b84f28993 0x1324431853d0ae2) (w 0x6a264c3d70922 0x13220cec07f033a 0xeb4206840b066a 0xc8e4b883d70646))) (q (q (w 0x143c1398271135d 0x132624888830e82 0x1b1404383230d25 0x24ec1d8879a810f) (w 0x202c1e7840d081e 0x3c42fe8429022a 0x2bbc34d841d0406 0x155c34c86a10d1e)) (q (w 0x128c177847b04b2 0x115c36340f1833e 0xc8e23d82ef84b2 0x1bea078c0f10d4a) (w 0x3f433d8457917a 0x1a3e07b826b1122 0x224407e84570cf9 0x1a3c191845784d6)))) (q (q (q (w 0xc2c18080f101ee 0x1fa078c19f0946 0xc8e45e806b0202 0x1ecc13588910cf6) (w 0x59a37dc3d70d3a 0x19f20a2c16d028a 0x1ecc13588910646 0x11ec37d82ef0d56)) (q (w 0x67c251830b0602 0x115a078c0f107ae 0x3c407b868f0cc2 0x67c25183010616) (w 0x1a8432e86ae81e3 0x55416d43018de6 0x55623c845508a6 0x1a7440d88910d36))) (q (q (w 0x136c377430b86ee 0x103c12c82ef0cba 0xc2c177c6a507ae 0xc041eb8571094e) (w 0x143c288853d04b2 0x3c438d85610a0e 0x214444843238a5e 0x1ec32e86b708af)) (q (w 0x554448407b84b2 0xc8c07b807b0e26 0xf5c2b884a70616 0x143c288853d0602) (w 0x1c6c2b08a0f0a0e 0x964297837701e2 0x114a078c08704e2 0x1bc00d832108f2)))))))) (q (q (q (q (q (q (q (w 0x206c3d04155917a 0x1c4a185c3d70d3a 0xbbc18543239512 0x144418083d70ae2) (w 0x19dc29e854904b2 0x55433e42ef85ce 0x1c4c139889101fa 0xc2c17780f700f6)) (q (w 0xc041eb8571094e 0x143c28382590a5e 0x153429e85130a22 0x9c417386770a92) (w 0x25b203dc08701e2 0x6a078c29509a2 0x19ec00dc8bd00de 0x102c07b80fd066a))) (q (q (w 0x224407887e7081a 0xddc404826b04e6 0x160a037c3cb075a 0x9cc448870509a2) (w 0x7ec0d189f281e3 0x4443be88910a02 0x3c437986af0dfa 0xf541e8825905da)) (q (w 0x1aba0aac3cf07ae 0x32438b42ef960e 0xc06088877d0436 0x9cc135801b1121) (w 0x1aac1a0867d0037 0x6c343430b866a 0xbb418583010dde 0x103420580f7066a)))) (q (q (q (w 0x1bc138825902aa 0x1ec1d683c30796 0x3dc48a401b810e 0x1ee32d876080df) (w 0x144403d88b90d5d 0x15a42b286f308f6 0xa5c50841558e4a 0x3dc39d84a30603)) (q (w 0x128c0cb8a5c8617 0x215434644d18e76 0x134626886fd0682 0xa140fc8aeb1125) (w 0x1abc07e868d03d6 0x104407b830b0de6 0x5541e583ad09a2 0x2cc35840fd8d26))) (q (q (w 0x89c04980cf0617 0x66c52689110a1a 0xa5c1e5873b0946 0x3dc18044d1879e) (w 0xf2c39d84a309a2 0x1a4c0aa80fd1306 0x2c1404d85b68603 0xa1450b80b5039a)) (q (w 0x4040f5833d04f2 0x230c07d868d0822 0x260c1d683010dfa 0x2d6349815501fa) (w 0xf5c377881b1339 0xc8a07ec5650a7a 0x15a423d80fd00f6 0x14f41eb85710a22))))) (q (q (q (q (w 0x2cc33f407b8aca 0x1ea07ec0cf116e 0x6c05a86931172 0x237c355407b810e) (w 0x10ac214811105e2 0xcf446f41558e0e 0x128c0c381550dde 0x14f427c856308f6)) (q (w 0xf5c2ba87630e0e 0xf5c206840b139a 0x1ec1d683cb05f2 0x6c05a83d70d26) (w 0x2bc4355401b810e 0x21c37e8271114e 0x2dc05085c080f7 0x1ac451a81f90eee))) (q (q (w 0x138c2538a8f118a 0x1c6c23d840f04b2 0x2c0205ac40d0762 0x2d605a81cf04b2) (w 0x1a920aac1010339 0x2d63688271016a 0x61e27084a71205 0x2dc050809915e9)) (q (w 0x55204cc1f90eee 0x160c0e380a1917a 0xa1430b867f04d6 0x61c19a83410132) (w 0x152454a83d104b2 0xdec5034099879e 0x4dc2c184a7107a 0x26435486ad158a)))) (q (q (q (w 0x126c13883cf0aae 0xbba04cc71b08f6 0x1ec05a809904e2 0x266043801b0d26) (w 0x10341e780f105d9 0x9ac03680a0816b 0xd0405a82ed0d1a 0xf0c1e58411066a)) (q (w 0x3ec03d8099075a 0x129c49582b680f7 0xf3c33d85830202 0x266208840d0682) (w 0x1bc0e58ac909c5 0x11ec1d688090132 0x1a84562873b0e4a 0x2bf435d406f8d3a))) (q (q (w 0x129c4dd84e28133 0xf3c050c2970b06 0xf3c54a8099081a 0x276204cc549081a) (w 0x5f40fc86f50152 0xcbc35d85230806 0x3dc1768ac515d2 0x11ec0ed80a0816b)) (q (w 0x2d4050c73b0936 0x11ec043806f0132 0x6c39d849b093a 0x15242b283c3075a) (w 0x1ec050826900f6 0x4041ba401b8036 0x6e00d86d080df 0x96444881a31601)))))) (q (q (q (q (q (w 0x206c126827e80f7 0x1ec35240998ed2 0x58a03dc2710d26 0x3ec03d40a18a7a) (w 0x206c27d8a8480f7 0x2de4f3868a816b 0x1a22078c0870d95 0xa7c07e406f80de)) (q (w 0x24c15988bd0eaa 0x15d413c806f1506 0x144c29e854d1036 0x1ecc1d685650a22) (w 0xddc34980f1081a 0x1ec00d83d70a5e 0x1be0ab89a68037 0x29aa03dc3e30ac9))) (q (q (w 0x3ec00d40f1826e 0x3f609b8a068037 0x220200dc01b0d89 0x272a050c81b0142) (w 0x12a407e41559452 0x5f619e839a82c7 0xb9453a85d31271 0x23d44fc840f13a6)) (q (w 0x61e0e983d701f6 0x234a0e3c05314bd 0x14c3f241db80a6 0x34c04a88e683d7) (w 0xb940ed8a5f019e 0x74c07d817d04d3 0xf5c1ea83d10aae 0x12ac164872284d7)))) (q (q (q (w 0x79603581e485df 0x29ac3b481ab0131 0x15c40d984b88133 0xec419b826885f3) (w 0x155c206840f030e 0x1a4c202801b04d6 0xf5c0be81d2830f 0x6c2ab818713f2)) (q (w 0x19e200dc0fb080a 0xec446241878b46 0x27d2134c40f081a 0x19e4578426b8952) (w 0x2a242b5855703a6 0x27c04b85c08603 0xc3c1d889568647 0x103c20689f90706))) (q (q (w 0x285c19f839a861f 0x16d42e38057061e 0x298c00780950b6e 0x2cc0ae80cf01a6) (w 0x1ef2187c01b01f6 0x74e00d855703a6 0x2a3219fc18715a5 0xe6e09784430f62)) (q (w 0x34c1ab809f0b89 0xe0c165837f019e 0xe6c52284488597 0x13f428081fb04c2) (w 0x171400882190436 0xde404e83b101aa 0x2b405880a902ba 0x2a8c09f40ad8546))))) (q (q (q (q (w 0x2b41be84ff06aa 0xcdc1a086b10596 0x103c20689f90602 0x2b6187801b02ba) (w 0x1a8c058c58f067d 0x2a24187801b015a 0x14657b8050815b 0x1bf2151c0ad03a6)) (q (w 0x14605682a300a2 0x12a430989f50c19 0x1d0c15842a38132 0xa1434681ef0202) (w 0x14419b83410546 0xc3c00d840f13f2 0x6a028c6a5015a 0x2b618786b90162))) (q (q (w 0x1aea028c0511335 0x4fa058c58f15aa 0xdec52f80110caa 0x17c404e80cf01aa) (w 0xf441ea8a1705ca 0x61c058813f82fa 0x2c6187801b02ba 0x2c409f81d30df9)) (q (w 0x6c0ae85570d5a 0x1441eb83cf061e 0x2c405686f88163 0x146544805107ae) (w 0xc72056c2c70899 0x2c613889c50b46 0x1d4c497874f0e95 0x61e18786b0827f)))) (q (q (q (w 0x61c00d813f00a1 0xf1c446401b81f6 0x1b12028c5a3010e 0x22bc36340878036) (w 0x1a4c04383c70d4a 0x6c394807c827f 0x36606c836680fb 0x4cc2a381d511a1)) (q (w 0x29ac40d80a10132 0x11ec0cc885e8133 0xf3c20b833509c2 0x1a9451281050132) (w 0x1f436880d90952 0x11dc09f86c9078e 0x1a4c043852f00a2 0x1d5a03ec0870b4a))) (q (q (w 0x254a04cc087078e 0x15cc4448279020e 0x1a4c36884a91102 0x14f4395809901b2) (w 0x2624138885f08f6 0x144043807d078e 0x40c20b40518d92 0x21c2d2805080fb)) (q (w 0xe0a028c087136e 0x2cc47d88130ade 0x28654480508133 0x1444251830306e5) (w 0x6244c485690336 0x3661e385a504e2 0x284099c3c714e5 0x60c2ce413f810e))))))) (q (q (q (q (q (q (w 0x283401f805a830f 0x7c439e8691020e 0x278c0c387c3032a 0xf1c02884670b42) (w 0x61e09f80a1010e 0x36407b8acd0fbd 0x14400d8acb032a 0x61c09f80a1010e)) (q (w 0xbb416b87908037 0x29424d849d001a 0x15a4283854b0146 0x1694138898910fa) (w 0x14400d84210142 0x28ca00dc087078e 0x167c36640518252 0x28624c889c810f))) (q (q (w 0x6c0438b0f0d89 0x2b7436640d98d4a 0x36606c813f8036 0x1cc00d826d0d99) (w 0x21c00d86cd01b2 0x6c36640738036 0x151c13d8574810f 0x61e19584d481b3)) (q (w 0x6262348ab91409 0xe1a0ccc0a510f5 0x22520e9c35b0726 0x4c452b426d8982) (w 0xa8e1dc87748263 0x13041c2883105b5 0xb2e22a8459047e 0x227c42288751115)))) (q (q (q (w 0xbac329835285af 0x1054081841305d2 0x9cc2b441038782 0xf941c9810285d3) (w 0xf9c54a43018b4a 0x13c5678564861f 0x1ce4353809d01aa 0x152c1e0869501f2)) (q (w 0x1a0c2d281b10b4a 0x4fc0828301101e 0x16940d88072827f 0x27441cc86cc8603) (w 0x6c1e385611612 0xc062d2813f0602 0x1694289850708ad 0xc7421886cc863b))) (q (q (w 0x1cc18085a50036 0x1b9a180c5a50362 0xc04202801b15ba 0x8ec283885a8603) (w 0xacc25b81f50b72 0x9c42d2812714f6 0x4cc4078951040a 0x27b4397885e8267)) (q (w 0x14b405f8a7d04e6 0x2610680090b4a 0x1a5436a83c7115d 0xc042d280090d4e) (w 0x29c44740098266 0xc761ad83931472 0x1a9c34a88af0da9 0x169400483c7063a))))) (q (q (q (q (w 0x262a004c1330602 0x28e44b183eb06c6 0x1b0c296835b0726 0xc0400485a5027e) (w 0xc0c176400992ca 0xa9c3ae88908267 0xa9e19584f2827f 0xc06210878108b9)) (q (w 0xc7606a88250d25 0x40a19fc32105d9 0x99c472410387ca 0xf64257857686a7) (w 0x132c16989a886c7 0x34c00780ce86cf 0x2060838080801f 0x7d21b9c28f0e69))) (q (q (w 0x287a0c1c1810306 0xdb2023ca8b008e 0xde617685b3078a 0xdf6094886b0fd5) (w 0xe6e3008667091d 0x10ea1d8c33d1199 0x71450043c188c2 0xf8e0bf81530c36)) (q (w 0xae40f6c20b03d9 0x16a43a3415982b2 0x10c60828a4e8853 0x1a5222bc4710ebd) (w 0x169c4274477800a 0x80c0c681668947 0x1c9c1ef410d821a 0x12e618a85dc8957)))) (q (q (q (w 0x14941968331137d 0xb741c8433181e6 0x16042c18511098a 0x16ec0ec44c58a4a) (w 0x135613d808489a3 0xde2248037088d 0x111e2cc8105130d 0x90a016c02d01a1)) (q (w 0x135a26dc0c5051e 0x13ce22c84530386 0x14da27dc47d0cb1 0x2743f945378b56) (w 0x2ac42ee456184ca 0xeec1d9825f04ce 0x169e1f289768b3b 0x9522dcc20510f5))) (q (q (w 0x156a048c09106be 0x9563008a2304ce 0x21cc50a859d1091 0x2b922cec47d0a7e) (w 0xed420845bb812a 0x9b6169826c8b8f 0x174e04e82650435 0x8a30bcaff0d81)) (q (w 0x16a448d4023804e 0x124c21b40278a42 0x19561fc89968ca7 0xcfa32cc7a314f9) (w 0x105420c83bf078a 0x14a41698820867f 0x196e13c87188833 0x157a32ec0951281)))))) (q (q (q (q (q (w 0x8c22afc267090a 0xf944cb4661957e 0xf0621083c08cf3 0x1e921fcc3f90b65) (w 0x28c1b7467b8b52 0x165427a467d86be 0xd341a482ec89eb 0xd3608482028693)) (q (w 0xcba33fc3c505d9 0x151440d4687958a 0x189c314860d0c12 0xf8c41a8a008d13) (w 0x2f400643e3870a 0x137e26f86708d17 0xbb2053c007014d 0xf941a386718696))) (q (q (w 0x19fa1a3c4150836 0xd1c1df8347108e 0x1861cb8060868f 0x4c21cbc393068d) (w 0x7b4159413183fe 0x10560eb8a2683db 0x23aa20dc5a911ed 0x1a2401b467f8a42)) (q (w 0x1a3607d8800806f 0x224425b468f8772 0x14a413641e383c6 0x16cc2498a9884db) (w 0xdbc01288a2896f 0xde41df86790b4e 0xefe294835b0832 0x19e63ed899105b9)))) (q (q (q (w 0x1a46062852d0721 0x11e545804705b5 0x1a1a0f1c5a303c5 0x1ac0ce46878a4a) (w 0x2b1a0cec1e10202 0x1a1a34dc58f0a4a 0x8dc1c846878b1e 0x1f242ba42378a2e)) (q (w 0x9b622f826c8d43 0xce217cc2f90ae9 0x282c03146a38a4a 0x18e2d185250d46) (w 0x8fa351c2d912d1 0x1aa6296820d017e 0x1aae0f985ad14d1 0x1ab64bc88a312b5))) (q (q (w 0x1a8e1ad80c30d45 0x29a217c18f085d 0x4fc15940a78016 0xbac19680f4827f) (w 0x53c105820d05ba 0x225c147874f06e6 0x86010803081eb 0x92a106c54f0cc9)) (q (w 0x7143c4424b8b2e 0x93e2a48581049e 0x1cfa16ac0c305a9 0xb763f2809f0022) (w 0x90a332c09d0d4d 0x54c41d86a7838a 0x2fc16d46af8a56 0x94405189428d77))))) (q (q (q (q (w 0x1084295835f0a32 0x28c113435f840a 0x49c21c819f0dcf 0x8142108153030a) (w 0x22c11f46ef86be 0x8fe29586ef040a 0x49c21c819f044d 0x61435d86ae833f)) (q (w 0x1154195823f033e 0x2c1af86ef0cde 0x8fe10284210a56 0xd742d9865305d9) (w 0x11412182530a32 0x614102845105b6 0x14ac21080cb11c2 0x4a400642538982))) (q (q (w 0x1fac006435f82ae 0xd7e0ab835f0983 0x108411f825308b2 0x4a426042538a56) (w 0xd7c22a44c1801a 0xd7e295823f0842 0x49c0cf83650875 0x20d42bd829b0a32)) (q (w 0x19bc02286af0486 0x81421084c102ae 0x94c1af852b047e 0x8fc260419f86be) (w 0xb6453c423f8842 0x67c11f82438a56 0xa3c4d3419f8842 0x67e0cf844f040a)))) (q (q (q (w 0x61418081530d4d 0x1f3c0cf82050a56 0x14ac05182050122 0x135a048c0bb0842) (w 0x127a11fc55505d6 0x49c3e04253824e 0x71414dca7b0f96 0x1084295815708ba)) (q (w 0x1be102806f033e 0x1bc00680a50b71 0x31c43b406f8122 0x67e0938a868123) (w 0xf02180c5b3086d 0x10842d9830112fa 0x6ec046430188c2 0x2692046c18303ea))) (q (q (w 0x12841744183813a 0x76c53385b68377 0x1c0c0d9884283eb 0xd7e2c78ae885d3) (w 0x163215ec5970579 0x148445443658b32 0xdf6052837c886f 0xdca187c54f061d)) (q (w 0xd842d34373818a 0xa36146829a86c3 0xeaa14dc3c31131 0x100c19843ab8b1e) (w 0x100e2d184c88663 0x290a16bc5ad05ad 0x14ac165444f812e 0x16542a78a528597)))))))))) (q (q (q (q (q (q (w 0x96423d8a4888bb 0x1e9c0db8454893f 0xbe20dbc5230a1e 0x2a0433982e507b6) (w 0x29240c8879885f3 0x14fc12a44a184c6 0xe7c2ae425585ca 0x29ec11d44c18a82)) (q (w 0x14941f689768993 0x15ee2d0885e8a83 0x1dea2c6c31514e1 0x210a06dc0db01ba) (w 0x61206ec3130622 0x47e28a820b023e 0x6ae0d581b30899 0x1e9a188ca610d7d))) (q (q (w 0xb6c2794313899a 0x168609b870a89e7 0x2641eb84450e6d 0x53c16540998166) (w 0x2cc1eb89dc8597 0x153c1fd8580888b 0x1fe184807e87f7 0xc263cc88db0e7d)) (q (w 0x16dc2e08a1704d1 0x16e6102876a8b4f 0x352139c2731279 0x171a0e3c0cf038e) (w 0xf541e882e5118a 0xf5c17443d194b6 0x1706253859087ab 0x112a2e3c50111d1)))) (q (q (q (w 0x15ac1158189070a 0x194e2cc830e8313 0x170a337c3b912b9 0x161a2e1c1850f4e) (w 0x102a228c39108a2 0x11a205c3b50912 0x2644d14047857a 0xaf61e98a228133)) (q (w 0x56a0d0c1a110dd 0xbac1064489807a 0x13940c684d0841b 0x2cc0aa44d189c2) (w 0x106196804082ab 0x16a415a88750571 0x19ce3a088b8865b 0x1a92353c8410d49))) (q (q (w 0x19943bb46af8f96 0x1aee12c87cb0d4a 0x1882377c01b0d9d 0x117c4704017802e) (w 0x153c2c0445f8842 0x9440c246f58a46 0x1bee09789ca84a3 0xc6c2ee8a9d0105)) (q (w 0x1b0a37ec7030ae6 0x80409847058036 0x167c21988b28263 0x248a219c8a904e2) (w 0xa241964707814a 0x1a9436585a9113e 0x1c2e2d58826865b 0x24ca106c3f70419))))) (q (q (q (q (w 0x13a4308471380aa 0x16a424c8a0b0fc2 0x91c38944998a36 0x243c0b4818d15e6) (w 0x4dc0888a470f26 0x9dc147815882d3 0x215c4f0888511ee 0x5662d482110a42)) (q (w 0x5640c6c7fb0d61 0x1b0a123c32d0d96 0x9de4cc851f15fe 0x13bc27b832505d9) (w 0x78c24883c30796 0x1cc23584030797 0x19ec36144038b52 0x22fc30444e98806))) (q (q (w 0x1b240b486c689df 0x1e940b4c46508d6 0x9dc34984030d86 0x91c36784990da2) (w 0x16a419681590d62 0x25d451041598d96 0x8cc36887710152 0x1a4c0fc813702d2)) (q (w 0x213c23886b10d92 0xcb436187a50852 0x1b22123c6cb0b52 0x7e405984a313b2) (w 0x1b141cc8aab0d26 0x91c19686cb02b2 0x91e0ac86c50732 0x9de34981110ba5)))) (q (q (q (w 0x1b1412388270d61 0x56636585a902b2 0x9943bb89e10d61 0x56a123c09d0b52) (w 0x5c4159803d037e 0x85c084825908ae 0x1f4c35881f90432 0x16a412386cf13fa)) (q (w 0xf604e847103e2 0x1ac401382770d8d 0x23dc36186c9144a 0xf434985a9116a) (w 0x5a405086d082b7 0x100c361851f09d2 0x56c367803d0d26 0x5a603986c28143))) (q (q (w 0x2843588027116a 0x16a401e815b0d9e 0x19cc2388960807b 0x16a41388801075a) (w 0x28442c86ce8143 0xe6436283d701ee 0x41451686c48143 0x1ac42388693026e)) (q (w 0x23dc36487470a76 0x1ac2050c0a10b52 0x3bc12081c90df6 0xce426383cf01da) (w 0xa5c159826f0f96 0x1b4428d89b909d6 0xf435285a90142 0x22d4361403d82b2)))))) (w 0x1b2c01ec03d0b52 0x143 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,16980385975),(7,2147663877),(11,405366852517666837),(13,16979533911),(16,990910125454729349),(17,120960775921797),(18,120960776290437),(19,136905372770487),(22,21441953300487),(24,120960709066900),(27,2576145827361901149871010155708492),(30,16712081520),(32,15436669071),(33,999917878961823879),(35,1148550411634647254),(36,7305658333200229924999),(40,1062975421308903557),(48,140204444491991),(49,1148557009375445207),(51,1148557009711145141),(52,7674566190327542120583),(55,127008962437301),(57,139103523110999),(60,77380550740384577997488252),(61,9445872497405791338684),(62,9445746397716005126289),(63,66800826302577616448790670),(64,8301971678658546483336),(65,33853944789827131569438764),(66,69826370846779),(67,16980574295),(70,4868328016147311339566398491066512),(72,1040449723704950919),(76,38387195238944507204919318),(80,2039920),(83,12080816263),(86,109408789782566),(88,1139543209158287529),(90,6752080350259691896919),(91,1080943082923106385),(96,104465886920839),(101,8892375605650314944687),(108,69825297080375),(109,69827377242133),(110,69827377635407),(111,77077913155334382012825632),(112,29017208394613598147706884),(120,4685981958111276490793),(122,8191322752060614844566),(126,495452587550908438),(129,9445872500154771898583),(134,463926289976598566),(137,55528558764037),(143,8892362068459999576233),(150,8412530547011919970436),(152,2029371555881054167044),(153,9445872496305608630460),(158,98966181159044),(159,633901771682792329553456144534),(162,88859811120687052333850660),(170,572018181410316326),(175,4685981960860659916841),(177,4685981958108659130390),(178,572024229395554336),(180,139103523487912),(181,283753167957860360),(188,563009333827764284),(190,62128917159968),(193,3556909064),(195,1080995317645107374),(196,631424684191242156544601022633),(197,27203708975711765798461486),(198,12214837301),(202,1139534412930949280),(204,125906229543045),(206,936860885364105361),(207,9335083949869669720237),(208,15905955972),(210,727939572700690847966047551493),(212,56628540219439),(213,56629546967087),(214,30239925592079),(216,1153060605110067360),(219,77078282337941882249027756),(220,1153060607593250976),(221,1153060607593390253),(222,1144046262788145329),(224,999899734335553686),(227,1842020079102066708),(230,30239321489415),(233,1108009218291196102),(237,2751725573),(241,139104396026033),(242,8892267504412428337297),(244,9187518997881305768086),(245,29139809861637),(246,9445818437715709321395),(250,1787976883573620754),(257,59380540940324),(262,77380661402831324217827543),(283,74357129229051205103542439),(284,104465886920854),(287,76776087835077566113726638),(288,1107989974220185750),(289,8560329705974398378119),(292,441397847553171511),(293,1148550411634589886),(295,9445881522749001416924),(296,138001394286764),(297,8449626711987857039533),(298,314474553079719074496963362862),(299,563017031214342189),(308,1837530776884461600),(309,572019281995980887),(310,1085494519158989007),(313,1153061709319487661),(320,9408947493957323702462),(321,1139537711398051893),(322,12818825270),(323,1153061708514058335),(324,1564844),(326,125906900672693),(332,1107986125795016852),(333,9445872504553489522904),(334,563012082606833700),(335,127005875388591),(337,563012082607071292),(339,77380144848943670346965168),(340,9482734440012236267686),(350,2576175538829759720132764454305838),(354,9335183030162929942732),(357,596757225156504635872403407017),(362,9076798001593970188423),(363,132506252124320),(366,30240126795781),(370,224306412503116),(372,69827377741871),(375,508963389520404559),(377,563017031214809165),(380,123315119578146137243762764),(384,5050891988826462662457761843183748),(385,1153060606586691772),(387,1108007568553853078),(388,247727119650816006),(389,12214525975),(391,1153061707440677047),(392,1135030815584911414),(393,1148555909729673388),(396,38387453479846891496267846),(398,92368640671764),(399,1139547611097506012),(401,224853684822022),(403,16980090932),(404,9076770979996205965462),(407,9445881522749001294014),(408,9408807865323961450646),(412,1148553161084747948),(415,9445746397715736617120),(418,1148553161084879025),(419,9445818456959042117792),(420,123709689569425),(422,90716957892709),(425,567522276753776686),(428,1751949738842415122),(431,140204712779959),(432,9076811514592278274183),(433,572019281593229374),(434,140202833731759),(435,9408884439714182652111),(440,118761350340756),(441,14429905074),(442,77380587498733948458238097),(444,8449622215536397664462),(446,127558718234757),(452,999917878962077846),(455,12684009522),(459,1153054010859249824),(461,37480722248663321169739820),(465,441403896880578610),(469,1148557009375125673),(472,508967237811183693),(479,1040457423105229015),(480,1121523316177797284),(484,77380587521266241387331744),(485,9445872508951737442525),(486,138553499295951),(488,15053106176229332672544),(490,572025878663061551),(496,4649011904371877331020),(497,5152326320672602181024429347627174),(504,9445881514501254799550),(508,1031446924644434117),(509,1153061708849963198),(515,968378385771700374),(516,999917878962077719),(517,563017030140936269),(522,62125158744081),(524,8523409190731657134287),(525,16712081639),(527,213861857525859),(531,4501496501875354517541),(535,486444289657118765),(536,132506252140713),(537,1139547611030290613),(539,139104932790455),(544,8560329651540653170743),(546,4685936918815998140457),(547,140202833838288),(549,1040457421293019305),(551,3557064723),(552,42374213577181429352227435052864430230),(557,1153061707843035311),(558,1148550411634614491),(559,1085494519158710445),(571,8412679167448890220630),(576,34156176249234388490338350),(579,68726255394893),(580,1035927981531652233),(582,1153054008510218385),(586,1153061707239112815),(587,1139543212782297220),(591,130304812507261),(592,572025875844210733),(597,3542202753600629358668),(603,8892371100950639263949),(604,28715308972093318854197292),(606,38085258954455229361668140),(608,68725852823612),(609,74357830281905344559308966),(610,5192928280801130306443336580513926),(612,1107986125593870502),(616,34156213048129349400985616),(618,69826370822199),(621,1108003718115508390),(622,77380587633869974691815598),(623,1040453574210543748),(630,9445818464106941382829),(631,38386973868998525683163140),(633,5152341178370962201361577009594502),(634,77077913376038260135559344),(637,4612194980714175078420),(645,116011228913830),(667,136905708282072),(672,9408852906269715611783),(673,68726724984891),(681,9076816018191838306482),(687,68727060791341),(688,8389361717),(701,1139543212715417788),(705,1153061708313116862),(706,1121500773102297223),(709,1148557009375518910),(710,69827377619015),(712,563012083211083824),(718,69827377897573),(720,463909248217456662),(723,279803768539697356875224891396),(728,213856219611140),(729,125908712800453),(730,216055242866692),(731,218254266122244),(732,968374537346662550),(733,5838733331),(734,222652312633348),(735,3318039),(736,1076429038002413616),(737,77077544414123640489361580),(738,1475820599486753849348),(739,463909248217538601),(740,3252489),(741,3350793),(742,140203907317905),(743,3318029),(744,3186959),(745,8389042212),(746,3186967),(747,68725987065888),(748,3252503),(749,3173083187703512612868),(750,3320765255823988736044),(751,3350807),(754,3219749),(755,3252517),(757,3350821),(758,3186983),(760,3252519),(761,3285287),(763,216057927548972),(764,1824027674583752780),(765,217707194990636),(766,463924644199129120),(767,222105241501740),(768,224854020571180),(769,26391030702085),(772,1783495277937418316),(773,136903963369620),(774,216060075294796),(775,140202162446514),(778,906210194089666827543604756526),(779,9371765713852376473653),(780,3350847),(781,1040435979809554582),(782,69827176046639),(783,17181352081),(784,405366852517666820),(786,3187015),(788,3252551),(789,3318087),(791,75264155684703895750516887),(792,1824007332880343058),(793,217709342736460),(794,1801492083522560018),(795,1837518131762454546),(796,224307217989731),(797,563003284902903825),(799,138000857333908),(800,3318097),(802,216060880781411),(803,9076798001593969074199),(804,3187055),(805,17181351952),(807,486444291670548557),(809,140202833830071),(810,1108005919353659542),(812,1107986125325435030),(813,105007051874326),(814,41786072539142),(816,4648854256392002174998),(817,103366241173637),(818,117659824472085),(820,896320791733649543),(822,633902378470248625024578281678),(823,8389402704),(824,1085491219885859022),(825,77380587593326033307607208),(826,8560329705973257527465),(827,77380587633869427754893516),(828,631423777459952433327488295118),(830,120960776052883),(831,136903627563186),(835,1148557008570081487),(836,98834371735454046510235724),(837,118207634522244),(838,69825498677335),(839,69827377766487),(840,999917328870719671),(845,9408979025751919280343),(848,4685959439013628117054),(849,127008090284167),(851,140203907088436),(852,118209782268051),(853,1085498367919530129),(854,1121518367435563140),(855,12685000756),(861,963874235783757879),(883,846776247694688403),(887,8322490455),(890,9445881510652762874046),(894,21104030036376312445122396702735024172),(897,69827377741886),(898,16980295801),(899,824258247745773714),(900,9408812373322977894598),(901,16711950519),(902,21103522817663573781386730943262277636),(903,77682892794679635771465878),(904,572025879736934462),(906,8560329651539981877303),(908,34088551882774),(910,1148557009912430812),(911,141303955292256),(912,563012082741321796),(913,60480052568134),(917,140204712886453),(918,1148557009912398040),(920,140200014823574),(921,140200014921751),(923,572017632124526614),(924,1153060609606779061),(927,30240126828564),(928,9445872508951536042172),(930,16711950551),(932,12617949331),(934,1148522370866495638),(936,1107989974219931795),(938,9445872497403912134830),(939,9445872501804106162344),(940,572010484829126688),(941,8781695141206178586793),(945,69825498669118),(946,17114800344),(947,140204712927420),(950,1121523314164293729),(951,68727664812085),(953,12147925126),(955,32989040254996),(956,1108009218291196054),(957,69827377725500),(959,68725651243059),(961,1139547611433074904),(962,33854018585810625662386222),(963,34088551882790),(964,9445881522749001547998),(965,255033179546539802133392408580),(966,62125158727697),(967,76171182117838041390874820),(970,68725986951200),(971,76171182117838041390874757),(972,32989040255012),(974,563012082606768164),(975,100617462071444),(980,572010484829044791),(981,30240126844950),(982,563017031214399533),(983,3557031944),(986,139104932921575),(987,1148554809681158351),(988,131956697178221),(989,53329065590801),(991,140754468397201),(992,103366375415972),(994,47832446959624),(995,127004800630824),(997,12685058222),(998,103366375415941),(999,99517749108884),(1000,79172421296209),(1001,139104932913321),(1002,104465417109565),(1003,6510329948),(1004,47834259308599),(1006,88255311515560969450618884),(1009,131407076188294),(1012,391851654179504150),(1013,1044961022799282309),(1014,16712007895),(1015,9445881516150522241214),(1016,69827377766453),(1018,83016819294246),(1019,68723168157716),(1020,8389042226),(1021,8389058613),(1022,121502545084448),(1023,3557031958),(1025,1126035161940942995),(1026,4612194984565687418948),(1027,4649007398023202455628),(1028,16980353230),(1030,118761685811348),(1032,140754200477921),(1034,1153025970359500945),(1035,1153061704957165713),(1036,8191286718314249896081),(1038,16711999713),(1039,1121523316177813670),(1041,1108004270018969750),(1042,9664012297),(1044,140204511772897),(1045,123709890871500),(1046,15101305038),(1047,1139536614974398628),(1049,6678387956154769383516),(1050,1144046262788087982),(1051,38387490413869084560539692),(1052,56631426015279),(1054,495452588557656105),(1055,572019281996062758),(1057,69827377872990),(1061,1013428677508710596),(1062,136904701681880),(1065,14315177864286972772396),(1068,8389402718),(1070,4612194980714644938793),(1071,1153060608667295932),(1072,140200014921894),(1074,9076843046387410083975),(1075,572025879736934494),(1076,124807187701924),(1078,139103322169492),(1081,69827377856604),(1083,1040432131183132807),(1084,1153054008040399008),(1087,6752183940748373975134),(1091,563012082606833724),(1095,1139534415280095380),(1096,16980091054),(1097,454893802491289620),(1101,69827377872958),(1106,140754200363191),(1108,139104933036248),(1109,563009333827960868),(1110,508960090381459488),(1112,1080994217999442085),(1113,77380587620358628872519861),(1114,17181909207),(1115,53329065574417),(1117,563012082607079492),(1119,218256749289476),(1120,4685981958111746252841),(1121,62128917282833),(1122,1837530776884428881),(1123,74357424381469331744276614),(1124,572025879736918076),(1125,1139540462862303411),(1127,8389361723),(1130,567488191557648428),(1131,495452590638030889),(1132,1153061704487477408),(1134,9335178527112722612397),(1137,37480722248671019093557292),(1138,567488191758975020),(1142,98530332310453589293457414),(1143,4161200147),(1144,14429905077),(1145,572025879736918108),(1146,69825498669088),(1148,633899657538379061644565561512),(1149,47833453936695),(1150,1153060608063275196),(1151,9187550532977523703905),(1152,463926291654434857),(1154,9445881522749269713084),(1155,990910679371653253),(1156,27179261958),(1157,572019281996062790),(1158,69822679752751),(1160,1148557009710989502),(1161,130299712094288),(1163,1139543212379906212),(1164,118209782145156),(1166,9408965508355497582782),(1167,1121526065091354820),(1168,140204713017532),(1170,12282159236),(1171,9187519006128649724039),(1172,55531578957860),(1174,140754200355045),(1175,139100503318676),(1176,16980582615),(1178,572019281391935567),(1179,3542180230654153293840),(1183,342311506039324676),(1186,436896996302069777),(1187,104466222629009),(1188,17114800353),(1189,140200014946439),(1190,563003285842878496),(1191,1135029716073300092),(1194,9224480049372071608498),(1196,96114288681857373186736174),(1199,6509994006),(1200,1139547610493452469),(1203,9445881521099398504670),(1205,140754603065569),(1207,14905541203348301398060),(1209,4026982453),(1211,9076798002144061571207),(1213,9076838537839242788999),(1215,47832917008437),(1216,62128917299217),(1218,1130525566757953671),(1221,74357129233564152391417988),(1222,1153061699789250623),(1223,1135039063399170237),(1225,136904701575337),(1226,609136020754362200886062203014),(1231,1040432131183288470),(1232,32989308690452),(1237,9408924972660920205478),(1238,38386715538020300621275180),(1239,71335183677961894102401192),(1240,1067408640581115924),(1241,1076464776828543126),(1242,116010624778388),(1244,17114800360),(1248,17114800343),(1249,572025879535558743),(1251,77380661330742390809755808),(1252,140202833797270),(1253,51682885427238),(1255,136904768684215),(1256,9445746396616225054880),(1258,140204713033911),(1259,454892702778163205),(1261,454892702778335252),(1263,5839044627),(1266,47832447107091),(1268,53332421533776),(1269,62127776063527),(1270,139103322169540),(1271,307043285955912527111399260236),(1272,999917878961578119),(1274,69826371084375),(1275,3763527634444456624148),(1277,1121522215793647785),(1279,30829305680793252013326340),(1280,8781695141205171814550),(1281,247606143699950350403966746630),(1283,495452587550883862),(1284,572013781216305199),(1285,1148557009711145149),(1286,1044931881915957381),(1289,9371756706103030153236),(1290,572024230469533775),(1292,9408965508355497320620),(1293,572025878663061566),(1294,140754200354985),(1296,1121522765952377038),(1297,37783101318059662709833774),(1301,508967236468842544),(1303,851250156950921317),(1304,549493036447842323),(1307,549711271242537766875483488391),(1308,139103322169477),(1309,30225285519868054475153412),(1310,17531343052985563626119172),(1311,135802303979684),(1312,463904850170945558),(1316,69827377856572),(1317,162179173105668),(1318,140204712902839),(1320,2140070035821533782020),(1322,572024229798355023),(1324,68726725271643),(1326,140754602655920),(1328,15101255863),(1329,47832446869511),(1330,30829748429675369062522886),(1331,47831507533831),(1334,47831507435527),(1335,62128782958640),(1341,12819292332),(1343,62129655373895),(1348,139103724535895),(1352,68726725247027),(1353,29140078370836),(1355,140200551882933),(1357,104466222415921),(1358,572024230469156911),(1359,572019282331172911),(1360,722987208043732522256977526788),(1362,100615448477828),(1363,628947897750361596845895303334),(1364,47832447057940),(1366,623994323909329235073576566948),(1367,29319956398883712532529156),(1369,463924093772226582),(1370,508963389318815791),(1371,62129655373872),(1373,1121531562515169449),(1374,567488191758958631),(1376,60480052453383),(1378,140204712960191),(1383,9334903710766415904774),(1384,8892267488468502978696),(1389,418872699906048006),(1390,16980582625),(1391,74357719601440902302277839),(1392,69825095983126),(1393,38387564236863727164506116),(1398,139104933036264),(1399,140204712976604),(1401,571987392802971689),(1404,55528894382085),(1407,53332152868917),(1410,53332152868884),(1414,79167588925460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d409d81a90369 0x22fa076c27d035a 0x24340da40ef85ba 0x56604a8aae8277) (w 0x248439588b10451 0xee43bf415b84e2 0x214a0d4c7f904ca 0x292408885b105fa)) (q (w 0x174c5368a131526 0x446352809d04ca 0x23e20dac1fd1461 0x99452441bf83da) (w 0x1fe40fe811083db 0x43e2e9810f0d4a 0x60a040c1f30101 0x1aaa088c681104a))) (q (q (w 0x4442d6848d093e 0xfd43688843094e 0x21e420b86a5079e 0x10c414781050d26) (w 0xd2c00486cf0b5a 0xbb2088c6cb078a 0x7ce2d6830f0fde 0x1b44218810f0d25)) (q (w 0x24367828f03e6 0x41443c86a50d86 0x298436585ad0222 0x44626e86a4821f) (w 0x224207ac0c501e9 0xc74080848d15a2 0x27406a804b01ea 0x1a942d1835b0d22)))) (q (q (q (w 0xf5c19a86c311e2 0x3ec2068411079e 0x6fa07ac6c5051e 0x149c2c58a0b0756) (w 0x168c14780f50da2 0x15a44d886c681eb 0x1a4c56786930e82 0x4fc0d841bf8b46)) (q (w 0x2a401581bf03e2 0x3ec2d180cf01aa 0x9c4339413f851e 0x4fa058c5a30162) (w 0xeb405886a5013a 0x9fa058c6c501ea 0x64410d40f58c26 0x6461318a49027f))) (q (q (w 0x2c40d8c1a90d9d 0x6fe08786c50d96 0x23c442c83d70d85 0x3ec1dc80df0da2) (w 0x2c436781bf0d4a 0x2c608786cb0d8a 0x34206fc01b0dad 0x1540c141bf8172)) (q (w 0x3d62fb80f483e7 0x91e2d4859309ad 0x11842108aad0781 0x270c36042718256) (w 0xbf623087b484ef 0xc3e42683990d69 0x1acc13b84611371 0xbf435f884d072a))))) (q (q (q (q (w 0x108418788ff094e 0x47c165427788c2 0x32e21084610196 0x47e0ab8669124d) (w 0xb2e10b80971405 0xbb20f4c62f03d1 0x8fc2a787b70602 0x5fc210851d1006)) (q (w 0x8fe03782710302 0xf8a138c4a5135d 0x27ec22581e90312 0x6262308421029e) (w 0x32065c0cb13f5 0xb9c4938797047e 0x11842108247106a 0x8fe49685930b3e))) (q (q (w 0x71440f811f05b5 0xe5411f8153099e 0x1c279411f909a 0x1e3c0cd812b05ce) (w 0x108428e891f0782 0x1554401400788c2 0x9c400682eb0302 0xb04161815705b6)) (q (w 0x47c003845508a6 0x1bc23084210a3a 0x24b42c9859f004e 0x1e13b84610fda) (w 0x622013c3e70de9 0x1e13b80070196 0x145433a838503d1 0x1c3c2bc823b0197)))) (q (q (q (w 0x22944e7814f0a3a 0x32c11c411f88d2 0x273c0a7851d0476 0x147415440cb88d2) (w 0x4ae23488a5029e 0x28340b9803b1549 0x14544cf814f0256 0x32c0e288350cea)) (q (w 0x2a92065c469023e 0x11a40a7812b141a 0x32c3ad8a01008a 0x2872065c469029e) (w 0x32c358411f8b26 0x3438388768197 0xa7c3cf80a3014a 0x13c0b6412b840a))) (q (q (w 0x6060e383d082a7 0x8e428b876d0719 0x71614882728313 0x147433f828f0311) (w 0x6263588395018a 0x1f2a0f4c0050d49 0x8fe10287cd053e 0x2172123c0070d8d)) (q (w 0xa0c367827184ca 0x62436582470d86 0xa3c06042478422 0x9ce03986948183) (w 0x9cc34f82650545 0x91c34c86cb0312 0x3020c4c0cb000e 0x4b4051800d02ae)))))) (q (q (q (q (q (w 0x6243528205047e 0x4b635880cb000e 0x4ac35282710d2d 0x1b8436580cb0d62) (w 0x1e40e8007025a 0x2a24369871f1169 0x1ac409580070dd2 0x1e20d881d025a)) (q (w 0x32e3678a890d85 0x2012095c2090dcd 0xe541b6412d88fa 0x47c368415786b6) (w 0x8c40988234823f 0x62626583f08263 0x8fe40b8a971029 0xca2123c9b90da1))) (q (q (w 0x167c3ab42718152 0x255410e856684e7 0x8762a583c306ba 0x26d213bc12f0829) (w 0x3448380a50046 0x1a3c23b40238cfa 0x9cc3b286cf0da2 0x1a8c36284611326)) (q (w 0x209406940238046 0x1474011853884e7 0x8e352851d0a6e 0x1b82151c51d0a6d) (w 0x1a3c37282a991e6 0x106c42684330d9e 0x1b92180c7650da2 0x106c21986cf11e6)))) (q (q (q (w 0x213415186e1075a 0x1a72187c7650da2 0xc3c002869911e6 0x1b3c42686d10602) (w 0x264c20d84330eca 0x1a9401182a3075a 0x132c1fe8788800b 0x141cc86c48047)) (q (w 0xc0647785b68547 0x8c409884851521 0x1a4c4a2864a8263 0x1435282470a62) (w 0x192a118c0070546 0x1a9429886930f76 0x1104123c2a3000a 0x1c05982a30462))) (q (q (w 0xc3e2578a228463 0xa8c118868f023d 0x8c61ca86c2823f 0x1ed208fc005023e) (w 0x2cc36787d3048e 0x47c00280070462 0x7e433289da800b 0x1f4c34a80070daa)) (q (w 0xbf400282110506 0x2024577411f872a 0x47c28e88a88463 0x47c3fc86ce823f) (w 0x16003800503f2 0x33a003c12f1355 0x3ec362411f812e 0x23cc1da8036848f))))) (q (q (q (q (w 0x12a429f841d14aa 0xf626c803c806f 0xa0e23583cb063d 0x55a151c5b306d9) (w 0x1e220abc8090b66 0x14941fe87090656 0xc7633186a485fb 0xbcc1ee827d04a9)) (q (w 0x27d4421889b09aa 0xfdc33c42558a7e 0x82435242eb85d6 0xc7e1d7840c8413) (w 0xcb6258861d09c9 0x9740fd88c90595 0x1a921a5c53f04ae 0x844107411d823a))) (q (q (w 0x88611086a4841f 0x1a92112c2250d49 0x88c35242418482 0x9be13786a48447) (w 0x1a92113c2270d49 0x28c35242298452 0x29605286a48147 0x1a92090c1210d49)) (q (w 0x87c3524205840a 0x81e10386a4843f 0x1a92091c1230d49 0x4a43524127824e) (w 0x9d613a86a48253 0x1a921aec7c10d49 0x1f3c35242998532 0xe1643486a486db)))) (q (q (q (w 0x1a921c6c8b30d49 0x24bc35243ab880e 0xf0647886a4875f 0x1a921e1c72b0d49) (w 0x187c352406780ce 0xf8e2c286a48797 0x1a921f3c64b0d49 0x1dcc35243f18e72)) (q (w 0xff651f86a487ef 0x1a92201c8330d49 0x23643524407938e 0x6560ca86a4882b) (w 0x1a9220dc9610d49 0xdf4352405180a2 0xb5e16b86a486fb 0x1a9209ec2110279))) (q (q (w 0x1d2435244298cfa 0x10ce4a586a48863 0x1a92037c06f0d49 0x94c352428d851a) (w 0x29e10880a684a7 0x1a920ccc1990d49 0x16e4352419f833e 0x112e31f86a48883)) (q (w 0x1a92095c12b0d49 0x84406544578ce6 0x84622f86a48197 0x1a920adc15b0d49) (w 0x874352423f847e 0x1c0c18d84aa843b 0x1aea22fc53f0ae6 0x41415c82bb0526))))))) (q (q (q (q (q (q (w 0x7c408786b30b5a 0x34a149c6950db2 0x18740c540db81b6 0x28542718a59048a) (w 0xbcc421889b1492 0x2744176418b8a7e 0x146215dc5a50792 0x1e721e4c551040e)) (q (w 0xd6c151446184b2 0x67435744658726 0xc1e2928306833b 0x28e4447808b1315) (w 0x27241f6852506b6 0x554503408b8726 0x171c1174155826e 0x233c00c8a3c845f))) (q (q (w 0x11a623e88ab025a 0xaae2be82ab0b0d 0x15ec51c849713d9 0x1ba418886dc88d7) (w 0x40c4e881328623 0xf1c08288910b4a 0x24359839313da 0x9f437783110d8a)) (q (w 0x143411241038346 0x8be09b822e8267 0x8bc13c84951079 0x7162c781c4845f) (w 0x1e1a238c1f70449 0x29420d7c1af0366 0x2972130c25b04c2 0x41416b447784de)))) (q (q (q (w 0x123627e855a85af 0xa020aac0b302a9 0x136405842818a12 0x125e2548736892b) (w 0x6740f0806b00fd 0x8e203fc1010d5e 0x24641d5419d851a 0xeae1eb80b483c3)) (q (w 0x71e0fa8095038d 0x125a0fac3d70e6d 0x2cc13f449787ae 0xbe41aa861906fe) (w 0x6bc2b942f98f0a 0x126617e815686ab 0x1f224fc689059d 0x4e43c3407d869e))) (q (q (w 0xcc38c413984fa 0x64c21740338f0e 0x4141c781b8885f 0x6e61e381f90b4a) (w 0x2b7a1c7c2dd0e19 0x57c20b80df064a 0x1b6c36c86df07e6 0x1cc36a847905da)) (q (w 0x23f43b3849d0376 0x1a4c283885f08f6 0xaec1cc8393032a 0xfc42a58327020a) (w 0x1ce2d281b9078e 0xfcc176849b02d1 0xa2415b8375011a 0x217c15d839300e6))))) (q (q (q (q (w 0xf1c1f8854b064e 0x6e408281950b4a 0x1694082819508ae 0x1ce1e381b9064e) (w 0xb12046c03313fd 0xf1c03d85650606 0x4c23f893e80f7 0xd52009c42d0856)) (q (w 0xf7418c415f84fa 0x25ba06ec0dd0966 0x1aca0b4c27d0942 0x1c720cac0730012) (w 0x6e640484a71226 0x6ee05c800300ad 0x1a4a033c06702b5 0xa340f0415b82ea))) (q (q (w 0x48e091869282eb 0x88a05bc7d1016d 0x2aec34941e18a26 0x166420a84068447) (w 0xb1c09787e88577 0xb16059845308aa 0x8d4003c2c7000d 0xb14140827911f6)) (q (w 0xa0629184bf0166 0x2a72042c2450109 0x152448242458206 0xc0e00d86b2858b) (w 0x288218cc4c1063d 0x143411b431f800a 0x836292820c846f 0x12da040c34f0101)))) (q (q (q (w 0x148c011432585ce 0xbae29282ea8047 0x13221a7c5490d35 0x12c41874355840a) (w 0xdd62918450861f 0x78206ec2c901b9 0x786289836d04a2 0x1a4a0f3c1e70d25)) (q (w 0x774349411d823a 0x7be0f7869283bb 0x1a4a0f8c1f10d25 0x11b4349425188de) (w 0xdb623186928593 0x1a4a1ccc4670d25 0x16434941df83be 0x486090869280b3))) (q (q (w 0x1a4a0a3c1470d25 0x52c34941498292 0x5460a886928297 0x1a4a0a7c14f0d25) (w 0x5343494125824a 0x5c60b88692829b 0x1a4a0b7c16f0d25 0x57423a417382e6)) (q (w 0x47e055811e82bb 0x10ea120c28d0481 0x7c40b943f18246 0x101e0a7845882e7) (w 0x101a20ac2c907e1 0x53c11c44078a56 0x64407a4417851e 0xa5c12584c48857)))))) (q (q (q (q (q (w 0x36418b82f88497 0xf544e187a90816 0xbe629f83d71436 0x8621eac3bb10e5) (w 0x102e04f80d10022 0x7e00f86a90019 0x10fa228c14f10c1 0x186a21fc4930582)) (q (w 0x101c53d82db008a 0x160c1898580808b 0x1f6422187aa85b7 0x462189c4ff0166) (w 0x4940b84443802a 0x534063823888a7 0xbc01a80d0818f 0x1b8444386e4805f))) (q (q (w 0x3460848460806b 0x1faa22bc35b0931 0x4961b68421024a 0x3ca22cc2c31019) (w 0x231a1c4c3890082 0xfc411446186b6 0x9744d0403b8076 0xe0418a837e807f)) (q (w 0x210c41c84b884bb 0x107441b85730e46 0xc8415343158a7e 0x3c0e685b4854f) (w 0x12ec15b866b01ee 0x6cc1008279068a 0x8cc11a84a7062e 0x4dc26c85a101fa)))) (q (q (q (w 0x1abc0a383548367 0x28dc183420184de 0xa5c1fd80c30aa2 0x14940058079129e) (w 0x2a44a7824a8017 0xda401d816e80f3 0x342b281110292 0x8840528513040e)) (q (w 0xc9c09583fd0452 0x52c261403b83e2 0xc9c2b141118732 0x8e01182308497) (w 0x8c603980090d61 0x14941f685411329 0x13d427681b6860f 0x41c11f41b7897e))) (q (q (w 0xd940f082aa820f 0x150419583f7067e 0xd6c1c981d3060e 0xc1a0f0c3ed0a4a) (w 0xe4c0e985830656 0x20aa11fc3ed06b6 0xfdc1b782ab86e2 0x62401382ec860f)) (q (w 0x11442898828804f 0x4141a341898a46 0x66c0ad43178726 0x4741ae4197832e) (w 0x1f8c1c3419b84ea 0x16042c18511130a 0xe841d142758a4a 0xa5c20082748643))))) (q (q (q (q (w 0xd1607c80d2867f 0x1882077c0ef019d 0xb1417643478776 0xc9c2c78687041a) (w 0xfc1318a3a841b 0x5f2162c7770e7e 0xd9c338435d81f6 0xfb44b3850f036e)) (q (w 0x170a0dbc45d0b2a 0x116c2858515038a 0x163c148814f08a2 0x1640618048838b) (w 0x722024c2d902a2 0x52c152806b03be 0xc144c74059899a 0xa844d98a188297))) (q (q (w 0x61c11b415182fe 0x54411c874d123a 0x73c0b341518a26 0x1cfa0b3cabd11ca) (w 0x145c1ba416182c2 0x183c06285130e62 0x77e1e48184830f 0xb6a150cab70685)) (q (w 0x81c2a942a5852e 0xb6e1da88ac85b3 0x8d411981ff11a9 0x14c30187c483ff) (w 0xd9e243834286cb 0x64e2ae81930ab1 0x9d41c580a90cb5 0x19b21b8c35b0a4a)))) (q (q (q (w 0x16640f043758b1e 0xe060d886c483c3 0x23c107438786ea 0xa2c19585190722) (w 0x163c48887890846 0xd6c29285490d0e 0xa12047c3870702 0xe4c2cc827506e2)) (q (w 0x8f2107c56b011e 0xa44062852502a2 0xda417e4151841e 0x163c1ba824f00ce) (w 0x8361ad8525041a 0x7bc08087d50631 0x10443408337100e 0x21641dc817d1186))) (q (q (w 0x1b14367829701f6 0x5440f0820d0d96 0x8a0a8c56b06ee 0x78636780238b1e) (w 0x1ba2106c1a902a2 0x8c10686b50ff6 0xbfc209420d82a2 0x166401383c51096)) (q (w 0x1064358871904f2 0x2a40a8835b0726 0x5ba106c20d1392 0xa440c3420f8096) (w 0xac20c3c20d02a2 0x7bc08080590d5e 0x19bc3674059852e 0x61c02c80230fa2)))))))) (q (q (q (q (q (q (q (w 0x8e36586c502a2 0xe4c2a08419060d 0x5440c3802306b6 0x2c03c895e8047) (w 0x1dbc005c5970ad6 0x18c14b85810a7a 0x1b1401185250b2e 0x54645f87aa80f3)) (q (w 0x7c42cb84770671 0x1e603c80230a4a 0x6da075c0eb047d 0x27241cb80eb0732) (w 0x149401180790b2a 0x1e63fd86b48047 0x6a4047c1e1011d 0x1b3a03cc08f00f2))) (q (q (w 0x1b140d48079149a 0x1e4031800a80f3 0x1b3a005c6c50352 0x8c1bb81e9069e) (w 0x94c0ef40638016 0x1ac2d982ed0842 0xe4407983310082 0x46a020c35b0a4a)) (q (w 0x4c448481670bd2 0xc6402080a9019e 0x2dc4038101073a 0x21640ed855f066e) (w 0x73414b83b90cde 0x1094365856b05b6 0x3ec011837703d2 0x106031800b0d62)))) (q (q (q (w 0x1b240d98647045d 0x165c19c826f0422 0xddc02086b103d2 0x8c1ad85250ad6) (w 0x1b1400583c10016 0x10642d086c88017 0x1fec1fb836f105a 0x150401186b10d9e)) (q (w 0x2724054839306b6 0x22c29281d3058e 0x10040058a610016 0x24643a8800c8017) (w 0x10614780c68047 0x15da031ca9b09c9 0x18a035c27d035e 0x2242031c2790ade))) (q (q (w 0x29c2304079828e 0xdb421c408b827a 0x29e1288534811f 0x22a063c3ff07f1) (w 0xd6c1ca860b004a 0xeb4045c51f000a 0x3ce0e884e481d7 0x2372075c0eb0d99)) (q (w 0x82c0a381851122 0x3141b982390a26 0x74010411b851e 0x224432c88cb032e) (w 0x8c0a7814708e6 0x3141b980410472 0x25ea00ec52d051e 0x2435e40218a52))))) (q (q (q (q (w 0xfac232402380e6 0x6f4229413187ca 0x1aa422a82d3001a 0x10840a784070486) (w 0xc5a09ec36d0a5a 0x27ac09d41678b5a 0x7209dc27d035a 0x1e4159401d8236)) (q (w 0x202415140798472 0x46e1ad83290caa 0x1b320c3c1c302dd 0x162422b4197872a) (w 0x6ce0ae8782835b 0x4dc11980a90235 0x164c19f40a983f2 0x31408d41b7800a))) (q (q (w 0x70e49886cc837b 0x1b3c01b82230d8d 0x147c1bb86d10386 0x1b3400286c9032e) (w 0xde36689c10d96 0xdc0cb851f0151 0x2a636680050d92 0x147c05481bd0d61)) (q (w 0x147c0d986cd032e 0x1b3401b8005032e 0x1cb40d6815c806f 0x1fc436740a985d6) (w 0x1b3401b81b70da2 0x147c1114037832e 0x1d1415486ea835b 0x1b920d6c6cf035a)))) (q (q (q (w 0xc7a0d6c1ad0e8a 0x1b3404583cd0802 0x70c4e081ac8117 0x1b340758197006e) (w 0x8cc1388156835b 0x14cc0fc81370536 0x147c21b859f0d6a 0x55e00286e306b6)) (q (w 0x28e41e381310d59 0x4c61ad8157111e 0x3ac09885610d9d 0x6b43668037032e) (w 0x1b84479871e8263 0x14cc2d586e50dd6 0x147c075813102ba 0x140d68037032e))) (q (q (w 0x1405440378d9a 0x65c0d680370116 0x1b3401b80610d9a 0x18605782ce806f) (w 0x22e0b8848902b5 0xde01b803d0d99 0x11540bf84cf0089 0xdb4295814f154e)) (q (w 0xf7442140458842 0x2cc24b40a9895e 0x1c0c17480f481d7 0x275c02b413187b6) (w 0x23e210808e80af 0x10840a7836d08a9 0x5fe0da878a82af 0xabc0ee82ad0ea9)))))) (q (q (q (q (q (w 0x6b60f38184832f 0xad415c81dd1121 0x8e01186fe8367 0x10e40dbc1e70949) (w 0x1e5436741bd82b6 0x1d6436141c3816e 0xdc3618617006e 0x125a0e6c0f7016e)) (q (w 0x73436241d18616 0x144c1738676839b 0x51c0e4823b09a6 0xacc03c889101d2) (w 0x29c3fe828f032e 0x14842cf80f7000a 0x1e441287ae80f3 0x70c05b86cd01ee))) (q (q (w 0x1e60e686c501ee 0x1b7a053c0b7081d 0x40403c40e98fe2 0x3a607486dc80f3) (w 0x3a41eb85d70d9d 0x742074c6d1006e 0x1436486cb0756 0x185c36680370d86)) (q (w 0x6ca0cbc0370d86 0x167c14787bf161a 0x1e404e80fb032e 0x3ec07486c50d9a) (w 0x6e44ea40798d8a 0x1efc05b40e986be 0x2bfc358858901d2 0xdc36180790d96)))) (q (q (q (w 0x1b140d886c50d9a 0xdc56e86ce806f 0x1ddc35840798d9a 0x1c2c0c68078816f) (w 0x30201bc0370d9a 0x26203cc00d029a 0xf401b409987ae 0x29940a840378d9a)) (q (w 0x11fc255403d8bf6 0x24341d38a6f153e 0x96c01e824500d6 0x4ea01ec18f006e) (w 0xd62060c1f9035e 0x178c20f850513d2 0xf642b840e98232 0x14ac0ab413b895e))) (q (q (w 0x55e062841682a3 0x8da022c13d0089 0x8e41e7812f015a 0xa3c1b980c510fe) (w 0x5ac54e40ad8952 0x37c37b40c5839e 0x4f60ca86dc81bf 0x210c30e8a6f0955)) (q (w 0xecc22f830f01ea 0x7b42b0803f0906 0x1b020b5c53f013a 0x4f20c6c0730012) (w 0x6942db419590da 0x7740d641978be2 0xa3c11d82b10416 0x6440d580f4834b))))) (q (q (q (q (w 0x25aa0c8c03f0e22 0x123410b41ab8b32 0x194c1a48446835b 0x6ce010800c8363) (w 0x6e637c800b0dad 0x70e359800b0d81 0x7c12185150121 0xe640f8817302e2)) (q (w 0x2437b401f829e 0x72619282ec82e7 0x736380800b0db9 0x746369800b0dd5) (w 0x1afa0e9c01b0dd1 0x4fc0d641df8606 0x18d4282413f84c6 0x1ddc0c7873e835b))) (q (q (w 0x1e642218776831f 0x7e419087d683c3 0x139c462876301ea 0xe6c2fc898103b2) (w 0x181430086390bfe 0x9220f3c35d0bee 0x17bc2fa86450c62 0x23bc3c380330286)) (q (w 0x36413d897307a6 0x334064803883db 0x5041668321081a 0x107c46280650bf2) (w 0xcf42e885ed0c4a 0x178c2f485eb0682 0x5404b811901d2 0x7ec10a82170596)))) (q (q (q (w 0x7b412d85470276 0xa84273401583ce 0x28ac26840398736 0xb8431b85050ada) (w 0x76453287870072 0x46407c80030002 0x7e404e873f01de 0x181430086390c86)) (q (w 0xe62fd85e70bee 0x7f40008011037d 0x27410d82170232 0x1b8400486f08023) (w 0x17742a2895880cb 0x138427181d90676 0x17dc30986050736 0x9fc1ef85768193))) (q (q (w 0x1bdc00486e2819b 0x506358806502a2 0x32416f82e10199 0x184c01c8141094e) (w 0x5430085f70cae 0x17cc32281ac8073 0x1e1c01981430bde 0x7ec06c827b11de)) (q (w 0x65436240338a8e 0x85c18880930193 0xcc0a084a7010a 0x5600a803903f6) (w 0xf64271833d11c5 0x1ac48680c10a8a 0x1b1a019c4b102be 0xe635886c902a2))))))) (q (q (q (q (q (q (w 0x17242ec83410375 0x135c186863313de 0x35401584d90072 0x3ec4af835d11ea) (w 0x68c019856b013a 0x12aa019c0150962 0x3042718a6f05ea 0x102a01cc4b1121a)) (q (w 0xc00080858172 0x195c2f285df0232 0x27410c83df0ca2 0xe40a084d7061a) (w 0x40c27e85450aee 0x68c2588033048a 0xdc2b584d9002a 0x2be41308776802b))) (q (q (w 0xce0fc809d12be 0x85a046c08d0f0d 0x9a205cc1fb04b6 0x2e430085ff0bf2) (w 0x30604e80fb06ba 0xf4057802d0f55 0x27457c873f0eee 0x4c0df402d83f2)) (q (w 0x44eb81150a02 0x2242db40138006 0x3e402687ff01ca 0xbc427381d90306) (w 0x1a8404e82f705f6 0x195c2ee848107be 0x17ec2fb86050c02 0x35201ec09d0172)))) (q (q (q (w 0xae04e87ff0056 0x10b2066c4270431 0x39c06685010426 0xd0c0ec805f09ce) (w 0x7f406684e680bf 0x3942db807500ee 0x17c0c180f9009a 0xe941cf83a9057e)) (q (w 0xf417085450aea 0x190c31185fb0026 0x17fc2df85cf0c02 0x27405c85f70c0a) (w 0x4e04e80b901ea 0x324367403d895e 0x1de09e86d280bf 0x30400a802d0079))) (q (q (w 0xef404480e4807b 0x13403a87ff0b6e 0x2be40ec818301f2 0x15cc2bb84fd14de) (w 0x181407a82e305be 0x18042fb85fb0c9a 0x17a009c0130172 0xb401e80130126)) (q (w 0x1822009c0150182 0x9f409c89d70602 0x3ca016c1f900d6 0x172c02b403d8682) (w 0xd8c54e82e509fa 0x172c2ef81ba809b 0x1340d384e5118a 0x257c47a80d50056))))) (q (q (q (q (w 0xec4016803d01f6 0x1ac2016c09d0962 0xc341888809003a 0x1dc26c80370a5e) (w 0x11fc32784e0803b 0x13400e84aa809b 0x13e42a285770072 0x12c401682450206)) (q (w 0x4e01b80150026 0x180425e831b04d1 0x76200ac0fb0172 0x138427186050682) (w 0xd7405c839b0bee 0xb60e286d0803b 0x185200ac0150039 0x199c30381d9091e))) (q (q (w 0xd0419b833d0c92 0x3a42f185eb0bce 0x239412681e10f32 0x27c04b808d11aa) (w 0xb40e181f9002a 0x70a00ac1cd0372 0x6e400a802d0066 0x6343754015839a)) (q (w 0x760e680770016 0xe606a82dd0b89 0x198405780ab01f6 0x7e40d78777007a) (w 0x7340dc802d0386 0x4c04e801d002a 0x1bcc00586d48027 0xe0018084802b)))) (q (q (q (w 0xac16e811f0e19 0x7e407d80330172 0x174072402d8e7e 0x178430480d7076e) (w 0x23bc07d80ef0072 0x1ac13e81390a8a 0x274016817b02be 0x7e00f86b0805b)) (q (w 0xb400f80b10d65 0xb600986c90d96 0x1ddc12c846b0d89 0x1ae201cc6cf013a) (w 0x1dc01c801f0162 0x4e00986cb005a 0xb6361800b0da1 0x32c06f40138026))) (q (q (w 0xdc00983770073 0xf604e818e8027 0x1b2401e81570d61 0x4e01b80390026) (w 0x42448b80c10d95 0x1b14449873f0d8e 0x1b4404e8af300e6 0xf400986c90016)) (q (w 0x1361ff8818807b 0xcdc0fe89db11c5 0x12c454f84e50bb6 0xac47a81eb039e) (w 0x257c07d80c102fa 0x2436280b106ee 0xf4009809d0d62 0x292a02bc00b0da2)))))) (q (q (q (q (q (w 0x5b40a2815300a6 0x2c4085817703aa 0x4c085844f0d62 0xe43678057007a) (w 0x5843e24013806e 0xe3a01cc0b30f56 0x2e4184818f0156 0xcc4af80fb0056)) (q (w 0xae0fc80ed013a 0xac35880ad0161 0x4c361800b0da2 0x1ac2009c0370036) (w 0x8c4362402b8162 0xde00d80768067 0x4e36780130065 0xfc215403d8352))) (q (q (w 0x4fc3fd816a80af 0x176009803d005a 0x199c2ea85eb0021 0x1b22008c48b0cbe) (w 0x1b2c3fd86c3003e 0x7e04e801300ba 0x8b4226858d059d 0x5a4000840b0c56)) (q (w 0x60fc80ed058a 0x17942ef80030231 0x1404313862d0432 0x16340178839059e) (w 0x4fc000819100ae 0x12a40c5847d0e22 0xc540084001805a 0x1dec52483b30776)))) (q (q (q (w 0xfc09f82650fee 0x4c04e802d0002 0x28bc3634001803e 0x4142958045034a) (w 0x136436487c70d62 0xe4fb86c50ad6 0x1b2436881890d61 0xe4fb80030d8a)) (q (w 0x1b14008c10f0d61 0x2744fb8003003f 0xe000803d0026 0x128413d840b02fd) (w 0x25fc05983131412 0x2a82017c53f03f2 0x20e41bd85010816 0x179c19186010322))) (q (q (w 0x11f431982e50696 0x95c0c582f31582 0x1c4413584a910ce 0x11601780dd0a7e) (w 0x7e022802f003d 0x1ccc12e83e106fd 0x7dc28183b30776 0x1b4435887f90ac2)) (q (w 0x4001801f0ff6 0x2da000c03d0026 0x1b0c04e826514c2 0x6a436240038026) (w 0xe0098003003f 0x6d42de8053032d 0x18042fd87110c72 0x29b401f80570bfe))))) (q (q (q (q (w 0x24da017c53f04ae 0xcb41ee805505e6 0xbc17480c50962 0x14fc12b803f0262) (w 0xe4008402f89f6 0x460008003013a 0x2742028039005d 0x4c00080030022)) (q (w 0x6c2001c013003e 0x15843588681075a 0x4c04e87f703e6 0x7c00186d10002) (w 0x61416c80018026 0x9b408884150b66 0x429484210422 0x10c4432800c8007))) (q (q (w 0xfc4182898f037a 0x10841b6808f024a 0x4600081230a52 0x83a009c5a30075) (w 0x61406a81dd0292 0x30c08d836b033e 0x24c05280fb001a 0x8841fe8229040e)) (q (w 0xcc193812b070a 0x1c1400081230d9e 0x1a2c1c8401f8d9e 0x14415383ff05aa) (w 0x1d04283850f1012 0x168c0f183270496 0xbe000835b0922 0xe60b184ef01e1)))) (q (q (q (w 0xd6c16180c70365 0x133c19a83328077 0x104416983ff00e2 0xc41d68809030a) (w 0xf60008227040e 0x40403483ff06a1 0x684340804b0042 0x29445b80d5001a)) (q (w 0x10f40cf803d0126 0x1b24210882f0076 0x3ec1ae81db0072 0xc9c202835b0256) (w 0xf6000801b005a 0x87405e804d05d9 0x14a416084350076 0x84345403b8002))) (q (q (w 0x251a01fc3ff009a 0xc410f89550a9a 0x14a401d803f1012 0xd740ed80390d92) (w 0xa24340810101f6 0x42409381290f1a 0x1b2c0168327007a 0x4017835b0036)) (q (w 0x7e00f86cf0066 0x1ac41d780a502e9 0x7e00086cf003e 0x7e00f87050d9d) (w 0x1162009c0010025 0x7c366402f814a 0xc63678931003f 0x106a019c59b0505))))))))) (q (q (q (q (q (q (q (w 0x4362868d075a 0x2b7401886c304a2 0x1b2a01cc6cf003e 0x11141eb86b1016a) (w 0x2b7436280050d92 0xc436180390066 0x2022018c6cf003e 0x16241e18ac5065e)) (q (w 0xc400086d10a36 0xb5a00fc01f0d9e 0xfa40e440318002 0x12a412a403387e6) (w 0x23c0a5843a8073 0x48c00f855706da 0x774357403b8002 0x27c402183fd02de))) (q (q (w 0x79201ec00112ee 0x19bc02d83350202 0x5c4045815b0292 0x10fc00f81f106fa) (w 0xfe00081230592 0x8ac36186c50006 0x4ec15e40038d96 0x9f429f86c50316)) (q (w 0x1c44254886704f6 0x443644043803e 0x10c361801f0aae 0xe016800309b2) (w 0x10e10480a30449 0x1b14059809905f1 0x11c01f4045803e 0xddc11586cb0da2)))) (q (q (q (w 0x11c201fc003008a 0x4bc3e282330126 0x7c40ad81710096 0x405981230592) (w 0xfe01f86c4808b 0x34c04a8a630b4d 0x3ec1ae8b050136 0xfc001804d8166)) (q (w 0xfdc09940038d8a 0xba01fc0010ef2 0x2f4006802f8002 0xe4c1f7803d007e) (w 0xc091829306b6 0x114365403f8002 0xf4345403f807e 0x9e408283ef0712))) (q (q (w 0xbc00886c90e22 0x1b0c016835b0726 0x136400f81230aae 0x6dc15840118002) (w 0xec1f8830504f2 0x10841b6808f0e2a 0x155c08280390d92 0x4400f84d90246)) (q (w 0x7740c340398002 0x4cc35782950afe 0x24c02582290896 0x1a0407c8aa901a6) (w 0x2cc3688599020e 0x1664083403b8002 0x4401c803a807b 0x40918003007e))))) (q (q (q (q (w 0x4600080428007 0x27944ef825d11d9 0x2cc31485b706ae 0x64c17a80828073) (w 0xee433788f510e6 0x10940b386c502ca 0xb400f86cb0a7e 0x59c123403f8d86)) (q (w 0xfe36586c3007e 0x1bf2021c393077d 0x21cc0c988cf135a 0x59416d83b911ea) (w 0xfc00f853f084a 0xe2428087f4808b 0x414028c2790892 0x4dc38884a907de))) (q (q (w 0x11436283930d92 0x18202bc01f007e 0x14042fb82330c4e 0x113422484850b1a) (w 0x12a413d827d0316 0x16e36b81370e22 0x1c4425483ef00a1 0x1b141c986c9026e)) (q (w 0x16c02b80f701f6 0xfe016801f007e 0xde421483610019 0xe4c20c802f105a) (w 0xd6c29480450d8a 0x1b12017c001007e 0x1b0c01780fb0086 0xbe0168003007e)))) (q (q (q (w 0x2cc01fc0db0f89 0x1f4036882c8087 0x16b402588250102 0xbe43628033007e) (w 0x7c05986cb0d92 0x120c1ea403382aa 0x14c01c8633007f 0x2cc5708043009e)) (q (w 0xc00f80330152 0x26344e54033805e 0x1b2409b8a4101fa 0x1b2c36880470b2e) (w 0xbc00180b306ee 0x13401740398066 0x1eb40ff40438072 0x8cc25684fd06a6))) (q (q (w 0x2cc09b80fd046a 0xa941608252808b 0x166414b83f5004e 0x108436286d10a46) (w 0xbc02180450d92 0xc01c8033003e 0x401e40038002 0xe00186b0804f)) (q (w 0x76c53381590301 0xbe07d885906ba 0x8140cc801100f1 0xb2008c0010246) (w 0x1bc36186c9015a 0xc00084950d96 0x7c01780108067 0x1a1201cc4950d96)))))) (q (q (q (q (q (w 0x24941e5819d04ee 0x8142ab85af0332 0x1254365801f0022 0x15ac00180330072) (w 0x24940e0403d8002 0x3e41a180630d5e 0x66431e8105038e 0x183431982e5079e)) (q (w 0x1b24135871110ce 0x1bc054803f007a 0x1b2c01c8011040a 0xc019801f092a) (w 0x3dc139401f8002 0x1b4415d80270e66 0x1bc01c801f0d8a 0xcc0018011040a))) (q (q (w 0xf8c00640118002 0x148414682410176 0xc00882050332 0x411240038002) (w 0x7e00082288023 0x292019c0010145 0x408b40398002 0xfe0008204807b)) (q (w 0xa62021c001064d 0x435740478002 0x13e000838c8097 0x7a2028c0010785) (w 0x41f340538002 0x16e00086a680af 0xff202ec0010639 0x4201405f8002)))) (q (q (q (w 0x18e000843080c3 0x1f72034c0010865 0x41aa406b8002 0x1be000844080db) (w 0x1fa038c00108d1 0x403340758002 0x1e6000812080cf 0x66a03ec0010239)) (q (w 0x4100407f8002 0x600080588103 0x1660ea81cf0bfd 0x176031805d0019) (w 0x20e01980390019 0x21601c80790021 0x3401980bf008d 0x14b401f8041010a))) (q (q (w 0x7c42d182b28067 0x1f414440418086 0x7a009c0130082 0x17f424f401f80f2) (w 0x29a020c41d1216 0x1b240108049079e 0x1b1c36580290082 0xe400f40298006)) (q (w 0xd74014800d801a 0x10c00980630d96 0x4e1ad80fb0d9e 0x12d427883990d91) (w 0x17740f88573094e 0xcd417a87b9135a 0x99c12f847b0cde 0x1dec43983d307b2))))) (q (q (q (q (w 0xee407d853f081a 0x4c01986b10006 0x36031800c8027 0xc02980130d89) (w 0x2bb2009c6c30d8a 0x2244006401f82ba 0x1af2014c147029a 0x21c367403383be)) (q (w 0x4c34780398026 0x3ac36440418142 0x1fc0364047800a 0x167c02786b10052) (w 0x11c00186cf0086 0x10426c80130072 0x18ac02c81128053 0x24d409a82d115c6))) (q (q (w 0x272c3d4837f01b2 0x2cc22283d703ea 0x111437680fb0b76 0x10401c80050052) (w 0x1afa023c0030026 0x141eb86f7016a 0x167c027801e8093 0x1402380490086)) (q (w 0x136400980290072 0x1b1a00fc0030082 0x1a3c00940298006 0x172009c6c5003e) (w 0xc4009401f8096 0x20c15580248073 0xfbc01084df0832 0x1b2a010c39306b6)))) (q (q (q (w 0xdc36740258072 0x8c1bb8037880a 0x10601080128073 0x1bc403280730d6d) (w 0x1b3a023c003080a 0x1afa024c01300e6 0x12600980490462 0x4f403980210ded)) (q (w 0x4f41c9807a809f 0xc35f85a50086 0x1bc042891880c7 0x20fc0124065807e) (w 0x4bc0a7817300db 0x4f4023804900ca 0x230403140498026 0x4c02380250092))) (q (q (w 0x12402780128093 0x136a024c01300c6 0x14b401f806d025e 0x4c023813d0092) (w 0xa7c048801e808f 0xfc02380090dee 0x26009813d0092 0x12a4014847d0315)) (q (w 0x1bb200fc009004a 0x7e00f80030082 0x2400f859d0049 0x7c2ce86d4803f) (w 0x260018009004a 0x241bb80370025 0x942ce80288013 0x2b7401140098012))))))) (q (q (q (q (q (w 0x7e00480130d9e 0x17a004c0090d99 0x23240124023869a 0xdc12c8022806f) (w 0x16ac408802908fa 0x24009801f004a 0x2600480050d92 0x169a006c0810019)) (q (w 0x1c1c14013812a 0xe6414083cf1396 0x2436840078166 0x5c2f3806a803f) (w 0x2acc554800f0c66 0x107405980ff0c76 0x253400380570d92 0x1b3c07b86c70d62))) (q (q (w 0x1b0c00d859700b6 0xc365801f0016 0x2c36140078d9a 0x13435b400f803e) (w 0x6401e40178006 0x4b42af88ab0bd6 0x11f407d83b907a2 0x6c36780170047)) (q (w 0x1e3668007001e 0x5e36580310d89 0x157c038401b800e 0x941d98346804b) (w 0x1c8455a82030032 0x6623e841d05de 0x18456d80e30069 0x33c5318093012a)))) (q (q (q (w 0x1b8405984d901a6 0x2400181d103a6 0x3e40008684804b 0x1b8400c86e3004a) (w 0x7c0e881d30d6a 0x2400180070036 0x6601c80768003 0xa744948a630cb9)) (q (w 0x42406980cf1156 0x2cc340803b01f2 0x9c007802908fa 0x400c86b10012) (w 0x7c005801b000e 0x10bc28086608003 0x2423e81791176 0x3e12f8542800f))) (q (q (w 0x32000c0010d99 0x7c000852700d2 0x1441b480668003 0xc00087650a36) (w 0x660508000801b 0x1b1436180230d9d 0x7c00680011382 0x7a006c0190052)) (q (w 0x6000800d1292 0x1734025828710b1 0xb44a286810b2e 0x1b3c01580090002) (w 0x1b2c00f800b0e0a 0x284366400d8d8a 0x101400b400d801a 0xc00a400d801a))))) (q (q (q (q (w 0x14c0e840158012 0x5e00080030012 0x12f4320836709c1 0x11f40e781d700b2) (w 0x4a00cc0010012 0x2c140ed835d14ce 0xcc00681d301f6 0x1b34000801706ee)) (q (w 0x1b44034805c8027 0x4c01f86cf0086 0xbc37040138012 0x40018017001a) (w 0x402a83448037 0x235453f88fa8047 0x11f40ea81cf0032 0x660008009001a))) (q (q (w 0x139c1b2848701c1 0x8c0038019156e 0x134022800f000f 0x4c006801b08fa) (w 0x2400080170166 0x6c01786b48037 0x400b8013001a 0x17406880108037)) (q (w 0x32008c0690106 0x1b82012c001005e 0x3401286eb0022 0x5c00d803f0026) (w 0x72008c0090006 0x2400884050dde 0xb1c20481fe8027 0x235c48084ad021a)))) (q (q (q (w 0xfbc01086f9026e 0x4400686df0726 0x5e0008009002a 0xadc3418075088d) (w 0x13840e581d7066a 0x6ac14b84a70b22 0x41400b800b0b32 0x3400a81c308fa)) (q (w 0x2400080130022 0x2cc02280068017 0x3c00884050d82 0x34014847d0016) (w 0x1e00480010026 0x11400c85c10355 0x11f400780070d62 0x3400884050052))) (q (w 0x24000800b0026 0x1ccc0118680800f 0xfc008801f004e 0x26e2003c6cd000e) (w 0x1400684d902ba 0x7c0008003000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u14 := (R (R (R Z3949 u36 36) u78 78) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1251 57),(R u79 Z2427 79),Z3525⟩,⟨Z404,(R (R Z1576 u15 15) u32 32),Z2766,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1934 101),(R u57 Z2927 57),Z4167⟩,⟨(R u85 Z1062 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3260,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1336 u92 92) u122 122),(R u121 Z2516 121),Z3635⟩,⟨(R u14 Z476 14),Z1597,Z2799,Z4033⟩,⟨Z923,(R u101 Z1985 101),(R u121 Z3029 121),Z923⟩,⟨(R u85 Z1112 85),(R u37 Z2281 37),Z3304,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1392 u92 92),Z2594,Z3694⟩,⟨(R u79 Z555 79),(R u106 Z1755 106),Z2838,Z4064⟩,⟨(R Z958 u17 17),Z2031,(R u57 Z3111 57),(R Z958 u17 17)⟩,⟨(R u85 Z1167 85),Z2358,Z3327,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1517 14),Z2675,Z3811⟩,⟨(R u14 Z689 14),(R u37 Z1875 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4133⟩,⟨Z992,(R u121 Z2102 121),(R Z3205 u122 122),Z992⟩,⟨(R u96 Z1216 96),(R Z2406 u15 15),Z3445,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2439,Z3551⟩,⟨(R u1 Z417 1),(R u96 (R u79 Z1582 79) 96),Z2771,Z3911⟩,⟨Z883,(R u101 Z1940 101),(R u121 Z2936 121),Z883⟩,⟨(R u21 Z1077 21),Z2218,Z3291,(R u21 Z1077 21)⟩⟩,⟨⟨Z88,(R (R Z1340 u92 92) u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3645⟩,⟨Z512,(R u96 Z1641 96),Z2811,Z4043⟩,⟨Z929,(R u101 Z1995 101),(R u121 Z3039 121),Z929⟩,⟨(R u21 Z1133 21),(R u37 Z2291 37),(R u96 Z3308 96),(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u21 Z1456 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3704⟩,⟨(R u12 Z566 12),Z1782,Z2842,(R (R Z4107 u36 36) u100 100)⟩,⟨Z968,Z2046,(R u121 Z3132 121),Z968⟩,⟨Z1180,Z2369,Z3353,Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1527 96),Z2682,Z3818⟩,⟨(R u79 Z755 79),(R u101 Z1891 101),Z2889,Z4139⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u106 Z2156 106),(R Z3210 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1221,(R u79 Z2412 79),Z3495,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3606⟩,⟨Z455,(R u96 Z1586 96),Z2790,Z4018⟩,⟨Z898,(R u37 Z1960 37),(R u121 Z2940 121),Z898⟩,⟨(R u21 Z1083 21),Z2222,Z3296,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2579,Z3663⟩,⟨(R u12 Z521 12),(R u96 (R Z1653 u92 92) 96),Z2815,(R (R Z4053 u36 36) u100 100)⟩,⟨Z941,(R u101 Z2000 101),Z3095,Z941⟩,⟨(R u21 Z1143 21),(R u14 Z2333 14),Z3317,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1482 85),Z2639,Z3752⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),Z2852,(R (R Z4113 u36 36) u100 100)⟩,⟨Z972,(R Z2058 u100 100),(R u121 Z3144 121),Z972⟩,⟨Z1192,Z2383,Z3382,Z1192⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1539 96),Z2691,Z3824⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),Z2908,Z4146⟩,⟨(R Z1037 u92 92),(R (R u106 Z2167 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1037 u92 92)⟩,⟨(R u96 Z1226 96),Z2416,Z3501,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2486,Z3612⟩,⟨(R u14 Z465 14),(R u79 Z1591 79),Z2794,Z4026⟩,⟨(R Z906 u17 17),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122),(R Z906 u17 17)⟩,⟨(R u85 Z1107 85),(R u106 Z2261 106),(R u96 Z3300 96),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z113 u131 131),(R Z1388 u92 92),(R Z2589 u122 122),Z3670⟩,⟨(R Z538 u15 15),(R u96 (R Z1657 u92 92) 96),(R Z2829 u53 53),Z4058⟩,⟨Z953,Z2020,(R (R Z3102 u92 92) u122 122),Z953⟩,⟨(R u85 Z1157 85),(R u14 Z2345 14),Z3322,(R u85 Z1157 85)⟩⟩,⟨⟨Z173,Z1500,Z2644,Z3765⟩,⟨(R (R Z669 u69 69) u78 78),Z1811,Z2859,Z4129⟩,⟨(R Z985 u81 81),(R (R Z2086 u33 33) u42 42),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩,⟨(R Z1203 u32 32),Z2390,Z3425,(R Z1203 u32 32)⟩⟩,⟨⟨(R Z374 u136 136),Z1553,(R Z2699 u100 100),Z3868⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z1911 37),(R u57 Z2923 57),Z4153⟩,⟨(R u21 Z1046 21),Z2185,Z3246,(R u21 Z1046 21)⟩,⟨(R u57 Z1239 57),(R u79 Z2421 79),Z3519,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1256 u17 17),(R u79 Z2428 79),Z3545⟩,⟨(R u1 Z408 1),(R (R Z1577 u15 15) u32 32),Z2767,Z3908⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),(R u57 Z2928 57),(R u79 Z812 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1337 u92 92) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩,⟨(R u106 Z495 106),(R u79 Z1598 79),(R Z2802 u117 117),Z4034⟩,⟨Z924,(R u101 Z1986 101),(R u121 Z3036 121),Z924⟩,⟨Z1129,(R u37 Z2284 37),(R u96 Z3305 96),Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1393,Z2610,Z3696⟩,⟨(R u79 Z556 79),(R u106 Z1758 106),Z2839,(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z959 u17 17),(R Z2033 u36 36),(R u57 Z3112 57),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R u106 Z2361 106),Z3328,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1518,Z2677,Z3813⟩,⟨(R u14 Z690 14),(R u37 Z1879 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4134⟩,⟨Z995,(R u121 Z2106 121),(R Z3206 u122 122),Z995⟩,⟨(R u96 Z1217 96),(R Z2408 u15 15),Z3488,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3555⟩,⟨(R u65 Z434 65),(R u96 Z1583 96),(R Z2776 u53 53),Z3914⟩,⟨Z894,(R u101 Z1941 101),(R u121 Z2937 121),Z894⟩,⟨(R u21 Z1078 21),Z2219,Z3292,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1341,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩,⟨(R u12 Z515 12),(R u96 Z1642 96),Z2812,Z4046⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),(R u121 Z3040 121),(R Z930 u81 81)⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),(R u96 Z3309 96),(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u21 Z1458 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3706⟩,⟨(R u12 Z567 12),Z1785,Z2849,(R (R Z4110 u36 36) u100 100)⟩,⟨Z969,Z2051,(R u121 Z3137 121),Z969⟩,⟨Z1182,(R u106 Z2372 106),Z3359,Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1530 96),Z2684,Z3820⟩,⟨(R u79 Z756 79),(R u101 Z1895 101),Z2892,Z4140⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u106 Z2158 106),Z3211,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1222 96),Z2413,Z3496,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1293,Z2482,Z3608⟩,⟨Z459,(R u96 (R u79 Z1587 79) 96),Z2791,(R (R Z4022 u36 36) u100 100)⟩,⟨Z899,(R u37 Z1961 37),(R u121 Z2941 121),Z899⟩,⟨(R u21 Z1085 21),(R u106 Z2250 106),(R u96 Z3297 96),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2580,Z3665⟩,⟨(R u12 Z522 12),(R u96 (R Z1654 u92 92) 96),Z2823,Z4055⟩,⟨Z943,Z2009,(R Z3099 u122 122),Z943⟩,⟨(R u21 Z1144 21),(R u14 Z2339 14),Z3318,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1488 85),Z2641,Z3755⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1808,(R Z2853 u117 117),Z4124⟩,⟨Z980,(R Z2060 u100 100),(R u121 Z3150 121),Z980⟩,⟨Z1194,Z2385,Z3384,Z1194⟩⟩,⟨⟨Z353,(R u96 Z1541 96),(R Z2694 u100 100),Z3825⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),Z2909,Z4147⟩,⟨(R Z1040 u92 92),(R (R u106 Z2168 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1040 u92 92)⟩,⟨(R u96 Z1228 96),(R u79 Z2417 79),Z3503,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2487,Z3613⟩,⟨(R u14 (R u12 Z470 12) 14),Z1592,Z2796,Z4027⟩,⟨(R Z908 u17 17),(R u37 Z1972 37),(R u121 Z3026 121),(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),(R (R Z2274 u76 76) u100 100),Z3301,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),(R Z2591 u122 122),Z3689⟩,⟨(R u79 Z550 79),(R u96 (R Z1658 u92 92) 96),(R Z2830 u53 53),Z4061⟩,⟨Z954,Z2021,(R (R Z3104 u92 92) u122 122),Z954⟩,⟨(R u85 Z1158 85),(R u14 Z2349 14),Z3323,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u14 Z1506 14),Z2645,Z3767⟩,⟨(R u14 Z683 14),(R (R Z1813 u97 97) u100 100),Z2862,Z4130⟩,⟨(R Z988 u81 81),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z988 u81 81)⟩,⟨(R Z1206 u32 32),Z2394,Z3427,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z375 u136 136),Z1566,Z2753,Z3900⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 Z1912 37),(R u57 Z2924 57),Z4163⟩,⟨(R u21 Z1050 21),Z2188,Z3252,(R u21 Z1050 21)⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3521,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1265 121),Z2435,Z3546⟩,⟨(R u1 Z414 1),(R (R Z1578 u15 15) u32 32),Z2768,Z3909⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u96 (R u79 Z813 79) 96)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2205,Z3262,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1338 u92 92) u122 122),Z2541,Z3642⟩,⟨(R u106 Z505 106),(R u79 Z1599 79),(R Z2803 u117 117),(R (R Z4038 u36 36) u100 100)⟩,⟨Z925,(R u101 Z1987 101),(R u121 Z3037 121),Z925⟩,⟨(R u21 Z1130 21),(R u37 Z2287 37),(R u96 Z3306 96),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2613,Z3697⟩,⟨(R u79 Z557 79),(R (R Z1761 u97 97) u100 100),Z2840,(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z962 u17 17),(R Z2034 u36 36),(R u57 Z3117 57),(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),(R u106 Z2366 106),Z3351,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u14 Z1519 14),Z2678,Z3816⟩,⟨(R (R u14 Z693 14) u142 142),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4137⟩,⟨Z1001,(R u106 Z2152 106),(R Z3207 u122 122),Z1001⟩,⟨Z1218,Z2409,Z3489,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1277 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3557⟩,⟨(R u65 Z443 65),(R u96 Z1584 96),(R Z2777 u53 53),Z3917⟩,⟨Z896,Z1958,(R u121 Z2938 121),Z896⟩,⟨(R u21 Z1080 21),Z2220,Z3293,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩,⟨(R u12 Z516 12),(R u96 Z1646 96),Z2813,Z4048⟩,⟨(R Z932 u81 81),(R u101 Z1997 101),(R u121 Z3041 121),(R Z932 u81 81)⟩,⟨(R u21 Z1141 21),Z2329,(R u96 Z3310 96),(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1462 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3749⟩,⟨(R u12 Z576 12),(R (R Z1786 u33 33) u36 36),Z2850,(R (R Z4111 u36 36) u100 100)⟩,⟨Z970,Z2052,(R u121 Z3138 121),Z970⟩,⟨Z1188,(R Z2379 u78 78),Z3373,Z1188⟩⟩,⟨⟨(R u79 Z335 79),Z1533,Z2686,Z3821⟩,⟨(R u79 Z757 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2906,Z4141⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R u106 Z2164 106) u122 122),Z3226,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),Z2414,Z3498,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2484,Z3610⟩,⟨(R u14 (R u12 Z460 12) 14),(R u96 Z1588 96),Z2792,Z4024⟩,⟨Z903,(R u37 Z1969 37),(R u121 Z2943 121),Z903⟩,⟨(R u85 Z1103 85),(R u106 Z2252 106),Z3298,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2586,Z3666⟩,⟨Z528,(R u96 (R Z1655 u92 92) 96),Z2824,Z4056⟩,⟨Z944,Z2011,(R (R Z3100 u92 92) u122 122),Z944⟩,⟨(R Z1154 u151 151),Z2343,Z3319,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1490 85),Z2642,Z3756⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1809,(R Z2855 u117 117),Z4125⟩,⟨Z981,(R u57 Z2076 57),(R Z3155 u117 117),Z981⟩,⟨Z1195,Z2387,Z3422,Z1195⟩⟩,⟨⟨Z365,Z1544,(R Z2696 u100 100),Z3854⟩,⟨(R u79 Z776 79),(R u37 Z1908 37),Z2910,Z4150⟩,⟨(R Z1041 u92 92),(R (R u106 Z2169 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1041 u92 92)⟩,⟨Z1231,(R u79 Z2418 79),Z3505,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1319,(R u57 Z2490 57),Z3632⟩,⟨(R u14 (R u12 Z471 12) 14),(R u79 Z1595 79),Z2797,Z4030⟩,⟨Z920,(R u37 Z1974 37),(R u121 Z3027 121),Z920⟩,⟨(R u85 Z1110 85),Z2276,Z3302,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1390 u92 92),(R Z2592 u122 122),Z3690⟩,⟨(R u79 Z551 79),Z1712,(R Z2832 u53 53),Z4062⟩,⟨Z956,Z2025,Z3105,Z956⟩,⟨(R u85 Z1159 85),(R Z2350 u42 42),Z3325,(R u85 Z1159 85)⟩⟩,⟨⟨(R u14 Z262 14),Z1507,Z2646,Z3774⟩,⟨(R u14 Z684 14),(R (R Z1814 u97 97) u100 100),Z2869,Z4131⟩,⟨Z989,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z989⟩,⟨(R u96 Z1213 96),Z2399,Z3428,(R u96 Z1213 96)⟩⟩,⟨⟨Z401,Z1571,Z2764,Z3901⟩,⟨(R u14 Z792 14),(R u37 Z1913 37),(R u57 Z2925 57),Z4164⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1245 57),Z2425,Z3522,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),Z2437,Z3547⟩,⟨(R u1 Z415 1),(R u96 Z1580 96),Z2770,Z3910⟩,⟨(R u96 Z823 96),(R u101 Z1939 101),(R u121 Z2935 121),(R u96 Z823 96)⟩,⟨Z1076,Z2217,Z3263,Z1076⟩⟩,⟨⟨(R u65 Z71 65),(R Z1339 u122 122),Z2548,Z3644⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1635 96),Z2806,Z4040⟩,⟨Z927,(R u101 Z1988 101),(R u121 Z3038 121),Z927⟩,⟨(R u21 Z1131 21),(R u37 Z2290 37),Z3307,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3703⟩,⟨Z558,Z1765,Z2841,(R (R Z4106 u36 36) u100 100)⟩,⟨Z967,Z2045,(R u57 Z3118 57),Z967⟩,⟨(R u85 Z1171 85),(R u106 Z2367 106),Z3352,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1520 14),Z2680,Z3817⟩,⟨(R (R u14 Z696 14) u142 142),(R u101 Z1889 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4138⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u106 Z2154 106),(R Z3209 u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1219 96),Z2411,Z3491,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1282 u81 81),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩,⟨(R u65 Z446 65),(R u96 (R u79 Z1585 79) 96),(R Z2778 u53 53),Z4017⟩,⟨Z897,(R u37 Z1959 37),(R u121 Z2939 121),Z897⟩,⟨(R u21 Z1081 21),Z2221,(R u96 Z3294 96),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩,⟨(R u12 Z520 12),(R u96 Z1652 96),Z2814,Z4049⟩,⟨Z936,(R u101 Z1998 101),Z3052,Z936⟩,⟨(R u21 Z1142 21),Z2332,Z3311,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1475 85),Z2630,Z3750⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1787 u33 33) u36 36),Z2851,(R (R Z4112 u36 36) u100 100)⟩,⟨Z971,Z2057,(R u121 Z3143 121),Z971⟩,⟨Z1189,Z2382,Z3378,Z1189⟩⟩,⟨⟨Z336,(R u96 Z1537 96),Z2688,Z3823⟩,⟨(R u79 Z759 79),Z1905,Z2907,Z4144⟩,⟨(R Z1036 u92 92),(R (R u106 Z2166 106) u122 122),Z3231,(R Z1036 u92 92)⟩,⟨(R u96 Z1225 96),(R u79 Z2415 79),Z3500,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2485,Z3611⟩,⟨(R u12 Z462 12),(R u96 (R u79 Z1589 79) 96),Z2793,Z4025⟩,⟨(R Z904 u17 17),(R u37 Z1970 37),(R u121 Z2944 121),(R Z904 u17 17)⟩,⟨(R u85 Z1106 85),Z2255,(R u96 Z3299 96),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1381,(R Z2588 u122 122),Z3668⟩,⟨Z532,(R u96 Z1656 96),(R Z2827 u53 53),Z4057⟩,⟨Z945,Z2019,(R (R Z3101 u92 92) u122 122),Z945⟩,⟨(R u85 Z1156 85),(R u14 Z2344 14),Z3321,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1493 85),Z2643,Z3757⟩,⟨(R (R Z644 u5 5) u15 15),Z1810,(R Z2856 u117 117),Z4126⟩,⟨Z982,(R u57 Z2080 57),Z3158,Z982⟩,⟨Z1201,Z2388,Z3424,Z1201⟩⟩,⟨⟨Z366,(R Z1551 u78 78),(R Z2698 u100 100),Z3866⟩,⟨Z777,(R u37 Z1910 37),Z2911,Z4152⟩,⟨(R u21 Z1044 21),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨Z1235,Z2420,Z3517,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1322,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3633⟩,⟨(R u12 Z473 12),(R u79 Z1596 79),Z2798,Z4032⟩,⟨Z922,(R Z1983 u167 167),(R u121 Z3028 121),Z922⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),(R u96 Z3303 96),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1391 u92 92),(R Z2593 u122 122),Z3691⟩,⟨Z554,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2837,Z4063⟩,⟨(R Z957 u17 17),Z2026,(R u57 Z3106 57),(R Z957 u17 17)⟩,⟨(R u85 Z1166 85),(R u106 Z2356 106),Z3326,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1510 14),Z2674,Z3810⟩,⟨(R u14 Z688 14),(R u37 Z1873 37),Z2875,Z4132⟩,⟨Z990,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z990⟩,⟨Z1214,(R Z2404 u15 15),Z3430,Z1214⟩⟩,⟨⟨Z403,(R (R Z1574 u15 15) u32 32),Z2765,Z3902⟩,⟨(R u12 Z795 12),(R u101 Z1932 101),(R u57 Z2926 57),Z4165⟩,⟨(R u85 Z1060 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3259,(R u85 Z1060 85)⟩,⟨(R u57 Z1248 57),(R u79 Z2426 79),Z3524,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

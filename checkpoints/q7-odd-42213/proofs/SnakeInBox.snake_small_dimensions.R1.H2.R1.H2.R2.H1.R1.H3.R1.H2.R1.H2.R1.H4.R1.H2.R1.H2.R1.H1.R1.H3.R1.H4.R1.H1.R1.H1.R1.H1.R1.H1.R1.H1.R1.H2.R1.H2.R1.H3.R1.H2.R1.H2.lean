import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 127008023109831) (lf 15906676941)) (node (node (lf 110511187370117) (lf 2031651) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 14966972559) (lf 1720444884026638398)) (node (node (lf 47832446984199) (lf 2031683) (lf 47832446984199) (lf 47832446984199)) (lf 12282405017) (lf 1117015867454455960) (lf 3424553)) (node (lf 999903581216882830) (lf 12953575599) (lf 55531981545509) (lf 3424597))) (node (node (node (lf 11074084997) (lf 16644177936) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 12101532530700077006856) (lf 140203773452495)) (node (node (lf 25839664226311) (lf 16644374568) (lf 25839664226311) (lf 25839664226311)) (lf 8781505959783715618958) (lf 14027448465) (lf 17248821441)) (node (node (lf 14429905047) (lf 125359358771296) (lf 14429905047) (lf 14429905047)) (lf 16711491737) (lf 1826911) (lf 3309875)) (node (lf 15100813469) (lf 1441187619047702576) (lf 61029808136231) (lf 3408225))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 1925327) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686313) (lf 5839151123) (lf 3383707)) (node (node (lf 12550643867) (lf 2031851) (lf 12550643867) (lf 12550643867)) (lf 4362575931) (lf 140202833862863) (lf 3277119)) (node (lf 123708011454609) (lf 5167980613) (lf 57731273269289) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 14832738445) (lf 1040507)) (node (node (lf 434195) (lf 125357211287616) (lf 434195) (lf 434195)) (lf 1482917) (lf 118761685827734) (lf 3522841)) (node (lf 10805797015) (lf 106115557138589) (lf 1585320401457250336) (lf 3408201)) (node (lf 88255274378863047984037892) (lf 47834058006599) (lf 16712016073) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 8486466154191170060422) (lf 1067481769849749676)) (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 53331750412361) (lf 140754602934462)) (node (node (lf 10268893331) (lf 117661166649416) (lf 10268893331) (lf 10268893331)) (lf 12282306713) (lf 6376087579) (lf 3162411)) (node (lf 53328528777241) (lf 140200551866551) (lf 13134568226422340206660) (lf 3359063))) (node (node (node (lf 882795696314450053) (lf 92369177608216) (lf 882795696314450053) (lf 882795696314450053)) (lf 57727649128487) (lf 7969930299079227113608) (lf 16040960177)) (node (node (lf 13892722831) (lf 12080144436) (lf 13892722831) (lf 13892722831)) (lf 35737416622097) (lf 15101206733) (lf 3195139)) (node (node (lf 1677910025) (lf 16644833376) (lf 1677910025) (lf 1677910025)) (lf 1531963) (lf 69825498701911) (lf 3473717)) (node (lf 12953329809) (lf 1441187618913386528) (lf 13208364209916567142438) (lf 3539297))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 1679437) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 52232641372183) (lf 3293455)) (node (lf 12550627475) (lf 4362575925) (lf 14967070935) (lf 3440961)) (node (lf 811043) (lf 55530236715013) (lf 15638257893) (lf 3228009))) (node (node (node (lf 79791760533807327459983364) (lf 12885426211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 5436465223) (lf 8523833403)) (node (node (lf 434201) (lf 16644571200) (lf 434201) (lf 434201)) (lf 34638307581975) (lf 136904298930391) (lf 3326235)) (node (lf 10403111055) (lf 1564735) (lf 123709890961617) (lf 3539273)) (node (lf 99517145063557) (lf 56629748359175) (lf 9150634525732254580904) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 57729259987013) (lf 13503584176538450182222)) (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 53331750395921) (lf 141304358969569)) (node (node (lf 14429659287) (lf 16644636744) (lf 14429659287) (lf 14429659287)) (lf 12953493657) (lf 122060556427418) (lf 3309867)) (node (lf 53328528744465) (lf 17114325175) (lf 13134568226422339960868) (lf 3490135))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 8560262142083443753096) (lf 17248886961)) (node (node (lf 927837190414786694) (lf 123157382692916) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 123709085524113) (lf 3260675)) (node (node (lf 10268893321) (lf 15772450916) (lf 10268893321) (lf 10268893321)) (lf 94905178124558541550665754) (lf 12913153249393756520526) (lf 3408183)) (node (lf 106113677893785) (lf 1597507) (lf 130857454854342) (lf 3375461))) (node (node (node (lf 22541666164743) (lf 109961632350236) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 5167947789) (lf 1876149)) (node (node (lf 1204243) (lf 15772074038) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 1540282755446259734) (lf 3211543)) (node (lf 4093878299) (lf 4094074925) (lf 17114587351) (lf 3547567)) (node (lf 29140078370853) (lf 125907840344261) (lf 15638257865) (lf 3244397))) (node (node (node (lf 110510650499207) (lf 13422362659) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 7449731143) (lf 25502367804)) (node (node (lf 10182836931263069306884) (lf 14362894422) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1396149973036613654) (lf 136903762043033) (lf 3178789)) (node (lf 14966546575) (lf 69823350956087) (lf 9445746397716005126304) (lf 3293515)) (node (lf 6641602578041397330052) (lf 98530627489893313900199942) (lf 876643) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447522) (lf 12101532530700077023300) (lf 16040911055)) (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 123709085573321) (lf 141304358772929)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 16711590041) (lf 123160135155868) (lf 3244337)) (node (lf 10625756950164750401552) (lf 35738356260913) (lf 57731273482279) (lf 3490139))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 11342766245) (lf 1679555) (lf 1153052362329948336)) (node (node (lf 44533509529617) (lf 15772057652) (lf 44533509529617) (lf 44533509529617)) (lf 11879702697) (lf 712787) (lf 3416479)) (node (node (lf 972865490711134344) (lf 15772467302) (lf 972865490711134344) (lf 972865490711134344)) (lf 104466222637210) (lf 15101321435) (lf 3522871)) (node (lf 123708011454621) (lf 811075) (lf 1071984270166769830) (lf 3506533))) (node (node (node (lf 22541666164741) (lf 15771861020) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14832738501) (lf 2040041)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 122609976533143) (lf 3408153)) (node (lf 990879889489084556) (lf 106115557187765) (lf 53332689952801) (lf 3211591)) (node (lf 55528088969221) (lf 1026932878649893058) (lf 128108608430249) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 15301640227) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 14027448463) (lf 69826438225983)) (node (node (lf 30238247673863) (lf 15435874371) (lf 30238247673863) (lf 30238247673863)) (lf 12282290327) (lf 136903761928345) (lf 3211559)) (node (lf 999887088542466190) (lf 11732696719620923932718) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 25841275035655) (lf 127007486189767) (lf 1941613) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 30239724199943) (lf 127008023044231) (lf 15906676909)) (node (node (lf 110512261111941) (lf 2031779) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 16040714383) (lf 14093884496544365527102)) (node (node (lf 10256632912558071889926) (lf 2031811) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16711606453) (lf 1794139) (lf 3457321)) (node (lf 1318945) (lf 140200686117039) (lf 59930430971973) (lf 3473749))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 119310502125765) (lf 140203773452463)) (node (node (lf 1216014783430647814) (lf 139649252048936) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1450033) (lf 123709085556937) (lf 1157564758855778496)) (node (node (lf 118209782145159) (lf 126458870415456) (lf 118209782145159) (lf 118209782145159)) (lf 864791196094234776) (lf 53332690034775) (lf 3375413)) (node (lf 10805780625) (lf 1441187619047702560) (lf 13208364209916567371846) (lf 3440993))) (node (node (node (lf 13355835527) (lf 16644243480) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 1794243) (lf 1007667)) (node (node (lf 114909770817679) (lf 13087719478) (lf 114909770817679) (lf 114909770817679)) (lf 12953460909) (lf 22817685572) (lf 3178761)) (node (node (lf 14698127515) (lf 17046683755) (lf 14698127515) (lf 14698127515)) (lf 4094124085) (lf 15101321423) (lf 3350935)) (node (lf 303139) (lf 55530505183301) (lf 57731139051561) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 3020201997) (lf 15906480269) (lf 1007707)) (node (node (lf 3557007385) (lf 126456722931776) (lf 3557007385) (lf 3557007385)) (lf 1499191) (lf 999917878962077846) (lf 3195163)) (node (lf 12819112091) (lf 106115557073053) (lf 193520556703776) (lf 3424585)) (node (lf 88255274414894044026257412) (lf 56630151028807) (lf 16712016041) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 4228243471) (lf 53331750412305) (lf 1153061708313116862)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 16711606441) (lf 12765696389844703002650) (lf 3195179)) (node (lf 35736342732817) (lf 17114325179) (lf 13134568226422340206628) (lf 3408215))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 57727112224777) (lf 8560226109437932765320) (lf 16040927409)) (node (node (lf 11745222791) (lf 13087703092) (lf 11745222791) (lf 11745222791)) (lf 35737416605737) (lf 123709085556881) (lf 3219847)) (node (node (lf 2214797321) (lf 139653010145376) (lf 2214797321) (lf 2214797321)) (lf 4228358203) (lf 69825498701903) (lf 3506485)) (node (lf 15100813457) (lf 12953575601) (lf 13208364209366475784230) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 5436448837) (lf 1666398938913718322)) (node (node (lf 7674638256168252850316) (lf 125356540198966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460881) (lf 1540282755446358086) (lf 3522833)) (node (lf 14698111123) (lf 35738221912093) (lf 17114587355) (lf 3473729)) (node (lf 1351843) (lf 6778626117) (lf 136904835916005) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 12886237248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 6376005711) (lf 8255283261)) (node (node (lf 237573) (lf 139650862661696) (lf 237573) (lf 237573)) (lf 1396149973036711974) (lf 123709622509721) (lf 3211553)) (node (lf 12819062935) (lf 35738356244535) (lf 9445746397716005191888) (lf 3162443)) (node (lf 125905424130181) (lf 56630687948871) (lf 1925227) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 85771570872336) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 57729796874311) (lf 13503516619794991923246)) (node (node (lf 112710479126669) (lf 109962437656616) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 53331750363153) (lf 141304358969537)) (node (node (lf 118207768879239) (lf 139651399532616) (lf 118207768879239) (lf 118207768879239)) (lf 16711688373) (lf 123709890977949) (lf 3326251)) (node (lf 53330676293657) (lf 17114325167) (lf 15638241477) (lf 3539287))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 10920940888539839889416) (lf 745549) (lf 1153052362330144976)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 14027399313) (lf 3293443)) (node (node (lf 119307280507017) (lf 16644866148) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 12913288357382577635406) (lf 3424567)) (node (lf 123705863938201) (lf 565315) (lf 130857454854310) (lf 3391845))) (node (node (node (lf 40133852209159) (lf 123155772080156) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 14027432133) (lf 16644866228)) (node (node (lf 188435) (lf 16644489270) (lf 188435) (lf 188435)) (lf 3959873587) (lf 12617996332616565440534) (lf 3227927)) (node (lf 121506840682651) (lf 4094074909) (lf 17114587343) (lf 3178821)) (node (lf 55528357437477) (lf 112713432342661) (lf 15638257833) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 7449862223) (lf 208915397443644)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 136904298930377) (lf 3227941)) (node (lf 14966841499) (lf 69823350956079) (lf 9445746397715736690848) (lf 3342667)) (node (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 1007723) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 105562780467216) (lf 303109) (lf 303109)) (lf 8486285992611741450374) (lf 12101424440460528091144) (lf 16040911023)) (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 14027448521) (lf 17249018081)) (node (node (lf 118209782145171) (lf 15772336214) (lf 118209782145171) (lf 118209782145171)) (lf 12953395353) (lf 1008927827197264028) (lf 3309873)) (node (lf 10805813401) (lf 35738356260897) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 1794253) (lf 1153052362061512880)) (node (node (lf 82208726765350394861289480) (lf 16644472884) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12953460911) (lf 745555) (lf 3449251)) (node (node (lf 1270046982634954770) (lf 16644882534) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1548349) (lf 123710025162959) (lf 3359035)) (node (lf 106113677861009) (lf 1614019) (lf 1908841) (lf 3539301))) (node (node (node (lf 40133852209157) (lf 16644276252) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 15906480325) (lf 2040025)) (node (node (lf 10335994003) (lf 109964048269376) (lf 10335994003) (lf 10335994003)) (lf 4094074931) (lf 122060287959238) (lf 3424537)) (node (lf 990895282853224602) (lf 106115557187741) (lf 193520556818512) (lf 3227975)) (node (lf 55528894341157) (lf 918844288368394372) (lf 16712016101) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 15302156388) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 14966972615) (lf 1720444884832075870)) (node (node (lf 47830433718279) (lf 15436636262) (lf 47830433718279) (lf 47830433718279)) (lf 104465886920854) (lf 1117015867454570696) (lf 3309863)) (node (lf 999903581619568790) (lf 11732696719070832541742) (lf 1876069) (lf 3342673)) (node (lf 56628003282983) (lf 127008023060679) (lf 7315693645) (lf 3441021))))) (node (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 92919001391241) (lf 17046683683) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 8781650092566125265038) (lf 140754603065566)) (node (node (lf 10256777027746147745798) (lf 17046683715) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12953510041) (lf 6376087635) (lf 3506473)) (node (lf 18143888220177) (lf 17114341567) (lf 59930430971941) (lf 3490133))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 119311039013063) (lf 9372022478413690945710)) (node (node (lf 9731956871) (lf 100067638165556) (lf 9731956871) (lf 9731956871)) (lf 35737416622121) (lf 14027432137) (lf 3162371)) (node (node (lf 1253401) (lf 15033262176) (lf 1253401) (lf 1253401)) (lf 1116998272919437480) (lf 69825498701915) (lf 3391797)) (node (lf 12953329817) (lf 11806208975238779502624) (lf 13208364209916567371814) (lf 3490145))) (node (node (node (lf 11208417415) (lf 139648178307096) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 1925339) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 109963377180726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 1761367) (lf 3211529)) (node (node (lf 120407060603027) (lf 17047576702) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 17114603743) (lf 3375425)) (node (lf 319523) (lf 6778593349) (lf 1621353597059760168) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 8707854109071898083468) (lf 1007675)) (node (node (lf 237593) (lf 12885778496) (lf 237593) (lf 237593)) (lf 34638307680295) (lf 122060220711062) (lf 3244315)) (node (lf 10805764239) (lf 103915996946589) (lf 123710025212121) (lf 3457353)) (node (lf 95119098552453) (lf 56630687899719) (lf 15638012073) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1646665) (lf 69826438291535)) (node (node (lf 7379454317793297612932) (lf 105564391079976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449600047) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 10268893319) (lf 126457259802696) (lf 10268893319) (lf 10268893319)) (lf 16711606425) (lf 14967087323) (lf 3244331)) (node (lf 53330676293661) (lf 12819292335) (lf 13134550210374361710628) (lf 3424599))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 57727649128457) (lf 8560262138234951729288) (lf 17248936145)) (node (node (lf 13892706439) (lf 109963242962996) (lf 13892706439) (lf 13892706439)) (lf 26941055115281) (lf 14027432081) (lf 3227907)) (node (node (lf 1261025489527685128) (lf 126459138850916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228341811) (lf 69825364451415) (lf 3522869)) (node (lf 15101075617) (lf 12953559217) (lf 128108608413863) (lf 3309923))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 7315529805) (lf 2040037)) (node (node (lf 7674638256168252850312) (lf 126456051843126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 1540282755446358038) (lf 3178773)) (node (lf 981886983818403986) (lf 4362575917) (lf 140202699579599) (lf 3506497)) (node (lf 1368227) (lf 6778560517) (lf 128108608659625) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 7449747535) (lf 25502367852)) (node (node (lf 434205) (lf 13422362691) (lf 434205) (lf 434205)) (lf 1396149973036711958) (lf 136903762043081) (lf 3244321)) (node (lf 14966546583) (lf 69823350956091) (lf 8302034753247350751392) (lf 3195211)) (node (lf 99517413499013) (lf 56630151012359) (lf 893035) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 44535120453641) (lf 13503584176538449985582)) (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 12396576851988690042896) (lf 17249067233)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 12148088985) (lf 123709890863261) (lf 3359023)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 1062977070777794724) (lf 3359067))) (node (node (node (lf 4764917767) (lf 109961363914776) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 1153052362330144944)) (node (node (lf 26940249612297) (lf 126455917625396) (lf 26940249612297) (lf 26940249612297)) (lf 11215908654132681342992) (lf 15101206673) (lf 3326211)) (node (node (lf 14563877015) (lf 139653278580836) (lf 14563877015) (lf 14563877015)) (lf 12685107355) (lf 123710025195735) (lf 3473719)) (node (lf 106113677893777) (lf 581699) (lf 1071984270166769830) (lf 3424613))) (node (node (node (lf 40134925950983) (lf 125354795368476) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 14832771277) (lf 17249018073)) (node (node (lf 221203) (lf 139650191573046) (lf 221203) (lf 221203)) (lf 3691405331) (lf 122610110881943) (lf 3277079)) (node (lf 103914386186381) (lf 4094009373) (lf 9371954918371161194702) (lf 3227973)) (node (lf 29139809902597) (lf 125907571875973) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 14362632278) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 14027448519) (lf 25502253116)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 12819292327) (lf 123709622395033) (lf 3309861)) (node (lf 14966841487) (lf 69823216705591) (lf 9445746396616225063072) (lf 3178833)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 1941739) (lf 3375485)))) (node (node (node (node (lf 565253) (lf 123154966773776) (lf 565253) (lf 565253)) (lf 8486322021408760414342) (lf 12101532526851584983048) (lf 17114718415)) (node (node (lf 918828891648401540) (lf 11275165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 114912858284177) (lf 17249018049)) (node (node (lf 12282159239) (lf 16644751446) (lf 12282159239) (lf 12282159239)) (lf 16711688361) (lf 121510666272924) (lf 3326257)) (node (lf 10805813393) (lf 35738356162593) (lf 61029942616103) (lf 3318163))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 1925325) (lf 1153051262549885104)) (node (node (lf 82209907429036952849072140) (lf 139650057355316) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702673) (lf 679955) (lf 3514795)) (node (node (lf 1270064574820999186) (lf 139653412798566) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738222026805) (lf 140202833862871) (lf 3391803)) (node (lf 123705863905425) (lf 1630403) (lf 57731273498697) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 13758931085) (lf 17249018073)) (node (node (lf 1946361875) (lf 117660629778496) (lf 1946361875) (lf 1946361875)) (lf 4094074917) (lf 999917878962077846) (lf 3473689)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 193520556818464) (lf 3342663)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 15638241481) (lf 3309935))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 16040714439) (lf 1720444884832075838)) (node (node (lf 47832447000599) (lf 876611) (lf 47832447000599) (lf 47832447000599)) (lf 12953510069) (lf 1117015867454570648) (lf 3375401)) (node (lf 999903581619568782) (lf 12953575611) (lf 59930162520133) (lf 3375445)) (node (lf 30239321546759) (lf 118210990497927) (lf 7315693613) (lf 3473789))))) (node (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 8486430125394151096454) (lf 130307497500845)) (node (node (lf 110511187435657) (lf 17046986878) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 1712209) (lf 140754603065534)) (node (node (lf 10256777044238822162438) (lf 17047249022) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16711688375) (lf 8255168603) (lf 3522857)) (node (lf 35736342732825) (lf 12819325111) (lf 59930162274341) (lf 3539285))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 8560262142083443769540) (lf 17248936173)) (node (node (lf 11745239183) (lf 105565196386356) (lf 11745239183) (lf 11745239183)) (lf 26941189333009) (lf 114912724066449) (lf 3187075)) (node (node (lf 2214797335) (lf 15772418144) (lf 2214797335) (lf 2214797335)) (lf 1116998272919339160) (lf 53332690001999) (lf 3424565)) (node (lf 15100813465) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3514795))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 1053962173398220994) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 117659958689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460905) (lf 47834326425623) (lf 3244303)) (node (node (lf 120409073885339) (lf 17047683198) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977645) (lf 140202699612375) (lf 3408193)) (node (lf 417827) (lf 4899512325) (lf 1621353597059530792) (lf 3539303))) (node (node (node (lf 79790579942186610048679940) (lf 12215148598) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 1695823) (lf 8523833435)) (node (node (lf 204805) (lf 15772155968) (lf 204805) (lf 204805)) (lf 34638307680279) (lf 123709622509769) (lf 3293467)) (node (lf 12819112087) (lf 864795044787683500) (lf 141302345490653) (lf 3490121)) (node (lf 125905692598437) (lf 47833655336967) (lf 136904835670185) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 44535388905489) (lf 17249067257)) (node (node (lf 12282175639) (lf 15772221512) (lf 12282175639) (lf 12282175639)) (lf 12953493673) (lf 14832853147) (lf 3260715)) (node (lf 35736342700049) (lf 140200551833775) (lf 13134568224772871192612) (lf 3473751))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 8560262142083443769480) (lf 17248886993)) (node (node (lf 13892968591) (lf 117659824472116) (lf 13892968591) (lf 13892968591)) (lf 35737416605713) (lf 15101206729) (lf 3252619)) (node (node (lf 10805780631) (lf 15301697636) (lf 10805780631) (lf 10805780631)) (lf 8254906427) (lf 69825364418639) (lf 3359031)) (node (lf 88521223381137) (lf 9445602264933595480224) (lf 131407143297191) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 1925293) (lf 7315497029) (lf 2039989)) (node (node (lf 7674638256168252833928) (lf 12214689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 1540278906820018198) (lf 3227925)) (node (lf 1286173) (lf 4362575901) (lf 14967038159) (lf 3522881)) (node (lf 1351717) (lf 97926681079912863791333380) (lf 16712016103) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 1335363) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 6375989319) (lf 208915397443644)) (node (node (lf 434181) (lf 14362001475) (lf 434181) (lf 434181)) (lf 1396146124410372118) (lf 119311441666201) (lf 3293473)) (node (lf 12819062927) (lf 35738356211759) (lf 9445746397716005191840) (lf 3244363)) (node (lf 125905692565637) (lf 56630687883271) (lf 909419) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 98965710602256) (lf 73733) (lf 73733)) (lf 6715398561535624495238) (lf 44535120437257) (lf 17114718439)) (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 12396644407632502292496) (lf 17249067201)) (node (node (lf 12282159251) (lf 125358687682646) (lf 12282159251) (lf 12282159251)) (lf 16711590057) (lf 123160135155916) (lf 3178801)) (node (lf 10625612834976674545680) (lf 1581121) (lf 1892455) (lf 3391835))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331913224) (lf 1695949) (lf 1071986469257216176)) (node (node (lf 44533509398537) (lf 12080472116) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 14563877001) (lf 15435915366) (lf 14563877001) (lf 14563877001)) (lf 12819325083) (lf 140202833862875) (lf 3506487)) (node (lf 123705863938193) (lf 680003) (lf 127558852591782) (lf 3457381))) (node (node (node (lf 22541129293829) (lf 126454307012636) (lf 22541129293829) (lf 22541129293829)) (lf 1053944579064430754) (lf 15906513101) (lf 2105593)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 119311441649815) (lf 3375385)) (node (lf 846764701413228684) (lf 95507501207548606221221916) (lf 1843297) (lf 3293509)) (node (lf 55528894308389) (lf 125907840311429) (lf 136904835915945) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 15033172003) (lf 110512261111943) (lf 110512261111943)) (lf 12684992653) (lf 14966989007) (lf 2089087)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 12819292311) (lf 136904298930329) (lf 3326245)) (node (lf 855771900466610318) (lf 69823216672815) (lf 6913040483) (lf 3211601)) (node (lf 30239724216359) (lf 118211393167559) (lf 1958123) (lf 3391869)))) (node (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 12101532530700077023240) (lf 17114718383)) (node (node (lf 1171471) (lf 15771959336) (lf 1171471) (lf 1171471)) (lf 16040452239) (lf 15101206735) (lf 141303956119745)) (node (node (lf 14429642887) (lf 139652339056726) (lf 14429642887) (lf 14429642887)) (lf 16711688345) (lf 123160135041180) (lf 3227955)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 57731273252903) (lf 3375457))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 1794255) (lf 1007715)) (node (node (lf 82209907429036952849072136) (lf 105565330604086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 6107619411) (lf 3547567)) (node (node (lf 10537361555) (lf 2031723) (lf 10537361555) (lf 10537361555)) (lf 35738222026781) (lf 15101321431) (lf 3178813)) (node (lf 123708011454617) (lf 1613893) (lf 57731273498665) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 15906611405) (lf 16712016089)) (node (node (lf 204819) (lf 123158187999296) (lf 204819) (lf 204819)) (lf 1387141674136125476) (lf 122060287959190) (lf 3490073)) (node (lf 990895282853224588) (lf 106115557138605) (lf 1585320401457250336) (lf 3375433)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 15638241449) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 15436374118) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 13893165199) (lf 1720444884831944766)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 12282405033) (lf 1117012018962432152) (lf 3408169)) (node (lf 999903581619536014) (lf 140200686117051) (lf 59930162520101) (lf 3391829)) (node (lf 56628540153895) (lf 127007083520135) (lf 13429720636300764741676) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a4a4c3e50995 0x19fa4a5c3eb0a4e 0x12e4266494d8cc2 0x9c41398156929f) (w 0x19b432084c292a3 0xdfc1c1825692a7 0xe0e320867e86ff 0x1eca34cc6990ae9)) (q (w 0x1e2426849558ff2 0x255e09686d70d82 0x1e224acc54d09b5 0x25763af895b900a) (w 0x1fda4afc8050e5d 0x258e3d089618ff2 0x259e2ae89658cda 0x16400049698bf6))) (q (q (w 0xa7c058496b80a2 0x25be4ad86d692db 0x19fc4b8c64305d9 0x1af4404873712e7) (w 0x25d63c687910d76 0x25de2a18539088d 0x137a4bcc6490999 0x2014401497b8222)) (q (w 0x55a4bfc7f512fb 0xfdc26e4981827e 0xbd410f49838a76 0xc844464985852e) (w 0xe0412b498791d2 0x15dc2d1437d86fa 0x13e427b890a9313 0x24a427a89109217)))) (q (q (q (w 0x13cc41c490b9216 0x242e4858843106a 0x262e3c488050ef9 0x261a4c6c7f90e8d) (w 0x187c150498f863e 0x26463f9876c8543 0x261c4c7831b1141 0x261e402879e8637)) (q (w 0x1f8c325498f9006 0xc6445047e38d82 0xe4c12b4315862a 0x26563f787269327) (w 0x1e3a4cbc3850d11 0x16324ccc7c30fc2 0x1fe43bf499b8c8a 0x261e4c38788933b))) (q (q (w 0x1b04391499f8996 0x1e963d387a49343 0x263439249a38e9a 0x269e3d2855e934b) (w 0x210a4d4c3fb09c1 0xc6c414882f063a 0x26b63f787809357 0x19ea4d7c53f09bd)) (q (w 0xc8445d49b18c82 0x138a18ac3151112 0x26ce2a884e387fa 0x1d124dac3710cfd) (w 0x20143fa49b7900a 0x40e36881029373 0x22ea368c95f0e89 0x5e24ddc8ad09f2))))) (q (q (q (q (w 0x1cbc17549bd8336 0x27062578574937f 0x1dc24e1c2c70c69 0x92421a87110f3a) (w 0x244432788ac938b 0x27261fe8012938f 0x1c4e12486b70e25 0x16324e5c3830995)) (q (w 0x15444bd49cd8c8e 0x27460cd8138939f 0x10ba369c7ed0da5 0x1c924e9c42d08a6) (w 0x240c00949d58ff2 0xc8446949039106 0x13e448e49d78612 0x13c448449d989de))) (q (q (w 0x1e0a484c9d91222 0x95a4ecc7b70fc2 0x26dc40143898712 0x1e124edc3a7136f) (w 0xef44e449dd8f4e 0x6cc0d888de9393 0x278629f84dc93bf 0x1ec44f1c8050f79)) (q (w 0x279e333867e93cb 0x9224f4c9e50b4d 0x15142b947118e22 0x50c0bc49eb834e) (w 0x27be23e862493db 0x11ec2868459088d 0x14424f8c5730aea 0xb0431e4145828a)))) (q (q (q (w 0x27d636883a293e7 0x27de360872f05dd 0x1fea4cac9950ff5 0x265433849f98fde) (w 0x27f6043813893f7 0x19c4175895f0fe9 0x21124ffc66106e2 0xc0c4164a018d1e)) (q (w 0xc644524a039056 0xbaa501ca03061a 0x27d41754a0586e2 0x26343fb49f586e2) (w 0x27fa503c3a3131b 0x1fe437f4a098692 0x1fbc3a447258e4a 0x12942184a0b8e02))) (q (q (w 0x27ee4fd82de941b 0x283e33886611401 0x284621a89910fad 0x1e444e54a138c26) (w 0x1cdc35d86bd1012 0xdc429482eb0e66 0x28563f7878c9397 0x28662658a179012)) (q (w 0x272c3218649136a 0x1fbc3b149cb8a52 0x107c50dc7a30ec7 0x287e11d863a943b) (w 0x2024510c7ef0e65 0x289633f82eb1447 0x1c34513c7ed0d59 0x1fbc3804a298002)))))) (q (q (q (q (q (w 0x4513876e8e03 0xdcc3094a27886a 0x28ae330894d0cf6 0x19c24b2c9650ab5) (w 0x19c2516c6b90fee 0x28c62b18a2f92c6 0x1dba519c2cf05bd 0x18fc2c54a358fda)) (q (w 0x28e629484ca946f 0xd244178693108a 0x1aec3c487fb141e 0x130c3be87810d82) (w 0x1934415883b078a 0x1d82507c4b90c9e 0x283a51dc77f0ff2 0xdc41d34a0f87be))) (q (q (w 0x28fe16782ea947b 0x19fa520c1d70b19 0xcdc1ca4a43931e 0x1ad219bc17f02f2) (w 0x282442243958d6e 0xb3c34e868f105e 0x130c32285888d6b 0x1ae43bf87b30d6f)) (q (w 0x2916327882a8f67 0x291e40687a50ab5 0x20ac35a81211059 0x20dc32a864f09be) (w 0x1fd235ac1f5141e 0x1e9c3c84a0f92b6 0x8c2525c7371493 0xe6c4a64a4d83ae)))) (q (q (q (w 0x1fd4404855d0ce2 0x1b0435d839b8f3e 0x293e26587890f1a 0x20bc42285290cc2) (w 0x20dc25c869d0d1e 0xf7c35a883507f6 0x198425c8a4e8d6b 0x19c41a48a44949f)) (q (w 0x4ea529c7f514a3 0x12ec2858a5581aa 0x1aac371876d086a 0x12240c68a2b0fae) (w 0xdb4330855b0aba 0x1fdc52846ab929a 0x112435587a10d72 0x20fc4208549088e))) (q (q (w 0x200c33085211062 0x20d452986c10f2a 0x1984527883707f6 0x1a74347882f108a) (w 0x14842cb83df077a 0x28fa355c6b508f6 0xdc451246b586e2 0x1e562fc86328dc7)) (q (w 0x130c16d857d0c95 0x20ec33086710cda 0x1b043fa877d0c9a 0x1e2c35c87e50f12) (w 0x12e41ef85290996 0x17e431a4a2b948a 0x29463308670948b 0x20a24b1c9630ac5))))) (q (q (q (q (w 0x27fc0eb882d041e 0x1aec39381f505be 0x19841a486710ff6 0x1aec3c084c30c92) (w 0x19841a486710ff6 0x75c2e1858c8e4f 0x270e2fc89c294a7 0x130c3228a531355)) (q (w 0x1fec35d87810f6a 0xfec41a83c50e4e 0x193441d8a2b106e 0x295e422864f1056) (w 0xa441638307042d 0x73433685f90c6a 0x16bc2d6804914ae 0x1c9c41786610d56))) (q (q (w 0x20dc1fd8835078a 0x20ac326883b1456 0x1e52393c8450c9e 0x67c4114795890e) (w 0x295e2a886849457 0x20da52cc7f50ce1 0x297625c8a5b94ae 0x1e4435e8737147d)) (q (w 0x20b452d83690996 0x29740fa83df041e 0x1a1c290864f1056 0x16bc35587270d0a) (w 0x15744d183a294b7 0x296c1c8821694bb 0x1240e68687052e 0x1aae39386ab0b5e)))) (q (q (q (w 0xbc2393c99f0ab9 0x132c3c886bd0e6e 0xf7c45784b901fa 0x130a4cfc3690a42) (w 0x15444cf4a5b8c92 0x267e0fa864f114a 0x297e47083c511b5 0x267a530c1930ab9)) (q (w 0x12e4265499f81d2 0x16bc4cf868694c7 0x281c338499f8d56 0x299e4d283a294cb) (w 0x267e2d7899f0d09 0x1a1a517ca2f0ab9 0x9bc31942f585ea 0x261c2ae426f8c76))) (q (q (w 0x267c1c8868694d3 0x9bc304499f8b5e 0x8ec10b4a6b8c66 0xd244fa4a6d8522) (w 0x22bc46e82cf0326 0x231c10b8317063a 0xbba4fac1f5039a 0xb3c2688a6f9496)) (q (w 0x1e9c3b34a7181fa 0x8d420f870514e7 0x1b8635f86e094eb 0x28f253bc54909bd) (w 0xf142614a798326 0xfec32489c714f7 0x272c1b889f505d6 0xf7c399831d114e))))))) (q (q (q (q (q (q (w 0x2294106804903ea 0x29e2399c20f0c9e 0x270c52288a70546 0x19843a487fb0cda) (w 0x272e07288489387 0x270c35d87810e65 0x16b432788a5117a 0x22ca107c20f0b5e)) (q (w 0x83e10787338c9a 0x24e1c9ad0ff5 0x26fa4fac6af0d5a 0x3a410749bf8d82) (w 0x193449a420f8c9e 0x29f6243863294f3 0x1aaa53fc64d1131 0x115c3044a8181d2))) (q (q (w 0x1072541c6350c76 0x5040bd4a858b86 0x29141518234950f 0x1af43fb87050cda) (w 0x10743b087670d72 0x1942e18661078a 0x193444488bd1166 0x16b40fa83df0c9e)) (q (w 0x1aac4cf820f0b5e 0x161c11946bd9502 0x1574336812b0b06 0x1df43cf87f50986) (w 0x28e43c486c10dfa 0x198445784b90a52 0x222445e88b307f6 0xf7c327864d138e)))) (q (q (q (w 0x17c096476783ea 0x1e0452d82ea938f 0x2a0435e87668f03 0x83e355899f041e) (w 0x1b0435d872f0f01 0x2a12355c7f50ff6 0xf1445946bb80ca 0x1c4c3ef46bd915a)) (q (w 0x1e06227866c8ecf 0x1ce2383c6bf0e0d 0x50412b47398d7e 0x1afe35f872c933f) (w 0x158a396ca290491 0x3a44444a299436 0x296e34788bc948b 0x1622386c70d0491))) (q (q (w 0x19420e4a818c7e 0x1dbe3b78434950b 0x95a1acc35904ad 0x25121aec36506ba) (w 0x19043384a898d1e 0x1ae43bf87f70986 0x152c0a185108d73 0x1fde4aa87608eff)) (q (w 0x232545c9550dfd 0x1f843b240218042 0x272a546c6dd0ecb 0x190c4da49cb81d2) (w 0x1cbc4018a05151f 0x1d241d346c18d82 0x2a46321867e8e5f 0x1a9635386a50001))))) (q (q (q (q (w 0x1c0a353c13f02f5 0x2a4e36e87038fc2 0x293a54aca6f099d 0x3cc2684a4f8a52) (w 0x2a662a5868c952f 0x4b254dc3bf0985 0x25ac0008a9d81f2 0x83a356c6af0d5a)) (q (w 0x50c223420f8cae 0x1b6e3f786da8d5f 0x25ae2948a691471 0x28e2536c1cd14d9) (w 0xdb43b34a9f8972 0x19ec33f828d0c26 0x2a8e16782ee9543 0x4b2552c649099d))) (q (q (w 0xdc45324aa780ca 0x17c4ab4aa98cc2 0x75c2e1823292af 0x2ab604880ca9557) (w 0x1582557c6430ce1 0x4b2558c4d1130e 0xb140654a8d951a 0x6040a9817e9567)) (q (w 0x225429488a2956b 0x2ae609f80da956f 0x158a55dc38b0d19 0x2afe1d38abd9346) (w 0x2b063d387b90b21 0x1bf2561c079018d 0x92c5414ac5900a 0x299c16f4ac7842e)))) (q (q (q (w 0x184c0e487669593 0xb6c236828d0c96 0x25342f682670686 0x19b4338855b0cf6) (w 0x1fd43cf88090fd2 0x1e4440287ef0f4e 0x12e454f87890f1a 0x1e6a3b3c5290cc2)) (q (w 0x14cc3c4c4351322 0x26460478ac28f1b 0x2c219ac33506cd 0x4fc0bc4ac38532) (w 0x2b3615883a89597 0xbcc525ca4b099d 0xd3c0c68a2e85e7 0xd661af8358959f))) (q (q (w 0x734568c321042d 0x83a569c20f0092 0x1934541420f861a 0x1aae355866c95ab) (w 0x92c129829115a9 0x16bc32b820f15a6 0x1934563420f8b5a 0x2514186832114da)) (q (w 0xc345684ac7839a 0x7345638687052e 0x1b4417842978092 0x151434246d1874e) (w 0x22c2568c5af158f 0x20e4464891514e2 0x7d4342852115a2 0x16bc107864f07be)))))) (q (q (q (q (q (w 0x16bc17a85af14ae 0x3a432788bc85eb 0xa5c17a8a57908a 0x1aba14bc5ad0b5e) (w 0x25dc0bf817b08fe 0x14fc2b642f5877a 0x16be23a856c8b5b 0xa5c107869b1255)) (q (w 0x19d44e184c28d5f 0x61c1d44a71878a 0x1a3c3574ad1869e 0x115c31a4297852e) (w 0x19411a44578c76 0x2b4e26d88ae8d5f 0x2b5626786450b45 0x202256bc0a70199))) (q (q (w 0x172c2db4ad98fde 0x28ee51d84208b97 0x19bc4fcc9f90f69 0x2b7629d84da95b7) (w 0x95a56fc53509b5 0x1a221adc35b06c6 0x26e43de4ae18a8a 0x2b8e4cc84ce9373)) (q (w 0x10724dcc9b90b45 0x183c4e247f78fee 0x19142d34ae58c1a 0x2ba6257843095cf) (w 0x169a575c95d0839 0x1e4432387a70f8a 0x1ed2179c4cf05e6 0x27e42c547918fde)))) (q (q (q (w 0x1ed62fe81d30ce6 0x1622576c5e1121d 0x268440149d993b2 0x1f0656c87c09007) (w 0x25de45588b912ed 0x15ca3e1c7e10f85 0x14fc2b949a1893e 0x127c29d857295b3)) (q (w 0x2bc628a857495df 0x2bce29a85130add 0x1a123decac50f79 0x2b043c24ac58c16) (w 0x2b0656d85908f0b 0x16da3dbc7e10f6d 0x2bd60fa87e187be 0x169a57bcae7099d))) (q (q (w 0x50419c4af987be 0x2bee1df84288673 0x16da57ec14102b5 0x185c3424aff807e) (w 0xe561ca80009603 0x5fa581c0630841 0x2940664b05814e 0xe261c78388960f)) (q (w 0x137a1c7c5770b49 0x1a544a34b098a7a 0x1d3e3a8874e9617 0x169a586c4b5019d) (w 0x2082587c3e50aee 0x2a42424b118562 0x12bc2e8842e9627 0xf402080c4962b))))) (q (q (q (q (w 0x1e163c284c2962f 0x2c5258cc6610cf9 0xda43444b1587fe 0x1d5258dc64305da) (w 0x1d561e78435146a 0x1a224c9c9930d11 0x7ca51ac2570716 0x25b20f9c02504e6)) (q (w 0x10456142738906 0x7ce0e581f28083 0x86210ec1cd0439 0x17dc3124219839a) (w 0x102e1de840a8c4b 0x1012203c3bd080d 0xeec1ec4405877a 0xf761dd83dc87b3))) (q (q (w 0x260a1edc3bb07b5 0x73410b496d89ce 0x87e0e6821e842f 0x102210dc1cd0435) (w 0x17d43044409877a 0x72e0e581f08c13 0x27ba0f8c1cd1309 0x17b42ff49838bee)) (q (w 0x82e0e2820a8bff 0xb5a104c1c50411 0xecc1e742d7838e 0xfc61da83f0879f) (w 0xfca1fac3b507e9 0x70c0ef43f3876a 0x18562f7861483bf 0x184a308c5ef0c21)))) (q (q (q (w 0x17c42bc46138bde 0x7860e181e08af3 0x26ca0f1c1c303c5 0x6bc4c84985823e) (w 0x26ce2de8b0e9323 0xbd24f7c3bb13e1 0x17bc57242f58342 0x2b0e32789ca93e3)) (q (w 0x2359c6b30001 0x1ac400046a98d52 0x1ac638482488003 0x922384c70b0491) (w 0x1c5414742498e1e 0x1c2e38f82d6851f 0xcc216bc72105ad 0x1cf4198470f8e76))) (q (q (w 0x1c563b584348663 0x10d238fc76d0869 0x1dcc21a47218ee2 0x1cee3cb850a886b) (w 0x15e2285c7990a15 0x1ebc2bc473d8f56 0x15e63d685788ed7 0x192a3b6c7e50c95)) (q (w 0x1fac32547718fce 0x192e3f4864a8ee7 0x1c3a147c805051d 0x1fe4198470f900a) (w 0x1cee3fc873a8663 0x1dc23b6c7f90ed9 0x1e9c36f47718fde 0x142e3d3850a8dbf)))))))) (q (q (q (q (q (q (q (w 0x1ac2365c7510d95 0x1fc438a46b18fe2 0x1aa63f986a88e2b 0x1c7a384c7f30e11) (w 0x1fb4367471f8fe6 0x1bce3f686f28d9f 0x1f223a8c7ed0eb5 0x1fb4385475b8fda)) (q (w 0x1cf63f6873c8e17 0x922000c7db0001 0x1e7436442498fb6 0x1b9e3ce86e68d93) (w 0x1d5a377c79d0ddd 0x1e7435947578f3a 0x1c863ce87208d67 0x1ba237bc7430ded))) (q (q (w 0x1d0c38e46e98e86 0xeee1dd80128e3b 0x4a1d8c3b10025 0x10e400943bd877a) (w 0x110e22180128873 0x4a3a1c8910025 0x2364009479791ee 0x1e7648380128f33)) (q (w 0x4a3d3c8f10025 0x23ec00947ab9186 0x1ebe41980128f5b 0x111a009c8ab0025) (w 0x1c22340118022 0x360068446800f 0x1daa1d8c86f0761 0x7242bc44478392)))) (q (q (q (w 0x1cf60e4873c8af3 0x1e5a3a1c85f0e85 0x21ac3cc476b90f6 0x1e66443879c8f2f) (w 0x1eaa3cec8750f4d 0x21fc3d647a790ce 0x1eb641387ae8f57 0xb7a009c8630025)) (q (w 0x2c523d7c1d7139a 0x25543d747c980ea 0x4448147af93aa 0x1f6e4a08007001a) (w 0x203c3f2c73905d9 0x180425486328fcf 0x12bc2f2842e8fd3 0x97c22789c48fd7))) (q (q (w 0x1fb62c5858d0bda 0x1fbe45683e51169 0x1fc61a4834f1091 0x19b23f9c975129d) (w 0x25544b0858b0c7e 0x12f425d8a268ff3 0x20ce5148420900b 0x21ae0fd82010e59)) (q (w 0x279a43ac0f513e9 0x35c09e48918a4a 0x4f60ff838e81af 0x22ae09682e90469) (w 0x8c2461c2d30e59 0x36a46cc1c50386 0x23de09f88f18232 0x22ae38386e11155))))) (q (q (q (q (w 0x23ee08380010da9 0x8d407380df0066 0x1c1c46c86e1025a 0x37c07c8394920f) (w 0xe524e6c12d01ce 0x27344f3c05900a2 0x263c2ae49cd81be 0x22462928891144f)) (q (w 0xe5416980f505d9 0x74c0fe81f70e26 0x28a611b823503b2 0x3d4572c2d505d9) (w 0x2c3c4f38a28961f 0x28a617e88d293cf 0x1a2258ac5250ab9 0x7fc2d34b1d8aa2))) (q (q (w 0x2c861fb8958963f 0x2c8e2a785490fb5 0x1c00680110f2d 0x2c9e04780ce964b) (w 0x1082594c64305d5 0xbba595c065078a 0x1f40674b2d83fa 0x1c45834b2f811e)) (q (w 0x2cc61c283ae960f 0x138a43ac0f910e9 0x25f436b44e3823e 0x1ce44be89729667) (w 0xd5a4b9c7a90f3e 0x7b413e4b358e7e 0xde4124874083db 0x17cc33643798656)))) (q (q (q (w 0x19c4331878c966f 0x2cee2a784dc9673 0xd1459ec6650ce1 0x2cbc5838902868b) (w 0x46408f8902967f 0xa0c142867c9683 0xedc1d984c29687 0x2d1e1c88688968b)) (q (w 0x2d2634b819f1661 0x2d0a5a5c12109c1 0x2ca614182811652 0x1c5a598c6971661) (w 0x2d3615a87178d62 0x12543bac7150ee9 0xb4c1ba82ea969f 0x2d4e2f8858a96a3))) (q (q (w 0xcb6196870b0e19 0xbc2385c6470b4d 0x8ca5aac2830502 0xa0c1754b5783b2) (w 0x2cde2f68b3696b3 0x1eca5adc25d0ce9 0x2cf23d9c5fb0796 0x174431b4b5d8682)) (q (w 0x6a45984b5f8c2e 0x112c540866c9663 0xd42d34b618bf6 0xa14140838e96c7) (w 0x11bc23985a296cb 0x2d8e0198b6296cf 0xbb238cc9f50e31 0xfec2db4b698c8e)))))) (q (q (q (q (q (w 0x2db62bb858896d7 0x19ea5b7c12105f5 0x19fa5b8c5f30bde 0x1a2a5b9c36d0cd2) (w 0xfec2d84b758c2e 0x10aa5bbc6170ba2 0x19420f4b798966 0x2d4e2f68b5296f7)) (q (w 0x2df62fe825d0cdd 0x19ba5bfc36d0745 0x28dc5be4a819502 0x2a760288a9c946f) (w 0x1daa5bec01b0465 0x2e060038011001a 0x1a325adc25f16b5 0x8941774b838c2e))) (q (q (w 0x16e630b85b8970b 0x1de2592c8e71649 0x17c24a80df13ea 0x19b25c3cb4500a2) (w 0x1dbc26185070b0e 0x37c01989f5100a 0x2e1c0968237046a 0x11ac5a280e7166e)) (q (w 0x2ee05180ba8a0f 0xa1c38686d3020d 0x1d3c1d38b5d1156 0x8d40198b3711b2) (w 0x1b8409680d30e0e 0x1b4e334867c820f 0x32a46cc61d0d09 0x12125c4c0a90942)))) (q (q (q (w 0x2a425086190802 0x441de4b8b8a9e 0x265e34b8996971b 0x2e3e39087d30bfd) (w 0x2dfa5c8c7df0c25 0xaac3884b7f8682 0x84c2d94b93854a 0x343ce4b958c36)) (q (w 0x1e7648d8011000e 0x19fa50dca1b0841 0x2cfa5cbc74512fa 0x2e6e47b8b99833a) (w 0xac441082a30966 0x2e7e5958910973b 0x158c3d18763173a 0x2e8e1bd83a29743))) (q (q (w 0x1d045d0885b069e 0x1d3c4b08b5d0492 0x22042b187a90f42 0x2e9615582a5127e) (w 0x7cc0678b170041 0x244302827c83e7 0x2a40f982570fb6 0xbec0bf8141014e)) (q (w 0x4841c8819d02f6 0x2444246878d0a06 0x220c1108125173a 0x24744808941127e) (w 0x20841518521128e 0x7ce23584870562 0x7cc13ec0e510b5 0x234c499891d174a))))) (q (q (q (q (w 0xb1415e899e83e7 0x12cc0ce8b3f02f6 0x23dc090805f1042 0x24744a08883020e) (w 0xda41a687a112c2 0xea41a7885b074e 0x148458bc7a90e9e 0x158c3d18763173e)) (q (w 0x1fec5ae8708973f 0x2e1c24a89ad0eee 0xdea3bbc05900be 0x9241d3837b8e82) (w 0x20043818b5d0e96 0x1dde3bb8907046a 0x2cfc0bd82c5133d 0x267e4a08883033a))) (q (q (w 0x4b25c3c3fb09c9 0x39c06f86df11f6 0xac02f82350e0a 0x8844cf821b1042) (w 0x247409089011102 0x1ed25d3c1f511a6 0x2e9c13f8777069a 0x7d45c3893b0aee)) (q (w 0x23dc090839105f6 0x24fc440878d0cc6 0x11ac24385211202 0x24444a388d3173e) (w 0x9fc3844777923a 0x23dc090879b133e 0x247449f88810a66 0xda423584870a42)))) (q (q (q (w 0xea41d38341069a 0x12443d988210e8e 0x234c5cf87770866 0x2d84283427f9222) (w 0x25544b086db0e02 0xea43a38749133a 0x220413f885b069e 0x7b213fc8d3173e)) (q (w 0x95c0478605058a 0x2a40a089030fb6 0x5fc0bd80a5014e 0x4841c8819d0a06) (w 0x24fc441878d11ee 0x251c48e89011282 0x234c5cf846b0a42 0x1234249882104fa))) (q (q (w 0x24cc0f98b9f04fe 0x2e945cf41ed91a6 0x9f20f9c8d3123a 0x1dc2283c91d173a) (w 0x23ec01a841d0b02 0x34c119832d03b2 0xbec1d1812d03ea 0x1d3c37087070ec6)) (q (w 0x20043fd81210722 0x1e3428286630ce2 0x141c4888065091a 0x220416c82a50556) (w 0x234c48e8901127e 0x7cc235833b128e 0x1d1c4b08b38865b 0xcb413f83a9091a))))))) (q (q (q (q (q (q (w 0x7b419d81f308d6 0x7b64998901127e 0x1d043d4874f1745 0x25845ae82a50492) (w 0x220449f855d0f42 0x12ec39d41f38556 0x1c8433180d30276 0x2d840328489025a)) (q (w 0x216c5ce8ba11222 0x2e4c37381f3069e 0x2474480893f1102 0x2d744aa87a90dc2) (w 0x7b42ae87a112c2 0x154458b41f39266 0x41a13fc55d123a 0xd3413f891100ca))) (q (q (w 0x1d3c4b081f30752 0x7b42ae87a90f42 0x27120f6c8d3128e 0x1d3c3d981f396fe) (w 0x1ada13fc7a90f42 0x19b43fd89ad0f22 0x158c5a785fb0896 0x240449f888104fe)) (q (w 0x1d3c0f9427f8cc2 0x158c41987a90786 0x2dfa0f9c5250a56 0x7ca196cb5d131a) (w 0x9fc4e28065091a 0x220415882a50556 0x14ac1968901127e 0x282c11a41f38a4a)))) (q (q (q (w 0x7e4283c3a70a0b 0x27d41a689c506e6 0x200406f80e714a2 0x1dbc5a7805f120e) (w 0xdcc13f41f9865a 0x1d1c1d483a7069a 0x158c0fc84910f66 0x24fc4408911162e)) (q (w 0x149429585211202 0x137a0f9c8d303e6 0x7cc20681f98a02 0x155c09285210242) (w 0x25320f9c8d3123a 0x5c40ab427f8732 0x2c8c04980c70a67 0x208458b84b3033a))) (q (q (w 0x134032805f1222 0x25f442d827f020e 0xcec1a7834d12c2 0x28bc3d487a10f3e) (w 0x7b433081f30aba 0x23a4499891d11a6 0x1c345ab89f4820f 0xb8c19341ed85d2)) (q (w 0x41e0928221020e 0x26d20f9c5fb0869 0x185c2d8427f944e 0x139235bc3fb0b03) (w 0xfec29087418242 0x1e6e35b89468eef 0xac431e84b31041 0x11640af47b58546))))) (q (q (q (q (w 0x267c0ce842b1646 0x17c41084b3011e 0x8541178903009a 0x23dc17d81f50426) (w 0x1ed41d383690242 0xd3c2fc858510b6 0x2944351866d0676 0x25843cd86770cc2)) (q (w 0x1ea43d0874f0e0e 0x155c46987770aba 0x24ec1fd85bb11d2 0x24cc2e189110b7e) (w 0x17e41e586aa8eef 0xa9415587b5138a 0x240449f88810452 0x14ac19683710cc2))) (q (q (w 0x244435b89470a4a 0x16ec2df893b0b86 0x158c30587948453 0x25843d2867d0cda) (w 0x1d143a3874d12fa 0x8a413f432d8cc2 0x19841b8832d074e 0x1ddc35b89470d46)) (q (w 0x16fc2e1893b1222 0x24742ab81070b76 0x158a083c8e91266 0x2e5c1d14229943a) (w 0x1aae5b989c4865b 0x1ab235bc4bb0985 0x1ce4370876f161e 0x20cc3d483c90786)))) (q (q (q (w 0x1ab603285c30ac6 0xbb23bbc97d0d01 0x1e564af897d151e 0x1e6e4a38521132d) (w 0x1ed634b837f0d11 0x4f4483c7bd0469 0x182c30b893b03fe 0x282e1c2868a933f)) (q (w 0x108250ec79b020d 0x28da547c6dd0eca 0x25844aa825f04b6 0x124c4d387c4946f) (w 0x24ec0d48821027a 0xd7c3058617075e 0x15441c287b50d16 0x170c4a088830546))) (q (q (w 0x234c34b89111266 0xdfc343435f85fa 0x282a1bfc6970586 0x170c1af899f0aa2) (w 0x1a5c48880651266 0x251c50e82fd11a6 0x1c4a1afc107123a 0xdd41bb8435146e)) (q (w 0x158c35683c30f42 0x1ed603285c31066 0x28dc4be8b290569 0x1da43b0875f0e72) (w 0x282e1e4841c933f 0x28dc4af8b550569 0xad609686d90dae 0x7fc2c68a8b0465)))))) (q (q (q (q (q (w 0x10741fa8a1d8aee 0x3e44fa81d90792 0x1c744cf82b501ea 0x12343b784350ea2) (w 0x1942e187b50926 0x1ab445587a8856b 0x1ab603285c30ac6 0x17f41ba83770e25)) (q (w 0x257c381866d13ce 0x1b6436b86dd12c2 0x10d44e6871d8cc2 0x28a415a86ad091a) (w 0x24fc440852b0a4a 0x170c08383971202 0xad61af89111266 0x17f4146837503d9))) (q (q (w 0x19b433d894d01ea 0x25844be8a9d025a 0x1e843cf86e10e0e 0xbf4469855d0f52) (w 0x24fc4408661056a 0x24cc2e181071202 0x7b61af891100ca 0x374336839503e5)) (q (w 0x2e1206ec7a112c2 0x1e442c485910c8e 0x19b440087fb0e72 0x158c5a7844d0896) (w 0x2204330812901ba 0x1642068901127e 0x24ea02cc05f00a2 0x1642dd85bf16d6)))) (q (q (q (w 0x216c05280a7042e 0x12cc0d48b9b019a 0x13402f88210596 0x16617189330442) (w 0x3762598b9b04f9 0x19b42fd89cd0869 0x1ea43d086e112c2 0x4a6480893f1102)) (q (w 0x3d407c80e713e9 0xbb207ac9011102 0x2d54388837505a6 0x1b5c38e895f146e) (w 0x1c8407a812d0db2 0x24fc440876f086a 0xb2c06e41f39202 0x158c0f984911042))) (q (q (w 0x14ac48e86610252 0x3763cd8a290a4a 0xd5c324837505d9 0x17f42c180e50986) (w 0x25844af86710cda 0x273436c86d7133a 0x1c5421a80f50e7e 0x240449f88810ede)) (q (w 0xb2c5cd40f58cc2 0x1244072882110b6 0x4a42b1848701ea 0x3741cb82d90cc2) (w 0x1e6c295852500b2 0x41c48e89331452 0x11c42d3405983da 0x7fc2bb85bf027a))))) (q (q (q (q (w 0x174430b845681bb 0x3d634b861706fe 0x251c094c551132d 0x7ce083891d03db) (w 0xdd415ac3770e21 0x19b433f86b30bfa 0x33c0b280c886af 0x37c07383568193)) (q (w 0x1b844b0897d153a 0x15743d487a10f3e 0x240449f88810cc2 0x16408389331452) (w 0xfec217405983e6 0x12943ed41078ba2 0x115406541658936 0x57c28781690a2e))) (q (q (w 0x7e45a0808f02ae 0x5a616583610aae 0x24c25685330195 0xd8409281691646) (w 0x12cc59f41698596 0x208447b82cb02d2 0x64c0c8885b11d2 0x247402c81830312)) (q (w 0x5a65038a5080b3 0x2b020f9ca271299 0x7e60e9834d0bfa 0x2c021abc661145d) (w 0x1ce43e3435f8d1e 0x16461c9868886ff 0x1c82356c34f14c9 0x1dba38ac52b0a4a)))) (q (q (q (w 0x1bf238ec52b0a4a 0x1ddc3cf473f937e 0x1e6e3f1877c8eef 0x24123dac9a30ab9) (w 0x153c59248ab8aa2 0x241c2d349978a92 0x267e2df857703fe 0x268e11a8a930259)) (q (w 0x95a4e6c4910ac5 0x13924f3c2c30576 0x286c2ad4a0787be 0xfdc1fe8b8c9437) (w 0x28de15e80ca944f 0x29963a2895f05d9 0x129c545c3d30861 0x2b060a181569527))) (q (q (w 0x136a4c6c98d0751 0x10b258bc3f70a9e 0x1e5259cc9d307ba 0xa6c10b479586e2) (w 0x1cba14dc5b70b62 0x1f4549472f8db6 0x10bc01184269527 0x2d061ee8426967f)) (q (w 0x19f25abc95f05e1 0x1e942ae4b6192fa 0xf4c253842896d7 0x48c26e4b7380fa) (w 0x263c33d43fd87fa 0x19ea5c3c55d170b 0x193c02c4b8d8cc2 0x95c1c5868680b3))))))))) (q (q (q (q (q (q (q (q (w 0x29aa5cbc2c5057a 0x29c0654b9b8c3a 0xe4c3434b9d857a 0x2940624b9f8c3e) (w 0x2e5e5cb863a9743 0x15825d1c75d07e9 0x2e96244841908de 0xe9a5d3c5830985)) (q (w 0x17ec2c44ba996ca 0xae412b43c38786 0x2eae31b8abb0582 0x2eaa5b3cb670ac1) (w 0xdc1f84bab8c2e 0xf3c3ab87d287e3 0x277426147578bfe 0x254a5d6c7b90fa7))) (q (q (w 0x25844ce85fb0796 0x1c5e38b82b292a7 0xbaa5d7c21f0481 0xbba5d8c36f040a) (w 0x11a42d14bb3840e 0x2eaa236cb6708da 0x1f5c30a4b678ba6 0x33400f80ca9757)) (q (w 0x2ed615783a8803f 0xfb61f682070b4d 0x16c25dbc54709b5 0x16ca5dcc6170ba2) (w 0xa5e33b85b1052e 0x10125ddc3490cdd 0x2ef6023847b09b2 0x146628f843b0a31)))) (q (q (q (w 0x147e35887cf0bfd 0x15ca5dfc18d0ab9 0x2f062a184998932 0x5ec0bc829d0161) (w 0x201a5e1c43f0a72 0x4343a14bc58eda 0x203433e4bc78212 0xfc2034bc99492)) (q (w 0x13ac08889ae9797 0x2bfe01e8afe979b 0x13325e7c6010c79 0x137a4c3c55d130e) (w 0x28b44034bd1822a 0x25345eac66117a7 0x11ec2034bd786a6 0x261a5ecc4e109be))) (q (q (w 0xf3a5edca2f0c82 0x19d21e7c6a50ea6 0x244067475392c6 0x2f764f185a892c7) (w 0x1e12573cae71291 0x83c2d94785878a 0x262c53d4bdf8b62 0x1a3c3444be19292)) (q (w 0x290e521855c97c7 0x2f960ef86f30edd 0x1a225f3c9990b4d 0x1a4c34443898712) (w 0x2d865b087f497d3 0x2b564ad89e315a9 0x18f25f5c75f083d 0x1f0433e4bed895e))))) (q (q (q (q (w 0x148c25f89868f83 0xd345ad83a897df 0x2c3c10288c296b7 0x15ca461c2f105da) (w 0x2fce2738bf1895e 0x2fd60e281c705d5 0x22a25fbc0fd099d 0x13c44bd4bf98c9e)) (q (w 0x2ff61af840697f7 0x2ffe3c5899d1689 0x193c600c0e91151 0x30164ba84d29807) (w 0x301e294837112e9 0x178c47c8b1f111d 0xee41da85bb0b9e 0x1e0c5a24c098f86))) (q (q (w 0x3b44274c099812 0x193c45481431817 0xedc1da8bf6981b 0x1a2c14f817e981f) (w 0x12bc273856a853f 0x304e25a85709823 0x16c2606cc0d1201 0x5fa310c62107f2)) (q (w 0x1f8c52c40af815e 0xee41db82cf0692 0x16be29d85ae94b3 0x305630e85410d15) (w 0x305e00880070761 0x1a544f54c19893e 0x307623c817e9837 0x2c7a60fc4931065)))) (q (q (q (w 0x3062610c3b9076a 0x150c0574c198952 0xfec2578b3e815f 0x30962a2868a9847) (w 0x309e30e85530d15 0x25d25a0cb3f1681 0xed407e8a390a52 0x13b458b4c29876e)) (q (w 0x137c23d84e0962f 0x30b60d189fc9857 0x18f24d7c4e9135d 0x1db43984c2f895a) (w 0x30ce2e08c209863 0x11f461ac68f0d09 0x2fe261bc54d09ca 0x1df461cc7e3059e))) (q (q (w 0xee41db8c3b968a 0x30de61b89050cc2 0x136a58bcb171201 0x198461c416d82da) (w 0x1a2a61cc3b9076e 0x30e4482868f0c3a 0x2d143be84d502d6 0x13564608901186e)) (q (w 0x2404347816b0d15 0x30f461c8904987b 0x13540b68bbd08fa 0x30dc58b8b450efa) (w 0xe8a0b6c9011182 0x5b447744d594ca 0x2c5e61c877c82db 0x137c27284ed17f9)))))) (q (q (q (q (q (w 0x9443478a3497fb 0x23fc437814d049a 0x23fc437899284a3 0x223c25289f290df) (w 0x264e2de85bf11da 0x223c30582c108ad 0xee41da8c210b46 0x168a4c9c6051326)) (q (w 0x23d430589930b76 0xd7c326868b11f2 0x264e1dc83b50d1e 0x21be4c9868f10dd) (w 0x1c437814104a1 0x2ff406c816b0762 0x23bc47f8b17120a 0x3665a2877d13c6))) (q (q (w 0x2d1406c8b171155 0xac41d340d991de 0x23040b680d884a3 0x163206cc901181a) (w 0x23d444781d70b7e 0x193c32683211152 0xee41d9835f11f2 0x20c43c187b702db)) (q (w 0x24145318521181e 0x2d143be895b153e 0x3644798901076a 0x23fc60c40d99182) (w 0x1a4427b89eb0763 0x264e33089b490df 0x29624f9ca591151 0x198461d4a598cc2)))) (q (q (q (w 0xee41db886f120a 0x19845e2899290df 0x303443788c0953f 0x1aea06cc0d91202) (w 0x2aa2437c7c514e6 0xc4c46b8b17869e 0x54c42780e31152 0x1a6c2b9856b0306)) (q (w 0xed407e84d281c7 0x14fc4774153876e 0xb3c3258a4902a6 0x148433083b9076e) (w 0x2ff60dc857089a7 0xee41db82cf0c95 0x3a4418464b8cc2 0x168a06cc0d9181b))) (q (q (w 0xee41da89e3158a 0x193c06c88a8958b 0x6ac2b940d99202 0x136c02384de9833) (w 0x302660488c09843 0x13c447980591061 0x20c261bc4c509d2 0x13c461b8c399802)) (q (w 0x30ee18988a8986f 0x192c2de8ac51209 0x193432a88a911ea 0x2d143be89dd0c9e) (w 0x195661084ed11da 0xedc1678a9f1155 0x19545fc85210772 0x20c41898c008cab))))) (q (q (q (q (w 0x230432a88d7063e 0x13b4270465581b2 0x193461b48ab808a 0x114108888f09c2) (w 0x195447c84030b6e 0x138206cc0d91812 0x6cc2b74211808a 0xed45ff8a628807)) (q (w 0x23bc1af85210cab 0x14a432a4a9f81b2 0x193457f8b38958b 0xffe00185d507fe) (w 0x192a57fc1a10add 0x241432788a90fa6 0x23041d983b7153e 0xa5e30b82968fa7))) (q (q (w 0x2a7e1db8bad14a5 0x1a1a14bc5cf052d 0x300c4184b398c2e 0x23cc600c4f7175b) (w 0x20c4190888e9807 0x256c4f18c0f1866 0x4b2604cb450efa 0x302447c4c3380c2)) (q (w 0x14846024c0991de 0xc6441880fd01c6 0xdc41db83b5095e 0x20c2071c66113e6) (w 0x12bc18f857309a6 0x38c46b81ad1876 0x300c60488ed0d36 0x36447787d311e6)))) (q (q (q (w 0x58c5f840e39182 0x38c482854515c2 0x300c60488ed0d36 0x1f4c46080d911e6) (w 0x303c0b6883081c7 0x1df43c1895b0f6e 0x58e32a8521168a 0xdc43258c3b11ad)) (q (w 0xed45fb8c291492 0x7fc512416d876e 0x22a44478371059e 0xc7c18c832111ae) (w 0x14a4330816d1062 0x5b40b1890482db 0x23e446080d911de 0x264a06cc0e30fa6))) (q (q (w 0x14fc27140e38a52 0x138e254856c82db 0x2402325c4a30ad9 0x341d840d981b2) (w 0x19560d385748763 0xec23e9c00d182d 0x1f4a1d8c49f11fe 0x150c3e9c53911fe)) (q (w 0x23fe28a8c0a91f3 0x145442780ed17f1 0x213c34d8654909f 0x23bc5ff81528cab) (w 0x148426989050a7a 0x1a6c47f856b1182 0x54e48086551062 0x134e28a81a10ad9))))))) (q (q (q (q (q (q (w 0x54e480815317f1 0x302a32ac37105d9 0x151460c484f8a26 0x30e40d98c0a91ff) (w 0x23e42b9864f1152 0x240434d890102a6 0x144442788a882a7 0x240406c83b10c9e)) (q (w 0x11dc3e940d982a6 0x1d2206cc15301b2 0x12a406c43b18ec6 0x3664808c0102a6) (w 0x16da0a9c34905bd 0x17541fd829b1156 0x24144e78c0c8fa7 0x230432788a914b2))) (q (q (w 0xc7c606484f89da 0x193c454884f11ae 0x23bc0b188c0909f 0x2b144824163909e) (w 0x23bc06c88f302c6 0x2a7c47a40d9909e 0xc84454888f0c9a 0x23b41dc83b30632)) (q (w 0x24c06740d981b2 0x2eb2427c4ad02c7 0x21b438b40d981b2 0x23c0ab471791fa) (w 0x36606c890090db 0x17a2455c1cf0b29 0x6341d145e98442 0x235e18689009183)))) (q (q (q (w 0xe82476c6030b29 0x362477c3690546 0xe4417d48d791ae 0x23d61a483a291e7) (w 0x109c59f845b07b9 0x10dc24f8b9a88b7 0x25e417748f98d2a 0x24161c5833891fb)) (q (w 0xb1415e825706ba 0x1454049815893e7 0xdac069872c94b3 0x2a7e1758bb105de) (w 0x10c423e803f0815 0x89420e4ac5884e 0x27125a2c9b307ca 0x259a5cdc37506ee))) (q (q (w 0x12745894bad8cc2 0x2ffe3308b8697f3 0x300607080ef0729 0x1c00680110f59) (w 0x25e41764c039082 0x30164ad895f01fa 0x2742604c33304ad 0x1c4c5c849d1821a)) (q (w 0x30361a886709817 0x2c4200848109c9 0x40459681e08163 0x1c4438686b30de6) (w 0xb7c13286748903 0x305e4b089d506a2 0x2212614c46907e5 0x71c0a94c378d1e))))) (q (q (q (q (w 0x185c43e41538386 0x1a2434385211292 0xc7c43486b5110a 0x71425c80e9104a) (w 0x54a61ccbf506d2 0x299e430834914ce 0x148429484df10e5 0xc344328371144a)) (q (w 0x198443481c7038a 0x1f8c3b8839a9877 0x13c443985290972 0x7240e386611876) (w 0xe6e61b869d10d2 0xe6e1cd869b10ed 0x14a408786e310c9 0x2214330811110e6))) (q (q (w 0x71434d868f10ee 0x71e34e8869038e 0x1b8e0a98b6b0e55 0x169a0e3c1c70735) (w 0x193c440439b95c6 0x70c1e2858c8ee3 0x26c426641c38392 0x26c653784cc8393)) (q (w 0xdc4537ca230cf9 0x2dae4f185a495c7 0x30de33085290cf5 0x185261dc4930ac5) (w 0x11f42024a119422 0x156c2438ac4987b 0x21c430b852109f2 0x30e43438689077e)))) (q (q (q (w 0x256c4ee87a50986 0x2214391872b038e 0x21a41b486b502a6 0x13140e2831f17ea) (w 0x71e25c877110c2 0x1a3c43486b51109 0x1dc443081c50d3a 0x30e61b48ae097eb)) (q (w 0x21a435a8a3f110a 0x2fd40e38877063e 0x71e3b88861038a 0x21f44d989e50385) (w 0x176c2e7887110f2 0x71c2dd81c50bc2 0xc7c43441c39102 0x27543b8886102a6))) (q (q (w 0x70e44081c30e62 0x22040e1830d10c9 0x1dc407488608387 0x27020e1c1c3104a) (w 0x1e943e241c789ea 0x21c635f87c68d6b 0x15d243cc08b0271 0x1dc4533487d88ee)) (q (w 0x14f437188769383 0x27041b486890a42 0x1dc443081c310e6 0xda417888648dc7) (w 0x2c2434480f305ee 0x21cc0e284e90a7a 0x13c44e741c58386 0x1b8c0c9882510cb)))))) (q (q (q (q (q (w 0x1c8c4af81c510ee 0x21cc3b8886102a6 0x29420e1c68f0386 0x54c35f81c59002) (w 0x22143b888610692 0x3a441241538386 0x21840a98869063e 0xf7c21641538ee2)) (q (w 0x1b8e25a8ad88387 0x1dc60de84b50ae5 0x20960db84b1165d 0x20c20a9c1531101) (w 0xee42bc483191ae 0x1cf61dc873c8af3 0x20c2223c3b9088d 0x139c0b64861981e))) (q (q (w 0x1f2627a87c882db 0x2962434c2cb1661 0x245ec4873836e 0x110622088f890ef) (w 0x1ab2440c5c31655 0x16fc50e46ad831a 0x4f62df813c910b 0x208207ac43d01e9)) (q (w 0x240a46bc8a10112 0x290247cc8a100ee 0x2d8c39649c18aee 0xb7c141832b01a6) (w 0x1afc51f82ef0462 0x7fc16787390e0e 0x97416f472d82a6 0x1c1c35f872d0462)))) (q (q (q (w 0x8c2396c1ff059e 0x16fc5b2828d0e7e 0x1aca39fc13d03fe 0xbbc00e8b6301a6) (w 0x1bf44aa895f0b1a 0xb8c06c82cf0dfe 0x7fc2df81d70aee 0x5c39649e582a6)) (q (w 0x1dca396c2e301b2 0x643598663097a 0x1cb43dd858d0fda 0x279411982310062) (w 0x37417180d90e22 0x15dc0ff85bf0b4e 0x17bc0eb82cf0e7e 0x1dca3f6c153027a))) (q (q (w 0x54c2278665100a 0x16342c5825f0fda 0xb8c06c872d0f76 0x8c409e85ef01ba) (w 0x16fc2d382330062 0x1cf206ec57703fe 0xa34195870d13e2 0x19b44a6867b04ce)) (q (w 0x1db439d880d166e 0x253c3c58a4912c2 0x36416a80ff01aa 0x3560a984b905c6) (w 0x99c146832b0e19 0x2cdc336894d0cf6 0x1e2c5248961101a 0x1a941f38101099e))))) (q (q (q (q (w 0xb8c06c86cd0d9e 0xcac15a46cf82a6 0x2cdc336894d04ce 0x1e2c5248961101a) (w 0x99c38642b582a6 0x201c3fa8b710cda 0xcac1bb876d0fc6 0x142a396c15305ce)) (q (w 0xb6c21a80f102a2 0x20344b0876d166e 0x111c396867f100e 0xad426583e107ca) (w 0x3f44fa86b3072a 0x1b3c17180d90202 0xddc28f415182a6 0x19b44a682670656))) (q (q (w 0x29244b0880d166e 0x3540a8894f0f16 0xf041e383c50972 0x111c3f140d582a6) (w 0xf9407f82e7072a 0x132c266894d07ce 0xb8c06c895b12fa 0x354338415182a6)) (q (w 0xf141e381510fea 0x99c60540d58972 0xf841f2832b06ee 0x19ec5b8866d0ce2) (w 0x25f43ff84cb129a 0x130c3be89dd12b6 0x3560a984b901aa 0xf140a8ca3b0985)))) (q (q (q (w 0x54c1e742b58972 0xb9e34a8c1285b7 0x1d943db8b450b19 0x29ec3be878313c6) (w 0x23f21e7c5770972 0x133a285c95f12b6 0x13fa28fc4c101ee 0x1b3e2b78571095e)) (q (w 0x1c62396c96f129d 0x1c5e0a982b30e2e 0x1c662bb83e50b45 0x1dc247ec9311701) (w 0x13324b7c53d09d6 0xf942674a1d81ee 0x6040cd814c9477 0xb6c261414d82fe))) (q (q (w 0x3fc16a82ee85b7 0x26743c084c29483 0x1b34078478192c2 0x1a32078c1530d4a) (w 0xb3c50446238c46 0x21f643e856e8d9b 0x3f407f810101e1 0x12a428a85709413)) (q (w 0x299e1a6867094b3 0xe82584c18f1769 0x29961b882cf14ca 0x56c14e82771811) (w 0xa760bd89bd02b2 0xbb417580330209 0x2cae08c84de820b 0x2712597c75d07e5)))))))) (q (q (q (q (q (q (q (w 0x2cc60a9852d0a5e 0x27c2550c1531541 0x54c43549f182a6 0x1a960a986a490d7) (w 0x1aa2000c1530001 0x54c40246a982a6 0xe560a98394900b 0x1aca4fac15313e9)) (q (w 0x54c38846b382a6 0x1c4e0a987128e23 0x1ac2386c1530e19 0x54c38446b182a6) (w 0x9260a982488e13 0x1aaa47dc15311f5 0x54c4e246ab82a6 0x2d160a98b92938b))) (q (q (w 0xde25a6c1531699 0x54c43a437982a6 0x230e0a988c290eb 0x2e6a54fc153153d) (w 0x54c6004b6582a6 0x54e0a984809703 0x822240c121135d 0x16745c9c6b30df6)) (q (w 0x2ed635987109737 0xabe5a782af1389 0x2f6648b81d71129 0x18da5facb810869) (w 0x1b0a134c27504d2 0x1ae03582758d4a 0x1b0e0f086b30de9 0x2d12600c3950869)))) (q (q (q (w 0x30261d183a906d6 0x302e24483e10831 0x183c1bb8a6f147d 0x46c26f4a6f840a) (w 0x6fc2758574981f 0x9ec13c815e9827 0x1fde3fb8588987f 0x1b0e16f801b0d85)) (q (w 0xdea081c6a90205 0x13bc4fe42498492 0x34e06980f086f7 0x27f629385230edd) (w 0x3002620c2850c25 0x191c5294c438782 0x311e2e485b2988b 0x16c2624c1d7046d))) (q (q (w 0x312e2fb85b30092 0x31363b7875107e5 0x313e330852901a9 0x19f2628c1ff147d) (w 0x19344a04c5393e2 0x1a4c3434c559262 0x99c1a1871098af 0xb7c2c589e50e7e)) (q (w 0x1bf44ea895513c6 0xb3c0eb82310dfe 0xc4c46888b903fe 0x15dc2f582a3060e) (w 0x17ae44f8c550b7e 0xb7c1ba82670fd9 0x257c4ea82cf18a2 0x25542c586fd13c6))))) (q (q (q (q (w 0x16fc2bb81d70dfe 0x25024f2c2310e7f 0x29b2163c2c70bd6 0x7042ba45eb860e) (w 0x8dc39282de8383 0x24e2392c1d7059e 0x17aa62ac2c70b9e 0x17dc62a85b31896)) (q (w 0x142a163c2c71272 0xe5459745eb81fa 0x2e463898b90965f 0x2a5e17d83df152d) (w 0x18ca163c2c71281 0x2f7c493869b096a 0x2822625c5f50bee 0x4e262ac4c3003a))) (q (q (w 0x312c4a04c59835e 0x94c163824f059a 0x1dc629f87709897 0x250260cc53f1831) (w 0x1012625cc4b0b9e 0x16ca62dc4e909e6 0x17dc4a085d70476 0x6c0ef4c4b9896)) (q (w 0x984133858a98bb 0x60c0b9815a84c3 0x111421e85170aba 0x14845df88590aae) (w 0xd241d0874d0f4a 0x1a1445c836706d2 0x17dc127864f0d0e 0xb1c47382a304aa)))) (q (q (q (w 0xd9e14689c484ab 0x9564a0868f04a9 0x9544938691158d 0x1c4a12ac9410bee) (w 0x252221ec33d068e 0x11164ad897d0706 0x193c42cc0e91171 0x26964d283a0958f)) (q (w 0x250262fc69b124d 0x25845284c61958e 0x31961d0874718c7 0x250463083211081) (w 0x7fc0eb89e498c3 0x21c21749e58b7e 0x31a632788b898cf 0xa8c4988c6b93ca))) (q (q (w 0x193444f8c4b1272 0xc0c42c884098db 0x318463688d1061a 0x31b61a689c490b3) (w 0x2702633c4ef18cd 0x21644a04c6f878a 0x12d434a863290b3 0x2b9a638c5f50bee)) (q (w 0x154448d4ae787ca 0x9d40344c7395ce 0xfbc0808af684eb 0x23440ff8c7295ef) (w 0x312c49c85c10a42 0x1e7c1c889e312b6 0x1a1429086870ab6 0x1a3c31984870bee)))))) (q (q (q (q (q (w 0x12cc48785f70bea 0x249c4a0868f0c66 0xb3442c894518e2 0x17dc1278c61113e) (w 0x216616385f504a6 0x2b82487c193074d 0x1c2c1754c618722 0x31c639c89e30e17)) (q (w 0x227c2dd83c5079d 0x216457685db1262 0xea2639cc4b1272 0x8dc381874b0692) (w 0x22e40c9806503ae 0xa8c18683031082 0x227c2dd82c711ce 0x21642ed893115da))) (q (q (w 0x1d2c63588d08e97 0x227c62589390546 0x251442c85db1262 0x1dc4166425584aa) (w 0x18c412a892709d2 0xb1c42c8253049e 0x31ba127cc731236 0x75c11b86ff12aa)) (q (w 0x16ec62589390546 0x210403285db1262 0x2164576889f049e 0x44426e424f98d2) (w 0x21642f1824e84a7 0x13845e58138849f 0x40e070810284ab 0x842127c24f1281)))) (q (q (q (w 0x278c57342118092 0xb741d442c792b6 0xf3e2e083ce859b 0x1d2e52687bd071d) (w 0x93c2fa85f70c69 0x2a222fac69d049f 0x227c45c81ff0d9a 0xc34190831911a2)) (q (w 0x93c2fb8bdf1272 0x93c62f85f511ce 0x93c5638840849f 0x17d6294855a849f) (w 0xea22fbc4b90985 0x25e43f347718f6a 0xdc407e899312ea 0x1ef64e18a7a8f6b))) (q (q (w 0x196412747e78cda 0x21060eb82de849f 0xb7a42cc043080d 0xb4c175489f85a2) (w 0x14ac306867a9173 0x121c1ef8b7a91a3 0x246e2fe8be491cf 0x132a493c3c50d6d)) (q (w 0x12fe1f284bf0a5a 0x2d12498c6b10f9d 0xaac11b49398d66 0x1dd424b494583a6) (w 0x7641e6858c892f 0x25d61b686d28eeb 0x16b24bcc2890e25 0x19421045ad89ce))))) (q (q (q (q (w 0x2a26258856c9387 0x2b1e38681fd13e9 0xe52573c6630cd9 0x1c42576c0f701f6) (w 0x1e025e5c37306da 0x1b44e84be58972 0x19f41448b3093a3 0x317e04587ea9897)) (q (w 0xb1a634c63f0b49 0x4044fa4c6b83fe 0xe841118a3e98e7 0x2bde1038af68447) (w 0x31d6143828d0b49 0x608280010da9 0x29ec082c3c51335 0x9460ca82508dab))) (q (q (w 0x21e24cdc04302f1 0x3bc4fa4c7789de 0x93e127894098f3 0x2bb41ca83ef099d) (w 0x31ee1e584c29283 0x14bc26584711719 0x11fc052840a98fb 0xb9a63fc42b019a)) (q (w 0x17f43374c818a8a 0x144c28a8b249907 0x321e01b8232990b 0xeba644c6650cdd) (w 0xdc433e4c8b8546 0x323e14383a0991b 0x10d216bc6b305ad 0x14b4297866117ca)))) (q (q (q (w 0x320e1a68c829923 0x1c42649c6950d9d 0xf846004c9585a6 0x5c5be4c97878e) (w 0x5c00d823696fb 0x17cc2f887e29933 0xa9e153870c8be3 0x40e41880ef0205)) (q (w 0x12a333c6670869 0x17242c0404b814a 0x71e0d981c69937 0x8ca153c2ad054d) (w 0x1c34153828104ea 0x227a156c83113ea 0xab4118489f8686 0x28a156c83110d6))) (q (q (w 0xcbc3f140a38516 0x190c336428b85d6 0x3276614855a865f 0x325e1e083e7192d) (w 0x321a64fc4f517e1 0xb41194c878062 0x321e64384cf0066 0x17fa367c1a10d9d)) (q (w 0x328e33a8ca1889e 0x1072623c617188d 0x16a2652c3e700aa 0x3fc5724ca783fe) (w 0x32a60ff83f295cb 0x27ba12bc24f04ad 0x93c1be49ef849e 0x2a0e1278a8286fb))))))) (q (q (q (q (q (q (w 0xd621aec24f06b9 0x93c1ad4359849e 0xbd612782f486b7 0x28d2535c24f14d5) (w 0x93c0034a35849e 0x36127800c800f 0x2d9a008c24f0021 0x93c4f34b67849e)) (q (w 0x2e5e1278b9693cf 0xe22513c24f144d 0x93c4f94389849e 0x93e127829c93e7) (w 0xa9a14ec2d30fc5 0x27d413a822716a2 0xb4c14542279062 0xa76332829c8517))) (q (q (w 0x1c425a8c0070025 0x1ac459a4cab86de 0x1c00887a6966b 0x16e62e985b8995b) (w 0x28ea657c99d14f5 0x17945744cb19316 0x345a84cb38116 0x1b0a65ac01116a3)) (q (w 0x79c4764cb7982e 0x443a148ed8bbe 0x2e7c51a4cb9800e 0x32f62bb858a9977) (w 0x20b265fc39304ad 0x19d2660c8a501d2 0x190c16f4cc38692 0x21e627a8878998b)))) (q (q (q (w 0xb7c361825b0741 0x1b0e1a7884684b7 0x317a662ccc50ce1 0xf9c2674c5f89ea) (w 0x32ce27a8cb2998f 0x20aa14fc393053d 0x33264e5882301da 0x22cc665c0e91075)) (q (w 0x4d40e184ce999b 0xe4c31141c381e6 0x331e0808cc68c47 0x214e0cd81a710a5) (w 0x204e0cd81a31025 0x211a667c5e517d9 0x6846644cd18336 0x3356027812c99a7))) (q (q (w 0x335e15c82c104ad 0x78266cc5e50482 0x6cc42641e18de2 0x13d45444cdb837e) (w 0xe341c382569513 0x11ec23e8684870f 0x154c5924cdd8816 0x4fc1274cdf8a96)) (q (w 0x1b3e2a286ce99c3 0xb7a39dc6630e75 0x18d21a3c34703b6 0x338e2e986170582) (w 0x32b265cc00d1971 0x49c2ae4cad801a 0x4246704ce58a52 0xf1e1e38c4299c3))))) (q (q (q (q (w 0x310e06f80e70729 0x184a670c00f19c1 0x267463d4ce7851a 0x19f462083a099d3) (w 0x33ae24f85709883 0x33b61c38a8704ad 0x2ed2677cb430741 0x240a678c0e101de)) (q (w 0x210a679c11d022e 0x28ea67ac85b01ca 0x33944a749999332 0x10a2672ca490f4a) (w 0x22d267bc4a307a6 0x99c59a4cf9852e 0x33f62bb87f699f7 0x22ea67fc09702ad))) (q (q (w 0x294217fc30b05fe 0x331c6214d018f7a 0x1cc439b8c911492 0x4344814d038972) (w 0x186c2d9410d8212 0x341e28987da9a0b 0x15cc2b78a59093e 0x341a685c6951a13)) (q (w 0x324e6498a590882 0x95a686c5e50d2a 0x15146864905920a 0x15146854d0d8342) (w 0x343e26284ff0342 0x2fda61dc1951875 0xaa41d24d1197ce 0x1d3c14e89c506de)))) (q (q (q (w 0x158c41087a90f3e 0x27121d2c4870966 0x150c3ed4d13840a 0x345e2a587da9a2b) (w 0x301e2948c07129d 0x32c625c8cb114f5 0x5fa68cc78b1475 0x1ef43384d1b8526)) (q (w 0x34764bf89928f7b 0x252c21a8af70729 0x34864fa89fc9a3f 0x16ca691c9dd14f5) (w 0x182c53e4d258c16 0x29f61f287190832 0x1f963c386470fc9 0x2fdc693c037165d))) (q (q (w 0x1ec439c895b05e2 0xbca694c0fd0f76 0x1b4a179c3ef040e 0x1b4e33482d3178a) (w 0x2f164ad89e31a3d 0x25041f7820717cd 0x2ac61f58ab097cf 0xbc2695c0fd180d)) (q (w 0x3f41b887b51a06 0x144c28a80109a5b 0x27664ec84c29a5f 0x2fa25f3c57717cd) (w 0x24425f4c521070a 0xa746294d319962 0x1df42fe85fb12fa 0x19842bb84c313b2)))))) (q (q (q (q (q (w 0x34ce621843498a7 0x14b42978c530796 0xdc407e82f30fe6 0x23a406c84b91086) (w 0x234c1108315061e 0x266a629c31705fe 0xa2433e499b808e 0x17ec4be8c4a9a6b)) (q (w 0x1ef44ec877d069a 0xbb432382d314f6 0xf143308d2d1a06 0xdc43f984b91222) (w 0x2d5a625c84301fa 0x184c3a28b578406 0x31061b8867d1882 0x2854178803717ed))) (q (q (w 0x340e40788090e72 0x299c14485fb1661 0xbc433e866d16ba 0x277439c897d0ffe) (w 0x19841b887870efa 0xf7c11d85b49a5b 0x29242fc8bf70c6e 0xbc439887370ff2)) (q (w 0x184c1a6820303be 0x88433e8c410c16 0x19842e9837101fa 0x1bdc62187dd1a06) (w 0x39c1e584350e42 0x36425c8d2d0986 0xdc43f9852d0a5e 0x234c07e830f11d2)))) (q (q (q (w 0x88418a884305fe 0x312c25783171276 0xc3c47480d918a6 0xbfc4698221062a) (w 0xc5c4948933062e 0x251c68789288477 0x131467a8d0d19ea 0x184e18b89471252)) (q (w 0x184a37bc1430fb5 0x8ee11083150476 0x12e453d898b198d 0x130c3f2858c8c27) (w 0xaa4101828e8fcb 0x20843cf89c50142 0xe9425985630682 0x17e42be8b67090e))) (q (q (w 0x1cc45b440a19106 0x1f9405087f90b16 0xd74482825903be 0x184c4888d290c46) (w 0x1f745f386111276 0x10d439086f313ea 0x33d444180d913fa 0x2fbc60389471266)) (q (w 0x149c29080e701be 0x234c07e84b9130e 0x210c18788e90326 0xbfc18b8221062a) (w 0x2da44ec40a18476 0x1ecc2fd83cb0e62 0x210c07e84b90142 0xbfc4698221062a))))) (q (q (q (q (w 0x2c22050c3171266 0x19d45a788010e9e 0xd342fe86130ea6 0x2fbc4fe89c513ea) (w 0x261c29380e701be 0xa3e0c980fd0972 0x18fc1d2c7ff0cd9 0xf2c26189d913ba)) (q (w 0xdbc147457d8bf6 0x23a406c80a106d6 0x15f417f88d3061e 0xc5c42189330476) (w 0x28625c8221062a 0x1d5211dc72f0259 0x2004261866d089e 0x1944050428f8f0e))) (q (q (w 0x18465758bf68143 0x1f94104824303bd 0x1edc37a86fb05e2 0x1e1c3c186b30e72) (w 0xf146588a7b0c26 0x6842b946238972 0x22c4279869b095e 0x22b466485211176)) (q (w 0x3f406f80e70c46 0x36445283151056 0x1cbe050822105fe 0x10c401f829719b9) (w 0x130c25783bf084e 0x301445e877d0d22 0x179c279872f0f6a 0x37c0738623115a)))) (q (q (q (w 0x3f426280d90972 0x229411083151056 0x22ec18e88a705fe 0x28445980a11162) (w 0x1cbe547812c8c47 0xdc445e869115c1 0xbfc452862306d2 0x22c445d831d114e)) (q (w 0x28445d864d0142 0x1f761af88b48c47 0x27f421a89f517ce 0x301c45e88bb0afa) (w 0x261c29185270a42 0x64c07e80e701be 0x299c46147e58972 0x277439c87ff1636))) (q (q (w 0x23b465d47f98f0e 0xbcc3fc84c3077e 0x22cc347835f116a 0x218c06c80e70fca) (w 0x261c2908c07117a 0x229c0c980fd0972 0xc5441588bb063a 0xbfc05088a50442)) (q (w 0x14845f142f38c46 0x22f41798369130e 0x229c3118c070326 0x2294415831d01fa) (w 0xbfc18a80a11176 0x24ea050c2210972 0x145468342f39602 0x18041e885948c47)))))))))) (q (q (q (q (w 0x1fe62a98d168fcb 0x2d42461c3c513b1 0x24424c5c5131a5e 0x267426149d98f7a) (w 0xb3c1b882ed0e62 0x264c50b8a62951f 0x2762570c52f07c2 0x1a544a386610972)) (q (w 0x3a442149d98692 0x2a3e25c8a8e95d7 0xbb25a8c37319dd 0xb3c1b883df1496) (w 0x12e457589d718be 0x6cc43c49d78142 0x275c0798aeb10f3 0x1a544a380ed10b6))) (q (q (w 0x275e49980a113b2 0x27664ee87ff1985 0x16d25b3c3df0995 0x1a6c4eb4b698c16) (w 0x2f9e09f890293af 0x2b400683d10855 0x23e648188f90086 0x2baa620c4a30fb5)) (q (w 0x1cf2625c0a10612 0x1db4524876f1476 0x1cdc1e0852f0a5a 0xbb454787f30e62) (w 0xdc433082cf0972 0x2a3e4ea8cb68e7b 0xb7c5ae836f02a5 0x1afc4b08c1705da)))) (q (q (w 0xd243c9878b0e72 0x1afc12d4c53859e 0x3fc0e2825b8e9e 0xd241b8873d0202) (w 0x1afc65b473d859e 0x2c2a65bc7930f16 0x15ec11089110e7a 0x337605088d31202)) (q (w 0x1c842bc8af71701 0x1db45f287c31492 0x1cdc297852d1922 0xbb43f987310e6a) (w 0xb3c25c866106e2 0x15ec0798b0b0af3 0x312c05088d31202 0x73793ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,810728206269186100),(15,7674638256168252850309),(16,7379454324941129851014),(32,113260906021007),(37,7305658333200229924999),(44,8412530502476195242009),(53,178283314408939000453610389508),(80,761166618121920564),(81,1216014784571498502),(87,8301967182757513920662),(88,69823398966405338145874054),(93,45199228300413280565343183557747605510),(100,7674638251220450508936),(105,19949194611139032425480196),(106,4686022485559650885687),(107,1270064574820999191),(108,1491011),(110,59488956659663841706005026728650768388),(113,14093884482798926438455),(120,19949194611139032089935876),(122,9408879921819226218658),(129,243223518546944006),(130,13134550210373355118628),(131,8523368657784785150088),(134,136349710737540),(148,17114521793),(158,13208364209366676987945),(162,999920078253432979),(166,549711270910478341008260219022),(168,3837292106486395731976),(169,28317776298909169624835092882556359134184931999748),(177,62871706577752443885592712),(178,136354073288905),(180,571992890965196832),(182,123709488177287),(224,77379554481080115716956305),(225,6937158549382853949883288549777490),(226,28992069692),(227,9445746396615218012313),(228,115465033918161135642271766),(229,810742502202318980),(239,10773132750418941878276),(240,14315123785353289572356),(241,10773348927599370608644),(246,136353871831166),(248,126456656355462),(249,572010485298741280),(252,36876074875914471537483817),(260,10847144907794660253702),(261,10847144912193109417990),(263,1121523314164293729),(264,118761685573767),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(273,6491138615640223706682639711019045),(275,3456788386828373837507289138230258900228161540),(276,31435650338658765257310216),(285,19647332181193240051105800),(292,38085074311363111413989420),(295,549711874340253388804092797078),(296,11806353092076256960529),(297,999917878962077849),(298,569517707998561919609278242966),(299,102266259734690),(301,589385676195812714953657517110199597547526),(304,13134550210374361653293),(308,1071984268623061157),(311,1153052362061512877),(313,131401304367238),(314,178283313818643190094904737796),(318,16644276249),(319,38387896215219306691485728),(325,124833028297934009629335590),(327,71780786488830617435371558150727024644),(331,17114800359),(333,8560329690579020873862),(334,1860040527677186103),(335,9445881505701805949078),(336,9408695258289840373902),(339,14610298719827592028177),(342,27038962371691806019827908198121344988148683292676),(343,144294679032498808326202026140991415001134),(346,3837377678728076271624),(355,124825428261900238379884582),(358,11806208970290171781152),(363,163425616602537183589726994436),(365,6896266878035208551691605457813508),(371,9408852909568585629841),(377,1153061708984205414),(378,8301953676907440742550),(383,12282306612),(394,10268082216),(397,10268180520),(406,38387896201692564689485856),(407,25502253107),(408,126035017979635242799349786),(410,864795044384964763),(411,628940642424331266672850813070),(412,104466222637213),(418,25501851677),(419,11363649248705133297709),(427,572010485298724896),(428,869298644079460514),(429,869298643609600157),(430,851279847053607069),(431,140204444541150),(435,2251609936497372893390938420232236),(444,38085074315869460290191404),(445,7933005263191407771793),(446,106115691282594),(447,2941239),(449,1720444882952806462),(451,105015642783906),(452,9445881505702342918306),(455,13208364209916567396390),(458,1842008532686258180),(461,257522661627167870579594543126),(466,28723593324),(472,2695489),(477,887298196832829572),(478,896305396087570564),(481,13134550210374361784393),(483,262470492037462823644113813510),(487,3800484190580187365417),(492,125358017413317),(493,112163609419908),(494,125358017388676),(502,108202698242201285713911815),(504,12027664488512367419431),(505,12027736546106405347334),(506,12027736550504854511622),(510,8191327264457543311495),(511,1121523315305422983),(513,77379554490089514531528857),(514,963883583378350214),(515,1035941177416278150),(516,1035945575462789254),(517,1035945575865442438),(538,15053020595190753755202),(540,923326993851793540),(542,15089914069593136472110),(544,1148545463630962895),(545,986377388634980484),(546,124826276812127629019258942),(547,224307217989731),(555,1153052362061488304),(557,71637415128356456089854150),(566,886471457437845056170932953120),(576,136904298913975),(587,262472305868950137102397882384),(588,77379554490087314904653984),(607,12618144960200965808201),(617,8302034751047790600349),(618,19647332235249081641074710),(625,8302034753247350726816),(642,11843278096073809510408),(643,257511175503540295367743766536),(645,15237433991081509568534),(652,15034196124),(655,1540278906014343187),(665,8228094621575873159308),(700,21103644626025281086293080537660039190),(702,57181383311437),(704,140203303690438),(712,140754602934447),(726,8302025743298780012704),(727,68010194893611054185111712),(732,1148544911861424294),(741,1121523316177813670),(756,9150634525732254580777),(757,15237433991081509568537),(760,227056332455986),(762,1585336894333050960),(763,22817726532),(767,1639370194458083372),(772,130307430383788),(776,2109586025132282222282367259844616),(777,454911396019625991),(778,1648386740299874350),(784,1148545463832142025),(785,1117016417478754461),(786,1144045712428351662),(805,68010268698602297154412704),(810,11437553318590417354774),(819,123315119627687931564097602),(844,77077323026176458423279776),(850,1751936540138848260),(851,8191210140627708854419),(852,1769950938648330244),(853,519972560299795235629690440237428496515116),(854,549492485215731741),(855,89464347903039054343880729),(856,1751958533056086060),(857,1823994134176776196),(858,2941281),(859,22817759300),(860,27984953404),(861,99135643779503741924089881),(862,1026930678283411508),(863,3547445),(864,15237582613718174720038),(865,756690503667785768),(868,3318031),(869,3547409),(870,571992890495377446),(871,633902378285713624794976723096),(872,19647332212727234408218646),(873,38387453497858540018556983),(874,13135613061535889956900),(877,3449113),(879,3514649),(880,3547417),(881,9445746394417134305425),(883,3318043),(884,3350811),(887,3318049),(889,3252517),(891,1117005970977038491),(896,3449129),(897,3481897),(899,3547433),(900,1769972931565568044),(901,886458763716739087169086742566),(902,1783483730447679532),(903,124826092160020613624643610),(904,1819512527466643500),(905,1842030525603495980),(906,122408425186410819356295234),(907,1176501089039917271056484411686916),(908,108202919607636520111628361),(910,119688342092277903713206338),(911,14499618272979467206722),(912,14942340130748496445506),(914,257522055762161382530610438152),(915,3579091736498885148704),(918,154487692648470),(919,257515709381282286892631638024),(921,136901278072884),(923,5213193354406277880492423281041473),(924,3547447),(925,1878052727767580698),(926,21103644616117831246587456729781805096),(927,89767428043307229095829545),(928,122060220711095),(929,756685010740740136),(933,272378244514577812723161440294),(935,3547457),(936,3252551),(937,486442091439161376),(938,2150183033198643116711202311913476),(939,32946918275626545650696196),(941,3252585),(945,3449161),(946,3481929),(947,4685932415216370892853),(949,1026900988382969956),(950,1878068121400131634),(951,14610298737421724516418),(952,3579091724402780667936),(953,1945622115810689074),(954,13134550210374361489413),(955,1589840494832894014),(959,140202498285725),(960,229256362344525),(962,3984965149813350408228),(964,12950091770787864870978),(966,311992929939422362203222278210),(968,3449189),(970,15237582613718174720022),(971,864771401797632064),(972,1143994578694602878),(973,1535794549719973938),(974,981902380337037398),(978,3514721),(979,819735405523927094),(981,1035908187637710950),(982,684627416702812184),(983,126034354072493372836585513),(985,229255154540621),(986,4685896380920317272089),(987,3481957),(990,549494685379928124),(992,1616862093402554430),(993,3481959),(996,1040455222470844551),(1001,9187518998432269648040),(1005,136354073264332),(1006,9408960995956957691956),(1008,127558852329543),(1009,1860053722890649650),(1010,1044961021390299300),(1011,549498534945767497),(1012,9445804950009323200717),(1013,8302007721203017785480),(1014,886396201694690895436865437737),(1015,8486403092793753395252),(1016,98966516015165),(1017,4685896380920115945494),(1019,267426484283635815526437519368),(1020,140204377366732),(1025,3137845),(1026,32039596730626465721270276),(1033,88520953921552),(1042,8301940153461960220805),(1048,548888),(1049,31435650338658765123092488),(1056,11363649245956354228265),(1063,7563957791726800871560),(1065,88520954478620),(1068,1035941177416278159),(1072,188022327369783),(1074,140204444410009),(1076,140200686092433),(1077,2150190453584585897409895756611588),(1078,6936696433977169420421),(1079,108504818881517118028062745),(1080,2941237),(1081,1013422626637562001),(1082,14647012062339038109700),(1083,8486475169636828758163),(1084,8301940149613669589142),(1086,9445746396616225054880),(1088,12101519019901194674201),(1090,31133566403654604560826376),(1096,572010485097414688),(1103,169328750534692),(1109,1062977070777794597),(1116,1396149973305188390),(1120,11806353092076257116189),(1121,3984965149814424223817),(1128,14093884496543895789647),(1131,1117003217700716560),(1132,140754602934479),(1139,99139628843695908269137945),(1142,125907236135081),(1143,1441256895997812796),(1144,14429667475),(1145,140200014823574),(1146,1441187619047645216),(1147,14429692051),(1148,41210773955402871372180376287030837288),(1149,25994340335139282386731012),(1150,1026940575633997924),(1151,9445881507353825247377),(1153,136349240836228),(1154,9408686249990872645789),(1155,13245230645675735433224),(1156,119307279974472),(1157,119303454654488),(1159,11806353092076257017881),(1165,148380726297219542958095070402592029057028),(1171,186923755462729),(1176,1643872141999194156),(1180,2150098845719447346883892655210500),(1184,8296352310013454361379438493581316),(1186,89464348029149190027550728),(1188,12618036868861838114889),(1189,12618036870511105556559),(1190,210015244501054),(1191,188022797295638),(1192,779213455983091866),(1193,27985223757),(1194,3416421),(1195,232759024104956945363508576273),(1196,1148536666665377990),(1197,3383639),(1198,2810185),(1199,3383607),(1200,3416445),(1201,62870636653085369849487496),(1202,549498534677430352),(1203,549498534677430304),(1204,4501460470880117825568),(1205,4685909891720340357152),(1206,1013428127551529110),(1207,9445881507353757687953),(1208,1396183508611162134),(1209,13023973324872827199510),(1210,1720444884026400827),(1211,1013432525396541492),(1212,15089936610131060293671),(1213,122060287959193),(1214,3383679),(1215,3137917),(1216,846764701413171340),(1217,1144045712428294318),(1218,1148536666665328775),(1219,3579091736498884837398),(1220,13208364209916567396422),(1221,68010231742057156204273716),(1222,1715907196182986784),(1223,3137889),(1224,7674552683927042113669),(1225,1720444882952658999),(1226,3121461),(1227,1004420928095387712),(1228,13245226163519336554518),(1229,999908529421893767),(1230,3416405),(1231,31133566412661804285370376),(1232,9445746397715736682656),(1233,257506036793998641153001570312),(1234,1391648023146627120),(1235,1932097572764778528),(1236,1040450275608436886),(1237,4295295000),(1238,3449173),(1239,136904298913942),(1240,28412966863738020437475350),(1241,13208332683068834390054),(1242,14093884496543291547703),(1243,3137857),(1244,14056914437307206746182),(1245,977380085454143540),(1246,8191061518541202309262),(1247,1860020734655873062),(1248,107598235332395619655786537),(1249,99135754491495030840434713),(1250,262470492037476332793191841836),(1251,10330361346455935041553),(1252,7933005284632488460420),(1253,12080873497),(1254,1585320400316006417),(1255,140202229817497),(1256,972863841443651719),(1257,8560262140434176327816),(1258,3416373),(1259,636370097266199494948528250945),(1260,187473980825653),(1261,1724914395571945504),(1262,3514709),(1263,725165861937872960),(1264,1013428677844189334),(1265,3383655),(1266,38387195256937462955900969),(1267,106115355779234),(1268,13171443699621292458022),(1269,9445881507353825247385),(1270,8191340745016902598798),(1271,77379554463061318557016224),(1272,314470321470415540720478142508),(1273,9408654726442077364369),(1274,1787965337157812228),(1275,1860016886029533206),(1276,3121509),(1277,549472143445213220),(1278,119687567288493311217205314),(1279,4685765761687045423142),(1280,1157562003633455128),(1281,136892821962776),(1282,11437553318590417354790),(1283,122060220317767),(1284,26296571794562482897608708),(1285,99135754586070623149162501),(1286,8560262140434176311432),(1287,3121495),(1288,311994441502525245713119985710),(1289,274854729019115366590001463342),(1290,3449175),(1291,3137879),(1292,1724930340168548422),(1293,31435650401713008532815880),(1294,12617996332616565071891),(1295,9445804950007913455783),(1296,3449143),(1297,3137847),(1298,38387896201690914952200230),(1299,65894390187793823386845316),(1300,136352395337782),(1301,869283248969318424),(1302,27985395772),(1303,549492487161872416),(1304,549492486222348320),(1305,1387141674270367780),(1306,9445881505701738938530),(1307,7674633752568625479820),(1308,12618144956902162448454),(1309,12618036865013211799574),(1310,11806488200064608370720),(1311,1396149973036736550),(1312,1396163716931960851),(1313,4686022487209387999264),(1314,98967321116697),(1315,210562987049040),(1316,3514711),(1317,1400667318371532822),(1318,89464348029142593159110694),(1319,572010484829044801),(1320,25502408764),(1321,107598124629397786098835497),(1322,155035032059931),(1323,139654688079998),(1324,9445746397714998100125),(1325,1157562005512503348),(1326,3579091724402914983968),(1327,1026930679088717888),(1328,1585320401457127449),(1329,188022797295686),(1330,38385793119740276307787798),(1331,208915397091373),(1332,188572754493472),(1333,9445804950009255952588),(1334,100067437764742),(1335,4686022490505305563183),(1336,486444290596741180),(1337,3514697),(1338,257515709381291302889053274120),(1339,120411020517526),(1340,139654687866980),(1341,186923755389001),(1342,487338852971492297585246746294128803913796),(1343,136900472766504),(1344,114861087431616193937047612),(1345,9445804950009255690412),(1346,99135754459968184181399577),(1347,8191210155471317213334),(1348,68010268698594047796912273),(1349,70125667467949770584162437),(1350,1481701871268839432),(1351,8458012412680093514489480865792006),(1352,1720444882952634419),(1353,8560262140434175893637),(1354,26297162157928486757777430),(1355,103370500236976676494098519),(1356,140203706245310),(1357,22818627666),(1358,10330424401798990340103),(1359,421967749342159461738282148311800177803268),(1360,7748194942241065255946334895611948),(1361,1396146124611698710),(1362,1540278906014556182),(1363,10330505466592283009046),(1364,571992890830938144),(1365,89464237222577360865640456),(1366,62870636653085369849487502),(1367,25501859891),(1368,255044968012293734397450125334),(1369,7674624745369370738828),(1370,8191349768708831756430),(1371,9371909852130196578344),(1372,10537320595),(1373,140203706269883),(1374,176478126473248),(1375,3579028674008131698720),(1376,986391683225854092),(1377,16711385113),(1378,591805464962424588981524570308),(1379,17613609726801645310645872814238875652),(1380,19647332235247982129479712),(1381,8191075030989150511246),(1382,11806208974137992675345),(1383,549492487161913373),(1384,1441187618107924505),(1385,8191327255110284394548),(1386,124825649627337670324174870),(1387,7674638264415596716168),(1388,9445746394417134698656),(1389,196271013724220),(1390,1013428677844263110),(1391,1013430327178879174),(1392,4685864851325416120375),(1393,11474446838077608960055),(1394,1396163717401862163),(1395,25502253147),(1396,8560302678878136598664),(1397,16644243509),(1398,15089828501747556081668),(1399,9445746394417134690464),(1400,77379554463061318959366301),(1401,77379554476576516559077533),(1402,127558851551271),(1403,108211478896886720403791879),(1404,13208765030283403345958),(1405,7969930299079226622021),(1406,990895284665188509),(1407,9445746397716005191837),(1408,140754603008222),(1409,99135754491495030840434705),(1410,8191210148874247389329),(1411,7674750854956036792455),(1412,11806208974138261053457),(1413,141303889010814),(1414,8301827554674377588872),(1415,1396149973036507155),(1416,1116971876787560489),(1417,8781650092566125265041),(1418,1585336894333083680),(1419,571992890495205405),(1420,210015244632126),(1421,93701196901639459355156502),(1422,140754602877118),(1423,108202698242201285109932073),(1424,1148536666665377993),(1425,136354408882380),(1426,981897982156210240),(1427,62870636594536924620849285),(1428,14094708658021262041135),(1429,122060287959187),(1430,11437229051169969717255),(1431,252563344724350999821138575364),(1432,2576128491667288936085707345477676),(1433,3137817),(1434,262462633392378466706752110620),(1435,3113067),(1436,140754603008190),(1437,972895730905170070),(1438,25501859899),(1439,8560262142083443769477),(1440,70126110225837986101665990),(1441,1720444884831576111),(1442,14905446628855839596585),(1443,140754602934455),(1444,1148524020469465245),(1445,118761685827767),(1446,32038895664264827462058000),(1447,262470492148165809933201719312),(1448,115464222261428487545389103),(1449,1603340298196131876),(1450,1396146124343336982),(1451,15237289858300710666247),(1452,11437229051170506792998),(1453,1711543784623677472),(1454,25501900859),(1455,9408902454111484059824),(1456,1715941285204705342),(1457,13208337187768711176199),(1458,2576128490155799620174094440783916),(1459,1540340480276619346),(1460,1044962120431878255),(1461,15237506058024618049574),(1462,13134568226422474448964),(1463,118210252169382),(1464,210015244607582),(1465,7969916788280344584325),(1466,1153061707843354814),(1467,140203236450505),(1468,8560194582591139094664),(1469,99135754491495030974652441),(1470,1333122667058085893),(1471,1441221704109482016),(1472,224854557499398),(1473,140203236507838),(1474,1589840495638331486),(1475,4686022494356415168544),(1476,932341890627543180),(1477,127008023109777),(1478,210015244632158),(1479,269902968788186869195566759980),(1480,33551602663459632861003820),(1481,252559716987521837668862312452),(1482,127558852468911),(1483,77380661366798127675490449),(1484,74961075566961964667256977),(1485,2251607453362558651177463149805572),(1486,936844940499099788),(1487,17181958319),(1488,6493974569610130817159),(1489,15053002578593220976646),(1490,871608923411475773052359835680),(1491,1531283803736940626),(1492,7261894951168312449307894763348000),(1493,1765480330611507246),(1494,572016532814282784),(1495,4706088535477877643381044008779910),(1496,11437445232199360462895),(1497,11437445226701466550279),(1498,262463237744553761983627837444),(1499,1148538315999994054),(1500,140203236335814),(1501,1711434935858372661),(1502,122608969900183),(1503,1585320401457127453),(1504,9445746394416597770400),(1505,68010157747887788702957702),(1506,37726193094674034116331834788630563544042649567236),(1507,756688860172288040),(1508,1544804499364626494),(1509,14905541226988472623148),(1510,15101255833),(1511,9445777926760882086064),(1512,999917878961954969),(1513,25703694396),(1514,25703735356),(1515,572008833883742237),(1516,8412679160296561352741),(1517,3579091736497408442390),(1518,15237506058024617820198),(1519,1121527164670107745),(1520,3800484194429417701449),(1521,140204444467390),(1522,229256362385485),(1523,1116979029653635204),(1524,140204444229727),(1525,15200585535083281694728),(1526,9445795942809799827632),(1527,436899197472735254),(1528,9445746397715736633504),(1529,9445746397715669524640),(1530,32039854985043497655377926),(1531,12617964804669589348377),(1532,8781650092015966797969),(1533,136904097587353),(1534,77379554490089513994952861),(1535,572017632325910560),(1536,262470492037476332790507159556),(1537,981897982155882520),(1538,15237433991081979469849),(1539,4685909891719199383574),(1540,1000352269719158943043713048608),(1541,99135754568063921825587268),(1542,208915396993069),(1543,999917878961954963),(1544,9445746397716005183689),(1545,77379554481079565961142425),(1546,1153061707440578750),(1547,229251731570733),(1548,9445746394417134698641),(1549,1148541614534819993),(1550,8191295734861366821014),(1551,31435650307130816536387592),(1552,122060287959175),(1553,70126220946839223790018693),(1554,1153061708313141438),(1555,140754602811582),(1556,12027736547755672788998),(1557,118761685901462),(1558,972888030699503761),(1559,9445795942808457445521),(1560,1400686560898859058),(1561,10330505461644010897425),(1562,140204444598494),(1563,1720444884026662999),(1564,140754602958911),(1565,1585320400047841297),(1566,1076477972109123718),(1567,1067474069577007261),(1568,9150598490336890831049),(1569,224854557270022),(1570,107598124516805045628854313),(1571,140203236565158),(1572,89464348029142593159110664),(1573,9150409312207593341015),(1574,2150187984958800258232302042628102),(1575,572010484829069367),(1576,11437445230550093045801),(1577,466885021714928103888742983500573941317636),(1578,841825523876198501019786903575),(1579,1148554810150625470),(1580,7969700589106730508424),(1581,9187491977934352736390),(1582,1315079681447624741),(1583,1013420430365892761),(1584,140754602959031),(1585,27985436732),(1586,571992890965196848),(1587,70125630574459423940616337),(1588,13208422760010325221414),(1589,1022569908321486752808014635049),(1590,2150158270771006118245676865765422),(1591,107598235332395619991330857),(1592,1072180899449401205105204060198),(1593,119989097627488584571437060),(1594,13208337187768711503919),(1595,7933005268139679883414),(1596,1787965339506720774),(1597,186923755389005),(1598,14094852773211485651023),(1599,38552277361872608571644550915801882760),(1600,1148541614802862225),(1601,1711434935388610605),(1602,8302030241949530955840),(1603,846840451219166216171825692679),(1604,208914457526331),(1605,9445602264933595349041),(1606,14093884496544365289527),(1607,11806208974138462560295),(1609,348491517900018685580860841230456612692120),(1610,14905446623357811671084),(1611,262470492369504218070599090194),(1612,1333122667527872517),(1613,140203236565190),(1614,871608318874778997689204400134),(1615,9445746397714729664665),(1616,1639370194458026028),(1617,14021164861263834480684),(1618,99135754523020228232028167),(1619,108202919607636518030991401),(1620,807160482324201356930176049158),(1621,122105418783589787358388268),(1622,981897982156128310),(1623,229254953058377),(1624,463926292795432982),(1625,1013420430231675033),(1626,981897982156111924),(1627,6957114102009869903117384270626822),(1628,981897982156013608),(1629,1153061707238965410),(1630,13134568226422474448932),(1631,1148522920823586978),(1632,100067638968374),(1633,208914457567285),(1634,1711537187218432036),(1635,12617964804669790674951),(1636,12080873624),(1637,125354526933045),(1638,125356406407268),(1639,9445795938959898312873),(1640,756693258352263196),(1641,123707139039384),(1642,10330320810210796642311),(1643,102266461036706),(1644,60755385385630143480086664),(1645,1013398437112578076),(1646,349851483907823005539326419407258696474689),(1647,1148540514217754688),(1648,8191345248616529993875),(1649,9445881513402145546409),(1650,15827878425728094232601),(1651,1648378493358686271),(1652,229254953058381),(1653,9445746397716005118112),(1654,549700692219197857197966205078),(1656,32038969451243321323520006),(1657,136351724003460),(1658,16644276376),(1659,68010047270111171421732997),(1660,1148554806257565748),(1661,269902967459890680502558244892),(1662,267426484357436302620157837320),(1663,6936754982421794078853),(1664,572012683516780604),(1666,127558852403366),(1668,77380403053828803564667037),(1669,77078171598925146270990493),(1672,2109625644049759195788039638269977),(1673,17614360255192095367082413535133007911),(1674,1117016417613070540),(1676,15348154987922225438742),(1677,8191151602079091572878),(1678,1715941283325288503),(1679,267918644895784199447479418080907264428498130846236676),(1680,2150175607069896720337864199553028),(1681,235852022825033),(1682,127558852329583),(1683,252563344724350999822547959812),(1685,4685909891719199383577),(1688,9150485837117039239190),(1689,32039854985043497655148550),(1690,14093884496541143916583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e407e88791085 0x3b442d89010af6 0x312c66e80a111a6 0x1a6c585873713ae) (w 0x1d8460584348e6f 0x184c35c86631702 0x12e42be83c50f7a 0xb7c2c38cc28c27)) (q (w 0xd244ea89610d72 0xdc69049d7859e 0x1e2c17784cf129e 0x38407789d70e62) (w 0x3cc08788d3059e 0x3a442189010972 0x12560ca84949617 0x2e042ae855b0ef6))) (q (q (w 0x347c57b894b0a46 0x1dee07780e10972 0x253c177846f1a4d 0x298a625c4b9099e) (w 0x194a648c9fd193a 0x70a329c0a105b2 0xf9448881c387aa 0x133c1ef85811276)) (q (w 0x3bc0868c5300fe 0x3cc08788d301c2 0x3a442189010972 0x8a264ec5df0af6) (w 0x24ec0ca849307ca 0x8f40428c471042 0x13ec0cd8139009a 0x8a649484c5081a)))) (q (q (q (w 0x33640b281eb11f1 0x5fc0a08143027e 0xbbc1b481f502f6 0xfbc547873105da) (w 0x314c4a784cf0a42 0x220c48082210972 0x3bc07085df0af6 0xb3c076885b0692)) (q (w 0x11344ec84c283d7 0x96c14748f98896 0x168c2d4863f05d2 0x10cc47c855b0992) (w 0x1efc5d8877b0c2a 0x1f7c4a587310f42 0x4045c08cb7151e 0x15ec480822103d6))) (q (q (w 0x22c1a480ef01c2 0x210c25c819b1222 0xb3c076885b01d2 0x2aec12b41eb8142) (w 0x108c3f288ed0ff2 0x311c2c08239041a 0x4e40f5893b0c2e 0x8a4488808b0336)) (q (w 0xc2446980ed10b6 0x210c32985df193a 0x24a435180e90cee 0x1cdc1cb80a11106) (w 0x2944507894e8473 0x232c68088d484b7 0x313c3098934851f 0xa3e1a484b9051e))))) (q (q (q (q (w 0x312a12dc52904b5 0xc8411c4433859e 0x293c01a81028ca7 0xb7c2bf866e91f3) (w 0x15fe4ea89610eda 0x96c5288d1d11f1 0x1f041c74a0f8a52 0x1cdc0748838871f)) (q (w 0x96a39bc6530142 0x28043e0c34911f2 0x23e605080e905c6 0x275c40380e31401) (w 0x28407488f9105a 0x194c39b80e91076 0x2f82329c2390142 0x193432947378972))) (q (q (w 0x3a44d542398472 0x26aa47cc2210ca7 0x23e40504a018442 0x24c42ff42398472) (w 0xbb42bf873091f3 0x19841a484b90af2 0x1cf22bcc371059e 0x19841a484b90f7a)) (q (w 0x15fc43c89108aff 0x3b442d857901e6 0x2404110830911a6 0x34222bcc9290142) (w 0x251c11c81350a8a 0x3b442d81b30af2 0x1cf649480a111d2 0x12bc62f89ef1965)))) (q (q (q (w 0x210a43cc90b1222 0xe2c543473d8e7a 0x50c24f87da9263 0x2964441824f0ae2) (w 0x2db449d4a8f8366 0x11043c185d30f6e 0x2f862bd83c514f6 0x17e45f086031265)) (q (w 0x188c2b4861d0c72 0x12e46858cd7151e 0x151414f893104ae 0x8e444189290366) (w 0x3b442d8579128e 0x1cf442180a111d2 0x3b442d81b310f2 0x210c05082391252))) (q (q (w 0xf7c2e685808af3 0x314c51d84cf1276 0x251c07086131266 0x4344698015189e) (w 0x240425c80f3021e 0x1f022e6c0a10692 0x24ca39ec947189e 0x3b442d86130452)) (q (w 0xd24480830911a6 0x1cf42e685570142 0x2c2a114c8430142 0x173605084b90afa) (w 0x17344998c530385 0x43400a808b0bca 0x43c46980e11202 0x244405084b901e6)))))) (q (q (q (q (q (w 0x29444bf80e28387 0xd2450789468b9b 0x27d43ac8c908e7b 0x1dec21981010d52) (w 0x1cc43c587a10f7e 0x38425c89d70afa 0x109450f443381de 0x24ec2c08617188e)) (q (w 0x4e4219893303d6 0x234c076885b0336 0x240411c85e50612 0x70c488808b0142) (w 0x15e4114873d0cee 0x70e05088e91086 0x21f429c84a90fb5 0x2820f5c5750ade))) (q (q (w 0x28020e1c1c301d2 0x216a0e1c1c3072e 0x129431e422981da 0x28407481c28af3) (w 0x20ba2bec30b0387 0x284110882d0afe 0x1454601457f81b2 0x1cf62b985750a72)) (q (w 0x242c41184af1782 0x2842bf80ed106a 0x8e405080e90aae 0x15fe2be81c30642) (w 0x15fc3bdc0e91089 0x15fe0e183210142 0x32ec0ad827702b1 0x110460185130286)))) (q (q (q (w 0x1f062a28a59104e 0x133c41e83df0b01 0x9940a945819476 0xb7c339836b06de) (w 0x1afc4b082ed1636 0x16043c9878b0e72 0x15ec1a482cf0972 0x2eba132c0ef01c2)) (q (w 0xf6c67180030046 0x335c47681e70c06 0xa7e14f8931146a 0x1f0414f80f304c9) (w 0x209c06c85e3081a 0x20b4076882314b2 0x70c19080a118c2 0x2fc2132c5450472))) (q (q (w 0x20bc13288351216 0x70c19085570472 0x2fc2132c57f0a8a 0x3a4132429f89e6) (w 0xb6466442658142 0x2842c0c1a10aff 0x99613281c30642 0x2bfa339c0ed1099)) (q (w 0x128c59247c18a8a 0x21e619088388947 0x29f2309c3490c25 0x1efc30988cd0bc6) (w 0x29c435c85f90ec2 0x70c11c84b9078a 0x8e6050834901b2 0x8e4309c4331189))))) (q (q (q (q (w 0x3640e180a110f2 0x20e4219882c8473 0x8e4219c40d0642 0x8e605080d90386) (w 0x28406c8297051d 0x28443c86130af6 0x70c11c843301b2 0x70a11cc0a101b2)) (q (w 0x193441d428f8642 0x70c11c828f0867 0x15f413280a101d2 0x193447042399402) (w 0x284074823884cb 0xa3e14b88d48473 0xc7411c457d919a 0xfac60041c38386))) (q (q (w 0x151414f423987de 0xf7c5b446138342 0x23b605480cc90f3 0x5ea4ebc36f0411) (w 0xfbc54a46f78dee 0xb3c32a4a01840e 0x287e1b58caa941f 0x217253ec4f70ae5)) (q (w 0xc1ed4a8f81da 0x2c2e4f180dc95ff 0x8cc06e837f044d 0xb3c0eb89e50e7e) (w 0x404500422783fe 0x7f41f38a949403 0x2ebe021840496d3 0x2c2a581c4931605)))) (q (q (q (w 0x162c3dd87b10e0e 0x2c2e167857703ae 0x2f861f287930995 0xa6a145c95f0515) (w 0x6444e34bf1987a 0xf1a61ec817138f 0xc1c45243c78766 0x14b421a4c538626)) (q (w 0x324630c85b498bf 0x327641484f91125 0x32ae1d7833913cd 0x26c2055c0ab04ad) (w 0x240a659c10103fa 0x1142db4cb780ea 0x335e3d0855a808b 0x1c0c3e1877501b9))) (q (q (w 0x15dc398873512aa 0x208266ec2cf03ae 0xfe46484ce390d2 0x173c2e889109923) (w 0x2b5e15e8ad699df 0x57c0a1809b0fb5 0x20465b4d0182b6 0x51e0a38510996f)) (q (w 0x16fc681ccdd18a1 0x16fc65e4d0786e2 0x21e60fa8878997b 0x19fc33d836d13e1) (w 0x1e160eb87849a13 0x5fa65fc38b197d 0x122c2b04d0b870e 0x1bfc3c58c869a1b))))))) (q (q (q (q (q (q (w 0x343e3a383a0990f 0x1e6268bc30d1191 0x4e404080751572 0x152c65c47998336) (w 0x347e1ef829a9a3b 0x15d2693c0510259 0x3262694c4f70366 0x74416f4d2d8e0e)) (q (w 0x2a464be8a909a5f 0x2da269bc06d1205 0x151c2724b698202 0x1f962ee87e49a73) (w 0x2702648c5d11921 0x1a544b749c18b7e 0x32060d58c8092df 0xa7a544c1bd1511))) (q (q (w 0xedc402429f8d36 0x3c641880f0876f 0x9d2402c5c318dd 0x20c406942759062) (w 0x2cbe1da8b2e81a7 0x40a482c35d1209 0x1a6c309410381d2 0xece1d987548c27)) (q (w 0x325a3aac3b51899 0xed411c4c4d876a 0x35633080d48473 0x1d2a127c19b049d) (w 0x16fc585474b8b7e 0x1b4e1ba86d29617 0x2a8206ec1d701b9 0xedc16d4aa196e2)))) (q (q (q (w 0x21864308c4a85b7 0xf3a38cc5bd0e31 0x16fc66e43cf878a 0x312e0d38bc096e3) (w 0x31be190830b1059 0xefc2fc8ac50c65 0x1c0c06e4c97997a 0x14e468a4cdd93c6)) (q (w 0xe1c5828cec9a2b 0x1e1c638877c960b 0x34ee1bf85a698e3 0x5ea4fbc9f70dad) (w 0x9c1ee4d3d8286 0x34443238a9487bb 0x63c11d4d1181fa 0x1ebc37f423b80be))) (q (q (w 0x350603c81389a7f 0x212a6a1c1a10ae1 0x351e4528d4581da 0x214642880ed1159) (w 0x215a547ca8f1179 0x346c19b485781da 0x68468a85709a37 0x1ce43e1870a9a93)) (q (w 0x1c32385c7930f1e 0x1f8451c4d4b84b2 0x170c45947e192b6 0x2f2c1d14a399112) (w 0x353e15289c49a9b 0xd9a6a8c471165d 0x2a40bf436788e2 0x3326aac5431aa7))))) (q (q (q (q (w 0x355e054817f08ee 0x16d2149c29304ad 0x19ec1b4860b152e 0x14a43f086410706) (w 0x1c421c1c97d12b6 0x243a19fc33f0696 0xac411b434b8552 0x2a5e0188b2e8fc3)) (q (w 0x54a597c0fb1a4d 0x8da0a9c1d703a2 0x74411742cd859a 0x30ce0c78c329a4f) (w 0xb8c06c82cf02a5 0x5160a2801082a7 0x13342678527152d 0x1d3c38382cc952f))) (q (q (w 0x256c54b812c859b 0x8c0634a978dc2 0x192416f4d59804e 0xddc0fb8a3e9ab7) (w 0x357e05280c69abb 0x2102596c1011659 0xb3c42049a5934a 0x358e39c8c509ac3)) (q (w 0x3596422831f11d5 0x359e18f8319114d 0x2f12150c0a70541 0x3f44e34bc58a46) (w 0x208403089109ad3 0x1eec3838b7c80c3 0x16fc0eb8b0b197a 0x2a3420f4b0b83fe)))) (q (q (q (w 0xbbc3228d3a951b 0xa5c43f4a95952a 0x34443248a94997b 0x34ee29b8b009a23) (w 0x309a6b5c1ff1365 0xb4c5da4d6d870a 0x344607e8d109adf 0xf946884d7183fe)) (q (w 0x5fa688c5c103fe 0x122421a40438086 0xcfc6044d73891a 0x35d615283a6867f) (w 0xcfe19f8d7786de 0x35d23f0c0630fc1 0xaf412b4d7586e6 0x76402b88849af3))) (q (q (w 0x35ee3248840910b 0x1d52673cce70cf5 0x35f626584cd006a 0x27d2639c0ff18e5) (w 0x1c6449b4d7f805e 0xa245d54d818bde 0x360438c89b30e3e 0x1c7e24e88ec8e33)) (q (w 0x21aa476c3e51509 0x47417d4a8586da 0x36062548c029757 0x360e24d84a5000d) (w 0x2872505c05b1415 0xba42d44a1d8982 0x169a2d4c9e315aa 0x12420249999332)))))) (q (q (q (q (q (w 0x2eaa56ac5b10b66 0x2c2c49a4215842a 0xdc44454bab927a 0xdd433f4d859146) (w 0xcf416f4d878cd2 0x2e4c37c81dd0e12 0xbb408083470412 0x1ce435f8a3f15ca)) (q (w 0x143c28b41dd859e 0x55c22a85690413 0x2ce219ec0cf02be 0x1ff45dd4b398d2e) (w 0x17b40eb8b530f6e 0x3a445b47fd8be6 0x24fa5a9c93f0606 0x136a6c4c8cf061a))) (q (q (w 0x16c26c5c4e707ee 0x1a845fe4d8d8c32 0x36245a9883e97fb 0x18941344b53919e) (w 0x9a61258437094a 0x2eea563c1f7158d 0x30742b64d898bf2 0x45417d4c1d8a86)) (q (w 0xddc102838e9b1f 0x16c40248216871f 0x30842034d918b66 0x365602482fa9b27) (w 0x362a6cbc04105f5 0x21ac11a4d8b8a76 0x23ee01988fa9b33 0x1266273853b0931)))) (q (q (q (w 0x366e23a800d080d 0x304a6cec4a91969 0x6b45f94c138952 0x135c2044d9f8a7e) (w 0x48c08d83ba8813 0x135e00b812c8777 0x36861a683411661 0x1e7c09680b70ac1)) (q (w 0x368e07e8c050dae 0xbc426b8d7f0259 0x1ea439c86e1161e 0x368c2938435139a) (w 0xd04154870d0e26 0x2fbc1d183a7069a 0xbc6004d7f81fa 0x149c26b812d139a))) (q (q (w 0x1b6c3d28b0f05e2 0x1d243a6895f180a 0x3f45f78d7f0e8a 0x205c04388ac980b) (w 0x326c0248c469aff 0x34be1a88d2e9b47 0x31b25a7c2a9169d 0x31b64b086b916ba)) (q (w 0x136a017c02f1769 0x200c33e4da5877a 0x1a463488c609007 0x22b44448a391385) (w 0x151c65a49c38d7a 0xc343d3454d8a9a 0x369e0058005001e 0x36a6628837f1ad5))))) (q (q (q (q (w 0x17f451988710fd9 0x75c681836b0692 0x2c0098b0b0b7e 0x1d0c3d3800f000a) (w 0x193c3cb8321061a 0x21c600780050016 0xd2433088031465 0x182c190874303ae)) (q (w 0x221c6d385b306e2 0x21c443f8cbd0b9e 0x193c0098797039a 0x3c002800b1106) (w 0x734326887a839b 0x14c20e6c8271106 0xf8c20c45318f12 0x192e28a864a8f13))) (q (q (w 0xb3c07080ef0001 0x200e23789c48003 0x31e2438cc770649 0x11d4203487b81c2) (w 0x16941f885a290ff 0x1c8c66e872887e3 0x6b456c45a3859e 0x221e22a856e8b4b)) (q (w 0x2c12479c12111e5 0x13a426d4c778242 0x13ac08889e098f3 0x32f62a884e493c3) (w 0x135266ec34d143d 0x35ba6d3c2cf0692 0x135c58782ed00a6 0x135e36d8a21025a)))) (q (q (q (w 0x288606f80e70d65 0x30826b7c09102ad 0x1a545804dab8a6a 0x1a8425a81c09b5b) (w 0x190431f88c28383 0x15dc63a8ba89187 0x36be0388d5e9753 0x19d24abc18f12ad)) (q (w 0x2d026d8c74712c2 0x33126d9c5d507f2 0x2abc4204db592c2 0x2b32557c9d512c2) (w 0x27546da4acd832a 0x255408284c29b6b 0x2ea44e24105933a 0x12342b14db79296))) (q (q (w 0x36ee2008d8c9b73 0x3462551c1ff1545 0xd245644d199b6a 0x124c55e8acc9593) (w 0x7fc1f28a94957b 0x36f624f8a7c952b 0x2b72022c0450535 0xd0c5634add8802)) (q (w 0x33860cd8ce09b7f 0xcd60ac833502bd 0x37061a7818b0751 0x27a26e1c53509bd) (w 0x16fc2bb89c103fe 0x27a41e485a293d3 0x137a1e4c2cf1082 0x154417bc68905ee)))))))) (q (q (q (q (q (q (q (w 0x22d414b88bc93d3 0x1c344a583a706e6 0xd3421a874f12b6 0x1dc439d87a90f3e) (w 0x310c0c989fd0aba 0x2d7445b8a21168a 0x12e406f89f512c2 0x254c3994dc59152)) (q (w 0x27d4372813b1b8a 0x13f459780e501be 0x155c09288a9115e 0x25845ae819301ce) (w 0x22ec3d486e109da 0x122401a83b69b8b 0x170c53d8881083a 0x1945538733078a))) (q (q (w 0x1d8c45d8dc5115a 0x1ea43d180e70dc2 0x37164ce8193116e 0x146a6e3c6050af1) (w 0xd5a28dc437087e 0x35fc41543578a52 0x1a6e4c1950326 0x32d2513ca2707ee)) (q (w 0x372e286847708aa 0x256c2f58af509a1 0xc3445245eb81fa 0x25da57ac661136a) (w 0x37362b785750952 0x17040ff8bdd0e89 0x22d41cf860b07ca 0x2c0461c8685115e)))) (q (q (q (w 0x1fc455488bd139e 0x359c501818b0562 0x205c45685131092 0x127c25a84af196a) (w 0x222409284a91b96 0x13dc0d38dcd0642 0x1fc45ea89928317 0x2f560928d671406)) (q (w 0x2f7645983cf1169 0x25dc45e851517a9 0x62c53e89eb0a42 0x62e0d384f71b9a) (w 0x62a5eac60b1849 0x36c46e0418b8d36 0x373e1e788ac984b 0x37462e785e1116a))) (q (q (w 0x22dc0508dd39112 0x11042034dd58b76 0x196426d8b011842 0x29042608c309baf) (w 0x4646d24c3185aa 0x20aa6d2c4df023e 0x4841914dd98222 0x21bc2d34ddb8222)) (q (w 0x36726eec5770b82 0xac411a4d9d893e 0x378629f856e9bbf 0x15ba6f1c5151969) (w 0x262e5778a591316 0x375a6f2c53f0342 0x205a6ebc53d0c9a 0x370c1588d9d1832))))) (q (q (q (q (w 0xc2c0908ad11112 0x2aa440088a50e9e 0x21243f8818714a2 0x229c6eb88bd1bca) (w 0x2b46206818b1056 0x370c60ccd9d0b49 0x62c096882a9baf 0x61437188169bcb)) (q (w 0x375c0798de50306 0x378a0c2c18b1056 0x2bbc4c58de10a6a 0x239c2b946e38372) (w 0x20ac60c853518f2 0x1b743b281ad0316 0x1943718849030a 0x62c415831d1112))) (q (q (w 0x12bc2d2418595a2 0x22242df8185115a 0x13a432688b3063a 0x37322d2c69f116a) (w 0x109c5a081ad08b2 0x12bc6298d7107be 0x62c415869f09e6 0x373c45988890b7e)) (q (w 0x22246e888b31112 0x22d432688b3063a 0x27f22d2c5a5115e 0xd6c1d746e398e6) (w 0x262e1698ac691cf 0x150429b8de30ae9 0x2b46279829f095e 0x2b444568d1119f1)))) (q (q (q (w 0x314c45786930372 0xc7c415831d1112 0x187c4734ad19176 0xe1440b86870596) (w 0x2fa428586d7138e 0x22c434980fd10c6 0x2b4414b88b503fe 0xc7c4158c53115e)) (q (w 0x187e45d831d1112 0x142c0da86d71879 0x22d40ff8be90c3e 0x3f456888b1052e) (w 0xc7c62988891056 0x4a445d88af063a 0x3e40fe89f68a17 0x332230fc649153a))) (q (q (w 0x142e45d831f0a16 0x28445985bd19f1 0x2f72349c8b70c9a 0x1a4c444864d052e) (w 0x19c42fe8b348d27 0xdd41bb87ff0cda 0x22cc0a787f319ca 0x14a407e864d1586)) (q (w 0x20ac3308397116e 0x22f445d8c53063e 0xddc59a49f78a16 0x262c1764ac386ea) (w 0x2534407873905e2 0x19b433885fd1586 0x2b4633088b71152 0x121c165826f1505)))))) (q (q (q (q (q (w 0x2e342ad88170c16 0x1b844be87a5138e 0x2b4440087f50ffe 0x20ac18e8889072e) (w 0x22f445d8c53063e 0x19fa137c8b30a16 0x1e7c2fe897d1586 0x49c2ae8bad145e)) (q (w 0x39406f80e704de 0x195c32686591166 0x20ac3308397116e 0x22f445d8c53063e) (w 0x1af435d426f8a16 0x22cc1ef83fb115a 0x74c561867c8caf 0x39408286b912fa))) (q (q (w 0x182c3b0875f1472 0x2f7c32b88ad0d7a 0x196426d87d31166 0x19841cb88b70c9a) (w 0x22bc1378521060e 0x222418f882b13ee 0x22f445d8c53063a 0x17f45b241d38a16)) (q (w 0x25844a982f10cda 0x169c3e387bf0e72 0xf7c07985bf0aee 0x193426d84df1166) (w 0x7fc33088b71152 0x149429581d3116a 0x27dc457826f0a42 0x22f418e8c531112)))) (q (q (q (w 0x2b4a0e9c8bb0a16 0x137a137c5210a52 0x193445d46598242 0xd8c30d8a8293ef) (w 0x196c45d436386b6 0x3f43f941d383a6 0x17f4561461b8a52 0x1fcc336867101ca)) (q (w 0x314c2f580fd0fea 0x22dc32685d51166 0x22f42d28661072e 0x22c40c5882b0a16) (w 0x2e322eac8bb03a6 0x121c4be86330c16 0x375415a877d0bf2 0x22cc51c8a7b0fce))) (q (q (w 0xc2c44480650c9a 0x175445680d5114a 0x142c45e869f0cc2 0x74c458818b1056) (w 0x29b206ac4b91176 0x1262d885b30092 0x612285c6191969 0xc1c3e988ad1472)) (q (w 0x1a7c274864d063a 0x22ec0e988b10b4a 0x144c2858a6a8b63 0x121c2b88cc914b2) (w 0x22cc2e18521056a 0x22b40c5882b00ca 0x35429081ad053e 0x1a7c2e785b1115e))))) (q (q (q (q (w 0x74c45888bb0b4a 0x35418e888881ab 0x35645d864d1176 0x55a0e9c4a5179d) (w 0x364c5db450b8282 0x16c608c80128b4b 0x16e02d805313e9 0x34a2eac4ef17a1)) (q (w 0x132c4a7801d006a 0x1e7c4ce895b0986 0x12e4294855b0f42 0x326c6d1840481a7) (w 0x62c2898cc88bd7 0x29b61c888a49473 0x28e645d8a391161 0x3672536c0fd14d9))) (q (q (w 0x2e9a51cc8b11472 0xbb433689890c92 0x26744b089e31636 0x1ea43d0879f0e72) (w 0x205c45981950ac6 0x484259864d114a 0x28e424383fb116a 0x1a241b480d5114e)) (q (w 0x137c07986850c16 0x2edc1ef88bb1b96 0x2b0c1af887e9587 0x22ec6e58c21176e) (w 0x2b4614b88ba9587 0x2d745ad82a90e25 0x25844a98435074e 0x1e842938ad38e9e)))) (q (q (q (w 0x6542b187270f52 0x70c4444b358972 0x12cc45685bd079e 0x22a445a8b35102e) (w 0x3544538487116e 0x1a241b485031472 0x22bc45d82971b96 0x2b4c3d04b359586)) (q (w 0x205c0ca85630f52 0x22d43f783eb0966 0x22dc4548b3515a2 0x3544538a39090e) (w 0x372c34483690a06 0x19344598ac3115e 0x64c6024ac39176 0x37c5aa871695a3))) (q (q (w 0x3cc0908aa7114a 0xfa61ef83e91a72 0x26ec2788693115d 0x3f458d46939176) (w 0x160c3368391114a 0x22dc25c80a10986 0x10641f483a69377 0x1ae445a834d0b7a)) (q (w 0x12dc35e835f0166 0x26ec45784ed115a 0x39c5ae8dc51112 0x26744b089530ec6) (w 0x1e8c3a787390dc2 0x64c2b187a90f42 0x193445986931056 0x121c34483691586))))))) (q (q (q (q (q (q (w 0x28e42ab84551b96 0x10fc06a88a71176 0x1a4e18588a487d3 0xb2431a860b191a) (w 0x26ee45e86610bc6 0x17e44dd864d1385 0x25844be87630cda 0x12dc3d0879f0f46)) (q (w 0x115424384ed0ac6 0x22f4330843f0aae 0x229c51c819307d2 0xba4ddc8bb01aa) (w 0xbc4096867d050a 0x1b844be83a7161e 0x1ea43cf874f0e72 0x541a683410ac6))) (q (q (w 0x229422183711552 0x137c07981210232 0x22dc45489bb1842 0x19846e5848710c6) (w 0x28e40c983e9117a 0x253a017c0d5114e 0x30c6cb44438a52 0x110c079817b0302)) (q (w 0x256c4be894d06d2 0x157c3da879f114a 0x64c01788af0a52 0x229c51c8dcb090e) (w 0x22f4287843f01aa 0x14a457a402f87d2 0x110e3cf897d1056 0x158c2218bfb115d)))) (q (q (q (w 0x34c45744439056 0x20ac221818d17f6 0x121c1f488bd005e 0x229c45d8a391b96) (w 0x155c22a851701aa 0x198452d402f9472 0x22cc26185830cda 0x22dc32684b90386)) (q (w 0x254c2df8db68387 0x2d6c45984b90a06 0x22a4326851716ba 0xfa64b08557116e) (w 0xfa2221c62f005d 0x278c4ad87a90e9e 0x25840e188890f3e 0x115401787a1133a))) (q (q (w 0x28e40c984870ac6 0xfa606a88a71176 0x3cc1b480410301 0x271c128850f0706) (w 0xd7c40b8cb5117a 0x11546e584b30936 0x1e7c3d486e10e9e 0x64c24385630886)) (q (w 0x35445388bb1472 0x70c44483e9116a 0x25844ce88a5005e 0x64c24385630f42) (w 0x35445388bb1472 0x11e455a851a8387 0x604061817a8707 0xe0c65a84b70a1e))))) (q (q (q (q (w 0x22f4294894d06d2 0x372c55380f30d1e 0x1b84017855708aa 0x158c3cf897d0f52) (w 0x22ec51c8193090e 0x30e45680d5114e 0x30c444830b1175 0x34a061c8a50386)) (q (w 0x1a3c45e8519029e 0x28e42ab84870186 0x38a061c02f1176 0x121c52d8529148e) (w 0x35445388bb1472 0x145a061c0c3005e 0x60622a80d3887e 0x19740ce886d1b49))) (q (q (w 0xa141d341c390c6 0x22941b88c8d09ae 0x3cc5fd81211056 0x1e8c33088b71152) (w 0x1e7c4be87a90e9e 0xcec0e143838ac6 0x143c25b851914a2 0x22f42b187a112c2)) (q (w 0x32d4243802f0d1e 0x372c51c85570302 0x30c45788bb08aa 0x64c5fd882a8387) (w 0x27c4324878087d3 0x19841b88c8d05da 0x2d6c5ae8a5b0887 0x1d3c39c896112fa)))) (q (q (q (w 0x158c3d487a10f3e 0x140c01784871152 0x136c1fd88b501e6 0x13b426f8121114a) (w 0x35445383e90386 0x30c4578181196a 0x372c45d8a390aae 0x2d8c5d9402f88aa)) (q (w 0x15242a78cb48187 0x70e00e83b28303 0x32321d9c1111859 0x12c447f447992e2) (w 0x135e04c8464896f 0x36ea28bc3c10985 0x339c33f451b8b92 0x18be0368d5e8abf))) (q (q (w 0x1064210803107e9 0x19760ce8c7687eb 0x1e0629584890ab5 0x15ba436c07b164d) (w 0x130a4b8c573005e 0x270e07389bb876e 0x344a2a6c54d1841 0xf0c5ae85a70bfa)) (q (w 0x25544b089e316da 0x15dc2de87a10f3e 0x6ec16580ce938f 0x28e63f88aa88377) (w 0x1bcc2c686bb03bd 0xd0438689550ec6 0x99c30787a10f46 0x259c5c3855d145e)))))) (q (q (q (q (q (w 0x1bce2bb81930cc2 0x229a2d8c11f0b61 0x259e0d4819d0fe2 0x357a523c1ab0ad9) (w 0x14ec65a4a5b807e 0x2445c445358a6a 0x2ad634b8b74954f 0x1aec5058ba51235)) (q (w 0x1d943d48b6d0b1a 0x1b6436e86e112aa 0x15b22c6c5770b7a 0x674436491b836e) (w 0xdc4128486d8592 0x25544b08a809417 0x9c22e83da9503 0xccc135829287b7))) (q (q (w 0x11762538dae8527 0x1c62561c1f51a49 0x285c4da47198b2e 0x12ec39d4a1794c6) (w 0x2bd61588dc095a7 0x19d4141844d1389 0x2d6c5ae83a90746 0x2cd61958cfa964f)) (q (w 0xb9a5aac649198d 0x97c33742e7836e 0x2e3212fc34d0742 0x31925b1c94d051a) (w 0xbc25b2c371069e 0x292e25c80fd1496 0x35b25bac14102f9 0x11c2044ba78d2e)))) (q (q (q (w 0x2ece2a48bfa8813 0x35525e7c4f51895 0x17246c64bdd8356 0x74e2ee81d297d3) (w 0x2cd2476c5c111d9 0x17bc5c84b358bda 0x37616780dc9723 0x36ca582c19d1609)) (q (w 0xf140824bfb886e 0x8ee158823a820b 0x2a52122c245169d 0xd3c6124a958b82) (w 0x9566158254969f 0xaba55ec1951579 0x20c40004245848a 0xabe59b8b268003))) (q (q (w 0x330c6da85f91155 0x22ae1a48961077e 0x2c9e35081bf193d 0x70e2618b370385) (w 0x155c27a88530ad9 0x306634a8d3a980b 0x309628985391a85 0x70a584c34d1611)) (q (w 0x17c421a41c397ca 0x3dc07e8aed05ae 0x17cc1238bbb01f6 0x91e57684350bda) (w 0x121216bc5451b59 0x14b42af4485893e 0x157e33387df086a 0x23f2333c6630ce1))))) (q (q (q (q (w 0x310a47ec4a9093e 0x16c576c12d01f2 0x30f6295871d086a 0x14e57680531885) (w 0x2bb60c980fd130d 0xb3c60b8a1f14b9 0x7450486b30692 0x40407f899d0986)) (q (w 0x12e42ae89870f42 0x57c13880289897 0x114e22a8453066a 0x11725accb590461) (w 0x144c201445d8126 0x8cc00b85a28807 0x75c0ff873f1466 0x16745e48bf698a7))) (q (q (w 0x33741d3459f8b3e 0x2cbc5108b451812 0x2b1a5e4c6e10e9e 0xb4c32182e504be) (w 0x1a546304c6585aa 0x14fc4438ad898c3 0x28de25a8a3698ef 0xdc41768c6505e1)) (q (w 0x34f2632c2e301b2 0x327e2a58c9b8336 0x147266ec1670d11 0x15ca673c4e91b86) (w 0x11e222ac56f08aa 0x1f1c3e187391016 0x170c392447986e2 0x202e2e18c488e4b)))) (q (q (q (w 0x29aa624c0810271 0x11645a04cfb8c16 0x63c4d14d13884e 0x27bc5744d2580be) (w 0x50c289851093df 0x1ce43a782229a77 0xece27783b28447 0x2f7a3a5c1ff0e95)) (q (w 0x32cc5c04d3d8c2e 0xa6a6a1c2cf0972 0x27f44a44405880a 0xfbc080839a9aab) (w 0x35b615885068737 0x1a2235ac6b50ac5 0x1444d14d8d8a96 0x102a6c9c20101f6))) (q (q (w 0xfec6334d978ba2 0xf8c437898898cf 0x2e8a437c5c30c1a 0x191453d4ba39886) (w 0x2d1c45243c38786 0x22ec5e488bd0d1e 0x15745ae85210a52 0x26744ee87a10ffe)) (q (w 0x64c45488b70f0e 0xf2c4fb8ccc968f 0x12e40928b470986 0x252c67c49f7915e) (w 0x256c39d876f1176 0x22f43d0879f0276 0x1b944fe8d750aba 0x2cbc51089f50e22))))))))) (q (q (q (q (q (q (q (q (w 0x22dc3a786e116b6 0x3944fb81931152 0x2d7425c80e701be 0x25043ee413b915e) (w 0x148c45d88bd086a 0x157429085290a4e 0x22dc09d87930f52 0x37c4fb81931152)) (q (w 0x4ee45784b901ce 0x1e945978d210ab9 0x4ec40087ff0dc2 0x22a445b80df01ce) (w 0x4ee4fb88af0326 0x157429385231a65 0x27a4452473b965e 0xe8c45e836b0d1e))) (q (q (w 0x2d74400874f16fe 0x35445388bb0682 0x17f46d883a88fbb 0x306a4a0c2ab069a) (w 0x118c30449e9895e 0x1a846cf427b84f6 0x27de2948b6288c7 0x28825a3c3851569)) (q (w 0x64c2b14c1b81f6 0x13cc09d88b0999b 0x35445388ad09da 0x37c073886a9a43) (w 0xc8a699c5fd1bba 0x35409282210d22 0x34cc3fb46919176 0x15ec45488b70d7a)))) (q (q (q (w 0x15dc03285c3081a 0x165c20687ef1a67 0x8044ce89c29b3f 0x1aec6ee85fb0ec2) (w 0x15dc03285c30fee 0xf7c29f8c788fef 0x22bc35e886f0fee 0x10342bd88b71b3e)) (q (w 0x1fde34888bd1176 0x21be34d84e90309 0x1abc4a289271a9d 0x203c4038707133a) (w 0x157a357c0650b86 0x16dc0fa86af1886 0x22a445b83e707be 0x17ec3f346af916a))) (q (q (w 0x133c07382468fcf 0x26744b0895b124e 0x1abc35d87610ebe 0x10342bd86bd1152) (w 0x91e33084b90fce 0x14bc35d895d0995 0x22bc25c824707c2 0x22d42e786bd10de)) (q (w 0x229c34888bd0fee 0x10342bd88bb01aa 0x29b434542478b86 0x182c3308c8c8997) (w 0xf7c2dc85b5117a 0x229c3c58807099e 0x1af426145b981aa 0x7d42dc899d081a))))) (q (q (q (q (w 0xc8a348c8a501fa 0x1abe06a81250442 0x34ac45e836917c5 0x64c0728c4b0a42) (w 0x22dc45280d5114e 0xb4c26a46bb9152 0x2a9417647f78682 0x3232437c95f12b6)) (q (w 0x292c39c859b101e 0x3f425c859f05e2 0xf9c621459f86e2 0x157c39087cb0b8e) (w 0x1cc439c8be5101e 0x2f943aa47cb8cc2 0xdc2e585b90d22 0xf7c3e582f103ea))) (q (q (w 0x12e42f182211152 0x14b4297837101fa 0x19842cf88b50f6a 0x229c45b80a1114a) (w 0xb4c4bc45b981aa 0x97c176855f191a 0x1fd439c8be5101a 0x1e4c3c58a490e8a)) (q (w 0x16e4267886f1496 0x1ed41b8852f0b3e 0x28425c88a90cc2 0x3f406a88a7116e) (w 0x167e452818b1056 0x16e62cf82d71179 0x97c2e5ca210e21 0x16643b682d305ca)))) (q (q (q (w 0xb964b08207040a 0xda43238bd50b55 0xbb22ccc2f105de 0x166417286431872) (w 0x1ce43e185b9116a 0x1e4c3c5878f0e9e 0x12e434d88a917ee 0x35445388b70142)) (q (w 0x22940c5882b01fa 0x333a050c59f117a 0x1fac22d823f847e 0x1fbc279864d095e) (w 0xf7c2f1869b0b2e 0x167c45e80a119f2 0x63c0b440a18616 0x35e2172c36d0682))) (q (q (w 0x2d846444599858a 0x18f431d85f90c16 0xb9440b84b50b32 0x218c194834106da) (w 0x198434d818b1056 0x1cca172c0d5114e 0xa5c45e82e5048e 0x22240c5882b0b9e)) (q (w 0x27c4f642478142 0x3cc4e58cd312ee 0xac43658a8d017e 0x2dec40b8769031e) (w 0x121c25a84a91b3a 0x10343f7882b00ca 0x2ea04fc8b50b82 0x8d40f181fb04c6)))))) (q (q (q (q (q (w 0x2ee38386cb046e 0x22f430e84cb1475 0x23b44a483c70a5a 0x1b1c05d87690f26) (w 0x37c51089f50dea 0x19445488b701ce 0x119c2e08d930972 0x25dc6128cb5079e)) (q (w 0x2c240738d988177 0x3dc172874f0e0e 0x25244ab88bd0f26 0x2ec52c85210a8a) (w 0x1a6c45488b70342 0x22d42e0840d0fde 0x3324158809f0972 0x19406a88a7031e))) (q (q (w 0x62c05088891056 0x32d41628aa68177 0x218c6128b0514b2 0x1fa445940bf8356) (w 0xb945ce8d330c4a 0x25dc2a188bd0126 0x6ac04f869b0a8a 0x1fbc45a80bb102e)) (q (w 0x332406a88a7081a 0x62c05088891056 0x18a4010859483c7 0x7c6ac8485018e) (w 0x4c05488b3011e 0x47408b8cb5079e 0x25c405f8a590812 0x6ac6648c2503c6)))) (q (q (q (w 0x229c04f80bb102e 0x22240c5869b01aa 0x91c45a840d0142 0x22cc0508dd28043) (w 0x20ac35780210bb6 0x8605088890316 0x32d204fc1a115e1 0x684612809f1782)) (q (w 0x22b469084af1992 0x1a6c05088890042 0x25c2010c18b1056 0x13a434d85350342) (w 0x376a050c021115e 0x2ee01088af01aa 0x22945548cdd1179 0x1fc467380bb0616))) (q (q (w 0x25c42b581830142 0x13a406a88a70a6a 0x28634d8021115e 0x116422f823f15d1) (w 0x2ec29f856a8177 0x178c050869b09d2 0x22ba05dc021115e 0x28e205fc0210a7e)) (q (w 0x25c42b581830a2a 0x22d414b88bd017e 0x2ec45681850b7a 0x193418588b3114a) (w 0x22bc27480d5114e 0x286050869b0042 0x28405f8ddb09bd 0x8445784e901aa))))) (q (q (q (q (w 0x370c0b085108143 0xbc6ce85351bc2 0x13a434d80a10952 0x10c2010c021115e) (w 0x2a2a050c3d50106 0x298441540bb8106 0x19fc40687a50642 0x16c426f8521017f)) (q (w 0x22c445e866106e2 0x47606a88a70042 0x15440b0c5b109bd 0x60426d411d823a) (w 0x1484521418593a6 0x229c1b886610317 0x6ae01088b101aa 0x25f422141e392f6))) (q (q (w 0x1ea43d0879f0e72 0x11e410285aa83f7 0x205c24889f1138a 0x15dc0a1815712ce) (w 0x10c44598a27004e 0x333424380a10176 0xcec1a6852b03f6 0x1f7452188911092)) (q (w 0x78c41586ad02d2 0x22dc43184df01e6 0x229c1b886611152 0xf7c01088b101aa) (w 0x6140d583fb116a 0x9e08e85e70106 0x2860038d830175 0x9c05dc54907d1)))) (q (q (q (w 0x229c0c283f70142 0x179c01088b101aa 0x3362013c11d0106 0xe2c0f88cbf03ca) (w 0x2c8405085470d12 0x9c45e868f052e 0x179c08e80030106 0x101c5db402790c6)) (q (w 0x205a050c43f052e 0xe0c243849310da 0x1ab40b48849069a 0xdc4521852109be) (w 0xc05088bd0cc2 0x229c05d8027115a 0x47601088b101aa 0xdc42d8818b09bd))) (q (q (w 0x35445380bb0cc2 0x2820c2c0211162 0x4740c288bd0a9a 0x3762050c43b004e) (w 0x9bc2708a430326 0xdc43308437080e 0x8445880d5114e 0x163461e411d804e)) (q (w 0x22444e380df1b72 0x20ac1ef81930de6 0x22dc615811109b6 0x8445883711152) (w 0x119c2de80d5114e 0x1af408e8cb50302 0x28445a864d1166 0x9c45680150006))))))) (q (q (q (q (q (q (w 0x22c4200826e823b 0x1b8402941858042 0x2d5c636418b8f0e 0x14c36c86d71886) (w 0x137c07981111056 0x22b406a88a70d7a 0x22a445b8435004e 0x61400384490c9a)) (q (w 0x224452185210a56 0x22c433083710142 0x47406a88a70042 0x476190882a8143) (w 0x8445880a10326 0x29aa050c0d5114e 0x21fc32684370c3a 0x1a3c00184db080e))) (q (q (w 0x9c2a885e3052e 0x58434980a1117a 0x2fa050c551004f 0x28445e866106e2) (w 0x8445880d5114e 0x9c290830b114a 0x20ac08884e0804f 0x20343d2855d0326)) (q (w 0x22c42a888bd1326 0x148406a88a70042 0x2845a588a48143 0x2fe06f886a8143) (w 0x22d42bb85bf0b4e 0x11242ff857b0cae 0x35d435887cf0302 0x1d3c4f187630682)))) (q (q (q (w 0x1e8c0738a2f04ce 0x15745d687a90f3e 0x22a445b882b0326 0x35445380211162) (w 0xf7c29080271112 0x154445e86610142 0x1b9c52a8ad282c3 0xd041a68bcb13e2)) (q (w 0x2b3c5218bff0f42 0x616330855d145e 0x229c45888a9116e 0x112445e852101aa) (w 0x3c20d5c5510042 0x76420e84bd00aa 0x2674082876314f6 0x157456787a10f46))) (q (q (w 0x22c445686bd0b86 0x15ec06a88a70042 0x22d40d5818083c7 0x9c44481e307f6) (w 0x198405083df0a42 0x5840928551117a 0x6ae0438c588303 0x4fc35c833b02ad)) (q (w 0x1e420e80130ec2 0x296c1ef8c59009a 0x6ac45686bd0b86 0x205c42484ad0126) (w 0x2ec0ca818d196a 0x229c2bd81810306 0x222401088b101aa 0x28426c847b004e))))) (q (q (q (q (w 0x25ec050c73302c2 0x35417183228177 0x2292013c0bb004e 0x9e05080270cb2) (w 0x34a050c0f309bd 0x4ec45340bb886e 0x84458802701aa 0x34c185888881a7)) (q (w 0x12cc0ce8c7e82c3 0x205c14b80890592 0x34ac5688cc9117a 0x179c0b088a50d76) (w 0x229c09288a9116e 0x22bc01088b101aa 0x34c44483bf004e 0x58632686bc81a7))) (q (q (w 0xfbc03540d381a6 0x1b84568886f025a 0x39c3c3877d0d76 0x12e406f8cb10986) (w 0x34ac45e8297116a 0x22a445b88a501fa 0x22c406a88a70326 0x34c01388af0042)) (q (w 0xc2c32688b30442 0xaac4c68c8280d7 0x26dc6ba40d3869a 0x1ac09d88888303) (w 0x22c401380d5114e 0x47608e806b8042 0xf7c24386b5163d 0x1aca09dc42d0862)))) (q (q (q (w 0x1edc19f8a410eea 0x1ae43c187470e62 0xe6c09d83bf0986 0x280c2bb85bf03fe) (w 0xd5c45e8297116a 0x22dc42487f1031a 0x1ac06a88a71152 0x22bc25c80211162)) (q (w 0x94209dc5e1004e 0x17f413a86b3143e 0x162457b87751482 0x22d42bb85bf03fe) (w 0x1edc07188bd052e 0x1ce44ad89e312fa 0x1e1c3be87830e9e 0x1ac45488b70986))) (q (q (w 0x12e401088b1081a 0x22243998027115e 0x6ae06a88a7023a 0x293c65a877f1179) (w 0xf7c0178475094a 0xefc0f1c42d0862 0x22c406a88a70356 0x178401388af0042)) (q (w 0x47444487330276 0x4760358a03009a 0x1cca0d5c06b1405 0xa5c18a88b5079e) (w 0x22c40d58c4f117a 0x20ac01388af0042 0x47608e88ad00d6 0x22c406a81e3114d)))))) (q (q (q (q (q (w 0x178401388af0042 0x56413b809c8357 0xbe01784a502b6 0x22f4330852904fd) (w 0xf7c4cf88b5052e 0xac409f802f084e 0x35fc04380810026 0x66c0d58dc900ea)) (q (w 0x35445380211162 0x9c4578a03023a 0x20ac18a88ad0bc2 0xbe32688b300d6) (w 0x29043ba89390469 0x7fc2bb85bf15ee 0x2d7445e8297116a 0x25f43db87ff01c6))) (q (q (w 0x1ce4383895b13c6 0x1e1c3be878313ba 0xbc1df84b90986 0x22a445b864d1166) (w 0x35445380211162 0xc5408e8027115e 0x21240358a031056 0x176c3018634805f)) (q (w 0x22cc3058591146a 0x26cc65385210546 0x1c1c4f182c7046a 0x47443187690ebe) (w 0x9c45787ef0d1e 0x22d40ff85c1081a 0x20ac18a8a03052e 0x58420e409d80d6)))) (q (q (q (w 0x22d43f785c1013a 0x9c457809d852e 0x1ac4158315023a 0x22f20b0c02f081a) (w 0x844588161189e 0x1ac5018027115e 0x27445e402f805e 0x16fc4a98bc4813b)) (q (w 0x1d143a3877101a2 0xac40758013116a 0x35fc040829715ea 0x22cc45e813b00ea) (w 0x103432684b906ae 0x9c45788a9116e 0x229c1a7818d029e 0xbc501831501aa))) (q (q (w 0x1ac41580211162 0x22b41ab809c8027 0x6341a783150026 0x1ac415811d005e) (w 0x844588027115e 0x36e2009c0d5114e 0x14c21a40218f42 0x864a98020804f)) (q (w 0x2db2009c65b0025 0x244559402f93f2 0x2766418aa080d7 0x3461a782af0ac5) (w 0x3562ad844d0cd9 0x3ae16584b3160d 0x1ac2009c0131175 0x2e9c2f5411d86de))))) (q (q (q (q (w 0x2efc29180d08277 0x11fc42c40d1831a 0x1ce43838b5882c3 0x15044d041ab83ee) (w 0x7c6188801283c7 0x4a0fdc54119d5 0xdd4198423f86b2 0x2cb2123c66905a6)) (q (w 0x5545ce426396aa 0x556053819d02fa 0x99e09c80850649 0x28ca137c2891721) (w 0xd6a111c6bf0446 0xb544c542758702 0x9fe63e8d7c84ef 0x3a4163c64f0025))) (q (q (w 0xe1434e8b1c85ab 0xc461d6836285cb 0xca669789951819 0xcc625c8cb310f5) (w 0x113466b4359859e 0xb6a1b1c5ff17ca 0x1fec2458491135a 0x2eb43368965032e)) (q (w 0x1f4407080ef06c6 0xca465983590dda 0x3b441886610a52 0x10ca16dc2cf0972) (w 0xab21acc31f05aa 0x289461880ef06ea 0x7fc2bb85bf0e7e 0x347a156c2cf03ae)))) (q (q (q (w 0xab441e876707fe 0x20fc25c85291966 0xb3c3308329106a 0x89a1b1c829105a) (w 0x3bc1778233005a 0x16fc5b8873f01c2 0x20dc3e9883d03fe 0x75c41a883f06c6)) (q (w 0x89e41682cf1052 0x182c19d8c8b0e95 0xda42d18c571082 0x20f42df8d0301de) (w 0xb3c1138845052e 0x178434e8307105a 0x89e41a831d1052 0xde433581ab0ee5))) (q (q (w 0x17f407785a31082 0x15dc2df8b0b1a06 0xd8e16784b903ae 0xe5c1b182971079) (w 0x211418e8829107e 0x17d21bcc307105a 0xfcc6148471170a 0x32cc3ae82ad0ece)) (q (w 0x20c41678d430652 0xab629486610972 0xde415683071059 0xd6411384ed106e) (w 0x20fc41a831d1052 0x89e163831f05aa 0x11ec60185151991 0x143416c857b1a26)))))))) (q (q (q (q (q (q (w 0x178421984af0aea 0x20d4485869d053e 0xb1c11380e91072 0x2f046564227863e) (w 0xa3401a8bb4863b 0x3bc52183510686 0xd5c5ff898701c2 0x12e4294896b0cc2)) (q (w 0x3a40768a2a851b 0x89e1638227063e 0x1d5a1acc5391a75 0x31cc2674379889e) (w 0xbf617e80128707 0x2cfa1c4c53d0711 0x371a1c5c5d107f6 0x365c67b42c38586))) (q (q (w 0xc27a808115d2 0x15d21e9c3d3086e 0x109a1eac5730a1a 0x48c08d83bb077a) (w 0x279c1ad8afc8237 0x1e82091c19f0576 0x138215dc55d1b6a 0xf5c00343bb85f2)) (q (w 0xfa623e8c5a87af 0x15d21f9ca6909a1 0xc1c41743ff8956 0xd343894409861a) (w 0x10c6691872a885b 0x277439487b70da9 0x16400944438e56 0x2324186883880b3)))) (q (q (q (w 0x29aa226c2c701d2 0x11e662d8437093e 0x20da23dc0e9105d 0xfa423c447d81d2) (w 0x28b43c543e98d36 0x12e42db83df099e 0xbe433080f308fa 0xc34183847b0692)) (q (w 0x4842e7864f0026 0x1454289800688f3 0x11fe3278d4688fb 0x11f2265c4af13dd) (w 0x29f42b7884b093e 0x4bc2658bbd01da 0xa6c1f48cc10262 0x193423c864f0026))) (q (q (w 0x88400185cf0d36 0xc2c07488288007 0xa6e3278013061a 0xc8466043e98006) (w 0xc1f4888b0c9e 0x1dea147c28f0007 0x193c0098297061a 0x3302001c003051e)) (q (w 0xb54416428f8626 0x46608c87a687d3 0x42c2028bbd1b79 0x11402383bd0996) (w 0xc8427b8131025e 0x1a6c2e7886707d2 0x1eb2022c44d0006 0x4c08b810b81d2))))) (q (q (q (q (w 0x16dc023830d0c9e 0x11417c85cf0006 0x2e042af4003889a 0x32943f3804598fa) (w 0x19844d788370972 0x1d8441f88310b2e 0xd243d788070f16 0x4c1e285c30812)) (q (w 0xc34414864d1076 0xc2c226864f0006 0x3324669873c825f 0x242c41a84af17f6) (w 0xb5414b8845025e 0x1a6c327830d0c9a 0x494660412f889a 0x112098c64f025e))) (q (q (w 0x1f9c3c58807190e 0x75c1e285c30f5e 0x32b2022c4b90cc2 0x11fc69485130a2a) (w 0x1a6c32684af17f6 0x4bc098882d09ee 0x145469442f9889a 0x2b746e18cad0952)) (q (w 0x3b4022884b118e 0x23541a482f9118a 0x222c14b8013117e 0xc8427b864f063e) (w 0x233c4658131105a 0x1a6c001812f01b2 0xe3268597089a 0x191c3fd879114a5)))) (q (q (q (w 0x110c1a482df14a2 0x4c18f81d7117e 0xf142e1864f1982 0xb7a022c64d1196) (w 0xd24163412f8886 0x165c022857c8263 0x114637888a808b 0x1294656404585aa)) (q (w 0xec08c42d58936 0xb54083838b09c2 0x231c27683fb0a92 0xfec26d8045118a) (w 0x11446288c709da 0x1ffc63e809c8077 0x1df44ee895b12fa 0x14a433084b90986))) (q (q (w 0x165c21383bf013b 0x235416a864d1196 0x89c45f803b06be 0x173c0018045118a) (w 0x41c1ef8a4e820f 0xd7c46a8227117e 0x41e02280030076 0x2ffc07b80fb1aa1)) (q (w 0x2740c98987079a 0x13e441684b9149e 0x14a411388bf118a 0x256c4be827e8233) (w 0x2d0424385f50f3e 0x293c04e83df0796 0x231446588cf0972 0x140c21d809d8a52)))))) (q (q (q (q (q (w 0xd7c46a8119020e 0x193446585cf0b2e 0xc0228227117e 0x2fec2aa41078076) (w 0xc2ab864d052e 0x46469e88d484ff 0x173c2cb82d504fe 0x114462864d1196)) (q (w 0x41c01d84c50006 0x4642a588d484ff 0x11432688cb0b2e 0x9fc083803b0006) (w 0xa5c04e88d4820f 0x9fc281843b020e 0x11411388bf0076 0xc2e7864d0b2e))) (q (q (w 0x201a022c30b0077 0x75c61b83491b6a 0x20a441d88370812 0xc340748845061a) (w 0xec32780130c9a 0x2f7c3058297008a 0xeea022c5cf0006 0x27601d8003041e)) (q (w 0x1dec528897f0d01 0x137c17d852106d2 0x27423d81210692 0x4c18683070cb6) (w 0x182c14b803b0c9e 0x1142e7800317be 0x186420085b48007 0x11607480588077)))) (q (q (q (w 0x166414864f1489 0x26a201ac0350205 0xc843bd409d8236 0x4663278013020f) (w 0x1c3208dc20902ad 0x227c3c38d2f0356 0x170c0eb8a7b0886 0x21ec53c8209859e)) (q (w 0x244c06c82cf16d2 0x228c327801305c6 0x250c48f84b90232 0x3cc3cc420f8006) (w 0x36d4398878b10c2 0x359420682cf0692 0x38409280030b2e 0x24d40eb84f901de))) (q (q (w 0x295c547820f0c9a 0x4c08c88a3123e 0xd246b2420f8c9e 0x75c07484431082) (w 0xc16789130b86 0x41c451427f94f2 0x1f4a083c2c704fe 0x41c00182e30232)) (q (w 0x11243904107841e 0x83e31f86708233 0x41a13fcb45121d 0xdac3fb42d5852e) (w 0x135400d8c7285f3 0xb3c17180d91592 0xa040ee430b8692 0x15446d241dd8742))))) (q (q (q (w 0x16cc3058c8c8503 0x27fc3fa81f512fa 0x1aca1c5c66114a2 0xd1c50f81010036) (w 0x28fc1778a4105be 0xb8c06c87390d7e 0xc7c41b401b859e 0xb3c1a4838a8777)) (q (w 0xa5c08380030bae 0xe2c16a43bd858e 0xfa643d89fc8717 0x301a000c0330001) (w 0x201c1a4899d18aa 0xb8c06c80e30b9a 0x450740338972 0x1b3452888010e72))) (w 0xbaa202c34906e2 0x616782ed0002 0xef44d544278e72 0x3bd8442))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11437368669356427747352),(1,16711999542),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,1474612),(13,8782545832198088765692615363829798),(15,7674638256168252850309),(16,454916893846347808),(19,46525130010742826557783018533422366745),(23,14056905430107952029764),(25,4685909891719199383580),(26,39036287098903),(29,1044962121573064870),(32,113260906021007),(33,8191250689517230932103),(34,1026874047126118425),(36,1071984270166638769),(37,7305658333200229924999),(41,123622995561076170835623961),(44,136900473192488),(45,14647043593583743614985),(48,1117002668414541833),(53,7674624745370176069774),(78,4706091021635264680043671928979588),(79,9445746394416664912029),(80,122060287959063),(81,1216014784571498502),(85,837764099563708551),(87,8301967182757513920662),(88,69823398966405338145874054),(93,15034196175),(95,2150190453584585897409895756668932),(97,886458763716739102561779728391),(100,7674638251220450508936),(104,7708187255892936298190171066081309),(105,4501460453284643151904),(106,14021110830164813267021),(107,1270064574820999191),(108,1491011),(110,886454532439467932373360123908),(113,14093884482798926438455),(117,905329638712156295),(120,1918587497650707283972),(122,9408879921819226218658),(129,29690370908166),(130,1878058225996734500),(131,139654688727166),(133,684627416702812213),(134,136349710737540),(140,14942785995908504469570),(141,67708000278137502220656780),(142,117571946960034927953240108),(145,990898032773185693),(148,17114521793),(151,31435797881079009575845924),(152,16710639677),(157,9408879935014238224577),(158,13208364209366676987945),(162,8191345273908451582099),(163,999920078253678749),(166,549711270910478341008260219022),(168,3837292106486395731976),(169,421967749017621098016838501415330152333316),(170,67103057689934427164221585),(176,126457260597391),(177,62871706577752443885592712),(178,136354073288905),(180,571992890965196832),(182,123709488177287),(192,14130777953351474946080),(194,2576128494085509591266731273756704),(197,123625246063853163400921113),(213,130870057143776410199203876),(221,7674714813513627435144),(224,1013430876934512785),(225,69293717437774230151183062636467699784),(226,28992069692),(227,9445746396615218012313),(228,115465033918161135642271766),(229,810742502202318980),(230,12886237208),(233,1153047412447191216),(238,324038298204536818923543135612822639919122976373800999),(239,10773132750418941878276),(240,14315123785353289572356),(241,9445881507353825239200),(245,9445849982156702154912),(246,136353871831166),(248,12953264180),(249,572010485298741280),(252,36876074875914471537483817),(253,9445881507354093674656),(260,980480551374852603587875741737),(261,10847144912193109417990),(263,25502179388),(264,118761685573767),(266,127006345191559),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(273,130868618329269356340879401),(275,16711688264),(276,16644276277),(284,262474421489161483201370275844),(285,2398355975300804952081),(287,869298643609600052),(290,17614096561584327188257083269163991089),(291,15385156547615750807578),(292,38085074311363111413989420),(295,67103500285673813031723158),(296,11806353092076256960529),(297,999917878962077849),(298,69521204589664901858009238),(299,102266259734690),(301,572010484828962838),(303,14020966714974589665325),(304,13134550210374361653293),(305,103374594950229797806350343),(306,136902083379264),(307,5030572429837740316498609529077905),(308,76775349870719781553152165),(311,4095636594410358407207),(313,131401304367238),(314,869299744127860893),(315,262463237633895815541051154436),(317,15906668685),(318,16644276249),(319,8194885793540530675556662273974297),(320,1148536666665009284),(325,15237452002731508555814),(326,38387305919405099762229280),(327,1121502422302392374),(329,105016045478050),(331,17114800359),(333,16711606312),(334,1860040527677186103),(335,1121520017173192864),(336,9408695258289840373905),(339,14610298719827592028177),(342,21103644618596734156243104016456032280),(343,7708107958216597069662047487623200),(346,3837377678728076271624),(349,3579091721653531738144),(353,9445777913566272692397),(355,2039860),(358,1072087508490764745174707077128),(362,16711999614),(363,17114652897),(365,172881056695262036604291878212357528559640),(370,140204444410049),(371,9408852909568585605265),(377,1153061708984205414),(378,8301953676907440742550),(379,9445881505704557863095),(380,292766415063351318),(382,12953509940),(383,12282306612),(389,119989097622988835382534176),(392,633895426335075038124894863517),(394,10268082216),(397,10268180520),(398,5192853997446933130936170600202294),(404,549468294953148457),(406,38387896201692564689485856),(407,25502253107),(408,982952804159383618696505606185),(410,66498004439271410742042764),(411,628940642424331266672850813070),(412,104466222637213),(414,537322803057351503084967264392),(415,1000352269719158940293994381341),(418,25501851677),(419,11363649248705133297709),(421,96717644530288697423372305),(427,572010484828962848),(428,15101288605),(429,869298643609600157),(430,851279847053607069),(431,140204444541150),(433,2555846084482005463263578499227689),(435,2251609936497299083896645445173292),(444,4021840607618468773892),(445,7933005263191407771793),(446,106115691282594),(447,2941239),(449,983027757560271791546584981508),(451,105015642783906),(452,77380661308241984993198242),(453,75264192600628119434879026),(455,314473646274736963223181254703),(458,1842008532686258180),(461,257522661627167870578587910151),(466,28723593324),(472,2695489),(473,118210990121105),(475,3911083585281550499844),(477,1121513967912140824),(478,136904701190168),(481,13135613061535889989705),(483,32039854985041848588976134),(484,255046176163273525740431646761),(487,463926292795433001),(489,8301998716202987495557),(490,9445746396066469249184),(491,1031444175261311109),(492,125358017413317),(493,13423386765),(494,125358017388685),(500,262472608284899501994368475142),(502,108202698242201285713911815),(504,7261909808262209505806627541467208),(505,3579091736498079531030),(506,6653437518339196800118881595760708),(510,8191327264457543311495),(511,77379554481080115515359377),(513,77379554490088964775714969),(514,4685860340027999297560),(515,1035941177416278150),(516,136901479104536),(517,1035945575865442438),(531,15975267711488977444888),(534,15089914069593136513070),(536,169881325158473),(537,136899399024664),(538,15053020595190753755202),(540,923326993851793540),(542,15089914069593136472110),(544,1148545463630962895),(545,1391669466240720932),(546,124826276812127629019258942),(547,224307217989731),(553,4239531220614387014548681422602373),(554,9445746397715736666272),(555,1153052362061488304),(557,71637415128356456089854150),(558,7564070381717485133959),(561,123709488177345),(566,886471457437845056170932953120),(573,105563317338165),(574,1013431426018943109),(576,136904298913975),(578,8781663611061588770958),(586,831925025839625061987854589985),(587,262472305868950137102397882384),(588,9445746393866841956512),(593,68010121075104613750276160),(603,9445881507353825190033),(607,12618144960200965808201),(617,8302034751047790600349),(619,71334740861516989099909253),(625,8302034753247350726816),(642,11843278096073809510408),(643,257511175503540295367743766536),(645,846779545021554828),(651,186922480279625),(652,15034196124),(653,127008962699471),(655,1540278906014343187),(664,262472306053458114634320543810),(665,8228094621575873159308),(700,9445795942808457650352),(703,10470228021),(704,123705863897141),(712,140754602934447),(716,102266460979345),(721,93393320049403090404974596),(722,631418941461512557183219908808),(724,1022571721747150195295640870967),(726,8302025743298780012704),(727,68010194893611054185111712),(741,32038969451239472898449414),(742,4685909891719199424567),(746,999917328266616985),(756,9150634525732254580777),(760,227056332455986),(763,22817726532),(767,1639370194458083372),(772,130307430383788),(776,2109586025132282222282367259844616),(777,1148554809278275741),(778,1648386740299874350),(781,4685909891718998056985),(783,3062407236757427003399),(784,1148545463832142025),(785,1117016417478754461),(786,1144045712428351662),(791,7674566194725924208775),(805,68010268680581851062206621),(809,4295401512),(810,11437553318590417354774),(814,67103315912816914985099409),(819,25502113852),(825,105563585773621),(844,77077323026176458423279776),(850,1751936540138848260),(851,8191210140627708854419),(852,1769950938648330244),(853,519972560299795235629690440237428496515116),(854,549492485215731741),(856,1751958533056086060),(857,1823994134176776196),(859,22817759300),(860,27984953404),(863,3547445),(864,15237582613718174720038),(865,756690503667785768),(868,3318031),(869,3547409),(870,571992890495377446),(871,633902378285713624794976723096),(872,19647332212727234408218646),(873,4685968444562810036279),(877,3449113),(879,3514649),(880,3547417),(881,2150175607069896720337866682720260),(884,3350811),(887,3318049),(891,614085362469514625425823998102),(896,3449129),(897,3481897),(899,3547433),(900,1769972931565568044),(901,103669226418631032005124134),(902,1783483730447679532),(903,124826092160020613624643610),(904,1819512527466643500),(905,1842030525603495980),(906,122408425186410819356295234),(907,1176501089039917271056484411686916),(908,59485508650031222213458178638443257922),(910,119688342092277903713206338),(911,7637857366808617689224),(912,14942340130748496445506),(914,250085953045711798476992749576),(915,3579091736498885148704),(918,154487692648470),(919,257515709381282286892631638024),(923,463926293265309769),(924,3547447),(925,58491711151697928865188267602573787161),(926,5192853996842175082208334248607768),(927,89767428043307229095829545),(928,122060220711095),(929,756685010740740136),(935,3547457),(936,3252551),(937,486442091439161376),(941,3252585),(945,3449161),(946,3481929),(949,1026900988382969956),(951,14610298737421724516418),(952,3579091724402780667936),(954,13134550210374361489413),(955,1589840494832894014),(960,1585336894332985417),(962,32644834507270966544343081),(964,99135754595081671299113028),(966,311992929939422362203222278210),(968,3449189),(970,15237582613718174720022),(971,864771401797632064),(973,1535794549719973938),(974,981902380337037398),(978,3514721),(979,819735405523927094),(981,1035908187637710950),(983,126034354072493372836585513),(985,229255154540621),(986,4685896380920317272089),(987,3481957),(990,549494685379928124),(992,9445881507354093748381),(996,1040455222470844551),(1001,9187518998432269648040),(1005,136354073264332),(1008,89464347903048400192700433),(1009,1860053722890649650),(1010,125907840344228),(1011,549494685379960905),(1014,886396201694690895436865437737),(1017,4685896380920115945494),(1020,140204377366732),(1022,3948071661664790290473),(1025,2150170653798176453410861072367660),(1026,13134545706773056495657),(1029,89464237222577361335427080),(1033,88520953921552),(1042,8301940153461960220805),(1048,548888),(1049,31435650338658765123092488),(1056,11363649245956354228265),(1063,7563957791726800871560),(1064,109963243651144),(1065,88520954478620),(1067,126454307012661),(1074,140204444410009),(1076,140200686092433),(1077,2150190453584585897409895756611588),(1079,15237402456538739040278),(1080,5030569956678113783770644405756054),(1081,1013422626637562001),(1082,14647012062339038109700),(1083,8486475169636828758163),(1084,1044962114592628775),(1085,218257487732742),(1086,9445746396616225054880),(1087,1035942826683719814),(1088,12101519019901194674201),(1090,31133566403654604560670725),(1091,77379554490087315038904480),(1096,572010485097414688),(1103,169328750534692),(1109,15385629518486028427317),(1116,1396149973305188390),(1120,11806353092076257116189),(1121,554002134774620233),(1128,14093884496543895789647),(1131,1117003217700716560),(1132,140754602934479),(1139,633883637795466583818462560413),(1143,1441256895997812796),(1144,14429667475),(1145,140202162446502),(1146,1441187619047645216),(1147,14429692051),(1148,32947139744644019507281964),(1149,25994340335148078815395844),(1150,1026944424730042468),(1151,9445881507353825247377),(1153,136349240836228),(1154,9408654724793481052317),(1155,13245230645675735433224),(1156,119307279974472),(1157,119303454654488),(1165,68010268698602297355378833),(1171,186923755462729),(1176,9408839379524223475862),(1180,2150098845719447346883892655210500),(1184,454899299512557600),(1188,12618036868861838114889),(1189,12618036870511105556559),(1190,210015244501054),(1191,188022797295638),(1192,779213455983091866),(1193,27985223757),(1194,3416421),(1196,1148536666665377990),(1197,3383639),(1199,3383607),(1200,3416445),(1201,62870636653085369849487496),(1202,549498534677430352),(1204,4501460470880117825568),(1206,1013428127551529110),(1207,1148541614467260561),(1209,13023973324872827199510),(1210,1720444884026400827),(1214,3383679),(1216,846764701413171340),(1217,1144045712428294318),(1218,1148536666665328775),(1219,3579091736498884837398),(1220,13208364209916567396422),(1223,3137889),(1224,7674552683927042113669),(1225,1720444882952658999),(1227,1004420928095387712),(1228,2109625644049759195789689912344598),(1229,999908529421893767),(1230,3416405),(1231,31133566412661804285370376),(1233,257506036793998641153001570312),(1234,250083535267882063511752671273),(1235,1932097572764778528),(1236,1040450275608436886),(1237,4295295000),(1238,3449173),(1240,28412966863738020437475350),(1242,14093884496543291547703),(1243,3137857),(1244,14056914437307206746182),(1245,102762605728309663215173636),(1246,8191061518541202309262),(1247,1860020734655873062),(1248,13134545706772720951337),(1249,102762605728309663215329286),(1250,262470492037476332793191841836),(1252,7933005284632488460420),(1254,1585320400316006417),(1255,140202229817497),(1256,972863841443651719),(1258,3416373),(1259,727939573106564261282660540422),(1260,187473980825653),(1261,1724914395571945504),(1262,3514709),(1263,725165861937872960),(1264,123709488152729),(1265,3383655),(1266,38387195256937462955900969),(1267,106115355779234),(1268,1148541614534762649),(1269,9445881507353825247385),(1272,314470321470415540720478142508),(1273,9408654726442077364369),(1274,1787965337157812228),(1275,1720444883154165807),(1277,549472143445213220),(1278,119687567288493311217205314),(1280,3800421137435417001991),(1282,11437553318590417354790),(1283,122060220317767),(1284,26296571794562482897608708),(1285,96718751479049957876768785),(1286,8560262140434176311432),(1287,11437553318590417379350),(1288,311994441502525245713119985710),(1289,274854729019115366590001463342),(1290,3449175),(1291,38387896201704659854303287),(1292,1724930340168548422),(1293,31435650401713008532815880),(1294,1540282755445891091),(1295,14905446628856175190060),(1296,222655534014470),(1297,3137847),(1298,38387896201690914952200230),(1299,8043748802220925706402),(1300,136352395337782),(1303,549492487161872416),(1304,549492486222348320),(1305,1387141674270367780),(1306,9445881505701738938530),(1307,8301823051074750234764),(1309,12618036865013211799574),(1310,11806488200064608370720),(1311,1396149973036736550),(1312,1396163716931960851),(1313,4686022487209387999264),(1314,98967321116697),(1315,8302034753247350751377),(1316,3514711),(1317,3210048754887929675801),(1318,89464348029142593159110694),(1319,572010484829044801),(1320,25502408764),(1324,9445746397714998100125),(1326,3579091724402914983968),(1327,1026930679088717888),(1329,188022797295686),(1330,38385793119740276307787798),(1331,208915397091373),(1333,9445804950009255952588),(1335,4686022490505305563183),(1336,486444290596741180),(1337,3514697),(1338,257515709381291302889053274120),(1339,120411020517526),(1341,186923755389001),(1342,77380439947316950446899353),(1343,136900472766504),(1344,15385071003414905258044),(1345,9445804950009255690412),(1346,172881056756032506483387056553678235385860),(1347,8191210155471317213334),(1348,8302034753246343667857),(1352,1860056471401119795),(1353,8560262140434175893637),(1354,31133049917338539434254358),(1355,4828673498901657855899708563868053727231492100),(1356,140203706245310),(1357,22818627666),(1358,10330424401798990340103),(1359,421967749342159461738282148311800177803268),(1360,945824577910268267328631742508),(1361,11437445226701668032534),(1364,571992890830938144),(1365,89464237222577360865640456),(1366,62870636653085369849487502),(1367,1878056573977665577),(1368,255044968012293734397450125334),(1370,1148544913472233662),(1371,9371909852130196578344),(1372,10537320595),(1373,140203706269883),(1374,3578997148810605830161),(1375,3579028674008131698720),(1376,986391683225854092),(1377,127558851878951),(1378,591805464962424588981524570308),(1379,2150098843603716459575852614696964),(1381,8191075030989150511246),(1382,11806353092076122742801),(1383,549492487161913373),(1384,2150175604651270268315717607825425),(1386,8781695141207252517064),(1387,936844940499099784),(1388,9445746394417134698656),(1389,196271013724220),(1391,1013430327178879174),(1392,4685864851325416120375),(1393,11474446838077608960055),(1394,1396163717401862163),(1395,25502253147),(1397,16644243509),(1398,29319919505398866802827289),(1399,9445746394417134690464),(1401,77379554476576516559077533),(1402,1441187617638162449),(1404,13208765030283403345958),(1405,7969930299079226622021),(1407,112163609419911),(1408,140754603008222),(1409,99135754568056224505733137),(1410,67102135271651103778979985),(1412,1441187617906565137),(1413,3984960646211910934569),(1414,8301827554674377588872),(1415,1396149973036507155),(1416,1116971876787560489),(1417,8781650092566125265041),(1418,1585336894333083680),(1419,571992890495205405),(1420,210015244632126),(1421,93701196901639459355156502),(1423,108202698242201285109932073),(1425,136354408882380),(1426,981897982156210240),(1427,1013431975439507609),(1428,14094708658021262041135),(1429,122060287959187),(1431,10330568516987066195975),(1432,2576128491667288936085707345477676),(1433,3137817),(1434,32945590051500394952376348),(1435,3113067),(1436,140203236270270),(1437,972895730905170070),(1438,25501859899),(1440,70126110225837986101665990),(1441,1720444884831576111),(1442,14905446628855839596585),(1443,140203236507841),(1444,1148524020469465245),(1446,32038895664264827462058000),(1447,486424497105379345),(1448,115464222261428487545389103),(1449,876598),(1453,1711543784623677472),(1454,25501900859),(1455,9408902454111484059824),(1457,210015244501039),(1458,571992890495336477),(1459,1540340480276619346),(1460,26297162171439285639913479),(1461,15237506058024618049574),(1463,118210252169382),(1464,11474338740137988890665),(1465,7969916788280344584325),(1466,8191210155471317213326),(1467,140203236450505),(1468,8560194582591139094664),(1470,1333122667058085893),(1471,1441221704109482016),(1472,224854557499398),(1473,140203236507838),(1475,4686022494356415168544),(1476,932341890627543180),(1477,127008023109777),(1478,210015244632158),(1479,269902968788186869195566759980),(1480,4095636594410358423596),(1481,252559716987521837668862312452),(1482,127558852468911),(1483,77380661366798127675490449),(1484,74961075566961964667256977),(1485,2251607453362558651177463149805572),(1486,936844940499099788),(1487,17181958319),(1488,6493974569610130817159),(1489,30830781591473530024960006),(1490,871608923411475773052359835680),(1491,17114456257),(1492,886461786031288140784654999584),(1493,628943061603883831368224251945),(1494,572016532814282784),(1495,963883583378350223),(1496,11437445232199360462895),(1497,136903896260761),(1500,140203236335814),(1501,1711434935858372661),(1504,9445746394416597770400),(1505,68010157747887788702957702),(1507,756688860172288040),(1508,71946615422698075208001273360090923033),(1509,14905541226988472623148),(1510,15101255833),(1511,1153045213558153369),(1512,999917878961954969),(1513,25703694396),(1515,572008833883742237),(1516,8412679160296561352741),(1517,3579091736497408442390),(1518,1013423728363749521),(1519,1121527164670107745),(1520,15938450802129557405769),(1522,229256362385485),(1523,1116979029653635204),(1524,127008962633926),(1525,15200585535083281694728),(1526,9445795942809799827632),(1527,436899197472735254),(1528,591805464999309062231362437254),(1529,9445746397715669524640),(1530,32039854985043497655377926),(1531,12617964804669589348377),(1532,8781650092015966797969),(1534,8302034753246813757597),(1536,262470492037476332790507159556),(1538,68010268698597898839072796),(1540,1000352269719158943043713048608),(1541,99135754568063921825587268),(1543,999917878961954963),(1544,9445746397716005183689),(1545,77379554481079565759815833),(1546,1153061707440578750),(1547,229251731570733),(1548,140203236532443),(1549,1824005682270248983),(1550,68010194893606654997430422),(1551,31435650307130816536387592),(1552,122060287959175),(1553,70126220946839223790018693),(1555,140754602811582),(1557,118761685901462),(1558,972888030699503761),(1559,9445795942808457445521),(1560,4501446954581060010003),(1561,10330505479785952755729),(1562,140204444598494),(1565,1585320400047841297),(1567,1067474069577007261),(1568,9150598490336890831049),(1569,224854557270022),(1570,107598124516805045628854313),(1571,140203236565158),(1572,7969898751338826875013),(1573,2150175606767665220397663359598620),(1574,32039855025574245369946130),(1575,572010484829069367),(1576,11437445230550093045801),(1577,314468205850280745918492221481),(1582,1315079681447624741),(1583,1010197459362780702218998349890),(1584,17114603703),(1585,27985436732),(1586,63144820938417884160177541239007264772),(1587,70126220901798828529885329),(1588,13208422760010325221414),(1589,1022569908321486752808014635049),(1592,103064763508823717417771046),(1593,14647106643980540108804),(1594,13208337187768711503919),(1595,9445746394417134674080),(1597,186923755389005),(1598,14094852773211485651023),(1600,140202833838225),(1601,1711434935388610605),(1602,8302030241949530955840),(1603,125732122554547016065908743),(1606,14093884496544365289527),(1607,11806208974138462560295),(1608,127007486189734),(1609,348491517900018685580860841230456612692120),(1610,14905446623357811671084),(1611,32521266241818258038834190122367445662184239341604),(1612,1333122667527872517),(1613,8191340761509577040022),(1614,9187455922190305001496),(1615,9408825870374407446678),(1616,1639370194458026028),(1617,14021164861263834480684),(1618,99135754523020228232028167),(1619,108202919607636518030991401),(1620,807160482324201356930176049158),(1621,77378373754336013234471069),(1623,229254953058377),(1624,463926292795432982),(1625,28412966863738020437499911),(1627,1117003218775326857),(1628,981897982156013608),(1629,1153061707238965410),(1630,140202162569366),(1631,140200551743650),(1633,208914457567285),(1634,1711537187218432036),(1635,12617964804669790674951),(1637,125354526933045),(1638,1585320400517603353),(1640,756693258352263196),(1642,10330320810210796642311),(1645,1013398437112578076),(1647,1148540514217754688),(1648,999920074092650643),(1649,1148554257374871568),(1650,15827878425728094232601),(1652,229254953058381),(1654,549700692219197857197966205078),(1655,15638257736),(1656,32038969451243321323520006),(1657,136351724003460),(1658,16644276376),(1661,9445777926211126263919),(1662,267426484357436302620157837320),(1663,6936754982421794078853),(1664,74961518311344329976971421),(1666,127558852403366),(1667,38387195256942960648298537),(1668,63473212966837899587181743815665393708),(1669,67102135271651103980306574),(1670,12986944728737727643665),(1671,1873533183275270192),(1672,3800421132487614603289),(1674,136354543165644),(1675,1121519462786007094),(1676,255041945254959778663839858710),(1677,628940642424331268322118254734),(1678,9408843893572164190248),(1682,257511174986999934456344789009),(1683,89462466222551896017911816),(1684,77380439947315850935247001),(1686,1950115816477630469),(1687,1387137825644060713),(1688,9150485837117039239190),(1690,14093884496541143916583),(1691,9150274191577006022788),(1692,1148538315932745878),(1694,1148554809748283489),(1695,89766579484054497595400233),(1696,7969714099905612619909),(1698,100066027552821),(1700,77380403053827703516528797),(1701,1783520567308533806),(1702,1000352270494106844473351045152),(1705,8191286718314249896081),(1706,65803722637912206327439342975991750722),(1707,62568921720526574835605640),(1709,1387154318989631524),(1710,11437553313092724973609),(1711,7674566190327542120583),(1712,11363649245956488470569),(1713,15975344272682642743337),(1714,1144051203006005272),(1715,136899465838644),(1716,84628386433217748785111057),(1717,108202661339699891323461673),(1718,257511175503508768520681955336),(1719,6936754982421794078865),(1720,31435871731111196889522201),(1721,123314344747334449559576642),(1722,11806488200064071442464),(1723,11806208971389616332832),(1725,11363649258601207734313),(1728,8302016732800855769112),(1730,9371765736939972976680),(1731,1720444882952609847),(1732,1711498158716493877),(1733,123709488226505),(1734,140754602909886),(1735,968378385771577497),(1736,8781695141205104771240),(1738,896320791733518471),(1741,8486484173537817460935),(1744,2576128491667288936085707815362606),(1746,999917878961782916),(1747,2398355982999265476630),(1748,255046176679795871702692831273),(1749,1013430327178879111),(1754,229252201357348),(1756,1585320400316342304),(1759,17613609734229285804612571495567343620),(1761,1013430327178879126),(1775,89464347867006408832720904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bcc5778d810e79 0x4c07688230372 0xc7c41c869f0c9e 0x13c42748838889b) (w 0xc7c41c444d889a 0x34254873c88f3 0xe046c88bf10c32 0x6e418883591956)) (q (w 0x209c07685cf1046 0x1a7c00182e3063e 0x89c206857b077a 0x196c23c844d058e) (w 0x193418f883a8623 0x193c19143118622 0xc441de800305c6 0xbb413b82f08703))) (q (q (w 0x33c213bc2e301b2 0x331c6b382cf1a5e 0x1e1c3be86bf12b6 0xb8c06c88db14f6) (w 0x193447088e50006 0x3214339444d8972 0x15d429c84a288f3 0x2f3c6b384790ade)) (q (w 0x223427b81a7089a 0x237c5e688dd0d36 0x41c1b8837506ee 0x221c53e444d8006) (w 0xa5c226447989ee 0x11361de83110702 0x4c0e2c2230389 0xef444b844d0c9e)))) (q (q (q (w 0x41c18888df0006 0xc4446f8131052e 0x88e0fe8cf08263 0x1c3a0e2c3490389) (w 0x11cc5c88a130a12 0xd242e7838a88ff 0xe2e1638003059e 0x1246c8824b1505)) (q (w 0x34bc44f82228093 0x1ce435f8d5d147e 0x75c16782e301b2 0x336c642856e8447) (w 0x1a0c29080ed109a 0x182c30c8223101e 0x1a6c14b81070092 0x1134171857b0b9e))) (q (q (w 0x223400188e509ee 0xe0409883bd0716 0xc441c582650622 0x12433082d48093) (w 0x1261c583811ace 0xb8c06c83511b7d 0x2d32111c2df0263 0x1cc437f8a4d1aba)) (q (w 0x414194889f158e 0x198422180e101de 0xa5c46d81070b86 0x239417180d918ce) (w 0xc16780b30b9e 0x21ec104431183ae 0xb3c17180d916d2 0xab416a42098972))))) (q (q (q (q (w 0x12418888dd0412 0xc1de88e5111a 0xb1c32688e1095a 0x2c0c08287608413) (w 0x236c52f85c30623 0xab446e43818af6 0x41c1c0840d0fa6 0xc17181d7052e)) (q (w 0x2234104881b11ca 0xb1c1328049077a 0x41c66f835e8413 0x12446d8003189e) (w 0xb6a132c8dd0412 0x193c0838013055a 0x2374132840d052e 0xef444680490006))) (q (q (w 0x2ecc592426591ca 0x8241328bdf0c32 0x2cea104c0490b9e 0xc7c10442658222) (w 0xab669e81068413 0x35745818b4d1499 0x1cc437f87610262 0xca40828d61113e)) (q (w 0x170c16786610886 0x3bc07083c503ae 0x20fc326883b05aa 0xef432780131052) (w 0xb6e02482090006 0x4c607080ef0261 0x82441782db044d 0xdc40e282c68413)))) (q (q (q (w 0x18ba16dc297020e 0xdc40e243818346 0xc16d88988717 0xb6e3268209077a) (w 0x1e72226c54b06bd 0x185c22b863b08ee 0xa8c347835f089a 0xb6c0e289a5020e)) (q (w 0xb3c2e783bd112a 0xd7e10483490006 0x12400183710559 0xb1a156c5cf0412) (w 0x7721afc2ad06be 0x714407889d0e9e 0xb8c06c80e30d9a 0xc2cb82d50692))) (q (q (w 0xb6c1048049077a 0x38e16382ad06be 0x32c21c817111e1 0x12b404984df0702) (w 0x2ecc0888cb91a82 0x2054423803b09e2 0x1b340e281f51052 0x173c0718397039a)) (q (w 0xe8c0ca81831182 0xd2402483a10546 0x824156864f0026 0x11fa024c003077a) (w 0x19f41a384490512 0x25f44ea8cb9129a 0x1d143a3803b1766 0x1240fa889d1052)))))) (q (q (q (q (q (w 0x41c33086cd038a 0x4c1678349052e 0xb8c06c85970c9e 0x38c1048003077a) (w 0x29fa01dc2ad0b9e 0xef43278013038a 0xec15682090006 0xe4c0be400385aa)) (q (w 0xd746b7403b814e 0x12609f803b120a 0xec0ab80911209 0x1ce40738c6481c7) (w 0x21bc3c987450fea 0x12e41b880fd17ee 0x7160738276820f 0x22320e6c5530d09))) (q (q (w 0x6dc1ff41dd8d86 0xa5e255891a8413 0x14c2156c3c11661 0x198435642d588e6) (w 0xd1e3bb855c85b7 0xa1afc2a90e19 0x283a001c2c701d2 0xbba1dec66115c6)) (q (w 0xb3c39c86bf0446 0xffe0cf8ac08447 0x2fb218bc3170025 0x260c14a824b0c12) (w 0xa562578b4114d6 0x15ac2b981b30a39 0x369a21cc43f086e 0xdac08e444d86e2)))) (q (q (q (w 0x115e29c8402823b 0x11e423bc49f1971 0x115c0d9854513d6 0x11dc53e447f89ee) (w 0xc6c50b852108f2 0x115c23f88a30cc2 0xc44d83e509ee 0xc3444544578366)) (q (w 0x115e34d845708ef 0x2bea104c5150411 0x166400f447987be 0xd861b08012803f) (w 0xc4e07483130025 0x26aa23fc0ed058d 0x32e2189c3970626 0x266c205449b95de))) (q (q (w 0x6d416581628947 0x6d62a98d1c82c7 0x354a252c9e71691 0x81417844ab8aa6) (w 0x81410385ca8997 0xfdc2778264840b 0x31401f887e89ab 0xfe0b08091155a)) (q (w 0xaba26cc4ad019d 0x13cc45042af8cce 0x14265d8870c89c3 0x193c52288651051) (w 0x14462a88cba8a1b 0xe043a1837b10ed 0x20546a084ad0126 0x60c0c68195108e))))) (q (q (q (q (w 0x13c4189888d0006 0xc346c2437b8222 0x3a4414837b02d2 0x228c189888d0692) (w 0x35021bdc2c70a1a 0x1d0c03c84530192 0x57c19a813f04d6 0x3264e8809302b2)) (q (w 0x224c0e780f31a31 0x1e45b980291a82 0x176c45544538126 0x1cdc3c588990d72) (w 0x280443d89fd1292 0xc34449888b059e 0x11642298bc7185a 0x223c4e8840b0192))) (q (q (w 0x10dc001889b113a 0x211c0c184b90892 0xb640ca8815031a 0x2254189888d0692) (w 0x197c45540c986f6 0x267435c8a7b1132 0xc4c44683490972 0x25243718a3a88a7)) (q (w 0x114c186878b1116 0xc44d889d111e 0x49464e80ef0972 0xdec44a84490192) (w 0x280443d40c9858e 0x312c50083e888a7 0x11dc1f4c4b9059e 0x223c163850d81da)))) (q (q (q (w 0x1124189888d113a 0xdec44a80031136 0x223c28640c98192 0x2234001889b113a) (w 0x32402c437b8626 0x14366158cb88193 0x3502298c68f1b19 0x44428645358346)) (q (w 0x143627880c91766 0x14e66138d8d1971 0x1692286c50d00b1 0x228a2a0c43f0a8e) (w 0x2f1c06d435786ae 0x15363318a2e8a8f 0x6d4451803308ed 0xc4c44680e91052))) (q (q (w 0x225406482c701da 0x11d41c041b58a1a 0x32fc10c80910096 0x222c62788a30726) (w 0x27440bf830d193a 0x217c3a18bc700da 0x63442381830006 0x205405481931052)) (q (w 0x12e189888d032a 0x338402584a11321 0x6d42ab80a90176 0x634423850d112a) (w 0x64c4148195102a 0x312025c313111a 0x228a05dc17d0526 0x222c19980330a62))))))) (q (q (q (q (q (q (w 0x223442f830d04ae 0x18b46c640c58626 0x2ec438b417d8d1a 0xe441d0888b1402) (w 0x2adc321817d06d2 0x1ffc2ad8b5d0ce2 0x27743a387310f42 0xefc24385f70d72)) (q (w 0x9c41358029019e 0x4c07080c504b2 0xcec05d80a706ba 0x5403c808f02ae) (w 0x2234001889b10be 0x211c0a188150626 0x1d0a05dc8950972 0x2f1c0bc80a501b6))) (q (q (w 0x65440a81830176 0x32e40a181931052 0xc4c446818d108e 0x6d428680c90096) (w 0x2ec2a387428097 0x33440a180b313a2 0x7437140b3829e 0x256c2fb85171476)) (q (w 0x12e43d0879f133a 0x32ec1b280e28177 0x20541bd868f0026 0x334442f8c3b1b72) (w 0xf9452788a3029e 0xc4c44680031136 0xe440878c9a818b 0x228c06280bb1116)))) (q (q (q (w 0x223c1f28a4f0e4e 0x226c189888d113a 0x2ee25c81430006 0x3162fd84910ea5) (w 0x4c44c834907d2 0x2054445864f0c9a 0x2ec64e80b3061a 0x226c44e888f024a)) (q (w 0x2254189888d0006 0x2ce65c8059029e 0x1e8205dc61d1869 0x19840c2855d17ca) (w 0x223c05d88a3156e 0x2234001889b113a 0x12c05988950626 0x2ce064850d036a))) (q (q (w 0x1994185895f0a11 0x222c12c87450c86 0xe4465f88c10d5a 0x2274347853906d2) (w 0x2234001889b10be 0x225416383570626 0x12c05981dd108e 0x12e18980c90a1a)) (q (w 0x4a059c3911b19 0xc6400940bb86ca 0x36e18180128193 0x4a0bec6510025) (w 0xc3c009418585c2 0x7760f48012836b 0xc8a0f4c3010025 0xb64192421985b2))))) (q (q (q (q (w 0x72e16c81ca85c3 0x4a180c35d0025 0x27cc00943039452 0xc3e48280128617) (w 0x21c218cc2d910a1 0xb6419a432385b2 0x99e16c8266864b 0x4a024c0490025)) (q (w 0x13ac2a0401381c6 0xb664a989c481c7 0x198433e82d51299 0x2bcc620857485ab) (w 0xcce24c84e70c46 0x94a19ac3410859 0xec18042538aa2 0x144c17340138026))) (q (q (w 0x1904567403b8a6e 0xd5e0d08a5885cf 0x278c1758647163d 0xd762e1810485d7) (w 0x1d427781130271 0xd960ff86cc8227 0x27021bdc30d118d 0x1c0c3db82330032)) (q (w 0xd246b087290b46 0x2f641bd85bf03fe 0x245c0018919112a 0x2474163891d0642) (w 0x641dd88dc8033 0x2474326891d024a 0x78608e81e08033 0x278c51f836b0fd9)))) (q (q (q (w 0x35842fe872312be 0x1ae21bdc1ff1616 0x33a1c0c3491156 0x189c54c439384f6) (w 0x11c6ca43bb9b1a 0x256c29481c8808f 0x12c45041c992fa 0x30521f4c8970097)) (q (w 0xc41ca442d8d2a 0x11d61f285a88063 0x57a23bc64d1141 0x13ac5e84499811e) (w 0x607480008a13 0x13a456f8dab080d 0x14362468418880f 0x11cc4ba45318782))) (q (q (w 0x101a239cb8f11f2 0x46a203c003087e 0x46e28c83db08b2 0xabe2358349055d) (w 0x12e44ce89610385 0x1ae42c38db48387 0x11ae4b083491986 0x1d643eb861507e1)) (q (w 0x68414f88a087e3 0xa7e02588970a7e 0x126a28cca2712b1 0x1a6c29f81a106ae) (w 0x225c274829f080e 0xa52025c8a10096 0xc34d85e10882 0x14dc2b5429f9972)))))) (q (q (q (q (q (w 0x12bc21d8513052a 0x27c23b829e8877 0x138425785e10876 0x228434d800308ee) (w 0x224c22b8058853f 0xa7c02588951142 0x11fc450404b87d2 0x28fa025c04b108e)) (q (w 0xddc4af897d1a6a 0x1ec037890280b3 0x18c6b6429f8096 0x106400b803087d3) (w 0x45c17d40178842 0x10ee5c087cc8063 0x318a08dc11b02bd 0x2d420d44578692))) (q (q (w 0x1dbc1e38199091e 0x31cc29684c90dda 0xe845078cc7136a 0x1d843c588070746) (w 0x38422b87470e62 0x3b425c834901de 0x6665708c4f0cc2 0x27a201bc0370839)) (q (w 0x68c6a9445789ea 0x11fe163890288ef 0xc421bfc37f163d 0x1f6a188c5c3078a) (w 0x258c187448f8942 0x12a24dcad70616 0x178c025407380e6 0x14e618688ca89c3)))) (q (q (q (w 0x29d2190c3210095 0x75c188454783fe 0x3bc4f180dc8623 0x376402873f0f62) (w 0x21522a9c5151825 0x1c4a2aac84b0792 0xe8c1d4836d0556 0x2f9a21ecd75087a)) (q (w 0x157e0bf817b014a 0x357a2bac2c71085 0x64c40e403d807a 0x65441c457d9022) (w 0x7a42ba4587831e 0x216c0c388428aeb 0x162650e89f4830f 0x163606d81e9030d))) (q (q (w 0x157c58280bb0931 0x126401e89028abf 0x34540498b9d0602 0xbec5ee86230abe) (w 0x188c0ae403d896a 0xb140358b8902de 0xe341c383010122 0x33cc01e416f896a)) (q (w 0x345201ec16f0932 0x5540538a370126 0x7a17dc4b50602 0x2f740548cf316ea) (w 0x12d428a86231a2a 0x167e09f815a8abf 0x5bc17d855f007a 0x163406d81831042))))) (q (q (q (q (w 0x36c4418575031e 0x36c2ba81931252 0x36e2f2804a807b 0x15f20b7c1111979) (w 0x6bc6a042fb8b0e 0x3ae0d480ea8abf 0x7ea0d4c19d08b9 0x45c55c41fb8d2a)) (q (w 0xa5e28a829688bb 0xe220b1c4ad02c5 0x1400f43898d2a 0x15d62f688f8803f) (w 0x2e8a1c7c60f071d 0x1704635457d876a 0x81e103839a8b0f 0x2e3a1cdc5ef1425))) (q (q (w 0xc1c147458d8bda 0x1260078048851f 0x314a2d2c52919c9 0x19845a845a98b7e) (w 0x67e0cf8caa8b57 0x54a009c19d0025 0xafc025415383aa 0xb06160804a857f)) (q (w 0x12a0f2c1e50095 0x174c02545b18bbe 0x16e62ec804a8b67 0x12a0dac1b50095) (w 0xae402542c98592 0xade15b804a8573 0x12a042c0850095 0x22c02540898112)))) (q (q (q (w 0x1fe03f804a8117 0x12a03dc07b0095 0x1dc025406f80de 0x7760ee804a80ef) (w 0x12a184c3090095 0x83402542ff85fe 0x79e0f3804a841b 0x12a041c0830095)) (q (w 0xc5c025423d847a 0x12e120804a862f 0x85a10ec2210439 0x88410d42178442) (w 0x72e11081ca8437 0x232120c221064d 0x88410c408d8442 0x88611082e08433))) (q (q (w 0x22606d808916f1 0x1ae2170c0551271 0xc9e1e2810505ba 0x1c622e5c3211205) (w 0xdec3b545cf8a62 0x3243d3864d0692 0x1e5c00187ab061a 0xdee2e58903063e)) (q (w 0x172e019834f0b99 0x32c43d78c870205 0x16a40eb83c50972 0x3bc2d145cd8692) (w 0xdec08545d39ac2 0x63c5848d4c8217 0x11fe085847e86f7 0xb242ebc1b71619)))))))) (q (q (q (q (q (q (q (w 0x12a2efc08f0bb3 0x13622f1c2c103ce 0x2ec67f44d98592 0x2ee0b38cbf02d6) (w 0x59e272842309bd 0x5ae088890909b9 0xc41e831f11c5 0xb0415c82568847)) (q (w 0x2aac1708a4c8bcb 0xdc11942e18b86 0xde3b086ff00aa 0xb441db843105bd) (w 0x10745a2848d08d2 0x75c1e2880b0842 0x38407786b30b86 0x75c168812e8843))) (q (q (w 0x75c221412f8b86 0x323c10542d18b86 0x1d1c1f182d11ac2 0x1acc5a286a90df2) (w 0x170c01b812f05c2 0x1bfc1a483c503ae 0x20c449f80e101de 0x356c53d412f824a)) (q (w 0x27043db87830e52 0x1d7420a812f07ea 0x170c01b84211702 0x1d841a483c503ae) (w 0x494418893f0dfe 0x1edc62282de825f 0x130c3c387830d7e 0x10642988489076e)))) (q (q (q (w 0x1d841a48037025e 0x170c0eb83c5127e 0x884045403781de 0x1ffc662408b8272) (w 0x4be3c389dd0d7e 0x60c2b98bf310fd 0x137c26d80f3089a 0xb1c4c985211842)) (q (w 0x82e274869b0006 0x44006800708fd 0xd244ef815a800f 0x1dc23f400d8676) (w 0x83c58f40118106 0x1c8c35f89e31002 0x56e108821e80ef 0x83e26e816102fd))) (q (q (w 0x72a108c37f18a1 0x1774506426984d2 0x276c33e42d187a2 0xe1c0ba806a85bf) (w 0x6661b8819882eb 0x4fc0a080ab08fd 0x1dd2055c17b02fe 0x358400d85a30f76)) (q (w 0x15dc0ff89250692 0x248400189230b7e 0xc3406488c90c9a 0x6e190831f11be) (w 0xe643e387071499 0x7fc6d48d6b0792 0x24a2064c3e50b82 0x11bc266401b8036))))) (q (q (q (q (w 0x160c33a42e1899e 0x18ac318868686ff 0x2d1450f88b8876f 0x1bc5d043d18556) (w 0xdcc3078b1887c7 0x2e3463a880287eb 0x15dc4f8867d1312 0x76c2c544158cc2)) (q (w 0xd442fe8adb0bfa 0x7960f2804a83b7 0x8362d9820d1a09 0x1892210c0db0af1) (w 0x108431982b98572 0x17a42f2442181b6 0x18f2218c6330c72 0x110e2d886030582))) (q (q (w 0x296221cc49f0871 0x6e4473444d8372 0x136e24f800688df 0x1a26ecaef000d) (w 0x6fc5778af30aa6 0x1cc03f810a837f 0x154e00d891480ff 0xf6c35c833b0235)) (q (w 0x1454003411b877e 0x6cc22a800687b7 0x1a5427580e30872 0x363400340e38a7a) (w 0x1a22ac695085a 0x2c23f45798152 0x16b2002c00f000a 0x12ac003400b895e)))) (q (q (q (w 0x1a007c1a3193e 0x1428a85130a32 0x14f434a8c1109ce 0x14662a988388957) (w 0x2c022a9c4a9000d 0x33a2c5c6950a7a 0xafe0ce8091057e 0x14222d1c5211575)) (q (w 0x29c10d45098a7a 0x2860508aa28b5b 0x5da29ac1110a69 0x50c00941778b5a) (w 0x17540b045ad8a96 0x7d46c7416f82de 0x330a118c1d10462 0x5ba2eacc1706f2))) (q (q (w 0x113c2ba416f8aa2 0x258465186b8889f 0x19d400e83788bcf 0xf1a00ec9610d72) (w 0xb3c697437980aa 0xe041a48d0e8bd7 0x1ae45ae844e8bdb 0x113e1a489611986)) (q (w 0x4540d7816f02fd 0xd0c59e416f8aa2 0xb8c06c8a208bdf 0x18261a489fa8beb) (w 0x42a1edc51307b5 0x29409f80cf00f2 0x5ec04d84ad0b32 0x3c498817f160a)))))) (q (q (q (q (q (w 0x3a289c19d021e 0x149c686460f821e 0x189e04984d88c4b 0x213a01fc03f0e81) (w 0x15e40664629835e 0xb24066c19d109e 0x18ae25080068af3 0x18be164884f019a)) (q (w 0x2a4035854f1a15 0x140ce81210942 0x156421e84348943 0x107a21ec525091a) (w 0x4121bcc41906f2 0x281c1bc441f83ae 0x4542908525087a 0x15410082328a4b))) (q (q (w 0x34bc42085748a9f 0x24465f80aa8c6b 0x18ba327c005011e 0x16c44994651833a) (w 0x235c2bc88208caf 0xa145c8457982ca 0x4440cd8254850b 0x196e22480068cb3)) (q (w 0x197e27781111351 0x11fc607817516dd 0x2a4c0d48b9d0436 0x12840ce80070126) (w 0x48453b80050966 0x19720bac5e10006 0x140ce8549007e 0x6a60498006807f)))) (q (q (q (w 0x7ec34a8357000d 0x370c2a941fb8342 0x2784088856d0b5e 0x15b60d984eb0a7e) (w 0x20f22d7c0850c4d 0xc074828f01ba 0x58443f80c6851f 0x16c43a812c818f)) (q (w 0x10e021874080b7 0x6fe27586a1037d 0x1c32041c08303c9 0x10f20f2c34306a2) (w 0x28bc40084890e9e 0xd243308a511462 0x189e3228b6a887b 0x2c2322c1610e81))) (q (q (w 0x1f6a021c17f0086 0x2c6273896d1b86 0x139c4b68dc3000d 0x95e00282568cd7) (w 0xc021bec00506f9 0x1411f4301800a 0xd6e002835a847f 0x3d2339c0051469)) (q (w 0x144f340f5800a 0x1a060028b968cfb 0xc2a342c005144d 0x14127430b800a) (w 0xe1e0028386849f 0x33b2187c005061d 0x145824691800a 0x1976002865c8d27))))) (q (q (q (q (w 0x32fa34ec0051b49 0x14149469f800a 0x166600285988527 0x48a140c0050501) (w 0x1404e4123800a 0xe260028388813b 0x9d20cfc005033d 0x142884275800a)) (q (w 0x4e00280128a23 0x2722252c0050949 0x1424d46af800a 0x2ae00280aa8937) (w 0x1792237c00508dd 0x1421845e5800a 0x2ee00280ba8863 0x144a2d6c0050b59))) (q (q (w 0x118c4744005800a 0xcce0dc83328a27 0x5aa322c64502fd 0x9920b5c4c50a42) (w 0x12243c442658802 0x12265e68aea8803 0xb443f2808104d1 0x5844de40818bba)) (q (w 0x9a6088813f09ca 0xb46468898f0f01 0x21ea18dc31b15d5 0x19c416e81e50a9e) (w 0x1cc439a89610e06 0x189c3af46b58b82 0x1c541e08b0302a2 0x124c03185c10cf2)))) (q (q (q (w 0x286c65089648c4f 0x170403184930c4e 0x326c3ed46278cc2 0x18a46ab86bb9646) (w 0x1f3c31388210596 0xda41ba87110d62 0xca453786b518a2 0x7fc16780dd0cc2)) (q (w 0x240409b830511a6 0x44411481b1127e 0x23a4488893b15d6 0x11242ff46bd8636) (w 0x83c2908b23175a 0x1bac3e78627032e 0xdd438487110d62 0x29bc35a8c5106d2))) (q (q (w 0x240408886610652 0x6c40a78125127e 0x24ec16780dd03fe 0x1af418288d30636) (w 0x24444748aeb0452 0x234a0f6c8e903da 0x131420286b18612 0x2bac4a381ed024a)) (q (w 0x30ec16687a88d7b 0x170403182b1032a 0x8d402a887a859b 0xe74118886b0e1a) (w 0x149433f836906da 0x1c1c4be876307ea 0x20043fa87fb0e9e 0xb4446980e101de))))))) (q (q (q (q (q (q (w 0x1984202843d14a2 0x131435e85c10692 0x2bac092893f1202 0x24ec4a381ed1222) (w 0xe7608882548463 0x305c6da846b03c1 0xd243d487a1084e 0x31a0f0c0ef059e)) (q (w 0x18bc3278d3907c6 0x31e2a889310bca 0x208461d81e10d61 0x1544134807f018e) (w 0x24fc262819b0222 0x7b44888229024a 0x5ba063caeb0462 0xb3441082210722))) (q (q (w 0xe5c488893b0452 0x7b40638aeb0462 0x36d40e885e6818f 0x2cac03f813882df) (w 0x2bac0cd81110aa2 0x31c49441ed8452 0x1d422e8902818f 0x44c47b890280eb)) (q (w 0x23a40d881111892 0x2bac06384ef0452 0x66c08883228227 0x2bac1848aeb0452) (w 0xb8c11041b1872e 0x4e2134c3970463 0x66c03acc4900ea 0x2bac08a84ef0452)))) (q (q (q (w 0x44c0d8826911a6 0x44409c40c7818e 0x2bac11481b309d6 0x584565807e8227) (w 0x44429f89e10226 0x2bac06382290366 0x8a40df80c68227 0x1284588411595d6)) (q (w 0x83c1b482210742 0x1d3c311853b0222 0x251c1a48a511002 0x23a4089856d01c6) (w 0x2bac27581b3022a 0x2c2089c229018e 0x13ac088853f0c96 0x8a406381130366))) (q (q (w 0x10144a340c795d6 0x234c18d8125098a 0x30ea089caeb0612 0xb421d411583c2) (w 0xbc420c841b0b8a 0x46c2bd87310ec2 0x2016c3bf07b2 0xb20b0c46b0e62)) (q (w 0x311c2ca83df03ea 0x34e413c8271090e 0x18bc19e82bf1266 0x3c1b48161010a) (w 0x45441085af0c9e 0x24c410685e504ae 0x13140cd81130aa2 0x8a4092893f1202))))) (q (q (q (q (w 0x24a418d85b30b2e 0x31c18488d31222 0xe04499402d95d6 0x7b4089411588d6) (w 0xb65758111005a 0x203c11782851631 0x1cd439c852b0e06 0x73c0988001144a)) (q (w 0x17bc33685f90b2a 0xca44b0811b0ce2 0x2c62000c661059e 0x1cc44038a3f1586) (w 0x62cb85c90002 0x2592089c1110d75 0x44c22485750e2a 0xda41bb83750e22))) (q (q (w 0xc44499851b0002 0x240426280630926 0x24a448880c7127e 0xca457582290336) (w 0x6330802d059e 0x9d41be809107fd 0x18a208dc7db0226 0x2e2c165811b026e)) (q (w 0xc1400088d28263 0x31c57581311042 0x4c61148129128e 0x2e74065835b0a65) (w 0x46c26f84ad0126 0x4440cd8b8b0596 0x32c00088208197 0x251c098830511a6)))) (q (q (q (w 0x2bac06382290252 0x170c20f80368003 0x24440168aeb098a 0x8b420d40379252) (w 0xf7c1df848706f2 0x254427285950c7a 0x1a4c28181430c06 0xa8c49f8b230fb6)) (q (w 0x32c3008c2e8197 0x148433d40cb8546 0x18cc162860b0cba 0x44c30084ad0c7a) (w 0x1a8c06585ed06d2 0x66c33b86610f02 0x1d8428d80e10222 0x234c1c088070f42))) (q (q (w 0xd2455e88210462 0x2bac114892911d2 0x12065c0c70b92 0x251c2a881138722) (w 0x208411888d30196 0xd2401b8abd1266 0x8a4575800111d2 0x122401689291222)) (q (w 0x432f80c68003 0x484322400195d6 0x2b6463b8d9a805b 0x1fb201bc1a713c2) (w 0x11ea063c7bf0cca 0x108a065c0010626 0x374422411b81d2 0x232a098cccb01d2)))))) (q (q (q (q (q (w 0xa3c42241b1860e 0x46a0d8c1b101d2 0x46e113864d0262 0x32c08d864d0361) (w 0xb9423d8001044e 0x26e2065c47b0002 0xed41dc8a2f0cf2 0x10f4330816914a2)) (q (w 0x1a4a08dc3490b82 0x152401f8131858a 0x2dfc2ac8016807f 0xf0c20a86ab086a) (w 0x201c4d6879107ea 0x12f43a387610f7e 0xc9c16887fb0976 0x198452887bd03b6))) (q (q (w 0x20fc41883c50692 0x20f441a85bd0aee 0x25f410540178006 0x294414d87f5105a) (w 0x20ec00b88390692 0x5e32680e9108a 0x128401f865b0edd 0x1adc2bf887b0242)) (q (w 0x20f441f88310802 0x137201fc835078a 0x1a6c2bf8209036e 0xfc41c84e9080e) (w 0x27743f0854f1022 0x1eec3dc870714e6 0x75c6838805105a 0x20d4422883b0b82)))) (q (q (q (w 0x193400b80e9107a 0x5e06580010006 0x21ec288836b1a95 0xb3c5d880c302c2) (w 0x15dc41f8831098a 0x1ae43df87310b7a 0x20b201fc349078a 0x20ec01f80c38536)) (q (w 0xc41e868f0c9a 0xd246bd403f906a 0x1ee435f89dd14f6 0x193441d88050f76) (w 0x20d4001883d007e 0x4065801701d2 0xfe2408218802f 0xa5422f8d8b0841))) (q (q (w 0x193434d853f0ad6 0x13b42f08003095e 0x20440ba857e8197 0x1014416829b159a) (w 0x20043a784ed098a 0x211433083490ce2 0x5862068227105e 0x1034113803f0195)) (q (w 0x5c07481611072 0xb04041403f8002 0x2cac0ad82190216 0x15444c28b9f05ee) (w 0x103411380030a22 0xfc27685e10d1e 0x2eb200bc001002e 0x112431385ff032e))))) (q (q (q (q (w 0x14844cb86ef0faa 0xdd410787110e26 0x1ad40cd8c5106d2 0xca40768a6f109a) (w 0xb3c0ff80dd0cc2 0x2394092883109e2 0x44400188e30642 0x22fa01fc31f11b6)) (q (w 0x23ac18f803f061a 0x204c12a403f863e 0x46c0c182548107 0xe2c5a988c5119a) (w 0xb3407680828197 0xc065893d1226 0x44401f832109e2 0xe2c466403f861a))) (q (q (w 0xc34d80368107 0x345a01bcbb309e2 0x24ac46f83210716 0xde01f831f006e) (w 0x215c01fc1af0739 0x24344968311103e 0x13c4190864d0006 0x3b432c88548197)) (q (w 0xf7c1b4821081bb 0x16fc2a882530d12 0x1a3c00180dd0aee 0x13c401b83210c9a) (w 0xfc40c40cb8196 0x231446583111a8a 0x13c4190864d0006 0x2dc4050403f8196)))) (q (q (q (w 0x237c47088bf0a7a 0x38c42b40a191c6 0x2152065c0031246 0x193449080e301da) (w 0x38c42540dd8006 0x3742e988c901da 0xfc05080cb0692 0xdc3268321061a)) (q (w 0xde18f84f10006 0x2dc3e28715134d 0x8cc3f68711016a 0x279439f8343169a) (w 0x23840eb85bf0b52 0x2ecc00384490102 0x7fc537832909aa 0x49441884f1059e))) (q (q (w 0x239400188e30642 0xdc18f88eb0cc2 0xfe186831f117e 0x75c55780c70c11) (w 0x2045d589350bfa 0x24f426a8bb3000e 0xc16783490716 0xc8401f803709e2)) (q (w 0x2b341d988188103 0xd2433888010e9e 0xfc04088d50cc2 0xde01b8321061a) (w 0xfe18f8bcd11bd 0xfc1c58bcd1255 0x232201fc321006e 0xdc186803f179a))))))))) (q (q (q (q (q (q (q (q (w 0x400b84f1139e 0x5e68a8a468003 0xde04d860708c9 0xfe21b849f1a91) (w 0x206350844d0ded 0x18204dc19119a9 0x1942030c04d0ca2 0xe3405740a1853e)) (q (w 0xe441ab8454816b 0x13fc47f40c78d2a 0x1f6a065c4b50d2a 0x564011814309ae) (w 0x175c311808d187e 0xb1455680910152 0x2e62011c4b50342 0x251a046c4b30592))) (q (q (w 0x2d1c4a340dd84b6 0x1a1a071c5210a52 0x42e34b8617070a 0x1e7c33780d50c69) (w 0x2e4206ac7f50e46 0x72426884710652 0xddc1ba80d512b6 0x35616786610fe6)) (q (w 0x38c06a810b128d 0x234c1678a951276 0x24744888aeb060a 0x17ac00e410b8002) (w 0x2a8c39889d51ac2 0x1034575830511a6 0x38c00ec93b0216 0x2ad208dc001123a)))) (q (q (q (w 0x3d61c280f50ff2 0x234c2cb80d5128e 0x448e8305003a 0xc6c08d810b15d6) (w 0x161c5f5401d91d2 0x124c03183e50b82 0x2444627894681ab 0xc144698001123a)) (q (w 0x3284286410b95d6 0xe5433a87cf086a 0x7544b08a730d4a 0x17ac51987bf0f8a) (w 0x182c2e08077194e 0x1324345893b0792 0x1484291852701c6 0x40407f893f1202))) (q (q (w 0x448e83850d2e 0x198c1ca8d7281c7 0x1e7c3388b7d0ab6 0x7fc2c387f50dfa) (w 0x38c59c893b0b82 0x24fc480810b070a 0xc14469810101fe 0x448e891115d6)) (q (w 0x38e474801d0636 0x1645198d8702a5 0x1fd439c86bf12fa 0x14a433086711002) (w 0x234c000891d127e 0x1da02ccaeb060a 0x1fb2085cd610b7e 0x1efc2fe84c70516))))) (q (q (q (q (w 0x2c2c2bb810b0e46 0x42e0ff8d61155e 0xeb40e580250a15 0x74c3f282c30cfa) (w 0x6941148c9f0fb6 0xe145d3869715d6 0x24ec08589330bba 0x3fc02c894701ea)) (q (w 0x247418288d301e6 0x23a40718aeb0002 0x19ea00ec31b003a 0x288c6ae40259432) (w 0x2404198405993ee 0x16438682cf0a52 0x448e89470636 0x741a1893f06a2))) (q (q (w 0x38c18288d281c7 0xce2071caeb11d2 0x38c47484a5070a 0x7419d835310b6) (w 0xdc45eb8032803b 0x24744a38529003a 0x1e469b40338002 0xd2401a80dc80f3)) (q (w 0x251c000891d149e 0x1362019c01d0066 0x52c12b87db012a 0x5fc0bd80a70292) (w 0xd604281a308ee 0x256059862d1531 0x2ce0c682e70e4d 0x7408a846b0cad)))) (q (q (q (w 0x42e4fe855c81c7 0x1e846638db910f6 0x240425c80e30f16 0x448e8911127e) (w 0x7446983970442 0x28ec37d89d68237 0x3cc35982ed05de 0x1cc43c58267198e)) (q (w 0x12e407780e301c2 0xe5c575890109f6 0x42ab891d1222 0x20840c188d3059e) (w 0x88400e811b032a 0x2baa071c01d072e 0x113a08dc0e30612 0x1e8414182ab03ae))) (q (q (w 0x157452e87710576 0x148408941498692 0x46c55e88210292 0x740198aeb0692) (w 0x38c076885b1222 0x29ec0eb812e8227 0x4e422e80788237 0x654410810f09f6)) (q (w 0x216c07181130306 0x742ab8aeb01da 0x199435640e38002 0x44e39089c5143e) (w 0x1fec22589ad0bed 0x158c1b582af048a 0x1d1c3d088f50752 0x52e29385230692)))))) (q (q (q (q (q (w 0x258435c846b0ba9 0x15720a9c0ef0692 0x24040a987a10296 0xb3c071840d127e) (w 0x448e801d11a6 0x42434f80348297 0x12cc043808d057e 0x208411085790a96)) (q (w 0x2bac114814b032a 0x38c00e8033072e 0x4265758309006b 0x2abc0e1864302a5) (w 0x144108acd0e8e 0x2bac29085230a4e 0x216c1a480e3081a 0x247400e810901da))) (q (q (w 0xd401983910002 0x10ac3c58b66800b 0xc941db8459022a 0x183c0668093058a) (w 0x5240ca8821010e 0x66c64f8165000a 0xe5c5758391021e 0x12e4019803501c6)) (q (w 0x7408480ed10b6 0x2aa002c001123a 0x165200ec4d7006e 0x79c301821f15fe) (w 0x93a019c5b10bc6 0x15140fd80358286 0x17e446187e2806f 0x29ec30e84310efa)))) (q (q (q (w 0x16f401b86230ad2 0x95c01989330aee 0x24ec42984b91262 0x15141ab859105ae) (w 0x4940cc89470d2a 0x24a449f890115d6 0x2444076885b000a 0x247446982cf0636)) (q (w 0xce57581350002 0x17e42dd83c519f9 0x110c218863b1266 0x15a42f2825704e6) (w 0x4fc670893102f2 0x1fc03980850266 0x216c4298033009a 0x1a542a2859101da))) (q (q (w 0x251c16b893b07ca 0x240457581250332 0x24a4469831b127e 0x2444000891d000a) (w 0x1f0421c86228067 0x216c34a85450066 0x24440cc80ed128e 0x49448e893f1202)) (q (w 0x4002892915d6 0x18da019c8d30636 0xa8c30589611b12 0x195453283bd0e62) (w 0xd24330808b01e6 0xb3c0d38457128e 0x12bc469831b072e 0x2bac01984f501b6))))) (q (q (q (q (w 0x2bac18480051252 0xde1f285468067 0xd668a80350fb5 0xbb42f5837519e1) (w 0x7dc3c987390d7e 0x12e416789b1099a 0x24ec6b1880e80e7 0x18f430585c90d06)) (q (w 0x12a401986010c72 0x35a03fc0051252 0x1cac38789dd124e 0x1fc49988410e46) (w 0x31cc372866106ea 0x1a84226852100e6 0x216c092819911d2 0x24fc5b48aeb01da))) (q (q (w 0x247425c80ef1202 0x1449480330002 0x11d437e4085859e 0x16ec2e482351276) (w 0x18e431e82e90c16 0x448e860100fe 0x1449484a90066 0x1fc392893280ff)) (q (w 0x18c3308085054e 0x1134290807318e6 0x4940cc88e90d42 0x2da457580ed10b6) (w 0x12e40778901127e 0x24a40198001123a 0xeba039c2cf000a 0x1cc19d800d02e6)))) (q (q (q (w 0xfc0918035089a 0x1a84076885b0366 0x2bac092819911d2 0x240449f8001123a) (w 0x2a1a006c0051252 0x24ca039c67d0756 0x17e42dd85c90f0a 0xcc30c86390c76)) (q (w 0x1fe000891d0972 0x1c2c26184bf078d 0x2161f284b918e2 0x2141b480af08dd) (w 0x17040ff8a9501fe 0x119c039807f1276 0x24fc31185650ad2 0x2bac0d984b916d2))) (q (q (w 0xcc076885b0d42 0x247416780051252 0x58c410407f8002 0x1fc01f800d006a) (w 0x3b442d86a1026e 0x66447480051252 0x448e8aeb024a 0x10e2006c901127e)) (q (w 0x7ac28a86231a2a 0x4d400640358366 0x66447486a1006a 0x49449f8901128e) (w 0x2444076885b15d6 0x247446980051252 0x2e9c040400d8002 0x1dba01ac545070a))))))) (q (q (q (q (q (q (w 0x1eec49382e10786 0x21ec11187870f26 0x24cc0eb85c301c2 0x240454a893b0276) (w 0x24445b480ef127e 0x247425c88d3059e 0x1fe00680330002 0x6cc03f80f30069)) (q (w 0x1449480ed10b6 0xda006c00d15d6 0x18c158893b0b82 0x15c44108c19090e) (w 0x151434a8c8103f6 0xcc0068220806b 0x9ac2c98636801b 0x7bc09b815f0052))) (q (q (w 0x2b4241847f012e 0x338424f843f029a 0x150c3488603049a 0x24cc0d9810f016a) (w 0x8a418288e90b9a 0x2bac00680051252 0x2444019893b0b82 0xde000891d128e)) (q (w 0x2f9425f858d1775 0x1d143a3895b12c2 0x96401b83690742 0x119c2a180b50d22) (w 0x24042e682b10366 0x448e83490cc2 0x24a4114830511d2 0x24ec2e0810f000a)))) (q (q (q (w 0x2bac4a389110066 0x40c51d4037801a 0x240c3af802b12b6 0x741df83d7083a) (w 0x326c3ed84a90c02 0x17041f281b305c6 0x247448884b90066 0x43c00289290002)) (q (w 0x8a45758ce1001a 0xfd42398bba803b 0x11144b08be5097e 0x1d143a3895b12fa) (w 0xda41c383a104b2 0x3422015c3490cc2 0x20343f0866703a2 0x1e2c524870712c2))) (q (q (w 0x34544a484490f26 0x198425c89010a42 0x244401985c10692 0xc144748001123a) (w 0x2bac00680051252 0x7401b8c1c80ff 0x43c49980630366 0x23a415885cd0056)) (q (w 0x345758229060a 0x448e80051252 0x170403f8901127e 0x251c49d89110066) (w 0xe845428234803b 0x1a443a7870704b2 0x2d440080e101de 0x1fc00e862314a2))))) (q (q (q (q (w 0x18c1588349021e 0x23a40d9893f1202 0x144948229060a 0x17044a38aeb001a) (w 0x7648880331276 0x1e404882c50bad 0xae0878ce10d26 0x1e2c232899d1535)) (q (w 0x34544a480930c02 0x1734499802b0a42 0xc1447489470972 0x2474575800d0452) (w 0xcc49d85c10002 0x7441084b51222 0x1a4a01bc0051252 0x43c68a80a900d6))) (q (q (w 0xdc03fc5150c46 0x6cc00e8821096a 0x3400289290452 0xa4c0af401d95d6) (w 0x180c31b82f504da 0x8a40d985c917d2 0x10dc0068aeb021e 0x18640028929093e)) (q (w 0xf1469f4037803a 0x1a42040c5c31016 0x742e48b95006e 0x1449482290366) (w 0xde0068aeb021e 0x22e1d089b71631 0x5fc5d780410b6d 0x2b54305808b06d2)))) (q (q (q (w 0x20449985c9006e 0x2444031801d0692 0x6cc410810f0562 0x8a418288e90002) (w 0x251c00289290066 0x2e3201bc00d15d6 0x172456a860b17a6 0x14842a180811266)) (q (w 0x18c00e86610692 0x441082b11222 0x24a4019830511d2 0x345758947000a) (w 0x130c1b682ac8103 0x9642d583a11542 0x1a443a7897d135a 0x20043fa87fb0972))) (q (q (w 0x188c5288467016a 0xac40878081006e 0xcc49f89011042 0x198448e83491222) (w 0x23a44a380010366 0x144948229060a 0x742cb8aeb001a 0xc940b8806a803b)) (q (w 0xac68a809310e6 0x8a40d9800d060a 0x24a400e84b515d6 0x7425a807f000a) (w 0x1449482290366 0x31a00ecaeb001a 0x74006802b8a8a 0x3600289290452)))))) (q (q (q (q (q (w 0xe8465b83690d4d 0x2004087874f0272 0xd241c58a5111a6 0xcc59388e90562) (w 0x1449481b309ea 0x234a00ecaeb001a 0x1a84474838b00ea 0x34541e9809f021a)) (q (w 0x13d40198001003a 0x6cc2578821128e 0x3400289290452 0x118468a401d95d6) (w 0x13d459381c10376 0x23a201bc0870962 0x251c01980370716 0x14494801d001a))) (q (q (w 0x4e2019c8d315d6 0x13d40438033021e 0x24a400e81bd001a 0x3422b8aeb000a) (w 0x16002892915d6 0x3641f831f11c9 0x7641d831f11c1 0x2bd200cc019106d)) (q (w 0x127400340338a0a 0x20d418f88da806f 0x12e4167845280eb 0x19c246841a80ff) (w 0x30ec29189fd078e 0x1e2c3d089491296 0x1aa436284b90ec2 0x11ac60b85e680cf)))) (q (q (q (w 0x2e0443d87d500ce 0xd2425c82cf1402 0x19e07780e101d2 0x2a7c3e8816f0e61) (w 0x7fc03b807f1a5e 0xd2425c82cf1402 0x349a03bc3cf01de 0x2b3454f83d100d2)) (q (w 0x1d1c39886ff0d8a 0x7fc0a986b30d52 0xd2425c82cf1402 0x1a607780e101d2) (w 0x14bc30683eb0049 0xc326892c804b 0x12040c00500ff 0x148c2a6408b8c9a))) (q (q (w 0x255464b87ae8123 0x2ae326801c812f 0x6400280c90865 0x24f2056c00101d2) (w 0x2be00280030716 0x2d600282270431 0xf3c1898067105d 0x20fc1f2864d1076)) (q (w 0x20c40028003107a 0x31e00080e90032 0x149c4f187650b9d 0x1cdc3be87830a46) (w 0x741f285bd14f6 0x33625c88310846 0x24b449783e500cd 0x6441880050006))))) (q (q (q (q (w 0x2fd2033c00101d2 0x17ec2c28c0b198e 0x1d843c585f30cc6 0x11ac3de8a71025e) (w 0xd2403383c514f6 0x20c4002864d019a 0x3a400c8c4f0972 0x170403b40678002)) (q (w 0x359449e894307ca 0x313c41880050006 0x1de00080e90032 0x180440d869f001d) (w 0x27f42ca80d50c06 0x17dc28b81cf077e 0x1dc4ea899d1466 0xc7c076884d001a))) (q (q (w 0x313c06685db018e 0x108c54a8c7301e6 0xb3c25c80ef000a 0x20c4000801900ce) (w 0x14c46aa400f81d2 0xf9425c87610f16 0x27f40d58be0818f 0x3c28b81e505ba)) (q (w 0x2a5463980c7133a 0x1400684230b82 0x6425c80ef1062 0x19c167800101d2) (w 0xbbc112812e801f 0x1324626851702a2 0x21ec29189fd0ab2 0xd243a38c090e62)))) (q (q (q (w 0x20c407780e10d66 0x12e4167806716d2 0x40748019001e 0x17dc331879a818f) (w 0x156c246840f0ede 0x20c443d83e1018e 0x12e4167806716d2 0x1e8400080e90032)) (q (w 0x298c29889fc818f 0x2da4418887b018e 0x6425c82cf00ce 0x1e2c3b0800101d2) (w 0x1df458d87e2818f 0x156c2fb85210992 0x35625c84130822 0x145c20d822b025d))) (q (q (w 0x149c4fe8559078e 0x31c06a8a630a46 0x1d843c587a11812 0x5bc22387470e62) (w 0x2e041a480770d1e 0x1f4407780e10d66 0x2da4418800f10f6 0x6425c82cf00ce)) (q (w 0xc49b800101d2 0x18546534077800a 0xf942e08bb11296 0x1dc398878b0f7e) (w 0x1f443ec811b02de 0x2da4007834910f6 0x20c41678c4f00ce 0x407480190972)))))))) (q (q (q (q (q (q (w 0x3a40558004801f 0x1cdc29480cc80cf 0x1421180670af6 0x1de00080e90032) (w 0x20f4055c30d1199 0x3a4002800f0006 0x3363268538818f 0x3a4002800f0866)) (q (w 0x17ec3df8718801f 0x29c435c85230a4e 0x293c00783c50e6e 0x1dc1a480c707ca) (w 0x3a400c84b91062 0xe4025400f8002 0x5e45e189510082 0x19cc2f281430076))) (q (q (w 0x29642c88931000e 0x16042bf85450882 0x1a6c4188199108a 0x3cc329883f09c2) (w 0x64045883b1962 0x3c28c8321107a 0x3a400280030002 0x1407483210186)) (q (w 0x34a443e85528073 0x7201dc4f70d36 0x14211808b079e 0x407480390032) (w 0xc056883c803b 0x23f2020c0e9000a 0x15542a289eb0806 0xf941b2808b126a)))) (q (q (q (w 0xb8c1a4869b0102 0x10427b801901da 0x14640028039003a 0x12e00080e9001e) (w 0x78c1ab8403000d 0x215c05781a70a8a 0x10427b804b0192 0xe4002869b0006)) (q (w 0x6400e800f0a32 0x377a020c00101d2 0xf0420b84970402 0x28ec26183790206) (w 0x256c4d68763097e 0x1fd43fd80e10e0e 0x19840128a511002 0xd2400784b91062))) (q (q (w 0xf9441f8041003a 0x20f42e080010032 0xe407480050006 0x2114015857e803b) (w 0x20b40078519003a 0x3e07480010082 0x3c02080030155 0x14dc01d401d800a)) (q (w 0x6cc27b869b0ade 0xee0d981e307b6 0x1400780410199 0x6401c801d079e) (w 0x17da007c00101d2 0x1fec04489ad077e 0xa3452883df05f6 0x20fc4188519149e))))) (q (q (q (q (w 0x89c4178349106a 0x3a400c8005001e 0x3a4219401d8002 0x160439e4039800a) (w 0xa5421b80ed1046 0x7434d84af09e6 0x20d42f08003108a 0x15ec002800f01d2)) (q (w 0x12542ad401d8072 0x1063bc89fd0aba 0xf2c2fd89d90bed 0xfbc1c1882c8097) (w 0x252c020887b0536 0x11ac3c587a101de 0x20f441f84b91062 0x20bc01c804b0006))) (q (q (w 0x64002800f044e 0x3a428c800101d2 0x184c41140778002 0x20d400e807701da) (w 0x760748005001e 0x321c4a5887b0081 0x12c235878b0f42 0x20fc2df81d70972)) (q (w 0x3c113882f003a 0x20f401c80010032 0x3a441880050006 0x12bc04f829480ef) (w 0xc00080968103 0x16fc0eb80050bc2 0x10bc023840a8113 0xe7c11b8369009a)))) (q (q (q (w 0xac404487470dfe 0x1cf40c181b71022 0x2d425780810882 0x1dc28c890b0d36) (w 0x740eb85bf0afe 0x17841a480390af6 0xc41e8835105e 0x3c113800101d2)) (q (w 0xc84002401d800a 0x1fd459b4039803a 0x33416780690be2 0x14033803900fe) (w 0x6c00784b91062 0x40748019003a 0x16a443d81e4808f 0x20c416780591966))) (q (q (w 0x108c00680470972 0x6c29480050072 0x40748019003a 0x3c1138409117e) (w 0x22fa02cc00501d2 0xe402c83630812 0x3c113800d0846 0x40748019000a)) (q (w 0xc34041400d808e 0x740028003127a 0x21ec3fe804080b3 0x1062df894b190e) (w 0x11ac3c587a100b2 0x12e4418803903ae 0x6c006804b001e 0x3a400c8047003a)))))) (q (q (w 0x2b1434040598002 0x207c2f084f90966 0x1043478003121a 0x1e842fb8acd077e) (w 0x11ac09787470f16 0x12c02c803903ae 0x6c023800d0692 0x6425c8831000a)) (w 0x74007800101d2 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835061),(1,2040039),(2,2031669),(3,14631420108),(5,1013430876867469472),(7,598069),(8,110510717607976),(9,9408839363031146307636),(11,74961702841850857367634065),(12,14362001432),(14,1245237),(15,7674683292164526555269),(16,454916893846347808),(17,5030594715175966947592299277762601),(18,4686022490507453284431),(19,46525130010742826557783018533422366745),(21,140202833535133),(22,69521425950593788386140320),(23,14056905430107952029764),(24,104465886920851),(25,257511174986999934456613183496),(26,347129224891313467926438984385975326007337),(27,981899631423725713),(29,77380661416333875822698649),(30,100609676443681),(31,9445849982156702081181),(33,4685786328807751968062598087360656),(34,1026874047126118425),(36,77077212075463598836686900),(41,123622995561076170835623961),(45,8052809881137044397161287738605572),(48,74961444497329386017726473),(53,7674624745370176069774),(55,79723788034088),(57,8191223660772641185942),(58,1121506263210393624),(60,1116976830026489993),(61,79723788017704),(66,1416241617112322296214252633592421654844293126),(70,9150490370406500933672),(72,436899197472964640),(74,1148538315530027191),(77,10330613544186575724551),(78,574474001664461020513143545988),(80,9150566931600166232104),(81,1216014784571498502),(88,9150598488687287804054),(89,3579091736498079801373),(93,9408699751442496397364),(95,2150190453584585897409895756668932),(98,3726679194388408827921),(101,77078171598920747150672017),(104,7708187255892936298190171066081309),(105,4501460453284643151904),(107,1270064574820999191),(108,1491011),(109,15638011944),(110,9372062935484193013782),(117,110513871790215),(120,1918587497650707283972),(122,1148554259925115073),(130,1878058225996734500),(131,314468809722755134034704408601),(133,980554900497293905711617032224),(137,144295842289536806560234485349711916400669),(140,14942785995908504469570),(142,14352044306644888641580),(148,17114521793),(152,8191178624776166097041),(158,13208364209366676987945),(162,8191345273908451582099),(163,999920078253678749),(168,3837292106486395731976),(170,67103057689934427164221585),(178,136354073288905),(179,999917328266731670),(180,571992890965196832),(181,968382781804240968),(182,123709488177287),(187,4665424676533369262663500282511401),(190,1876020),(192,14130777953351474946080),(194,1351732),(195,1116978479695929377),(197,123625246063853163400921113),(207,1153027620231151773),(212,981897979001708685),(218,12952436776),(226,767554863178799545422083989526),(227,9445746396615218012313),(230,140754603065551),(238,90718635196456),(239,10773132750418941878276),(241,9445881507353825239200),(244,12282175540),(248,12953264180),(249,572010485298741280),(252,36876074875914471537483817),(258,262474420603587151727434194969),(259,31435871780660140451487751),(262,15503581224),(266,127006345191559),(267,819750800901324841),(269,1035923583015108649),(270,1035927981061619753),(275,16711688264),(284,262474421489161483201370275844),(285,2398355975300804952081),(286,11208302632),(287,106115557081140),(288,1116998272919207977),(290,17614096561584327188257083269163991089),(291,15385156547615750807578),(292,38085074311363111413989420),(296,11806353092076256960529),(303,14020966714974589665325),(304,13134550210374361653293),(305,103374594950229797806350343),(306,1040450275608486041),(311,4095636594410358407207),(315,767554863178799545422083964932),(317,15906668685),(318,16644276249),(319,8194885793540530675556662273974297),(320,140202229817476),(331,8302034751047588880529),(334,1860040527677186103),(336,9408695258289840373905),(339,14610298719827592028177),(346,3837377678728076271624),(347,97318524297256),(348,9372022476213056839720),(351,7674624743720103247912),(355,2039860),(356,11879456808),(362,7748194937404992988558750296588350),(363,17114652897),(364,8458027278539772777923995492532268),(365,572010483352584221),(367,38387896273750158727315488),(368,1540278906820091926),(373,8377402720568368475406257415856166),(377,1153061708984205414),(380,292766415063351318),(382,12953509940),(383,12281348136),(384,103915527053364),(385,136352394297396),(389,1148515222295814196),(391,1148513574035103796),(394,10268082216),(395,16710533160),(396,109961632350261),(398,5192853997446933130936170600202294),(400,16711360552),(406,38387896201692564689485856),(407,25502253107),(409,77380403053824954267607197),(410,1842030526073380910),(411,628940642424331266672850813070),(414,537322803057351503084967264392),(415,1000352269719158940293994381341),(418,25501851677),(419,4685968444013859553312),(421,96717644530288697423372305),(427,1153045214564819101),(428,15101288605),(430,1878056574849982500),(431,119687567144357779625836561),(432,106115556941876),(435,2251609936497299083896645445173292),(445,1000352270494106844473350889489),(446,12953575596),(447,1711425589539807292),(451,12819292332),(452,1148541614467506348),(453,571992890495377449),(455,38387896246749454301323311),(457,71637267464309880411791496),(458,1842008532686258180),(461,33551455035463848864268334),(466,28723593324),(472,2695489),(473,118210990121105),(477,140203639136446),(487,463926292795433001),(490,9445746396066469249184),(494,125358017388685),(500,257513593465923039463133675537),(502,108202698242201285713911815),(504,65139433208091310841994807934703960110),(505,3579091736498079531030),(510,8191327264457543311495),(513,77379554490088964775714969),(534,140202833731774),(538,15053020595190753755202),(550,9445746397714998370461),(555,140202833682585),(557,71637415128356456089854150),(561,123709488177345),(566,886471457437845056170932953120),(572,7969930299075065339973),(574,1013431426018943109),(575,9798992004),(578,8781663611061588770958),(583,1117012568382734481),(587,262472305868950137102397882384),(588,8117414157133615865989),(589,77076695566629534834950196),(592,968387731620339857),(593,69521425946093487897444506),(597,1148541614467653789),(603,9445881507353825190033),(613,11437445230550092996630),(617,8302034751047790600349),(621,123709689569484),(625,8302034753247350726816),(643,257511175503540295367743766536),(644,1148541614467506329),(649,1117016417076060224),(655,1540278906014343187),(666,972895727280857221),(672,9408875425917187055816),(687,7969700589106730508421),(702,3763523143490420809734),(708,983027757818548724374880436228),(709,140203236532439),(716,12483698833),(719,990895282853224595),(721,140203705983071),(722,1932114065640579097),(726,1148538312039997492),(729,15638257704),(732,128108608430120),(741,572010484829003831),(748,8301741978034784763944),(751,8301741978034516303912),(754,12483698728),(756,9150634525732254580777),(762,222654795816966),(763,22817726532),(776,2109586025132282222282367259844616),(778,1648386740299874350),(781,4685909891718998056985),(783,3062407236757427003399),(784,1148545463832142025),(785,1117016417478754461),(786,12986944724889436946449),(788,7563957790077264994440),(789,119860794851473),(805,68010268680581851062206621),(808,981871040161447976),(810,11437553318590417354774),(814,8191322743263783526545),(815,127008023060633),(819,25502113852),(821,1013428127350202518),(834,981902929958609095),(840,67102135280663800793243798),(841,8191178622027387027601),(844,77077323026176458423279776),(846,122060287959172),(854,549492485215731741),(855,968384434159108228),(859,22817759300),(860,27984953404),(864,15237582613718174720038),(868,3318031),(869,3547409),(871,633902378285713624794976723096),(872,19647332212727234408218646),(873,4685968444562810036279),(877,3449113),(879,3514649),(880,3547417),(884,3350811),(896,3449129),(897,3481897),(899,3547433),(900,1769972931565568044),(902,1783483730447679532),(904,1819512527466643500),(910,119688342092277903713206338),(911,7637857366808617689224),(912,14942340130748496445506),(915,3579091736498885148704),(918,154487692648470),(919,257515709381282286892631638024),(924,3547447),(925,58491711151697928865188267602573787161),(935,3547457),(936,3252551),(937,486442091439161376),(941,3252585),(946,3481929),(951,14610298737421724516418),(952,3579091724402780667936),(954,13134550210374361489413),(966,311992929939422362203222278210),(970,15237582613718174720022),(978,3514721),(985,229255154540621),(986,4685896380920317272089),(990,549494685379928124),(996,1040455222470844551),(1011,549494685379960905),(1020,140204377366732),(1042,8301940153461960220805),(1049,31435650338658765123092488),(1063,7563957791726800871560),(1076,140200686092433),(1079,15237402456538739040278),(1081,1013422626637562001),(1082,14647012062339038109700),(1084,1044962114592628775),(1088,12101519019901194674201),(1090,31133566403654604560670725),(1096,572010485097414688),(1131,1117003217700716560),(1132,140754602934479),(1143,1441256895997812796),(1145,140202162446502),(1147,14429692051),(1149,25994340335148078815395844),(1155,13245230645675735433224),(1156,119307279974472),(1157,119303454654488),(1171,186923755462729),(1184,454899299512557600),(1190,210015244501054),(1191,188022797295638),(1193,27985223757),(1194,3416421),(1197,3383639),(1199,3383607),(1200,3416445),(1204,4501460470880117825568),(1207,1148541614467260561),(1209,13023973324872827199510),(1214,3383679),(1216,846764701413171340),(1219,3579091736498884837398),(1225,1720444882952658999),(1228,2109625644049759195789689912344598),(1230,3416405),(1231,31133566412661804285370376),(1233,257506036793998641153001570312),(1245,102762605728309663215173636),(1246,8191061518541202309262),(1247,1860020734655873062),(1249,102762605728309663215329286),(1250,262470492037476332793191841836),(1254,1585320400316006417),(1255,140202229817497),(1262,3514709),(1264,123709488152729),(1265,3383655),(1272,314470321470415540720478142508),(1274,1787965337157812228),(1278,119687567288493311217205314),(1282,11437553318590417354790),(1284,26296571794562482897608708),(1285,96718751479049957876768785),(1288,311994441502525245713119985710),(1290,3449175),(1295,14905446628856175190060),(1296,222655534014470),(1298,38387896201690914952200230),(1310,11806488200064608370720),(1312,1396163716931960851),(1313,4686022487209387999264),(1317,3210048754887929675801),(1320,25502408764),(1326,3579091724402914983968),(1331,208915397091373),(1333,9445804950009255952588),(1336,486444290596741180),(1341,186923755389001),(1344,15385071003414905258044),(1348,8302034753246343667857),(1352,1860056471401119795),(1354,31133049917338539434254358),(1355,4828673498901657855899708563868053727231492100),(1356,140203706245310),(1358,10330424401798990340103),(1364,571992890830938144),(1368,255044968012293734397450125334),(1373,140203706269883),(1375,3579028674008131698720),(1379,2150098843603716459575852614696964),(1382,11806353092076122742801),(1384,2150175604651270268315717607825425),(1387,936844940499099784),(1392,4685864851325416120375),(1394,1396163717401862163),(1395,25502253147),(1398,29319919505398866802827289),(1402,1441187617638162449),(1404,13208765030283403345958),(1409,99135754568056224505733137),(1412,1441187617906565137),(1415,1396149973036507155),(1417,8781650092566125265041),(1418,1585336894333083680),(1419,571992890495205405),(1420,210015244632126),(1428,14094708658021262041135),(1431,10330568516987066195975),(1432,2576128491667288936085707345477676),(1433,3137817),(1434,32945590051500394952376348),(1440,70126110225837986101665990),(1441,1720444884831576111),(1442,14905446628855839596585),(1447,486424497105379345),(1453,1711543784623677472),(1454,25501900859),(1455,9408902454111484059824),(1457,210015244501039),(1458,571992890495336477),(1463,118210252169382),(1466,8191210155471317213326),(1467,140203236450505),(1470,1333122667058085893),(1471,1441221704109482016),(1473,140203236507838),(1475,4686022494356415168544),(1481,252559716987521837668862312452),(1484,74961075566961964667256977),(1485,2251607453362558651177463149805572),(1486,936844940499099788),(1490,871608923411475773052359835680),(1492,886461786031288140784654999584),(1496,11437445232199360462895),(1500,140203236335814),(1504,9445746394416597770400),(1508,71946615422698075208001273360090923033),(1509,14905541226988472623148),(1517,3579091736497408442390),(1522,229256362385485),(1527,436899197472735254),(1529,9445746397715669524640),(1531,12617964804669589348377),(1532,8781650092015966797969),(1534,8302034753246813757597),(1536,262470492037476332790507159556),(1538,68010268698597898839072796),(1541,99135754568063921825587268),(1548,140203236532443),(1549,1824005682270248983),(1551,31435650307130816536387592),(1553,70126220946839223790018693),(1560,4501446954581060010003),(1561,10330505479785952755729),(1569,224854557270022),(1582,1315079681447624741),(1583,1010197459362780702218998349890),(1584,17114603703),(1588,13208422760010325221414),(1593,14647106643980540108804),(1597,186923755389005),(1598,14094852773211485651023),(1601,1711434935388610605),(1602,8302030241949530955840),(1606,14093884496544365289527),(1608,127007486189734),(1609,348491517900018685580860841230456612692120),(1610,14905446623357811671084),(1612,1333122667527872517),(1618,99135754523020228232028167),(1620,807160482324201356930176049158),(1623,229254953058377),(1638,1585320400517603353),(1645,1013398437112578076),(1649,1148554257374871568),(1652,229254953058381),(1655,15638257736),(1657,136351724003460),(1658,16644276376),(1661,9445777926211126263919),(1664,74961518311344329976971421),(1672,3800421132487614603289),(1677,628940642424331268322118254734),(1682,257511174986999934456344789009),(1686,1950115816477630469),(1688,9150485837117039239190),(1716,84628386433217748785111057),(1720,31435871731111196889522201),(1723,11806208971389616332832),(1744,2576128491667288936085707815362606),(1756,1585320400316342304),(1761,1013430327178879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x336c0e38bc11909 0x3a403a80ed109a 0x13dc34d800f044e 0x360008005003a) (w 0x1400e838b0641 0xc34462400d801a 0x740078913001a 0x145418e401b800a)) (q (w 0x212c0d981c707aa 0x12bc27b800d01da 0x434d801b061a 0x1a006c005003a) (w 0x71c1ea85151782 0x13dc076885d0366 0x434d801b095e 0x360068005003a))) (q (q (w 0x6e27b869b0075 0x3400d800f0631 0x115c002801d0002 0x600e8001001a) (w 0x8d2002c4a909b5 0x129c01b400d8172 0x6e1ac8006801f 0x76090864b0cd5)) (q (w 0xb1a01bc06d08fd 0x40be40398002 0x2b5c314848e8077 0x26f419b8d1b0286) (w 0x257c17540418346 0xbb40fb8c94808f 0xb84654404b85e2 0x27d42608a410a3e)))) (q (q (q (w 0x3f417180d90ea2 0x19e00082fc80b3 0x2a5432386491331 0x210a034c3e503fe) (w 0x26fa036c001062a 0x1ab41d187450c86 0x9a03ac18d069e 0x67424d4027962a)) (q (w 0x287c13f40778002 0x2a742fa8b5d16b6 0x1e843a786e112c2 0xe9203fc1930f52) (w 0x3741bb8b350b4a 0x198433b80fd0c36 0x18740e640818002 0x1e946dc80268107))) (q (q (w 0x64c3a4874d0db6 0x1c403e847e804f 0x12142b3863a80e3 0x324410b82990522) (w 0x186424f87c907f2 0x22600081de80fb 0xc02045c0010309 0x411f40978002)) (q (w 0x2ae00081e8813f 0xc2a056c0010605 0x407840af8002 0x2e60008a08816b) (w 0x4a061c001061d 0x41b040138002 0x1260008048818f 0x7c2064c001062d))))) (q (q (q (q (w 0x418a40cd8002 0x37600081b481ab 0xf2070c00103b9 0x417f403d8002) (w 0x3a60008c5c81c7 0x16b205dc0010175 0x157c01b40018002 0x78c31140378272)) (q (w 0x11e0ff804681db 0x198401283710109 0x3fc08084b903fe 0x2c5a012c5c100d2) (w 0x2842034c85b030e 0x18fc63485a708e2 0x188c30c8b12810b 0x148425a8297002e))) (q (q (w 0x1ed41ef893b1042 0x41c07e8d110476 0x247427f891100d2 0x5e1b88125127e) (w 0xda421686230d9d 0x1ec2ef40ef8d2a 0x1ba406b865480f7 0x10d41698341048e)) (q (w 0xe442140d7938a 0x3fe29a869c81e3 0x2561c8809502c9 0x1bc0bc81430ca1) (w 0x1be0ce811f014a 0x2674493895305a9 0x2f402780a28207 0xecc410404f8182)))) (q (q (q (w 0x2a42051c8d31416 0x11c50283df02d6 0x7fc051874512be 0x234c1b8865f1276) (w 0x210c06a840d1252 0x16fc32f893a8147 0x210c49980d50146 0x190465740a38076)) (q (w 0xec458140bd8f42 0x1544dd40c19416 0x1d1c2838015133a 0x2941d381f708fe) (w 0xd040208b45066a 0x14842958721086a 0x1e40f980211552 0x224449f80d911ee))) (q (q (w 0x304410811106e2 0x210c4698933078a 0x157200ac03b0cee 0x216a02aca43017a) (w 0x234c1b8801505b6 0x2b1c512401580da 0x2d740ec8649097a 0x26744b0835d0986)) (q (w 0xf141b88993100e 0x5042cc40bd8cc2 0x11fc0478157067a 0x10405380a5012e) (w 0x19840fc80bd0a42 0x23dc0888079006e 0x540c1818d10b6 0x36403680c11042)))))) (q (q (q (q (q (w 0x210c33b893f11a6 0x5601d8933078a 0x24cc00a85c301a9 0x28c488803b1086) (w 0x2dc09640159252 0x1d1436b8561074e 0x64c1b8879512e6 0x9841028b928083)) (q (w 0x25f436083a71652 0x3e43a7873912aa 0x1e843cf80e701be 0x10431f86690f52) (w 0xdc452e8a430aba 0xae431e408f8326 0x1abc014827b0c66 0x137c1fd842507ee))) (q (q (w 0x36c04584e502ce 0x23dc33b803b0022 0x1e8415482d88117 0x28e0c98ccd157e) (w 0x271416f82890da1 0x3cc0518491048a 0x2aa41a683410116 0x64c44886a30cc2)) (q (w 0x23c295852106e2 0x244447b808d1042 0x234c49f89330cee 0x22e01d892901b2) (w 0x1b041d38b291735 0x3e43a7873912fa 0x1ea43cf80e701be 0xdc42ae83470082)))) (q (q (q (w 0x27c42e340418326 0x1c74122875b05be 0xd341a080a30922 0x64c44886611552) (w 0x2084020852b06e2 0x36404588f7011a 0x234c4948933127e 0x2082020c03b1222)) (q (w 0x2ccc5a1408b8142 0x2dfc21a89c500a6 0xe9c12e86610042 0x64c1b880270746) (w 0x24fc06c80550a56 0x234c1b881931122 0x24a4020803b1266 0x54092804519ea))) (q (q (w 0x56474803b1252 0x38a013c0ab1085 0x544948027008a 0x37200ac91d0076) (w 0x3344218929008a 0x5601c803b002a 0x24ca020c97d0205 0x172c47440558076)) (q (w 0x38c469408f802a 0x2d8a047c039011e 0x2ac46940a18302 0x5442185cb0147) (w 0x7cc60d8bca814b 0x64c25c8941130e 0x294480893f1266 0x23c00a852911d2))))) (q (q (q (q (w 0x210a047c0390076 0xd541b340a5819a 0x7cc5c383f30656 0x6245f78bdb12d2) (w 0x24cc04086610a52 0xb8c07e80d9127e 0x5405280ad0076 0x24a401c808f072e)) (q (w 0xe449940158072 0xfdc23e40818076 0x134c005847f1682 0x12bc27381a111ee) (w 0x1744005c03b02da 0x29606d800a811f 0x99431184e3000d 0x2084158899f1276))) (q (q (w 0x23dc09c8037009a 0x14fc01c84eb1b86 0x27841ef8111034e 0xac407f8820806f) (w 0x14fc01b885b16ca 0x20400a84eb0072 0xe4051403781aa 0x6600c80f1006e)) (q (w 0x3c4066803911d1 0x1bc23f40198032 0xac451e403780f6 0x14fc052404d831e) (w 0x1744611809c80df 0x1a203dc4af09ce 0x1be092801500de 0x20844af87450099)))) (q (q (q (w 0x7fc41280f305e2 0x11fc5f986310162 0x68400584d31276 0x14fc0b6808f11ee) (w 0x4941b8806900de 0x144c00a84af09ce 0x2ca451e404d802a 0x201c3a383410e22)) (q (w 0xd3404481050e62 0x39c51086f51552 0x244449f82e301b2 0x14fc01b406f81f2) (w 0x10436b403791ee 0x63c0378c330db2 0x542ab80371042 0x244449f82e301b2))) (q (q (w 0x4940348371009a 0x712020c0810032 0x1d3c39c896104be 0x902037c80f100e) (w 0x10409282e3072e 0xfc68040418032 0x26743d989c28113 0x4f42f48cfa811f)) (q (w 0x1efc20e857d0b2e 0x119c24f808f0ec2 0xebc1be80890c46 0x24fc07980f900e6) (w 0x24441e281ad00ca 0xec3508357018e 0x29ec30f808e80e7 0x26743b2841d08d2))))))) (q (q (q (q (q (q (w 0x4b439786d90dba 0x244403983c500ca 0x1ce0928cf5127e 0x14fc1ab803f0035) (w 0x203c081401b8d42 0x542ab87310e72 0x67a01fc2e301b2 0x3424b4089818e)) (q (w 0x1d9435b81fd1102 0x26743d9808f0e06 0x96413b87310e6a 0x49c044836906fa) (w 0x6c311846701ce 0x24fc17180d90aae 0x244403983c500ca 0x37467a853f0d42))) (q (q (w 0x54026804111d2 0xe400c81250102 0x14fc273801c801b 0x23ec11d401b8342) (w 0x188c680401d87d2 0x7441084a10cba 0x240429f81690676 0x68405688e9007a)) (q (w 0x234c00d891101c6 0x8c021401d802a 0xb410a82130d22 0x37c00e836916de) (w 0x684071801b01ce 0x54090853f024a 0xe40928cf511a6 0x2442006c019001a)))) (q (q (q (w 0x1a8406e83330b86 0x2c2402d835e8037 0x1d3c3708b7f147a 0x17ec336401d831e) (w 0x203c35b82d50047 0x39c00e87871002 0x20841b8803f161e 0xf14071803711a6)) (q (w 0x14fc00589110b86 0x542ab801b11d2 0x16ec04086610032 0x33d4480893f001a) (w 0x2e01c8019024a 0x2e00580391239 0xbc458c82d304dd 0xdc44af897d0caa))) (q (q (w 0xbc443c8b18801b 0x664af897d10de 0x21bc17885a11631 0xaca00dc95f12fa) (w 0x1c841d0871b06f6 0x1df46418c7b1b42 0xe3c00d87450fea 0x19841b880fd0102)) (q (w 0x1ed4296852f0972 0x9ec2ec401d8016 0x12d4164823d0c6e 0x63c1ef88210b6a) (w 0x2d0c1448a3d1496 0x1a458c860b0736 0x1d143da852d0a5e 0x16cc00c87f50046))))) (q (q (q (q (w 0x24fc480801d1276 0x38c46980fd06e2 0x49433080dd11d2 0x20400a800b00da) (w 0x80c621402d8076 0x201c39c82f101ae 0x8c21a802d101e 0x16cc00c87f51906)) (q (w 0x14bc296801d1276 0x240449f80e50f6a 0x204330837101fa 0x234c06e88e90016) (w 0x292a00ec06d01c6 0x132a016c59d0b36 0x1b4c4078b310e72 0x320c011802d191a))) (q (q (w 0x3f42bb801b0fea 0x12e4040866106e2 0x106a016c00b0f6a 0x4ac621849707ce) (w 0x171c1e280531866 0x8c3b784350eb6 0x643fa86d70ebe 0x14bc296802d1276)) (q (w 0x198400e85bb0f6a 0x234c47480fd06e2 0x542ab80e301ba 0x24fc036800b0102) (w 0x37447440199202 0xb6677807c803b 0x8c6418b5d13e1 0x132400d40238cc2)))) (q (q (q (w 0x16fc01187f5008e 0x3014311802d1276 0x19fc64685210a5a 0xdc433089010102) (w 0x234c42180cd11d2 0x12bc42d800b0032 0x9da00dc0151222 0x97c26183cd0172)) (q (w 0x1d3c39c899d12c2 0x24fc00d880f100e 0xdc404086611202 0x12e442180cd11d2) (w 0x6e005801911a6 0x3411a805d18e5 0x29ec3c3877d0e0e 0xe6c12182a503ee))) (q (q (w 0x19fc646852d0ede 0x1f9c57085c306e2 0x9404084b90cc2 0x234c06688e90036) (w 0x2c00c8843127e 0x7dc5be400d9202 0x249c13180d7016a 0x258450a825f15ca)) (q (w 0x1d3c39c8707133a 0x3440788071012 0x6c2e18ae10fce 0x2043308901127e) (w 0x210c06688e906e2 0x2c00c88d30972 0x128c1ee8428801b 0x147431b850f0ba2)))))) (q (q (q (q (q (w 0x33c38f846104f6 0x244448580871512 0x12d442181a70aae 0x148430587bd0076) (w 0x20844be867f191a 0x294415182b10fea 0x340a7834f16ca 0x5446983710972)) (q (w 0x640408661098a 0x210c06688e90016 0x512006c8430156 0x188c5cc813f10e6) (w 0x5740a381a88037 0xaf42cc80970282 0x182c5fc86230036 0xf7c64688210a42))) (q (q (w 0x12bc037823b0f6a 0x1a40d08017020e 0x131400a83710cc2 0x3f4092893f0032) (w 0x5e005800d11a6 0x9dc12c837d033d 0x253c3c980e70e72 0x5435080fd127e)) (q (w 0x39c11c401b818e 0x30c4178873119d2 0x15dc2df8d7103fe 0x29aa011c4b901fa) (w 0x8c49d85d10c32 0x14b45fe844d0c46 0x64005801b0a42 0x1a84469800d127e)))) (q (q (q (w 0x20400b88e90cc2 0x6e01d8015095e 0x8e06386a1033d 0xf841f3808f0e61) (w 0xf14073861104ee 0x96448885c300ca 0x8c1b4837d0036 0x3f449f80190102)) (q (w 0x5400b88e911a6 0x33d4006800b0972 0x317a00bc00d024a 0x25f45f2894d18fa) (w 0x1d143a3839512b6 0xe9c07380df01f6 0x198425c82b10476 0x39c59785888037))) (q (q (w 0xd043708a150e1a 0x2534196880f1012 0x2e62012c6610142 0x12642cf8cf30262) (w 0x25c1c68154805b 0x2dd400f8cf2806f 0x2a403583870d26 0x148401b802d0c46)) (q (w 0x24fc00d8821004a 0x33d40d0803d1202 0x12bc03388e9024a 0x1cb4096401f802a) (w 0xb40288a20805b 0x1b645978a20805b 0x306c0168b3117ca 0x34c1b9836d1796))))) (q (q (q (q (w 0xb6040800b0cc2 0x1943f384970569 0x14bc29689110b86 0xb400d8025003e) (w 0xf425c866101a6 0x3400b806711d2 0x155c00c893f1202 0xe40058081002a)) (q (w 0x36064806c8017 0x30a00ac00b07e1 0x5200bc2bf056e 0x1c443848a2107da) (w 0x662bb896116ba 0x6e1a0836b0745 0x1c243d0846d0029 0x6c2bb8ba90032))) (q (q (w 0x26401440158326 0x10ac357868501c2 0x1e3428186b7077e 0x157466684870916) (w 0x1f144ce89530f4a 0x2c00881930f7e 0x5658480148033 0xefc1028af90855)) (q (w 0x1e3433186b714ce 0x1574666846d090e 0x25844a987a516ba 0x543a3874d133a) (w 0x2c20681930aee 0x1adc2c18ae6802b 0x254c4b0899d0f1a 0xdbc1a5401f8016)))) (q (q (q (w 0x3334245801e804b 0x1b843d4801f8aba 0x39c51088750136 0x6c012870d0e22) (w 0x26a014cb090326 0x1b6407385f510ea 0x94388870d0052 0xa60c98b090036)) (q (w 0x1d1c3a687a5003d 0x208400c80150052 0x36c47b808d0022 0x64c48e893f01b2) (w 0x4602a806d11a6 0x24a200ac0171731 0x24744a380110956 0x46036827d0016))) (q (q (w 0x18441984930115 0xf142a0891111ee 0x251c09285970a02 0x15448885bd123a) (w 0x1b400881930aae 0x46036827d0016 0xd641ab8083000d 0x251c48e86950a7a)) (q (w 0x9f400580111252 0xfac059401180da 0xdfc35c40178a4e 0x81c267878b12c2) (w 0x12e42bb810107de 0x149c2458ab08033 0x13c228858e803f 0x1e84365895501d2)))))))) (q (q (q (q (q (q (q (w 0x17ec4e684910f52 0x4744e286c90de2 0x64c1a68399143e 0x112c017402986de) (w 0xb62fd87530cea 0xa400c80c51801 0xbe45f7857715a2 0x64c07e80df01ce)) (q (w 0x6625c8aed0a4e 0x4024800f0029 0x6441088d7033a 0x24fc06c8aed0a42) (w 0x39442d84b9128e 0x3402a88d30022 0x36c649400f8016 0x2c01d89470d2a))) (q (q (w 0x3c49485450342 0x251c26280e510b6 0x2c008800d024a 0x3407e80551a62) (w 0x3e071801111a6 0xa045c180bb09bd 0x4945bb85010aa2 0x3c49d858b001a)) (q (w 0x9f40058947123a 0x2a5c3cf4011801a 0xda456840158f52 0x1c00083bb1042) (w 0x18dc302845b07f2 0x103400a8563090e 0x155c09284fd127e 0x37c07380e510b6)))) (q (q (q (w 0x64c25c80fd098a 0xec4a3893b0c2e 0x62c21a40158016 0x660c9802114f6) (w 0x2aec06185e50029 0x216c4a38617041a 0x24442dc852101ca 0x2fbc57685270032)) (q (w 0x3425c80fd0326 0x24fc49988d30022 0xec007893b01b2 0xb5c49d400d8016) (w 0x344948947001e 0x3601c80e30016 0x72007c00b128d 0x212006c039001a))) (q (q (w 0x2c32181ff1762 0x7dc03a4011801a 0x271200ac00d06de 0x19c433180198c4a) (w 0x25843d285fb068a 0xac43a3874d169e 0x6344a0834f15ea 0x1c403b401d801a)) (q (w 0xac469240298966 0x2c2400c402f801a 0x2fbc17c89cd004a 0x1b7c3a680fd0326) (w 0x18aa00cc6e10f52 0x6740578077109e 0xde6bb800c804b 0x112001c003128d))))) (q (q (q (q (w 0xfe01d800d1a22 0x3402280191ad1 0xfc49e40198076 0xfe005892b11aa) (w 0x3401d80451251 0x3c4e788428083 0x10448e88431212 0x4f44a987be8087)) (q (w 0x2fbc00f8615138a 0x221200fc00b001a 0x1f7c00f8c73079a 0xdc00d83350e1a) (w 0x340ca8acd1282 0x21c2598076803f 0x29043ba80b4808b 0x1d143a3895f12aa))) (q (q (w 0x15dc0ff8207003e 0x167a00fc00d0972 0x2e2023c98108c2 0x15744c387a91a5a) (w 0x1a026c00d0972 0x287c54c86210232 0x3264639404f86d2 0x27f44af87010096)) (q (w 0x12443a287490e42 0x149c0278abf074e 0x185c2e8804d0a46 0x6544a0801f1276) (w 0x53c02288210562 0x210c4808933127e 0x44a00fc03b001a 0x250400a8017005a)))) (q (q (q (w 0x340c6834f0122 0x12cc1c98b5e802f 0x168c3b8402d8076 0xb601682a30b32) (w 0x68c00b893b0c2e 0x5400e8821010e 0x7c42d818d069e 0x210c4998901127e)) (q (w 0x10c47489110076 0x5e00788d31252 0x1c1c0ec8057045d 0x261c3d48c7305d2) (w 0x1c3434685210aba 0x94401b801b06d2 0xac430b8901127e 0x11441081951282))) (q (q (w 0xec00689330972 0x31cc02782ec8037 0x148c29389fd065e 0x17dc2ae8583079a) (w 0x26744b089530f4a 0x1d143a3874d12be 0x20840ca89410036 0x16ec480893f008a)) (q (w 0x24cc2df893b0c2e 0xb200dc03b001a 0x7441080870346 0x216c0c6834f002a) (w 0x16fc49d86170036 0x240449f8843002e 0x10c47489111266 0x3400788d31252)))))) (q (q (q (q (q (w 0x1c423c40158076 0x1e4c09f85f717ee 0x2f2400984870f0e 0xbe429088210ac6) (w 0x2bb400c807f09fa 0x4940c980fd04fa 0x10c26284b9002a 0x240449f88e91222)) (q (w 0x3400788d31252 0x340318c1e8027 0x403c8024802b 0x20840ca80148003) (w 0xf1447488f70002 0x3c42189330b86 0x1ef200ac00d0076 0x2e9439086630976))) (q (q (w 0x1d1c3b087a1067e 0x6341a780210d72 0x24fc474801510b6 0x170c1e288d31202) (w 0x247401d800d1266 0x5600989290082 0x24c0238b9d012d 0x1243fc84ad002f)) (q (w 0x2f22000c1a30002 0x216c00088430326 0x2c0c5ae882101a2 0x1d943d087ff1816) (w 0x1e0c4ce89dd0e9e 0x170c00a85f70f0e 0x23a44698013078a 0x24a44998901127e)))) (q (q (q (w 0x601d800d001e 0x4e0008041004d 0x92414389071751 0xac456682510682) (w 0x2c006894100be 0x4fc08b8176802b 0xa40ce80090062 0x8d2004c00d0722)) (q (w 0x1c040738b5d017e 0x543a3874912c2 0x24410805f0562 0xb8c480893f1276) (w 0xf405588431282 0x2601d800d1266 0x1c144fa87a50215 0x8d407b80fb01ce))) (q (q (w 0xd041248287005e 0x17c1588acd04a2 0x5a00ac00b001a 0x1cea00bc029033a) (w 0x1d243a686db0f4a 0x112400b8821002a 0x174454c8621000e 0x240449f80090c2e)) (q (w 0x2ac421894105c6 0xe4404a8933007a 0x1c9a003c03b001a 0x2e0c5dc852107be) (w 0x1c2df893b0972 0x210c13e803d0722 0x24cc49480010156 0x3c47489110026))))) (q (q (q (q (w 0x210a003c03b001a 0x148c05584351886 0x1e846058ca50aba 0x843c1899d0eca) (w 0x240449f80130bee 0xf144748001007a 0x24a400389330b86 0xca000c03b001a)) (q (w 0x12dc410805f0562 0x16fc0ff84571086 0x1a545bb885b1276 0x3427389330956) (w 0x447488d30076 0x23ca003c00f1222 0x1ec1c4824b0436 0x139c007853d07fa))) (q (q (w 0x2444003800d0002 0x15140248028800f 0x3bc11d8821036e 0x210c07e80e510b6) (w 0x234c48e891108ae 0x40038c61001a 0x15ca003c00f11d2 0x13ac0d98403000a)) (q (w 0x434a853d0482 0xbca004c00d001e 0x199c33885fb0022 0x257c4f189611502) (w 0x240449f87450e8e 0x33d2008c03b1266 0x4457a882112de 0x234c004885b069e)))) (q (q (q (w 0x1c2e183c511d2 0x434a853d1266 0x2601d800d001e 0x1424421802b04f9) (w 0x2600780010012 0x151401a88d90c45 0x2448e88e90366 0x3c34a88d3000e)) (q (w 0x2082008c00d0002 0x3bc07e823b0196 0x447480111086 0x1c004891d081a) (w 0xac006800f11a6 0x1a1a008c00f0002 0x1a54002863911de 0x24ec3a38c190c2e))) (q (q (w 0x29c41e786b90bf2 0x12e4008885b069e 0x1c1e28009123a 0x4007893311d2) (w 0x162000c03b001a 0x256c14e82a701ce 0x64436b89a312be 0x3f425c8d6900be)) (q (w 0xe40004005801a 0x102003c0cd0003 0x89c421891d08c6 0x260038001081a) (w 0xb2c10e82a1013d 0x2084075838510d2 0x7fc2cb82e3000a 0x16fc103893f128e))))))) (q (q (q (w 0x2402a85770972 0x420682271086 0x16003800b001a 0x251c34b80ed0d31) (w 0x2600580010372 0x24a44a383850045 0x42068227000a 0x89c421827d0016)) (q (w 0x160038001081a 0x2c2068227128d 0x3d449d40118002 0x103411380050022) (w 0x1c07840058002 0x244c001803e8023 0x2c008800505c6 0x31c2498ce28007))) (q (q (w 0x39425c885b02a2 0x1041e285c300ca 0x1402a89111252 0x3400080030022) (w 0x4a400740038072 0x121c004400b8002 0x247427f8cf5056a 0x24442e180650016)) (w 0x44001800500aa 0xe01c800d000e 0xe400180ad0001 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h10 h15 h28 h42 h44 h46 h58 h59 h62 h64 h79 h92 h120 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1808,(R u120 Z2791 120)⟩,⟨⟨Z182,(R Z4011 u60 60),Z182,Z182⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z532,(R Z4097 u60 60),Z532,Z532⟩,(R u92 Z1423 92),(R Z2275 u106 106),Z3510⟩,⟨(R u79 Z776 79),(R u79 Z1587 79),Z2551,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3915 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1844 u44 44),Z2849⟩,⟨⟨Z306,(R Z4031 u60 60),Z306,Z306⟩,Z1180,(R u120 Z2047 120),(R u120 Z3310 120)⟩,⟨⟨(R u79 Z557 79),Z4133,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u92 Z1440 92),Z2382,Z3560⟩,⟨(R u79 Z807 79),(R (R Z1628 u28 28) u64 64),Z2613,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z379,Z4051,Z379,Z379⟩,(R u120 Z1221 120),(R u57 Z2080 57),Z3341⟩,⟨⟨(R u79 Z647 79),(R Z4157 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u62 Z1504 62),Z2416,Z3610⟩,⟨Z823,(R u42 Z1723 42),Z2657,Z3787⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u42 (R u10 Z469 10) 42),Z4071,(R u42 (R u10 Z469 10) 42),(R u42 (R u10 Z469 10) 42)⟩,(R u122 (R u92 Z1329 92) 122),(R (R Z2220 u105 105) u123 123),Z3439⟩,⟨(R u79 Z751 79),Z1538,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z906,Z1770,(R u120 Z2690 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,Z1815,(R Z2804 u126 126)⟩,⟨⟨Z186,Z4017,Z186,Z186⟩,(R u21 Z1142 21),Z2016,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u79 Z539 79),Z4104,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u92 Z1428 92),(R u37 Z2291 37),Z3517⟩,⟨Z790,Z1592,(R Z2562 u58 58),Z3716⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3922,(R Z87 u74 74),(R Z87 u74 74)⟩,Z996,Z1866,(R u120 Z2889 120)⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1190,(R u120 Z2051 120),Z3319⟩,⟨⟨(R u10 Z567 10),(R Z4138 u60 60),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1447,Z2388,Z3568⟩,⟨(R u79 Z811 79),(R (R Z1632 u28 28) u64 64),(R Z2619 u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,(R u120 Z1227 120),Z2188,Z3388⟩,⟨(R u79 Z656 79),(R u62 Z1513 62),(R u79 Z2421 79),Z3616⟩,⟨(R u21 (R u1 Z849 1) 21),Z1728,(R u120 Z2674 120),Z3795⟩⟩,⟨⟨⟨Z163,Z3987,Z163,Z163⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨⟨(R u42 (R u10 Z475 10) 42),(R Z4076 u60 60),(R u42 (R u10 Z475 10) 42),(R u42 (R u10 Z475 10) 42)⟩,Z1358,Z2255,Z3449⟩,⟨(R u79 Z761 79),Z1553,Z2472,Z3660⟩,⟨Z923,Z1775,Z2697,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1821,(R Z2827 u56 56)⟩,⟨⟨Z287,Z4021,Z287,Z287⟩,(R u85 Z1156 85),Z2026,Z3296⟩,⟨⟨(R u79 Z545 79),(R Z4111 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u92 Z1432 92),(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨Z795,(R u79 Z1598 79),(R Z2567 u58 58),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),Z1870,(R u120 Z2903 120)⟩,⟨⟨(R Z349 u69 69),Z4041,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,Z2055,Z3323⟩,⟨⟨(R u92 Z599 92),Z4143,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1470,(R Z2404 u15 15),Z3574⟩,⟨Z815,Z1659,(R (R Z2641 u113 113) u123 123),Z3775⟩⟩,⟨⟨⟨Z149,Z3949,Z149,Z149⟩,(R u85 Z1066 85),(R u37 Z1912 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3424⟩,⟨(R u10 Z677 10),(R u62 Z1518 62),(R u79 Z2427 79),Z3620⟩,⟨Z894,Z1750,(R u120 Z2679 120),Z3813⟩⟩,⟨⟨⟨Z174,Z3993,Z174,Z174⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u10 Z480 10),Z4084,(R u10 Z480 10),(R u10 Z480 10)⟩,(R (R Z1366 u28 28) u59 59),Z2259,Z3488⟩,⟨(R u79 Z765 79),Z1560,Z2485,Z3668⟩,⟨Z930,Z1787,(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z984,(R Z1839 u44 44),(R u120 Z2838 120)⟩,⟨⟨Z291,Z4026,Z291,Z291⟩,(R u85 Z1167 85),Z2042,Z3300⟩,⟨⟨(R u79 Z551 79),Z4126,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u92 Z1436 92),(R (R Z2378 u106 106) u126 126),Z3547⟩,⟨(R Z799 u15 15),Z1608,Z2598,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1017 92),(R u101 Z1890 101),(R u120 Z2909 120)⟩,⟨⟨Z373,Z4045,Z373,Z373⟩,(R u120 Z1215 120),(R u57 (R u42 Z2067 42) 57),Z3331⟩,⟨⟨(R Z613 u74 74),Z4149,(R Z613 u74 74),(R Z613 u74 74)⟩,(R (R Z1496 u89 89) u125 125),(R u79 Z2412 79),Z3579⟩,⟨Z819,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3782⟩⟩,⟨⟨⟨Z155,Z3956,Z155,Z155⟩,Z1076,(R u101 Z1936 101),(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨(R u65 Z443 65),Z4066,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2214,Z3433⟩,⟨(R Z719 u74 74),Z1527,Z2444,Z3644⟩,⟨Z899,(R Z1759 u106 106),Z2683,Z3821⟩⟩,⟨⟨⟨Z178,Z4001,Z178,Z178⟩,(R u85 Z1111 85),(R u101 Z1988 101),Z3231⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,(R u92 Z1375 92),Z2269,Z3500⟩,⟨(R u79 Z772 79),(R Z1577 u15 15),Z2511,Z3691⟩,⟨Z942,Z1797,Z2753,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,Z953,Z1811,(R u120 Z2792 120)⟩,⟨⟨Z183,(R Z4012 u60 60),Z183,Z183⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R Z3237 u59 59)⟩,⟨⟨(R Z533 u15 15),(R Z4098 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u92 Z1424 92),Z2276,Z3512⟩,⟨Z777,Z1588,Z2553,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,Z1846,Z2850⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4033,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1182,Z2048,(R Z3313 u126 126)⟩,⟨⟨Z558,Z4134,Z558,Z558⟩,(R u92 Z1441 92),Z2383,Z3563⟩,⟨(R u79 Z808 79),(R (R Z1629 u28 28) u64 64),(R Z2615 u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3937 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z388,Z4052,Z388,Z388⟩,(R u120 Z1223 120),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3351⟩,⟨⟨(R u79 Z648 79),Z4160,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u62 Z1507 62),(R u79 Z2417 79),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,Z2663,Z3789⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u10 Z471 10),Z4072,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1341,(R Z2221 u123 123),Z3443⟩,⟨(R u79 Z753 79),Z1540,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3654⟩,⟨Z908,Z1771,(R u120 Z2691 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z1817,Z2806⟩,⟨⟨Z187,Z4018,Z187,Z187⟩,(R u21 Z1143 21),Z2020,(R Z3261 u125 125)⟩,⟨⟨Z542,Z4105,Z542,Z542⟩,(R u92 Z1429 92),(R Z2299 u46 46),Z3519⟩,⟨Z791,(R u79 Z1595 79),(R Z2563 u58 58),Z3718⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z1005,Z1867,(R u120 Z2892 120)⟩,⟨⟨(R u79 Z343 79),Z4037,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1193,Z2052,Z3320⟩,⟨⟨(R u10 Z576 10),Z4140,(R u10 Z576 10),(R u10 Z576 10)⟩,(R u21 Z1449 21),Z2390,Z3569⟩,⟨(R u79 Z812 79),(R u92 Z1637 92),(R Z2620 u59 59),Z3769⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,(R u120 Z1228 120),(R (R Z2191 u44 44) u59 59),Z3399⟩,⟨(R u79 Z657 79),Z1514,(R u79 Z2424 79),Z3617⟩,⟨(R u85 (R u65 Z862 65) 85),(R u42 Z1729 42),Z2675,Z3799⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u62 Z3167 62)⟩,⟨⟨(R u42 (R u10 Z477 10) 42),Z4078,(R u42 (R u10 Z477 10) 42),(R u42 (R u10 Z477 10) 42)⟩,(R (R Z1363 u28 28) u59 59),Z2256,Z3470⟩,⟨(R u79 Z762 79),Z1554,Z2482,Z3661⟩,⟨Z925,Z1782,Z2700,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,Z1824,(R Z2829 u56 56)⟩,⟨⟨Z288,Z4022,Z288,Z288⟩,(R u85 Z1157 85),Z2029,Z3297⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u92 Z1433 92),Z2359,Z3525⟩,⟨Z796,(R u79 Z1599 79),(R u122 Z2581 122),Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1013 u28 28),(R u37 Z1875 37),(R u120 Z2906 120)⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,(R Z1205 u56 56),(R u120 Z2056 120),Z3325⟩,⟨⟨Z600,(R Z4145 u60 60),Z600,Z600⟩,(R u85 Z1475 85),(R Z2408 u15 15),Z3575⟩,⟨Z816,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨Z150,Z3952,Z150,Z150⟩,(R u85 Z1068 85),(R u101 Z1932 101),(R (R u122 (R Z2998 u106 106) 122) u126 126)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4062 u60 60),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u57 Z1248 57),(R Z2196 u59 59),Z3425⟩,⟨Z701,(R u62 Z1519 62),(R u79 Z2428 79),Z3632⟩,⟨Z896,Z1751,(R u120 Z2680 120),Z3816⟩⟩,⟨⟨⟨Z175,Z3997,Z175,Z175⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R Z1367 u59 59),Z2266,Z3491⟩,⟨(R u79 Z766 79),Z1562,Z2486,Z3670⟩,⟨Z932,Z1788,(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3903,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z985,(R Z1840 u44 44),(R u120 Z2839 120)⟩,⟨⟨Z293,Z4027,Z293,Z293⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R u120 Z3307 120)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,(R u92 Z1437 92),(R Z2379 u126 126),Z3550⟩,⟨(R u79 Z804 79),Z1609,Z2600,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1020 92),(R u101 Z1891 101),(R u120 Z2910 120)⟩,⟨⟨Z374,(R Z4047 u60 60),Z374,Z374⟩,(R u120 Z1217 120),(R u57 (R u42 Z2070 42) 57),Z3333⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4151 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1500,Z2413,Z3589⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),Z2647,Z3783⟩⟩,⟨⟨⟨Z156,(R Z3958 u60 60),Z156,Z156⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4067,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R u10 Z1294 10),(R (R Z2217 u105 105) u123 123),Z3434⟩,⟨(R Z720 u74 74),Z1529,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3645⟩,⟨Z901,(R Z1760 u106 106),(R u120 Z2684 120),Z3823⟩⟩,⟨⟨⟨Z179,Z4002,Z179,Z179⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,(R (R Z1393 u89 89) u123 123),(R Z2270 u106 106),Z3505⟩,⟨(R u79 Z773 79),(R Z1579 u15 15),Z2541,Z3696⟩,⟨Z943,Z1799,(R u62 Z2770 62),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1813,(R u120 Z2795 120)⟩,⟨⟨Z184,Z4015,Z184,Z184⟩,(R u21 Z1133 21),Z2009,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z534 u15 15),Z4101,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u92 Z1426 92),(R u37 Z2287 37),Z3514⟩,⟨Z788,(R u79 Z1589 79),Z2554,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,Z1849,Z2858⟩,⟨⟨(R u79 Z331 79),Z4034,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1187,(R u120 Z2049 120),Z3317⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R u92 Z1442 92),Z2385,Z3564⟩,⟨(R u79 Z809 79),(R Z1630 u64 64),(R Z2616 u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,(R u120 Z1224 120),Z2170,Z3352⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,(R u62 Z1510 62),(R u79 Z2418 79),Z3614⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1726 42),(R (R Z2669 u56 56) u60 60),Z3791⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R u21 Z1083 21),Z1957,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z4073,(R u42 (R u10 Z472 10) 42),(R u42 (R u10 Z472 10) 42)⟩,Z1352,(R (R Z2222 u105 105) u123 123),Z3445⟩,⟨(R u79 Z755 79),Z1543,Z2462,Z3656⟩,⟨Z921,Z1773,(R u120 Z2692 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,Z1818,Z2823⟩,⟨⟨Z191,Z4019,Z191,Z191⟩,(R u21 Z1144 21),Z2022,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u79 Z543 79),Z4107,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u92 Z1430 92),(R u101 Z2304 101),Z3521⟩,⟨Z793,(R u79 Z1596 79),(R Z2565 u58 58),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1008,Z1868,(R u120 Z2893 120)⟩,⟨⟨(R u79 Z344 79),Z4038,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1194,(R u120 Z2053 120),Z3321⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4141,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1458 21),Z2394,Z3570⟩,⟨(R u79 Z813 79),(R u92 Z1643 92),Z2630,Z3773⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z404,Z4058,Z404,Z404⟩,Z1229,(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨(R Z669 u69 69),(R u62 Z1515 62),Z2425,Z3618⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1732 42),Z2677,Z3800⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u42 (R u10 Z478 10) 42),Z4079,(R u42 (R u10 Z478 10) 42),(R u42 (R u10 Z478 10) 42)⟩,(R (R Z1364 u28 28) u59 59),Z2257,Z3471⟩,⟨(R u79 Z763 79),Z1557,Z2483,Z3663⟩,⟨Z926,Z1784,(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z982,Z1825,(R Z2830 u56 56)⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,(R u85 Z1159 85),(R Z2034 u56 56),(R u120 Z3298 120)⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,(R u92 Z1434 92),Z2370,Z3536⟩,⟨Z797,Z1601,(R Z2590 u113 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u120 Z2907 120)⟩,⟨⟨Z370,Z4043,Z370,Z370⟩,(R Z1206 u56 56),(R u120 Z2057 120),Z3327⟩,⟨⟨(R u92 Z601 92),Z4147,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u85 Z1481 85),Z2409,Z3577⟩,⟨Z817,(R u37 (R u1 Z1672 1) 37),(R Z2643 u113 113),Z3778⟩⟩,⟨⟨⟨Z151,Z3953,Z151,Z151⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R u122 Z3090 122)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4064,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u57 Z1251 57),Z2203,Z3427⟩,⟨Z705,(R u62 Z1520 62),Z2429,Z3635⟩,⟨Z897,Z1754,Z2681,Z3817⟩⟩,⟨⟨⟨Z176,Z3998,Z176,Z176⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,(R u92 Z1372 92),Z2267,Z3495⟩,⟨(R u79 Z770 79),Z1566,Z2487,Z3689⟩,⟨Z936,Z1791,(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3909,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z986,(R Z1842 u44 44),(R u120 Z2840 120)⟩,⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),Z2044,(R u120 Z3308 120)⟩,⟨⟨(R u79 Z555 79),(R Z4130 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u92 Z1438 92),(R (R Z2380 u106 106) u126 126),Z3551⟩,⟨(R u79 Z805 79),Z1614,Z2601,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1023 92),(R u101 Z1892 101),(R u120 Z2911 120)⟩,⟨⟨Z377,Z4049,Z377,Z377⟩,(R u120 Z1218 120),(R u57 (R u42 Z2074 42) 57),Z3337⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4153,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1501,Z2414,Z3591⟩,⟨Z821,(R u101 (R u65 Z1698 65) 101),Z2650,Z3784⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R u92 Z3097 92)⟩,⟨⟨(R u10 Z460 10),Z4069,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u10 Z1305 10),(R Z2218 u105 105),Z3436⟩,⟨Z721,Z1532,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3651⟩,⟨Z903,(R Z1763 u106 106),(R u120 Z2685 120),Z3824⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,Z1128,(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R u92 Z1421 92),(R Z2272 u106 106),Z3508⟩,⟨(R u79 Z774 79),(R u79 Z1582 79),Z2547,Z3707⟩,⟨Z944,Z1800,(R u62 Z2771 62),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,Z1814,Z2798⟩,⟨⟨Z185,Z4016,Z185,Z185⟩,(R u21 Z1140 21),Z2011,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z538 u15 15),Z4102,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u92 Z1427 92),(R u37 Z2290 37),Z3515⟩,⟨Z789,(R u79 Z1591 79),Z2560,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,Z1865,(R u120 Z2887 120)⟩,⟨⟨(R u79 Z334 79),Z4035,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1188,Z2050,Z3318⟩,⟨⟨(R u10 Z566 10),Z4136,(R u10 Z566 10),(R u10 Z566 10)⟩,(R u92 Z1445 92),Z2387,Z3566⟩,⟨(R u79 Z810 79),(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,(R u120 Z1226 120),Z2185,Z3385⟩,⟨⟨Z654,(R Z4166 u60 60),Z654,Z654⟩,Z1511,Z2420,Z3615⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1727 42),(R (R Z2672 u56 56) u60 60),Z3792⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,(R u21 Z1085 21),Z1958,(R u57 Z3117 57)⟩,⟨⟨(R u42 (R u10 Z474 10) 42),Z4074,(R u42 (R u10 Z474 10) 42),(R u42 (R u10 Z474 10) 42)⟩,Z1353,Z2254,Z3447⟩,⟨(R u79 Z756 79),(R Z1548 u126 126),Z2464,Z3658⟩,⟨Z922,Z1774,Z2693,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z1819,Z2824⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,Z1154,Z2024,(R u120 Z3295 120)⟩,⟨⟨(R u79 Z544 79),Z4109,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u92 Z1431 92),(R u101 Z2311 101),Z3522⟩,⟨Z794,Z1597,(R Z2566 u58 58),Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),Z1869,(R u120 Z2902 120)⟩,⟨⟨(R u79 Z346 79),Z4040,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1196,(R u120 Z2054 120),Z3322⟩,⟨⟨(R u92 Z597 92),Z4142,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u21 Z1462 21),Z2399,Z3572⟩,⟨Z814,Z1656,Z2639,Z3774⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3415⟩,⟨Z671,(R u62 Z1516 62),(R u79 Z2426 79),Z3619⟩,⟨Z883,Z1735,(R u120 Z2678 120),Z3810⟩⟩,⟨⟨⟨Z173,Z3991,Z173,Z173⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u42 (R u10 Z479 10) 42),Z4083,(R u42 (R u10 Z479 10) 42),(R u42 (R u10 Z479 10) 42)⟩,(R (R Z1365 u28 28) u59 59),Z2258,Z3473⟩,⟨(R u79 Z764 79),Z1558,Z2484,Z3665⟩,⟨Z928,Z1785,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3901,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z983,Z1831,(R u120 Z2837 120)⟩,⟨⟨Z290,Z4025,Z290,Z290⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u120 Z3299 120)⟩,⟨⟨(R u79 Z550 79),Z4125,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u92 Z1435 92),(R (R Z2376 u106 106) u126 126),Z3545⟩,⟨(R Z798 u15 15),Z1606,Z2594,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1015 u28 28),(R u101 Z1889 101),(R u120 Z2908 120)⟩,⟨⟨Z372,Z4044,Z372,Z372⟩,Z1214,Z2059,Z3328⟩,⟨⟨(R u92 Z611 92),Z4148,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u85 Z1487 85),Z2411,Z3578⟩,⟨Z818,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨Z153,Z3954,Z153,Z153⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2205,Z3432⟩,⟨(R Z718 u74 74),Z1521,Z2435,Z3639⟩,⟨Z898,Z1757,Z2682,Z3820⟩⟩,⟨⟨⟨Z177,Z3999,Z177,Z177⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z3211⟩,⟨⟨Z516,Z4088,Z516,Z516⟩,(R u92 Z1373 92),Z2268,Z3496⟩,⟨(R u79 Z771 79),Z1571,(R u57 Z2490 57),Z3690⟩,⟨Z941,Z1796,(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,Z988,(R Z1843 u44 44),(R u120 Z2841 120)⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,(R u85 Z1171 85),(R u120 Z2045 120),Z3309⟩,⟨⟨(R u79 Z556 79),Z4132,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u92 Z1439 92),(R (R Z2381 u106 106) u126 126),Z3557⟩,⟨(R u79 Z806 79),(R Z1627 u28 28),Z2604,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1032 92),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z378,Z4050,Z378,Z378⟩,Z1220,(R u57 Z2076 57),Z3339⟩,⟨⟨(R u79 Z645 79),(R Z4156 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1503,(R u79 Z2415 79),Z3598⟩,⟨Z822,Z1712,Z2651,Z3786⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u92 Z3098 92)⟩,⟨⟨(R u42 (R u10 Z463 10) 42),Z4070,(R u42 (R u10 Z463 10) 42),(R u42 (R u10 Z463 10) 42)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u105 105) u123 123),Z3437⟩,⟨(R Z723 u74 74),Z1537,(R (R Z2459 u46 46) u64 64),Z3652⟩,⟨Z904,Z1765,(R u120 Z2686 120),Z3825⟩⟩,⟨⟨⟨Z181,Z4004,Z181,Z181⟩,Z1129,(R u101 Z1997 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R u92 Z1422 92),(R Z2273 u106 106),Z3509⟩,⟨(R u79 Z775 79),Z1583,Z2548,Z3708⟩,⟨Z945,Z1801,(R Z2776 u56 56),Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

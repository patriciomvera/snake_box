import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2715335 : Store4 := (node (node (node (node (node (lf 548869) (lf 135801968320663) (lf 1810649) (lf 10470015004)) (node (lf 434195) (lf 1728707) (lf 131407143362735) (lf 15772074038)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 8523817025) (lf 15436071014)) (node (lf 7315234853) (lf 118761551708356) (lf 3293521) (lf 7315234853))) (node (node (lf 11074117765) (lf 35738222026781) (lf 129757741858980) (lf 11274616867)) (node (lf 5838921751) (lf 125907840311429) (lf 2023635) (lf 13422362691)) (node (lf 125906229436549) (lf 14027432133) (lf 3473689) (lf 125906229436549)) (node (lf 12819243183) (lf 119311441764553) (lf 3539301) (lf 12819243183))) (node (node (lf 13356032135) (lf 139100905971869) (lf 57731273498665) (lf 105564391079976)) (node (lf 50029859676187) (lf 113812943986823) (lf 2039929) (lf 1032259)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 3326251) (lf 127005875314855)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3506553) (lf 11879702673))) (node (node (lf 900799099506311300) (lf 105015642808479) (lf 68726792429645) (lf 116560312827956)) (node (lf 10671546511) (lf 12101532530700077023240) (lf 2072701) (lf 138552693194836)) (node (lf 96768366002340) (lf 6107603027) (lf 3227973) (lf 96768366002340)) (node (lf 12282388627) (lf 139103053717661) (lf 9664708624) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 1107986125593821334) (lf 6913040483) (lf 100066161770526)) (node (lf 696349) (lf 55531042054213) (lf 15973843152) (lf 12885450816)) (node (lf 55528894341157) (lf 1925325) (lf 3195139) (lf 16913358972)) (node (lf 15906250925) (lf 1540282755446358086) (lf 3359063) (lf 15906250925))) (node (node (lf 2617319431) (lf 106115557187765) (lf 13208364209916567371846) (lf 548899)) (node (lf 100615985488019) (lf 8412670172895966150788) (lf 2056371) (lf 14362001475)) (node (lf 1026919682631049348) (lf 13758931085) (lf 3522847) (lf 1026919682631049348)) (node (lf 16040452263) (lf 136903762043081) (lf 3539303) (lf 16040452263))) (node (node (lf 22541129293829) (lf 1564735) (lf 66527500738633) (lf 116559507521576)) (node (lf 837756402579759250) (lf 127008023109831) (lf 16712122584) (lf 125357748158536)) (node (lf 819750800968704134) (lf 14027448521) (lf 3359031) (lf 819750800968704134)) (node (lf 12953460905) (lf 68725718556749) (lf 3416479) (lf 12953460905))) (node (node (lf 17043571204103) (lf 1441187619047702576) (lf 15906676909) (lf 15772057652)) (node (lf 12953313425) (lf 114912455614601) (lf 139104127525053) (lf 15772336214)) (node (lf 96768365985928) (lf 6107586579) (lf 3342663) (lf 96768365985928)) (node (lf 103366241173668) (lf 52232909938719) (lf 98966515908636) (lf 103366241173668)))) (node (node (node (lf 106662426886276) (lf 4228358203) (lf 13134568226422340206660) (lf 109961766567966)) (node (lf 3557007365) (lf 117111747322053) (lf 15973613744) (lf 117660629778496)) (node (lf 99517413531813) (lf 1794243) (lf 3326211) (lf 16644030584)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3539287) (lf 15906349229))) (node (node (lf 4765048839) (lf 139100906021021) (lf 1108016365720846534) (lf 15301640227)) (node (lf 118208171532423) (lf 47833655336967) (lf 1126035161941164210) (lf 15435874371)) (node (lf 56628540153895) (lf 7449731143) (lf 3375401) (lf 56628540153895)) (node (lf 1450033) (lf 16711885001) (lf 3244399) (lf 1450033))) (node (node (lf 4899086345) (lf 69823350956079) (lf 893035) (lf 15771959336)) (node (lf 12684861595) (lf 8486430125394151096454) (lf 8389615707) (lf 138551887888456)) (node (lf 22542605918217) (lf 14027432137) (lf 3522871) (lf 22542605918217)) (node (lf 1466419) (lf 139103053766869) (lf 9664225296) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 106115624304816) (lf 139104127590573) (lf 105565330604086)) (node (lf 1581213) (lf 972891882211819716) (lf 1139548160517701820) (lf 126459138850916)) (node (lf 1925293) (lf 14698602707) (lf 3490121) (lf 1925293)) (node (lf 12617949348) (lf 14967070879) (lf 109961632350236) (lf 12617949348)))) (node (node (node (lf 303109) (lf 12685107355) (lf 13134568226422339960868) (lf 126454441230366)) (node (lf 3691241495) (lf 117111478853765) (lf 679987) (lf 15772155968)) (node (lf 125906229469349) (lf 5436448837) (lf 3383707) (lf 125906229469349)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 3375461) (lf 7449485359))) (node (node (lf 13355786375) (lf 139101174472877) (lf 1108016365720617126) (lf 16912449571)) (node (lf 963857191810515078) (lf 98531217785703672605851654) (lf 16577781975) (lf 16643981379)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 3522857) (lf 88859811084653856798556166)) (node (lf 11215908654132681342992) (lf 14967087323) (lf 3252619) (lf 11215908654132681342992))) (node (node (lf 110510650499205) (lf 69823216672799) (lf 1958123) (lf 100067638165556)) (node (lf 10551960982613777367054) (lf 40136939708425) (lf 16980599003) (lf 126458065109076)) (node (lf 10920940892388331913224) (lf 14027399313) (lf 3506497) (lf 10920940892388331913224)) (node (lf 12282405043) (lf 14832803997) (lf 117657408552976) (lf 12282405043))) (node (node (lf 14161207443) (lf 680003) (lf 13503584176538449985582) (lf 116560447045686)) (node (lf 319523) (lf 972891882211819656) (lf 8523604031) (lf 15301853284)) (node (lf 128655344124076) (lf 121510599237843) (lf 3244363) (lf 128655344124076)) (node (lf 1396146124410372118) (lf 1004422578034032798) (lf 126454307012636) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440767492) (lf 855784546461073558) (lf 1810641) (lf 10603487262)) (node (lf 696339) (lf 1859779) (lf 1076488969238724782) (lf 136351656640566)) (node (lf 55528357437477) (lf 1695949) (lf 8389599297) (lf 16643981419)) (node (lf 7315365933) (lf 120960574963908) (lf 3375445) (lf 7315365933))) (node (node (lf 13221601413) (lf 68723570860085) (lf 125909249589412) (lf 12080021539)) (node (lf 47832446984211) (lf 125908377182341) (lf 2023603) (lf 13423370312)) (node (lf 810742502202318980) (lf 15906513101) (lf 3490073) (lf 810742502202318980)) (node (lf 16040468655) (lf 136903762043093) (lf 3359079) (lf 16040468655))) (node (node (lf 1122313) (lf 139100905906333) (lf 66527500755017) (lf 11274838056)) (node (lf 120407194837147) (lf 127008023060679) (lf 25233924200) (lf 1597566)) (node (lf 127004935774343) (lf 1712209) (lf 3178801) (lf 127004935774343)) (node (lf 106114751766697) (lf 1810525) (lf 3539321) (lf 106114751766697))) (node (node (lf 42333143965709) (lf 864796144299262110) (lf 13429788191944845393964) (lf 117659824472116)) (node (lf 8191210140077751713934) (lf 12101532530700077006856) (lf 8389501021) (lf 14228111444)) (node (lf 792726454291169416) (lf 5704933395) (lf 3293509) (lf 792726454291169416)) (node (lf 837769598330101906) (lf 139103053652125) (lf 86871887822876) (lf 837769598330101906)))) (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 15504023779) (lf 105563719991326)) (node (lf 434181) (lf 55530236715013) (lf 15973843120) (lf 13087801408)) (node (lf 55528894275589) (lf 1695939) (lf 3227907) (lf 1032299)) (node (lf 12684992677) (lf 1540282755446358038) (lf 3408215) (lf 12684992677))) (node (node (lf 4764803079) (lf 139101174472891) (lf 13208364209916567371814) (lf 13422362659)) (node (lf 118208171532435) (lf 1630279) (lf 1859795) (lf 14362894422)) (node (lf 1368103) (lf 15906611405) (lf 3178789) (lf 1368103)) (node (lf 12819226767) (lf 14564368585) (lf 3178861) (lf 12819226767))) (node (node (lf 2751537157) (lf 69823350956091) (lf 66527500738601) (lf 117659019165736)) (node (lf 981886983952629915) (lf 118211393151111) (lf 16712122584) (lf 126457259802696)) (node (lf 1035923583082487942) (lf 14027448521) (lf 3408183) (lf 1035923583082487942)) (node (lf 11879653521) (lf 68725718491165) (lf 3383707) (lf 11879653521))) (node (node (lf 113811198713999) (lf 12953575613) (lf 16980484301) (lf 136351522422836)) (node (lf 1302673) (lf 119310502125705) (lf 139105000063196) (lf 136353804124246)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 3375433) (lf 10994736881380318609442)) (node (lf 12617949362) (lf 69825364418639) (lf 100066027552796) (lf 12617949362)))) (node (node (node (lf 1089541) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 116558836432926)) (node (lf 1237015) (lf 125907840344261) (lf 15839396016) (lf 125357211287616)) (node (lf 95119098552453) (lf 1925339) (lf 3350935) (lf 16912466044)) (node (lf 1433647) (lf 122609976533143) (lf 3391835) (lf 1433647))) (node (node (lf 79187223900077411688054791) (lf 106115557138605) (lf 1108016365720846502) (lf 15435874339)) (node (lf 118209782210711) (lf 56629748359175) (lf 16712130791) (lf 15436636262)) (node (lf 56627600613383) (lf 7449862223) (lf 3408169) (lf 56627600613383)) (node (lf 35737416622121) (lf 1794139) (lf 3482023) (lf 35737416622121))) (node (node (lf 40134926016521) (lf 69823350956063) (lf 909419) (lf 136350717116456)) (node (lf 990895282651873420) (lf 8486466154191170060422) (lf 8389615675) (lf 13422805064)) (node (lf 10920940892388331929636) (lf 114912724066449) (lf 3391803) (lf 10920940892388331929636)) (node (lf 3691421747) (lf 139103053766813) (lf 13087408144) (lf 3691421747))) (node (node (lf 188435) (lf 1597507) (lf 9298226494919463764140) (lf 12214362166)) (node (lf 1581201) (lf 7969930299079227113608) (lf 139104060407996) (lf 15772450916)) (node (lf 1532079) (lf 14430134419) (lf 3539273) (lf 1532079)) (node (lf 1499191) (lf 14967038159) (lf 116558702215196) (lf 1499191)))) (node (node (node (lf 565253) (lf 16845873339) (lf 125909316706469) (lf 136350046027806)) (node (lf 5838725143) (lf 125907571875973) (lf 1666398938913718322) (lf 136352327729216)) (node (lf 125905424130181) (lf 7315497029) (lf 3490055) (lf 125905424130181)) (node (lf 7449468967) (lf 9076770979996205891734) (lf 3391845) (lf 7449468967))) (node (node (lf 11208351879) (lf 139101174472861) (lf 9076870067985174806694) (lf 1032227)) (node (lf 188425) (lf 98531217821735768159698950) (lf 16577781943) (lf 16644595832)) (node (lf 100617059377319) (lf 16040714439) (lf 3162411) (lf 100617059377319)) (node (lf 106114751783081) (lf 14832853203) (lf 3375481) (lf 106114751783081))) (node (node (lf 110512261111941) (lf 106115691405495) (lf 1925347) (lf 105565196386356)) (node (lf 10671579287) (lf 12101532530700077023300) (lf 16980598971) (lf 14227955796)) (node (lf 97318121824421) (lf 1712273) (lf 3522881) (lf 97318121824421)) (node (lf 12550840499) (lf 16980353229) (lf 15771762704) (lf 12550840499))) (node (node (lf 14161240211) (lf 811075) (lf 16040911055) (lf 117659958689846)) (node (lf 417827) (lf 972891882211803272) (lf 69826438225983) (lf 15772467302)) (node (lf 3288703013) (lf 121510330785989) (lf 3293515) (lf 3288703013)) (node (lf 1396149973036613654) (lf 1827037) (lf 10469859356) (lf 1396149973036613654))))) (node (node (node (node (lf 1106053) (lf 1107989974220161190) (lf 122060556402896) (lf 92369580261406)) (node (lf 237573) (lf 1613893) (lf 16040960209) (lf 138550679928886)) (node (lf 55528894308389) (lf 1679555) (lf 3162371) (lf 16644923512)) (node (lf 11879686309) (lf 120960776315076) (lf 3391829) (lf 11879686309))) (node (node (lf 13221798021) (lf 35738221912093) (lf 129757741613220) (lf 12214255651)) (node (lf 47832447049751) (lf 7822338331541218279556) (lf 2056419) (lf 14227767363)) (node (lf 1026915284316102788) (lf 14832738501) (lf 3522841) (lf 1026915284316102788)) (node (lf 12819226791) (lf 14564384969) (lf 3457383) (lf 12819226791))) (node (node (lf 2751537159) (lf 7084401006900703232156) (lf 66527500754985) (lf 13087604776)) (node (lf 120407194820755) (lf 118210990497927) (lf 16712122584) (lf 116561655005256)) (node (lf 127005875364007) (lf 44535388905489) (lf 3391797) (lf 127005875364007)) (node (lf 11879686313) (lf 68725718605909) (lf 3187075) (lf 11879686313))) (node (node (lf 918828892453707908) (lf 860289795624386718) (lf 16980484325) (lf 125356405981236)) (node (lf 12953313437) (lf 114912455614661) (lf 139105067180253) (lf 125358687682646)) (node (lf 92919873962120) (lf 6107619411) (lf 3342661) (lf 92919873962120)) (node (lf 1482805) (lf 1826911) (lf 10469269532) (lf 1482805)))) (node (node (node (lf 1597575) (lf 9076653868811560468630) (lf 1053968771944571074) (lf 10603749406)) (node (lf 696325) (lf 55531042086981) (lf 130857723101360) (lf 109964048269376)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 3252619) (lf 1925246)) (node (lf 11611185293) (lf 1540278906820018198) (lf 3473751) (lf 11611185293))) (node (node (lf 2617434119) (lf 103916399665309) (lf 13208337187768711561254) (lf 14227767331)) (node (lf 118209782145171) (lf 47834058006599) (lf 1859763) (lf 15301640259)) (node (lf 30239724216359) (lf 5436465223) (lf 3309861) (lf 30239724216359)) (node (lf 16040583343) (lf 16711885013) (lf 3342701) (lf 16040583343))) (node (node (lf 4899020805) (lf 35738356211743) (lf 57731139051561) (lf 125355600674856)) (node (lf 981886983818403986) (lf 127008023044231) (lf 2040024) (lf 15772221512)) (node (lf 1384489) (lf 1712335) (lf 3473719) (lf 1384489)) (node (lf 12953460881) (lf 14832853205) (lf 92368640737296) (lf 12953460881))) (node (node (lf 113811198828687) (lf 12953575601) (lf 16980484269) (lf 138550545711156)) (node (lf 1581215) (lf 119311039013061) (lf 139105000063164) (lf 138552827412566)) (node (lf 1433773) (lf 14698586323) (lf 3408201) (lf 1433773)) (node (lf 12148162724) (lf 69825364418591) (lf 105563585773596) (lf 12148162724)))) (node (node (node (lf 73733) (lf 12819341499) (lf 13134550210374361710628) (lf 117658348077086)) (node (lf 3691175955) (lf 112713432342661) (lf 811091) (lf 126456722931776)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 3416479) (lf 125905692598437)) (node (lf 3288719399) (lf 9076798002144061571270) (lf 3318163) (lf 3288719399))) (node (node (lf 10134560903) (lf 106115557138589) (lf 1071983720075411622) (lf 1925155)) (node (lf 118209782145159) (lf 56630687948871) (lf 16712130775) (lf 876611)) (node (lf 56628540203047) (lf 14027448519) (lf 3457321) (lf 56628540203047)) (node (lf 35737416605737) (lf 6376104027) (lf 3391859) (lf 35737416605737))) (node (node (lf 4899282953) (lf 69823216705591) (lf 876643) (lf 138549740404776)) (node (lf 1302559) (lf 8486466157489704943750) (lf 8523833403) (lf 117661971955796)) (node (lf 10920940888539839889416) (lf 1712333) (lf 3375425) (lf 10920940888539839889416)) (node (lf 3959873587) (lf 14832804045) (lf 109960827043856) (lf 3959873587))) (node (node (lf 10403111059) (lf 565315) (lf 1957999) (lf 13087719478)) (node (lf 105563720745104) (lf 936859236700815496) (lf 8523735135) (lf 136354743648356)) (node (lf 1925295) (lf 1744981) (lf 3162443) (lf 1925295)) (node (lf 1396149973036711974) (lf 14967038111) (lf 117658213859356) (lf 1396149973036711974)))) (node (node (node (lf 11074084997) (lf 16845889723) (lf 130307497435301) (lf 138549069316126)) (node (lf 3691175943) (lf 125908377247941) (lf 2056439) (lf 138551351017536)) (node (lf 99517413499013) (lf 7315628109) (lf 3375385) (lf 99517413499013)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 3457381) (lf 7449600047))) (node (node (lf 11208417415) (lf 103915996946589) (lf 66527500755045) (lf 98967321215016)) (node (lf 18790662152) (lf 118211393167559) (lf 16577650871) (lf 16912449603)) (node (lf 127005338443943) (lf 16040845519) (lf 3244331) (lf 127005338443943)) (node (lf 11879702697) (lf 16846135515) (lf 3408249) (lf 11879702697))) (node (node (lf 110512261177481) (lf 106115691372719) (lf 2056427) (lf 12080144436)) (node (lf 10671579279) (lf 12101424440460528091144) (lf 16846119099) (lf 15772319828)) (node (lf 92919941079177) (lf 1728595) (lf 3547567) (lf 92919941079177)) (node (lf 12148170899) (lf 16980353181) (lf 136349106503696) (lf 12148170899))) (node (node (lf 945853788618670227) (lf 1614019) (lf 16040911023) (lf 125356540198966)) (node (lf 811043) (lf 630851) (lf 8523849849) (lf 136354877866086)) (node (lf 4094042157) (lf 990910679573217476) (lf 3342667) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 14967054545) (lf 136349911810076) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204357) (lf 1107989974220161174) (lf 1859683) (lf 98966650126366)) (node (lf 434205) (lf 55530505183301) (lf 15906513073) (lf 12214845494)) (node (lf 55528088969221) (lf 1794253) (lf 3187075) (lf 16912449643)) (node (lf 12685025453) (lf 1761367) (lf 3473749) (lf 12685025453))) (node (node (lf 1105927) (lf 68723570810925) (lf 1892455) (lf 12885426211)) (node (lf 47832446984199) (lf 8412634141899923931268) (lf 2056403) (lf 14228676692)) (node (lf 1026919682362613892) (lf 15906480325) (lf 3359007) (lf 1026919682362613892)) (node (lf 11745419407) (lf 16711885015) (lf 3506535) (lf 11745419407))) (node (node (lf 4899020807) (lf 9298010295745849426076) (lf 57731273269289) (lf 109962437656616)) (node (lf 120409073901723) (lf 127007083520135) (lf 2040054) (lf 117661166649416)) (node (lf 127005875298439) (lf 1513254010252525584) (lf 3522869) (lf 127005875298439)) (node (lf 12953460909) (lf 68725718605853) (lf 3219847) (lf 12953460909))) (node (node (lf 1171471) (lf 1581121) (lf 15906676941) (lf 126455917625396)) (node (lf 1302685) (lf 110514274869385) (lf 139105067049149) (lf 126458199326806)) (node (lf 96768366002312) (lf 5839151123) (lf 3227975) (lf 96768366002312)) (node (lf 1387141674136125476) (lf 69825364451415) (lf 92369446043676) (lf 1387141674136125476)))) (node (node (node (lf 1597587) (lf 1531963) (lf 1876069) (lf 13087522846)) (node (lf 696373) (lf 97926090784102505085681668) (lf 130857723101360) (lf 116561118134336)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 3293443) (lf 138555109113976)) (node (lf 15906218149) (lf 1540282755446259734) (lf 3490135) (lf 15906218149))) (node (node (lf 4764917767) (lf 139100906021045) (lf 131407143297191) (lf 14362001443)) (node (lf 100615985488007) (lf 56630687899719) (lf 1728691) (lf 15302418532)) (node (lf 30239321546759) (lf 6375989319) (lf 3309863) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 136903762026697) (lf 3211631) (lf 8781505959783715618958))) (node (node (lf 2751602697) (lf 69823350956087) (lf 66527500509225) (lf 126455112319016)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 8523849851) (lf 136352864600136)) (node (lf 26940786663461) (lf 14027432137) (lf 3506487) (lf 26940786663461)) (node (lf 7084346957107568115856) (lf 16980353243) (lf 100065222246416) (lf 7084346957107568115856))) (node (node (lf 11879456905) (lf 12953559217) (lf 15906480301) (lf 12080627764)) (node (lf 1286289) (lf 114912455598217) (lf 139104999932092) (lf 14362329174)) (node (lf 1532077) (lf 14295916691) (lf 3457353) (lf 1532077)) (node (lf 103366241173668) (lf 14967070935) (lf 10469531676) (lf 103366241173668)))) (node (node (node (lf 4630585349) (lf 12685107379) (lf 13134568224772871192612) (lf 125354929586206)) (node (lf 5838659603) (lf 125908377215173) (lf 811059) (lf 12885778496)) (node (lf 99517145063557) (lf 1679437) (lf 3547567) (lf 99517145063557)) (node (lf 4228259887) (lf 8191327264458147414166) (lf 3514795) (lf 4228259887))) (node (node (lf 11208302727) (lf 139101174472885) (lf 1108012517094375590) (lf 16643981347)) (node (lf 819742003734659206) (lf 56630687883271) (lf 16712130743) (lf 1925187)) (node (lf 56628540137479) (lf 14966989007) (lf 3506473) (lf 56628540137479)) (node (lf 35737416572945) (lf 104576584825608357357961242) (lf 3539315) (lf 35737416572945))) (node (node (lf 110512261111943) (lf 69823216672815) (lf 1941739) (lf 11275321384)) (node (lf 10551960982613777399830) (lf 1646665) (lf 8255135803) (lf 125358553464916)) (node (lf 10920940892388331929608) (lf 1712329) (lf 3408193) (lf 10920940892388331929608)) (node (lf 3691405331) (lf 16980353237) (lf 116557896908816) (lf 3691405331))) (node (node (lf 12013723795) (lf 581699) (lf 69826438291535) (lf 109963377180726)) (node (lf 303139) (lf 972888033719779464) (lf 8523735103) (lf 138553766936676)) (node (lf 1925307) (lf 1531274456545771588) (lf 3195211) (lf 1925307)) (node (lf 1396149973036711958) (lf 14966972575) (lf 125354795368476) (lf 1396149973036711958)))) (node (node (node (lf 13221568645) (lf 1548349) (lf 129757741859012) (lf 10604232734)) (node (lf 5838659591) (lf 117111747289221) (lf 2023651) (lf 12885934144)) (node (lf 125906229502117) (lf 100344827939109294114897932) (lf 3408153) (lf 125906229502117)) (node (lf 11879702695) (lf 14564384981) (lf 3506533) (lf 11879702695))) (node (node (lf 13355901063) (lf 139100905971885) (lf 57731273498697) (lf 100066832859176)) (node (lf 32437673631771) (lf 127007486189767) (lf 1117028512710705334) (lf 16913031292)) (node (lf 100616656707719) (lf 14966972559) (lf 3309867) (lf 100616656707719)) (node (lf 12953460911) (lf 14698569883) (lf 3473785) (lf 12953460911))) (node (node (lf 756683911430455428) (lf 105015911309471) (lf 1941613) (lf 109963242962996)) (node (lf 12819095707) (lf 12101532526851584983048) (lf 1135045110511911098) (lf 136353669906516)) (node (lf 97318121808009) (lf 5839167571) (lf 3178821) (lf 97318121808009)) (node (lf 12550856883) (lf 139103053717709) (lf 138548129792016) (lf 12550856883))) (node (node (lf 237587) (lf 1630403) (lf 16040714415) (lf 126456051843126)) (node (lf 1351717) (lf 647235) (lf 8523849793) (lf 138553901154406)) (node (lf 7315267629) (lf 120960776315090) (lf 3391821) (lf 7315267629)) (node (lf 105015642742935) (lf 1827033) (lf 138548935098396) (lf 105015642742935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82a38ac2af0711 0x81a101c2030946 0xd7c1c5420b83b2 0x1c662e4859a8e2f) (w 0x147428c8589071d 0x172c2c4471b817a 0x152238fc56b0e3b 0x1c8e28e87218b96)) (q (w 0x1472392c36d06fd 0x14405e838b0e3a 0x1ca624c838a8e4f 0x1cae27584a706fd) (w 0x1cb605281d303ed 0xe5e1cb84a10739 0xe021cec3f3057a 0x1194332472f8532))) (q (q (w 0x119436b47318cda 0x127427547338dc2 0x1a74076861c8e6b 0x16242e585828e6f) (w 0x186c076869a8e73 0x1cf61ab84048e77 0x1cfe2d285b30b19 0x81a3a0c5c90b09)) (q (w 0xb0c1cd4743897a 0x1d1e148837c8e8b 0x44408c86f302f1 0x1d2e16283968e93) (w 0x7aa2aac7210aa9 0x70c0bc474d8946 0x1d3e2a481f48387 0x132a3a8c4b50ddd)))) (q (q (q (w 0x11942794753896e 0x14fc2ca857a8eab 0x13222bdc16b0602 0x7740f54757896a) (w 0x1d6e0e482708eb3 0x15023aec23709dd 0xdfa2a0c16b0a26 0x125c20a475f86d6)) (q (w 0x1d8e12084ee8ec3 0xbe23b2c4db02f1 0x15123b3c2f70642 0x1aec00845458b92) (w 0x1da623584f28d77 0x16cc2c343e387c6 0x9040f5476b8b3a 0x1dbe09d82028edb))) (q (q (w 0x168a3b8c45f09e5 0x13641e047738b96 0x1dde1ed84048eeb 0x59a29fc53f02d5) (w 0xf743b147798286 0x1df619d84828ef7 0x124a3bfc3270911 0x423c0c46d038a)) (q (w 0x12f4104460f8c1e 0x1db60ec876c8f07 0x7d23c2c1c902cd 0xa5c2114787849e) (w 0x1e2e26e84b08f13 0x12421d7c3af0995 0x16e4285478d833e 0x1e46001853d0f1f))))) (q (q (q (q (w 0x1e4e117823f02f1 0xc04001878f0af1 0x1e560e981e68f1f 0x131a3cbc1d903d9) (w 0x74c0fa47998966 0x8c4121817883eb 0x144628985108463 0x1042289c1dd00f9)) (q (w 0x16142cd8377092a 0x62c0bc45158a2a 0x82c0f681eb04be 0xa1420f458583b2) (w 0x165c2c7459b86ee 0x5e23cec54f0f37 0x1364258479f83be 0x1a4c144868c8f43))) (q (q (w 0x1e96233841e8f47 0x1e9e24881890911 0xe3a1d1c3a30989 0x1e9c23947a98f3a) (w 0x1e740fc47a78912 0x15c62cb85708f57 0x145c29245378a6e 0x1eb614483768a4b)) (q (w 0xa3d7c0890bd1 0x1d3a285c50d0a16 0x13c2f0450d8a32 0x6940cf82708a33) (w 0x1ec61a184888e9f 0x122c248832308e5 0x1ece22682de8647 0x1eca3c5c3710f15)))) (q (q (q (w 0xa2433247b380aa 0x1e7c10347b58cbe 0x7640f4479f828a 0x14e628b85388f6f) (w 0x5e22a8c5170aa1 0x145c2a347b9827a 0x151e3c8816a8a2f 0x5aa3c8c11f0f6d)) (q (w 0x15416f453d8a7a 0x15e62bc83008f77 0x5e23dec22902f1 0x1a642f6823d045a) (w 0x8f606183c0845b 0x15b23dfc4650841 0x2242f847c18e32 0x1f160c581ea8f87))) (q (q (w 0x1eba2b7c5b30add 0x1442e647af811e 0x11c421047c780aa 0x1f2e04c81fa8f93) (w 0xa3e6c7230179 0x1f2a282c5070a0a 0x16cc29a450784b2 0xe323e7c5210a6b)) (q (w 0x26c30447ab8f56 0x1f4e15184228fa3 0x15243eac5cb0a61 0x1f5e1b583988a93) (w 0x7f43ecc79d0719 0x1ef611987bc83fb 0x16623edc36b0701 0x125c20947dd8b96)))))) (q (q (q (q (q (w 0x96405281fc8fbf 0x1f8e02a81568fc3 0x1f9615783ed071d 0x1f9e1c684950851) (w 0x1d5a3f4c0890bd5 0xeb426447eb874e 0x1c00280b88fdb 0x1fbe1f983948173)) (q (w 0x1f6a3f8c1d903d5 0xfbc1ca47f3873e 0xdcc1cd47f586e2 0x1aea3fbc4bd015a) (w 0x13c2ea47f9815a 0x1c243de45d580aa 0xec42654709846e 0xfc02082088997))) (q (q (w 0x1ff63e082de8ff7 0x13323ffc35705f5 0x1c7c16f48018762 0x200e20584328e3f) (w 0x125c2cb85a70859 0x7f61c681fd0b1e 0x10422c7c5970b3d 0x117c27648058ed6)) (q (w 0x16962d985a4900f 0x18722d1c7d50b45 0x1f56376871307da 0x7aa2cec5b30b39) (w 0x202627785b38952 0x1062405c3770786 0x7ac07f84a9100e 0x514102480783e2)))) (q (q (q (w 0x1f5e1cf87d6901b 0x7c2407c2850829 0x11143654811803a 0x11942764813889e) (w 0x205e27e86e0902b 0xe3420a87dd0b11 0x162620482af0512 0x7b23eec4ad03d1)) (q (w 0xd5c2484819895a 0x144628880029037 0x82240ec4fd0d0d 0xabc0fe481f828e) (w 0x98e10a82629043 0x822411c12103d9 0x6960ec820b034a 0x2032412c4090855))) (q (q (w 0x12ec10548278976 0x82c0d282629053 0x1f163e281ec84c7 0x10b22adc55d0ab5) (w 0x20b6157882b8812 0x7ac0d2858504c5 0xa5c092426383b2 0x20be0f683810b0b)) (q (w 0x148a418c35705f1 0xf4102458f8b1e 0x20d61eb837e9067 0x20de11c822b02f1) (w 0x20e60b68173048d 0x14a241dc40b0861 0xb1c41845298aba 0x1b4414486f68abb))))) (q (q (q (q (w 0x840c68124907b 0x117622e84de831b 0xb52241c4590905 0x9fc16842d584fe) (w 0x1036141840c85a3 0xaa2167c27f059d 0x9f415242a984fa 0xa9e13e82a6854b)) (q (w 0xb4a1cec3a50739 0x115c23942d384fe 0x137e22c877c88e7 0xe8a3bec4b70415) (w 0x12dc26343a3896a 0x118e2288462907f 0xaea09cc0f90271 0x9dc15c42bb84ee))) (q (q (w 0x43607b810c8573 0xa3a23cc45308f1 0x3dc087428f84ea 0x1de602b8778821f) (w 0x1f92416c43f1059 0x12ec3cf47e58136 0x143e28780028f3f 0xca001c5090005)) (q (w 0x14ec0b540338a36 0x84e2a9821282d7 0xc02284c5750601 0x15f4180451b8aee) (w 0xc7e2bf831e8603 0x126a1dbc593076d 0x16dc24d453b8b6a 0x149e2e585268937)))) (q (q (q (w 0xc7a109c5c90425 0x17241db431f8b92 0x14ee2e4853a876f 0xca291c5970a45) (w 0x17140b540338b2e 0x14262e2850882d7 0x146a001c5c70005 0x16e42b0451b8b8e)) (q (w 0x15862dc85668aa7 0x16022b1c5950ac5 0x165428745678b2a 0xc2e18580108a1f) (w 0x42140c2810021 0x9cc008427d84fa 0x9fe13f801084e7 0x42141c2830021))) (q (q (w 0xc440084305860a 0x15d632280108623 0x422bbc6af0021 0x1a9c008457d8d46) (w 0x160634580108aff 0x422c9c6bf0021 0x1aac00845958d86 0x16d633a80108b2f)) (q (w 0x422dbc6b30021 0x3c18a40118ba6 0x260048314801f 0x80a006c00d0629) (w 0x10fc2c443158f3e 0x16e608284188b13 0x1716082876103cd 0x171e227844b0d91))))))) (q (q (q (q (q (q (w 0x17261ab829705f5 0x17162a287190b89 0x24006800f0d75 0x12ec21b45cb8e0a) (w 0x19162a881f68ba7 0x124c26d81c50489 0x7740f6467589d6 0xc6c2bd468b8232)) (q (w 0x104c20a845102fe 0x197c15786668d47 0xd9c158850a8d4f 0xc7a158c38b071e) (w 0xf2c1438063068a 0xa24369406388c2 0x45c0f642878df2 0x112437c431f83b2))) (q (q (w 0x112436243458da6 0x140438943cb8dae 0xd3420246ab8a06 0x197c22486648d5f) (w 0x1bdc22486d08d67 0x1b0e14283828d7f 0x1e3a2afc55f051d 0x7da3b0c36306c2)) (q (w 0x6243b2478f8fbe 0x7aa0c4c4f309de 0x254285476583b6 0x1e7e253839a812b) (w 0x7da3efc1311049 0x136c27748418932 0x19619480649087 0x10b2194c025054d)))) (q (q (q (w 0x211e20488458262 0x143a424c3df0e8d 0x3c2c0484b80fe 0x7e2426c009001a) (w 0x342ca484f825e 0x252428c70d0012 0x2640fb4095813a 0x2c6058874a90a7)) (q (w 0xdda3a5c0b50ff1 0x118a3fcc27904ea 0x142622885090b56 0x6e60dc816b0a85) (w 0x150e25c82c30729 0x159242ac17f08c5 0x9d400d828f0a22 0x9dc13a87b290af))) (q (q (w 0x11640d4879290b3 0x2d4056859290b7 0x65c0ca81fa90bb 0x2186017842c90bf) (w 0x6560cc81951049 0x104c0ccc59d0b7d 0x1fc2431c4090986 0xb44304865846e)) (q (w 0x218629285c2805b 0x1042433c4c3017a 0x12a427748698812 0xc74208486b83de) (w 0x21be1b5838290db 0x552438c02504f9 0x342bb40198032 0x82a439c009001e))))) (q (q (q (q (w 0x15c42e04875897a 0x21e60df817890ef 0x130a426c6991099 0x1154208487b8b7e) (w 0x16942df445588a2 0x7440f545bf8986 0x21fe007827e90fb 0x22060d981b50a7d)) (q (w 0x220e23e81450865 0x3c004800d0b2d 0x1f1441748858dd2 0xe6a417c72f03ba) (w 0x221e25e82c5016a 0xb8a2d1c5a302ad 0x1fc2444c5210ade 0x4c40aa488b846a))) (q (q (w 0x1f363e681fa911b 0x11043ef83310859 0x150a198c1310812 0xe5a2a1c3a106d6) (w 0x141a447c0930556 0x5e2391c0bd0e46 0x136c21b84310352 0x13cc277846d094a)) (q (w 0x1c8e04c87229123 0xa9a449c2c305f1 0x22561bf8381064a 0x136c2764897800e) (w 0x226e23e84389133 0xe641ca803f016d 0x227e0068870913b 0xe041928009054d)))) (q (q (q (w 0x15442d448a186fe 0x143628685309147 0x2142452c24110d5 0x10b2428c70d001e) (w 0x110420481310b46 0x1f3e3e780bc8b47 0x104243cc1c710f1 0x7342ed48a78e32)) (q (w 0xaf4162887e9153 0x22ae1b5872e90ff 0x522456c29505f5 0x22be21b84310352) (w 0xbc2206c45b0819 0xbc2458c2f9003e 0x24c0fd48b38552 0xa541a982f2916b))) (q (q (w 0xea43ab429580b2 0xea61de845c86a7 0x117616280b5072d 0x20323abc3730501) (w 0x26430a480d84c2 0xaee2b482ba916f 0xe522b4c7f90d49 0x3fc0b147f98556)) (q (w 0x25409b81f89173 0x25629f853d0a1e 0x1a8209bc0ff03d9 0x22ee13b827505b6) (w 0xe1245ec13b0409 0x119427548bf87ae 0x207e25d881e9183 0x1042461c28905bd)))))) (q (q (q (q (q (w 0xce416848c588be 0x110c32748c78732 0xa642c248c98c8e 0x7b43e281248b0b) (w 0x23361b683829197 0x233e234811f0841 0xe6a468c40b0841 0x16141c248d386d6)) (q (w 0x12dc419877c91ab 0xf40a5477d83b2 0x25c04f85109067 0x235e2bc83010562) (w 0x23661c7873f0851 0x236e2328735098d 0xdf246ec73f0859 0x235246fc3ab052e))) (q (q (w 0xe7c3af48d58756 0x235646a81ec8ebf 0x1f9e38e87730fcd 0x2386101819f0295) (w 0x13ca471c3ad0ea5 0xd5c24948e587ae 0x23a605a88d291cf 0x23ae1f983490809)) (q (w 0x1742476c0a10719 0xd6c16e85d180a2 0xb7613a82770686 0x174607785d10179) (w 0x12c2477c7210b75 0x77443848f18816 0x23b2479c1f103d6 0x1b0247ac27904ee)))) (q (q (q (w 0x130a47bc6bd09fa 0x101247cc71d0b76 0x104247dc357074a 0x117c23286ad0892) (w 0x1b0247ec27b04ea 0x240634488ff8a02 0x10c2481c3570d41 0x4640f84905857e)) (q (w 0x242628186bc920f 0x242e007800904e5 0x66420a490d869a 0x21dc261490f8986) (w 0x9dc22782de9223 0x16f4261491384ea 0x245e0c78122922b 0x1d1248cc23b09e5))) (q (q (w 0x9dc42247458972 0x8ec277484584f6 0x24361aa890c9237 0x7c40ee811704e5) (w 0xa5c1c0491d83d6 0x22be16488ae923f 0x248616183571161 0x4ac491c1c902c1)) (q (w 0x1dcc422882b0c86 0x9dc21e84c30b76 0x7240b449258d5a 0x216416f86430086) (w 0x112426185c10ae2 0x2166356827504ee 0x11ac459c8b11165 0x249e4738357074a))))) (q (q (q (q (w 0x164216ec2dd1205 0x1c6420b46458c8a 0x24a607380ce9207 0x152a429c1d310a5) (w 0x23c32e492b8a76 0xdfc1928380925b 0x24c60e58166925f 0x1eca486c6b71219)) (q (w 0x17ba499c5a70ae2 0x164429280890ba2 0x1aa435280a111da 0x9e413b83a7075a) (w 0x174640086a1099a 0x214a49ac2c30d51 0x3c42f7485384b2 0x24e61ea8384926f))) (q (q (w 0x24ee1ca803f0731 0x2f249ec03d0735 0x1744339493f80a2 0x250622784c28ba3) (w 0x250e47f80f10d11 0x251624e84a71275 0x244a058c3f50161 0x21de22784c310ee)) (q (w 0x250e04489430bdd 0x25261d589478d4a 0x24de3528089126d 0x190c47e81c90925) (w 0x16ec16e84c3089e 0x163438e87190ade 0xe7c35488ed0b16 0x19cc13c8277126e)))) (q (q (q (w 0x23fc34489490d42 0x140c34442dd91ee 0x21de02a887691fb 0xbc41b780390501) (w 0xa5c46f8789003a 0x21dc35083570b92 0x3c447e4877928e 0x1822f7c0890bde)) (q (w 0x3cc0b48161006e 0x1f4c28186890392 0x1af42f786a50f12 0x190c08c842108ca) (w 0x2432281c2dd10ee 0xa5c1c245ef801a 0x250c1bf86a490ef 0x140e16e85030956))) (q (q (w 0x23f635080551225 0x23d22dfc5bf1089 0x20c416286a911f2 0x15762ae86b1087a) (w 0x211616a83390809 0x105a486c1c91201 0x124422f842f1172 0xd5c13d827511ce)) (q (w 0x1574418890d108a 0x23d42c58719070e 0x112c261441786ae 0x16ec20b86430abb) (w 0x5e220bc8f50e3a 0x7140de816b041e 0x66c086848d0a56 0x10b422f818108ea)))))))) (q (q (q (q (q (q (q (w 0x1dcc20a84110852 0x130c2de85bb0e32 0x1ac421e85bf0c86 0x9dc20b86a91126) (w 0x435a86290d6e 0xd5c0f2827b04ea 0x83e1b7837e8337 0xaa4193890d0925)) (q (w 0xd5c02b8273041e 0x140c356819b003e 0x1d1220bc67305ba 0x1a9404986a906d6) (w 0x1c744a180bd11da 0x1ac42e185bb0a4a 0x190c22585bf0986 0x9dc0cd8043082e))) (q (q (w 0xb7428186ad04f2 0x23b449a419b8ce6 0x1ac42dd871d05e2 0x190c22585bf0986) (w 0x105e1ab827904ee 0x16c139820f128d 0x66c20b82fb00ae 0x1ab416e867306ae)) (q (w 0x1441a3419b8a06 0xbf417f852d0ace 0x83c47e810c841f 0x104445d82df0302) (w 0x170438c8571082a 0x1a8422484c30b7a 0x9dc28186ad0336 0x79413d82750002)))) (q (q (q (w 0x15a41eb89088003 0xf0c26185bd0e82 0x24942a186b0821b 0x43434488590d42) (w 0x105447a80ff0d52 0x1d0438c871d0ad2 0x9d426185bd0b76 0x103c1fd83c304f6)) (q (w 0x11f43de891c821b 0x1adc0e484910ef2 0x1ac432189010806 0x112421e844b0d42) (w 0x4363398001021a 0x124c27684db10f1 0x13f435e8465046e 0x1ab447f86890d82))) (q (q (w 0x435b8403021a 0x436006890a8003 0x17ba0cdc4651131 0x432107c34d0d6e) (w 0xdbc48f410d8d6e 0x9d61f7877484e7 0x9ee000892d0d49 0x1b0427e88350d79)) (q (w 0xbf613d82dd06da 0x1f8217fc47f0921 0x9ac30681af0256 0x11fc20283f7067e) (w 0x20dc107810d037e 0x13ac27786a908d6 0x1a2441a84a706d6 0x9dc27e85010d7a))))) (q (q (q (q (w 0x1b040e982790d6e 0x432e82dd05fa 0x23da000c27b0ce6 0x613d800107ae) (w 0x13aa086c2bf05e1 0x93c0fb420f894e 0x42e886b884f3 0x9ee12087548003)) (q (w 0xe6216ec47f0915 0x245c20f42fd86e2 0x8321a3c4ab0846 0xf5c1be4403897a) (w 0x140e0d68178882f 0xaa2296c1c90ef1 0xaa617888b1064e 0x15fa2b3c72903f1))) (q (q (w 0x1b740068009001e 0xe6416687568ad3 0x7a22dfc4b9072e 0x70a2e8c11903b6) (w 0x6f40b341c38376 0x12ec10245ef827a 0xcec01c82d48c1b 0xb7a314c2f105f6)) (q (w 0x54641682af02a2 0xc7618e83b50601 0x62c1dac0250245 0x19ce2108643883e) (w 0x144a350c2410bd9 0xdc413a451386de 0xd3c0064275879e 0x1ca40fb46a58692)))) (q (q (q (w 0x1c7439080a10d53 0x1ac61ea87468d5b 0x18b43cd835f11d9 0x1e1c15783ad0a9e) (w 0x3e4259863b0c66 0x218426146b581f6 0x16261af85888d6f 0xabc416873f071d)) (q (w 0x1d1e12e88bc8e53 0x10523abc3a11155 0x14d443d47758512 0x1f86280863a8f0f) (w 0x18ea422c83f0c6e 0x218631c885989fa 0x218243dc5010c6d 0x18dc422862710ca))) (q (q (w 0x5144014845907e 0x226622f84129007 0x18da455c4650c61 0x1194468485990b2) (w 0x110c31886330232 0x12bc0f648b98892 0x130c47781f89177 0x23be07d80f9117b)) (q (w 0x23d61d5836b1069 0x22e645c844f0c41 0x23bc04c80ed0c05 0x1f8431388450c4a) (w 0xa14481854a8c07 0x237c20b81f90c62 0x117c31784a70142 0x23941d588f50eba)))))) (q (q (q (q (q (w 0x3dc07d80f907ae 0x8dc422862501fa 0x22e431587e10c4e 0x140c24840f78c06) (w 0x70c1ab846d04e2 0x18ac31a844b0c42 0x8dc27986031172 0x1f84313875d09b6)) (q (w 0x189c11b84f31156 0x2242f240f98fc2 0x3dc31680f907ba 0x1334200875c81ef) (w 0x18dc07cc4c7093a 0x1ad4315450381ee 0x1334263862f0762 0x189428186270fd6))) (q (q (w 0x3de07b8637108a 0x1f22281c1190f7d 0xe8448f4603823e 0x4440b043a186d6) (w 0x14ec2c588ec8c43 0x18ec31684cf06be 0x3f407d84cd075a 0x3dc31c88450c4a)) (q (w 0x18cc400862b055e 0x3ee3f5862f0f32 0x3ec31b80f710c1 0x3ee09e889a81ef) (w 0x174207ec36f105d 0xeb4266453b8452 0x18ae31688590c4b 0x188a089c11302d1)))) (q (q (q (w 0x18aa317c0f7011e 0x18ae07b8623011e 0xdfa318c3dd09dd 0xeb41eb87ed0942) (w 0x18ac31c862f0c5a 0x21c2f2462b90f6 0x189c07b862301e2 0x12ec40140f78c56)) (q (w 0x3de07b863a8bcb 0x124a311c0250549 0x20d2313c46b06aa 0xf8a315c36b073e) (w 0xe94058462d8476 0x17261d585c88163 0x2092317c43d1055 0x12ec4064633887a))) (q (q (w 0x18de25e88e88c6b 0x1c9218ec4510639 0x10f4431445187a2 0x18ee1d288ea8c73) (w 0x10e235ac7c511a9 0x1f7a21ac435093e 0xdbc44b44398882 0x111422586f08fbf)) (q (w 0x3dc042884a8fc3 0x9ee1ee827a9007 0x1d8a406c00f113d 0x20ae1f082410b66) (w 0x151a409c8131191 0x65c1088073005a 0x7d40fc815303ce 0x74c2a885390a2e))))) (q (q (q (q (w 0x79a0cbc0f70262 0x145c0cb815302fa 0x5f609881d30a72 0x6540ce850d02a5) (w 0x65621c81310882 0x6c01680730a1d 0x1c64390841503f2 0x40e985330a62)) (q (w 0x1104082840903e6 0x5f200dc0f70262 0xb60f98001002a 0xa3c26883630935) (w 0xb6418d88550a1e 0x105420986a3002e 0x54c015802d0b42 0x158c2d5801b02aa))) (q (q (w 0x7cc000853f02d6 0x4c4220842d0662 0x4140e981950812 0x6e07b843908a6) (w 0x1ce26b83690935 0x134c14787610935 0xc6c2bc85090aa6 0xd842af416b81ee)) (q (w 0x135c039849b0a0a 0xc6c0bf801b02d6 0x168420a841305b2 0xcc40f98001005a) (w 0xac0a9843908a6 0x4c4220842d02aa 0x552016c0f70812 0x24a2022c133008a)))) (q (q (q (w 0x63409280d3000e 0x5ae1ee85ec80e7 0x5f626c83d30ec5 0x1d8c0c6c49d098d) (w 0x54420a419587ba 0x161c3b9856f0b3a 0x10241af87ad0b06 0x65e19384f282a3)) (q (w 0x676390871d0acd 0x17b431280890d1d 0xc943114195832a 0x119446d841f0842) (w 0xd9c04b838c8423 0xabc2144331855e 0x21ca1b1c40906c3 0x8fc27943698de6))) (q (q (w 0xeac202442988da 0x112c32b445386ae 0x134e157838c8937 0x135e41688a303f1) (w 0x142605181d703f1 0x1c5a087c17b021d 0x13f4428417b91f2 0x151e15383828a1b)) (q (w 0x34004800f0021 0xe7c20b40118bb6 0xd401c8396882f 0x12e416187f48aa7) (w 0x96405281fa8abf 0xf9c1f5857a8ac7 0x26c05e456781ee 0x167607b86a28af7))))))) (q (q (q (q (q (q (w 0xa282c0f70a09 0x3dc288400381ee 0x142e07b850a8a23 0x14fa287c0f70a1d) (w 0x3dc2a0453f81ee 0x14f607b853c8a83 0x2202158c0f70561 0x3dc0dc45ab81ee)) (q (w 0x176e07b88568373 0x235a04ac0f70129 0xd0c24940f781ee 0x14bc09c46a38362) (w 0x142c2d841398a1e 0x1d86241848c8a5f 0x1c01080cf01a5 0x63c0c2848c8043))) (q (q (w 0x34e41f8686819f 0xc023fac4b30e01 0x125c215482f8a22 0x1544215c77303f2) (w 0xe62422c5c30b76 0xe661b984bd015a 0x212e1ab84650925 0x5820cbc325032d)) (q (w 0x13aa42ac167003a 0x23c36248578952 0x23c04385f290b3 0x218e3dc843490c3) (w 0x3323fec7fd0821 0xe5a03dc07b077e 0x10da066c5bf05a2 0xefe25c8143059a)))) (q (q (q (w 0x21ce0e980a103ed 0x122243dc1c90ca1 0x220622b845906ae 0xc2420f86230841) (w 0x56244bc45b08ae 0x21ea29bc2e30a6e 0xe4167489b889e 0x10cc0208430913f)) (q (w 0xae2455c45b08b2 0x7d215cc5790ac2 0x111443d45618262 0x1f2e09887ca90f7) (w 0x225a454c04f1151 0x133420f82ed075a 0x116c22b84590912 0x1b34029853685db))) (q (q (w 0xc3c0e680110362 0x107c14283090626 0xd0c22d842101fe 0x220422c84570912) (w 0xbb4382887b0ca2 0x4c4102868085db 0xbb437945378256 0x21ee24b836085db)) (q (w 0x55a0a5c14b0409 0x76429b48978262 0x225c3404537897a 0x55c08286690a6e) (w 0x194229bc44102b2 0x1e1c29b48979152 0x110413681b1112e 0xc3c18988850ca2))))) (q (q (q (q (w 0x6a29bc2ed0612 0x15840f382550306 0x1dcc390854503a6 0x14cc38c84130a62) (w 0x6e2208409020a 0x60e1028833040d 0xc3c18987eb1109 0x14de29b87050612)) (q (w 0x12dc3be81d90295 0x7ec27d88248297 0x14c43908773033a 0x1104050804f02ae) (w 0x1df60e680110262 0x5d40d8814b0d02 0x9b4189830f0612 0x1c341768651084e))) (q (q (w 0x13f4384414b8a6e 0x20cc10248258e9a 0x7ea419c1d90416 0x6c43be48a989f6) (w 0xbb4189830f0612 0x194434085370e1a 0x20cc0ba88248a6f 0x5d40a587050a6e)) (q (w 0x52e386842704da 0x170c29c889702b1 0x41422081b10986 0x52c334865105da) (w 0x1df641f87048a6f 0x6c0a945378a6e 0x14dc3408131104b 0x6c40a58669020a)))) (q (q (q (w 0x1c3432882ed0882 0xaac21a414b8392 0x2840ce42ed8256 0x7e424c88ec8a6f) (w 0x226c44086cc9067 0x1e6438248978986 0x225e0a586fb112e 0x14c0ab82ed05c1)) (q (w 0x22041a186cd1136 0x72400886510912 0x6c43cc8705039a 0xc4c187830908b2) (w 0x14e40a586fb08ae 0x225c2e085710b86 0x10841da841e8023 0x28e051838a80a7))) (q (q (w 0x115c22c835b0911 0x440ba8171039e 0x1a64280870c8297 0x1d2421041718022) (w 0x115c0bb81750de6 0x2104476417588b6 0x1c742e185510142 0xec416741778b76)) (q (w 0x22ac21884cd074e 0x11640b887050966 0x105a0e6c45b061e 0x203c1c142ed86d6) (w 0xc3e0ec82048613 0xb6a189c1710ef9 0x5d421f82890f62 0x15442b788730cd2)))))) (q (q (q (q (q (w 0x93c47685910b1a 0xd7c15783130d02 0xec436e86e90d9a 0x115c22c83ad074e) (w 0x5c438280110d32 0x13340e686fb0e1a 0x2092008c1710e0a 0x5c62208131020a)) (q (w 0x1c6a008c0110295 0x128c0f4414b8136 0x736020893c82eb 0x122a189c04105a1) (w 0x46008845708b2 0xb6a20bc4010991 0x79a22bc4110f82 0x24441704459820a))) (q (q (w 0x40c0da815888b7 0x4cc15b862e836b 0x14f4097850a8267 0xac01488328967) (w 0x92c29f402b8142 0xf7448c425184a2 0xa3443683768c5f 0x19461ee88a4851b)) (q (w 0x195a334c5010e01 0x8dc35046818a02 0x1a8611b88088d33 0x1b3604480f10bcd) (w 0x13f432b46dd8c82 0x1bce27e869c8dd3 0x1bee30580e70bd9 0x1bea382c0f10c01)))) (q (q (q (w 0x3c42fb470d8112 0x1df602a80bc8e93 0x43e0aa810f02ad 0x19ba0abc4fd0ca9) (w 0x203e32d87c18a02 0x1eba412c0ed0c0d 0x3c42f4483381e2 0x1f0604787c09083)) (q (w 0x18f2302c0ed0c09 0xd5c178486d811e 0x225e0a384369103 0x81c12d825d02f1) (w 0x5400c489b8022 0x1bce28086f28033 0x19c2452c4fd0cd9 0x15e2455c5eb0476))) (q (q (w 0x17da1e2c3c9078a 0xf742f843c987ba 0x109623284248af3 0x107a45cc4a5083d) (w 0x440bc48c98816 0xc56008831482f3 0x8c2191c0110645 0x443de42318022)) (q (w 0x1e9e00887a68f7b 0x1e4a41bc011106d 0x4413147938022 0x26008800884c7) (w 0x320c4c0110311 0x44007400d8022 0x22460088890801f 0x21e2450c0111141))))) (q (q (q (q (w 0x4443f48798022 0x70e00881c290ff 0x2032352c0110d49 0x44431480d8022) (w 0x4600887b890c7 0x7c23dcc0af0405 0x3c2da422d845a 0x3c2c948d58012)) (q (w 0xd24352800911af 0x22411648e9869e 0x23ae047866e845b 0x178a39cc73909a5) (w 0x1c12477c0f101da 0x3c2ba47058112 0x1c1434f45758012 0x23d620484128e0b))) (q (q (w 0x235a47bc08f0cb1 0x1c1246bc009001a 0x16cc3bd47058d56 0x180447cc2410b67) (w 0x105247ec7050112 0x23c33248ff8812 0x23ae47e88ea9203 0x23f60de81c502f1)) (q (w 0x4643db416382c6 0x98412f81789207 0x2426044860084bf 0xeda0bdc0a102f5) (w 0xf141bb43b789a2 0x13460068574878b 0x5e22bac00d11a9 0x1db42f648d584b6)))) (q (q (q (w 0x23aa485c6710d3a 0x224477490d89fa 0x1a642d985ec91df 0x16ce477869d0112) (w 0x23be0e486291035 0x16ca3dcc13f0f71 0x16ce48688eb07da 0xfb42d988250cb5)) (q (w 0x21942f545b391d6 0x5ec04480f10bfe 0x242a486c5b3121a 0x5ee0bd808909fa) (w 0x8fc3c9825f0edd 0x23ac486817a847f 0x20cc32d417b8b66 0x23520bdc17b0b67))) (q (q (w 0x23428848d584ba 0x1024146490b8106 0x5ea146c7190e82 0x5ee04788eb0a02) (w 0xe26157871f0711 0x22e646084651171 0x23ae42a812902c1 0x243605780a90d75)) (q (w 0x1cfe269873f1059 0x17f2488c8010cbd 0x1fec21b49138112 0x178e04485e29233) (w 0x7643e2889b04c5 0x7643a387bc923b 0x45608a87c88e8f 0x10ca492c05d1261))))))))) (q (q (q (q (q (q (q (q (w 0x10c16f492988fa 0x23b249ac56f125b 0xfdc2e548dd91ba 0x136423585ca926f) (w 0x11fc247493d89e6 0x1e4c27481bd1287 0xd7c39c87ac928f 0x252601b86ba8e73)) (q (w 0x5e2238c47102f1 0xc9415247c98f92 0x253618383f89297 0x1e4c2e887dd0f91) (w 0x17460b28169033e 0x1dae403876b1015 0x5922e8c1190ba1 0x11d43d841658256))) (q (q (w 0xb6e157836305b6 0x131c24e877b0fd1 0x22447c85f08f63 0x22447c85f68f93) (w 0x7b425184c6900f 0x128c0f6480b8232 0x76c0888178929f 0x1d724a8c1eb03e2)) (q (w 0x1c7c2694953831a 0x1c7e32f86670d4e 0x162439f80ff02c9 0x20141bb416586be) (w 0x107c08d894a86ef 0x236c263849f0f7e 0x201620784e10e62 0x17a62f4823b0cb5)))) (q (q (q (w 0x172c4aac47f1035 0x136423588fd02f2 0x1e0427784f309b6 0x222405e478186ae) (w 0xc8408d82a49113 0x13ac252841f0842 0x256627f869a92af 0x1a6c4adc4ff0e21)) (q (w 0x257e078891292bb 0x258e27f89618d36 0x244a4b2c17b0e22 0x1db60bd870f0eda) (w 0x1db24a3c34d128d 0x1db60bd868312ca 0x13fc0694967907e 0x25a607887e881a7))) (q (q (w 0x1db44b380d30ce2 0x20fc3d8868481a7 0x229a069c76d01a6 0x117c1bb476d89c6) (w 0x1dcc144840905b6 0x1eb42c3856f0b06 0x9043b542db86be 0xd7c14480890bfa)) (q (w 0xf6c460437782f6 0x1efc00f82a5094a 0x1bd408c85d1084a 0x1c3c1ba86cf06ee) (w 0xf743c0437782f6 0xddc489870f0482 0x5921bbc96502f6 0xabc37b883d125a))))) (q (q (q (q (w 0x1b44269858d0ade 0x284405858386be 0x1e6427f86ff1002 0x102427184108b0f) (w 0x1b4c37c82870f5a 0x162c3a087191016 0x28440086d309a6 0xd7c26387f50e26)) (q (w 0x17463b6858a89c7 0x1632271c58709c5 0xabc2698165126a 0xa241af80890bf2) (w 0x1dec3cc87c90142 0x17da2c3c4c7093a 0x1dec2c3876b8112 0x140c40084c7093a))) (q (q (w 0xddc27184c7093e 0x2242fc44e381a6 0x161e34a80f10a07 0x28447685d10b05) (w 0x161c157840905b6 0x1daa16dc35f0512 0xb6c349858381e2 0x1dae07887c285b7)) (q (w 0x200440582db0d1a 0x138c1bb80d30f32 0x654200895281a7 0xddc27180d3099a) (w 0x5d608c817481a7 0x199c38f804302c9 0x1ed4332865f06be 0xb6e044884082cb)))) (q (q (q (w 0x19b433784ff0b65 0x1744269437781a6 0x138e1af84090e72 0x200440280a102c9) (w 0x20fc32c83750f32 0x24a20b2c17b0cd6 0x7da2d9c1790022 0x16342a885a510f6)) (q (w 0xdda2c6c4d30b22 0xb52069c0d302ca 0x59617b82fb066a 0xbde1f582b511b1) (w 0x164a1bbc7fb04fd 0x1c3a2e8c0a9015e 0x984106473989fe 0x1db604780d284c3))) (q (q (w 0x131a3d6c3510925 0x200436947b18fea 0xadc15a882e8ff7 0x19163228716900b) (w 0x5e213cc1d304f1 0x20f6279882f88da 0x210646084a50f7d 0xb243dc92902f1)) (q (w 0x16842cc85390ee6 0x74c20481050826 0x19943da81508827 0x65432d415185ae) (w 0x229e07985d4832b 0x1cfa496c0ed0c2d 0x196432f81310142 0x8dc3a6473f8cce)))))) (q (q (q (q (q (w 0x254e31887ae926b 0x254c4b2c23b0f5d 0x191249ac49d126a 0x131a322c3ed04b2) (w 0x1d3c0c14935926a 0x23c0ca4953840a 0x11ec21a4935926a 0x25ae11c812892cf)) (q (w 0x19124b6c47b0921 0x8e40cb4645814a 0x108401283b5054a 0x8e62058465083e) (w 0x108a1dac19f0869 0xa9214dc29b0242 0x25c6090896f832e 0xa4c406834b0925))) (q (q (w 0x108420f84d910f2 0x191c11c85c692e7 0x25de23e883692eb 0x21e44bcc47d1035) (w 0x66c252897292f7 0x239a4b9c465102a 0x11944b9822b10f2 0x1f8632787e112fb)) (q (w 0x25cc24dc49b0df1 0x1994225863c92ff 0x25fe4bf86d29303 0x108420f823712e1) (w 0x8e620584650472 0x107a4b8c8130c9a 0x1efc232811b12de 0x25cc30b496f8816)))) (q (q (q (w 0x12942cd46118c22 0x11943aa88150786 0x744322861a8b37 0x21940f5868301ca) (w 0x24d4047866b1226 0x19aa30bc9350e22 0x261611b8983811e 0x186a4c3c9351305)) (q (w 0x261430b498981da 0x25cc33e4617926a 0x3b430849858cee 0x5344ba86ca8c23) (w 0x25cc4c04975888a 0x1d224b9c14d0cbe 0x5ec1af859b0896 0x28438b858b0e82))) (q (q (w 0x112c0448865130a 0x162e0bd808f12e6 0x112c2c583ed0c21 0x5ec0a6897f02f6) (w 0x5344bd87e08b17 0x5ec222837512ea 0x162c1158237106e 0x6b440d458b8d9a)) (q (w 0x15e408881db02f2 0x22435081f103d6 0x20cc2c581c904e2 0x15e621e870083b7) (w 0x22448383c90d41 0x76e0ed86168793 0x25922c5c13b11d5 0x212c369459b846e))))) (q (q (q (q (w 0x76e2cd81da8c23 0x7244b789770915 0x138435986670e62 0x11242218971011e) (w 0xdd44c3817b089e 0x257a2cdc1db05ae 0xf244b84617926a 0x113c11b82d706ea)) (q (w 0x166c30b817b0892 0x11ec42641db83b6 0x65c40a848b09b2 0x14c20f818b030a) (w 0x1a54232840b0842 0x53422584450d26 0x166e15f89668793 0x185e0ed808f0cb5))) (q (q (w 0x124409e815b0459 0x21341a5847b0b36 0x2242f6817d07c6 0x8b61a5896c82b7) (w 0x190421e815b0d29 0x112434686170896 0x76c49a869b02f6 0x11f40de881a82b7)) (q (w 0x190430b815b0f26 0x1a54224868d0896 0x24d434d817b087a 0xd2c244415b83b6) (w 0x13640bc884d08fa 0x66e23288150336 0x122424582e50769 0xa4c0cd879308fa)))) (q (q (q (w 0x1a542058603083e 0x119422784450d1a 0x216c17781628337 0x6f4346848b0926) (w 0x1a543c9822f0886 0x1084252840b102a 0x66c3208119084a 0x5ec0ad869308ca)) (q (w 0x185c49a81db0d36 0x172c15f889082b7 0x58e24e84d909ca 0x20f20cdc47b10a1) (w 0x76e25284db1106 0x2142117c47b1209 0x6a43c642ef88d6 0xed60bc825f041a))) (q (q (w 0x23d2272c08f1221 0x11fc24446178882 0x139627289828e2f 0x127424f86731029) (w 0x1d26263867388ca 0x14e02981850841 0x61626c83d309e1 0xd0c22f82ab08ad)) (q (w 0x13c6441817887a7 0x18c23c6c4a509b6 0x12dc3d783dd03b6 0xf0c3b887fc83b7) (w 0x199c35381510812 0x113416b87b503b6 0x1c6a0edc0550cca 0x10d41f6809b0556))))))) (q (q (q (q (q (q (w 0x39c0a2847d0c0e 0xc723b8c7af0462 0x1ff404f83eb1216 0x1c7c0a884090712) (w 0x76c3b886670d4e 0x19741af80550cde 0x199422682d70f6a 0x5443cc873e82a3)) (q (w 0xb5c1af808f0cca 0x65c311415189ca 0x2054252841f0842 0x1d240a841db88ca) (w 0x10120a8c98310da 0x11c218ec34907ee 0x1e741c5438989b6 0x13bc1c484f288e3))) (q (q (w 0x51413043898462 0xe261ee838884c3 0x982080c10103cd 0x8c03242618976) (w 0x1961d2855e8047 0xae2272c4bb1105 0x9dc40242b984ee 0x188e42589268abf)) (q (w 0xb2209c4410825 0x10fc1b1402d820a 0x131c24f821086c7 0xfc41e784048423) (w 0x13cc26d882e8cbb 0x1c7e11886a789de 0x13bc1f184d90ae9 0x255c0de84928e7f)))) (q (q (q (w 0x1dc63cc86668e93 0x24323cec3f1126d 0x8fc09d81bd10aa 0x11f43c9423f8f26) (w 0xa941aa81970912 0x102c468841f0242 0x228c216419788ca 0xe4615b83908f6b)) (q (w 0x1e6c2af83e70715 0x7ec2a5854f051a 0x7f6098844103fa 0x28446e84970f55) (w 0x136c0c78072851b 0x9040be84f310d6 0x1fa2039c3dd0ef6 0x544039855f907e))) (q (q (w 0x1ff604485e68fc3 0x17ec2fb81fd0bf1 0x23404480830142 0x11c42b141fd86be) (w 0x7f2238c3ed014a 0x242412787fd0f32 0x5440ad80730fc2 0x157e13d855e83fb)) (q (w 0x158e09884471041 0x1f0c2b181970bf1 0xdd404480a11002 0x1ff40ad824f06be) (w 0x5442af827b1212 0x1cc0a841fd83fa 0x19aa039c1fd1226 0x546489808f04f6))))) (q (q (q (q (w 0x24fa039c07303fa 0x10fc3b841fd8a4a 0x197c03980d31202 0x1d22069c08f1002) (w 0xf741ba84e10e62 0x34c3d78389081e 0x34e039808f1002 0x9ee06988010f91)) (q (w 0x140c40380a10b11 0x1dec0f687e901fe 0x131c41f849d0946 0x1cc06987991016) (w 0x23e44c1807384f6 0x191a039c0731226 0x112432640d38b8e 0x1c02069c5c701a6))) (q (q (w 0x193213dc657088a 0x126a1c4c449089e 0x113c308455f8a02 0x1cc0bd80530cae) (w 0x2142029c4650816 0x158e24e84d9045e 0xa9617283210549 0x1cc0ad855f02f5)) (q (w 0x66a029c05305cb 0x158c24484eb079e 0x107c0cb829306ae 0xdd413d840b00a6) (w 0xb94232807302f6 0x102c32188d080a7 0x56c2808052832f 0x15e437c405380e6)))) (q (q (q (w 0x199421e866685cb 0x1cc3e0815a8643 0x15e605785948abf 0x16263c9884302f1) (w 0x171e224843d0d95 0x171c36484430de1 0x12941f185628b8f 0xd14484877b0482)) (q (w 0x56c2af817b0a02 0x1cc0bd82e500e6 0x1ce039815b0a02 0x11f42f7889f10c5) (w 0x24141415b82e6 0x20544a3800d001e 0x1efc1e783db094a 0x157c03981191082))) (q (q (w 0x1294277405380a6 0x157e3cc86de80e7 0x1d522b1c4d909d5 0x12420cbc465032e) (w 0xf6c2b445fb88fa 0x102c3c44611879e 0x21540c781288c87 0xf7c2e5412982c2)) (q (w 0x6840bc43d187a2 0x136442485ca87bf 0xd6c2fd464d894e 0x14fa2fdc71f0396) (w 0x2122110c221044a 0x14f2107c46b041e 0x120421d42258562 0x197e1d588768903)))))) (q (q (q (q (q (w 0x20d2332c3031299 0x3c13e46678756 0x1b26151829d001a 0xb7a365c0f10be5) (w 0xdb411e43198632 0x2f211ec3e109b2 0x40a681390052 0x2840fc852503e6)) (q (w 0x1544439825703a6 0x14c2af40298b86 0x195c2fd85e08de3 0x1f422fdc05500a2) (w 0xd9c05147318142 0x95c09681f48147 0x29e053884e8e93 0xc522e2c6c30b89))) (q (q (w 0x11b446a431591aa 0xb2361c2710926 0x153429a85a50122 0x4c445e402d83a6) (w 0x4a2048c1d3088a 0x1ea439647718256 0xc22396c259014a 0x1aa2184c35d092a)) (q (w 0x170c2dd85510e3a 0x211426146a98986 0x1f0608881e88f53 0x1f262ee80510d9d) (w 0x8dc1e8893d0eb9 0x5b40b7826487a3 0x168429c801884cb 0x110408284130c2e)))) (q (q (q (w 0x21c2f340198262 0x6e4024850a8827 0x1d240bf82550a7a 0x7d40aa8509014e) (w 0x5c4220802d0032 0x40e981310036 0x13b200dc10503e6 0x4a40b0885512d6)) (q (w 0x1261f0891a805b 0x230445c84d90d91 0x7e424a87b482ff 0x6e614684990f56) (w 0x3c40fac0870c01 0x16e21f0c66f051b 0x129c22f8383050a 0x125c44c84ea8b43))) (q (q (w 0xf5c2e28459094e 0x13ba22cc1050e32 0x116410f88e50b42 0x104a22cc71907ae) (w 0x145c22c441381e2 0x168626185c30b7a 0x21c2fb45b98896 0x16e607885b90bcf)) (q (w 0x3c42fbc0870bf9 0x104e20985b90e93 0x2f41ae8667114d 0x181c1f6809b0716) (w 0x16ec38e85c30a4a 0x18f44c080ed0986 0x104e1f084130cd6 0x8ac41b88791285))))) (q (q (q (q (w 0xe0c364834d0457 0x239427584a709b2 0x104e209846507ae 0x126c32b85a10df1) (w 0x1a4c1e485a08b73 0x16e428083c98c82 0x1686209880f0826 0x186c3ce823d0bed)) (q (w 0x147c36780550af6 0xf5c22885c50756 0x199c36745c586da 0x87c1b685c5089a) (w 0x1716235866b0ca6 0x19aa22cc54508b1 0x3bc2ee45458bee 0x186c1298269036e))) (q (q (w 0x11642ab854501ce 0x1a6c3358653043e 0x67c03781ce8a8b 0x166c15f822d05f2) (w 0x110436786fd0756 0x172c1a68545089a 0x104c235846d0b8a 0x6c424941cf8ca6)) (q (w 0x194c367805502b2 0x15141d5864c8a8b 0x13ac26c85cb06aa 0xeac395455787ae) (w 0x4142ab834d0a8a 0x1bd422c853307ae 0x17da299c6530cd6 0x8bc32642438486)))) (q (q (q (w 0x110436786fd0756 0x12742528533089a 0x1bd438881cf09d6 0x73e1eb85a10ca6) (w 0x196a299c5b90cdd 0xf2629985010792 0x14ce36780550af5 0x17f4073861b0cce)) (q (w 0x155e329851f010e 0x113437e81630d9d 0x155c38c84590c2e 0x194c33586f5020a) (w 0x117c23584a70792 0x104c0e788e509de 0xa143dd410587ae 0x130c2e085710706))) (q (q (w 0x1c043698163855e 0x237c0cb88130cae 0x73e1eb88c1094e 0x190434a81630d19) (w 0x65c40981cf0a02 0xf5c46084a711be 0x9a42aa856082c7 0x186c10282530d06)) (q (w 0x39c0d8819f0342 0x1b2423f834d091e 0x87c122838302f2 0x90c34d866b0ca6) (w 0x58c33587110dfa 0x127425384db09b2 0x23043aa819710ae 0x104c1eb810508ca)))))))) (q (q (q (q (q (q (q (w 0x29412c86a8820b 0xf5c350416387da 0x3c076860e832f 0x4120d0c00d0012) (w 0x12bc3334197832e 0x2f402a86d30d6a 0x1be42ae85c30a4a 0x73e1eb80a10cae)) (q (w 0x187c04982610e01 0x1ecc2bd80bd055e 0xeac14286d300aa 0x90e1eb88350706) (w 0x1541f284530da5 0x38a1e4c0bd0716 0xbbc071c06d07ee 0x24c04d861f04be))) (q (q (w 0xdb403d84eb0792 0x5cc1eb84a706ba 0x149438e85710486 0x7642e185bb0b82) (w 0x126c34385890986 0x20ac0e786f90cae 0x1a320e7c3d70852 0x170c29286670efa)) (q (w 0x13e43c742438986 0x7b41c5845f01fe 0x129c257835d09d6 0x170c2a883d70486) (w 0x16ec38e85bd0e32 0x140422580a10986 0x140432081050ce2 0x101c46284ea8487)))) (q (q (q (w 0x11f425d843b094a 0xabc1558695028a 0xeac142868d0f66 0xf261eb88350706) (w 0xaac1a0806d0c15 0xe2c1c683e507da 0x182c12f80e287ef 0x11fc1fb80930136)) (q (w 0x13ac235884d069a 0x129c1ae836d00f6 0x90c1e4817307ae 0x170438c871d0ae2) (w 0x162426185bd0b76 0x140432086930896 0xf5c214882b039e 0x16720e7c197020a))) (q (q (w 0x9a424b81d5029e 0x15640fb83eb07ce 0x148c38c87210d5a 0x2f43e6851f0a3a) (w 0xeac367844d00aa 0x90e12780a10d72 0x11ac35a832903d9 0x20d439588bf095e)) (q (w 0x202410f824307ae 0x64c37a86530d06 0x1c441eb84290b12 0x2fc29e42438d36) (w 0x14d406b82b1036a 0x147429085270e3a 0xfb4129809b0a66 0x15422687030d72))))) (q (q (q (q (w 0x92c11240d78d9e 0x17740db826909f2 0x14d42ac80eb036a 0x147429085230e3a) (w 0x113438186b9017a 0x53c184422580aa 0x94427a82690e2a 0x1dcc0da882d06c6)) (q (w 0x156c29c87190e3a 0x1ecc2b9856d0ad6 0x98428786fd055e 0x8940498097013e) (w 0x7c410f80d70c36 0x1ae41538013004a 0x76434d81930e06 0x15437a844d050a))) (q (q (w 0x1512009c6530d9e 0x35c29081070a6a 0x1b3c22681930a66 0xed204bc6f50ca6) (w 0x127404b861b121a 0x11ac1aa829f09d6 0x20d41c183ab0026 0x16240b9882b0bfa)) (q (w 0x1a6c38883d70852 0x65c0e7824303b2 0x8c0384013820a 0x3d419f81b10086) (w 0x114c134857b117e 0x35c2ad85250756 0x26c1c580850b22 0xf5c30d83ed04a6)))) (q (q (q (w 0x8e1a685fd0d36 0xd04057863505a5 0x97c036845301c6 0x194c1c380230f3a) (w 0x76438881930dea 0x1ec1ae81970486 0x13bc10f81731056 0x11ac2e5847f069a)) (q (w 0x4c1b684a709d6 0xf5c21481cf0b12 0xa2c20a4013820a 0x1c5a011c44d020e) (w 0x129c1c186c9069a 0x119446084d90b12 0x4141eb84290026 0x1c641b86a68027))) (q (q (w 0x45447e82dd02f1 0x1ee23284a509b6 0x1d7447284d905dd 0xf5c146866f046e) (w 0x27e1a682fe812f 0xf5c03881c9012e 0x12fc09e8434812f 0x101c0f182cf0962)) (q (w 0xa9c2088007000a 0x13ac22f8383050a 0xf5c18384d906da 0xd5424740af82e6) (w 0x206c05781a108d6 0x4a427540af8392 0xa206bc3d709b2 0x21cc0408255012a)))))) (q (q (q (q (q (w 0x4241c1828508aa 0x87c25381e70216 0x68423588e509d6 0x1c6405781a901ae) (w 0x170c2de85510a2e 0xe1c0b181d30986 0xf5c03881930392 0x2092014c1f30002)) (q (w 0xa4496409582c6 0x1cfa014c09502c6 0x99c04385eb1156 0x7242c5409587ae) (w 0x25432c40af82da 0xf5c03880af0052 0x5b40ad85c68053 0x11f404385f8812b))) (q (q (w 0x10f404a80f11036 0x179a04ac1c9070e 0x2541b484d90092 0xc82024c1c90c4e) (w 0xa402486b312f2 0x25c1eb80710392 0x27c1eb86a10026 0x4c0e483d700e2)) (q (w 0x1261f6872c8053 0xf4204ac7490cd5 0xa40388095013e 0xa61eb80130392) (w 0x15ea04ac20f10a1 0xabc380409780a2 0x15ec300838f0bf6 0xfc430f80870136)))) (q (q (q (w 0x1c742e1852507ca 0x178204fc4c30b76 0x30c077861f012e 0x27c1e08219048a) (w 0xdb427584ef08da 0x149433783d709b2 0x189a04bc4c30b86 0x11ac27584db11fa)) (q (w 0xd1404b8851013f 0x25204bc3d70da6 0xf5c04b83ab08a2 0x3240038546812b) (w 0x102409c81f8812f 0xe0c1428411092e 0x2f4042807f0056 0x170c29285510142))) (q (q (w 0x16ec38e85bd0e32 0xc7c2a340af8986 0x117c05786870187 0xc1c26c836d09d6) (w 0x1b040c983d7029a 0x1be41a2882b0c02 0x35c313885081af 0xf5c2148589037a)) (q (w 0x189c392885081af 0x16240de80d70756 0x25604a83d70852 0x21c1f8823d0bd9) (w 0x3ea06bc1630c16 0xaac38f80e38976 0x3ee1c785ed0d2a 0x182c04d80870fca))))) (q (q (q (q (w 0x912082c3e507e2 0x4141e0821901a2 0x13bc23680d70ce2 0xf5c26c836d09d6) (w 0x196c26185bb0e3a 0x35e349868d0892 0xf5c06b809f1099 0x1144107884c81af)) (q (w 0x35e1eb80d70756 0x11240b180c30ce1 0x1602061c6930d1a 0x19c418f825f0f72) (w 0xfc41e080c5015e 0x13ac22f80c30c16 0x53418384d906da 0x64c41585ed0d12))) (q (q (w 0x11241eb84290b12 0x2132057c6930d1a 0x16240de80af0c4e 0x2be1eb80d70852) (w 0x213432e892501e9 0xd5c40d86270352 0x16240de80af0756 0x140406b882b0852)) (q (w 0x178204ac3d7012a 0x15ec300805101de 0x130c2e18525010e 0x187c07381f4815f) (w 0x1b4c1a2866f015e 0x16240de82fe815f 0x2bc214834d0187 0x8c407a40af87ae)))) (q (q (q (w 0x6f40e5818901af 0x114c18e833d1036 0xf5c05781058756 0x26c07d8670815f) (w 0xfb40b187e5010e 0x3ee26185bb0e3a 0x196c07d80870df5 0x1a3422480af07ae)) (q (w 0x10a406140fb8d26 0xd341eb80fb0187 0x41404a80af0a02 0x114204ac3d7012a) (w 0x2be1c383f907fe 0xf5c057809f0f39 0x1bf40718682813f 0x147415582af0d5a))) (q (q (w 0x1774028857b0e36 0x21c2fe871f01de 0x2be1f682530136 0x13bc10c846d0489) (w 0x13641b683c109d6 0x19d447240e387ae 0x38c2e5846b06aa 0x2bc30d80e707ae)) (q (w 0x1a6c1eb866b013e 0x236204fc7110d9e 0x1bf4204843f055e 0xff4248847508fa) (w 0x186c1fc809b08a2 0x6f41c386cf0dea 0x25404f84290b12 0xf9400983d70052))))))) (q (q (q (q (q (q (w 0x38c313879c81c7 0x27c2148589037a 0x4c1eb8029012a 0xdb404b83c081c7) (w 0x20ac31385cb09b2 0x10a42c481bd02e6 0x93c3e6409787ae 0x4ac09d86830142)) (q (w 0x37c2ee81af00a2 0x6f436780eb01ba 0x16a207dc4290b12 0xd842ee80a103fa) (w 0x3ac3418409087e 0x11d423e823f0dfa 0xdb41e084ef01f6 0x10a42c486cf09b2))) (q (q (w 0x189c2e540fb87ae 0x6f4071809701f6 0x1c4404f84290b12 0x25434d86f507ae) (w 0x172a04bc0290026 0x1934275846b0e4a 0x2541eb80970756 0x17da04bc0130052)) (q (w 0x1c44057861b01ce 0x1b3c34d83d70cd6 0x27e0098029012a 0x1c6c28e84f50fcd) (w 0x30c04f40af817a 0x25c1a6801307ae 0x6f40e580d6813f 0x114c18e833d1036)))) (q (q (q (w 0x25c04f83ab0f02 0xf5c0098029012a 0x230403d817e8053 0x4e00983d70052) (w 0x5d2014c0a10371 0x4c4014407b846e 0x4c41578028812b 0xeac1a78404812f)) (q (w 0x1ab428e857a813f 0xd8c27a838e8187 0x1e6c2a685a5055e 0x189400940d78a9e) (w 0x38e07686128027 0x1b8c22480fb82c6 0x14c36286d70dbe 0x21c36541058026))) (q (q (w 0x42e02980130213 0x42c08ac8650cc1 0x14c082810b8cf2 0x14c07d41058026) (w 0x53e28086e281f7 0x1b7c082815b8d1e 0x1b62082c01300a6 0x113404b81758f32)) (q (w 0x192436b801300a6 0x30e1f680c282ff 0x18440c4c4290b11 0x1b120cbc47b08fa) (w 0x4c029810502fe 0x52e1f6814a82ff 0xabc0a580e70c25 0x15404385f30dc6))))) (q (q (q (q (w 0x14c00986c50c92 0x68437886d88343 0x14c00981050982 0x69404980ae8343) (w 0x1b643f882af0f26 0x68433086e30f32 0x5fc33c84b700aa 0x1b5c3628649089a)) (q (w 0x2be08280530026 0x724263849d0059 0x1a3c06b8278805b 0x1b5c26b812b005a) (w 0x20fc33c81d303ca 0x1b8c0ba801300a6 0x4c41f86790142 0x24c42eb402d80a6))) (q (q (w 0x13d438d87270086 0x93c0fb84990b1a 0x35c09580f90d1e 0x19e437180a10052) (w 0x1b64157843f107e 0x198400980530f32 0x14c00986d7005a 0x4c3628105015e)) (q (w 0x111c04b402d80a6 0x35e10886de815f 0x1924362844f012d 0x45204bc01300a6) (w 0x1b6404b8679010e 0x119431785f30472 0x14c00986df005a 0x14c00986df02b6)))) (q (q (q (w 0x1e4c3398416812f 0xd3424984890346 0x119446d81db0c22 0x4c0298097005a) (w 0x18442b18568812f 0x7243138493069a 0xb4029810588ca 0x14c0ad8013012e)) (q (w 0x14c01680d70026 0xd2c2b4402d8026 0x124c11d862d030a 0x6c0d8845f0be6) (w 0xb436d81710032 0x4c02982670c92 0x112c07d86e28033 0x4c02986490dae))) (q (q (w 0x1b6400c86608037 0x6c36f855f01f2 0x4c02986e30dae 0x25f400980530216) (w 0x14c009815b005a 0x6e40086de8033 0x14c009802d0032 0x25e0a7801a8033)) (q (w 0x16ec3b987710c65 0x10f40e481e50986 0x58c33c40d78dae 0x8dc07686c30c26) (w 0x1b5c21e80d70cc2 0x206c23a88e706ae 0x1b8c280868f0392 0x14c009802d0032)))))) (q (q (q (q (q (w 0x3e6084866081af 0x206c06b86d9032e 0x1b8c280868f0392 0x6401680530026) (w 0xb400980530036 0x41404b868e8037 0x4c01680190036 0x1a642f4401380a6)) (q (w 0x6e0a3860c8033 0x1b4a016c0a90af1 0x190204bc7010886 0xf5c10740a98c0a) (w 0x200c11040d78756 0xbec01c82f081f7 0x4160b981888073 0x4260a084bb061d))) (q (q (w 0x20ea085c00f04fd 0x4b4259411588f6 0x1bdc2e486d0825b 0x1040a4414f8dc2) (w 0x322020c4330862 0x36c03a821901a2 0x58e1e7873c82b7 0x115a0b8c4510dbd)) (q (w 0xa2421f840908be 0xaac37a84eb0dfa 0xbf41cb88c10972 0x9d40b180db0d9e) (w 0x13640b880530dd6 0x13341e784050686 0xe5c155845a82e3 0x1441e5827501b6)))) (q (q (q (w 0x1b1446085d70daa 0x4c1a184d908a2 0xf3c20280eb02e2 0x5c61e7840506ae) (w 0x5e20b9c0890be9 0xe5c25c8313035e 0x12140b9830d05fa 0x37c06e8163090e)) (q (w 0x39c00980c701b6 0x13bc0c8840502e2 0x31e26c83cf09d6 0x4c063827502e5) (w 0xb42063c17101ce 0x56c06483970016 0x1bba06dc4ef0432 0x198a06ec6910a02))) (q (q (w 0x34427740df811e 0x3461e784d904ea 0x1d8c068805301bd 0xd6c26c80c701ea) (w 0x9c206fc3cf080a 0x324279825b090e 0x24ec03a815b016e 0x9d406d84b905fa)) (q (w 0x101426c830d06e2 0x1d61e780f1018e 0x136406f875d1065 0x1d407a40c9879e) (w 0x31c1e7840506b6 0x4c36a407581a2 0x1d40648451018f 0x1d61e7840506ae))))) (q (q (q (q (w 0x32633080530cc5 0x198c068c0870be9 0x175c02886c481b7 0x56e07880d081bf) (w 0x3e20b1c2bd0729 0x18ac06d40f990ca 0x219400980f901e2 0x3e6021878481b7)) (q (w 0x1eba0b8c28910d1 0x36e06d80f110ca 0x5ca0bfc33b091d 0xe940b1417381e2) (w 0x22c4140416387e6 0xaf40b1845d0732 0xfcc25e83a50692 0x65e02780bc830b))) (q (q (w 0x2413e887f1101 0x6861d2800d001e 0x192c375844b0dc9 0x221402985688363) (w 0xcd400682d0836b 0x72e13e82ec8373 0x2da03ac3ef00e9 0xe9444041cf87ea)) (q (w 0xe9403a887f04fa 0xfcc2a982f883b7 0x21fc0ed86a5001a 0x1d9a0edc3a500ea) (w 0x78e16283a5006a 0x13ac0f3c49d0f3d 0xf6c16281e308d6 0x76e0ed8305074a)))) (w 0x2da0f1c00f0012 0x2b413e41f5800a 0x1fd816a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1040433780048076967),(9,2072663),(12,1139514613868953628),(13,1040435979809603719),(16,544759510679549850211432243333),(17,13134536697924534214661),(20,3837386685926659776550),(21,12618969110134265028615),(22,824246153117728894),(25,129659876868988179732037639),(28,972891882211803271),(32,74357719596934550942761128),(34,10920940922624901677063),(36,4685864846376405737503),(41,16979255381),(49,126035128835749417312296977),(50,127008291610825),(56,139102986444974),(57,139103456428220),(58,139102919524567),(61,9335165016312028504233),(72,4464575966839457521686),(74,3837386685926659776553),(75,1035937873914699881),(79,999920077851173065),(81,1540282755446136851),(83,11437373169107428777991),(84,92363272028190),(87,463918595274367017),(88,118210990170247),(92,117658348609669),(97,4685864841978359046152),(99,139102583947348),(100,1139528367697461300),(102,549710667369995835210221011076),(103,130855843766437),(104,117658213859381),(105,1026930677478531177),(107,139102516781257),(109,16980123831),(110,117660630065238),(111,954873081829687305),(113,116561185243166),(123,56826646987983072070380302455825514500),(124,106114214838281),(125,32038969482772916761501702),(126,7969952817076222886035),(128,11363464594523139973161),(130,139102986395829),(132,1040435979809628329),(133,8043708269824144621700),(134,8523368653936427344068),(135,6004316231099598000573751083728900),(137,792728653515522181),(138,1108012517295775942),(148,8744783610621226983590),(150,2150098843603716459575852614696964),(153,108203325431501441642864647),(155,12148162597),(156,252559716987521837668862312452),(165,572004986129735688),(167,9297771570875368898632),(168,1139547060535492693),(171,1134999473597915176),(173,117660696887349),(177,1108003719927685321),(178,69521204585161854402232454),(181,1139532214645030940),(184,107598382910852910686052425),(185,117660696887381),(186,136903425572948),(187,1697904892972613687),(188,12483674284),(189,66527433515093),(190,139102919237789),(191,1062963875161890992),(193,74357424264358147099312296),(194,118211393167543),(196,139102986346670),(198,2056441),(202,1139547607807819828),(203,153934379532305),(204,3088741),(205,1076487319165960318),(206,15237433991081509568534),(208,981902930092851401),(210,1107986125795221654),(216,9150611998933997396054),(218,9335034403677772824780),(220,8486484173537817460935),(225,106115355779241),(229,9335020892324705124484),(230,9076770979996205637767),(231,8228216230860037439622),(237,1139528916714799236),(241,9335034404227125969097),(243,1130522268155822230),(250,819742003734659205),(254,968382234062151812),(257,104465886920854),(261,1107989974220185750),(265,126035017979635242799349786),(277,9335115465172194959549),(278,127007486189744),(279,1108012517094449353),(305,1107991073731813526),(306,105015575683230),(313,1031443076219478163),(317,1035920281728655465),(318,108311694327940),(319,109411205955716),(320,116008275722372),(321,124804368744580),(323,1026930674659663941),(326,12953042997),(327,11953868503918762827780),(330,7969916788280344584325),(333,1031448572972146821),(338,954878033323925636),(340,71637267500358471861739718),(348,262474119257666047147497807878),(349,15053002578593220976646),(359,963883583378350214),(360,1035941177416278150),(361,1035945575462789254),(362,1035945575865442438),(365,106114952372276),(366,129756265054383),(370,1035953267077488745),(375,1139541012484046974),(379,314470019275912684101796749334),(382,9076798003793396162710),(384,15053020595190753755202),(386,112709740839044),(389,113809252466820),(392,120406322233476),(394,1040437629076996246),(396,99135754496000829826842632),(399,100617462030469),(401,1135037963283333292),(408,1540287703248609299),(418,1026930674659958889),(419,8449559153044570308740),(425,16711868617),(432,108202919607636519910301769),(443,9076694401208206639236),(452,1026913082138239049),(456,103366958029716177836752903),(459,999917878962077846),(462,118211393167510),(464,125908511531209),(465,16711868629),(468,138555311235258),(471,136905708183753),(475,126035128804232467466305562),(479,1040455773166313607),(482,8032676040055618502021884586524738),(485,8412670170691841892436),(489,586846752337617685906125824068),(495,105015844151468),(496,12953485438),(497,139101979771037),(513,7932955736241568268438),(518,15436906723),(530,139103590449316),(532,139102986346669),(533,1022632168259496368033604354070),(538,130857387475110),(540,13208364209366676987945),(553,122060556378313),(561,1639378441399271468),(568,4685864852973475381279),(569,1135037413527748780),(572,1648386740299874350),(576,74357461319989076585472166),(577,131407076245678),(589,1026913082473914473),(613,16712122569),(616,981897982156013608),(617,12618036865013211799574),(623,131407076188334),(625,2535558723118196651330077731618838),(626,127008761110703),(632,9076838540036319666348),(641,126454307012693),(642,1751936540138848260),(643,1396185707164516383),(644,1396163716931960851),(645,1787965337157812228),(646,981897982155661433),(647,1823994134176776196),(648,1842008532686258180),(649,959366236768223379),(650,126034501659974905484714052),(651,3547445),(652,79173293252617),(653,14499618272979467206722),(658,3547417),(660,3547423),(662,1040442027794571399),(663,1652857348336697348),(666,3481897),(667,1860038328989442086),(668,3547433),(669,1031430430090764457),(671,1819512527466643500),(672,1842030525603495980),(673,1040453574143418569),(676,2548009),(680,3547447),(681,999917878961578119),(686,206716307021865),(691,2576128491667288936085707345477676),(695,3481929),(696,3514697),(698,981897982156128310),(699,1026900988382969956),(701,153937466613768),(702,900800198816596040),(703,954843394345042004),(704,864771401797632064),(705,125357278396501),(706,7859218307238809895077),(707,126450682994752),(711,2924825),(713,1134987379439861884),(714,80273342496894),(715,963850593599782998),(717,127007486189734),(721,31133566412661804285370376),(722,3481959),(725,14905446628855839596585),(729,9076838540036319576233),(730,819735405523927094),(731,1035908187637710950),(735,8523395679932774531204),(740,125908377215112),(741,1117012568181407864),(744,9297983259302731743356),(745,1040455772025577638),(746,109960826789897),(749,3099395317541934088198),(753,86871888273438),(754,1071983720276615343),(759,127005338443912),(763,136349911810101),(769,1139536614974202029),(770,106114146697246),(779,13134568225872583925796),(784,815248301188522150),(785,9335020891778640822448),(786,2040021),(787,16980222128),(788,72241804197143180798927044),(789,16980304085),(791,139104060186781),(792,139104999669917),(794,1040432131183337631),(795,7969961830873688367239),(796,544994935452770340),(797,120960709157065),(801,1040457422299799716),(802,4685864854622742921247),(808,139100368961693),(815,125908847075529),(818,122609909473438),(820,126451958202433),(832,92367097438248),(837,125906229469331),(848,139102986444981),(849,15838355505),(853,16912425025),(855,122060556402895),(856,972894631594926281),(858,8117526769665899380904),(859,18858582120),(861,1116972980930379896),(863,9298185943824139755625),(868,1031444175731146949),(870,106114147065896),(878,92364681510952),(884,92367366332456),(889,138551351042169),(898,138546921807957),(900,869298644079460476),(902,105558821044254),(907,129756332417199),(908,3416421),(909,423386198426435592),(910,3383639),(911,139102986289309),(912,3383607),(913,571987391796207624),(914,120960977666261),(916,31133566520765789206003734),(919,972894631594893445),(920,100066162040855),(921,1067469668241670228),(922,139104798736604),(923,138546787123230),(924,1135043454063018049),(925,136347495432222),(928,3416405),(929,968378385771675798),(930,8523368657784919367830),(931,9076667382909313130665),(932,136352394838069),(933,9150553435095270719608),(934,16577429685),(935,106115489980583),(936,136905774579798),(937,16711876791),(938,139103590645948),(939,118211795820677),(940,12617949331),(941,106115624304809),(942,1139548159443738805),(943,14765711573),(944,8707899145068238733486),(946,12617998517),(948,139102986543292),(949,109964115484744),(950,92915712581717),(951,855784546259771542),(953,3383655),(954,107598235323386772274618404),(955,1139532766012637389),(956,1040442026653720711),(957,139104999612573),(959,130855844028613),(961,968374537145335958),(962,106114214838408),(963,19932323944),(964,1031448573777617060),(965,9076816018191838306482),(966,9335183040058936975532),(968,1031427681043259565),(969,139100905971886),(970,1387141674270367780),(971,12282405028),(972,2040039),(973,3514711),(976,9335160511064878760114),(977,8412616123095850721344),(978,125909249663172),(979,1135037963283595468),(980,36574064795469738422878230),(982,129756131041456),(984,16711139430),(985,12101519016052702871593),(987,103366375415972),(990,106115557138606),(991,139103590695076),(992,846776247694762153),(993,109961632456776),(994,12148162733),(995,92368641007625),(996,1117002668415320073),(997,11437445230550092947487),(998,279253416017051656),(999,19931512840),(1001,1031448573777313925),(1002,1135024764445753439),(1003,1108007568553975958),(1004,1400667318371532822),(1005,118761685950660),(1006,124807187701924),(1007,1026939476592099475),(1009,10920940906132697063462),(1010,12618144960200697258015),(1011,124825649627337670324174870),(1012,100066027806774),(1013,2040023),(1014,16712122581),(1015,9076770979996205965510),(1016,12617965749),(1017,14430150852),(1018,136905774579814),(1019,972895730301067411),(1020,9076798002144061571143),(1021,16711139400),(1022,92369446412328),(1023,118760746287240),(1024,2040009),(1028,139102986404021),(1029,136904567070889),(1030,981897982156251301),(1031,105565196853300),(1032,103366240837765),(1033,1035937876733272169),(1035,1135023662853726292),(1036,15235195044),(1037,15973556400),(1038,100063947726902),(1039,1040432131183132807),(1041,125906229543045),(1043,1040435979809603759),(1044,1040435979809628310),(1048,118760746303624),(1049,12953485397),(1050,139102718173394),(1052,1135011022027219100),(1055,2039991),(1056,139103590645924),(1059,108202698242202934377373737),(1062,981897982156210240),(1064,119860593524862),(1065,1396185707164639263),(1067,139104060407987),(1068,116561654906933),(1070,9298127387684947132540),(1071,1396146124343336982),(1072,14228357173),(1075,66527432982536),(1076,13134568226422474448964),(1079,120960709206212),(1080,108312969494662),(1082,968378385771700374),(1084,12953534641),(1085,9076838540036319576230),(1086,12617949235),(1087,8043748802220925706372),(1088,118760746303684),(1090,981902380337037398),(1091,7969961829224622252167),(1092,3837283095438514372616),(1093,106115154485405),(1094,89464348038150891455676424),(1095,999917878961037335),(1097,8523368657784785150088),(1098,8412688192243150422148),(1099,9076838540037124972679),(1101,9076667379610442629270),(1102,609133602681357536392912289938),(1104,68916815471344631917691080),(1106,1135006070667681844),(1108,93696436993080272397582358),(1110,7969930301278451204229),(1111,609136323133386549133479051398),(1112,972891882211819653),(1113,68916741666351189388239046),(1114,1396198901773951014),(1115,963857187447693335),(1117,14161453220),(1121,99135754586077220420763656),(1123,4990042280206309504225034221305990),(1124,129757876101316),(1125,1026920232789540996),(1126,120960977641668),(1127,125909249466541),(1128,129757876101284),(1129,9076770979996407218326),(1130,106115691372716),(1131,1135026966690889852),(1132,272378244514564324466885181462),(1135,1031445275242807497),(1136,69520245214845237038596230),(1137,16711852215),(1139,15839338672),(1140,1135026966892191868),(1142,1540278906820018231),(1143,569517707961677439213285941417),(1144,9224480049372071608498),(1145,108314513285254),(1147,100067638419510),(1149,122060556394697),(1151,13134550211474074664996),(1153,1031427681043259561),(1155,125906699329705),(1156,10470015061),(1157,224855832674310),(1159,4464580495730872451108),(1161,136349911810133),(1162,27918278760),(1163,1067452079008948356),(1164,74357461319975881103687815),(1166,135252212621462),(1167,1031443076219551945),(1168,1040450275608436869),(1169,106114214838436),(1172,1108012517094187174),(1173,1400686560898859058),(1175,118761551708365),(1177,13245217148622695071785),(1180,118761551667396),(1181,9076798002144061571207),(1183,153936527015953),(1184,206716306792489),(1186,1130525566757953671),(1188,9150337241971252297848),(1189,995412079304810628),(1191,16577372324),(1192,103366241140905),(1193,609136019684333936175377432744),(1194,113812943798447),(1196,1116998269227999352),(1197,136347831435329),(1198,136352327770232),(1199,136352394838101),(1200,136347495604288),(1201,1116962534965837909),(1204,106115086590006),(1208,5131974576753941799110387325239336),(1220,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715335,get4 s2715335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf200ac0150179 0x89c080420f87aa 0x846257892e8203 0x86609088190fa5) (w 0x87e25184af0729 0x88613f82810729 0x19e2112c5010b29 0x21e2113c67b00a6)) (q (w 0x1ef44a8423183be 0x8ee00986628473 0x24ea11ec3d90ebd 0xfbc49d423f87e6) (w 0x916009870e8487 0x1c4426683ad0dc5 0x5663e781588497 0x33a08ac2c90229))) (q (q (w 0x946406819b0696 0x13c17d83590bc1 0x2bc36942538086 0x986012838484bf) (w 0x9a648f8297068d 0x9d644d81df02f1 0x113c20583bf0cad 0x214213cc6d3012e)) (q (w 0xfcc1f786c9041e 0x46c2ca420f86d6 0x1b4c22782790cae 0xa061d086e284f3) (w 0xe6c1dc83390d91 0xa2e25c836b0b7e 0x12c41de81150d91 0x9e425c828b00ee)))) (q (q (q (w 0x106c012836b012e 0x46402a865680ef 0x21c337886704f3 0x24c1bf83d90c02) (w 0x1b4c1c0837f00ee 0x1b8c125836b0502 0xcec19e83968517 0xb7c13c866e854f)) (q (w 0x130c2e08571010e 0xf641cb86010556 0xa1403b828b041e 0x1b8c1b5838106fe) (w 0x1de12582810da6 0x1da107c0551119 0xe0203bc6e3073e 0xb243f74279804a))) (q (q (w 0xdac49742818972 0xf341bf428b873e 0x58a158c39f06d6 0xac442888950e9a) (w 0x49c092818b0516 0xe7c13c839f06d6 0x49e03b86e306d6 0x22520c5c409121d)) (q (w 0x11cc4734279804a 0x1c04172818a8517 0xac637c80ff0317 0xcf417c815d0869) (w 0x20341588543066e 0xa441bf83cd10fe 0x94142836b04f2 0x62c37c415d873e))))) (q (q (q (q (w 0x92c0ae86e28317 0x1b8c3ed812700ee 0x49e355869e80ef 0x1de371839f00ed) (w 0x5763ac813f0b29 0x9e60ec8747040a 0xb9410080f910cd 0x45c46a810904f2)) (q (w 0x3e604981190222 0x219c02a807f0bb5 0x62c30b813308c2 0x180404980ff0e02) (w 0x1c6407c86571116 0x130c2dd87730b7a 0x1dc37780130e26 0x7aa100c6f90496))) (q (q (w 0x9e60ec86350f7a 0x80413c80b91195 0x92c03b80f903b2 0x9e61d582728403) (w 0x81425083ab123d 0x1b4c13c8595007a 0xb430f857b00aa 0x80408f812111aa)) (q (w 0x76426185c30a4a 0x1dc37780f90cae 0x1652016c6e30496 0x139400d87bd0eb2) (w 0x47c090840b11aa 0x3e4016849b04f6 0x6e1f0824b03b2 0x9ec24d811f0629)))) (q (q (q (w 0xf607985e0805b 0x80c0958155009e 0x170c29c87f104d6 0x3fc32b802d0986) (w 0x1ef40ae402d87c2 0x45c46a876f0406 0x6c1f0802d0222 0x21f40fb401b8496)) (q (w 0x28426185c30aa2 0xd1429682e4805b 0x16543ad8249005a 0x1dc377824b0eb2) (w 0x45c08c801b0d0e 0xe3c1998478805b 0xc6c2ed82d906c2 0x1c040c584090c72))) (q (q (w 0xac00185ef0b5e 0x219c00a807f0086 0x1be405080ff0d82 0x170c29285510326) (w 0x130c2dd87730e3a 0x180412580770dde 0x46401687bd046a 0xe02001c01b0d0e)) (q (w 0xb9c175802b86de 0x11f421a859501f3 0xb943bc80110bde 0x8a40dd8003068a) (w 0x44408b802d0f7a 0xf8412586e30232 0x22c111812c8007 0x7e43ca81010102)))))) (q (q (q (q (q (w 0x460e985510a2e 0x1724464801d122d 0x130c369849b052e 0x1c0400885c31282) (w 0x1b04385866f0122 0x284009871301fe 0xf3446640118cae 0x220423382bf10a2)) (q (w 0x102c1d58297083e 0x9ec227849b0da6 0x2f2016c6570986 0x20614b83ab04a6) (w 0x284227849b0da6 0xb42e185250cae 0xdbc1d583808117 0x12c29784788123))) (q (q (w 0x54c0aa87a910be 0x25409882b50a12 0x284040404b8142 0xeac44040818dde) (w 0xcbc15c4095858e 0xecc080c38b071a 0x1064128849508c2 0x2541428291082a)) (q (w 0x1c2c0028027024a 0x109c37c82d701fe 0xecc0538100804f 0x94424b849508c2) (w 0x161414884150832 0x109c16b80ff050a 0x4740488594812b 0x741d587fe8123)))) (q (q (q (w 0x9c04a8091024a 0x28400987130e16 0x22c04086f90e32 0x14942de85bb0e3a) (w 0x4401685c30aa2 0x12a008c6570dde 0x1be400887010266 0x195c07f86c10102)) (q (w 0x170c29c85250aa2 0x22c01685bb0ee6 0x15443340118dde 0x28400886d3004f) (w 0xc377808b0cae 0x1dc371801b0d0e 0x1bbc00981270496 0x21e2001c24b00ee))) (q (q (w 0xfbc17e40118eca 0xb616188808037 0x22025c46f0f59 0x24e203bc87f057a) (w 0x13fc3374081853a 0x24627f865a8117 0x14c41cb87211169 0xd9c49540958556)) (q (w 0xe6a053c1d70a12 0x24cc216410180ee 0x32208ec409088e 0x32633683750fd6) (w 0x32606486250cc1 0x13341d682db0cc1 0x4ce11d88a4825b 0x9c20a9c5490a0d))))) (q (q (q (q (w 0x4b4335415d8462 0x45625c8114825b 0x142a0c5c4671191 0x242026c04d008e) (w 0x2322048c0c9025a 0x2b410441bb88d2 0x22920e9c4bd03c2 0x130404841d7906a)) (q (w 0x19ac1b581d68123 0xf7a048c39f0122 0xa3a0c3c215030e 0xb1c44b4017802e) (w 0x6b410641d78976 0x6b625d81450bca 0x7de0ec821503d5 0x1e60fb80791051))) (q (q (w 0x1e4258821b0fe1 0x1e60ec840b0976 0x102c0a288cf02f1 0x6440f741f780f2) (w 0x21ec08fc11f0842 0x102c25d807903ee 0x13f4377407983b2 0x13bc4a5841e83df)) (q (w 0x6b43c984650f1a 0x75c0a385d3007e 0x102c30181d90976 0x119413e841e835b) (w 0x7642058823035a 0x13f437141ad80f2 0x7be0f786ec83ef 0x47a100c4fd0b29)))) (q (q (q (w 0x246208fc1d90816 0x76420584bb028e 0x85627e86ba8413 0x165410dc593107e) (w 0x208c0d680790412 0x1e9400641ad83b2 0x874258836d0d92 0x10bc167803f041a)) (q (w 0x1394467817903b2 0x11ec25d81ad0816 0xc10a8592807f 0x9f2104c1470242) (w 0x822106c4230fa6 0x8341ba8465107e 0x1e401f8437028e 0x107c25d81ad0816))) (q (q (w 0x10dc0a3820d10e2 0x6b403c840b007e 0x484106403f8976 0x10cc218814704fe) (w 0x12ec0d680790816 0x12141d582f0828f 0xa6c14b827f083e 0x6b40a3803f03ae)) (q (w 0x225a01fc0790816 0x220a3c4bb059a 0x6b613e82a108f6 0xc140cd84650435) (w 0x6b4211841f0242 0x51408f81790f16 0x76425d84370862 0x102c01f814700f2))))))) (q (q (q (q (q (q (w 0x243c584f0828b 0x9fc09084230542 0x1e40ec84bb023e 0x514164840b028e) (w 0xdc43d0403f807e 0x23543de879080f3 0x51605a881e823f 0x6b636f80530dd5)) (q (w 0x75e1e683d509a1 0x172a0ddc2970375 0x7ea104c3cd07aa 0x8361af80a10fb2) (w 0x12ec01d81a70291 0xee21884350682 0x27a0a4c2330f81 0xeac358409f87aa))) (q (q (w 0x86e1b88242842b 0x47a016c3a50059 0x1124461411f84ba 0x88e23b82f6843b) (w 0x1bfa107c447041d 0x1bda118c6d10886 0x188211dc6ff087a 0x42412d88d50386)) (q (w 0x23c33641098282 0x49e37981268487 0x1020c5c2930315 0x1062468433033e) (w 0xf120cfc1191245 0x1c02124c2850a16 0x13f4382424b89fa 0x2242ff425180a6)))) (q (q (q (w 0x1aac029869d01e2 0x1952128c05304a2 0x1e9a129c6f70896 0xd341a0426b8efe) (w 0x1b44227865484f3 0x25c27e823084f7 0x19414981a0812f 0x242a032c02d022a)) (q (w 0x242a04ec0bd013a 0x812023c09d008e 0x944348409d91aa 0x1020d0c69b0d1e) (w 0x10c40908119054a 0x2324468840b0972 0xa3e33486fc8083 0xa463f580130dcd))) (q (q (w 0xb42149c3f30d5d 0x10144a28395069e 0xa76253849d0606 0x3c434a8291051d) (w 0xa460098654851f 0x90a150c83f0d09 0x1b8421f86f71016 0x1e6437f876d0da2)) (q (w 0x1bb432a86e11002 0x1b42121c7eb0c4a 0xc9445942a59002 0x1fac37642b185e2) (w 0x90e1528243015e 0xa8412187990dfd 0x2c13982d28487 0x164c14d866c84e7))))) (q (q (q (q (w 0x235c2ff82c1010e 0x247c1e683d90956 0xeac32f808104e6 0x90c38782510dc2) (w 0xf3446f40818dda 0x109c040427386da 0xe3c27d87128103 0x16ec0bb871d0fce)) (q (w 0xaac040823b0986 0x90c38780a1084e 0x10c41840818dda 0x1b841d580a110ce) (w 0x1c3c213823b04a2 0x23a417842a18486 0x204150829704e6 0x1c3c12886e10756))) (q (q (w 0x44a040c6ed0486 0x944387411380b6 0x46c0b442a18486 0xa9641c874e8237) (w 0x9ea15cc0650dd9 0xdb447842c586ae 0x5e446b81df09ba 0x102c25d84e5045e)) (q (w 0x235a0ddc18b0376 0xb1413983ab021a 0xa8437082970316 0x111437f827b04a6) (w 0x111437f82b90caa 0x43632a825304f6 0x6ec37082a10571 0x67429881548377)))) (q (q (q (w 0x4ac17a83e50086 0x166c1a5847b0076 0x67613988d68077 0x62c07f80a10076) (w 0xa843708643052e 0x6ec34280650dda 0xee205810d0caa 0xa84370818b0339)) (q (w 0xec16182bf0dda 0x1960ec87828077 0xaea0c5c0f10d21 0xc64170419d9216) (w 0x16bc2d8851b009a 0xa7c1c2404d88f2 0x196c04580c88377 0x22b2045c4c1025a))) (q (q (w 0x743c440c980b6 0x46a096c4ab068e 0x203c335411b80b6 0x24433088330116) (w 0x19ac33781330cde 0x144433408b8116 0x16ec45485368123 0x4ce05085c30aa2)) (q (w 0x1b9a008c2370021 0x8ac27641df887a 0x94e3de808a8457 0x1b940d885b303bd) (w 0x1cc2148105093a 0x130411b875d0eaa 0x77e043808a8363 0xf5c07885f50362)))))) (q (q (q (q (q (w 0x1b1a0d8c1730daa 0x221423f80911036 0x1d7427984d908d6 0x17d4043808b046e) (w 0x26407985d901e2 0x36c33d80ed0c2a 0x1b541eb8071037e 0x23ba038c1b102e6)) (q (w 0x1c40f7417386ae 0x130c0cc81708363 0x3760d880dc8333 0x164a0f7c2370115) (w 0x67c0b480370d16 0x46429d81c30432 0x3e42c941c38026 0x4f423e805b086a))) (q (q (w 0x7243bc82390bde 0x20207cc23b0d7e 0xa2a11bc013070e 0x12840e4819f042a) (w 0x1a140ec8149013a 0x8de00986ff046e 0x3643848067035d 0x13dc294875b0392)) (q (w 0x1f9446c859108ea 0x24c2e8861d0faa 0x52438988d50406 0x8c41c381d9063e) (w 0x102411b86d1055e 0x4c37f81c30dee 0x13ec1b2804c80cf 0xe3c1c683310666)))) (q (q (q (w 0x5dc38e87e70ae2 0x130c09a85bb0b82 0x19c34280a10052 0x8dc3688231055e) (w 0x4c35e87070dfe 0xe1c07687d48053 0x3e4261404d8026 0x36609e823880cf)) (q (w 0x28c01880150271 0x53435e838f0a6e 0x13438e80a1084e 0x16ec29282390326) (w 0x42434280670b86 0x5600980d9033e 0x19c3d481330e25 0x28409586ff01f2))) (q (q (w 0x70c00a80290026 0x1a1409d82388063 0x4c00a80290062 0xa647482f2802b) (w 0xc634287bd0fe1 0xc042ed836509a5 0x11447f85110636 0x16ec29c87190e3a)) (q (w 0x130c11185c30b7a 0x1c1c37b84090c72 0x1540a740458d7a 0x103c1ba88670086) (w 0x2140f680ff008a 0x80c389809300fe 0x222c2ff81d906ea 0x103c0a7404d8d0a))))) (q (q (q (q (w 0x15405d8713008a 0x170c29c81550086 0x2140f680ff0986 0x222c2ff837500fe) (w 0x209c37f804d0256 0x434342825d03b2 0x3f2018c0310caa 0x90c38740458756)) (q (w 0x1fca018c031009b 0x76442e81ed004a 0x1bb425e891d0dda 0x1fe2018c6850062) (w 0xa1400482df07e6 0x8441bf8381079a 0x1d5c3688055073e 0x1202033c4af0946))) (q (q (w 0x1b443d987090556 0xe04397828511e6 0x28e1e680090802 0x15ec2ef80e90c39) (w 0xeac3688055127e 0xe0a051c0a306fe 0x1bfc05183d5053e 0x2840fc812b0262)) (q (w 0x74437b80670dda 0x15c42e185250aa2 0x7742c984c30b82 0x86425184ad095e) (w 0x1b42033c1dd0b26 0x23b41558029004e 0x2842ae85bb0e3a 0xdac1dd83790dda)))) (q (q (q (w 0x10041c0402786ba 0x7401286f7004e 0x9e03381ed1046 0x23c2014c787041d) (w 0x7ac11484b90752 0x2ee05088668147 0x1bfc05180d98dda 0x11436880550052)) (q (w 0x9c2c988cb06de 0x43403381ed01fe 0x2222013c6550062 0x1b22051c1590d46) (w 0x187406284b9115e 0x28404c85130dda 0xa437f80a30126 0x1b44142841d0836))) (q (q (w 0x164c1b780450706 0x7b407f81f31046 0x1954018810d00ce 0x21bc06c4045804e) (w 0x7b402288cb004a 0x1954018810d00ce 0x1ad43684045804e 0x434033804500aa)) (q (w 0x9e01386550062 0x11610d823f0019 0x1c8c02185c91195 0x1c4c00280b10c3a) (w 0x12e437f81310946 0x4dc01440438caa 0x12e437f80430da2 0x43401886550946)))))))) (q (q (q (q (q (q (q (w 0x24bc0224029804e 0xdac013839f0052 0x13c07985de804f 0x15742e18525017a) (w 0x20437f803b0dee 0x9c37680a10caa 0x15405d40298062 0x43432a80290da2)) (q (w 0x9e01880270dda 0x13540ea82550425 0xee1ea81ba8053 0x10e37682a10dc1) (w 0x13341d6876b0d89 0xb0417840679002 0x28e47987da8103 0x46c064811308e5))) (q (q (w 0xd5c06d81c911ce 0x80c15282748177 0x31646a84bd10ea 0x20e412382170305) (w 0x3660ae89528193 0xe941ab83931161 0x31606d80f1018a 0x239a074c32b08e5)) (q (w 0xb0c45840f984de 0x61424184908213 0xfcc1a0410d86ae 0x31447d4113857a) (w 0x31606d819101d2 0x31406481210f2d 0x36c06c80f90322 0xd5c08480f1097a)))) (q (q (q (w 0x432062c3a50176 0x31412d825d10f2 0x3161ab83a50212 0x7da025c1c70095) (w 0x36c02180dd04a2 0xfe206cc0c50193 0x36404fc09f01da 0x3660628303060e)) (q (w 0xeac00483cd0709 0xafc44041098532 0x124413688e0821b 0xd5c19d80ed0172) (w 0x42408680bb000a 0xeac45883ab0532 0x31406c80c906ae 0x17d412885f28173))) (q (q (w 0x31628688d68177 0x13f430040d981b6 0x4360ec88ca8213 0x172401b80350405) (w 0x1f14086830b11aa 0x77c1d581d901fa 0x1f2086c0f10212 0x32c13881e103fe)) (q (w 0x5bc0c8830b0252 0xbe423980570472 0xcec229829706f6 0x2554116833d0c52) (w 0x4340e4881b11ce 0xeac078835701b6 0x77a03ec0ed01b2 0x32e07885ff002a))))) (q (q (q (q (w 0x17fc065803103bd 0x3c406d81f300fa 0xf3439240318192 0x37406480310756) (w 0x9fc17840318172 0x1f605a80ad03fa 0x1da065c2010b25 0xe9405687f70036)) (q (w 0xe7400640d9897a 0x12f41d280b50436 0x36c06c80ca821b 0xc605c8031021a) (w 0x221c25780b50e85 0x11bc3b040cb874a 0x96c46a825d10f2 0xc0c1ab80cb01b3))) (q (q (w 0x81c18180d88197 0x32c18281e1015a 0x32e25e8357084e 0x36606d824b0dfd) (w 0x12bc13e80370805 0x1d1401688930fee 0x12c46a80d90586 0xc12016c3a506ae)) (q (w 0x32c01680b5015a 0xb404f80c8805b 0x2e40188303060e 0x1b4427e86d2805b) (w 0xb601680db0063 0x1bb40218015004d 0x9e0098070802b 0x1b8a025c0130dc9)))) (q (q (q (w 0x14c2fa407189fe 0x974413409f8be6 0x32604385fe8173 0x11ca03ec07d0e89) (w 0x28c04540cb8322 0x3660f5808a8147 0x22da025c04b0ded 0x98445d410d8142)) (q (w 0x37c05e411b86fe 0x486033868c81bf 0x137c0d1816d0515 0x4a61ab88b30f4e) (w 0x22a099c3ef09a1 0x1f1c38d4135846a 0xabc1f680a501e6 0xe8c31f86050c96))) (q (q (w 0x19c3cc864f11c6 0x1b3432440a58cae 0x1b241be40a5814a 0x12d41b58162826f) (w 0x52604c80908273 0x195c32584fd0521 0x55a0a7c0a50ca6 0x1ff4324865701ae)) (q (w 0x35e07880a50ca6 0x75c06b813308a5 0x53c07887fd0c92 0xbe42a9805e81af) (w 0x3cc1f982bd1162 0xd5c0a783a501ae 0x204c08a80d281af 0x195427f865681a7)))))) (q (q (q (q (q (w 0x294320864b0026 0xd543bb40a58fd6 0x2943408652822b 0x119436488c88267) (w 0xe2440980d312e2 0x26449f86b70892 0x191c07980a90b9a 0x36c03a80d70c7e)) (q (w 0x190432b84fd0caa 0x2a605286530266 0xe7c32485010db9 0x195c05286530152) (w 0x1ba432a80130c96 0x22a052c0a50ca6 0x44404540a983ba 0x35e0f4808a81a7))) (q (q (w 0x22a088c1ed0115 0x8cc04541338416 0x55e0f8808a829f 0x22a08bc1170115) (w 0x464045415983b2 0x48e0f281228233 0x22a0aec2410115 0x2044045416d8f6e)) (q (w 0x5de3e2808a82df 0x22a0c1c7930115 0x69404541858fe2 0x64e3ee808a8323) (w 0x22a07ec0fd0115 0x1d74045419f8ef6 0x6be411808a834b 0x22a0bec17d0115)))) (q (q (q (w 0x240c04541bb8ca2 0x71e350808a8387 0x22a0eac94f0115 0xa6c04541d7920e) (w 0x1ee03d808a83b3 0x22a082c1050115 0x86404541898312 0x77e3ac808a83bb)) (q (w 0x22a01fc03f0115 0x98c045411f823e 0x106020808a83c3 0x4b2032c0650115) (w 0x54045412d83ca 0x46008808a802b 0x9a20f4c8090115 0x79447b41eb83ca))) (q (q (w 0x22e08d808a83cb 0x1b7a08dc0dd0dd5 0xeb436a417582ea 0x224a0f6c4cd011e) (w 0xdac09b41f1874a 0xfcc1044137873e 0x7f639c871083ef 0x1a120e5c1cb0b25)) (q (w 0x6c08041ff903a 0x4061d28045016e 0x80e1b583a506fd 0x17dc06480870211) (w 0x3d40e488e68213 0x20c402e80d90196 0xfcc0558109043e 0xe941ec80770272))))) (q (q (q (q (w 0xf34007839d0742 0x3f410183d707aa 0xe941ec81390212 0xf5c1ea83cd001e) (w 0xd4418405d8406 0xaf41ce805d016e 0xdac0b184bd074a 0xdac397830a806b)) (q (w 0x1741d280350162 0xd40628208806b 0xf5c1e683d506a6 0xf6c03b40358406) (w 0x2a4080405d879e 0xa82055c4a3095e 0x2ec2fe40b180a6 0x3160d886ea8177))) (q (q (w 0x247a07ec2971101 0x4b448f41018942 0x172414b81730213 0x8bc00e810a825b) (w 0x49a085c40b0c86 0xf5c080810b025a 0x3f42e4827307aa 0xa5c02d81088203)) (q (w 0x40601a81008213 0x33c091815f1035 0xb5417481090676 0xd407e829702ca) (w 0x33c15f8208819f 0x2572067c10101fa 0x190c212870f025a 0xd40808297019e)))) (q (q (q (w 0x15c2e440cf9002 0xe14067800503d6 0xd2c0404005852e 0x9fc4404081801a) (w 0xe2015c2970056 0x1cba040c08106a2 0xaa067c1d90956 0x1406782970102)) (q (w 0x1cc4086867a800b 0xeac13980048057 0x20600980dc800b 0x1baa067c7170305) (w 0xfc02040fd8026 0x101414e81b88083 0x872080c4a7072a 0x13ca084c2e3065a))) (q (q (w 0xf6c3b4410b82ba 0x129c1fd8394821b 0x48e27684f3093a 0x4b61d2807503c5) (w 0x4b41a482bd0551 0x7d209cc035074a 0x218403d4007800e 0x1ec02f82f880f7)) (q (w 0x4e4005837302c6 0x3b4078800703b6 0xaf41a4839d01e6 0xd40f9846b025a) (w 0x139c115400b874a 0xaf41a4863b0246 0x13ca02fc00b074a 0x17c09683db01f2))))))) (q (q (q (q (q (q (w 0x17e013800b8016 0x2c02f80670359 0x2c07e405f85ae 0xf5c0d2849d0992) (w 0x2c013805f0756 0x2c009815a80bf 0x4c068400b80be 0xf5c078837f06d6)) (q (w 0x17c1cf802680bf 0x17c1d6839f01fa 0x17e3f586f4804f 0x9c03dc08f0dbd) (w 0x3c4043809e81a3 0x34606880270fd6 0x218207cc02701c5 0x214c371412381ca))) (q (q (w 0x130c2e1855101f2 0x34601380d10892 0x34427087330c5d 0x23c0138861004e) (w 0x9e005802710b2 0x34600981ed0dd5 0xf2a07cc3ef0b95 0x1b1422780a503ae)) (q (w 0x1adc07980de825b 0x31c3f586df025a 0x31e005802703de 0x31e063809901c5) (w 0x20d41d680130189 0xf5c0d284a70c56 0x402062c0c7004e 0x129c24e83f30502)))) (q (q (q (w 0x8840e781e6818f 0x114004800f04fe 0x127425380c708d6 0x2c0f981a509e6) (w 0x11603a802703de 0x2dc06640c787f6 0x2de0068009001e 0x9c05481ef01b1)) (q (w 0xb2c10f80d8819b 0x9c0f780cd0616 0x1141ed80c7016e 0x3360f9800b00ea) (w 0x1c15380110921 0x31c05b834d019a 0x1d4013800b03e6 0x2e076804507b6))) (q (q (w 0x2c0138401038d 0x46044809e8017 0x3141ba800b01e2 0x63431880108017) (w 0x4631280130daa 0x4600880130235 0x1b52013c0810359 0x17d408d86250112)) (q (w 0x440ae8013008b 0x4600980dd01a2 0x5c2040c1c30149 0x94433d409f887e) (w 0x5a405240b78cf2 0x31e0e480a4818b 0x5ea066c1190149 0x1e1405240d1888a))))) (q (q (q (q (w 0xf74236810a81bf 0x4061ee890881c7 0x16d208cc2250b01 0x164a096c0db0016) (w 0x72c2cb41398026 0x4b408c41398272 0x1fac2e541198b26 0xc4409c81b50232)) (q (w 0x46618583050b26 0x42a089c3490225 0x56404e410b87ba 0x4b601a8622813b) (w 0x33a09cc2770339 0x112408440cf89d2 0x2c421f84e28213 0x714052415b8512))) (q (q (w 0x34e06980a482bf 0x2920b1c1bd0149 0x45c052405780ae 0x4ee09d80a4822f) (w 0x29209ec13d0149 0x50405241438286 0x16e02d80a48283 0x29209fc13f0149)) (q (w 0x59c052416182c2 0x4960a68124814b 0x1aec08cc2010231 0x5960668422829b) (w 0x1312048c0930121 0x53413e83810942 0x24c1d6814c8127 0x24c047857e8127)))) (q (q (q (w 0x2bc41f85b48127 0x1e642db88010afa 0x59e050815a829b 0x59441f85770b6a) (w 0x9f4400857d029a 0x1e642db80930506 0xc8c0c781608127 0x53623a812b0916)) (q (w 0x1aec04986250afd 0x24c3f585968127 0x46608c80938d76 0x5a612180150e1d) (w 0x7600e81d30231 0x1a5a0b8c35703e1 0x5e20b9c70300ce 0x3e20afc15f02c6))) (q (q (w 0x69c21d40f987e6 0x5ee46388d282f3 0x24a0c6c2a30fb5 0x5ea049c3770c6e) (w 0x504052417b86d6 0x8140c38160831f 0x5fe19a817e830f 0x53c129813b0139)) (q (w 0x15c09f80de833b 0x37e069816080af 0x4620d3c13d1251 0x26004800d001e) (w 0x42a006c3db079e 0x1404007c909011e 0x6b628086e308ca 0x27c300845f0215)))))) (q (q (q (q (q (w 0x16f438c808f0112 0x1be428087010986 0x6c628086d3068a 0x101c24583d30921) (w 0x11f40d38163086a 0x5f417741b5827a 0x140404789090216 0x3d40ae81e88373)) (q (w 0x23c0c4806d00d6 0xd3423d82c90682 0x4c06e81b907e6 0x145448a406b84ce) (w 0xd341e1848908be 0xf6c1e7800d0336 0xa1c1a281b100d6 0x3a035c5010df2))) (q (q (w 0x1d431d885108d6 0x374371806b074a 0x40428081ad0026 0x19e2007c5010dc6) (w 0x1ae347800b01b6 0x1d5400cc0890031 0x2132036c00f00d6 0x1cd442b831700f2)) (q (w 0x16b422f818108c6 0x1c64023809f0eea 0x130c2e185bd0a4a 0x110c34484e10ce2) (w 0x6408640478812 0x12f40ac8079109a 0x1ac00980dd008e 0x117c0cc4047801e)))) (q (q (q (w 0x11c1a6847f0912 0x624036840d0d26 0x1a3434a8443011e 0x9e2023c00f00d6) (w 0x1440d5821d0556 0x167c2e7857104e2 0xfcc23f809f01e6 0x13cc33e857508be)) (q (w 0x13640df8755021a 0x7940d2818903de 0x2c06d86770cfe 0x1ac00980dd008e) (w 0x64c3df4047801e 0x5aa036c0cd019e 0x3c03580798112 0xe52080c047019f))) (q (q (w 0x36c3f4416b82fe 0xf74080817f8016 0x11e007806b008e 0x406007808f00d5) (w 0x4e2020c4650081 0x42410e8867005e 0x15426185c10ae2 0x1a4c3d18449036a)) (q (w 0x4040c4847d0082 0x109c007806b0d1a 0x4c06e80470972 0xb240bc8340805f) (w 0x4342ba83f3069a 0x7bc25284d908fa 0x36c0f281a50312 0x3c035802f0016))))) (q (q (q (q (w 0x4c06e80470972 0xf740bf8078805f 0xbe007806b005e 0x213408681010031) (w 0x18ec03a800f00d6 0xbc00980dd074a 0x2c06d89688033 0x66007806b0032)) (q (w 0x641ee817f019e 0x374315800f00d6 0x8c07b400f8026 0x8e00781268033) (w 0x25a017c16f00c1 0x205c3714041801e 0x3c0184047801e 0x1e600781fe8063))) (q (q (w 0x25e30e81490bbd 0x25a067c4fd1211 0xc400780ed01e6 0x25e01180790082) (w 0x3b430f81490079 0x104018809709fa 0x32201ec0790046 0x25e011800f01e2)) (q (w 0x25c27e828d0045 0x3260448046812f 0x8c00780f10bfe 0x5b406988d481ef) (w 0x34e063819d04e2 0x24403281cd02f5 0x177c07b836b073e 0x3c00a84bd01e6)))) (q (q (q (w 0x25c01e80410062 0x32430040418046 0x10427e802301e2 0xdd400181108123) (w 0x56402084fd0122 0x1afa01ec03d012e 0x4ac35b8161019a 0x14404c8723127e)) (q (w 0x63c0a2802e8083 0x1043428159033a 0x12e430e80f30bbe 0x3c389801501da) (w 0x8c063803d0062 0x50c030402f812e 0x5940628161003e 0x27200fc40b019a))) (q (q (w 0x1a1c25d814101be 0x178400f83450292 0x13f4076861f01e6 0xf401880c7005e) (w 0x28a00fc023012e 0x2e40a2839f04a6 0x1b8401e8159002a 0x25c07885ff0112)) (q (w 0x1e2017c00f0046 0x1cdc2ef802f0292 0x8c133800f01e6 0xbe018801f089e) (w 0x94c484800302d9 0x52434381590172 0x3b4079861f0bc2 0x113c01784fd01e2))))))))) (q (q (q (q (q (q (q (w 0xc401e8097003e 0x33c07b401f8046 0xbe01180f1008e 0x16c08c825303bd) (w 0x58406280370352 0xd5c06384910006 0x8c007801509fa 0xbc01a8375012e)) (q (w 0x14644334015803e 0x1be4050844b01e6 0x5a401684fd00f2 0xd406e8015000a) (w 0x7c16b8097005e 0x192007c00f0046 0x29200ac13f016a 0xa5200fc163027a))) (q (q (w 0xa4c00440238726 0x1a0a016c11500ea 0x4da017c00b01b6 0x22018c3ef07e6) (w 0xde1d2839d0036 0xb201ec7490d35 0x1061cf83d70062 0xf40fe862b00f5)) (q (w 0x189c03b812c808f 0xac2028c3a500ea 0x2202dc8fb00ba 0xc61f9803107aa) (w 0x1baa023c7eb008d 0x1a6a030c047048a 0x256c030406581e2 0x3041db403d807a)))) (q (q (q (w 0x13fc122406187d2 0x19203dc69b00f3 0x44376406589fe 0x25e12f87008123) (w 0xf204ec7510995 0x23c02386d50c4a 0x11e02380108147 0xabc02481230c25)) (q (w 0x19c05187990db2 0x20fc33c86e3007a 0x12601e84cd075a 0xf402486250d1d) (w 0xf641bf4049811e 0x128427f80870c02 0x12401e83ad0fda 0x124023824300e2))) (q (q (w 0x44121403d807a 0xf6047803c808f 0x1aa024c3ed0e35 0x39c30f405380a6) (w 0xbc401c82d480d7 0xf6007803c8073 0x17e434a80e50c31 0xe7c1eb802c80e3)) (q (w 0x21e0a38118805b 0x2406583f302d5 0x1bfc14785f88013 0x2cc25e8036811f) (w 0x28e0d18482806f 0x10400783a30e1d 0xf406688408083 0x1c3c02080fc814b))))) (q (q (q (q (w 0x42059c243001e 0x1a6a020c0b30082 0x3c38840b3801e 0xd941e380608173) (w 0x2a6054811080c3 0x30601e81d50fad 0x582054c03d0151 0x31c0ee80c51292)) (q (w 0x1a6c01e80cd0152 0x3c4ad80408153 0x2a600780a9018b 0xe7c3eb801b0061) (w 0x3c11e85fc8037 0x1a415980328063 0x214087852b0a0a 0x15342a7853500fe))) (q (q (w 0x186c2ee80990a0e 0x7cc00080ed01e6 0xf4223813100aa 0x1c4436784ff0d36) (w 0x140548041081e 0xc600786eb0062 0x1bf4140820906fd 0x1bac1b5839f0062)) (q (w 0x9640614031801e 0x10427f873b0067 0x1b3c054803100aa 0x3c388800f000a) (w 0x2b405a81188063 0x12f41cf801b031a 0x3c01886830dd6 0x3b40a5861a8037)))) (q (q (q (w 0xabc05480550083 0x1bf400286cf0036 0x1a0c062869b007e 0x1c4401e8031001e) (w 0x10aa002c625001e 0x4d40ab401b8e42 0x242018c03d019a 0x3c36f40698162)) (q (w 0x341a6806c810b 0x35a036c03d014a 0xf40884091807a 0x2a601e8132814b) (w 0x53a058c03d01b1 0xf40ab40b5807a 0x31601e81588187 0x94a064c03d02b9))) (q (q (w 0xf40bb40cb807a 0x35e01e8182819f 0x64206cc03d0309 0xf40d740db807a) (w 0x37e01e817c81bb 0x67a072c03d0329 0xf40dd40f7807a 0x40601e81d481fb)) (q (w 0x622082c03d0209 0xf40ef4109807a 0x44601e811e821f 0xfa08fc03d03c1) (w 0xf4045403f807a 0x48e01e81348117 0x332055c03d0155 0xf408540cd807a)))))) (q (q (q (q (q (w 0x38e01e80e28217 0x20208bc03d022d 0xf40694081807a 0x5601e801481a7) (w 0x1c3a01ec03d0339 0x1b63f5806d001e 0x3c36f81510e1d 0x2e427f87eb000a)) (q (w 0x4402141278fd6 0x404263412b800a 0x4aa099c0cd025b 0x1c4209ac12709fe) (w 0x20c12441378266 0x152c1788741011a 0x7ec15582b5056e 0x20e1af80a1041a))) (q (q (w 0x1804041824d00d5 0x1fd438581310112 0xec4265809d0dc6 0x4ac00283570e22) (w 0x25c377406b826e 0x4dc03587110f32 0x4093800f026a 0x3c36f896100d7)) (q (w 0x1c32041c7eb000a 0xd7c099813108e2 0x1434781a10d22 0x25e48986de811b) (w 0xc600281330062 0x1b7c1af84711311 0x3c16b80670dd6 0x2bc367409d800a)))) (q (q (q (w 0x54c30a412b8dd6 0x2bc07f80ed041e 0x4ac26380670202 0x2340188131013a) (w 0x2360358083001e 0x27634a87990341 0x5d404480f10175 0x48c05840bb800a)) (q (w 0x128c04485f901ff 0x27405d8799098e 0x3c002808d02ea 0x1c42046c06b0106) (w 0x1a7c01880af00ce 0x1ac04686ef001e 0x1ec438840318106 0xc6007808d0062))) (q (q (w 0xc43f5800f0d05 0x22407f85ea80d7 0x13fc33884c70946 0x89c05b86850d06) (w 0xc4002867900d6 0xa2018c0310d0e 0x1fac37e4029817e 0x127c09d818680d7)) (q (w 0x1437087bf01ae 0xc404080cd018a 0x20c03680688107 0x1a6099800f12b6) (w 0x31c065813b02c1 0xf43f580b280db 0x1a40188081097a 0x4cc03681a08107))))) (q (q (q (q (w 0xc404080cd000a 0x1c42034c08300d2 0xc401f870101a2 0xfe002808500d2) (w 0x49c00280270085 0xfc08d402789fe 0xc441f8127004e 0x2a406e874a804f)) (q (w 0x1a6c3758111097a 0x9c01880c5001e 0x3c4af86de807f 0x1401f83870342) (w 0x16018883f004e 0x47a013c1170149 0x540138119015a 0x30a018c4bd018a))) (q (q (w 0xf4058403f822e 0x46201ec0c5097a 0x1c8a01fc10f007e 0x33c09240438262) (w 0x1ca40a688d880d3 0x141578409087e 0x12e002804a80db 0xb41d2835700b5)) (q (w 0x34082405b800a 0x14402d815f07e6 0x1b94007805e80b7 0x3f4010812480bf) (w 0x17e002805e8043 0x13fc02f83870095 0x18942c186d68097 0x3c37a804b0d26)))) (q (q (q (w 0x13a416e404b800a 0x35c0e080d7001a 0x20604a85a280bf 0x20e05a826504e1) (w 0x141b587df1139 0xde08a8036810b 0x1f43fb84ab010d 0xd5c1d289210586)) (q (w 0xdfc1e688a080fb 0x141cf836b0502 0x27c2c7893e810f 0x69c07786fd0bba) (w 0x1c7c039849d08be 0xf7406480f70216 0x1343f5805b0d9e 0x26431586df1226))) (q (q (w 0x25a039c04d0fd6 0x186c1fa80e7005a 0x23602687eb00e6 0x3241f180f911f5) (w 0x2ac058409587ba 0x14204fc04d021a 0x3d404f80d70382 0x2c0f98353012a)) (q (w 0x12a4058409f809a 0x16aa054c0c901ee 0x1fc28780fb0052 0x211c08381b30566) (w 0x14d42d2820f0fc6 0x1f2c098854b0a9a 0x5d436d86c50be6 0xa612781f30002))))))) (q (q (q (q (q (q (w 0x1e6402a8043011d 0xa404485fd0be2 0x2a406a809f0c56 0x44a014c04d011a) (w 0x2c407080d708fe 0x3402e839d043e 0xe9430d83f511f6 0x184a02ec04d06a6)) (q (w 0x1fe026862b0bc6 0x175c0db80810fc5 0xe9c098805501d6 0xfd436f81750d8a) (w 0x1f34447811c8103 0x1f0c14485030262 0x1e641d380eb0baa 0xfd401680811226))) (q (q (w 0x2a4014805d00fe 0x134025824f011a 0x39434d4029801e 0x134005802900ff) (w 0xc4341400b801e 0x422014c2670fd6 0x12f41ce800d01b6 0xbcc0128090801b)) (q (w 0x1d41ab810d00ee 0x8c07c4031874a 0x164018805f11f6 0x25407a800d0e96) (w 0x3140268353074a 0x341fa8036801b 0x1341a983a50d06 0x37c0828020801b)))) (q (q (q (w 0x141ee80c901c6 0x1d4c3f486788043 0x18ac011c097074e 0x86014804d0042) (w 0xfd4073802d0045 0x32010c04d0042 0x360268353005e 0x8403f87eb005d)) (q (w 0x2e007804d0016 0x3d437e806f02e1 0x14404a844101aa 0x1fac017805b00ba) (w 0x39c04b4021809a 0x1cc37e861b010e 0x84367844d087e 0x740c340218fd6))) (q (q (w 0x1bf406b801f0282 0x113421f80d9002a 0x1a0c36780c5097a 0x2c3f58021001a) (w 0x3c025804d0022 0xd44b186de8017 0x4627f800a801b 0x21425180271129)) (q (w 0xdac1cf875f03ee 0x25c00280ed03e6 0x1c060401581e2 0x1f6c44a81f7004a) (w 0x7cc1b5839f06fe 0xcb409c4007800a 0x4bc290856f05be 0x1c8c05e80431112))))) (q (q (q (q (w 0x1b7c144809900aa 0x1a6c00a861b000e 0x2c00686cf0022 0x1a6c076800f0096) (w 0x1e3f5800f0022 0x3600780650015 0x2200ac035012d 0x22c01d826f079a)) (q (w 0xe7c3ef80930162 0x13fc34d809706d6 0x31425e800d002a 0x2c270800f0d06) (w 0x1e3f58005000e 0x11ec04b82090ebd 0x54367843f00d6 0x138406380830646))) (q (q (w 0x2600284ff0d36 0x2422680150d9d 0x1b3c03e806a8013 0x1a6c01e844d0882) (w 0x2562004c00909fe 0x3c006800901da 0x1fac003804b0016 0x1c008818a800f)) (q (w 0x132003c007008a 0x199422940098026 0xd5c24980e908e6 0x3cc3e4400b800a) (w 0x7cc041800b0066 0x31c00484e1070e 0x3b430d80890dbe 0xfa006c0f10bfa)))) (q (q (q (w 0x3b402b800b016a 0xabc020400b818e 0x1bf400586cf0f92 0x1a0c07980d30976) (w 0x17f404486df001a 0x1384008869b01e2 0x1c1c3800f0012 0x55400b88fe8013)) (q (w 0x14fc2b2850f020e 0x3c03c400b8a82 0x13c019400d800e 0x1a0c00380f30bba) (w 0x24006869b0c36 0x3434d80ed001e 0x1a4052400d801e 0x1b7c1d5872f000a))) (q (q (w 0xd7407885fd0112 0x65c28e871d0716 0x31403d80f30bba 0x26c1f68009001a) (w 0x36003800f0c36 0x1b3c15680630031 0x1c741c58495001a 0x147c28e871900c2)) (q (w 0x177402781970082 0x3c438785fd01e6 0xfb404d807b005e 0x24003804b0c36) (w 0x2600786b90e06 0x1a6c39c8013000d 0x26007800901da 0x1b2006c387008d)))))) (q (q (q (q (w 0x3e0ba868f018e 0x3e007815b0b0d 0x4e309815b0c31 0x48400983ed001d) (w 0x1e64025873109fe 0x13341d688010982 0x2400684e1107e 0x59c338400d800e)) (q (w 0x44090809d0d1e 0x20fc1d6800d01da 0xe1c0258801099a 0x239a006c009000e) (w 0xe4193826b0146 0x2a007c1290606 0x95424c85670722 0x7e4081846104ae))) (q (q (w 0x1e6c47f886903f6 0x169c29885990aa2 0x10e400d82850b52 0x133c05384750c52) (w 0x110409880a10f4e 0x19c410a82430812 0x5cc250807f0d2a 0xb5c1ab83af00ce)) (q (w 0x1e6400383870096 0x44000800d0982 0x1400483ad06ea 0x3b401986188003) (w 0x1543cc80af0d2a 0x1cc402486088017 0x19c433f82af01da 0x409080550016)))) (q (q (q (w 0x340048799000e 0xd5c00740018022 0x2e00287990762 0x48c32281d10161) (w 0x1a54044850300e2 0x13043cc80af02ea 0x14c0058121001a 0x2400883870002)) (q (w 0x3b4015400d800e 0x19c433c867f02b6 0x14c0058121001a 0xe1c02580110002) (w 0x20fc0048799000e 0x1e05c80018012 0x1fec0034009825a 0xc004400b8002))) (q (w 0x1437c40038002 0x59c37740058002 0x43cc87010fd6 0x2c0008687000a) (w 0x1c41f80070006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715335 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1387,(R u112 (R u80 Z2474 80) 112),(R Z3960 u127 127)⟩,⟨(R u12 (R u10 Z462 10) 12),(R u101 (R u65 Z1703 65) 101),Z2851,Z4060⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u64 Z3271 64),(R Z4153 u127 127)⟩,⟨(R u21 Z1083 21),(R (R Z2167 u74 74) u122 122),Z3694,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1503,(R (R Z2589 u116 116) u122 122),Z3981⟩,⟨(R u12 Z522 12),Z1757,(R u121 Z2937 121),Z4079⟩,⟨Z929,(R u101 Z1932 101),Z3436,Z929⟩,⟨(R u85 Z1157 85),Z2251,Z3783,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1545,Z2651,Z4019⟩,⟨Z622,Z1798,Z3052,(R Z4101 u127 127)⟩,⟨Z971,Z2009,Z3525,Z971⟩,⟨(R u120 Z1218 120),Z2325,Z3863,(R u120 Z1218 120)⟩⟩,⟨⟨(R Z189 u76 76),Z1596,Z2770,Z4039⟩,⟨(R u80 Z755 80),(R Z1843 u44 44),Z3158,Z4122⟩,⟨(R (R Z1037 u92 92) u116 116),(R u57 Z2070 57),Z3635,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u121 Z1277 121),Z2374,(R Z3917 u127 127),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1391 u92 92),(R u57 Z2490 57),Z3965⟩,⟨(R u12 (R u10 Z472 10) 12),Z1726,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4065⟩,⟨Z901,(R u101 Z1892 101),Z3319,Z4159⟩,⟨(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3716,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1527,(R Z2615 u59 59),Z3989⟩,⟨Z550,Z1763,(R u121 Z2941 121),Z4083⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),Z3467,(R Z934 u81 81)⟩,⟨(R u85 Z1168 85),Z2257,Z3792,(R u85 Z1168 85)⟩⟩,⟨⟨Z153,Z1553,Z2661,Z4023⟩,⟨(R Z665 u69 69),Z1808,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4106⟩,⟨(R Z983 u81 81),(R u112 Z2042 112),Z3572,(R Z983 u81 81)⟩,⟨(R u120 Z1226 120),Z2346,Z3875,(R u120 Z1226 120)⟩⟩,⟨⟨Z305,(R (R Z1627 u16 16) u28 28),(R u120 Z2792 120),Z4045⟩,⟨(R u80 Z811 80),Z1851,Z3204,Z4128⟩,⟨(R (R Z1041 u92 92) u116 116),(R u57 Z2083 57),Z3651,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2395,Z3944,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1449 21),(R Z2562 u58 58),Z3969⟩,⟨(R u10 Z476 10),Z1749,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4069⟩,⟨Z920,(R u101 Z1898 101),Z3327,(R Z4166 u127 127)⟩,⟨(R u85 Z1111 85),(R Z2196 u59 59),Z3724,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1536,(R Z2641 u116 116),Z4001⟩,⟨Z556,Z1774,(R (R u121 Z2945 121) u122 122),Z4089⟩,⟨Z945,(R u37 Z1970 37),Z3508,Z945⟩,⟨Z1182,(R u112 Z2266 112),Z3821,Z1182⟩⟩,⟨⟨(R u12 Z159 12),Z1562,(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨(R u80 Z700 80),Z1814,(R u57 Z3111 57),Z4112⟩,⟨Z992,(R u120 Z2049 120),Z3579,Z992⟩,⟨Z1235,Z2361,Z3904,Z1235⟩⟩,⟨⟨Z402,(R (R Z1654 u92 92) u128 128),Z2797,Z4050⟩,⟨(R u112 (R u80 Z819 80) 112),(R Z1865 u116 116),(R Z3209 u122 122),Z4141⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3658,(R u85 Z1064 85)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u112 Z2412 112),Z3949,(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1481 85),(R Z2567 u58 58),Z3974⟩,⟨(R u12 Z518 12),Z1753,(R u57 Z2928 57),Z4074⟩,⟨Z924,(R u37 Z1906 37),Z3341,Z924⟩,⟨(R u21 Z1133 21),Z2219,Z3775,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1541,(R Z2645 u116 116),Z4013⟩,⟨(R Z560 u76 76),Z1788,(R u121 Z3039 121),Z4097⟩,⟨Z959,(R u101 Z1995 101),Z3515,Z959⟩,⟨(R Z1206 u56 56),(R u101 Z2304 101),Z3854,(R Z1206 u56 56)⟩⟩,⟨⟨Z180,Z1572,(R u101 (R u85 Z2742 85) 101),Z4034⟩,⟨(R Z749 u16 16),Z1822,(R u121 Z3137 121),Z4117⟩,⟨(R Z1015 u28 28),(R u120 Z2056 120),Z3618,(R Z1015 u28 28)⟩,⟨(R u121 Z1265 121),(R u112 Z2368 112),Z3908,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56),Z4054⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1869 u116 116),(R u64 Z3221 64),(R Z4147 u127 127)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2144,Z3665,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2434 u127 127),Z3954,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1388 u92 92),(R u112 (R u80 Z2476 80) 112),Z3961⟩,⟨(R u12 (R u10 Z463 10) 12),(R u101 (R u65 Z1704 65) 101),(R Z2858 u127 127),Z4062⟩,⟨Z896,(R u101 Z1889 101),(R u64 Z3277 64),Z4156⟩,⟨(R u21 Z1085 21),(R (R Z2168 u74 74) u122 122),Z3707,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1507,(R (R Z2591 u116 116) u122 122),Z3983⟩,⟨Z528,Z1758,(R u121 Z2938 121),Z4080⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),Z3437,(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),Z2252,Z3784,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1546,Z2655,Z4020⟩,⟨Z648,Z1799,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4102 u127 127)⟩,⟨Z972,Z2011,Z3545,Z972⟩,⟨Z1219,Z2329,Z3864,Z1219⟩⟩,⟨⟨Z262,(R Z1603 u127 127),(R Z2777 u56 56),Z4040⟩,⟨Z776,(R Z1844 u44 44),(R u64 Z3172 64),(R Z4123 u127 127)⟩,⟨(R Z1038 u116 116),(R u57 Z2074 57),Z3639,(R Z1038 u116 116)⟩,⟨(R Z1282 u81 81),Z2375,Z3940,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),(R u121 Z2516 121),Z3966⟩,⟨(R u12 (R u10 Z473 10) 12),Z1728,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4066⟩,⟨Z903,(R u101 Z1894 101),Z3321,(R Z4160 u127 127)⟩,⟨(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3718,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1530,(R Z2616 u59 59),Z3993⟩,⟨Z551,Z1765,(R u121 Z2942 121),Z4084⟩,⟨Z936,(R u101 Z1939 101),Z3488,Z936⟩,⟨(R u85 Z1169 85),(R u112 Z2260 112),Z3810,(R u85 Z1169 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1557,Z2662,Z4024⟩,⟨(R Z668 u69 69),Z1809,(R (R (R Z3102 u92 92) u116 116) u122 122),Z4107⟩,⟨(R Z985 u81 81),(R u120 Z2043 120),Z3574,(R Z985 u81 81)⟩,⟨(R u120 Z1227 120),Z2349,Z3881,(R u120 Z1227 120)⟩⟩,⟨⟨Z336,(R u80 Z1635 80),(R u120 Z2793 120),Z4047⟩,⟨(R u112 (R u80 Z812 80) 112),Z1853,(R (R Z3205 u122 122) u128 128),Z4130⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3652,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z2399,Z3945,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1470,(R Z2563 u58 58),Z3970⟩,⟨Z512,Z1750,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4071⟩,⟨Z921,(R u101 Z1901 101),Z3328,(R Z4167 u127 127)⟩,⟨Z1129,Z2214,Z3735,Z1129⟩⟩,⟨⟨Z113,Z1537,(R Z2642 u116 116),Z4003⟩,⟨Z557,Z1775,(R u121 Z3027 121),Z4090⟩,⟨Z946,(R u37 Z1972 37),Z3509,Z946⟩,⟨Z1187,Z2276,Z3830,Z1187⟩⟩,⟨⟨Z160,Z1563,(R u37 (R u21 Z2716 21) 37),Z4031⟩,⟨(R Z722 u74 74),Z1815,(R u57 Z3112 57),(R Z4113 u127 127)⟩,⟨(R Z1011 u28 28),Z2050,Z3591,(R Z1011 u28 28)⟩,⟨(R u57 Z1239 57),Z2365,Z3905,(R u57 Z1239 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1659,Z2804,Z4051⟩,⟨(R u112 (R u80 Z823 80) 112),Z1866,(R (R Z3210 u122 122) u128 128),Z4143⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3660,(R u85 Z1066 85)⟩,⟨Z1341,(R u112 Z2413 112),Z3950,Z1341⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1482 85),Z2577,Z3978⟩,⟨(R u12 Z519 12),Z1754,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4076⟩,⟨Z925,(R u37 Z1911 37),Z3347,Z925⟩,⟨(R u21 Z1142 21),Z2220,Z3776,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1542,Z2646,(R Z4015 u127 127)⟩,⟨(R u12 (R u10 Z567 10) 12),Z1791,(R u121 Z3040 121),Z4098⟩,⟨Z967,(R u101 Z1996 101),Z3517,Z967⟩,⟨Z1213,(R u101 Z2307 101),Z3858,Z1213⟩⟩,⟨⟨Z183,Z1580,(R u101 (R u85 Z2745 85) 101),Z4035⟩,⟨(R u80 Z751 80),(R Z1839 u44 44),(R u121 Z3138 121),Z4118⟩,⟨Z1016,(R u120 (R u112 Z2057 112) 120),Z3619,Z1016⟩,⟨(R u121 Z1268 121),(R u112 Z2369 112),Z3913,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 (R u1 Z1678 1) 37),(R u120 Z2838 120),Z4055⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1870 u116 116),Z3231,Z4149⟩,⟨(R u21 Z1077 21),Z2148,Z3668,(R u21 Z1077 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u112 (R u80 Z2465 80) 112),Z3955,(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1389 u92 92),(R (R u112 Z2482 112) u128 128),Z3963⟩,⟨(R u12 (R u10 Z470 10) 12),Z1712,(R u120 Z2888 120),Z4063⟩,⟨Z898,(R u101 Z1890 101),Z3317,Z4157⟩,⟨(R u85 Z1103 85),(R (R Z2169 u74 74) u122 122),Z3708,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1514,(R (R Z2593 u116 116) u122 122),Z3985⟩,⟨Z531,Z1760,(R u121 Z2939 121),Z4081⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),Z3439,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),(R u112 Z2254 112),Z3789,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1547,Z2656,Z4021⟩,⟨Z657,Z1800,(R (R (R Z3099 u116 116) u122 122) u128 128),Z4103⟩,⟨Z980,Z2024,Z3564,Z980⟩,⟨(R u120 Z1221 120),Z2335,Z3866,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1605 u127 127),(R u120 Z2790 120),Z4042⟩,⟨(R u80 Z806 80),Z1845,Z3192,Z4125⟩,⟨(R (R Z1039 u92 92) u116 116),(R u57 Z2076 57),Z3641,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1288,Z2382,Z3941,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1393,(R Z2537 u81 81),Z3967⟩,⟨(R u12 (R u10 Z474 10) 12),Z1729,(R u120 (R Z2908 u116 116) 120),Z4067⟩,⟨Z904,(R u101 Z1895 101),Z3322,(R Z4161 u127 127)⟩,⟨(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3721,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1532,(R Z2618 u59 59),Z3995⟩,⟨Z554,Z1770,(R u121 Z2943 121),Z4087⟩,⟨Z941,(R u37 Z1959 37),Z3495,Z941⟩,⟨(R u85 Z1170 85),(R u112 Z2261 112),Z3817,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1559,Z2663,Z4026⟩,⟨(R Z669 u69 69),Z1811,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z4109⟩,⟨Z989,(R u120 (R u112 Z2045 112) 120),Z3577,Z989⟩,⟨(R u120 Z1228 120),(R u112 Z2356 112),Z3900,(R u120 Z1228 120)⟩⟩,⟨⟨Z346,(R u80 Z1640 80),(R u120 Z2794 120),Z4048⟩,⟨(R u112 (R u80 Z813 80) 112),Z1855,(R (R Z3206 u122 122) u128 128),Z4131⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3653,(R u85 Z1060 85)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z2401,Z3946,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1475 85),(R Z2565 u58 58),Z3971⟩,⟨(R u12 Z515 12),Z1751,(R u57 Z2926 57),Z4072⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z3331,Z922⟩,⟨(R u21 Z1130 21),Z2217,Z3756,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1538,(R Z2643 u116 116),Z4006⟩,⟨Z558,Z1782,(R u121 Z3028 121),Z4091⟩,⟨Z954,(R u101 Z1985 101),Z3512,Z954⟩,⟨Z1193,(R u37 Z2278 37),Z3835,Z1193⟩⟩,⟨⟨(R u12 Z161 12),Z1566,(R u37 (R u21 Z2719 21) 37),Z4032⟩,⟨Z724,Z1817,(R u57 Z3118 57),Z4114⟩,⟨(R Z1013 u28 28),(R u120 (R u112 Z2051 112) 120),Z3614,(R Z1013 u28 28)⟩,⟨(R u57 Z1248 57),(R u112 Z2366 112),Z3906,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 (R u1 Z1666 1) 37),Z2806,Z4052⟩,⟨(R u80 (R Z824 u76 76) 80),(R Z1867 u116 116),(R u64 Z3219 64),Z4145⟩,⟨(R u85 Z1068 85),Z2117,Z3661,(R u85 Z1068 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u112 Z2415 112),Z3951,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1488 85),Z2586,Z3979⟩,⟨(R u12 Z520 12),Z1755,(R u121 Z2935 121),Z4077⟩,⟨Z926,(R u37 Z1913 37),Z3432,Z926⟩,⟨(R u21 Z1144 21),Z2221,Z3780,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1543,Z2649,Z4017⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1796,(R u121 Z3041 121),Z4099⟩,⟨Z969,(R u101 Z1998 101),Z3521,Z969⟩,⟨(R u120 Z1215 120),(R u101 Z2310 101),Z3859,(R u120 Z1215 120)⟩⟩,⟨⟨Z186,Z1584,(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨(R u80 Z752 80),(R Z1840 u44 44),(R u121 Z3150 121),Z4119⟩,⟨Z1018,Z2064,Z3620,Z1018⟩,⟨(R u121 Z1271 121),(R u112 Z2371 112),Z3915,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z455 u74 74),(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120),Z4057⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1874 37),(R u64 Z3265 64),Z4151⟩,⟨(R u21 Z1078 21),(R Z2164 u122 122),Z3670,(R u21 Z1078 21)⟩,⟨(R Z1367 u59 59),(R u112 Z2466 112),Z3958,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1390 u92 92),Z2488,Z3964⟩,⟨(R u12 (R u10 Z471 10) 12),Z1724,(R u120 Z2901 120),(R Z4064 u127 127)⟩,⟨Z899,(R u101 Z1891 101),Z3318,Z4158⟩,⟨(R u85 Z1104 85),Z2170,Z3712,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1518,Z2594,Z3987⟩,⟨Z532,Z1761,(R u121 Z2940 121),Z4082⟩,⟨(R Z933 u81 81),(R u101 Z1937 101),Z3460,(R Z933 u81 81)⟩,⟨(R u85 Z1167 85),(R u112 Z2255 112),Z3791,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1551,Z2657,Z4022⟩,⟨Z660,Z1801,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z4104⟩,⟨Z982,(R (R Z2035 u48 48) u56 56),Z3570,Z982⟩,⟨(R u120 Z1223 120),Z2339,Z3868,(R u120 Z1223 120)⟩⟩,⟨⟨Z300,Z1606,(R u120 Z2791 120),Z4043⟩,⟨(R u112 (R u80 Z807 80) 112),Z1848,Z3194,Z4126⟩,⟨(R (R Z1040 u92 92) u116 116),(R u57 Z2080 57),Z3645,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2394,Z3943,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2541,Z3968⟩,⟨(R u12 (R u10 Z475 10) 12),Z1734,(R (R u120 Z2909 120) u128 128),Z4068⟩,⟨Z908,(R u101 Z1896 101),Z3325,Z4165⟩,⟨(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3722,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1533,Z2639,Z3997⟩,⟨Z555,Z1773,(R u121 Z2944 121),Z4088⟩,⟨Z944,(R u37 Z1969 37),Z3505,Z944⟩,⟨Z1180,Z2263,Z3820,Z1180⟩⟩,⟨⟨(R u12 Z158 12),Z1560,Z2667,Z4027⟩,⟨(R Z670 u69 69),Z1813,(R u57 Z3106 57),Z4111⟩,⟨Z990,(R u112 Z2048 112),Z3578,Z990⟩,⟨Z1229,(R u112 Z2358 112),Z3902,Z1229⟩⟩,⟨⟨(R u80 Z396 80),(R u80 Z1646 80),(R u120 Z2795 120),(R Z4049 u127 127)⟩,⟨(R u112 (R u80 Z818 80) 112),Z1857,(R (R Z3207 u122 122) u128 128),(R Z4132 u127 127)⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3656,(R u85 Z1062 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u112 Z2409 112),Z3947,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1478 85),(R Z2566 u58 58),Z3973⟩,⟨(R u12 Z516 12),Z1752,(R u57 Z2927 57),Z4073⟩,⟨Z923,Z1905,Z3339,Z923⟩,⟨(R u21 Z1131 21),Z2218,Z3763,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,(R Z2644 u116 116),Z4011⟩,⟨(R Z559 u76 76),Z1785,(R u121 Z3029 121),Z4092⟩,⟨Z956,(R u101 Z1986 101),Z3514,Z956⟩,⟨Z1199,Z2299,Z3841,Z1199⟩⟩,⟨⟨Z177,Z1571,(R u101 (R u85 Z2736 85) 101),(R Z4033 u127 127)⟩,⟨(R Z747 u16 16),Z1818,(R u57 Z3124 57),Z4116⟩,⟨(R Z1014 u28 28),(R u120 (R u112 Z2054 112) 120),Z3615,(R Z1014 u28 28)⟩,⟨(R u57 Z1251 57),(R u112 Z2367 112),Z3907,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z446 65),(R u37 (R u1 Z1672 1) 37),Z2823,Z4053⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1868 u116 116),(R u64 Z3220 64),Z4146⟩,⟨(R u85 Z1073 85),(R (R Z2138 u44 44) u58 58),Z3663,(R u85 Z1073 85)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u112 Z2417 112),Z3953,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1500,(R (R Z2588 u116 116) u122 122),(R Z3980 u127 127)⟩,⟨(R u12 Z521 12),Z1756,(R u121 Z2936 121),(R Z4078 u127 127)⟩,⟨Z927,Z1931,Z3433,Z927⟩,⟨(R u85 Z1156 85),(R u112 Z2250 112),Z3782,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1544,Z2650,Z4018⟩,⟨Z621,Z1797,(R Z3050 u127 127),Z4100⟩,⟨Z970,(R u101 Z1999 101),Z3524,Z970⟩,⟨(R u120 Z1217 120),(R u101 Z2320 101),Z3862,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z188 u76 76),Z1591,Z2753,Z4038⟩,⟨(R u80 Z753 80),(R Z1842 u44 44),(R Z3155 u127 127),Z4121⟩,⟨Z1027,(R u57 Z2067 57),Z3632,Z1027⟩,⟨(R u121 Z1274 121),Z2372,Z3916,(R u121 Z1274 121)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z4058⟩,⟨Z883,(R u37 Z1878 37),(R u64 Z3268 64),Z4152⟩,⟨(R u21 Z1080 21),(R (R Z2166 u74 74) u122 122),Z3672,(R u21 Z1080 21)⟩,⟨Z1384,(R u112 (R u80 Z2468 80) 112),Z3959,Z1384⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

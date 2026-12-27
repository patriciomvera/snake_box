import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2690532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 1044945627757707400) (lf 62129856897071)) (node (lf 110512261177481) (lf 132503030833321) (lf 101553901283135817486237712) (lf 901182)) (node (lf 119857371898002) (lf 4362575931) (lf 16846151899) (lf 3342691)) (node (lf 55528894275589) (lf 1597507) (lf 59380406698020) (lf 12214255651))) (node (node (node (lf 1409359877) (lf 1925315) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 1053962173398220994) (lf 62129789599792)) (node (lf 44533509398537) (lf 3691405331) (lf 8855446076609906966728) (lf 3293449)) (node (lf 105014166282395) (lf 105565801365676) (lf 6510338139) (lf 98965710602256)) (node (lf 30239724216359) (lf 125907840344261) (lf 135805726957799) (lf 15436374118))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 14832738445) (lf 6577340466)) (node (lf 945853788618653843) (lf 1098981675319574676) (lf 120960373522580) (lf 3309867)) (node (lf 4362346513) (lf 4228243487) (lf 123710025162959) (lf 12215058486)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 132506789388457) (lf 11275165736))) (node (node (lf 40134925950981) (lf 62125695688721) (lf 16040714439) (lf 16443547829)) (node (lf 47830836371463) (lf 1107989974220161190) (lf 122060220809414) (lf 3162443)) (node (lf 303139) (lf 35738289143856) (lf 141302345474257) (lf 100066161770526)) (node (lf 92919941079177) (lf 44535120453641) (lf 62129722662989) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 745551) (lf 7449927727)) (node (lf 7379454313395251101828) (lf 132504104607913) (lf 114912858284177) (lf 17248944352)) (node (lf 6241394715) (lf 35738221977645) (lf 1810525) (lf 3211631)) (node (lf 95119098552453) (lf 811075) (lf 9003074085041039229124) (lf 1597475))) (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 7315529805) (lf 132507057660081)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 6107619411) (lf 3178789)) (node (lf 855771900802187406) (lf 35738356244511) (lf 6510338127) (lf 13087408144)) (node (lf 56627600613383) (lf 125907571875973) (lf 9076870068535266394278) (lf 16107044899))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 6376005711) (lf 2007251)) (node (lf 99516071190675) (lf 1499191) (lf 134155184144532) (lf 3326257)) (node (lf 88521357598865) (lf 106115691372719) (lf 122609976598687) (lf 13423018056)) (node (lf 8486285992611741450374) (lf 127007486189767) (lf 1080992019110232232) (lf 105565196386356))) (node (node (lf 92918464454791) (lf 35737416605713) (lf 8781650092566125265038) (lf 16577650871)) (node (lf 10256777031044682629126) (lf 4228341811) (lf 1108007568553951430) (lf 3293515)) (node (lf 1351843) (lf 35738154827808) (lf 1153045214564941984) (lf 109961766567966)) (node (lf 97318121808009) (lf 40136872591368) (lf 7315693645) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 1679555) (lf 1080995317913796814)) (node (lf 87420906365063) (lf 8855301943827497320616) (lf 123709085556937) (lf 3187075)) (node (lf 6241624085) (lf 4362575917) (lf 6510321741) (lf 3252619)) (node (lf 125905424130181) (lf 1859779) (lf 9003074083391570215076) (lf 13423108168))) (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 3984911095072614285324) (lf 9445818464107210014896)) (node (lf 1543675923) (lf 33538661720085) (lf 1794259) (lf 3211559)) (node (lf 999903581619609742) (lf 4362592311) (lf 6376087583) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 9076870067985174806694) (lf 105564391079976))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 7449862223) (lf 2023635)) (node (lf 10268876933) (lf 34088551858198) (lf 47834326425623) (lf 3350935)) (node (lf 123705863954577) (lf 105015642808479) (lf 1843297) (lf 15436284006)) (node (lf 22542605918217) (lf 127007083520135) (lf 909419) (lf 117659824472116))) (node (node (lf 110512261111943) (lf 62126769446929) (lf 53331750395977) (lf 884828)) (node (lf 10268868744) (lf 12685107355) (lf 6376087635) (lf 3293521)) (node (lf 1351717) (lf 106115557105825) (lf 1859683) (lf 126454441230366)) (node (lf 1044931881915957412) (lf 128106595147973) (lf 132507057823917) (lf 15772074038)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 1794255) (lf 62129856946257)) (node (lf 783713206245908614) (lf 3691421747) (lf 132506252353737) (lf 3260675)) (node (lf 52229017165847) (lf 499765) (lf 15101305051) (lf 86871082516496)) (node (lf 6641602578041397330052) (lf 55530236715013) (lf 60480052543558) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 14027432077) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 32988905898004) (lf 14832787605) (lf 3162411)) (node (lf 6509830175) (lf 4228341815) (lf 6375989279) (lf 1245219)) (node (lf 127005338443943) (lf 56629748359175) (lf 132506789404873) (lf 117659019165736))) (node (node (node (lf 891803995215036551) (lf 16108052592) (lf 891803995215036551) (lf 891803995215036551)) (lf 35737416622121) (lf 14966989007) (lf 1859763)) (node (lf 30238650327059) (lf 1107989974220161190) (lf 47834259308566) (lf 3342661)) (node (lf 123708011454617) (lf 1581121) (lf 53332622934048) (lf 10603487262)) (node (lf 22542538801160) (lf 7896134315035445444742) (lf 1925347) (lf 12080472116))) (node (node (lf 110511187370117) (lf 132503030849705) (lf 53331750363153) (lf 7248511036)) (node (lf 6107160603) (lf 9224227824150620029082) (lf 14832853203) (lf 3211615)) (node (lf 29139809902597) (lf 1153027620231151776) (lf 1876069) (lf 11274616867)) (node (lf 385069) (lf 128106595147913) (lf 1067481769849749676) (lf 109964048269376))))) (node (node (node (node (node (lf 548869) (lf 12885778496) (lf 548869) (lf 548869)) (lf 1433773) (lf 1044949476249747592) (lf 7584211023)) (node (lf 110512261243017) (lf 106114751766673) (lf 101553901350691461298487312) (lf 770110)) (node (lf 119859250970779) (lf 4094124085) (lf 14967070875) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 565315) (lf 55531914428452) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 16107044931) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 1679437) (lf 62129655382064)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 8265082710607389065360) (lf 3211543)) (node (lf 105014166282383) (lf 103916332548268) (lf 53332690001999) (lf 100065222246416)) (node (lf 56628003282983) (lf 112713432342661) (lf 128108608413863) (lf 1925155))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 8707854109071898083468) (lf 2023669)) (node (lf 1220629) (lf 1098977826827436180) (lf 134155184259220) (lf 3326251)) (node (lf 6509830161) (lf 96111964126363120197550110) (lf 123710025162911) (lf 12886147136)) (node (lf 127005875298439) (lf 98531217785703672605851654) (lf 128108474212521) (lf 15771959336))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 13893165199) (lf 2007221)) (node (lf 47832447049751) (lf 1531963) (lf 135254830145746) (lf 3195211)) (node (lf 319523) (lf 35738289143840) (lf 123709890896033) (lf 105563719991326)) (node (lf 97318121824393) (lf 44535120437257) (lf 7584194637) (lf 13087719478)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 876635) (lf 110620845065368920025317422)) (node (lf 5167521805) (lf 132503030800529) (lf 132506252353743) (lf 17248944320)) (node (lf 6241345557) (lf 4362575925) (lf 6510321755) (lf 3244399)) (node (lf 125905692598437) (lf 1614019) (lf 9003074085041039229092) (lf 1335363))) (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 6241755205) (lf 141303419314353)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 5839151123) (lf 3195173)) (node (lf 999887088878043278) (lf 4362592315) (lf 6510338079) (lf 109960827043856)) (node (lf 56628540203047) (lf 15369609413) (lf 8781695141208057757862) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 15301697636) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 7449747535) (lf 2007219)) (node (lf 10268876947) (lf 34638307680279) (lf 1761367) (lf 3211583)) (node (lf 106113677910169) (lf 106115691372703) (lf 1008928926708973774) (lf 14362542166)) (node (lf 8486322024707295297670) (lf 113812943986823) (lf 1080992018976014504) (lf 12080144436))) (node (node (lf 110510650499207) (lf 35737416572945) (lf 1712209) (lf 16846119099)) (node (lf 87971199090824) (lf 279256166205636634) (lf 1794139) (lf 3342667)) (node (lf 1368227) (lf 106115691421873) (lf 9445746397716005126304) (lf 117658348077086)) (node (lf 128104984289445) (lf 43985364631560) (lf 7315693613) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 1794253) (lf 1080995317913600174)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 132505178579145) (lf 3195139)) (node (lf 1302559) (lf 532541) (lf 6510321741) (lf 3187075)) (node (lf 125906229502117) (lf 1613893) (lf 9003074085041038983332) (lf 14362001443))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 5570207763) (lf 32988906012708) (lf 1728659) (lf 3227943)) (node (lf 999903581552459918) (lf 35738356146207) (lf 6376054863) (lf 9664552976)) (node (lf 88859811120685952352403462) (lf 47834058006599) (lf 132506789404901) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 7449731087) (lf 2023603)) (node (lf 12147957909) (lf 30239925518358) (lf 52232641372183) (lf 3178821)) (node (lf 123708011454623) (lf 864796144299327662) (lf 53332690051153) (lf 1245291)) (node (lf 26940786663433) (lf 127008023109831) (lf 876643) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 91882494582086001678942224) (lf 62127843418185) (lf 884796)) (node (lf 10738671752) (lf 16845873339) (lf 6376087579) (lf 3227987)) (node (lf 29140078370853) (lf 141300197630113) (lf 6913040483) (lf 10604077086)) (node (lf 1044928033423917192) (lf 110514274869385) (lf 132507057627309) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 1925327) (lf 62129856946225)) (node (lf 927837190414786694) (lf 3959857203) (lf 123709085524113) (lf 3293443)) (node (lf 52231030448159) (lf 499757) (lf 15101305037) (lf 9663963152)) (node (lf 8412490009117514285188) (lf 11953832472922519257092) (lf 60480052543526) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 14832738501) (lf 811091)) (node (lf 12013707411) (lf 103915996995749) (lf 14161584277) (lf 3195179)) (node (lf 35736342749201) (lf 4228341791) (lf 105784551419033653416149022) (lf 1335448)) (node (lf 100616656707719) (lf 56630687948871) (lf 132506789404841) (lf 123156577386536))) (node (node (lf 1122313) (lf 62125695688745) (lf 16040730831) (lf 1728691)) (node (lf 47830836371475) (lf 135252682399922) (lf 51682885550102) (lf 3211591)) (node (lf 123708011454609) (lf 35738356260897) (lf 53332622835744) (lf 10940039198)) (node (lf 26391030841352) (lf 8486430125394151096454) (lf 2056427) (lf 15772057652))) (node (node (lf 110512261111941) (lf 106114751783057) (lf 62127843385361) (lf 7248511036)) (node (lf 102815008776339) (lf 1548349) (lf 16846135515) (lf 3318163)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 59930162520101) (lf 11275624488)) (node (lf 483373) (lf 1044949476249747652) (lf 1957999) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 1417379) (lf 1044949476249731208) (lf 7584210991)) (node (lf 6198790635083801870468) (lf 132504104607917) (lf 123709085573321) (lf 7382745150)) (node (lf 119859250946194) (lf 4094124085) (lf 14698569883) (lf 3309933)) (node (lf 88255274414894044026257412) (lf 581699) (lf 59380406452260) (lf 12885426211))) (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 5436448837) (lf 132507192107217)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 8855378520966094717072) (lf 3227927)) (node (lf 122608365609119) (lf 1564735) (lf 6510338135) (lf 105562780467216)) (node (lf 30239321546759) (lf 15369576645) (lf 131407143297191) (lf 1335403))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 1695823) (lf 2056437)) (node (lf 3556941843) (lf 9002857884217955877012) (lf 134154513055892) (lf 3178801)) (node (lf 6510092321) (lf 106115691405495) (lf 123710025097375) (lf 1245251)) (node (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 132506789159081) (lf 131952670539816))) (node (node (lf 9740061023700435124228) (lf 26941055115281) (lf 16040845519) (lf 16577781975)) (node (lf 47832446984199) (lf 4228358203) (lf 135254360342726) (lf 3244363)) (node (lf 417827) (lf 292768064666468384) (lf 1153045214564942032) (lf 10603749406)) (node (lf 128104984289447) (lf 43985364631620) (lf 7584194605) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 12175328519692063703106) (lf 132507192058063)) (node (lf 112711552868493) (lf 132504104607889) (lf 123709085573265) (lf 17248813248)) (node (lf 4093911061) (lf 4362575925) (lf 6510321755) (lf 3285391)) (node (lf 99517145063557) (lf 1630403) (lf 8707908163813707907236) (lf 1597603))) (node (node (node (lf 10000343173) (lf 13422649416) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 7315497029) (lf 132506789224625)) (node (lf 7674638256168252833928) (lf 1482805) (lf 12470404365078690807826) (lf 3227941)) (node (lf 999903581619609754) (lf 35738356211759) (lf 6376087639) (lf 117657408552976)) (node (lf 56628540137479) (lf 15369543813) (lf 9076843046387410583718) (lf 98967321215016))) (node (node (node (lf 9597689991) (lf 15772450916) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 6375989319) (lf 2056439)) (node (lf 12147925139) (lf 34638307581975) (lf 52232641470535) (lf 3277119)) (node (lf 123705863954585) (lf 106115691307167) (lf 1008928926708908190) (lf 15033630816)) (node (lf 1384489) (lf 127008023060679) (lf 1925227) (lf 13087703092))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 53331750412361) (lf 138004414546106)) (node (lf 87971199090824) (lf 12819341499) (lf 6376104027) (lf 3178833)) (node (lf 1466531) (lf 106115691323553) (lf 1153045214564843680) (lf 123155906297886)) (node (lf 128104447385737) (lf 43985364615176) (lf 110016382146554406048989228) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 15301640259) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 1925325) (lf 1076488969238724782)) (node (lf 113809185431687) (lf 8855301943827497320592) (lf 132506252353741) (lf 3227907)) (node (lf 52229017165851) (lf 4094074925) (lf 794717) (lf 3219847)) (node (lf 125905692565637) (lf 55530505183301) (lf 1892455) (lf 14362632278))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 14832771277) (lf 9445818464107209818288)) (node (lf 3422740499) (lf 32988906012692) (lf 14698602707) (lf 3309863)) (node (lf 1318945) (lf 4362592303) (lf 52232641437727) (lf 15771762704)) (node (lf 100617059377319) (lf 56630687899719) (lf 128108608659657) (lf 13087604776))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 4058707078566841466894) (lf 2056371)) (node (lf 12147925125) (lf 34088551759894) (lf 51682885648454) (lf 3227973)) (node (lf 106113677861009) (lf 864796144299262110) (lf 53332690051105) (lf 1925272)) (node (lf 26391030841380) (lf 118211393151111) (lf 1941739) (lf 125356405981236))) (node (node (lf 110510650499205) (lf 91882494649641645491191824) (lf 44535388905489) (lf 753724)) (node (lf 87971199090824) (lf 12819325083) (lf 423388948615282714) (lf 3277139)) (node (lf 24741763391493) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 15771877406)) (node (lf 1044931881915957384) (lf 128107132035271) (lf 130307497500845) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 1925187) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 1794243) (lf 62129789829200)) (node (lf 927837191354310790) (lf 3557187603) (lf 132505178546321) (lf 3326211)) (node (lf 34636696870935) (lf 106115557187765) (lf 123160135155916) (lf 10939924496)) (node (lf 8412526040113556504708) (lf 11953940561512599404548) (lf 56631426072614) (lf 15302156388))) (node (node (node (lf 7231862348606289805445) (lf 131955757547606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 15906480325) (lf 811059)) (node (lf 14161191059) (lf 846776247694688404) (lf 14832672917) (lf 3244331)) (node (lf 53328528793617) (lf 4228309039) (lf 123710025195735) (lf 11275534376)) (node (lf 127005875314855) (lf 56630151012359) (lf 128108608430249) (lf 125355600674856))) (node (node (lf 22541129293831) (lf 35737416622097) (lf 14027448463) (lf 9224480056518695862450)) (node (lf 47832446984211) (lf 135252212596902) (lf 122609976631495) (lf 3227975)) (node (lf 864779649745617040) (lf 35738356162593) (lf 53332488618016) (lf 92369580261406)) (node (lf 26391030824968) (lf 8486466157489704943750) (lf 1941613) (lf 131953475846196))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 62128917192721) (lf 7449862207)) (node (lf 120407194820755) (lf 35738222026805) (lf 14832853147) (lf 3228003)) (node (lf 55528088969221) (lf 1153027620231053472) (lf 59930162274341) (lf 12080021539)) (node (lf 483375) (lf 936859236700815496) (lf 7584211047) (lf 123158187999296))))) (node (node (node (node (node (lf 548871) (lf 131954281152576) (lf 548871) (lf 548871)) (lf 1532077) (lf 647245) (lf 7449927759)) (node (lf 7379382255801213173892) (lf 106114751733905) (lf 132505178595529) (lf 141303419248833)) (node (lf 4093911067) (lf 499771) (lf 9224371956933029675162) (lf 3342701)) (node (lf 99517413531813) (lf 680003) (lf 128108474179749) (lf 12886237248))) (node (node (node (lf 2483200005) (lf 117661166649416) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6241787981) (lf 141303419347177)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 1728595) (lf 3277079)) (node (lf 122606218076303) (lf 35738356244535) (lf 53332690001951) (lf 9664225296)) (node (lf 56628540153895) (lf 13490495621) (lf 9076870068535266394310) (lf 1925283))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 5436465223) (lf 2007267)) (node (lf 3556941829) (lf 1098981675319459988) (lf 1098999269451923604) (lf 3309873)) (node (lf 53330676293649) (lf 106115691405471) (lf 122610245099679) (lf 1597592)) (node (lf 8486322024707362447522) (lf 118211393167559) (lf 1049465172316979368) (lf 100067638165556))) (node (node (lf 84122371432583) (lf 62125695672361) (lf 16040714383) (lf 16577781943)) (node (lf 10256632915856606773254) (lf 4094124083) (lf 135254830145734) (lf 3260747)) (node (lf 811043) (lf 35738289045536) (lf 1013431976714698912) (lf 13087522846)) (node (lf 128104447402121) (lf 360328107062231048) (lf 62129722466349) (lf 117659958689846)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 1695949) (lf 132507192058031)) (node (lf 112161729912964) (lf 7084346957107568115856) (lf 132505178595473) (lf 3162371)) (node (lf 6241394709) (lf 4362575917) (lf 761947) (lf 3342703)) (node (lf 125906229469349) (lf 1728707) (lf 9003056068993060733092) (lf 13422362659))) (node (node (node (lf 11074084997) (lf 15772221512) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 7315628109) (lf 9445818464107210014928)) (node (lf 1204243) (lf 33538661834773) (lf 1761491) (lf 3309861)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 52232909938719) (lf 123154966773776)) (node (lf 88858040197222780681601030) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 100066832859176))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 7449731143) (lf 2023651)) (node (lf 99516071190661) (lf 34088551858214) (lf 52232641470487) (lf 3309887)) (node (lf 106113677910161) (lf 105015911309471) (lf 1004422578034032798) (lf 15302066276)) (node (lf 26940786663461) (lf 118210990497927) (lf 893035) (lf 109963242962996))) (node (node (lf 110511187370119) (lf 62125695639569) (lf 62127843434569) (lf 7315628093)) (node (lf 10738671764) (lf 12685107379) (lf 6241869907) (lf 3211601)) (node (lf 1859747) (lf 141300197744801) (lf 1153045214430625952) (lf 125354929586206)) (node (lf 792726454291169416) (lf 114912455614661) (lf 132507057823949) (lf 12214689846)))) (node (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 1695939) (lf 1974385)) (node (lf 113810124955783) (lf 1466419) (lf 123709085556881) (lf 3252619)) (node (lf 34636831121431) (lf 4094074925) (lf 761933) (lf 10201726992)) (node (lf 125906229436549) (lf 42336097181701) (lf 61029808365607) (lf 15033172003))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 15906513101) (lf 9445818464106941382832)) (node (lf 5570224147) (lf 29140413874196) (lf 14430134419) (lf 3326247)) (node (lf 4362346527) (lf 4362592287) (lf 6376054815) (lf 10604445726)) (node (lf 96218610196615) (lf 47833655336967) (lf 128108608659625) (lf 109962437656616))) (node (node (node (lf 13356032135) (lf 16107044971) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 14027448519) (lf 1859795)) (node (lf 810731505810817156) (lf 104465887019174) (lf 51682885648406) (lf 3293509)) (node (lf 123705863905425) (lf 860289795624386718) (lf 53332622934096) (lf 16107372656)) (node (lf 216195324652584968) (lf 127008023044231) (lf 1958123) (lf 126455917625396))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 62128917192777) (lf 7248511036)) (node (lf 3959676955) (lf 16845889723) (lf 14967087323) (lf 3293523)) (node (lf 55528357437477) (lf 1153027620231151792) (lf 15504023779) (lf 131951999451166)) (node (lf 1044931881915941000) (lf 114912455614601) (lf 1080994218401956012) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 1597547) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1925339) (lf 62129789829168)) (node (lf 1187857) (lf 3959873587) (lf 132506252353681) (lf 3350935)) (node (lf 52231030431767) (lf 106115557138605) (lf 1826911) (lf 92368640737296)) (node (lf 1368103) (lf 13758963909) (lf 60480052314150) (lf 15435874339))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 15906611405) (lf 679987)) (node (lf 12013756563) (lf 1098981675319574692) (lf 134155184259268) (lf 3260715)) (node (lf 53330676293663) (lf 4228309023) (lf 123710025195679) (lf 12080840756)) (node (lf 127004935774343) (lf 56630687883271) (lf 132506789388489) (lf 126455112319016))) (node (node (lf 40134925950983) (lf 62126769446959) (lf 14966972615) (lf 2007269)) (node (lf 30238650327047) (lf 135252682399910) (lf 1108007568553951430) (lf 3342663)) (node (lf 1335331) (lf 35738221944865) (lf 141302345490653) (lf 98966650126366)) (node (lf 97318121824421) (lf 1646665) (lf 7584194661) (lf 105565330604086))) (node (node (lf 110511187435657) (lf 106114751766697) (lf 101553310987325458780586000) (lf 901214)) (node (lf 102265185853586) (lf 4362575931) (lf 14967070931) (lf 3309923)) (node (lf 55528894341157) (lf 1153027620096835744) (lf 59380406698052) (lf 12080930868)) (node (lf 876591) (lf 8560226109437932765320) (lf 62129856897103) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc197c32f06c5 0x21761da84d490b7 0xb5e16b865305bd 0xaf615e864b058d) (w 0x1a0a163c2a305b5 0x18f416942df867e 0x14ac16f485f8b3a 0x1634323859290c3)) (q (w 0xcf40d082ce8b1b 0x1aa435e81830402 0x1a3c34a86910d2e 0x19642d445938012) (w 0x17f434048638ca6 0x151429f842090cb 0x21a631f84d690cf 0x130626486490981))) (q (q (w 0x38c264c29905a1 0x21b607184d890d7 0x1386270865109cd 0x1312273c541078e) (w 0x412437c0d5074e 0x3ca438c2ab0552 0xd3410a4873829a 0x52c0794347868e)) (q (w 0x21d62b98598869b 0x1b8a43bc0d30985 0x52c3b648798e2a 0x1ff4079887b82b2) (w 0x5640a6876290fb 0x16243ec0f310fa 0x170c2c4487f879e 0x220e33482da9103)))) (q (q (q (w 0xada442c3cd09c9 0x150c27148878042 0x222e1cf84be9113 0x138243bc66310ed) (w 0xcc4341488d879e 0x224635180e6911f 0x852351c6a301d1 0xa6415b489384fe)) (q (w 0x225e1cf84c0912b 0x15ba44cc28906fd 0x34c3d6489b8932 0x1b0437d86e8913b) (w 0xb0244fc201081a 0x19fa450c0cd054e 0xf3c00e445388a6 0x80434f86c29147))) (q (q (w 0x229625784c28d87 0x229e1a581bb05ad 0x1a92454c63d0b05 0x17f434246a58e22) (w 0x100421984029157 0x22be1128214915b 0x22c63e981590f91 0x1fea451c38d1145)) (q (w 0x1e62459c83302b2 0x5ac0f948b582b2 0x150c27048b782d2 0x194432d82dc9173) (w 0x22f605c81289177 0x15ba360c6c10401 0x6fc0fa48bf8a12 0x118430a48c18b7a))))) (q (q (q (q (w 0x13dc21d84209187 0x23162b6856f08be 0x1d9e3ad87670039 0x1e0c463c66905b9) (w 0x7d2464c16b02da 0xd8a465c5c50512 0x145433a48cd8662 0x234603f80ec919f)) (q (w 0x3ca469c05b01e9 0x142433a48d580fe 0x236628f888e91af 0x163a46dc331059d) (w 0x19ac32e48dd874a 0x237e29284d48cd7 0x238620688790e11 0xe4c1f248e38c16))) (q (q (w 0x239e292888e91cb 0x4fc474c33706cd 0x1af4388869491d7 0x8c42fb48ed8012) (w 0xaca477c5890b1e 0xbec33948f18532 0x23d614c82ce91e7 0xd4a47bc17b0b05)) (q (w 0x23e6098812b05ea 0x85234ec69f0d39 0xb0c160834f045a 0x19d234fc2a3058e) (w 0xc4c1b048fb8626 0x23fe03a840491fb 0x752480c1450ab1 0xaa410a490382f6)))) (q (q (q (w 0x241e0bd8584920b 0x24263f585df0fe5 0x18ba485c30d0569 0x18bc2fc86370456) (w 0x24362f286728457 0x19ca487c5150ab1 0x11f42ad49118c36 0x245618c86729227)) (q (w 0x1a5634b86950011 0xdda34bc3190ce9 0x17e248bc24b048a 0x24663188637086e) (w 0x246e292852b0ed5 0x1c3a335c4b50cd5 0x10b4338491d8d86 0x70448282da923f))) (q (q (w 0xa8c15f490582d6 0x248e15187da9243 0x1a02492c1b90429 0x23b41004927864a) (w 0x24a62ee867091db 0x163a495c1931241 0x11dc1f2492d8726 0x1af635e8200925f)) (q (w 0x852372c6e50819 0x9b44814931863a 0x8b611682c09267 0x1a3e348868f0011) (w 0x1a4612b82fb06e9 0xbe249ac51f0ab1 0xcac48e42f98552 0x19fc34182430c16)))))) (q (q (q (q (q (w 0x24de05c8104923b 0x24e626c863f05a5 0x1dda49dc3ad0b1d 0x18fc26c493d867e) (w 0x250628e84c6927f 0x19c24a1c5250ab1 0x145433849458bbe 0x25260bd81d8928f)) (q (w 0x13024a5c51f09c5 0x14ac341494d875a 0x12cc155865c929f 0x233618988cc92a3) (w 0x3ca4a9c5dd0ced 0x30c07749558292 0x256609a80ee92af 0x14544adc1390ab1))) (q (q (w 0x138a4afc52b12bb 0xc5c3394961895e 0x21e437c49638bca 0x93404d46f9881a) (w 0x259604180f490f3 0x15624b3c26b06d1 0x24c24b4c52b027e 0x150c2b34931863e)) (q (w 0x25b61c984c092d7 0x13124b7c02f0809 0xcdc3414971895e 0x16024bac53712e7) (w 0x2724bbc2b70c7a 0x18ec2cc4979849a 0x17f433f497b89b2 0x3dc07c889e92fb)))) (q (q (q (w 0x80c103835492ff 0x260e2a084de9303 0x261625a853d09bd 0x19a44c3c4b709c9) (w 0x262e1c985909313 0xafa4c6c5730b35 0x263e10382a50336 0x184a4c8c05705b9)) (q (w 0x182444f499388c2 0x18ec2ce49958c0e 0x26662bb85a8932f 0x3ca4cdc24b0391) (w 0x26444cd499d809e 0x266e27282dd05b6 0x33c07a802f0585 0x268629b82de933f))) (q (q (w 0x187a4d1c5fd0b31 0x17ac33c49a58bfa 0x269e28f856c8cf3 0x1f343ed88670ebd) (w 0xdfc142834690cf 0x150c2b649a986f2 0x19e618d86789357 0x15b24cdc8c91335)) (q (w 0x19ca4d6c48b0a82 0xc9434149af8bbe 0x13942d182dc9363 0x3cc01680ee9367) (w 0x26de28484c0936b 0x8524dcc24506f9 0xdfc1a28349050a 0x70416c49bb86f2))))) (q (q (q (q (w 0x26fe4cb84d8937b 0x8524e0c3b509b5 0xbc15e49c3868a 0x21420149c5805a) (w 0x272629b8682938f 0x22ba4e5c5fd0b35 0x1442d648af848e 0x273e06984c4939b)) (q (w 0x27463238659057d 0xb0a4e9c47b07d9 0x16c24eac6470cb2 0x12bc4e749d78cca) (w 0x1a7400449d98cc6 0x276e29e84e08d3b 0x15dc2d986650b59 0x277e03183ec93bb))) (q (q (w 0xb724f0c27d1261 0xd2449849e38386 0x2aa4f2c37f06fa 0xbb41aa49e78122) (w 0x19840cb82c293d3 0x27b612782d893d7 0xa8c163824b05b9 0x26f633389bc93df)) (q (w 0x27a24f8c667058d 0x100a4f4c2c713de 0x8b416149f387a2 0x27d619282d6845b) (w 0x11ec31149f7833e 0x27ee2b9859c93f3 0x1a7c4f449fd876a 0x27a615182c113de)))) (q (q (q (w 0x66a4ffc6871375 0x280616184c5074a 0x280e24c85b90805 0x28160a9834706f9) (w 0x15a2503c2c91191 0x8341914a098a3e 0x15dc2d34a0b8406 0x283e2fd85b0941b)) (q (w 0x3d4508c0310989 0x284e328864301a2 0x26ea50ac3d11405 0xdfa4f0c9e513c2) (w 0x25e24f2c31f050a 0x14c43c497980a6 0x71e0b581c690f3 0x18522edc5db0cd9))) (q (q (w 0x175c30846158bae 0xf761c683dc8c23 0xf621edc38d07b5 0xe2c1d743d9871a) (w 0x7160b581c4875f 0x7220e5c16b0395 0x175c30941c982d6 0x17de2ea85f68c27)) (q (w 0x66a2fcc5d50bf1 0x5a40cc419b82d2 0x6760b4819c8333 0x22ba336c5d71185) (w 0x175c4c948af82d2 0x17b62e785ec9187 0x6ca0d7c163035d 0x58c0d841b382c6))))))) (q (q (q (q (q (q (w 0x12b61c384ac8363 0xf021cec3830739 0xe141e243c1870a 0xf0e1c283c2878b) (w 0x182a1cdc3830735 0x174c2ba460b8ba2 0x60e0b081828aeb 0x23020c2c1610309)) (q (w 0x197c46e48c180e2 0x24ee32f893a91bb 0x23124c9c663139d 0x199c48248c58716) (w 0x263e108898e920b 0x26ca229c53308a5 0x17444ca49b38cca 0x1a7e4f7869e932b))) (q (q (w 0x164a4cdc2c91335 0x1a6c004459382c2 0x1a4e34980088d37 0x802004c6990011) (w 0x1aec10046998d72 0x80635f82008d73 0x103235dc6e10819 0x1b9c20646bf8dc6)) (q (w 0x1b8e374840c8dc3 0x12b2206c6eb0819 0x1bcc25646e78dee 0x12b637a84ac8dd3) (w 0x15d2375c6fd0ae9 0x1bfc2ba46f38e02 0x1a6638986988aeb 0x1aaa35dc7130d75)))) (q (q (q (w 0x1c5434946ab8e2a 0x1ae638a86b88d27 0x1ab235fc7150d7d 0x1c4435946ad8e22) (w 0x1b5638886d48d67 0x1ba236ec7110db9 0x1c4437546e98e22 0x2638680088dd7)) (q (w 0x1b82100c70d0401 0x1bec35046e18e1a 0x1b5e37d86d68d43 0x1a6a378c6fb0de1) (w 0x1bec371469b8df6 0x1b9e37d86e68dc7 0x1b2235bc6d10d6d 0x208400e46c98da2))) (q (q (w 0x105e20b801c8da3 0x721c7c38f0039 0x1e2400e438b8716 0x1bde40f801c8deb) (w 0x721c0c3810039 0xe4400e438d871a 0x1046208801c8723 0x7220ec41d0039)) (q (w 0x205c00e46fb8f6a 0x1bfe405801c8dfb 0x72380c7f70039 0x203c00e470d904a) (w 0x1c4e3f1801c8e23 0x7238ac81b0039 0x204c00e47478e8e 0x1ed63e6801c8f13))))) (q (q (q (q (w 0x108200ec7290039 0x1e34210401b8036 0x4600884208e53 0x1ca200bc0170841) (w 0x1e9c36844218f4e 0x1bd60af86f48da3 0xe0237bc7a50ded 0x5bc1c843818f16)) (q (w 0x1bce0b386f28723 0x1baa2bac1670ae9 0x1dec37d46eb82ce 0x1bf63ce86fc8df7) (w 0x1c0237fc7910dfd 0x1eac38647018f0e 0x1c463ca87108e1b 0x1c52389c7830e25))) (q (q (w 0x1cec3a347158f42 0x1d1e3cc87888e53 0x723c1c77f0f69 0x241416b401d8e3a) (w 0x1e26334899a8e3b 0x16423c6c17b12ed 0x142432b867b0bba 0x1ed632f84c1098a)) (q (w 0x1f360bd88a90565 0x23b23f1c06f1429 0x5e43fbc29d0536 0x1012405c2b9056a) (w 0x203e24c85bf074a 0xb0c116802f0335 0x12641d484049027 0x199c2d648178b7e)))) (q (q (q (w 0xa5240fc1bd1037 0x8940ce4821848e 0x6fc2de88c103e6 0x21ae19f886a904b) (w 0xad2190c3210581 0xa9c16148c18532 0xcdc1b14905831e 0x266e185836892ef)) (q (w 0x273e06580d10df5 0x100a4fcc5df13f1 0x25da50bc4990b8a 0xed43eb4a198616) (w 0xedc34a4a1b8f9e 0x287626b84db0956 0xe5404584750861 0x1b8a23ac5e90a2e))) (q (q (w 0x1f5a50fc5350a5e 0xe3a510c7dd0bfa 0x1592511c8bb0376 0x12cc1c54a258916) (w 0x216a513c4c110ee 0x6f42d44a298626 0x9ec14189c29457 0x131a4e1c37f06f2)) (q (w 0x9440514a2d8726 0xdc15f40a3848e 0x263e4c782a5145f 0x23b2518c6d30735) (w 0xb02519c1a30352 0xdd24c7c2a5131e 0x14843414a35864a 0x28e60d3898c946f)))))) (q (q (q (q (q (w 0x28ee2e785d10c3d 0xb4251ec4b70181 0xd2c16d4a3f8542 0x1562520c6690546) (w 0x18fc1684a438a42 0x291e048838a948b 0x1a0a521c50d1485 0x292e2718a498a3e)) (q (w 0x1a12526c1a70b39 0xff2527c33f0a56 0x15cc4d14a518796 0x5c00d870094a7) (w 0x6941694a558022 0x296619d868294af 0x296e2e785d10c39 0x205452ec5df0afd))) (q (q (w 0x19ca52fc3830712 0x15242704a618b9e 0x2996183867494c7 0x21ba533c5e50ce1) (w 0x8f4340486f8cc6 0x8f43424a698476 0x1a643624a6b8476 0x1aec376427584ea)) (q (w 0x29be19c82ce94db 0x29c633283cd09bd 0x1b62537c29f14dd 0xe0c014839b0d3a) (w 0x29d615182c094e7 0x167253bc5d30b01 0x8ec1674a798c7a 0x29f62e7867094f7)))) (q (q (q (w 0x19d253fc21b0cf5 0x17a43384a818602 0x126024859c9507 0x122542c5730b01) (w 0xa42c14049808e 0x2a262b9857e950f 0x2a2e215842f0b09 0x1a0a546c5d10cfd)) (q (w 0xf342d34a8f8656 0x156c225867e9523 0x173c53b4a938a52 0x2a5610d867294ef) (w 0xcac1b14a978bd6 0x15ee2bd86409533 0xe2a54dc46d07d5 0x14ac2ac4a9d8076))) (q (q (w 0x6c00b86fc953f 0x87453f4aa18022 0x2a8e257888494ff 0x279a552c669058d) (w 0x5a454e49e7851a 0x2a9e28f84e0953b 0xda252ac80514a9 0x196c2714aa98626)) (q (w 0x2ab617d86749557 0x15fa557c3b1154d 0x1472558c5cf0ba6 0xb82559c4c50876) (w 0x6c1c64ab5833e 0x2ae62148670956f 0x2aee37187050bd9 0x2a6255ec70f0c15))))) (q (q (q (q (w 0x98c3604a998602 0x7042d44abf84b2 0x5c3884ac18c1e 0x2b0e41d801b0022) (w 0xa9c066822d1401 0x1392500c86f0cc6 0x227a562c669079e 0x113c2ce4ac7951e)) (q (w 0x2b260d385731472 0x1382538c4af14e1 0x10ec1d74acb8762 0x334566c4c3098a) (w 0x106428e4acf801a 0x2b4e1c983e895a3 0x131421d8011075d 0x145447d4ad58986))) (q (q (w 0x14a429086e295af 0x14a429086e495b3 0x151c2a48a5495b7 0x2b7e22b84a095bb) (w 0x2b86142827d0429 0x1902571c4790ab5 0xf3c55b4ae58596 0x5c3864ab7878e)) (q (w 0xe32573c8590036 0x12bc4374ae9819a 0xe8e1d1840495d7 0x2bb624e80750805) (w 0x2bbe035849d0805 0x2bc6201803107f5 0xb02579c0cd0989 0x69c0ea4a2f945e)))) (q (q (q (w 0x2bde2fe877095eb 0x187a27dc4fb0bb5 0x2be62c0898d039e 0x2be257dc4b7071d) (w 0x15fa57cc5730bfa 0xf0257ec3950bd2 0x6ac1674aff8096 0x112c22385989603)) (q (w 0xe0c1f28808888f 0x6b42ce4b03870a 0xc3433943bd877a 0x2c1e1d2819a960b) (w 0x15b2073c6a701cd 0x26a584c545090a 0x946096812b04a2 0x187a585c45f07b9))) (q (q (w 0x33c07a4b0d8bbe 0x199c4f14b0f80f2 0x2c46284856893c7 0x235a589c2f10209) (w 0x1441ed4b1585f6 0x138c2728541162f 0x273602789cc9633 0x1a1258dc3931325)) (q (w 0x13c0784a0f941e 0x26ba58fc2dd163b 0x145434b4b21861a 0x93c2d281c89647) (w 0x11dc2ad4b2580ae 0x2ca603980f4964f 0xe3a595c8bb09c9 0x117c1ed4b2d80de)))))))) (q (q (q (q (q (q (q (w 0x2cc60338954965f 0x2cce01d85870335 0x66a583c3a7160d 0x2cde1618b35845a) (w 0x2ce612686670391 0xb6259dc6630581 0x265c42e4b3d90c6 0xc9416b819f132f)) (q (w 0x162a59fc3b50d06 0x162a5a0c5f10326 0x94c4f64b438aee 0x2d1625784e493db) (w 0xb5a5a3c46b0c69 0x180c33f4b49833e 0x114e22984549697 0x297222ac6030766))) (q (q (w 0x1ab43724b4d8ae6 0x2d4625784be969f 0x12fa099c1050265 0x9140e44b53874a) (w 0x126431c4b5585ae 0xc4453f836896af 0x2d6624c856c94ff 0x130a5adc33105a1)) (q (w 0x2a725aec4bf0072 0x2d7e15e82c1054e 0x2d861c1838507d1 0x1a025b1c0b90701) (w 0x237c40649119222 0x2d8e0688b6296cb 0x4f44894b678986 0xe241c3864096d3)))) (q (q (q (w 0xbec4674b6b8532 0x2dbe293895a96db 0x2dc61c1838507c9 0x130a5b9c4990ac9) (w 0x24ba5bac4e30c86 0x15fa497c383070a 0x2d9a5bbc3890706 0x2dda5b3c4fd0a0a)) (q (w 0x2dac3f04b778bbe 0x2de433187ca96f3 0xe1c1c2886c96f7 0x2dec5b3874490db) (w 0x2dee1e485a696cf 0x237a5bec18f0579 0xd8a5bfc387070a 0x5144664b818626))) (q (q (w 0x1f843fa88111707 0x1f2c14c8640970b 0x12bc5c4c877170f 0x159a5c5c389070e) (w 0x16c1f44b8d88d6 0x4025c8c0ed171f 0x19945484b93829a 0x4ee09d88e8972b)) (q (w 0x20340a6886d0ec9 0xc407648e99716 0x2e3a5c5cb630982 0x2e2a5c7c383070a) (w 0x2e2e3f08b8511d2 0x2e2c1c080b901dd 0x23a63f08b8511d2 0xe025c2c1df0b51))))) (q (q (q (q (w 0x122c5c5c01b0022 0x2e6628488fa972f 0x4c2474c7f511d2 0x5545c8445d88ba) (w 0xe145b884790e4e 0x160c40a4b718706 0x2c4c15e8171032e 0x2d8c1c483830702)) (q (w 0x2e460a580ee9627 0xb041788b9b8206 0x2d8c3318b13017e 0x56454f8810817f) (w 0x1d9428480ef026a 0x402589cb9b01f6 0x2c4c0778b9b8296 0x2c4e5b388e916c6))) (q (q (w 0x23da5cec66509c9 0x6625cfc3890706 0xe943da4ba18462 0xfa402d80f08f6b) (w 0x2e961c183851747 0x20c0784ba796c6 0x20545cf87b31753 0x1f2c5d38809074a)) (q (w 0x2fe5b184c1017e 0x2932442c6651109 0x2fa5b1c389070a 0x2fe58988e916ce) (w 0x1312474c495172d 0x27ec40c4b13874a 0x2e5e18c82b496cf 0x2e1a05fc0bf0e89)))) (q (q (q (w 0x13925c3c389070e 0x3ba5d3c4e308be 0x5244684bab82b2 0x2ebe03e80ea975b) (w 0x10ec2624bb18292 0x2acc2614bb38986 0x2ed613583669567 0x1302474c81d11d1)) (q (w 0xf542704bb78a36 0x2eee2358b029773 0x268e1c483851345 0x16225dec0d30e89) (w 0x14944be4bbf874a 0x2f0e03681f49783 0x2e6a589c65f1625 0x34c43b80ef09fa))) (q (q (w 0x2e6e0098b87095e 0xf545d984fd002d 0x1384069866310ee 0x223c5b5851f0f96) (w 0x2e6c3fa84af103a 0x20321eac7e1017e 0x1bc4044b6b96fe 0x141427e84c29737)) (q (w 0xf561ea8b6a978b 0x1d125e3c46b0aad 0x5041b343d587aa 0x2f2e18588c09793) (w 0x2e261c483871711 0x2e225e6c14106c5 0x14163a284fd0a0a 0x1f2a5c4c5431119)))))) (q (q (q (q (q (w 0x1d1406180d31796 0x2e4c0378bcf81da 0x204428280130e8a 0x2f463f080bf07aa) (w 0x2e4c5e7cb8f179d 0x2f4440487450026 0x2fc1ea88110a0a 0xa645cb45058fc2)) (q (w 0x2f460ac80f29727 0x1bc0794bd3971e 0x5645e9880917ab 0x2f5e28f82de97a7) (w 0x21925ecc4910acd 0x2f4c3a24bdb867e 0xf5440885050fea 0x21b440640bf817e))) (q (q (w 0x5343b28877095e 0x1fd21eac7450fc2 0x15bc28f8687111e 0x5c47445058ace) (w 0x141424c8bba91d3 0x2eee1d284c08a0b 0xf542824bd381a6 0x2d8c3d943d58fc2)) (q (w 0xa9c51e45059032 0x5343b24b638192 0x21b6436874517bb 0x2f7e3fa8a290ec9) (w 0x1f843a28159029a 0x2e2e00b8b8a97c3 0x2f8e0f8824b06f9 0x10d4245881d11d1)))) (q (q (q (w 0x20344d68b8a91d3 0x23a42b6851f09aa 0x1fd434385190a36 0x20741c28be11732) (w 0x2e2a1eac3d5070e 0x1e440b48e9903a 0x16d42e18504902f 0x2e2e06180ec8a0b)) (q (w 0xe94474848514a1 0x1bc5e985190a36 0x2f8611b85f694a3 0x2f865f085050b19) (w 0x12145f2c5050809 0x141628287e097cf 0x33c0cb8be10079 0x294405f8b630702))) (q (q (w 0x23ba5f0c7e107aa 0x10045f083dd0aee 0x2f9c330881d0a0a 0x14163f083d514a2) (w 0x1f84282849117c9 0x203443680ec8a0b 0xea41c080c916c6 0x1f8452880bf0a0a)) (q (w 0x21b62598b128a0b 0x141403c83810192 0x159a282c74514a2 0x2ddc4114a518a8a) (w 0x14161ea8505102a 0x16c393815701e9 0xe1458183e908f6 0xf5441188090706))))) (q (q (q (q (w 0xf565de87450a0a 0x141629e854111d1 0x1f2a474c33106c1 0xff21eac3d516f2) (w 0x5642b64b7780f2 0x2436188890c96f3 0x18825adc29916b5 0x2f861388bbd88f6)) (q (w 0x138a5f2c2350bed 0x32c1c044b5896a 0x2fa6192812c97cf 0x3a25f5c4b71109) (w 0x3445f34bed8d4a 0x2fbe041881297cf 0x100a5f8c1cd0b8d 0x5141b14bf38792))) (q (q (w 0x2dc45e787f497eb 0x20443f08b131012 0x1d1425780d307aa 0x2f3e07a874496e3) (w 0xc41d7806f0701 0x2ecc5b8cb71179e 0x4d42578b6313b2 0xe1426a8559101a)) (q (w 0xf5440880bf070e 0x2f3e331874501a6 0x2dc25fbc06f01d9 0x2ecc4ec80bf16c6) (w 0x1d140698663095e 0x5240aa8bde96e3 0xe025efc7450fc2 0x11e4404886f111a)))) (q (q (q (w 0x4d42ae8bdf0e4e 0x2fc2578b6316e2 0x147c3a283d51022 0xe1c1c28b65179e) (w 0xe0205fc3d51022 0x137a5b2c06d00ee 0x7142d44b7187b6 0x204428a80be979f)) (q (w 0x2fe3f08b8707aa 0x2d421eac0d31149 0x67c0ed47e1874a 0x2e1e06880f0914b) (w 0x142434b4bdf80f2 0x197c3e584bf0d2f 0x16225fcc4af13b2 0x192432b858f1742))) (q (q (w 0x2fee24c84049743 0x2ff640885270ec9 0xae40b889530b19 0x2daa4a9c30b0a12) (w 0x20225b5c81117f2 0xe040378bff96c2 0x1d9429b84d49803 0x20341c3838510e6)) (q (w 0x12fa601cb6b17f2 0x32c5b28ba112a6 0x3bc4da80c30cbe 0xab429b8765029a) (w 0x20341c284d516d6 0x254e601838717f2 0xda43d9826b0e4d 0xbec0c7813502ae))))))) (q (q (q (q (q (q (w 0x34c16082c301de 0x254c3e582a30cc2 0x30024a9cb6b017e 0x56407789b50196) (w 0x16c5b589530fea 0x32c43649539806 0x3cc0ab872696d7 0x208c4d188189803)) (q (w 0x300e4a985b50b7e 0x3c425980771445 0x301605f878b098a 0x55c581847b0e4d) (w 0x2d94079892f1022 0x2d964048c050196 0x16c0318c011021 0x2d943d98b61125e))) (q (q (w 0x2ff426a4b659012 0x3cc39381570292 0xe145b0805b00c6 0x208c2e087b3070e) (w 0x300c404895316ca 0x254e32f8bf9101a 0xb825b2c32506c1 0x1a8435a4bf98cd2)) (q (w 0x74c05081af00ca 0x2fc16480070006 0x1e4d882d68007 0x2d9a032c19f0b39) (w 0x1eca050c19f037a 0x4d448746a1973e 0x138c28f80ef16cf 0x203405f8669095e)))) (q (q (q (w 0x13dc2a64bfd96fe 0x3cc25f81251803 0x15c028864b05ae 0x117c5fe8be71322) (w 0x154425784e309ca 0x2dfc40680bf0cd2 0x2ff618989ae824b 0x254c40a80830d41)) (q (w 0x300e32d82da8d43 0x1a8602d86a117fd 0x4d40ac8a190fe9 0x21cc3b281251022) (w 0x49440886a101e6 0x1a860de82dc824b 0x2ffe06986630585 0xe241c1858302e2))) (q (q (w 0x1f2c1518953102a 0x21da092c0bf024a 0x27a4328895391ae 0xb0417d80ef02b2) (w 0x20743c580d30cc6 0x3c2602c0bf0546 0x2caa603c0310072 0x3026334804f00a2)) (q (w 0x2e8a605c4130a99 0x20241c1838517ce 0x20425d1c125074a 0xe1446f897517ba) (w 0x2f765c780f3070e 0x2d9c4084c0d9012 0x302428f850501e6 0x3034406866909c6))))) (q (q (q (q (w 0x2fc5d18ba50976 0x4941d288090756 0x2d9e5c780f28a0b 0x2d9c0ac892f1021) (w 0x1fd409283a51012 0xb5a282ca5f0a0a 0x904001892f96ca 0x16642ce8b03033e)) (q (w 0x16ec404881916c2 0x2fc1c483850b8a 0x2fc1c280a08007 0xc9412b83608143) (w 0x5c405082d703e2 0x2fc1c483830b06 0x208c5cf87b30006 0x301440840038a0a))) (q (q (w 0x27a4334880d16fe 0xc3e580d30cc6 0x2fc40e878b0fea 0x3cc0368be68007) (w 0x1d92050c15901de 0x2fc5f388a712ba 0x202457187268707 0x3bc041807d026a)) (q (w 0x138c28f838301e2 0x2dfc4068669095e 0x28605f80a11022 0x147c1c1c66912c1) (w 0x2fc5bf8559101a 0x5644088515026a 0x2e6c5f340038006 0xc07780f316ce)))) (q (q (q (w 0xfcc0aa80888007 0x301c07880ef1812 0x34c5cf87ca8ecb 0x49405087b30eca) (w 0x12bc05f866909ca 0x1e2c0ac89fe8143 0x203240cc0bf103a 0x20644088b7f0142)) (q (w 0xc17d83130fea 0xad2001c5051046 0xc943e582db052e 0x3c41b180c301a6) (w 0x202405f8b6100b6 0x2d9c09a8125074a 0xc4c09283a51012 0x2032050c003102a))) (q (q (w 0x2024050866917ba 0xc40a8125074a 0x11e458140a1817e 0x5640aa88110e4e) (w 0x4941d2880916ce 0x2843fa8003102a 0x28628f85668007 0xb0a092c1371431)) (q (w 0xb0a282c2a30cc2 0x1c9e330818f0192 0x3c2404c08301e5 0x1acc0d9481997de) (w 0x8be1178198914f 0x208a4aec18f0a09 0xc3a248239346 0x1d1643482d28007)))))) (q (q (q (q (q (w 0x138427183d715f5 0xa9415f49a38cca 0x9dc44949ff831e 0x286633382d89127) (w 0x1014230805107b9 0x19941ec4afb87f6 0x1032581c5a90b56 0x2a8a5b0c42f09da)) (q (w 0xcf444f4aa38cca 0xec0cc4b658672 0x167412081ae96cf 0x15dc40f4b7f8b32) (w 0x19c421583e4971f 0x1ca25cdc5e308e6 0x1d5400880170036 0x12142488016973f))) (q (q (w 0x2e9617682149747 0x2b9e42c801115cd 0x19cc013869d16c1 0x2f761598675056a) (w 0xad25f3c87905ad 0x197c3f047f78fee 0x2fbe06584c48fc3 0x222a5c7c5b7171d)) (q (w 0x295c0c1488b8a36 0x1af434d86ad01ca 0x14943414c058d82 0x1dc48286f4981b) (w 0xed42ce490580da 0x160a607c16702c6 0x2c6e0b381611636 0x1e6c5ff85871325)))) (q (q (q (w 0x59432084a71636 0x131a2c3c2a302ce 0x34c16082fb11ae 0x161c39c4b1b8cc6) (w 0x304609b83628b0f 0x4dc4bb4c138626 0x303c40c878e982b 0x19a43c986430546)) (q (w 0x34c4ae86670f3e 0x7dc1138ba4981f 0x57c0c68077057a 0xa8c5ff42278f46) (w 0x27a432480c0974b 0x61c10a834505ea 0x57c11386f5174a 0xb1c4f785870f46))) (q (q (w 0x303c15182dd0376 0x32406786f4844f 0xb740dd822705eb 0x89e39c82a3181e) (w 0x26622c3c3251391 0x142449446f58382 0x256e295895a9333 0x303e24f81570155)) (q (w 0x76402d80d301e1 0x1de63bc816102c6 0xc4c3394227844e 0x89e1138738982f) (w 0x236a60ccc0901e5 0xb0a60dc16502c6 0x52c1bc4c1d8cb6 0x30862578b12983f))))) (q (q (q (q (w 0xf92548c5771521 0x147c4be442d885a 0x30960ac837c9847 0x272e0b381631395) (w 0x1e02613c5250cfd 0x1c6a60dc2271836 0x147c09a815515c6 0x2eac3cb84e301de)) (q (w 0x199460d878505ea 0x1c6e1eb83cd0f1e 0x13923c7c4f70a39 0x241238dc6650e36) (w 0x12bc38d42f585ea 0x34c4b2471b8e72 0x34c077479782b2 0x1d6439c814b120b))) (q (q (w 0x5940b182d301c6 0x306c3c282270f02 0x28020b1c71b0f26 0x115c58142278966) (w 0xc744ff471b8b56 0x272c3cf47598cc2 0x1b417a416382c6 0x17040fb87390cc2)) (q (w 0x1d6444981630f52 0x1e143d1815f031e 0x57e39c87791836 0xe4c32084a71325) (w 0x57c3cd87390b06 0x57e0b3816102ca 0x58e2d4846107b1 0x207a0b3c3190565)))) (q (q (q (w 0x6240fb42f582c6 0x1ce621b85888313 0x25b23acc5250aad 0x11642b747798186) (w 0x1bd633386f48f03 0xae23c2c4270c45 0x1dc07a47938616 0x18e422d86148f37)) (q (w 0x127c2b6479f8c62 0x5940b347a382ae 0x57e0af877d02c2 0x1baa0b0c3890ae9) (w 0xe2437941658712 0xe2633183d482cf 0x2d121eac65f16a5 0x173c5b045758cd2))) (q (q (w 0x1bce3318ace8dd7 0x2caa113c019044d 0x2c412477d8cd2 0x20960698a268f53) (w 0x2f8a4b6c4271505 0x103c56849cb84ee 0x1156299845493ff 0x16ae2d5864f0b5d)) (q (w 0x1bca2d7c2a70e4d 0x1c43d446f38966 0x115623784548e4f 0x23da237c17b1129) (w 0x12447647a98ae6 0xacc11d82e50162 0x23d416981d5056e 0x23b60af81a70532))))))))) (q (q (q (q (q (q (q (q (w 0x23b40ea821b0565 0xa6444381a70532 0x1902443c2c9017e 0x60415b48ed82ce) (w 0x1bc6378870491ef 0xe3a500c46b07d5 0x196c017881300da 0xed42cc481382d2)) (q (w 0x129c5164a278ae6 0x2a82516c4d507ca 0x10c0d74a83909a 0x1b40dd81f29543) (w 0x2b461da84d8959f 0x18ec1ca85e10afd 0x2ba606a8ae895c7 0xa841694b2b8986))) (q (q (w 0x9942414b6181ba 0x33c594426584ce 0x2f8e06480ee9653 0x34c3318b3517fd) (w 0x306e0ac80f4966b 0x34c614c07701e1 0x2a7e28a8a9e9857 0x11e42ae4c2d8ed6)) (q (w 0x2502618c515185f 0x2506208841d0716 0x5a406986631026 0x30ce48d85589027) (w 0x1db261ac1b703dd 0x1b40784c379342 0x7d45e188129873 0x3d2409c18f1856)))) (q (q (q (w 0x1bca0f4c37103d2 0x63c0fa88130106 0x8520f4c0d303d2 0x107c0368893186a) (w 0x196c1538ab31282 0xb0c18f831d02da 0x30ac0698663057a 0x34c0f080f09027)) (q (w 0x4d461949419026 0xe2a619c14b1787 0xa9c32d84c51872 0x204c0b48c2b0582) (w 0x243a615c66301a6 0x7b40784c359236 0x204c4a08c2b03d2 0x50c38c41e981a6))) (q (q (w 0x190c35041ed8272 0x6c00e48138c96 0x250639a80170022 0x155a3c0c7810ad1) (w 0x12b2615c4ef09e2 0xc4433a44f189e2 0xb3c02380e89873 0x15c2704c3b85a2)) (q (w 0x30fe02884e0987b 0x310633283cd1309 0x310e19f80e305a9 0x227a622c52d0cfd) (w 0x311e0af852d0a66 0x31262ad84270ab1 0x25fa48ec15f1239 0x57c4ca497f82be))))) (q (q (q (q (w 0x202e0af880a932b 0x1a3a519c15f1465 0x57c004468f82be 0x1a4e0af86928013) (w 0x1a5234ec15f0d39 0x57c34d469582be 0x1b060af86c08d37 0x1af2361c15f0d85)) (q (w 0x57c34c46bd82be 0x1ae60af86b88d33 0x2872100c15f0401 0x57c5634a1d82be) (w 0x227e0af889e958f 0x9d255fc15f157d 0x57c539427582be 0x2d960af8b6494e7))) (q (q (w 0x2f723fbc15f0fed 0x57c6024bdd82be 0x253e19b894e82bf 0x301634d86b50361) (w 0x6ba548c5b51521 0x2c4024869b0d6a 0x31361dc859c9897 0xb72627c0e109ad)) (q (w 0x16dc2d44c5190c6 0x18ca629c577037a 0x1aba62ac231044a 0x6ba357c1830d36) (w 0x18820d7c6bd0d66 0x5c3a34c5788ee 0x3166422801b0022 0x2afa62dc69d0819)))) (q (q (q (w 0x31761b18369064e 0x1ca262fc145121d 0x271615f89c5054e 0x31860d5833d11e9) (w 0x12dc631c66909c5 0xade0bd82b698cb 0x2492633c1590add 0x30fc076492582d6)) (q (w 0x30f461f887e98d3 0x196c32882da90ff 0x268c1ed84e0987b 0xad401386ae98d7) (w 0x112430e46af8566 0x1352636c6030cfe 0x2242637c5330766 0x8f430548918d26))) (q (q (w 0x1a8633386a098e3 0x31ce1d380d10981 0xe9c260802d07f9 0x31de0de85b098eb) (w 0x314a63cc0f30ea9 0x16d45df4c7b8cce 0x17642ea865f177f 0xd2c48d868298fb)) (q (w 0xe0a63fc4cb064a 0x27243ba4c819492 0x20ec641c3250696 0x321e02883d8990b) (w 0x3bc644c0c31725 0x32143f887551917 0x12bc5254c858996 0x32145618665191b)))))) (q (q (q (q (q (w 0xc9420f841b082a 0x153c2b54c8586da 0x28ae3338a2a991f 0x772648c06303b9) (w 0x106c5cf4c9382f6 0x264a64ac41f082a 0x7ac5c24c978cb6 0x169a5c2c5d90bae)) (q (w 0x2ccc64cc5a900ae 0xa9c2628a9d170a 0xaf416086530cb6 0x198c2ec85d70412) (w 0x17642eb8c989667 0xdb44828b9e9933 0x1f6c20a841b083e 0x26442d84c85990a))) (q (q (w 0x26462ec85d70386 0x28be3218653145d 0xb3a64dc597059d 0xdb44824c9d834e) (w 0x32860d381da993f 0x20ea64ec2991939 0x1dd40798c091392 0xc9464e87f10696)) (q (w 0x329603680f29947 0x214c1b68ca30f86 0x321664f87db190a 0x2e5e07780c3172d) (w 0x1b4464fc0cb01dd 0xdb44da836d190a 0x3740728c5a990b 0xe9432f85889947)))) (q (q (q (w 0x2e7a653c5d90baa 0x107c20d8415190a 0x25044ef882e990b 0x105420f841b051a) (w 0x11ac2ec85890726 0x329c2eb85d50c5e 0x5c44c54ca98f86 0x17642ea81dd07da)) (q (w 0x1fc24c5c06308f2 0x67c0d38cab85ae 0x20bc03181db195b 0x321412b8ca90b7e) (w 0x106c14689410f86 0x20ba654c415083e 0x1fc24c5c3a51316 0x262c2c44af595ea))) (q (q (w 0x32a4343862b18b2 0x1f0c2ec85d504ae 0x107c20d828d1282 0xb643f8498b882a) (w 0x262a654c19f034e 0x16c63c498b8cbe 0x95c65687c303b6 0xdce1b987c3190a)) (q (w 0x167a5b8c4af16e1 0x53c3ba4cad9596 0x19fc17d852b06f2 0x269a657c5fd0cea) (w 0x32c6310867f08d6 0x19fc3108553195d 0x56c6584caf8bfa 0x32bc62c4cb190b2))))) (q (q (q (q (w 0x105412b85fd1962 0xa4c642841f0836 0x262c42c820f0412 0x227a1b9c373109a) (w 0x34c161498b8bca 0x5c40bd87db195f 0x1b42658c25703aa 0x30240e44cb38196)) (q (w 0x16c65087f105ae 0x32d63e18595041e 0xd3409a8a9f0ee9 0x321412b8cb501e6) (w 0x106c20f8ac3173e 0xa8c6544a9f882a 0x32843f84ca98cd2 0x76c0bd87db1952))) (q (q (w 0x2f443aa4ca983ba 0x2a7c4228ca900b6 0x2b0c3e18c8504ae 0xdcc20a841b083e) (w 0x2f461518cae953f 0x32843ba805b0699 0x95c0d387551886 0x2a7e3e187f1153e)) (q (w 0x267a621c86f1669 0x2f440cd8a2f06e2 0x2e7c15186430412 0x106c20a8a9f058e) (w 0xdcc2bc8c85083e 0x95c5a481d48337 0x1f0c1b9817b190a 0x306a4cfc19b0fb6)))) (q (q (q (w 0x267c57a4a2f81a2 0x95c0cd87db02f6 0xf920cdc7c306e6 0x170c6534373876a) (w 0x267e4d285df109a 0x21623cbc79703d1 0x95c0cd8289133e 0x267c5de882e933f)) (q (w 0x106c143894104ae 0x21642fe8415083e 0x15ba0cdc19b0512 0x23c052499f82b6) (w 0x1b0c2f18abc953f 0x2ef617d89ae95eb 0x2e125e8c17b0fb5 0x17542c685890c86))) (q (q (w 0x18c6494ca98bb2 0x16e42d9882f1506 0x324e20f841b082a 0x2134657c6430b15) (w 0x67c0b8817b0b52 0x18c65ac1db03ba 0xa344a085d504ae 0x66c42982890f86)) (q (w 0x105420d841f0bb2 0x175c65a4cb78bae 0x162265ac5d90baa 0x8245b3c58b16ce) (w 0x325265cc5d90baa 0x74444a80c301ea 0x32c402d82890f86 0x1dd40a58cb91506))))))) (q (q (q (q (q (q (w 0x190c33387f11342 0x20ec15685a910c6 0x32d465b882f172a 0x106c20f85d9192a) (w 0xa243e185d7082a 0x32c612b819b10a6 0x192c64c82db0389 0x5ec426858b0c86)) (q (w 0x32660cf81d502e2 0x175410782571962 0x214c14487c3190a 0x214a658c5d90336) (w 0x32ba63ec19b18fa 0xec42d585a703be 0x31f4417847b07ca 0x17542eb8ca90726))) (q (q (w 0x25040cd88530bb2 0x105420f841b050e 0x32a62ef862298fb 0x25044fcc9f9105d) (w 0x31f45418257050e 0x105420f8cb110b2 0x52c4b24caf8836 0x1fc401b89a10eea)) (q (w 0x16a40f98667033a 0x20ec04182ad0412 0x32de2eb85d9172a 0x52c094893701d5) (w 0xa6416980e30eea 0x32dc0cf81bd0fe2 0x20c393883b0136 0xa1c63e8caf172a)))) (q (q (q (w 0x32546428213041e 0x107c2ec819b10a6 0x32c442c85d70836 0x83c64c4727855a) (w 0x2e562ec87c30baa 0x2a0c23780c311a5 0x190c3338cb90fe2 0x55465a8b950b52)) (q (w 0x32c439387c30526 0x83c2eb820904ae 0x176420f841b082a 0x32540cd8853190a) (w 0x12ac3204727855a 0xa346498940972b 0x107c20d841504ae 0x3ca63ec19b10a6))) (q (q (w 0x32660ed8c9380b6 0x16c0e88b8b1129 0x82414981551932 0x32543938c7d041e) (w 0x13c25c5c7c304ae 0xb443418641099e 0x242c981610672 0x1cc3684caf8d36)) (q (w 0x32bc0578c7900ce 0x7740bd817302f2 0x95c64c81a51716 0xa640cd881d0b9a) (w 0x1f0c63e829302aa 0x325410782090e4e 0x32625c5cc851956 0x67c63e829302aa))))) (q (q (q (q (w 0x82412b87c31716 0xa4e3938c95041e 0x27e25c5c0dd09ad 0x95c14389410b7a) (w 0x16dc541828910b2 0x105420f87270526 0xa4e0cd88530836 0x66c4298c8513e1)) (q (w 0x1b42393c2930fb6 0x25944a0c0c9019e 0x154099496587a2 0x14c09949f98026) (w 0x2f8c1c64a838026 0x31f6064810498f3 0x52c3d389b518f1 0xa4c3ed4c79992a))) (q (q (w 0x26843f84c7998f2 0x31e43ba883b0e4e 0xe2458a8b3298f3 0x325414987db01a6) (w 0x2cce0cd885318f2 0x3ac4d0814b0ee9 0x1c9c3ed87f101a6 0x20ec0288c950526)) (q (w 0x66c4298b3307ae 0x79458e81c49667 0x83c2eb85b10b4e 0x2ccc0cd88530bb2) (w 0xa4c3ed80d30e4e 0xbec4a9419b992a 0x66c32886530582 0xa4c3ed866301a6)))) (q (q (q (w 0x16f4148419b992a 0x66c10782090b72 0x1c9e06580f08527 0x16c3aa815701e5) (w 0x17642d4819f03b6 0xa3c2eb87c304ae 0x2c7610782090336 0x199c3f8833111f9)) (q (w 0x66c4028257163a 0x147c09a88f891fb 0x223c02983670eea 0x71441d83311342) (w 0x16ac33386650fe2 0x201412b85d90b4e 0x2c76107819b0bae 0x27e2599c05511f1))) (q (q (w 0x83c1098353083e 0xe405c838c98f3 0x23f447388448073 0x32160cd87f1100a) (w 0x20ec33283d7179d 0x176410785d7190a 0x25543ba4b1d963a 0x76c02d875511d6)) (q (w 0x23f442287c304ae 0x20141078209051e 0x199c2d4819f0336 0x23f62eb85d9163a) (w 0x66c40282571551 0x1dd42a187a292ab 0x25540a28137108a 0xa4447e862b051e)))))) (q (q (q (q (q (w 0x66c402820f0412 0xa8c59a47a38eaa 0x7740bd87db12ab 0x224258ec84d0f86) (w 0xa7426a84d90a6e 0x1f6c18682b30c7e 0x1d54164881d12aa 0x2c74030895517a2)) (q (w 0xec41ec800b007e 0x66c40282570836 0x20ec426882f0f86 0x2e943ed4b1d8eaa) (w 0x67c0ea817102f6 0x1e8c3aa8b1d0b62 0x95c2ec85d70cce 0x16cc42682930f86))) (q (q (w 0x66c104829111fa 0x95c47447a3841e 0x66c3d187f1100a 0x1e8e0cd88050626) (w 0x23f62ec85d71455 0xaf43ba89370259 0xb5417d81350232 0xcc434188e906ce)) (q (w 0x83c0cf81df06a6 0x1e8c12b841f0426 0x4660cd88050592 0x2ccc58189650ea9) (w 0x26841b38775026a 0x16ac332883b0662 0x83c2eb81190b52 0x1e8c12b85d90836)))) (q (q (q (w 0x4660cd88050592 0x95c49bc30b06c1 0x4643ed819b100a 0x4660cd88050662) (w 0x33c0648c790719 0xaf409b87550eea 0x2e142d8830b0fb6 0xb242ec87a70bae)) (q (w 0xd8417d836703ca 0xcc412b87a30232 0x1f6a4b2c19b100a 0x194c15f8a2b8616) (w 0xbec4b281eb0c86 0x1e8c12b811906c2 0x4660cd88050662 0x6f40f5c8bb09c5))) (q (q (w 0x1e8c08c87f10cce 0xc9449b87da92cb 0x264458ec2d70546 0x16c4149896507b2) (w 0x1fc433381bd11fa 0x176420d85d70232 0x1e8c0cd880504ae 0x46428f80068233)) (q (w 0x2cd644787f092cb 0x147c0cd880512ca 0x4624b2c0570232 0x2e160cd880511b2) (w 0x6f447e8b1d1365 0xf6426e8b850fe2 0x201412b841b12ca 0x137608c87a30336))))) (q (q (q (q (w 0x17642eb866718ed 0x25945c287f092cb 0x23643f849658f46 0x34465948d991fa) (w 0x66c46c880491fb 0x259426e82930232 0x219442941198f46 0x66c40283310232)) (q (w 0xa2c0a087348527 0xcc41b3829310b2 0xa4e0cd880504ae 0x1cd4145886510b1) (w 0x2f2226ec11910a6 0x13740cd880504ae 0x1e8e14987f113ea 0xb5246cc2a305b1))) (q (q (w 0xc4c402496589a6 0x12a426a49b38336 0x87c1118580963b 0x1b45f186d0970b) (w 0x82406983209793 0xcdc3ba43218426 0x21344ec8bd0979f 0xfa40b883930b1a)) (q (w 0x162a5e8c5d503ba 0x324c5e84c778cbe 0x1a0a5e8c82f04ae 0x147c2a18bcf979e) (w 0x2f441d884e118f3 0x66c402875502ae 0x32161928caa97a3 0x66c4028683111e)))) (q (q (q (w 0x32565cc85669927 0xa4424f8c930a3e 0x20144ba87750292 0x8240cd828f0eaa) (w 0x21145e8883b041e 0x83c104819b051e 0x236a5e8c7a30f86 0x2f3a53cc1a714f2)) (q (w 0x19a41c188890a3e 0x1a7436f4bcf895e 0xa84269844f0782 0xb5434080410046) (w 0x328446d8a7903aa 0x1b7e0d38331111e 0x2bb44c48aef0715 0xd541704aed87f6))) (q (q (w 0x83c63282ab0a86 0x1b42577c6690426 0x1b4447f83cf074e 0x1e9c57683cf15de) (w 0x2f441ef86df0fe2 0x824148828f093e 0x1e8c3e18845041e 0x66c402811910a6)) (q (w 0x100a36fc81d04ae 0x106c005807507ba 0x1fc3aa40758232 0xffa576c40311ff) (w 0xf7457648ff91fe 0x2a7a577c1190836 0x1d4577806b0122 0x20ec4ba877502a2)))))))) (q (q (q (q (q (q (q (w 0x211424f8bd10dbe 0x824148828f082a 0x66c40287a3041e 0x27ec2558a3280eb) (w 0x1b7e40e85cd11be 0x1ac54fc09100b1 0x263430486bc80d7 0x1b440578a330d2a)) (q (w 0x1b7c1d8806b077e 0x15cc2c1817702fa 0x173465383a7109a 0x83c104828f103a) (w 0x23ac3ba8525151e 0x1e8c08c88530f86 0x95c0cd880500ea 0x127447f46df8726))) (q (q (w 0x83c1048291051e 0x20ec36f819b0f46 0x1a0c19281328dbf 0x1b7c1ee80130122) (w 0x152c29288eb0eea 0x107c20d82131076 0x83c104828f04ae 0x66c40281190f46)) (q (w 0x2fe2099c0750aa2 0xd9c192899b1246 0x201412b81450dbf 0x1f0c53c87f10336) (w 0x1d4402811910a6 0x4ce099819b0f46 0x127409983b115d9 0x83c1048291051e)))) (q (q (q (w 0x28aa099c19b0f46 0x95c36f48ff8546 0x213236fc19b100a 0x1f6c65c82b302f6) (w 0x2fe414b864b0546 0x248e3e1832506b6 0xb740cd88ff1009 0x1b7c49188ff86c2)) (q (w 0x20143d182570cd2 0x1a4c35146df8336 0x236c02f80610542 0x69c1988ca105aa) (w 0x207426586df0fe2 0x1f0c099882f11d6 0x1d43d1811910a6 0x1a8e12b819b100a))) (q (q (w 0xed453c8c850d05 0x20bc351883b0a4a 0x66c40280750266 0x1e8c3e1811910a6) (w 0x4ce1da899680eb 0x1a8e1df80e5137d 0x32aa36fc6ad0d79 0x29e23d1c3250662)) (q (w 0x201408c88530762 0xafa491c19b0f86 0xafa4cbc6430ca6 0x265c27482970c92) (w 0x75417d87db02e2 0x248c47488db193a 0x66c402833104ae 0x214c14987c3034e))))) (q (q (q (q (w 0x20141988a490232 0x2abc34142bf8336 0x7ae33481ea9247 0x26fe2728b1701d9) (w 0x201412b87a311fd 0xafc3f886690336 0x23fe06982c0857f 0x201412b836105f6)) (q (w 0xc9432187550336 0x24da515c2d705ba 0xcdc1b04aed864a 0xc344974aef8616) (w 0x201451587db04ae 0x1374148492f8336 0x8241078295013e 0x26cc474409f8336))) (q (q (w 0x201449787f104ae 0x259434142958336 0x13760d3833114f2 0x1a5433e80b11381) (w 0xfa40e8805f0b3e 0x16444178393076a 0xcd442686bd0b7e 0x5e40bd81730656)) (q (w 0xacc15a836102e2 0x1fc415187db061a 0x8243e1829109ba 0x17642ea85cd041e) (w 0x214c03a8257103a 0x20ec0cd88050232 0xa543258297057e 0x23a46428360925f)))) (q (q (q (w 0x25960cd880504ae 0x2bf43f88c47111d 0x2e143ed82a30602 0x289c3048965061a) (w 0x1704417884d0ae6 0x214c40e85cd0b8a 0xa5415f883b0232 0x66c4028075125e)) (q (w 0x1d43d1809e80eb 0x72203ac19b100a 0x15d204fc04f03c6 0xa560e481c700ae) (w 0x162a15fc05709c9 0x17642ea81e503be 0x24843ed41df80ea 0x75417d830b02e2))) (q (q (w 0x19f43e181c706c2 0x18ec32f84d503be 0x27f42ce859f109a 0x67c12b820f076a) (w 0x20bc0cd880500ea 0x137a3d1c11910a6 0x19a40dd83db18f2 0x12bc0cd88050836)) (q (w 0x83c08c8075052a 0x24bc14987f0925f 0x46403a820f052a 0x77a149c7a31076) (w 0x1a3431741df8cbe 0x17f442c828b0946 0x7940ef884d131a 0x175420d84150bae)))))) (q (q (q (q (q (w 0x66c1498075033e 0x20ec14a811910a6 0x1d408c820f0f46 0x1f6c4aa87548527) (w 0xe4c1d2884d0f52 0x12740e3809f07fa 0x2c1048291051e 0x83c14981c900ae)) (q (w 0x214c3e1819b00ea 0x1b0c38741c78232 0x26541808364851f 0x884276842f0cfa) (w 0x160c2bf855d0ab6 0x1004201839308d6 0x27c12b881d028e 0xec42b98293041e))) (q (q (w 0x2164145873513f6 0x66c402898d0bfa 0x213403a819f03ca 0x71c08c885303be) (w 0x66c50b88448337 0x27ec2fe83b110b2 0x71c0ef884d131a 0x1d404f819f0526)) (q (w 0x1d608c8853041e 0x227a08cc05707b5 0x1a6c35a419b8c02 0x77e03380f2838f) (w 0x5545f18b290da2 0xa46284838883cb 0x294a149c3af097d 0x11dc3ac4295876a)))) (q (q (q (w 0x5344da89a286cb 0x1e8e0bd82b28aff 0x1642497c05507b5 0x149459f496582e2) (w 0x142c4ca867e9367 0xa6c1594a2b8aa6 0x14a4303867e94a7 0x12a429684d4962f)) (q (w 0x1a643814b29876a 0x8742f68a690e07 0x19d43398369085e 0x167259fca990b9a) (w 0x29b42414bd19466 0x112c224867e94db 0x6a41df89fa98f3 0x32161958680877f))) (q (q (w 0x324e22486030c41 0x1a5264cc23f03b5 0xd82653c6bd034a 0x13b43384cab84da) (w 0x32c61828672995f 0x227a659c6050d79 0xedc34a4cb58436 0x32ee12f889e996f)) (q (w 0x6c414f86b90d61 0x32fe1918374997b 0x178c33884270c39 0x112422683e49983) (w 0x33165b683769987 0x331e19a832b0d81 0x2f54664c94101dd 0x332e3aa83b5105e))))) (q (q (q (q (w 0x1352666c537111d 0x16742cf863b0cfa 0x199c0cf88531996 0x333e19282c705ae) (w 0x21e44a08bb10391 0xb5c09886671506 0x106c109820f058e 0x332243cc755083e)) (q (w 0xa8c3aa86671322 0x14c082812a9323 0x84c10781c90026 0x190c1904a83883e) (w 0xa8c4c88a8305ba 0x2132190c755029a 0x6ec4fd894112ba 0x254a4c8c755033e))) (q (q (w 0x332c4c888bb0626 0xa8c19086a110a6 0x53466786830a3e 0x1d5440289750eea) (w 0x26d45e48a828643 0x5342a1857f10e6 0x19a416382dd06aa 0x1e9c15183211076)) (q (w 0xc863aa8213041e 0x311c2f187850ce1 0x20742e683610602 0x1e163408605121a) (w 0x1e1430d8b110ce1 0x1a0440286170d16 0x16cc37947858a3e 0x1fc03986330da2)))) (q (q (q (w 0x3b4026809b093e 0x106c10785d701a6 0x23e43aa80750baa 0x214c3aa814d041e) (w 0x1e1442c851f09ba 0x1d544d08775029a 0xc843f88331111e 0x1b404d4785900a)) (q (w 0x106c1078bb101d6 0x23e40968c7d0eaa 0x84c1a98755083e 0x1e143e188bb841e) (w 0x1d544d08775029a 0xc843f8888f0a3e 0x1cc4d14785900a 0x250404d885301da))) (q (q (w 0x1f0c1d88b3314f2 0x53447c88bb09c2 0x147c20d820f0f4e 0x201419087f1111e) (w 0x22ee3aa87851076 0x214c47cc66512c1 0x147c27083b114f2 0x1e1441d8805111e)) (q (w 0x2f22190c3210fe2 0xc843e180f3136a 0xc4c4bb43218eaa 0x22ec3ba8321026a) (w 0x34c3aa4321900a 0x1e145d587548f0b 0xb7c3ba43218642 0x28ca45dc51f0a86))))))) (q (q (q (q (q (q (w 0x7740ed817902e6 0x16c24a0c81d0b9a 0x143c20649538cce 0x311c361867f0c06) (w 0x17341b083350656 0xcac6234991903a 0x97c30d867f0d02 0x20742e6890d1322)) (q (w 0x97e3398675085e 0x214a4c8c0cb0ea9 0x76c4a0819f1432 0x25061b083250656) (w 0x25242e3819f12a5 0x1a0c1ae8b3f0af2 0xf6431985670a3e 0x9ac39a8bad093e))) (q (q (w 0x2644076805b1282 0x175c36880af0556 0x1d42ec85d50836 0x132c18686750a12) (w 0x1f6c4ba8775029a 0x1f0c42c87550642 0xae40b9880a815f 0x254e40e85cd1293)) (q (w 0xda41b08335021e 0xc42604a33807e 0x28cc53489529507 0x3bc05780c3007e) (w 0x53433a87c3136a 0x1d544ba877504be 0x201419087db061a 0x264436840af908a)))) (q (q (q (w 0x26d4077806d04bf 0x1dd40a680af01e6 0x2114402875512ea 0x2bc5e7883a815f) (w 0xd8a057c805108a 0xcc44608953821e 0xc3433a80af0fe2 0x211419087db100a)) (q (w 0x8246418cbe815f 0xc840ac80750426 0x302412f42098eaa 0x20ec07989b501de) (w 0x8263aa81590412 0x1d5446080c31721 0xc843ed89a10eea 0x1f6c18c82090fe2))) (q (q (w 0x1cc635425f8642 0x1a1c07683f7094a 0x30c2b4856718d2 0x1e9c33a88c10a12) (w 0x13840ac841b082a 0x20ec45d83190eaa 0x2bc10487f104be 0x2be42283210fb6)) (q (w 0x21e2104c49f0c69 0xd9c39a83250292 0x51405787551226 0x23ac3ba888f0fe2) (w 0x331212fc0af04da 0x154403a868918fe 0x2db41bf4321815e 0x2bc2a880750d12))))) (q (q (q (q (w 0x1056284836487ef 0x26843ba814b07ed 0x97c40283210fe2 0x15442a587550c2e) (w 0x1494265841f0836 0x11e439a425f815e 0x154434643218ab6 0x156a1fbc359015e)) (q (w 0xfdc31a846b028a 0x149403a85d50bae 0x1f0c12f8859015e 0x29d432182da84bf) (w 0xa8c63f878516da 0x2db451a43f7815e 0x52c05780750d06 0xfdc3f889a10eea))) (q (q (w 0x14943aa825f100a 0x26c443c425f815e 0x106c2a8854b0a4a 0xfde05784cb083e) (w 0x11e431985c5105d 0x5242ad873508d6 0x25d43ba83f7026a 0x1a84429897d10b2)) (q (w 0x1d42ea85d70546 0x1d5412f80af0a4a 0xfde0578525166a 0x97c1fb81e91009) (w 0x97e05785510eaa 0x266a1fbc145015d 0x52439a878584d6 0x227a3d3c755026a)))) (q (q (q (w 0x69c09948458896 0x1f6c59180ae90f3 0x190c2d8425f84be 0x23ae07286949177) (w 0x166a351c1ad0d45 0xd8a489c23f0486 0xb1c19283f787ee 0x264612f883b0cd2)) (q (w 0x59c3208c2b0819 0x188c2fe8603085e 0x20bc23b8c570aae 0xacc061817b11a2) (w 0x1d5440e85cd056a 0x17c4174167815e 0x21340bc8a910d2a 0x67c429893303aa))) (q (q (w 0xa74170897d1282 0x1b0c35e8167052e 0x19a440e85cd0bae 0x4d4192825f1076) (w 0x9b41b481470e6a 0x26443ed80af151e 0xa5c55a4167866a 0x250615981d51267)) (q (w 0x9b44a0817302cd 0xc9412f883b0cd2 0x30a20b3c9910fb6 0x6ec15a86d10186) (w 0xb6c16b82970556 0x1d540b387c30da3 0x1f6c12f883b0cd2 0x59e42c83251322)))))) (q (q (q (q (q (w 0x17542eb868d0c61 0x28ce057855100ea 0x67c5fc865b137d 0x30c33487550836) (w 0x30c4698754937f 0x1436286840c956b 0x15642ad8c4908da 0x26fc55a81db06ba)) (q (w 0xc9412f883b103a 0x1b0c4a787750f4e 0x26443ed80af151e 0x1e9e41785cd066a) (w 0x202c31e81a91899 0x214c41787a7056a 0x213451985b30b7e 0x20742e6817b02e6))) (q (q (w 0x1f0c4c887db02ce 0x24720d4c805066a 0x15642ad8c491456 0x25041ae82631526) (w 0x20742e68a8f0352 0xc9412f883b0cd2 0x1f6c05781670c2e 0x1b443e188051322)) (q (w 0x97c41d86690eaa 0x201419289910fb6 0xfda0b3c80507ee 0x20140b387f10662) (w 0x23d40e782b282cf 0x2435341a986c2 0xfc427241cf9876 0xfc6077875486bb)))) (q (q (q (w 0xfc409a81550641 0x16442c5835d105e 0x30c0b8817b109a 0x17642ea82b50566) (w 0x97c41d80af0eaa 0x1f6c14b864b02ce 0x19a461e8aa505b6 0xc863e1825f1076)) (q (w 0x15621aec143015d 0x2bc3aa835d0522 0x5545b683748523 0x2bc03a82910e6a) (w 0xd763aa825f1076 0x1d5446881430e69 0x2b4a1f8c135015e 0x3b42c883b100b6))) (q (q (w 0x1754257865f09ca 0x20bc09a87550bb2 0x97c41d80c307e2 0x9d455a8ca087ef) (w 0x172419c833d0c2e 0x190c3328cb910a6 0x4d43e185cd07ee 0x97c41d80c307e2)) (q (w 0x173632f859087ef 0x11e403183ed0726 0x17541f8882f07ee 0x30c3e180af0bb2) (w 0x214c19c8a2a87e3 0x17542eb86330b66 0x11ac0578075103a 0x1cd40aa88d080eb))))) (q (q (q (q (w 0x216423b847d105e 0x15642ad8c4900ea 0xd64057875507e2 0x2134061832506ba) (w 0xacc0b8817b02e6 0xd743ed82991182 0x59c19283210fe2 0x79439a40758f86)) (q (w 0x1d5412f883b0522 0x1b42148c16703cb 0x97c41d83250cd2 0xa443ed875500ea) (w 0x30c4ac87548643 0x1cd40aa8bae86bb 0x156c5d4882f08f2 0x30c3aa80af06ba))) (q (q (w 0x1d419087f11182 0x1a0c14887db02ce 0xe24284890080eb 0x2bc12f883b0eaa) (w 0xc2c03a41678fb6 0x59e0f2880502ce 0x1d40b383190fb5 0x15cc44381d880eb)) (q (w 0x23f43aa416782f6 0xa4623b855683cb 0x2012190c1471769 0x147c1c187f114f2) (w 0x214c1d8825f1076 0xfcc1ed435d80ea 0x106c63484c501da 0x19941ae814b0c86)))) (q (q (w 0x1dd43e184e109c6 0x147c25787550a56 0x2bc03a825f1076 0x41402a812a87e3) (w 0x52c1f880cb03ca 0x1994295877506ba 0x1f0c25784e109c6 0x2bc3aa841f0426)) (w 0x1d428f825f1076 0x6bb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,12282282078),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(28,7342691439533838475398),(36,56631425687559),(50,91816133935174),(53,7416482921627595710599),(58,1925214),(79,1035925232752582793),(80,1013430876397371487),(81,7047444454062500708488),(87,1925216),(95,1491011),(115,14757638469841737367558),(140,1035941177416278183),(146,4362510367),(153,463922444504735782),(157,35737349382161),(175,1182075622925584638699248678375628351238979588),(176,222108194734179),(177,4990047236500344315685013342699654),(178,218259904036963),(179,32040334703960659788636198),(193,10773348923201055662084),(194,10773348927599370608644),(196,8560081978854747472005),(204,810742502202318980),(205,18777597050402363529304283675741339692),(206,1026919682631049348),(212,19647332235249081842548777),(215,262460819745340580137078677510),(216,10847144907794660253702),(217,10847144912193109417990),(226,819750800968704134),(227,1328598175166021636),(228,1035923583082487942),(229,1035927981531652230),(231,1744450652739608897727085804568580),(239,87971199066247),(242,15771803782),(244,1008912431551160473),(245,122060220588198),(246,86871083065377),(256,1806001728584532012),(260,77380144857966263972266129),(275,110513066672275),(277,633898146676450631113330262220),(278,1098977826827509908),(279,810740302977540228),(296,67102983767833649421090950),(303,1925207),(306,831924723608170158329017245737),(314,277330607695589446404865884176),(327,1652879341253935148),(328,508960090515800137),(329,73752887702697371646886020),(330,508963389520404553),(347,454892702778335252),(350,103366241058964),(351,1108003719927357575),(355,135252682399925),(363,12752183462),(367,6308683807),(378,40878466961410820634091620507504132230),(380,9224227824150620070042),(400,436884902143926289),(407,292766964819165215),(419,8633945526239057166495),(422,106113543643272),(430,1925288),(434,508960090381541449),(441,463918595744276548),(448,80273342496835),(449,14899929271),(452,120960708944025),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(461,1459208065542299652),(462,1459221259950268420),(465,8560226111637156855941),(471,1026932878649892996),(478,463924642990972935),(479,463926292795170823),(480,12027664488512367419398),(481,12027736546106405347334),(482,12027736550504854511622),(490,125908847050953),(492,963883583378350214),(493,1035941177416278150),(494,1035945575865442438),(518,15053020595190753755202),(520,923326993851793540),(522,995357646566121545),(523,932334193106534532),(526,986377388634980484),(528,119860593524899),(534,490936345016475718),(547,56631426162767),(553,4058707082415199346758),(554,62128246087753),(558,8191295734861366821023),(567,454893802491289620),(570,55530505183249),(598,1801489334743490578),(602,135254830178519),(608,14765555860),(612,34088551882774),(622,463918594737496105),(624,14899929286),(627,123709488226505),(632,1801492083522560018),(637,16846135482),(642,1031424932129833108),(646,123314344747336098625716290),(698,14430027959),(701,490947890223923237),(703,69823768117495329786683545),(707,12818505759),(710,1062977070777794724),(713,144296340263207871467024375518977994047492),(725,1071984270166769830),(727,1031423831812808851),(742,1062975421309026468),(749,16846110906),(758,13429734148748914294828),(763,131957301805228),(764,130307430383788),(773,13503521126143398363182),(776,131957436235982),(777,131957436039342),(778,131407076245678),(821,74357940935341591244529842),(822,131407076188334),(828,6778748973),(839,1751936540138848260),(840,869299192425062449),(841,1769950938648330244),(842,1787965337157812228),(843,1810485),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(847,609140252437304072374580404372),(848,127005875388585),(849,56630687752199),(850,3252503),(853,3219749),(854,3252517),(855,2028404386586195586886435954900998),(857,3252519),(859,3350823),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,14499618272979467206722),(864,1819512527466643500),(865,1842030525603495980),(868,3350833),(874,3252549),(875,3318085),(878,3252551),(879,1319612968828518444),(880,14794766178158820032578),(881,14942340130748496445506),(882,14610298737421724516418),(883,1824007332880343058),(884,1787978535861379090),(885,15053034108739421585474),(888,2990417),(889,125357748822163),(890,8781695141208258961583),(891,80273342496875),(892,12950091770787864870978),(893,756685010740740136),(894,1026900988382969956),(895,900800198816596040),(896,864771401797632064),(897,1643872141999194156),(902,1080944183911415920),(904,963850593599782998),(905,819735405523927094),(906,1035908187637710950),(909,589329584920792349826102902918),(910,1053969319149887660),(915,10268860552),(916,83572682702980),(924,73753035317191154398240964),(930,423386197419933718),(931,1008886589873487968),(940,53332488675408),(946,532374368221125806394300375188),(947,711649014467035166),(956,14764515349),(958,118210789040294),(960,1153045214430617760),(961,810728206269186100),(962,292763115588943889),(964,8486470663287281696936),(966,486444288650321940),(967,123160269398220),(969,35737684967444),(971,905329640121639065),(973,761196308224704645),(975,77380144848956866029813934),(977,454896551270432809),(980,463926291520200745),(986,1031434826593501244),(998,454900949786730537),(1008,125908847091913),(1009,8892371098750474723463),(1019,2150098844208105591415719610859524),(1028,110512261300377),(1029,2150098844208105591415721020260358),(1031,1085493419378811016),(1033,134705678049449),(1035,8892362091551219982469),(1036,73752887617113034063028372),(1037,8560329705973257527462),(1039,8560329705973257527465),(1040,8855301951524280041616),(1041,16106971203),(1042,8117382633035467374724),(1058,2251609936497483573855380341899308),(1069,35738154885151),(1070,463922444504809545),(1071,463909248217432086),(1072,6510010399),(1073,1071984270166614182),(1074,7584145470),(1075,8302039248048467902494),(1076,51682885394454),(1077,47832447229983),(1078,125907571474579),(1079,115462211281029),(1080,119859049816219),(1081,123705729687688),(1082,60480052568134),(1083,120960373399705),(1084,3800452665382795665449),(1085,869283249036984350),(1086,689125516221349918),(1087,999917328266281095),(1088,73753182891143743537709225),(1089,118210252169394),(1090,127008023134409),(1092,1108009217821393055),(1093,1099002018231066825),(1094,122060220735623),(1095,6308765751),(1096,19949268407121976427069444),(1097,8633945523490613698722),(1098,30240126828564),(1099,120960038019220),(1100,9445818439364976648352),(1101,9445818456959310438560),(1102,756688860037414952),(1103,262470492037476332793191841836),(1104,134153036538003),(1105,7933005284632488460420),(1106,91812442480648),(1107,14647174191377277050886),(1108,55529901023268),(1109,62129319952446),(1110,1044947826982305928),(1111,1053947328648847525),(1112,6641553030194527731764),(1113,7895931627206777421888),(1114,869284349085950048),(1115,127554691555464),(1116,123709488152735),(1117,9039976579837755703462),(1118,7010483411371183726734),(1119,1153045213624926301),(1120,32989040254996),(1121,131957435981998),(1122,77379886544987041975279776),(1123,118209782366374),(1124,14429741110),(1125,8892235973167320187016),(1126,4362526752),(1127,794684),(1129,87971199090697),(1130,110511657263249),(1131,1810492),(1132,1107989974220185766),(1133,35737819299878),(1134,1044961022799585444),(1135,53332153090118),(1136,13540387581146570522690),(1137,2271904730338006202848682145497134),(1138,108307264643142),(1139,53332152950839),(1140,35738154885168),(1141,119989097627488584571437060),(1142,1837524729771737138),(1143,604187283354563639420124758212),(1144,32989040255012),(1145,1548396),(1146,34088551882790),(1147,454892702778163205),(1148,15503966423),(1149,753729),(1151,1098981675319574681),(1153,454892702644117542),(1154,12148015257),(1155,486444289657053225),(1156,1080989267109191734),(1157,35737685082132),(1158,7583834157),(1159,6510329888),(1160,62126568210481),(1161,56631426015279),(1162,884789),(1163,1153027620096827559),(1164,633898146676450631113330000044),(1165,117658348167263),(1166,33853834118372087590035500),(1167,6174646341),(1168,1098981675453816996),(1169,14428987454),(1170,8634116660276118233255),(1171,1564782),(1172,1941596),(1173,9003042535651304448173),(1174,9003056068993060470853),(1175,1035941177416278159),(1176,8633945525140149616802),(1177,1107989974219120679),(1178,122602056810528),(1179,35738289086512),(1180,391851654179504150),(1181,1044961022799282309),(1182,1080950779504222263),(1183,47833453846550),(1185,53332488675360),(1186,7584129116),(1187,884833),(1188,262463237818372264576912883718),(1189,135254360342623),(1190,125908846542981),(1192,9224480056518695641235),(1193,418870503634599957),(1194,8412539555860442194052),(1195,10738671637),(1196,10268868641),(1197,6510313503),(1198,1031424932129874068),(1199,794655),(1200,16510599383),(1201,7583735853),(1202,9003074083391570214949),(1203,292766963879641105),(1204,53332488495135),(1205,8302025743298779676831),(1206,6778658893),(1207,8560226109437798293637),(1208,134154848600212),(1209,6308765727),(1210,5839003679),(1211,35738154696735),(1212,113260906135695),(1213,495452589698629654),(1214,7584145502),(1215,262466865186185465618499887131),(1216,105565935476894),(1217,9076811512392852299974),(1218,1108009218089869510),(1219,135254360244371),(1220,118210789040275),(1221,2292182188181057955849465059819566),(1222,60480052568102),(1223,9003038032051945513128),(1225,115461875736729),(1226,33551491928950896100589612),(1227,135802303979684),(1228,1941725),(1229,35737685065760),(1230,91819959591047),(1231,9445746396615688069265),(1232,5838921759),(1233,1040453574143000708),(1234,62129655570480),(1235,1153045213624926303),(1236,633898146528692006745246269599),(1237,9445746393866908729503),(1238,9445818456958974943392),(1239,7584129084),(1240,1564766),(1241,824215363167903817),(1242,10738671749),(1243,13154549853),(1244,9445602264932722991264),(1245,633898146528692006746655572128),(1246,1040435979809603759),(1248,463922444504735766),(1249,633896029395852146353091379345),(1250,73751411787505797157691526),(1251,4706034071859358359526735292186756),(1252,5838979103),(1253,77379812613877415105822880),(1254,9076843046387410083975),(1255,756688860038086696),(1256,124807187701924),(1257,508946894630821896),(1258,124806717800596),(1259,8781690634858913120422),(1260,118210654806169),(1261,123709756727494),(1262,8892371100950437871782),(1263,360328106927792145),(1264,633898146528692003997742284960),(1265,127005875388551),(1266,9445818439364506919072),(1267,596749970199337129031635107975),(1268,609140252437344605872013459604),(1269,1031423832416747653),(1270,1108016912255041711),(1271,135252212621487),(1272,127006345191605),(1273,8560329696077853819015),(1274,12282282047),(1275,12281438247),(1276,67103426665348848495616135),(1277,56631627399206),(1278,463926292795432998),(1279,15034196175),(1280,114903864623112),(1281,8892371098750475092104),(1282,633896030576466281221019943071),(1283,14429905059),(1284,1153045214430232671),(1285,12685050031),(1286,9076870068535266418886),(1287,74357461319984126634999870),(1288,1098993767732551813),(1289,135800424702085),(1290,8892371098750474584199),(1291,8892344063958369771656),(1292,1040435979809603750),(1293,8486403092793753395252),(1294,119989355976491107170304004),(1295,122407650373614628820762655),(1296,1080990366486618164),(1297,7785350250756844961924),(1298,9445818456959444811983),(1299,495452590638293065),(1300,4362526751),(1302,604181235552004010772506681414),(1303,1013416029299212421),(1304,1747438441694011396),(1306,869298093987987519),(1307,6510305342),(1308,495452590638030889),(1309,7584178224),(1310,968371786755506323),(1311,34088551628819),(1312,968380035039142047),(1313,6510305312),(1314,45633893752854),(1315,59545574077252983581696132),(1316,1826878),(1317,135254360342590),(1318,463924642386993193),(1319,60479649538079),(1320,8302025739450421870751),(1321,32989308690468),(1322,981897982156210240),(1323,247725470047715335),(1324,6308716575),(1325,7584178256),(1326,62129185767492),(1327,15301746755),(1328,876604),(1329,118211393142943),(1330,753723),(1331,7584055341),(1332,401455),(1333,6308634671),(1334,2271892347914856037619194541916176),(1335,3959873574),(1336,127008492937417),(1337,2804229396311583113222),(1338,1098981675453816980),(1339,7181475876),(1340,463909248888660009),(1341,247725470584791078),(1342,876636),(1343,50581897322528),(1344,6174548027),(1345,120956212289669),(1346,59380540940324),(1347,454917440850272261),(1348,59380540940356),(1349,55531578957860),(1350,876638),(1351,6308765755),(1352,9076870067985376272585),(1354,7248158765),(1355,6778396717),(1356,4362559520),(1357,436892599463755784),(1358,108312969494662),(1359,7305658338148032249991),(1360,10846928735012546469897),(1361,15503909065),(1362,118210252169397),(1363,14430027871),(1364,4362469408),(1365,135254830145715),(1366,1548380),(1367,14429184071),(1368,7181475908),(1369,1099001469012164756),(1371,579421832775745762476176982148),(1372,6174679117),(1373,2271899778577775274351287710793772),(1374,15053047628335000698926),(1375,14905446628855839596585),(1376,74357830281905344559374511),(1377,981902380337037398),(1378,968389382095954055),(1379,2150168177918171692144604718940204),(1380,463926292258414633),(1381,14899929159),(1382,9003038044147445563524),(1383,8560113501852780404871),(1384,463918595878494230),(1386,604185469744410227750362218644),(1387,794689),(1388,14942340134597927993410),(1389,14610298741271156064322),(1390,8228216242957416915008),(1391,8855446076609772716231),(1392,8892384591956164354210),(1393,508962288800735305),(1394,441397847687356439),(1395,1080983771162443888),(1396,896315842521899142),(1397,118210990350469),(1398,105007722962992),(1399,35737685065759),(1400,1044949476249747589),(1401,1098993770954137747),(1402,2251617368974197336859888805330988),(1403,1035914783298019358),(1404,508966138433806377),(1405,72241878047169870420320452),(1406,55531914502217),(1407,12027664488512367419431),(1408,463904850171019311),(1409,589329584920792348176835461254),(1410,7248289845),(1411,905331838540906661),(1412,9445746389468392456351),(1413,1035950524204638342),(1414,62129789771824),(1415,905323041642455173),(1417,125908175888532),(1418,1810621),(1419,6913007695),(1420,74357424422001728391020681),(1421,945863686035488921),(1422,51683154124870),(1423,9076622340863711936647),(1424,62129185497141),(1425,794677),(1426,131404995559591),(1427,508960090515644448),(1428,56630956449865),(1429,73752592509750147162587270),(1430,63778253305456582278062212),(1431,1035950523265114246),(1432,87421443252359),(1435,73752887527039391577047172),(1436,9113515823514512384134),(1437,103366241173652),(1438,74357719601440899886145702),(1440,73753367372096930460377261),(1441,9003074085041173471396),(1442,16510542022),(1443,9445818464107209556049),(1444,12752183335),(1445,7584071759),(1446,62129320009796),(1447,10810269458237556883522),(1448,134155184300228),(1449,1099004217925451977),(1450,8486358058452787724422),(1451,77380144848956865694474416),(1452,9445818456959444656288),(1453,35737819324438),(1454,134155184259205),(1455,9002898420463094104198),(1456,47832447107091),(1457,968373436022988947),(1458,262470492037476332793527459884),(1459,604186074354943536044875022504),(1460,508960090515300369),(1461,125907571515539),(1462,1548385),(1463,53332488675359),(1464,74357424408490929240473734),(1465,9445818456959444811977),(1466,999920077985431700),(1467,7674750867053080682629),(1468,9445746397715199697049),(1469,74357719601440902302261449),(1470,1031427680908943508),(1471,88859848212345678522023942),(1472,4362584096),(1473,6510092343),(1474,55531914371117),(1475,10268770437),(1476,1013428127148531847),(1477,423386199232012307),(1478,1013431976714305617),(1479,1040457421293019305),(1480,106113543643284),(1481,3691421716),(1482,53881908641811),(1483,87971198312498),(1484,1810497),(1485,62127574949958),(1486,127008023134406),(1487,119860593524888),(1488,70126147096801536703266948),(1489,8634089656273023344775),(1490,100617461989529),(1491,135254360342735),(1492,110512261243028),(1493,123708011389076),(1494,905310946544746641),(1496,761195758468890769),(1497,134154513129620),(1499,123708817047700),(1500,122060220784775),(1501,125908846977172),(1502,12684501093),(1503,9003074084491283415241),(1504,62129319977047),(1505,963858841547317340),(1506,134155116699796),(1507,114905475432540),(1509,35737819324436),(1510,35738289143825),(1512,17614360274996717775038350706438455300),(1513,1031445274437263513),(1514,110511657263239),(1515,14965727263),(1516,8302034753246612496544),(1517,62129319632927),(1518,2150170650171030010138756093460486),(1519,13490135173),(1520,508967235931873297),(1521,99516540985491),(1522,131957301805245),(1523,927845989125062799),(1524,999887088878043199),(1525,127008023060627),(1526,14647102120587555913734),(1527,1098993770953908371),(1528,1049465172316979241),(1529,8560329696078257004680),(1530,53330676531260),(1531,905311496300560519),(1532,968378385771675814),(1533,8892375602350102446216),(1534,7584129089),(1535,99517749035161),(1536,1008928926910234782),(1537,135254091743415),(1538,252559716987521837668862312452),(1539,13221699717),(1540,118209782030471),(1541,1008928925903593630),(1542,6510272574),(1543,72846082459332233862955144),(1544,35738289143839),(1545,4362584095),(1546,4362567711),(1547,884801),(1548,968374535937269895),(1549,1013416029299310728),(1550,1098994319703179412),(1551,9445602264933595340953),(1552,125908511432852),(1553,14966202471),(1554,9445746381771072995481),(1555,7382769751),(1556,92919001415813),(1558,963857188186144800),(1559,436899746289025041),(1560,53331213156369),(1561,7896075746796725084252),(1562,117658348167200),(1563,1008893184392749111),(1564,6174548013),(1567,122060220211335),(1568,1040455223679312073),(1569,68916520255867863820468377),(1570,7382720599),(1571,262472003526792244406432153644),(1572,53332622811168),(1573,17115798285296357108853676720672382980),(1575,423386199231815687),(1576,9076870068535266042022),(1577,9076870067985376010409),(1578,8892402627796626940069),(1579,508967237542551600),(1580,1008926177124515936),(1581,262470492037476332790507159556),(1582,122105418783588137889505312),(1583,6510329921),(1584,56628540252207),(1585,122060220809399),(1586,122060220588179),(1587,9445746396615688069273),(1589,67103316016415099577221252),(1590,7584186447),(1591,47834259382345),(1592,13503521126143398363185),(1593,120959769190533),(1594,990906280721301637),(1595,1062977070778040484),(1596,663631),(1597,1071983720276615337),(1600,14429904958),(1602,7382507579),(1603,963883583378350217),(1604,9999671349),(1605,87971198328885),(1606,16510541886),(1607,5192853998051469872759626200776862),(1608,328789163828871185),(1609,62128782958640),(1610,1013431975908999233),(1611,107764287692953),(1612,283753167957860360),(1613,4095641109555126394930),(1614,463904850171043881),(1615,10738671763),(1616,463901001410486280),(1617,2150158273491163044391432973639684),(1618,92919471218823),(1619,17613609726801645310645872814238875652),(1620,62129185620016),(1621,508942496182009897),(1622,999917322159054886),(1623,7248535643),(1624,7248240693),(1625,14610330274165867102252),(1626,2150158270771006118243477641109550),(1627,119989097659022580941733892),(1629,18777495598732707710884520403124232236),(1630,2150187974379703077300932383662086),(1632,7584202829),(1633,52232104517700),(1635,1819512527936544812),(1638,47833118335007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690532,get4 s2690532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a1f8c64309c5 0x1d5420d81e51752 0x27e41a6835283cb 0x14ac3ba81e500da) (w 0xe0c27084e30cca 0x84c107835d095e 0x20ec0578755083e 0x1d603a851f04be)) (q (w 0x1354057c44f0cfd 0x113405741e58a66 0x83e2f58672815f 0x7640ee82390365) (w 0x97e30e88568427 0x1a021aec25706f5 0x86c31143f78662 0x173c58288028837))) (q (q (w 0x17560bd8792883f 0x175e184817f0571 0xfea2ecc311041d 0x1b02353c5b90932) (w 0xc0433946d1853e 0x11fe137847e8e6b 0x227a3aac26d1475 0x1af23bac3bb0346)) (q (w 0x70c2d64793914e 0x19344d882da8f4f 0xd240b582148f87 0x1d416d82dd068a) (w 0x1fc62e986408fb7 0x1a0a402c21d03b9 0x1814342481d8672 0xa640b98592905f)))) (q (q (q (w 0xb94341459382f6 0x213637181609077 0x1af20b0c1610c81 0x294a429c26704b6) (w 0x303c3904859860a 0x11fe23f861c910f 0x8ba453c0530391 0xae201ac591006a)) (q (w 0x23b2117c173062a 0x167a468c2d3034e 0x17c1f448ed932a 0x69c2cf48fd876e) (w 0x25060a083689203 0x2ce20b0c5fd02c1 0x534077494f80a6 0x26fe2d985889323))) (q (q (w 0x254a4fcc0dd147d 0x15dc4df41118222 0x85603a821492a7 0xd1a462c0751189) (w 0x1d438e434780ea 0x1a7e03a869e8e3b 0x23ba48cc0751231 0x1d449848ef80ea)) (q (w 0x8ae03a822a9263 0x27824d4c0751351 0x1d445749bf80ea 0x26ee03a89ba915f) (w 0x27a24f0c0751409 0x1d400849e980ea 0x270e03a89c28023 0x6a00bc075002d))))) (q (q (q (q (w 0x1d456a401b80ea 0x28ae03a8ae0940b 0x224a519c075156d 0x1d45d1489380ea) (w 0x1d603a89249477 0x612492c29f0c81 0x2c44484a3f8442 0x54c39b4a538006)) (q (w 0x26fa549c87b0e9a 0x2d240ec4ab58d0e 0x2b4e0088782956f 0xb5c16d894f0261) (w 0x188a4a7c2a30696 0x8fc3404ad584da 0x6c3894ae18482 0x5c38a4b118022))) (q (q (w 0x2fea599c0110036 0x2b4a59ac0830b8a 0x24c2569c01b002e 0xfaa4e5c18f1396) (w 0x22c2184b398082 0x4400d86fa8117 0x2cfe0248b7e8863 0xacc357821906c1)) (q (w 0x285e0418a168d5f 0xb0a5a4c3b709b1 0x160a5d1c16d02d2 0x3945a44ba98ae6) (w 0x2ebe2e28b569693 0x16125dac30106c5 0x5ac16e4bc98bbe 0x9e41408214979f)))) (q (q (q (w 0xd441a78214981f 0x2dfe2b98b7e869f 0x30ae24c85c50c6d 0x10c261dc2ab0d41) (w 0x5c5884431802e 0x30f61a282149623 0x31363508659103d 0x27e40d8c23f0361)) (q (w 0x6f450c4c6996c2 0x31fe32c82d898fb 0xa242e28afb1855 0xdfc13f83469907) (w 0xd2461e4347983e 0x30f64c8875c983f 0xd8a65cc6050d01 0x230c6294cbf92b2))) (q (q (w 0xaca5c7c667171e 0x31c41b04c538442 0x29a41b04cc58d02 0x332e302861e9993) (w 0x1b92626c5bb1899 0x109c1f24ccf8d66 0x58e0b185ac99a3 0x16a2496c92d07d1)) (q (w 0x1f6c4f44cd39186 0x7d266ac2a3045a 0x7c34d4cd7990e 0x183e30785a8803f) (w 0x1cba66cc42907c9 0x29a46654cdb8282 0x262e2f1898a9997 0x231266ec2410d01)))))) (q (q (q (q (q (w 0x2cd450b81590932 0x17bc1d0858c99bf 0x11846078cd699c3 0x1a8462682a910c6) (w 0xcd46644c0f837a 0x101422b83dc989b 0x17ec2d54cc98802 0x338e301889e99af)) (q (w 0x17b251ac2fb1469 0x118464347038e06 0x339e24a856e99cb 0x7c2674c4930c71) (w 0x335a675c16902d6 0x1b7c0c14cd78762 0xaa430782148dbf 0x199c1a782e10cb2))) (q (q (w 0xd7e1af862299db 0x277a2c9c1790b25 0x18342d54cef88f2 0x33ce0a9875c99e3) (w 0x163a67ac60d0c6d 0x7d267bc3a9032e 0x22da67cc8b71126 0x1c7245bc7910106)) (q (w 0x1d467c4cfb983e 0x92437a40758106 0x334e66985ac8493 0x4c4094853f10e1) (w 0x21c602d83fc8253 0x1bfa67ec34b0ed9 0x33fe00d8011002e 0x33d2678c3c919e1)))) (q (q (q (w 0x199c6284cf5890e 0x2dee3068b7a98a3 0x2f4266bc19f19ad 0x2f4631e829d0536) (w 0x1a0c33f832b1329 0x2d0e2d98b429a03 0x331a681c34f0e39 0x71c0d94d058dc6)) (q (w 0x71e14d889e8367 0xaca0cdc5ff0335 0xdc2c74d0782e6 0xea603c83a901da) (w 0x27a684c05f03b5 0x1994548409f848a 0x33862df8ce09523 0x33da678c5b919e1))) (q (q (w 0x199c5604cf78cc2 0x2dee2dc8b7a9583 0x2f3a448c0031121 0x16f403a4bcf82da) (w 0x2cae3318b2a80eb 0xd1a2bfc5430afd 0x173c4c543478296 0x66e2e8819a9317)) (q (w 0x1f0a4f4cba313d1 0x1463446558caa 0x1f0e2dd8c0e800b 0x24723bac3850ee9) (w 0x52c4a7491d951a 0x282609a8a08929f 0xfa4239806118b5 0x12f41fe4c0f87ca))))) (q (q (q (q (w 0xec443844bd81ea 0x31a610b86bc90e3 0xb6a528c48514a1 0x1d9a685c64f0cb2) (w 0x94c5c74d0d8036 0xae40c087f6971f 0x12342b345d78bae 0x343e0a187168fef)) (q (w 0xeb449d80370981 0x70c1e8806a9a23 0x344e0e0821480d7 0x345640583251971) (w 0x84a68bc3351971 0x2f3c681421382f2 0x16d446e4d198cce 0x35c2614d1b8aee))) (q (q (w 0x6f433382f49a3b 0x15dc0c8893a85eb 0x2cf62fd8b3c9a3f 0x1494341867f064a) (w 0xe3440f4d218cce 0x2e3c63d481f8722 0x348e14e82b4971f 0xbfe17f830f0d81)) (q (w 0x14b4692c4a909e9 0xc0c18a86c09a4f 0x23dc1cc88a89a53 0x2b8c37248a98302) (w 0x2b8e26b8a1d0952 0x160a695c433075d 0xa6c15a4583804a 0x335e66b867e9a5b)))) (q (q (q (w 0xc2415c821906d1 0x5c00d838a9a5f 0x34c61d683ab0842 0xe161c2838709a9) (w 0x57a1c3c6d30739 0x2fc14c817b02e6 0x67c50c4d338592 0x14b425484d69a6b)) (q (w 0x18842f38cb29a6f 0x1b9442984730c46 0x1a540708a1c8bcf 0x2e2e2558b8a9967) (w 0x34e619e81a111e9 0x1c7a094c0910251 0x1d1a69dc26d04e2 0x208269ec0cb01a2))) (q (q (w 0x2f2c38948219302 0x35064c8875e9a7f 0x27e4468823f0d85 0x164c25580dd16c2) (w 0x230410f829908de 0x39452b421f912a 0x87e14c821f08df 0xb4434184cf02c1)) (q (w 0x164c34d83390d02 0xae20b0c29908de 0x2af23bcc7cd0ef2 0x31c34d48d18d86) (w 0x1e8a52bcd29018a 0x194c6214abd8532 0x31c47b4c438ca2 0xae414e8a729a53))))))) (q (q (q (q (q (q (w 0x350e065870c94e7 0x4ba6a2c0831195 0x196c16c412f820a 0x18ec26a4d478ca2) (w 0x80c10383569a93 0x35361c989069a97 0x27f26a7c06307d5 0x125431a4d51834e)) (q (w 0x35560ac87809aa7 0x18d26abc4910ac9 0x10841c74d598c2a 0x122c2a2856c9ab7) (w 0x59e0d381669abb 0x59a6afc3390d81 0x31720b3c17b14ee 0x144c2ae4c5d85fe))) (q (q (w 0x9641b3447188e2 0x2cb2289cc5d065a 0x31cc26180ed0966 0x33d62dc8cf498bb) (w 0x286247fcc9711fd 0x34c34f4c978386 0x287406d8cb28d3f 0x1e8c53987cc943b)) (q (w 0x19c0754a7382f6 0x35860be81d49967 0x17fe2ff83bb10e9 0x98e187826306d1) (w 0x1a0c33f82430c15 0x16342bb85c8861f 0xe4c2ee81710b22 0x18c4ef862303ba)))) (q (q (q (w 0x1b4a2e4c3df04de 0x70c02c49df8d1e 0x5ac6a2879080b3 0x22a606388a89ac7) (w 0x1e0a6b2c5fd1889 0x3446a14d6781a2 0x2b8e1d98ae29a87 0xe9404185c30809)) (q (w 0x23ae06e88ea9ad3 0x97e2e785d104bd 0xfac1f280250739 0x35b606288c09ad7) (w 0x1662244c48917e5 0x23725f9c63b099a 0x942c24d6f8b86 0x441c74d718046))) (q (q (w 0x270425588909ae7 0x33cc3d8489190ba 0x45c08d89c099e7 0x2e8208bc36906c2) (w 0x1441fd411b81a2 0x29145684d75880a 0x2b461858c10948b 0x167a608c0d50e51)) (q (w 0xbe26bbc97b059a 0x15c1ec42f9868a 0x136a1a2c5a70b52 0xcd41b04ae395c6) (w 0x35ee09a85669af3 0x23660de866711b1 0x35f60cb83ad0b21 0x35fe15b8a570f45))))) (q (q (q (q (w 0x97a6c0c3310f5d 0x27aa12fc85708ee 0x12bc26f4d8381aa 0xb6c32d894a9b0b) (w 0x17444938a8d0cd2 0x147c34249278fde 0x7ae16b81eb064a 0x166a4a5c319135d)) (q (w 0x2c622e9c5d30ba2 0x18345064d87896e 0x362632484de941b 0x3152493c9271071) (w 0x80c20784930c2a 0x329e0d08ca698ab 0x1b926c5c5dd1609 0x363600186950a1e))) (q (q (w 0x159a07bc0f705d5 0x12fa6c7c53f0a32 0x1fda08dc4c10236 0x11742b347f78a8a) (w 0x2e4523445d8a8a 0x4b409884c3094a 0x34c429f84b10ace 0xeb41d583a508ba)) (q (w 0x111c2248d48948f 0x13942a483da888f 0x6ac4c64d4989c6 0x278418e8a2a8357) (w 0x26e24d4c9e51352 0x84407f49b98496 0x1e160a0878493c3 0x19721a8c35105b5)))) (q (q (q (w 0x27824f2c16d02de 0x5643a549e18032 0x15041e384de9b23 0x364e53481da89bf) (w 0x15dc2d8816b1a25 0xe2c51986a69a27 0x6c0088ae71666 0x19a42724ae7802e)) (q (w 0x115c00b83da9667 0x36263218d889b2b 0x138427284ff0a99 0xc441808c4689ff) (w 0xaa444983549b2f 0x91e16b82dd048e 0x12fa1aac34b1105 0x341a441cd310a36))) (q (q (w 0x196c5d94d07862e 0x275449d4d998c96 0x2b9426b49d5832e 0x262c35e84ef02ca) (w 0x25f440e86030486 0x2b962f2867f0d06 0xa7c49284cf05a1 0x32e443281650d82)) (q (w 0x13b45b286e50dc6 0x17942178ae50a66 0x366e28b889e95cb 0x14240e98a010acd) (w 0xbaa500c67506c2 0x36763418c470212 0x17226cfc9670039 0x94c62845c988f6)))))) (q (q (q (q (q (w 0x1c7610181c10e3a 0x28aa628c26b1921 0xb6c1be8c918552 0x5c46c5858c9b43) (w 0x207a6c5c30d0572 0x6f40f98acf00ee 0x259415c481f9876 0x2eec5a980c30cae)) (q (w 0x19d433985090bba 0x16b2567c3a50cbe 0x19941e6816b02de 0xa246754b538f2a) (w 0xf0436e86bc9877 0x2a1410e81d48783 0x17f438a417782ee 0x8146b180750f56))) (q (q (w 0x84400a800f0032 0x5ac4eb407587be 0xcc438949d782de 0x64675c32505c2) (w 0x199400a800f02da 0x17ec3404d6382d6 0x5ac0b786650b52 0x58a6b1c7a11ac6)) (q (w 0x58e0b7816b002a 0x16ac20c8463025d 0x147c3cc814d1606 0x1a043418c0d0bf6) (w 0x54108816f02d6 0xcc466687670032 0x58c333871306a6 0x8441058d630f2a)))) (q (q (q (w 0x5400787a10e02 0x123400e412f8032 0x1eac34585c90ada 0x642db85b30df6) (w 0x12fa1a9c015001e 0x19441a983af1732 0x3c37f87010c86 0xd4e2078019002a)) (q (w 0xd4c2d884571929 0x14943ad8799029a 0x5ac34189750a3e 0x3c00c870102de) (w 0x13b426a4353802a 0x10ac6684b038952 0x1eac54b8cba981b 0x1dec2db85bb0dfa))) (q (q (w 0x540078019157e 0x2a5e3d2878b0dc6 0xc941988a190e25 0x5ac0b683531977) (w 0x64380812f0f42 0x36721a9c015001e 0x8742178a97053e 0x14cc296836314d2)) (q (w 0x223c19888e90ce6 0x16c433387130cea 0x1e54189835307b2 0x1e943c5816f02d6) (w 0x5400787a10e02 0x32321a9c12f0032 0x1c040b5816d19d6 0x2a5e00a800f0032))))) (q (q (q (q (w 0x2a5a29dc6f90a75 0xd4e1a987a10cca 0x5b400c8ceb0d01 0x17ec0b58015001e) (w 0xd4c09787a10b42 0x5400780190e02 0x5b400c8cba825f 0xd4e0b58015001e)) (q (w 0x3c00c87010d02 0x16862fd87a1002a 0x238237cc3cd13ad 0x19cc4d78c710bd2) (w 0x14b468d86fd06c2 0x5a434183130a66 0xd4c34087a50f16 0x3c00c80150f42))) (q (q (w 0xd4e3d086f90f2a 0x1be626085090ced 0x1c0409785a106a5 0x4be00a800f0032) (w 0x26bc3bd85c50e19 0xae456786fd02f6 0x6406180d30f06 0x1dfa1a9c015001e)) (q (w 0x1ea438985a192aa 0x1c342e286fb09ba 0x130437e8393135e 0x19d41a985090f6a) (w 0x6400a81690626 0x29cc2d04353801e 0x1bec26e83bf0e26 0x19cc33a842f0dfa)))) (q (q (q (w 0x3c00c80150626 0x5bc0b488dd116e 0x4bc380835307be 0xd4e0078019002a) (w 0x16860b7816918ed 0x4d40a08a0104e5 0x2ed4363879906c2 0x1b8c28f85250cfa)) (q (w 0x18243038ac7132a 0x289c14a89fd0bd6 0x10bc2ee85a10dfa 0x1e2c33a86731606) (w 0x5418983b50f4a 0x270214ac00f0032 0x19f444846c7859a 0x74c030811706c2))) (q (q (w 0x1c342e086fb034e 0x10c1f282950c32 0x17742c8839307d2 0x5bc0b483130ce6) (w 0x4bc1da879d0cbe 0x1cec1a986ff0e02 0x45e00c8015001e 0x5345c0811f0ecd)) (q (w 0x147c3cc8567026a 0x19d426a85090aa6 0x11ac2cc897b0c76 0x17742c8839307ca) (w 0x5bc0b483130ce6 0x6400a879d0cbe 0x29b208fc3b5001e 0x13540318b030aa6)))))))) (q (q (q (q (q (q (q (w 0x170431d86fb0cea 0x186408b870d0b3a 0xfa42148447023e 0x17742c8839307ca) (w 0x5a43ce865f0ce6 0xed43d2878b02de 0xd4c37f82950626 0x3c00c8701025e)) (q (w 0x2ed208bc73b002a 0x1e644ca8cc71af6 0x2c0c2a985eb0dc6 0x1e2c33a86730a12) (w 0x2bf451383130f4a 0xed4223846b0ae6 0x17ac563411f8a3e 0x19d4339811f1606))) (q (q (w 0xed43d2878b088e 0x9042b98afd0626 0x2ffa08fca2713fa 0x19ca223c16902da) (w 0x1e0c1f288f10afa 0xc4c1da811f088e 0x4bc1a986ff022e 0x3c00c87010e76)) (q (w 0x12ac34947a9802a 0x2a8462586b109b2 0x111c3c185d70f52 0xfac1f280250086) (w 0x171c12081cd023e 0x15e42b98a2713fa 0xed41898295022e 0x1e943c583530dfe)))) (q (q (q (w 0x5400780190e02 0x45e39d812f0b2a 0x19a41c18b2f09c9 0x15f437c411f895e) (w 0xef437042418726 0x13bc05984ad0012 0x15cc3d2878b0af6 0x60433985e90cea)) (q (w 0x2324189829911e2 0x5400c800f0e22 0x2446088c88013 0x6400787110626) (w 0x3c380812f002a 0x1aba004c0150032 0x1e2c69f830b018a 0x5400787130532))) (q (q (w 0xcc402381a70032 0x1c4c14c8b5b11b6 0xa5600c8015001e 0x230406188d70985) (w 0x1c4c257831306a7 0x5400c800f023e 0x19a457682e0877b 0x1bec3d5829504da)) (q (w 0xef46b788dd0b7e 0x5b4004879d0cbe 0x16540b7816b02d2 0x643808711025e) (w 0x1dfa004c015001e 0x5a40b6800917fe 0xcc44918a788013 0x1cec08b8008825f))))) (q (q (q (q (w 0x45e303853a8013 0x4aa14ac44d113d 0x946270825108c6 0x1cec004814b172d) (w 0x5a42df88dc877b 0xa641de444d82de 0x26843ca43bd8eb6 0xf6c22b8b78895b)) (q (w 0x147c29584e10f32 0x1cec00a83df05be 0x293c45a44ef8012 0x13bc3c880751012) (w 0x12b419f8c9d0ef6 0x1d62ca80090e76 0x1e6434388650f55 0x2419f82df0a56))) (q (q (w 0x262c30e407580ea 0x1d603a83bc895b 0xf6a1dec33f1939 0x27243b344ef88ae) (w 0x1a4e4fa88648c3b 0x64192834b0c39 0xb5c30ec015001e 0x1d43898a070f2a)) (q (w 0x5ac00a800f0032 0x111c3bf40758012 0x1d603a873b0df3 0x2fe23adc3590011) (w 0x1c523d4c16b02da 0x5b400c8a191782 0x1e540b58015001e 0x14ac4d847a98f52)))) (q (q (q (w 0x1e1c3d4834b0ece 0x3c00c80150eb6 0x5400780190e26 0x1ea603a87148eb7) (w 0x1ed623b85150aad 0x20261d888e50b21 0x1bf4448c5df128d 0x22d600a800f0032)) (q (w 0x1a0419c833d0959 0x3c00c87150bfa 0x16c2256c78b002a 0x104c30985f71012) (w 0x19944f285db0832 0x14a438884af095a 0x22d432f85210a4a 0x3c00c82050c2e))) (q (q (w 0x5bc0b58169002a 0x1d6c23b82110416 0xce4340416f8f6a 0x12b62f186708417) (w 0x1d6e2cd8aff0b31 0x19da3dac1691a35 0x142c33846778a2a 0x1d43da87a09013)) (q (w 0x5bc3c8879d0f6b 0xc64478416f9122 0x54c4d5479d82f6 0x5400787a89123) (w 0x10d42b447a98032 0x22de28c8568916b 0x14f45b848c98a7a 0x111c39449238832)))))) (q (q (q (q (q (w 0x111e00a8019001e 0x23a24a3c68b0ad1 0x2862488c3311222 0x1c4c30e816b02da) (w 0x2400a8019001e 0x26c434987149363 0x19d43398ae50e26 0x1e943c5816b135e)) (q (w 0xc6400a8019001e 0x6400784470f06 0x14642104447802a 0xb7c3b3478b8a36) (w 0x2584444851f0f4b 0x150c3d249b1895e 0x19944d847a58a3e 0x6400780150e22))) (q (q (w 0x1d43d08a070e26 0x111c388816f0f32 0x5be00a8019001e 0x111e334834b05c1) (w 0x1d9a4d8c94b0df9 0xc341b149d7826e 0x169c127861293cb 0x22bc1bf4a018b5a)) (q (w 0x198c25f4a4f86f2 0x26de06189b694e7 0xc1c18d8ccb113d 0x2a5e4d785170a1e) (w 0x1e0c25f865f1361 0xe2c394838f1326 0x264c3c1869702de 0x1ca40b7838f0716)))) (q (q (q (w 0x2b3e2a084e29363 0x23ba4f5c2a313d5 0xbc1ff47398e72 0x162411884370332) (w 0x324c5a543ff91de 0x331c41786c095db 0x2bf618d8672905f 0x267a57fc6c31316)) (q (w 0x2a5a4cfc687093e 0x2a5e2ef867118da 0x1c42597c0d31675 0x1c4259dc07300ce) (w 0x259a5adc06d00ee 0x143c6cd4147828e 0x28324b3c3070636 0x8c43cf4a0d87a6))) (q (q (w 0x2c223cfc203044a 0xe945d04b0982a6 0x2e5e2f7858896e3 0x12d25b8cb711625) (w 0x9b449b4bb58a8e 0x1f6c1548214926f 0x146428d8d9497ff 0x34c2625c5690ada)) (q (w 0x268c27284f708be 0x260a638c665095e 0x2dd24c1c66507a6 0x2dd6257853d0a32) (w 0x339a579c66315e5 0x8741b44c778a36 0x15dc40d4c8d8446 0x33e41548c7c9927))))) (q (q (q (q (w 0x12cc5794c7d837a 0x30c60a18c3095e7 0x250265dc4250739 0x14f425a4ccb8626) (w 0x33462a38d30999b 0x198c25980cd0985 0xdc05d838c99cf 0x33a62f98ce899d7)) (q (w 0xe7c3ea8a1b10e9 0x31aa67cc7d70756 0xf1c0084d3f8a3e 0x10d45694a339466) (w 0x2eda6b1c4f708b2 0xcc44324bb78756 0x35ee28c8ad29adf 0x365624b848d15a5))) (q (q (w 0x2726cdc65b1111 0xbb41ab425584aa 0x367600580d686af 0x2b4a1e2c05f0789) (w 0x14f46d1c48b092a 0x1c826d2c5690ade 0x56439f4d4f9a9e 0x2be62ef8af89b4f)) (q (w 0x18846ca826f0e41 0x15b42b4846b0a32 0x1f74510897d0a3e 0x286c6a74da98fae) (w 0x11ac24c849f0f9e 0x17ec4d3867e9a9f 0x22fc3384dab8c5e 0x36a46a78dab0bba)))) (q (q (q (w 0xdea45fc7ad1b4e 0x17ec340832511e6 0xa2431c86370bba 0x3cc39f48f3917e) (w 0x1f3c50d83eb00b6 0x23ce479846b0932 0x147c29b812d0ebd 0xde444982f10cfe)) (q (w 0x15aa096c77f06fa 0xc9409642f191ae 0x22fc4798a210d02 0x35a43ea412d9b4e) (w 0x11ac23d85df0f9e 0xa1c310861f0e42 0x291c2c4447b84ae 0x197c5b287c71a16))) (q (q (w 0x1f5428485dd0bca 0xbec4d786750ce6 0x1f2c3bf847b06ea 0x54c19287dd0fb2) (w 0x1a4e0cf869288f7 0x11ec39f48938b3e 0x25f429b85330ebe 0x1f5c6608c450d02)) (q (w 0x4b43438a210fba 0x1904174877488f7 0x16242b885990b36 0x2692174c5dd0bca) (w 0xf7c1d282e908fe 0x1a4c3e342e98cbe 0xba450d89010b3e 0x1afc3778af90faa))))))) (q (q (q (q (q (q (w 0x31144be853317e6 0x11ec3d686811982 0x4b434387dd1442 0x15443eb87d90f96) (w 0xd0419d8afe825b 0x22e2174c40d0a76 0x1eb43e889010762 0x2aac223447b8ebe)) (q (w 0x19a41d8859f033e 0xb841a888a6888f 0x4c422384e90cb6 0x54c23d87c70cd2) (w 0x1a0419287d10ebe 0x1f5c4be851f1442 0x2a544d243518fba 0x14c429c898b113e))) (q (q (w 0x25f41a883410676 0x1f643e586811982 0x1f7451087d7025a 0x26b463b8d7a86a3) (w 0x1a1c6d384479b4a 0x18bc13e861488f7 0x1f4423d835084fb 0xf5c2ba4351825a)) (q (w 0x11fe14f8ca688f7 0x18e2274cc9106ed 0x99c311427d84fa 0x1f4c458844684cf) (w 0x197c4418ad28d27 0x138c280865c8ddf 0x31c426240bb8176 0x197c25780bb0986)))) (q (q (q (w 0x283205dc5770cca 0x3405d47758cca 0x142401b84c6801b 0x17742f886710332) (w 0x15dc32f89530b1e 0xb7c3af40378b66 0x220e61887208177 0xeba12ac46704a9)) (q (w 0x32c4c844678cbe 0x4ee138813a914f 0x121445fc7590fa5 0x10d4284846b15a6) (w 0x23ce6b18a710fa2 0x1f444798519117d 0x358c284846b14e2 0x12864ff84a0917f))) (q (q (w 0x35ea479c6650969 0x22ec2e449ff886a 0x67c2be87d50aee 0x76c0ee89d30c46) (w 0x1f743d6826f00c6 0x229c68f84169177 0x19943e889a10ebe 0x1f1c2d585a7037e)) (q (w 0x1f542bb8c7b0b6e 0x115c22d877f128a 0x115c24687211176 0x142423589ff08b6) (w 0x1cfc45f87cf0fba 0x1f4c20a87ce914f 0x10563ee88bf114e 0x10543e886651b09))))) (q (q (q (q (w 0x10d46b188a715be 0x14646d14415917e 0x361220ac415114f 0x358c4798ad308ae) (w 0x1f4245dc665086a 0x142423588bb0eb2 0x1f2220ac4150fa6 0x26543d683011a8a)) (q (w 0x17a43ee819f034e 0x1f542ef89fb10ea 0x19c42ee82230b12 0x12d4321864f0cea) (w 0x318c3e384eb0f96 0x28cc1f783f509f2 0x358c284877f0762 0x138420a87d7086a))) (q (q (w 0x4aa1f7c73f1ac6 0x1d7c27084ef0122 0xfbc20a8d630272 0x123c56984fd026a) (w 0x1424235855d086a 0x128c22b84e08123 0x10d46b185510122 0x158c223409187de)) (q (w 0x24604887d30ac2 0xc4c192837b0f91 0x95c33a886505f6 0x2994533819b0c42) (w 0x11ac3e584eb095a 0x1f5c04887dd0a12 0x66e2b18561082a 0x1884192835d0f91)))) (q (q (q (w 0x288443282fb17c2 0x66c6ca87210cea 0x142423585610ac6 0xfbc3e780910fba) (w 0x10d425084150fae 0x311a048c3ef0122 0x25f42f1862104c2 0x1f745108a650e42)) (q (w 0x1f4c28c88a71b2a 0x19d433882230eb2 0x10543eb80910fa2 0x142423587d90f96) (w 0x66e36a8d6a8123 0x98626084670985 0xe7c56985470175 0x190c33484bf0f8e))) (q (q (w 0x1384272851f08b2 0x1a121aec4af0122 0x2b4a1bdc52b066e 0x16b21f7c5470a92) (w 0xf342bb85b5049e 0x93e30886130cca 0x2cb21fac06f07f9 0xfbc270441580f2)) (q (w 0x11662078c0a888f 0x25da233c19f13f5 0x16cc3ba448f827e 0x19fc22783e48943) (w 0x155a251c52908da 0x2672256c52908da 0x21fa277c3591162 0x30c43e744f9926a)))))) (q (q (q (q (q (w 0x554390851509f2 0x13bc09c8053133a 0x1f44293890e80a7 0x14e277813900a6) (w 0x1d7a277c06d0699 0x1f72029c4ef00a6 0x26843e8436586ca 0x15b4048856889df)) (q (w 0x157423e87dc89f3 0x30c43e785151196 0xd6445881550e42 0x1b40298ca5026a) (w 0x11f61eb8b9c80a7 0x149e33482ab05b9 0x82614686870411 0x258406085031465))) (q (q (w 0x13041cf877f09ca 0x12bc261864b0c86 0xe7c1f780ba8ac3 0xd7427083fd0a3e) (w 0xf3c3e3873f00de 0xd763e784af158a 0x24428c8a3307f9 0x158e3bf8c73074e)) (q (w 0x32c2708b751465 0x158e3bf85630f06 0x1f4c2b183f11115 0x292425786830a56) (w 0xd443e943f1867e 0x138429587c907f2 0x20c3d68683025e 0x292453887d707e2)))) (q (q (q (w 0x22c407743f1867e 0x15443c180cb1452 0x158e0688a1087f3 0x1e0c1fc80cb1a81) (w 0x12bc27186430ac6 0x2a0a1fcc3830f8e 0x25cc3e4461181a2 0xb7c3e388130eca)) (q (w 0x130432184e51632 0x18443c180cb159a 0x1bbc569875f0a36 0x147c2a0853d0a86) (w 0x1f221fcc4af07f2 0x1f1c2e3812f06a2 0x15d42a087d70dde 0x30fc23e89db0f5a))) (q (q (w 0x12bc1fc806d00a2 0xd46284895a825f 0x158c1c98bef0f05 0x138c1d8864307d2) (w 0x12bc1f78447187e 0x28ac05443ef80b6 0x3043ee80fb024e 0x19fc2ab8d990c32)) (q (w 0x31ac3c1851f0196 0x1c840a5806700e6 0x11041898c310f92 0x19d433883ef081e) (w 0x1424257877f07be 0x2eca07dc75f0122 0xec427284470c86 0x69c3ea85730b3a))))) (q (q (q (q (w 0x1e0c3eb8b6b0196 0x20c03c88850f5a 0x1d7c07d87cf06ba 0x49e1a887c7095e) (w 0x158409382ab0f11 0x1e444287830196 0x12bc3e7835d0106 0x26241e98c0086a3)) (q (w 0x44c093811f0706 0x49e1a883df0aa2 0xe4c27283b107d1 0xfbe26184c10c86) (w 0x12bc3c180cb024e 0x156a093c35100b6 0x1c8428f8479027a 0xfe61a88067187e))) (q (q (w 0x4f4271851f0ab5 0x158c390864308f2 0xd441fc812700e6 0x146c5194127895e) (w 0x1f1c2b08b751312 0x1e43c183f10196 0x49c3e9812f00de 0x2e426241278efe)) (q (w 0xfcc32182510f06 0x534037807f00f2 0x4bc45c88890a86 0x4be093875f095e) (w 0x156a09ec4af07dd 0x1c8455384790286 0x32c3c18b3100a2 0xd4407d8611027a)))) (q (q (q (w 0x49c3af812f0fa6 0x220c45840fb80b6 0x1f1a093c7c902aa 0xd343e4412f85be) (w 0x1c8423589e6827b 0x14541ae8c310aae 0x52c07680cb1ace 0x150c3e9888f0f92)) (q (w 0x3ec28f812f0ebe 0x95c44342518f8e 0x1f4c1b183610282 0x15602a8ad70626) (w 0x130c5e2814d0a39 0x32c06080ed1766 0x23321a8c6530c86 0x1e0c06880ed026a))) (q (q (w 0x4f4198805506a2 0x138c27087c701f6 0x1a4a02ac4af04a2 0x28a43e987c90d0e) (w 0x1543af812f0a56 0x49c1ae40558f8e 0x3c407980d1071a 0x139407d877f0e4e)) (q (w 0x2b5c093c4af0cd2 0xc4c60a412f80aa 0x4bc3e988890ebe 0x12bc02a8669024e) (w 0x28a464087c680ab 0x53427c412f866e 0x1d7c56b87d30a86 0x1541ac868b025e))))))))) (q (q (q (q (q (q (q (q (w 0x4bc07d813c825f 0x4f633284e281f7 0xb7c340851f1442 0x1f1c07d875f067e) (w 0x154257812f024e 0x2b4a07dc73f00ab 0xc441a141278a36 0x19fc121883b113e)) (q (w 0x4be37186cf0d06 0x3672128c68718ed 0xe428343518026 0x3f451e4039897e) (w 0x49e28c812686bb 0x162190c3310641 0x19ca02cc06f07a2 0x303a1f7c9a50d22))) (q (q (w 0x110a1f8c4a90956 0x90c1474035806a 0x3114341830f1076 0x941cd428f8a5a) (w 0x135431d8b3e804b 0xf443d3439b89b6 0x94c17043f98cce 0x110633381c10dea)) (q (w 0x2f44f882ed14e9 0xbdc4f840bd8cc2 0x15dc33380bd0cba 0xb1205ec6610546) (w 0x64c2c58235019a 0xa8c2bb81c1042a 0x2f605e80190cc2 0x199c05e82a305b9)))) (q (q (q (w 0x1eac2268162817b 0x19845a0416382de 0x34c45cb8016888f 0xb8417b865d0962) (w 0x198415185a507b2 0x15dc5608447042a 0xbde306866702c6 0xf662c7893b0715)) (q (w 0xe3c54e8b1b0e51 0x16b40e183d9032e 0x198415180bd05ee 0xbde33381630aee) (w 0x70c1c6819707b1 0x19842bb85a90b4e 0x11363338163017a 0x65c23cc9b10e19))) (q (q (w 0x230a2b0c66107b2 0x15840e1881b0882 0x58c05e82a30aee 0xfea220c44d0cce) (w 0xe941c685890c4a 0x110417b83f919ee 0x15dc3338163089a 0x1ca20b1c0bd0cc2)) (q (w 0xf640cb8a9d13b2 0x19842bb8163017a 0x13ec1c4873a817b 0x12bc32e80bd0422) (w 0x199c2bb82a302c6 0xf5c3d340bd8cc2 0x58c05e82118cce 0x5bc3d540bd8aee))))) (q (q (q (q (w 0x5be189874282c7 0x168c151866705b9 0x27b468942f7817a 0x228411682f3042a) (w 0x2f42d981630546 0x19844a880cd05ee 0x24aa179c5770cce 0xf663308c1f1262)) (q (w 0x17ec3408325192d 0xa8c17b81c30b62 0x27aa17bc6670aee 0x16cc17b847901aa) (w 0x162205ec2f3017a 0x1312179c65f1a62 0x176a17bc4b106a2 0x238a220c8c3041a))) (q (q (w 0x8f430d845109da 0x29841b086830d02 0xc3433a8b05085e 0x32c07e80c0889b) (w 0xe7c1c584310966 0x34420b40fd874e 0x146c21844fb8196 0x250c3dd45638a32)) (q (w 0x142438f81410ac6 0x15d63ae84c1175a 0xe9c1c582ab01f9 0x3f64e7875d0aea) (w 0xc4c38f8d3b1281 0x1f143ae89cf175a 0x15d404b80588aeb 0x1eb204bc75d19e2)))) (q (q (q (w 0x1ef44aa85df160a 0x1ef22d1c7c5074a 0x100423585b51952 0x1f1469d85a307fa) (w 0x1f8c69087ba8b47 0x1ac03785a30b72 0x2a8c3dc800b07a2 0x2a8c3dc809701fa)) (q (w 0xd64004873d0eba 0x25e15488ae80d7 0x20c35082d703ea 0x30422d1c5bd103e) (w 0x9ac66545a5819a 0x16c6331869e8b4f 0x1645ea812305ad 0x152c09540598386))) (q (q (w 0xe2c04d81050d4e 0x1fc23c838d083a 0x3cc4da80cb09f6 0x80c02c8aa301de) (w 0xb6a03fcd03040e 0x32c15580c10242 0xc346cf409b8966 0x1fc56981350292)) (q (w 0x105c20e84110b62 0x1fe5ef86670ece 0x26c19289e50ebd 0xaac07782db026a) (w 0x242a04dc2270196 0xa5c151875f0186 0x1bc4f1805901e2 0x734333809b00fe)))))) (q (q (q (q (q (w 0x1be0a68d8e80b3 0xe7c03fc4930809 0x2408980588137 0x6f42d1405986b2) (w 0x195c4c88ab28183 0x10642ba8b7b0c8e 0x1ee40e180fd139e 0x2a8c02c80c100d6)) (q (w 0xd6400481130cce 0x8ec214889e80b3 0x2a041b483630cf6 0x10c49c406b94fe) (w 0x74c65e40fd808a 0x134c02282d505a2 0x109c21583ed181a 0x331421788e0820b))) (q (q (w 0x19d427686750ce6 0x486340868308a2 0x48e1cc8d7107d9 0xb4a095c63f1691) (w 0x188a0d8c2d10362 0x262c2398671020a 0x243448883011b2e 0x114429683310c0a)) (q (w 0xc4c0904105911e 0x1f2c3ec8105040f 0x4163e887c70662 0x1a6c338839719b1) (w 0x18244ca86c1181a 0x109e10e8672872f 0x2492188c31106c2 0xe5c267829f1936)))) (q (q (q (w 0x1a0c4fc8a450a5a 0xed416480bf0ba2 0x12a41cb454b8d46 0xce433e8b8b10ba) (w 0x17441da86a30a96 0xf922a5c2c9017e 0x115422585ed0732 0x2bd21ccc5d10dc6)) (q (w 0x1c1c3608399080e 0x35aa203c5d10d86 0x3034371844b0246 0x1b5c34d84070ce2) (w 0xe5c341833d0d82 0x2fc2e880e5099e 0x10b2091c4ab0592 0xe5e60686710852))) (q (q (w 0xe642258b390d29 0x135425484ab113e 0x311c383867f09b6 0xe6636086c30d7a) (w 0x101e34182430cfd 0x2282216cc3b02c5 0x150c1c145758cc6 0x171e0b48cea8b47)) (q (w 0x355a2d2c0d30b49 0x1a1c66f45db8a36 0x186e3308d7c8c27 0xf6232ec0d513a9) (w 0x198c47f43d98692 0x1a162e888d08cf7 0x26a2348cba319a9 0x108457346938d0e))))) (q (q (q (q (w 0x1a861c28a1c8d3f 0x91a08dc65f0235 0xe145714247979e 0x4be546812e870b) (w 0x1722035ca7d00d5 0x1a2c2b745c9839a 0x1bd614481f08d9f 0x1c1e343815916b1)) (q (w 0x56438384f71135 0x1d9624584688e1b 0x19023bac01108f1 0x2a523c4c7f1109a) (w 0x5d60ba81d5043a 0xc5c339822111e1 0x1eae57f840c8f4f 0xe341c78b330e25))) (q (q (w 0x19cc68b898a8fe3 0x19d2409c5330a5a 0x307c16c481b89da 0x213653d81d4903f) (w 0x90c30c844b0d09 0x1a0c33f8557132a 0xb9c17282d090ff 0x150c45a89aa85cf)) (q (w 0x43408786749107 0xcac409897c821b 0x90c2cf481390ca 0x32ec1f44243847e) (w 0x14fc45b488787d6 0x229e4628bfa9143 0x22be258851907a9 0x31f20c4c07b0311)))) (q (q (q (w 0xa241be48b5971e 0x22ee0c881f6916f 0x1a7245fca0b122d 0x10407e48c382f2) (w 0x23c452b88948083 0x346c1d283fe81fb 0x21da1ffc65f0aee 0x32ca465c4b10a32)) (q (w 0x192460e48d18292 0x10e621c808e91c3 0x186634086190ce1 0x17a44ca897f1a4d) (w 0x19c433f84070cf2 0x147c4338a65088a 0x13e41288509024e 0x3ec3e88da71136))) (q (q (w 0x1f5c3e587d90d0e 0x2e1433948f38b72 0x41c33a48ff8bd6 0x14942858d270ab2) (w 0x245e2928406820f 0x219c07180070f8d 0x22c43438c7709f2 0x39a071c7d30f92)) (q (w 0x181c44789750dc2 0x12ac25483b5072e 0x9c61388cca81cf 0x28c2370c15511a9) (w 0x1f6454b48d58d76 0xe4c5e4492b8f96 0x18040d1859a926b 0xe544b683ec8c03))))))) (q (q (q (q (q (q (w 0x24e61d98a9a872b 0x138a49fc93f05a1 0x1ec1d149438c92 0x2e8401788dc8747) (w 0x149462f48dd8cae 0x26a66468672934b 0x226a4d5c65f1685 0xbd24e9c68702a6)) (q (w 0x15dc2db88b5139a 0x2a5c3ea42f58cce 0x1f2c3ec82f5116b 0x159a17ac6170996) (w 0x19d43908509093e 0x13e434583130b4e 0x27561ac873f029a 0x32c32d8c970f05))) (q (q (w 0x2edc377832501a2 0x219c2a2853f0d06 0x25d43af89d50a3e 0x70c3c146ef8e7e) (w 0x26444da82d70196 0x70c00349d58696 0x1cfc07780cb0f06 0x27543af8537136a)) (q (w 0x1f4437787c91162 0x1bbe3e9873f01f6 0x33ea4f3c611145d 0xc94343837d050a) (w 0x25d44e487c91162 0x1543e887d30efe 0x169c39049eb8e7e 0x344076807313db)))) (q (q (q (w 0x28365cc84c093ff 0xecc2b3851f1239 0xebc1f4851b092a 0x3b402d8a0d0726) (w 0xc9409482e0941b 0x1e0c09087210386 0x283406583130b4e 0x176402c87cf13fe)) (q (w 0x1d7c0a689d50f92 0x1f6402a87d113d6 0x1cfc33385950f96 0x1bbc3ea892b0fba) (w 0x17c41b241298fa6 0x1f3c26385910a12 0x2f7c06883ad032a 0xb5c32d81c30f06))) (q (q (w 0x1954192895105b6 0x1f4429286670d06 0x15dc39f80550252 0x20ec34243658cbe) (w 0x128a32ac4ad0cea 0x144426388e30726 0x3443e786550a12 0xaac0e1878317be)) (q (w 0x309c48b864b0cb6 0x1a0c19282db05ae 0xd943ea892b020e 0x1f643bf8cfb042e) (w 0x149433385950f96 0x1cfc02a81290fa2 0xd9462f87c886cb 0x4a402a87d10a4a))))) (q (q (q (q (w 0x2ff43e441298e7e 0x1f745c782f50faa 0x1dfc06082d70f86 0x4a43d681bd0e7e) (w 0x23ba060c0fb0fa2 0xe9408d8589087e 0x2cd40cc41298cbe 0x33841d0881718aa)) (q (w 0x11b42ad42f58b7e 0x1f2c189881286cb 0x1f5c07d87d1087f 0x288461346558fba) (w 0x263449986408ddf 0x2e641ea47c38ae6 0x1f445f987c30faa 0x1f5c34083250cfe))) (q (q (w 0x120a3e1c0fb0182 0x1bb410e8d6b1996 0x311c35d8afd0da6 0x1f3c50d8a27072e) (w 0x1a0429983350f86 0x1f64642867f188a 0x3ec3e887d70f96 0x30432a85510c2e)) (q (w 0x18ec02480e68907 0x1f2c3ec89c110ba 0x27f40318aa08093 0x127c6b583eb0e42) (w 0x1cfc0a6856708d6 0x19d435a86d30a12 0x14b46cb86e30d76 0x286c1cb80490a3e)))) (q (q (q (w 0xb243e587d90f9e 0x3ec3e889750ebe 0x3043eb86070c12 0x32540a6873e8093) (w 0x25d43af86830a3e 0x1f52073c0fb0fa2 0x145c1ea8ac70bb2 0xc4c33a85090a1e)) (q (w 0x39c33e87cb0fb2 0x182430380490932 0x30432a87d70906 0x3ec4d287d08907) (w 0x1f0e6238d008d6b 0x12fc67c888b0091 0x142424186430fa2 0x1ad43e983130cea))) (q (q (w 0x12607d80c10caa 0x12643e78a1b07c9 0x124433856708d6 0x1cfc0a684bf0726) (w 0x1d7c18986750a12 0x1f4c241864312ea 0x1f4406086550d6a 0x1ac2ae404981f6)) (q (w 0x8e411e859e80d7 0x30a211cc24306ce 0x1dfc3d68a2301a2 0x1f5a241c0490966) (w 0x12425787d1087e 0xff221fc0c10fba 0x24663983a70122 0x12ec5fb815713d9)))))) (q (q (q (q (q (w 0x1eb404883fd0f06 0xec450d8a17082a 0x1f4425980c10efe 0x12c421f8da3095e) (w 0xc9407340918092 0x1f544fd819f05c2 0x19443bf8415101e 0x10fc6d184b30cb6)) (q (w 0x3043eb80910962 0x12e42b344bb8092 0x169c390815701da 0x169c40d8a6c8cab) (w 0xfa422484250626 0x147c32a805b07d6 0x120c25d87cf10ba 0x3043eb87cb0fb2))) (q (q (w 0x154425787d1094e 0x12c421f8da30c2e 0x12639f80910092 0x1f4a048c5dd182d) (w 0x155a024c0490d6a 0x2dba212c5111572 0x3ec3e8443f8a2a 0x4ba25dc43f0907)) (q (w 0x31e42128675020e 0x155c25d82c90f96 0x4be24185150a4a 0x38a25dc07b1175) (w 0x270439f863b00ca 0xb5a032c53710ba 0xd2c439837d013e 0x1a1c6d3873f013f)))) (q (q (q (w 0x1243e4812f0fa6 0x16fc3ea40e38182 0x1943af465591e6 0x19543e78a1b01c6) (w 0x1f2406087d7025a 0x120c09787d30092 0x286c510889280cb 0x1f5c39f80550fa2)) (q (w 0x15606080650fba 0x38e569812717b1 0x28846228cc111a9 0x297454285ff0056) (w 0x1f441ef87cb0fb2 0x3043eb857301f6 0x1541ea87d50bbe 0x22d2241c0650fba))) (q (q (w 0x1f2c3ec812d0b86 0x1943ee80490f92 0x3ec3e880550182 0xfba096c12f0fa6) (w 0x17742fa8da7183e 0x1dfc49587d5006a 0x1f7402487c90fae 0x195c32480c100ca)) (q (w 0x12c4569839f0922 0x4bc3e981270906 0x159a1f7c12d00aa 0x1f7406087d71846) (w 0x1541f7848500ca 0x28fa02ac12f0fa6 0x8fc0ed81d50046 0x1aec44f86a914d2))))) (q (q (q (q (w 0x19c466085e514ca 0x14245108c4510ca 0x1eb44958da700aa 0x1f441f78445025a) (w 0x1f4c03287dd01f6 0x1f5c3e587d9025e 0x12602487c90182 0x15619c829f05d5)) (q (w 0x277a032c5e504cd 0x35ac02080611716 0x3061d989390a46 0x4a2096c5b507fd) (w 0x5da094c5b50aee 0x4be5b288e3034e 0x112c0bbc5150eb1 0x1f2c3ec892b025e))) (q (q (w 0x10943418c27122e 0x1f1c07d87d10a4a 0xdc3eb412f8092 0x1f440f28b17094e) (w 0x5d434e403781f6 0x238c20681a70d46 0x1f2c3ee803716ca 0x1a0c5c58c27122e)) (q (w 0x1f541d28525084a 0x3ec3e88107025e 0x1eb43ec80490f8e 0x1bbc094873e806f) (w 0x4bc3ea80370c2e 0x1eb407d87d1020e 0x180c0328b64806f 0x23fc060412988ee)))) (q (q (q (w 0x11b431d84db0246 0x21e44718c6f0766 0x109401b87cf0252 0x309c0838683103a) (w 0x3ec3e88525122e 0x1f4c3e387cb0fb2 0xd3201bc0490f5a 0x21843af873f0106)) (q (w 0x1f1c47387c9006e 0x1f4c07d87d10092 0x306290898a806f 0x262c5b2841b0ce5) (w 0xce419e8455084a 0x1f7423b8683020e 0x14943e787cb0fb2 0x4ca091c0490f8e))) (q (q (w 0x5dc3e841298d8e 0x238c23687d301f6 0xcf42128c270252 0x1f2c3ec8683020e) (w 0x1243e385250f9e 0x3ec3e881230c2e 0x39a01bc7d3006e 0x1f1c19880370932)) (q (w 0x152c08240e78092 0xc441fb80e70f9e 0x1f1c19880fb0fa2 0x29e2073c0490f92) (w 0x13c0e541059596 0x2ee2a180ba8247 0x3ec12884ef10cd 0x1a1c27c80490f8e)))))))) (q (q (q (q (q (q (q (w 0x154407383591162 0x19ca073c73f006e 0x4a623985e306be 0x1f1c270851f0175) (w 0x1f7205dc0370092 0x1c82097c0e71256 0x4b43e785c91662 0x1d7c32f80530f5a)) (q (w 0x1f7402487c71342 0x1cc5c3405381ce 0x4cc64f87828267 0x2e42099c03702a6) (w 0x17243e741758196 0x3443cd87ad025a 0x4cc39081750f06 0x1d7c0a9865f00a6))) (q (q (w 0x1f7402487c71342 0x2ec3e8803701ce 0x1f2c3ec88b50e7e 0x14e07387dd0f92) (w 0x1f4462385e515f9 0x33043e587d901f6 0x19fc340833d0672 0x4b651087dd0177)) (q (w 0x14c02487c701ce 0x4ce189891080a7 0x1f7402487c700a6 0x4cc3e3405381ce) (w 0x5d607387dd0092 0xf2407188af1169 0x39c3ee87cb0fb2 0x1e22071c03700a6)))) (q (q (q (w 0x1eac267829f025e 0x38c3e78397127e 0x1d7c0ba87c902a6 0x1f643e8852d1392) (w 0x14c1d880370f96 0x1f1c30186050b2a 0x147c07387dd0092 0x1f42071c0fb0d06)) (q (w 0xe5c3d580fb163a 0x14c1d887cb0fb2 0x39c3ee86030c0a 0xf5409787d481f7) (w 0x1f4409384d5094e 0x3ec3e783cd0792 0xce402983b1006e 0x1243e380e30cfa))) (q (q (w 0x12405d87c6806f 0xde01b80e70fba 0x4b2029cccd1465 0x1243e380e7006e) (w 0x126231892e806f 0x2aa05dc4211465 0x80c13d80a30872 0x22cc28a8bc28147)) (q (w 0x1e5444c834706b2 0x52c61688b281c7 0x2462073c359026a 0x3ee18f82891396) (w 0x7a460d86f316b5 0x351407d85c101a6 0x39c1be89b904a6 0xa243ca80e31262))))) (q (q (q (q (w 0x38c34381e881c7 0x156c10d884481c7 0x29ac51b8a591892 0x4fc1b3897706f6) (w 0x68442640e7866e 0x49e498803681f7 0x247a096c4991905 0x122c561412f8856)) (q (w 0x31dc2b4856d0a32 0x33345678016827f 0x15dc2d9844682eb 0x4ae095846e82ef) (w 0x72e324865113d1 0x114444f8cb91575 0x11e210dc6830d02 0x177c483423f88fa))) (q (q (w 0x99e150847e84a7 0x198c6738b5d0e01 0xd7e1e08a4c868f 0x243a1bdc95f108d) (w 0x10945b243c18a4a 0x2c021f7c7a70d06 0xc1433a43ff867a 0x19bc6a684c08837)) (q (w 0xfd423c442b8a12 0x225a1facbeb079a 0x111e06984398a36 0x3ba225c3cb07f5) (w 0x52c231cbd51a86 0x20c41bd87770eae 0x11fe14e8b9486f7 0x15e02b804f07f9)))) (q (q (q (w 0xdec3ab815908c5 0x6242fc437b9062 0x17145ab84bb0746 0x62624c86870512) (w 0x2a9416b88bf17fd 0xb6a1d1cc1f0cd2 0x118e19182ef85de 0x19ca241c4e905b5)) (q (w 0x3c1d144bb8bba 0xa8c23144e98d0e 0xf34578446385b6 0x15046c244ef8b72) (w 0x11a227cc6150cda 0x19c2234c3c70a82 0x14f42b2855b8a12 0x17742f984690022))) (q (q (w 0xd2404c84f90c6a 0x120c0ad836d183e 0x2244334800b1376 0x1264277800f0d0e) (w 0x8d427c86348133 0x1a1c60f834906d6 0x36821b5c6690932 0x80c27c446986e2)) (q (w 0x19a424c863508c6 0x8d427444638d0e 0xdac234846289d3 0x120c27486690d0e) (w 0x1264277800f0cd2 0xdac04c44638d0e 0x1264277800f08c6 0xdae2ee89148133)))))) (q (q (q (q (q (w 0x176c28d89d30a9d 0x1a1c207841308c7 0x16e45fd44698132 0x31d426083dd005a) (w 0x2c24c80110a32 0xf2435343dd874e 0xdb61b68b5489d3 0x14241b689290c69)) (q (w 0x2c2c230856d16e6 0x62400584990d0e 0x6261d383dd09d2 0x17a444f897f1a49) (w 0x19c433c833b0682 0x1d3c39b85370d06 0x2c2400187530e96 0xff42df850900f2))) (q (q (w 0x11140c48af118ea 0x126434383a707ba 0x15b427b856e8313 0x264234818886db) (w 0x27c2a7409986f6 0x2e7c34381590e0e 0x6c1c5838d0d4e 0x2cda04fc421002e)) (q (w 0xb5a0c4c2a30cc6 0x16fc3a7404f809e 0x17ec44f862f0bd6 0x19d433f85170a1e) (w 0x1a0c2ee83410676 0xf763a980030ce6 0x28ac241864d05f1 0xdc11383770202)))) (q (q (q (w 0xf7419282fb0632 0x2a4c39d85370d06 0x1a1c2a8815902a6 0xda080c4450932) (w 0xbec1bc43dd8632 0x147c34183250cea 0x40444d856d0a12 0x1d3a080c4990d0e)) (q (w 0x1d441c983a51512 0x2ebc67a8afb0bba 0xa242e286131856 0x1264343809f0202) (w 0x18540de86f4813f 0x2ebc2fc82030462 0x1a1c14485c51856 0x70c59289c68203))) (q (q (w 0x4c4908d1c86f3 0x100c2d680850c8e 0x245401b44698cce 0x8d423483d11656) (w 0x17742fc82050462 0x40411583790962 0x14644cf8419115e 0x40624c86870e1a)) (q (w 0xdc417c8bcf1455 0xdb4333810116ae 0x2dcc28185010932 0x17e2080c6870a32) (w 0x40430a827d0406 0x106424c86870456 0x25b40454101915e 0x265428b812f0bd2))))) (q (q (q (q (w 0x15cc19d88ff0cfe 0x1d3c38b87510d06 0x4042dc80030e6e 0x2dcc4e9899f0a3e) (w 0x13ac3868519115e 0x1d2a045c687013e 0x3ba04fc6870e1a 0x1d2c0ac8bd509f6)) (q (w 0x22c04f8ac30f2a 0x2622045c09906f6 0x5a029c66900a6 0x27e3348ccd09ce) (w 0x27c16480530fe1 0x22e04c808b140e 0x356204cc5b916a5 0xa1467485f30b72))) (q (q (w 0x126434383a30406 0x104c2318a07081e 0xdec343808b081e 0x27e0ac87488117) (w 0x104c2078687191e 0x31da080c51b092a 0x22c343810102a6 0x22c3a4410186f6)) (q (w 0x284c5b382928407 0x1da213ec6430c9e 0xa4e192834b1392 0x18a4258827d1b41) (w 0x35542b78cff0c5a 0xa1445b8791137e 0xa4c46b868706fa 0x27c10189bb05f6)))) (q (q (q (w 0xdec34388270202 0x33fa080c08b0f22 0x27c4d68c771192 0x22c1bd86870202) (w 0xa8c5b68b2e8117 0x20a45918829006e 0x88415c409f8116 0x1d22080c3170ce6)) (q (w 0x1bc42f6409f813e 0x227a101c4290902 0x1cda110c33b0682 0x14ac292874b1482) (w 0x19c4212887e8527 0x19d418d8307020e 0x169434841078a2a 0x19a433184af158a))) (q (q (w 0xdc14981070e96 0x24c459742938006 0xa8c3348a0713de 0x1a0c51a867485f3) (w 0x4d40f6828d06e3 0xbe448d85150ab2 0x80a1bcc0370526 0x15e41118c790286)) (q (w 0x28ac4c786710aae 0x19d41b882fb0512 0x5ac163864306f6 0x156401b834b05ae) (w 0xa4c1bc85150296 0x253a0a1c09f06f6 0x50c28f852501c6 0xdc14982f906f2))))))) (q (q (q (q (q (w 0x622071c37b013e 0x2c4a0a1c0d317be 0xf64163865101a6 0x1d343cb87990286) (w 0xdc04f808b01c6 0x1ae43658342813f 0x2c420a1c68301c7 0x30c215418994a2)) (q (w 0x175a101c6710f1a 0x5ec3bc4293807e 0x26f21bcc8d705f3 0x11942d543a38692) (w 0x106624c88a687a3 0x2474212c3b30731 0x10ae4c18a048853 0x39607283b709b5))) (q (q (w 0x2fc168826705a9 0xa640d442678592 0x13cc17541a9861a 0x118e228868511c6) (w 0x2fc07d846f1afd 0x11a60bd82990592 0x26d407780cb1361 0x1206257814b08fa)) (q (w 0x27ca241c3310351 0xc4c65544f3939a 0x121451d8d7289f3 0x446ad45018922) (w 0x2b3432d8b368a07 0x156618987b08aaf 0x23a2d5c3130ff5 0x23e05580a50452)))) (q (q (q (w 0x29600d80170ee9 0x2ae4d789671289 0x262a114c0170a05 0x2e41c545038c06) (w 0x175e25f8b5d0a0e 0xe1a2edc4910149 0x314c33943878d76 0x43c15a45f3862e)) (q (w 0xc4c14c88cd0cea 0x1dbc2a188348beb 0x184e19889e48bff 0xf5420284b30a01) (w 0x1f12314c3a5115e 0x126c24c871f04e2 0x18d61d38cc88c5f 0x22841288d5d0861))) (q (q (w 0x19561ac875d19e6 0x158c336cd31097d 0x19e648280368cdf 0x1aa63de83931699) (w 0x1bea35ac3c714c5 0x52c5878bd517c6 0x3ba363cb23006e 0x256c3ae46cb939e)) (q (w 0x1b1e39e85150d8e 0x1cf40ac8bd50d95 0x1efa363c6c70f76 0x1ef2377c7c510ca) (w 0xcf43d546f19296 0x1a041058cc10a66 0xc3a379cc450cfe 0x11b42a986bf0e12))))) (w 0x8db 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,10847144930335655264275),(3,12282282078),(4,1573027),(6,8523427206779433664659),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,1824030971037630470),(18,1459208065542299657),(26,40546241087151246336802813209816236200),(27,1474612),(28,41543324325933788479234830041705783430),(32,47832446869511),(36,126457260597391),(39,104465886683271),(41,68010010372119423368839315),(42,32989308706842),(43,936859236566360199),(44,8523301086194899820609),(50,62127776047145),(53,240188176235980160128348815392),(55,1013430326641549465),(58,1335399),(63,8892375591354986168456),(69,1013416031312281672),(71,62871669612198455084646532),(72,1941569),(75,860288146155643045),(76,1085494517279514710),(77,1085495067304075400),(79,869295340913229876),(80,1013430876397371487),(81,477902587829124466117000102020),(82,131956026753228),(85,4169441597749432172590),(87,647239),(93,8043748803320638677191),(94,127008962437301),(95,1491011),(96,279807395686176675921849172014),(113,262462633466165444101101944862),(114,423386198628032519),(115,3911146644471756103711),(123,279256166205636639),(125,247725470450524196),(126,32038969437732522441342982),(128,3557138452),(130,8191322699276136931369),(131,53332622893122),(134,270357),(136,51131653275669),(139,18445188631978360631351094354817597470),(140,1035941177416278183),(141,70126147137333933349601433),(143,1035946125218472070),(144,33853834118356693554806844),(145,1035927981531652233),(146,4362510367),(147,869298643609600052),(148,508949093990015009),(149,391853303446970375),(150,5192893615155299808378178881724585),(151,630853),(153,7583834167),(157,62126769299473),(158,127008492937426),(159,77380144799411771496726614),(161,262471700446706041967331344414),(163,436884902009708561),(175,1182075622925584638699248678375628351238979588),(176,153825244147664717502069400768077677871108),(177,1966243),(178,218259904036963),(179,463926290647785513),(183,12886147133),(186,9076811512392852275335),(187,1085494519158710445),(193,10773348923201055662084),(194,10773348927599370608644),(196,4564086920332895758612042070876214),(204,810742502202318980),(205,14647165198473687015494),(206,1026919682631049348),(212,292768064330965033),(213,495452590638030895),(215,262460819745340580137078677510),(216,88859811125191751070040070),(217,252559717282696764445979361284),(226,819750800968704134),(227,2150158270771006118239079124811820),(228,1035923583082487942),(229,950365086773846164),(231,1744450652739608897727085804568580),(239,87971199066247),(242,5839142991),(244,1008912431551160473),(245,118209782268014),(246,86871083065377),(256,1806001728584532012),(257,486444289187291177),(259,4132548110150963568702),(260,8892402629996791210129),(261,7382458423),(263,6778486829),(264,8560329705974398378119),(265,727939572700690847966047551493),(266,102266259734690),(269,2211045120312826823437385816555564),(271,262469584900308693211339366420),(272,262470492037476332793527369759),(275,110513066672275),(276,981900731069595794),(277,77380144857964065150599372),(278,1098977826827509908),(279,29140078370836),(284,463909248888594464),(287,8855477605106101403780),(288,666588274819039269),(289,56629546967087),(291,9076622340315030012062),(292,8560329707621518287023),(295,8855513641600037798089),(296,1085491219013312672),(297,508962287793905705),(298,131402243891334),(303,131948576776265),(304,8117513260517559533700),(305,35737148137504),(306,831924723608170158329017245737),(307,32038821863774984626946052),(312,7583834129),(314,277330607695589446404865884176),(318,2754463297124979851761013410173594910158225561),(327,277330609097690635687363584044),(328,508960090515800137),(329,2738387770309116216105238545154068),(330,2150170653798176453410861072367660),(347,454892702778335252),(350,103366241058964),(351,1108003719927357575),(355,135252682399925),(363,12752183462),(367,6308683807),(371,33539064520726),(372,18777495613593126633641359080354758719),(375,1107989974622888119),(376,9445746397715199426620),(377,8707908163813708087502),(378,596756620619803342067488686233),(379,9002997504052875690119),(380,990847447385677865),(383,1819512527936528430),(391,1648379043114631246),(392,4362584109),(400,436884901674164241),(407,292766964819165215),(418,609138438975003871660595593416),(419,8117513253919214583872),(422,106113543643272),(423,860288145685758111),(424,98966248267911),(425,1098993761826299957),(426,968380035039117471),(427,860291444891828382),(430,8080642276071874658451),(431,1182079708142081881879882398859143031306919942),(434,436900846203641888),(437,1941557),(438,1153045214363517088),(440,869291495843938396),(441,463918595744276548),(444,55529364168745),(445,131954348261448),(448,80273342496835),(449,14899929271),(450,279806489139381418888288976900),(451,262473514794756239832709087236),(452,120960708944025),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(458,55530505183240),(459,5167980614),(460,18112881593412004965148078415009923116),(461,88859848194340626935234600),(462,1459221259950268420),(465,1040437629077045423),(468,604184865318429932429323214981),(471,1026932878649892996),(478,463901001746030623),(479,463926292795170823),(480,6510272544),(481,12027736546106405347334),(482,807167736395659413864101257225),(488,8560329704324594188454),(490,125908847050953),(492,8449478085502700003490),(493,1035941177416278150),(494,1474621),(503,262472608248019525745343127605),(504,153825243883983492761725020421144304754694),(506,594281042256102087718092349572),(507,7382507575),(508,8560329705973458854023),(511,56628540227631),(515,770095),(518,15053020595190753755202),(520,923326993851793540),(522,7785431311701242953865),(523,932334193106534532),(524,633898146455049152787792527496),(525,6174498869),(526,986377388634980484),(527,12885778485),(528,119860593524899),(530,18112881593412911770206764628030373932),(531,4026933293),(532,10231726996226313484573100993886968169285309284396),(533,4949479940506231163900095326912660),(534,127556302217379),(536,981897982156013608),(540,123708817088660),(543,6510272543),(544,1130535463906132167),(547,1013422629590573209),(549,8560226112736668975239),(550,459403450238091317),(553,4058707082415199346758),(554,62128246087753),(556,123160269267102),(558,8302025738899525206175),(561,1248992834102967777765065237997098198181986348),(563,91816133959750),(564,3911164655021236592681),(566,18611342128975897194561234301230850114),(567,391843407506776071),(568,53331481927712),(570,55530505183249),(572,131951194325124),(573,127008022913159),(574,127008023134343),(575,53881908666387),(576,8523364142087241146481),(577,35737819324457),(580,8560329695528098078856),(583,53330676514847),(592,1085494519158989007),(593,53331616145476),(598,53332488609865),(602,135254830178519),(605,1941564),(606,66800826284575312567279752),(608,14765555860),(612,34088551882774),(622,463918594737496105),(623,9076811512392852299977),(624,14899929286),(627,123709488226505),(628,8892371098750877769924),(631,8892371093253386739845),(632,1801492083522560018),(633,74357498236005668173193351),(636,62126769553449),(637,932334193576419462),(639,9076807008792956420254),(640,68010121084113462272213138),(641,34156250072239479542202414),(642,1031424932129833108),(646,123314344747336098625716290),(649,14905446628855638204448),(659,118209782268051),(669,2150173131189928875084353894891550),(677,4095641102958794825772),(683,73752887612609433764528260),(684,105564391055400),(685,1810540),(688,594281345004146879235148103814),(689,1013431426019033128),(698,12617949331),(701,490947890223923237),(703,8523409190178344132761),(705,454917440850173957),(707,12818505759),(710,1062977070777794724),(713,2150098843603716500108249126813702),(720,129757943210147),(721,123709488029855),(722,12147925126),(723,4362412049),(725,117660629778493),(727,1031423831812808851),(728,9076622342513583448217),(739,896314743211597958),(740,73753330465034202215948305),(742,1062975421309026468),(745,7181492262),(746,454899300049428500),(747,5071206582755589413969092980940934),(748,6778527789),(749,8855450585157538005193),(755,8032114009534794968867087099314217),(758,13429734148748914294828),(761,3557179437),(762,4362526773),(763,131957301805228),(764,130307430383788),(767,8412728730129971986462),(768,508963389318750249),(773,13503521126143398363182),(775,74357830281905344559308966),(776,120956547833989),(777,35737819324448),(778,131407076245678),(780,62128581648446),(781,1062975421308903557),(782,869299743725215831),(788,70126147159865127035224200),(791,8301976196003612074024),(794,70126184003803228830482565),(810,77380144799395825490133022),(814,127558718234757),(821,74357940935341591244529842),(822,9003042553245839540430),(823,604183958476455245021636263976),(827,7248551996),(828,10738671668),(829,107764757471385),(834,33854018585804027250196524),(839,1751936540138848260),(840,1108019661034135700),(841,72846082535908821832040607),(842,1787965337157812228),(843,1810485),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(847,557138912068617926376648736870),(848,14647138180724011819012),(849,56630687752199),(850,3252503),(851,8892371098750475092164),(852,8412602599104708403240),(853,3219749),(854,3252517),(855,16616688747296235092697038377055305734),(857,3252519),(858,118211393167519),(859,3350823),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,14499618272979467206722),(864,1819512527466643500),(865,1842030525603495980),(867,110513871978536),(868,3350833),(869,756692708597219368),(871,8855450586256982409376),(872,14905446623357811671084),(874,3252549),(875,3318085),(878,3252551),(879,262473513614020486333089488900),(880,110513871855761),(881,14942340130748496445506),(882,14610298737421724516418),(883,1824007332880343058),(884,1787978535861379090),(885,15053034108739421585474),(887,1080990365680910376),(888,1026913081600942120),(889,4169459614897324703799),(891,80273342496875),(892,10939998260),(894,1026900988382969956),(895,900800198816596040),(896,864771401797632064),(897,277331515939669825596911108140),(899,8892344075503443386521),(904,963850593599782998),(905,819735405523927094),(906,1035908187637710950),(909,589329584920792349826102902918),(910,127558852468911),(915,10268860552),(916,83572682702980),(922,7248289851),(924,73753330478608783041503428),(930,423386197419933718),(931,1008886589873487968),(938,62129588150313),(941,98531513046213137300832328),(946,72846562295392469364818062),(947,711649014467035166),(958,118210789040294),(960,1153045214430617760),(962,35737685008401),(964,252569994480491213132006965298),(965,123709890871459),(967,123160269398220),(969,262474118076966323544475885574),(971,905329640121639065),(974,55529028624425),(975,9445818460808271995045),(977,454896551270432809),(978,68010305569533958764396599),(979,3691421741),(980,1884323),(981,279806488733480985624857493550),(986,15369576611),(993,17614360255194815450176550299268137004),(998,454900949786730537),(1005,1107991623487602860),(1008,125908847091913),(1009,8892371098750474723463),(1016,7932829615108083712054),(1019,8302025738897511932049),(1026,490917101146767368),(1028,7248552027),(1029,2150098844208105591415721020260358),(1031,1085493419378811016),(1036,73752887617113034063028372),(1037,6376087612),(1038,6308716599),(1039,74356059173768746019111074),(1040,8855301951524279926928),(1041,16106971203),(1042,8117382633035467374724),(1047,122105677222671446914318380),(1065,14610330271413866733609),(1068,3959857188),(1069,35738154885151),(1070,463922444504809545),(1071,463909248217432086),(1072,6510010399),(1073,1071984270166614182),(1074,7584145470),(1076,51682885394454),(1077,47832447229983),(1078,125907571474579),(1079,115462211281029),(1080,936859236565573641),(1081,123705729687688),(1082,60480052568134),(1083,120960373399705),(1085,869283249036984350),(1086,689125516221349918),(1088,73753182891143743537709225),(1089,9445746393866707402911),(1090,127008023134409),(1091,11953940559863398596612),(1092,1108009217821393055),(1093,1099002018231066825),(1094,122060220735623),(1095,6308765751),(1097,824220861598588998),(1098,30240126828564),(1101,9445818456959310438560),(1102,756688860037414952),(1103,262470492037476332793191841836),(1104,1153045214363123871),(1105,7933005284632488460420),(1106,91812442480648),(1108,55530236583941),(1109,62129319952446),(1110,1044947826982305928),(1111,125909182669001),(1113,7895931627206777421888),(1115,9445818439365110866080),(1116,123709488152735),(1118,7010483411371183726734),(1120,32989040254996),(1121,123615100264526885496700934),(1122,9445746390018014355616),(1123,118209782366374),(1124,1153045214363574432),(1125,123709756448921),(1126,4362526752),(1127,794684),(1128,716156463324733575),(1129,87971199090697),(1131,1810492),(1132,1040435979809628329),(1133,35737819299878),(1134,574473397017020715468198314121),(1135,53332153090118),(1136,116010624778388),(1137,2271904730338006202848682145497134),(1138,108307264643142),(1140,35738154885168),(1141,14647106643980540108804),(1142,255042851727950053251194650662),(1143,73753330478608783041462468),(1144,32989040255012),(1146,34088551882790),(1147,454892702778163205),(1148,15503966423),(1149,753729),(1150,391853304319385607),(1151,6778798125),(1152,495452588557656105),(1153,454892702644117542),(1154,12148015257),(1156,1080989267109191734),(1157,35737685082132),(1158,7583834157),(1160,62126769537079),(1161,56631426015279),(1162,884789),(1163,6510272559),(1164,77380144857964065150337196),(1165,117658348167263),(1168,1098981675453816996),(1169,74357424422003927749820550),(1170,53881573171255),(1171,7181353014),(1174,604184865318429912082518949896),(1178,108309479464996),(1179,508942496181952553),(1181,1044961022799282309),(1182,1080950779504222263),(1184,35738154827793),(1185,135256373706967),(1186,7584129116),(1187,8855450587357299343520),(1188,262463237818372264576912883718),(1189,7584129077),(1190,125908846542981),(1191,67102504256082619969822873),(1192,9224480056518695641235),(1193,9003096605238333579460),(1194,8412539555860442194052),(1195,10738671637),(1196,10268868641),(1197,6510313503),(1198,1031424932129874068),(1199,794655),(1200,16510599383),(1201,7583735853),(1202,9003074083391570214949),(1204,53332488495135),(1205,8302025743298779676831),(1207,8560226109437798293637),(1208,134154848600212),(1209,6308765727),(1210,5839003679),(1211,35738154696735),(1212,113260906135695),(1213,495452589698629654),(1214,7584145502),(1216,105565935476894),(1217,1040455223410835663),(1218,1108009218089869510),(1219,135254360244371),(1220,118210789040275),(1221,34156176199688194714189870),(1224,123705729687700),(1225,115461875736729),(1226,33551491928950896100589612),(1227,135802303979684),(1228,1941725),(1229,35737685065760),(1230,91819959591047),(1232,5838921759),(1233,1040453574143000708),(1235,1153045213624926303),(1236,35738154803232),(1237,1085497268072390820),(1238,9445818456958974943392),(1239,7584129084),(1240,80273342496881),(1241,824215363167903817),(1242,10738671749),(1243,13154099221),(1245,77380144655277889642840224),(1249,77378373745326065200660625),(1250,73751411787505797157691526),(1252,5838979103),(1254,9076843046387410083975),(1255,756688860038086696),(1256,124807187701924),(1257,8892344074403931758751),(1259,5829828726513952366625),(1260,118210654806169),(1261,123709756727494),(1262,8892371100950437871782),(1264,10940039323),(1265,127005875388551),(1267,1013430875390681221),(1272,127006345191605),(1274,12282282047),(1275,12281438247),(1276,47832917008403),(1277,56631627399206),(1278,463926292795432998),(1280,74357793388417197140459718),(1281,8892371098750475092104),(1282,73752887693690172526362772),(1283,14429905059),(1284,1153045214429700129),(1285,12685050031),(1287,74357461319984126634999870),(1290,8892371098750474584199),(1292,1040435979809603750),(1295,122407650373614628820762655),(1298,9445818456959444811983),(1299,495452590638293065),(1300,4362526751),(1301,1085473625552068770),(1302,604181235552004010772506681414),(1303,1013416029299212421),(1307,6510305342),(1308,495452590638030889),(1312,968380035039142047),(1313,6510305312),(1316,1826878),(1317,135254360342590),(1318,463924642386993193),(1319,9445602263833949544608),(1321,1992383480595245744132),(1322,981897982156210240),(1324,6308716575),(1325,7584178256),(1327,15301746755),(1328,876604),(1330,753723),(1332,401455),(1334,2271892347914856037619194541916176),(1335,3959873574),(1336,127008492937417),(1337,120960373522613),(1339,7181475876),(1342,876636),(1344,6174548027),(1347,454917440850272261),(1348,59380540940356),(1349,55531578957860),(1350,876638),(1351,6308765755),(1352,1071983720276877513),(1353,106113677393950),(1355,62129521336386),(1356,4362559520),(1358,108312969494662),(1359,7305658338148032249991),(1361,15503909065),(1364,4362469408),(1366,1548380),(1367,14429184071),(1368,7181475908),(1369,1099001469012164756),(1370,72846082535909922618753184),(1371,855784537266094088),(1373,2271899778577775274351287710793772),(1374,454896551404675113),(1375,14905446628855839596585),(1377,981902380337037398),(1378,968389382095954055),(1379,2150168177918171692144604718940204),(1380,463926292258414633),(1381,14899929159),(1382,9003038044147445563524),(1384,35738289086495),(1386,508966136890007593),(1387,794689),(1388,14942340134597927993410),(1389,14610298741271156064322),(1390,8228216242957416915008),(1392,385063),(1394,279807396018240595494504513591),(1396,896315842521899142),(1397,118210990350469),(1398,7583948848),(1399,35737685065759),(1400,1044949476249747589),(1401,13154820243),(1403,1035914783298019358),(1406,884781),(1409,51133398310982),(1410,7248289845),(1411,905331838540906661),(1413,1035950524204638342),(1414,62129789771824),(1417,125908175888532),(1418,1810621),(1419,6913007695),(1421,945863686035488921),(1423,9076622340863711936647),(1424,62129185497141),(1425,794677),(1427,508960090515644448),(1428,56630956449865),(1429,8117513257767505510534),(1431,103366241173657),(1432,87421443252359),(1437,7895895594564756512854),(1438,74357498235985875285885039),(1441,9003096605238333579428),(1442,16510542022),(1443,9445818464107209556049),(1445,7584071759),(1446,62129320009796),(1447,10810269458237556883522),(1448,134155184300228),(1453,7895967656007152246870),(1454,134155184259205),(1455,9002898420463094104198),(1456,47832447107091),(1457,968373436022988947),(1458,262470492037476332793527459884),(1460,508960090515300369),(1461,125907571515539),(1462,1548385),(1464,70126147051756743531069572),(1465,9445818456959444811977),(1467,7674750867053080682629),(1468,9445746397715199697049),(1470,1031427680908943508),(1471,88859848225856477404135430),(1472,4362584096),(1473,6510092343),(1475,10268770437),(1476,1013428127148531847),(1477,51682885427219),(1478,1013431976714305617),(1480,106113543643284),(1481,3691421716),(1484,1810497),(1485,62127574949958),(1487,119860593524888),(1490,100617461989529),(1491,135254360342735),(1492,56631627382820),(1493,123708011389076),(1494,905310946544746641),(1495,77380144848953015792959657),(1496,761195758468890769),(1497,134154513129620),(1498,135254628819103),(1499,125909182554260),(1500,122060220784775),(1501,125908846977172),(1502,12684501093),(1503,9003074084491283415241),(1504,62129319977047),(1507,114905475432540),(1509,35737819324436),(1510,35738289143825),(1511,16510279843),(1512,2150190454793806905467598824349700),(1513,1031445274437263513),(1514,110511657263239),(1515,14965727263),(1517,62129319632927),(1518,2150170650171030010138756093460486),(1519,13490135173),(1522,131957301805245),(1523,927845989125062799),(1524,999887088878043199),(1525,127008023060627),(1526,14647102120587555913734),(1528,1049465172316979241),(1530,53330676531260),(1532,968378385771675814),(1533,8892375602350102446216),(1534,7584129089),(1535,9076667379610174193826),(1536,1008928926910234782),(1537,135254091743415),(1538,252559716987521837668862312452),(1539,13221699717),(1540,118209782030471),(1545,4362584095),(1546,4362567711),(1547,884801),(1548,968374535937269895),(1549,1013416029299310728),(1551,869299743725289634),(1552,125908511432852),(1554,9445746381771072995481),(1559,436899746289025041),(1560,6510157841),(1561,7896075746796725084252),(1562,117658348167200),(1563,1008893184392749111),(1564,6174548013),(1566,8301791522029268434974),(1567,122060220211335),(1568,1040455223679312073),(1569,9113718503640625643673),(1570,7382720599),(1571,262472003526792244406432153644),(1573,77379738971042148947386528),(1574,4362567727),(1575,423386199231815687),(1576,328798509677707281),(1578,72846340956972236735357093),(1579,508967237542551600),(1580,1008926177124515936),(1581,262470492037476332790507159556),(1582,73752592469197408141779092),(1583,6510329921),(1584,56628540252207),(1585,122060220809399),(1586,122060220588179),(1587,9445746396615688069273),(1588,1783520567308533806),(1590,7584186447),(1591,47834259382345),(1593,120959769190533),(1594,990906280721301637),(1595,1153054010859167904),(1596,663631),(1599,1108010315655078054),(1600,14429904958),(1602,7382507579),(1603,963883583378350217),(1604,9999671349),(1605,87971198328885),(1606,59927746158624),(1609,8560329707622524969126),(1611,1040435979809603719),(1612,283753167957860360),(1614,463904850171043881),(1615,10738671763),(1616,463901001410486280),(1617,2150158273491163044391432973639684),(1619,2150098843603716459575852614696964),(1621,508942496182009897),(1622,999917322159054886),(1623,7248535643),(1624,7248240693),(1626,2150158270771006118243477641109550),(1627,119989097659022580941733892),(1628,7583809583),(1631,689132111210725436),(1632,7584202829),(1633,52232104517700),(1635,1819512527936544812),(1637,4362469393),(1638,135255031505111),(1639,10884056434532395089986),(1640,8449613206687204286623),(1641,74357793388417197140197542),(1643,1044962113451778087),(1645,1008885487811174433),(1646,4161134631),(1648,1085493418036633764),(1649,2292187139941215088357867306467372),(1650,1076477972109123721),(1651,14765432979),(1654,596757225156310956348273868959),(1655,436889300593090577),(1656,1085494517682479270),(1659,8560320698774204096645),(1661,1040437629076996258),(1662,8265010644765603790878),(1664,31133308248328310979305516),(1666,262470492037476332793661743148),(1667,29140413947945),(1668,328789163828887559),(1669,15235268791),(1670,65894058146376852752597022),(1671,83572548182049),(1672,1044961022799741061),(1674,31737610574113316922708563080989802502),(1676,127005875339423),(1677,127008962584740),(1680,8560329682331609342039),(1681,32988905766931),(1683,50583642497050),(1684,55528894382085),(1685,1026935627428962436),(1686,32989308690452),(1687,292763115857379348),(1688,125908712800453),(1689,17614035657403322253988199937570127876),(1690,1040435979809603623),(1691,6107619350),(1692,30240126918697),(1694,1008890439170834528),(1695,64987363763653681385341023),(1699,116011228913830),(1700,74357424376962982666821766),(1701,105015575683230),(1702,887268506998317097),(1704,3800484190580187258921),(1705,77380144857966263972503728),(1706,9445746396615620960409),(1711,14905446627756126617644),(1712,454889953395261445),(1714,62129319927895),(1716,1031438677367398553),(1717,11953940563712092479558),(1718,32989040254995),(1719,62129319714871),(1722,1044949476249731207),(1723,4058747614811174461495),(1724,35738154827823),(1728,819747495520755752),(1729,125906229543045),(1731,74357424422001727719497865),(1732,134705074331846),(1733,8560320682272401825812),(1734,32039965665507936691077124),(1735,1013430326641557663),(1736,1013427576855863382),(1737,25841275027464),(1739,262472003526792244406902038574),(1741,1108009217821139103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331a073c52b01cd 0x3234623452b9352 0x1bd621781411532 0x5046468425158d) (w 0x19d421786f5151e 0xdc1868b05189a 0x1c7c3d884eb1196 0x127c34384310f6e)) (q (w 0x159c2b484950932 0x5342b187c10f66 0x17cc01b44258f76 0x18fc253839910ee) (w 0xe6a24acc6f015e 0x238c358839b876a 0x1ecc28784a78d7e 0x1bd621186170f82))) (q (q (w 0xa3a24ac495182d 0x12a433a8c3910ba 0x1ecc24a84a70dea 0xcc421186170f82) (w 0x9443d8832b066a 0x12560a6867f0d06 0x30c4e782930f79 0x1642ac803705ea)) (q (w 0x12543db84470872 0x9443d88d81066a 0x147c29f84310d06 0x158c3e087b3084a) (w 0x46a02cc7bb029a 0x15dc5df411b874a 0x17742ef87bd0cbe 0xbd619f8a4a8527)))) (q (q (q (w 0x12bc33288890eba 0x1ec42ac885a884b 0x1bbc34389ac888f 0x111e2238159067e) (w 0x30f224ac5590ce9 0x2f5c6c44447888e 0x158c45c84c30eba 0x12bc4e7844707b6)) (q (w 0x190c524894287b7 0x111c2b184c3067e 0x2272223c75d095e 0x111e22380c31726) (w 0xda253c15501dd 0x71c15a42a7854e 0xd8c1b4823b1a5e 0x8ee31f85f2838f))) (q (q (w 0x14fe39e81df139d 0x18863028a690c41 0xfb2377cc8d1609 0x1362239c12f08e6) (w 0x90c1f88789016a 0x2c341f083e30d2a 0x32e431085e71982 0x11540ff860514d2)) (q (w 0x7fe001806100be 0x11ac28f85671085 0x1ccc546825f02aa 0x1d4c3aa880314b6) (w 0x1eaa12fc0630c2e 0x142412f83e38a2e 0x11540ff898b0ce2 0x177c0b241ff8006))))) (q (q (q (q (w 0x2d41a1864115aa 0x1a6c35088eb0d9a 0x19436086bd0402 0x25f420384d707c2) (w 0x12a429684d50d06 0x18402f81ff0816 0x24141ee41ff8006 0x206c3b5814d04bf)) (q (w 0x29521a1c52d0a62 0x61c01b43dd8626 0xb0e1618036830f 0xda163c2c7006d) (w 0xc7401b42c18582 0xc7e18f8036863b 0xda069c0d3006d 0xaf401b42c5858a))) (q (q (w 0x35e15680d6857b 0xda064c0c9006d 0x33c01b40cd819a 0x35606a8036819f) (w 0xda1f0c663006d 0x63401b43f18cc2 0xa8e1518036831b 0xda191c2ad0645)) (q (w 0xa9401b42bb8576 0x63e0c78036854b 0xda0c9c193006d 0xab40cc4197832e) (w 0x676156819c8333 0xda205c877006d 0x264c01b44d79242 0x198e4ec80368cc3)))) (q (q (q (w 0xda116c22d006d 0xab450546cd93a2 0x1bee41280368deb 0xda113c227006d) (w 0x21bc01b470d9482 0x1cce5e980368e43 0xda39fcb7d006d 0x2d8c01b475596be)) (q (w 0x1d7e58d80368eb3 0xda3bac819006d 0x257401b477995d6 0x141628280368eff) (w 0xda1c4c389006d 0x2cac01b45af8b5e 0x7a60f480368f07 0xda3c6cae9006d))) (q (q (w 0x271401b47918f2e 0x1e6e4cb80368f2f 0xda3d6c955006d 0x27c401b46918d22) (w 0x1f264a780368f8f 0xda3e5cab5006d 0x2cbc01b47cf99ee 0x1f4e62180368fa3)) (q (w 0xda3eac8d9006d 0x186c01b467b8cf6 0x197632e80368c37 0xda349c693006d) (w 0x29cc01b47d799ce 0x1f7657980368fb3 0xda2bac575006d 0x16c401b43d987b2)))))) (q (q (q (q (q (w 0x15862b080368b63 0xbda01ac2ad0069 0x169401b42f7855a 0xd4615683508b4b) (w 0xda409cd83006d 0x232c01b40bd817a 0x206615688dc902f 0xda412c8e1006d)) (q (w 0xd1c01b4831974a 0x72e0e58036868f 0x2dc213ec2ad04f9 0x5dc01b483b855a) (w 0xde2ab803682ef 0x77208dc2ad0235 0x12f444d426f84de 0xab60ac84990d0e))) (q (q (w 0x12f62b985fd0eb5 0x88629c85310441 0x155e63c80af07d5 0x28ac316827d05dd) (w 0xc941be88b7050a 0x26ec09f851f0d06 0xf7c3ca874b02b2 0x19cc2ee85190962)) (q (w 0x1a1c2458ac30632 0x56446b856e827f 0xc6409f874b0d0e 0x1d2c0ac8250827f) (w 0x4fe045883d027e 0x1e5409f8d910f95 0xce42c9413f907a 0xb5c4ce84fa85df)))) (q (q (q (w 0x21163ca875b81de 0x2452426ca971069 0x180c40688679316 0x42c15a486f8c0a) (w 0xc1414d82eb0cea 0x20dc05e867d10de 0x21de419813f0bfa 0xad43b580c31321)) (q (w 0x21bc182829b0676 0x20dc05e88770d06 0x21be419813f0bfa 0x21146988c03097d) (w 0x13ac1a18683064a 0x197c05e869710de 0x20dc33383591166 0x2134419813f0bfa))) (q (q (w 0x20cc09f880d1072 0xb945348cb48687 0x19cc636861f195e 0xb96660867f0d02) (w 0x26d4065804d0e21 0x187e1a689910262 0xba6298853905d1 0xc9428f861f0ed6)) (q (w 0xd0c340867f1982 0xd64459880d1072 0x3ba09fc833027e 0x15441ac83439166) (w 0x4fc3f388c10186 0x22cc33c874b0aa2 0x187e3a5855106b2 0x203600b80111a19))))) (q (q (q (q (w 0x40a242c4850bb5 0x197c336410389fa 0x195c58944fd895e 0x1014028878d0ac2) (w 0xfd22b0c7dd07f6 0x25321fac3cd16ee 0xb41c645db81a2 0x12cc28083fb06a2)) (q (w 0xf541d286291776 0x78c1234629915e 0x17142fd84050c66 0x20343ae867f073e) (w 0x19cc19b85dd06f2 0x19a428f830d0d06 0x91e287867483c7 0x1244019836b0885))) (q (q (w 0x12bc21c839f0fb2 0x91c0cf88ec8cdb 0xc9419d85eb05c2 0xf344008683122a) (w 0x31944c3851f0762 0x1d8c18c866d0822 0x1f843ff87f50f0e 0x108c56286690b46)) (q (w 0x222c325839f0fb2 0x25f44244247895e 0xf7c04589150bbe 0x12bc1cf87d90fc2) (w 0x261c1e68c650a3e 0x2614242466d8cd2 0xba4432478798ea 0x20543b7884912fa)))) (q (q (q (w 0xf3448a85df0bc6 0x185c4d887870ef2 0x1f841ef85510116 0x12bc56286690b46) (w 0x1e1e26582c9124e 0x1e1c00c866d00a5 0x25f40f187768cdb 0x168c26585ff0ee2)) (q (w 0x147c257866909be 0x78e28f89730a7a 0x14c1e68491048e 0x643eb8c651312) (w 0x1a2a029c66d0fc2 0x101422185650c4e 0x1f84016803303c6 0x19b4123839f0fb2))) (q (q (w 0x78e25784910872 0x19b40f180090821 0x78e2578ac500a6 0xf343538c75047d) (w 0xe7c2488053095e 0x18ac34541e383c6 0x159c202815d014e 0x5744a340a78aca)) (q (w 0x27405384990936 0xb401980ff041a 0x1914260853d0a0e 0x31cc5ae83a70022) (w 0x19a426f8ac50b46 0x78c029866d095e 0xcc00487f08067 0x19b42578ac50592))))))) (q (q (q (q (q (q (w 0x185c052403380a6 0x184c40040538d3e 0x2dcc2b38687026a 0x31043f6853d0932) (w 0x252c42a409d8066 0x5d44c28783013a 0x1e843f08849095e 0x22342eb409d9882)) (q (w 0x274321864d0986 0x12bc620853d0f42 0x150c16f8770813b 0xcc3f689610a3e) (w 0x29e257888b0c86 0x29c273809d00a5 0xf3c5a240539546 0x29e5c98740813b))) (q (q (w 0x31cc06580750719 0x32c03a841081ff 0xcc053415d98e6 0x2740ae80c30fb2) (w 0xe7c257888b0c86 0x6a0aec0530872 0x139c27080190072 0x190c3268b5d01ae)) (q (w 0x258401cc15d095e 0x16945c4851f03c7 0x28a41a3420d9712 0x223438987d70ece) (w 0x147c0198b730d0e 0x1f5c2578779041a 0x1afc36d84bc847f 0x91e54485cf0bc2)))) (q (q (q (w 0x1dba1cfc5390a62 0xf7c1bd8b4d17b6 0x1ffc6b7884e8887 0x14c412387568923) (w 0x35bc3bb42478a72 0x110c24882470ec6 0x91e05f83df0996 0x1fac3f9839f0ec1)) (q (w 0x1f641c9823f048e 0x1f8425783df0996 0x8340298033017e 0x8341a881e2841b) (w 0x2ec27241e38a3e 0x141a05dc4df199a 0x139c4f084210a7a 0x83605d864d0716))) (q (q (w 0xf3c27389db002d 0x2d7425f820d047f 0x57425780bb0c86 0x14f401c84b48177) (w 0x4c3eb84e70036 0x223c1a3401382ba 0x2d7423c871313a6 0xcc25786430072)) (q (w 0x2ec2a18b8903c6 0x2ec2a189610026 0x3fc5a240138026 0x14c0ae84af02ea) (w 0x12fc11f838a8067 0x32c03a80330c86 0x57402984af18e6 0x1d41c540138026))))) (q (q (q (q (w 0x5d426083a700a6 0x12bc00984c30c86 0x333400d403382ba 0x130c32184df0066) (w 0x4e257815d0026 0xce3438289175d 0x146c28c84e70035 0xdec40340398026)) (q (w 0xc643318b9e80a7 0x1e2c008838b0cea 0x146c01c84e7002e 0x4e00985090a32) (w 0x1a04341850f022d 0x145c33a40398cea 0x136a01cc3130072 0x293205dc74519ae))) (q (q (w 0x1a0207fc2cf0c7a 0x109c0ea411796ca 0xb0a0aec173062e 0x3fa0bac6430ca6) (w 0x101c67140ff834e 0x78e29b867f14b2 0x6960d280df05a5 0x16220b9c1731009)) (q (w 0x8361d085ef0b7e 0xdd211fc42f0bd9 0x22ca123c27b02aa 0x9ee41386791862) (w 0x2cec04980a3048d 0x2c4c13d872d02aa 0x196c1528711042a 0xb042ba81970326)))) (q (q (q (w 0x34c32f8795057a 0x14541a140938ff6 0x24c17d80d30cea 0x28e1ac85aa8127) (w 0x1f9a123c5091411 0x9ee0498831065e 0x1cb2169c85b0fcd 0x2344413834398a2)) (q (w 0x65c32d87111626 0xaf4160857502e2 0xd1e04980d307e2 0x52441981470e59) (w 0x24c06980ef029a 0x51e3b5834705f6 0x1ee42d78b5b01e1 0xcba0a3c0d3028e))) (q (q (w 0x1dfc39f87e705f6 0x19e409a809301a6 0x4d413d432f828e 0xd0a13dc1470cf2) (w 0x24c247883302ae 0xcbc3dc81470cf2 0xb4a197c27b02e2 0x65c38842d3963e)) (q (w 0x2dac589865105a6 0x9ec15d832f104e 0x51c04980d305f6 0xcbc0518092828f) (w 0xb0432d8b13104e 0x24e1f880d3028e 0x8fa051c2a101d1 0x7ec42c8cb102f6)))))) (q (q (q (q (q (w 0x51e0a9869281d3 0x6542c882370079 0x13ec34b8bba807b 0x10541d283fd0796) (w 0x186a0cbc7b516d6 0xe3401e81970bee 0x197c20783cb09f6 0x10142df83fd0cae)) (q (w 0xe945b587b5082a 0x105406980f0807b 0x3c20cbcb6b0f6a 0x2dac3da84150972) (w 0xd61b58034846f 0xf41148197046e 0x195c1d2865f1ad2 0x147201ecb6b0962))) (q (q (w 0x18f43004197886a 0xc6411782b51016 0x1eec42088471086 0x16fc2da803f1646) (w 0x2eec08d838f0186 0x1404001823718e6 0x2dac25887b5007a 0x10dc22b82288237)) (q (w 0x197c2e188810802 0x10542588657074a 0x46c01e8b6b0f6a 0x46c0cb87328237) (w 0x1ed4258803d0a02 0x1a5c1ea403d96d6 0xf61d2803d0cc2 0xf408dcd0f0ab9)))) (q (q (q (w 0x11ac24c849d0e9a 0x16fc01e83a507f6 0xf43a641978a12 0x1a1c09642379646) (w 0x2c4c0168084825b 0x4b42b6881902b6 0x16fc01e83a51616 0x216343880f0932)) (q (w 0x1ec01688191625 0x362c3a1402d874a 0x6c06184e9010a 0x146c016838d10da) (w 0x1ed411b880f115e 0x65c2df803d074a 0xf4009874c805b 0x1472016cb23005a))) (q (q (w 0x195c038820d101e 0xd4417b8b131076 0xe9432f802d0016 0x35a016c5bf007a) (w 0x130432b84b31a22 0xe9432f802d097e 0x112a016c5bf007a 0x1472042c017090e)) (q (w 0xe3c1fd87d90932 0x16fc3da838d0822 0x35e1d2802d0fba 0x21604284931ae9) (w 0x4b63e786570e41 0x4b41d2808501ad 0x1d32042c5bf005a 0x1424457803d0236))))) (q (q (q (q (w 0x10746ba849d08d6 0x1f743da85bf025a 0x12c41d2802d0fb2 0x12c4114402d810a) (w 0xf6416b40858966 0x1de4066847881af 0x41a066c02d1842 0x14ac1b1411b8a4a)) (q (w 0x18b413e87da825b 0x14246aa856f010a 0x19cc33a82a90bba 0xdf418c82851456) (w 0x19544d087af0f96 0x1dec0ac868704a2 0x1ec434183250e7a 0x65c08387ba832f))) (q (q (w 0x117402c41078f66 0xc943ae8509029a 0x1eec34189750cea 0x1cf4083831318be) (w 0x26b463b8430820f 0xe0c0ac86870a7a 0xb7c19b87af0f62 0x109422341978d06)) (q (w 0x65c28f8c630f5e 0x21ca0cbc113095e 0x1ebc33283db187e 0x8362d188890a86) (w 0x12bc00981970eba 0x12bc009820c832f 0xf6c61f80f2841b 0x1efa114c4250026)))) (q (q (q (w 0x147c19f84251156 0x1f14106875d0452 0x11ec3654229832e 0xe0c28f897d0f7e) (w 0x65c3e282290f5e 0x1c7c09d87b08453 0x1f14114815702b2 0x4ee106875d032e)) (q (w 0x130c260865f0d51 0x4ee09d873c832f 0x3440338095011d 0x1dec39e84fb02ae) (w 0x55c077848d081e 0x143c682408f8e7a 0xd8c13486750a2e 0x1ec42ac81411996))) (q (q (w 0x25622287b30f82 0x122c34389a7020d 0x836363813b0f72 0x1ebc3ae834b0eb5) (w 0x143c57285e503c6 0x97c33a86730a2e 0x56410687c5152e 0x1dec3e0873d012a)) (q (w 0x1c7c09d87b90f66 0x14dc083408f811e 0x1ee436386870caa 0x16439e40958276) (w 0x30543ae808f0aa2 0x1ec409d87b90ab2 0x25f43df4059812a 0x19cc2b282930a3e)))))))) (q (q (q (q (q (q (q (w 0x1f142ac85630d16 0x18bc363808f00b2 0x316a04ac6c70f62 0xf941f683b30046) (w 0x197c04284bf0726 0xa7438f87bd092e 0x9c428b850f0bbe 0x19d458282b9056a)) (q (w 0x15644e780d3007e 0x158c3d987c10186 0x1ef2083c7b108d6 0x205c2618b210cbe) (w 0x130421980a5010a 0x1ec43e28563020e 0x1edc02c808f0e7a 0x41e09d87b9012a))) (q (q (w 0x23c252815b0a7d 0x836083809500b2 0x1f6425f865f0de1 0x1643e2808f0ac6) (w 0x1ef2114c20d0866 0x97c54b82b912ca 0x1ecc3e0815901a6 0x30c08380590f8a)) (q (w 0x192410684370866 0x41e39e82290cae 0x191c32f85cb1401 0xec43df84c30c86) (w 0x10cc1f28373010a 0x11ac08384c10726 0x1edc02c808f0ac6 0x41e09d87b9012a)))) (q (q (q (w 0x177c1a285fb05c9 0x191c32f87bd0b96 0x65c26187bf0c86 0x65e3e287b30f82) (w 0x12c46988a970f79 0x1ecc3e084c1032e 0x1643e2808f0ac6 0x2a5a04ac0950276)) (q (w 0x1643e287b30f82 0x1cf401a80d2832f 0x197c1d5866f0cae 0x158c20981970f7a) (w 0xd604a8107011e 0x24543ae85e303c5 0x5640698d8f12c6 0x41c3e287b30f82))) (q (q (w 0x13ac04a813b0f72 0x1640478035014a 0x55c36740358e7a 0x1c7c083808f0ac6) (w 0x1f1401a87b104e2 0x1a7201ac73d00b2 0x2c8c3dd4045808a 0x145424a4059806a)) (q (w 0x30ba047c0350f76 0x129c5c8871f03da 0x145404786c70f6e 0x16401a87bb01a6) (w 0x12c0d740358e7a 0x16617e8d2c8097 0x3212047c21911e1 0x25655d870308a2))))) (q (q (q (q (w 0x29629885390819 0x1b04083c6090d01 0x11c264413b998e 0x29a417f404791ea) (w 0x2bc63c83e4832f 0x78e6a58376835f 0x102a106c0471809 0x1dd210cc0d30396)) (q (w 0x23d2114c0d30546 0x311a11bc33d19ba 0x25f46608c85066a 0x8fe48685fd10ca) (w 0x1d4405e8a970e9d 0x1d0c3a98003047e 0x10e46c78b9e84bf 0x9c4214874884e3))) (q (q (w 0x169c38b849f02a2 0x325c22280350b4a 0x1d343718c470faa 0x145c192832b198e) (w 0x19cc09085150a1e 0x1d4c00183130cea 0x17642ca87570546 0x25d439b80bd0e9e)) (q (w 0xc4c62642718e86 0x282138c74304e2 0x143c3a68d0102a2 0x1424001849d0a2a) (w 0x143c54c87c28143 0x17a405087170282 0xc4c33a8673189a 0x15cc47f89750e6e)))) (q (q (q (w 0x1d4c001802d0e9e 0x9ca050c7510e86 0x27ec36483eb03a6 0x14cc04a86eb14da) (w 0x2561da821d1a02 0x66e3728a6d0335 0x31e4303853308a5 0xd842ec8cc683a7)) (q (w 0x4b40a080950336 0x2c0c28a81d30dc6 0xc4c33a8673189a 0x2843a483b5072e) (w 0x1d5c3a187530006 0x25612f82710ea2 0x1d2a050c3251901 0x1cdc19280a11392))) (q (q (w 0x2c8c3a640a18696 0x28447d8742825b 0x9cc2ea809484bf 0x4dc0a081110072) (w 0x1bac55d85550d92 0xd8c3398361085e 0x181c12f84ed02de 0x1a0c34086090622)) (q (w 0x1d0c19287530006 0xc103416f8142 0x5bc3a1825f8ea6 0x1d3a0b7c0a1064a) (w 0x11343a880bd0156 0x1a0422885fd0c0a 0x1d4c001816f0d06 0x2ae0508743064a)))))) (q (q (q (q (q (w 0xfb41f280210089 0x42c02a815e808b 0x8dc46088f1018e 0xc6414c86750f4e) (w 0x9c6198844c82df 0x9ee19e87a71abd 0x19e2049c0930e95 0x19e213ec5151866)) (q (w 0x9f61ac827d1166 0x89c390809d0715 0x1be43c8803d0fa6 0x2b3204ec4af0cc6) (w 0x12bc06983e1180e 0x27613e809d0cc6 0xe2c18e81030eb1 0xe241f086f90eaa))) (q (q (w 0x40e0698b910cc6 0x3c40ac878f187d 0x198c21d80d301de 0xeb404e42278712) (w 0x9f433182270206 0x40e0fb8034813b 0xb0a0c7c18f0069 0x1c8a0fbc0c9054e)) (q (w 0x1dda113c7e51862 0x5540ef427d92b6 0x20fc21f876e83bf 0x142449a84c6850b) (w 0x2c1c33d4293928a 0x73413780631052 0x2da43b4426f82e2 0xa14593803d0e56)))) (q (q (q (w 0x1cba0f6c29303da 0x145413e426f84de 0xa4c142427d908e 0x5c41f087d10cb6) (w 0xa1604e827d057a 0x7b2149cc370fd1 0x293c0aa826f0a4a 0xb0401a865b054a)) (q (w 0xa141f8873f0326 0x5c404e868904fa 0x5565c88bab057a 0x4d42658c350525) (w 0x64e04e80ef0296 0x7a401b41ed8546 0x7b4160403787c2 0xaf4017803707e2))) (q (q (w 0x27c0c9403781e2 0x55401b83df0c2e 0x293c15287d0806f 0x55401b81590d0e) (w 0x14d43b64037857a 0xb441441558a46 0x9be5b6803683db 0x9f62998c791459)) (q (w 0x5520c9cbab0325 0x1b4c28f86bb0f92 0xf840018d6b145a 0x5560c981e9013a) (w 0xa161da85fd1125 0x26bc41f803d1052 0xe8c420809d05f6 0x64c15186f9024e))))) (q (q (q (q (w 0x9be01b826f108e 0xc7c60f8d470ebd 0x64c15180370df2 0x20fc01d84670543) (w 0xed40f488310f5a 0x1be409383a31082 0x185c04f82a3006e 0xee04e819304de)) (q (w 0xe4c0eb819f0541 0x18c55d83e9043a 0x9f40aa8a6d0ce6 0x19d41cb85090a1e) (w 0x21041da803b0af2 0xf8417d80031086 0x7a44188171006a 0xdc37c81270746))) (q (q (w 0x9bc30b809f0546 0xbec467809d0326 0x14dc4be4037806e 0x34c5d580368077) (w 0x2760a58bd4806f 0x2d92036c06d0069 0xf43f2409f8a66 0xc6433b41558fd6)) (q (w 0x1c11387e88327 0x228c079815903be 0x138c15f8b450a3e 0x75e39387a90fe2) (w 0x5643f48b23006d 0x75e0eb866901e6 0x77e3898a070fe1 0x1c9c0ef847d03ad)))) (q (q (q (w 0x77e0f9803483af 0x75c0788c89006d 0x32c4158821e83d3 0x21045a185dd0ce6) (w 0x210c16480bf076a 0x7ce0bd883f02e2 0x221c0e882ef11e9 0x37434781d18da6)) (q (w 0x20fc32f81f309b2 0xb2405f817902f6 0x87e14c846f1086 0x2fc113c0fb01f9) (w 0xa6423788430592 0x1a3c0f981d084df 0x87c41f84ab0cbe 0x11bc137817902f6))) (q (q (w 0xa6442182c9017e 0x15242a38c5883a3 0x87e228868483e7 0x9be0a081370e31) (w 0x1d1a13ec1370e6d 0x3244eb42a1828a 0x19c13742bb819e 0x4d44ac82bb01e6)) (q (w 0x5c41a78ab684df 0xa8c1f88505045a 0xaee0698990845b 0x51466d426f84de) (w 0x4d406780eb00e6 0x8b43d640cf84de 0xd41ac800900b6 0x50439780eb1762))))))) (q (q (q (q (q (q (w 0x8b61378135019e 0x8b40648b310541 0x9bc3b681410e5e 0x32609b8145019e) (w 0xb1a04ac0950e95 0x25433480cf8156 0x186204ac0c906b2 0x15ac178850906b6)) (q (w 0xd8a064c13508d6 0xec407f422d864a 0x11e404c87a884df 0x26aa04cc4cb0716) (w 0x27742d488c50c4a 0x1ea434381590cca 0xe4423c873b0012 0xa861c5816b153a))) (q (q (w 0xa8415fc5b30f51 0x1ca2150c38b08f2 0x146c23c868718ce 0x34ac1d7838b0012) (w 0x15ba04cc0990542 0x15440048a930d0e 0x10cc21d87131342 0x11e41c580990e22)) (q (w 0x5b450c87a88543 0xa84004861d02d6 0x5b61c580990e22 0x1684312871b0f51) (w 0xebc1c5816b0722 0xafc23c816d0932 0xe2c23c8499075e 0xafc23c42a182da)))) (q (q (q (w 0xf443c542d38716 0x5642b7856d118a 0x5ac169873b0f52 0xa8423c86870716) (w 0x11a401b873a8543 0xcc01a808b0e26 0x1bf41d785f907be 0x1bdc4d884790542)) (q (w 0x264388838b040a 0xce1c5800902da 0x1ea400485bb0859 0xd418c87cc8133) (w 0xe4c37e84790132 0x5b61c5873b0df2 0x10343c480b30089 0x1444285846d055e))) (q (q (w 0x128c2ee86710ce6 0x1d43d486f91356 0x26c423c85790e76 0x2a741c983810dee) (w 0xcc3a387b50dfe 0xf12022c38b02da 0xfb41f289170dba 0x142c236889f0dca)) (q (w 0x17743388cb10a22 0x26ac01a81010946 0x1d43d480990df2 0x26c423c80450e76) (w 0x2a741c983810dee 0x5b41c587b50dfe 0xd2019c0330e8e 0x126424240458b8a))))) (q (q (q (q (w 0x2662a48bb880eb 0x72a0b6c54303e5 0x5443fb41cb806e 0x7ce009892282a3) (w 0x2ffa102c2a3103d 0x58c4d142a1979e 0xb4e2e78702855f 0x238a0d5c6090355)) (q (w 0x173c55d42f18ba2 0xbf6302850285ef 0x74a10cc0370431 0x5e469941d38776) (w 0xa3e204828e85ff 0xd2101c20306f1 0xa0401a427f84fe 0x61e0c380348503))) (q (q (w 0xd213bc2770069 0xa2401a4287850e 0xc762e080348513 0xd2197c5b70069) (w 0x16ec01a43438b86 0xd1e2de8034868b 0xd2145c28b0069 0x1f401a427984f2)) (q (w 0x206040803480fb 0xd2041c0830069 0x1a401a407780ee 0x1c6038803480d3) (w 0xd20c6c18d0069 0x6d401a41e783ce 0x6de0db8034836b 0xd20dcc1b90069)))) (q (q (q (w 0x6f401a41bf837e 0x62e0c58034837b 0xd20c8c1910069 0x78401a407b80f6) (w 0x6ee0dd803483c3 0xd20f8c1f10069 0x7d401a41ef83de 0x7160e681c4806b)) (q (w 0x6620e4c1cd0391 0x7340444199839a 0x7362e884628113 0x86a0fac6170b91) (w 0x34fc16f421b8b9e 0xdc394434f8ece 0xc5c0b9867286a3 0x16cc2df811e82e7))) (q (q (w 0x22e41a7435b88f2 0x105c1c68b230e8e 0x11e41ad87130b7e 0xd3c3318728869f) (w 0x63c2c7434f8066 0xf74339435b87e2 0x105c20e841106b2 0xcc1f885890bba)) (q (w 0x1c021b0c34f0722 0x6621a8c36106a2 0x8c62c785890462 0xcc1a783510cbe) (w 0xa2401a434f8722 0xd860de85ac86a3 0xdae3ff803d0ff1 0xdce3ef81bb0e01)))))) (q (q (q (q (q (w 0xe2e04180450801 0xe7e18e865f0b1d 0x5ac3d4834503e1 0xbb4191416982d2) (w 0x564343837f06fa 0x5ac0c9874682d7 0x177458287010512 0xc741cf85890316)) (q (w 0xe4401984790cbe 0x24144816885db 0x1c044a0801c82d3 0xc6412b82890516) (w 0x28a43b3428b88f2 0xc8e1c687f11172 0xfb40a08c79038d 0x17a42be850f003a))) (q (q (w 0x2c1433a805b00fa 0x264406188730572 0x1d1c18c86f70702 0xe341c586ff1646) (w 0x1bf423c81690066 0x11d4139401d85da 0x1a6435086c5143e 0xda437786c10d7a)) (q (w 0x304c09b83330652 0xc8c388801d0ece 0x26c437b83811152 0x1d1c18c82ed0dfa) (w 0xe341c586ff1646 0x7623c81690066 0x8dc28b854b0399 0xa6433a86830d02)))) (q (q (q (w 0x161c3b3834b0e26 0xc9418c89b10702 0x22e41648d4a826f 0x85c09b87110fe2) (w 0x564343816b06fa 0x1d1c145801d0e02 0xe341c586ff1646 0x76019847902d2)) (q (w 0x7409bc31906f1 0xd3c15f823082d3 0x11e40b486fd0cbe 0x1c4400e83910066) (w 0x8bc0bc8bd082d3 0xc6406182b9056a 0x1c541c783b5098a 0x1bfc11885b30f52))) (q (q (w 0x1bdc1c0802d0cbe 0x741c8803308f2 0x4dc37e416982d2 0x1f4200ec01d02d2) (w 0xe3c26241698546 0xcc06983e10012 0xd6a004c01d006e 0x199c1b0401d863a)) (q (w 0x71e25d858c8067 0xb5a117c0090e51 0xa241be4273837a 0x112440d806a8517) (w 0x145c338406b8aba 0x149c11742b98bd2 0xafa017c02f057f 0x20c0ef42bf80ee))))) (q (q (q (q (w 0xb161f082c485db 0x14a42a98621113d 0x9e410a43238a22 0x2c31a42798502) (w 0x20c02284028503 0x5c008822e8653 0xeac2c640118036 0xc7431c40178bde)) (q (w 0x2a200dc2890d0e 0x1cda026c0ad009a 0x3140b740ad9342 0x1ddc18c8a971182) (w 0x187a199c9a10ee6 0x143c4c5434f8632 0xe0648a867506c3 0xe2e33a850f07c5))) (q (q (w 0x34521c6c077145d 0x3bc036804f0186 0x3cc1178003007e 0xe3e0ac8c9f13ce) (w 0x13e079804f045d 0xe4600081ff0425 0x7060e0834905ad 0x27243408af70eed)) (q (w 0x1a841c882728693 0x1acc3a087490ea2 0x101c4b183250d7a 0x2a3443589c912fa) (w 0xe7e39b853714b2 0x8ba003c1bd000d 0xe3464f80f300da 0xe2a1d7c87b0747)))) (q (q (q (w 0xc342268c4d0656 0x1dcc3b683af0ec6 0x132c00385371236 0x1e4a1c5c4550006) (w 0xe640ff81db076e 0x2434195826d0bc6 0xc342268b05189a 0x1a821d7c7730ec6)) (q (w 0x258c35e86b30722 0x14dc52c8a8d080e 0x1841094391875e 0x84e35986a10002) (w 0x311467d860518d1 0x296454682130bce 0xb2430b81630a6e 0xe3c591876c82c7))) (q (q (w 0x258c3b986750a12 0xe2c1c881630632 0x58e22a80030592 0xc30b83330ec1) (w 0x4742878d268667 0x272420388671a6e 0x58c199853714b2 0x4761cf800308aa)) (q (w 0x19fc301800310cd 0x58e29b8a59080e 0x12a462783c309a9 0x1af430186dd02c6) (w 0x258c52c867f080e 0x4743b48537105a 0x58e18c8380823b 0xcec1a084550006))))))))) (q (q (q (q (q (q (q (q (w 0x1dc429b882b0d06 0x27dc1a4411d823a 0x14dc3b483b50b3e 0x17f42ca861712fa) (w 0x47401d8333023a 0x9e0138182823b 0xc1414d8859056a 0x2e1a0c1c6ab0d72)) (q (w 0x146c5cf433380ee 0x177c10143498a32 0xcfc49382e88407 0x17f4432897d1982) (w 0xe0603681e885d3 0x3ca1c5c1bb05ad 0x2bc4117407d80fa 0x15dc127845b09e6))) (q (q (w 0xf343328a910b6a 0xe3e1868378849f 0x34f412b81bb0069 0xe4604180f106d2) (w 0xcbc2bb81911275 0x1ff419981d6873f 0xeb44b84333895e 0x130c58a82c0875f)) (q (w 0x1b443e42c187c2 0x147c0cf8cac8767 0x7ae2fe897d03d6 0x12bc0058c0903d1) (w 0x1384024813083d3 0x2c25783808093 0xe0662a81988263 0x67207acd3d01e9)))) (q (q (q (w 0xede01a81df04fe 0xd440dd8d3d01e1 0x9e21ddc847008a 0xf0e46380350552) (w 0x1fa1e2c2971215 0x93a03fc3a10b7e 0xeb4331424f97d6 0x46622f81188743)) (q (w 0x1a421e5c1bd057d 0x92c0e443d187c2 0x726155852705b6 0x3bc079806d1a79) (w 0xb7404b80348497 0x3a404a409785ae 0x66a1eaca991502 0x4ec55f85d91996))) (q (q (w 0xe5c371870507aa 0x8fc0e983b51652 0x13743f488431022 0xe3c1f082288277) (w 0x4ec414803d107e 0xe4209dc4dd0fd2 0x11412581350626 0x63c41842299052)) (q (w 0x20fc17b821d1336 0x9e45a3424b9022 0x265402182e307d6 0x289c2ec8b7f0bf6) (w 0x92a021c3b513fa 0x1774021819b0282 0x1a343cc83130ce6 0x103435b82c906b2))))) (q (q (q (q (w 0xed41cb81d31652 0x8fc423813b0452 0x2e02021c8431022 0x26c115849d19b6) (w 0x20a40f68083008a 0xfdc18885fb0a96 0x4ec02187e90662 0xd6411f868d108e)) (q (w 0x3d2021c8431022 0x52c4148083013a 0x152c6bb8680813b 0xa4c3d3809d076a) (w 0x10c3fe80370fd2 0x79c0f0892c813b 0x20fc075865f00b6 0x67c0dd89fb1a7a))) (q (q (w 0x21ec1a58d0b05ae 0x1adc1cd85370eda 0xed45948397081a 0x1ff40e988431022) (w 0x3d604e82c90086 0x1db429b897d0775 0x3d44148083069a 0x27602187fd013a)) (q (w 0x20a401e8137107d 0x10c3fe8037013a 0x4ee29b86a081eb 0x16c0cf89fb110d) (w 0x21ec1a580eb05ae 0x10c3fe813b0eda 0xe5c59486e50daa 0x20440e980f5076a)))) (q (q (q (w 0x99444f40eb9086 0x7641f581dd0346 0x1bb40bc806110b2 0x4ee40888430d76) (w 0xfc34e83191a45 0x4ec07580c31a7a 0xed45948397081a 0x74c421881101ea)) (q (w 0x10c3fe8037013a 0x764030882881d7 0x9ec177803d0d36 0x1a8c64e8b61107e) (w 0x3ac3f481a702ce 0x10c3fe8037013a 0x1412021c8431022 0x14dc003409d831e))) (q (q (w 0x27d422640078eda 0x3ae42081bd1022 0x6f433382a305b9 0x1a07ac0431082) (w 0x21040de82d70696 0x10c07a80eb0ffa 0x1ff44e48cfc800f 0xb7419282a3089a)) (q (w 0x2104333881105ae 0x25d42d8876c81d7 0x199c3cc80370ffa 0x4dc07ac0431082) (w 0xf408e413b800e 0x136c683844f0d0a 0x19fc08980f510d2 0x1c29b8a59080e)))))) (q (q (q (q (q (w 0x7c3a340078086 0xb6c10b82ab0d82 0x1c07080db19f6 0x1ff419280eb0386) (w 0x25d44e4840714b2 0x210c3cc88110a6e 0x20fc02188410cce 0x266426340078276)) (q (w 0x65469e83ad0b9a 0x192c32d82ab0e8e 0x346409d883f0aee 0x1c3b680eb0386) (w 0x1ff200fc0431082 0xb6c192834b089a 0x2044003876d003e 0x3d402188410cce))) (q (q (w 0xc144fc8bdc800f 0x58c14c881d0672 0x744095884708aa 0x1fa411b88431022) (w 0x140b7401f800e 0x8dc00f81830d62 0x1fa442188110f4e 0x20a40218579000e)) (q (w 0x2444090401f807a 0x3ae18980db8662 0x204400f80370ffa 0x1c3f480431086) (w 0x177c623830e803f 0x2454361870f0bd2 0x1e9c00f883f1086 0x1fa40218811046e)))) (q (q (q (w 0x60454340f5800e 0x18ec26d88eb11ee 0x3d40f28533015e 0x7c41f88430d7a) (w 0x204411b82990f4e 0x2f7207ac0070fd2 0xc1429989f9008e 0xa6407a881d0672)) (q (w 0x1c3f488431022 0x24442f482f081eb 0xfdc0fe83010e6a 0x244462686848277) (w 0xc4c198831107ee 0x223c29685330276 0x20fc07a80370ffa 0x10c00387e9003e))) (q (q (w 0xd1401a40079022 0xa444a401f837a 0xc1469640298056 0x2164461840c8057) (w 0xe72021c98b0bc6 0x1b9400088fd0daa 0x10e2ef85e30086 0x3d60de832f1925)) (q (w 0x77a09dc8eb0709 0xcd40834097812e 0x19fc4898294820f 0x15cc4ca868110ea) (w 0x17ac0bf858082df 0x76402e827482ff 0x3f40628ca71206 0xadc07d83150606))))) (q (q (q (q (w 0xa646948abd02f6 0x49c0da820480bb 0x6ec1a840fb863e 0x319207ec071008a) (w 0xafc11789890232 0x183a08cc06d00ee 0x3282093c3450372 0x28920cac06304d6)) (q (w 0x2b2c07f41b98a82 0x5641bf41c3867e 0x21e0db808683a3 0x420dbcc770021) (w 0x31dc2b4848b0a32 0x420eec15916f2 0x54c44188a1135a 0x7860ac83a283bf))) (q (q (w 0x6de4d688c9036d 0xddc26b8187183d 0x4207dc28901f6 0x28620c3c8a10a8a) (w 0x28bc154805b114a 0xdf402782571456 0x26aa0f2c159193e 0x153a0c5c18b0be2)) (q (w 0xdb4115818708ca 0x8ba0f3c2510ada 0xaac03bc06d00ee 0x816003883283db) (w 0xee406f81ad10bd 0xac1698b04835b 0x3c00a822e8453 0xc5c36f400f8032)))) (q (q (q (w 0x5646088950056 0x1b941818d6d0d29 0x10641564019913e 0x8ae022808302b2) (w 0x25a125c2050e99 0x15dc10881bd0796 0x1a454f4257865e 0x1a52034c3d7037e)) (q (w 0x2aa2132c6b3000a 0x1d043a1809504da 0xa4e152866a84d7 0x13a113c299044d) (w 0xdc3a0404f936a 0xa6468342958fbe 0x19d41118670854b 0x1ffc01b874e8447))) (q (q (w 0x139439388a2855b 0xade257808317be 0xc4c62f851500d5 0xbdc658406b828a) (w 0x197c1d742bf83f6 0x26068800885df 0xf8425780d31765 0xdb61bc87fe862b)) (q (w 0xdfe02280830135 0x4e60a281390ec5 0x6f41e1852700ed 0xc740ce4385868a) (w 0x17441fb89268723 0x66610b81988747 0xebe302825b18ad 0xbdc36b839d0945))))))) (q (q (q (q (q (q (w 0x21643d1870502f2 0xa6c658830501d2 0x3a6285851103f6 0x1a120fdc00f0709) (w 0xcbc2c5423d847a 0xe762a48cd0870b 0xeee24684970021 0x13f203ec15700f9)) (q (w 0x6721eac53d0a82 0x6da0cec035044a 0xc5c35e42258d0e 0x2ed400843d9860a) (w 0x856007821487b7 0x268a1eec00f1385 0x3c2bf43e3801e 0xfb60078c1e87d7))) (q (q (w 0x33b21fbc00f0f95 0x3c62e43fb801e 0x36007800c87fb 0x51a201c00f0df5) (w 0x3c3144147801e 0x10360078560880b 0x228a06bc00f01ad 0x3c0f2440f801e)) (q (w 0xf0e00783c283cb 0x3ea13cc00f04f1 0x3c15b40fb801e 0x2a412a8208801f) (w 0xfb41198235009a 0x56c1ee837d0696 0x1da026c687093e 0x34417742098196)))) (q (q (q (w 0x3c42e381ee81a3 0x8ce03b882107ae 0xa6406280c7039d 0x338403c8380839f) (w 0xca203fc5bf00fe 0x1a5211ac487078e 0x364a06fc0df01b2 0x168c3b741a38346)) (q (w 0xf5428d801084ab 0xbbe1c182b78a82 0x48e0f881230205 0x334a12ac255107d) (w 0xcbc33381bd0382 0x197c1c241c18aee 0xdf62ee83298aee 0x15dc0de832f0b51))) (q (q (w 0xd1463f80328703 0x79a019c667037a 0x79e3438499005a 0x8521c2c1bd07f5) (w 0x7b404b43c784fe 0x199c1a281bd05ba 0x26065800883db 0xece1d982dd81de)) (q (w 0x3e629780f909e9 0x2644104c20901e5 0xec407a43d7829a 0x8ae343822a87bb) (w 0x13a042c0850985 0xd2c0778be7117a 0x5060a088cc87f7 0x40c2c5827f0bed))))) (q (q (q (q (w 0x1046466874084ff 0x104e2fe8d7710c9 0x1ee03d8071045d 0xb63a4802d0e9d) (w 0x1d443a7837d0ce5 0x19fa1bec8f102e2 0xe0220ac6030a52 0x326465c43818cce)) (q (w 0x26dc20d425b84b6 0x45417544178056 0xc1414d8a590676 0x1664025859a822b) (w 0xaa413b83c68097 0x9de1a582d906ea 0xfa216cc1130239 0xdd61c386e5196e))) (q (q (w 0x38c341821f0d01 0x227c1218680843f 0x2ca41cb8101132a 0xe1e01583b503a6) (w 0x9ce3a080ab04e5 0xfa21e3c7511726 0x8c32081b109a2 0x540b280010052)) (q (w 0xf6435988950532 0x2ef43a740159182 0x199c0de81c104ee 0x197c1a941c18e82) (w 0x1d3c13bc319095e 0x1d2c3a8827307d3 0x1d5c3a98003152e 0xdf618c837c84e7)))) (q (q (q (w 0x2a2c0148c470275 0xc1415883d90b0a 0xdf44d785df128a 0xf1c3a98003046e) (w 0x7043ab827312c6 0x1d443ab811d02a6 0x4ee1ef8273025a 0x54e2d181250e6d)) (q (w 0x1d040e0c5a30e6d 0x1d2c2268271066e 0x4ec3a18003025a 0x178c1ee839884e7) (w 0xcac48687410e9e 0x9c44d78673189a 0x1d443a98003089a 0x1d0c139830d0eae))) (q (q (w 0xc641a9413b8276 0xfa2158c65f04e7 0x1d4c00182e50bbe 0xd4e3ab874b0bfa) (w 0xd4c3a082210381 0x25f44328cc112c6 0x17f43a98003025a 0x4ec0e0c7570e96)) (q (w 0x104c142874086a7 0xd4c09d8757076a 0xd241ea89608277 0x80c4c1874f0693) (w 0x1d2c3328757095e 0xd4e3a8813b025a 0x3741becd370f11 0x178c0bc81610956)))))) (q (q (q (q (q (w 0x26bc14c867311e2 0x1d0400184550632 0xd4c09d87530eae 0x96c623814281bb) (w 0x50e4b181ff08e6 0x363452984ab06f9 0x15dc2e6839311fa 0x5e42ee85e30e9e)) (q (w 0x32c420d89af02e2 0xc1414d802b10b2 0x1d5c00184550286 0xd4c3a8813b0ea6) (w 0x37606e82c906b2 0x115419a832b02c5 0x3743a189370006 0xb641a9813b0eae))) (q (q (w 0x3761a9875707be 0x2c402141638382 0x2194172897b0486 0x115459483870bfa) (w 0x3740b180b1876a 0x4ec3a987570006 0x84432c89e281bb 0xa241a881f1005e)) (q (w 0x42017c1bd068a 0x6f4690413b8a7a 0x13c4204830e82c7 0x31e418741798dd2) (w 0x83e18b820e8383 0x8463858adb061d 0x76a1a8c859043d 0x1a021a9ca6915c2)))) (q (q (q (w 0x1b8a1bec6090682 0x11c45218ad906ca 0x1d0c01780a686cb 0x29e06e87510e96) (w 0x2fe21b2c14506c9 0xc3405582b5052e 0x1d445e58741037a 0x62053c74b014e)) (q (w 0x10bc661881b008e 0xcfc47886750482 0x31c48a874f05be 0x6dc13b8a930632) (w 0xc591874d0d0e 0x8dc05380c30ea6 0x1d2c3a1802f0e82 0x5e200cc0dd0ea2))) (q (q (w 0x8040b286410166 0x62c10a82e30d7a 0x1e9c3a041798c2e 0x1d0c00c80dd005e) (w 0x13c200cc74b0ea2 0x17ec2bd867f0166 0x2fe414b88630566 0x10bc10081bd05a6)) (q (w 0x19d4192832b0e82 0x11341388b05189a 0x1d4c0018617061a 0x29c06e8751068a) (w 0x23a2017c0190e96 0x1cda047c309011e 0x1d040928345070a 0x3740178217011e))))) (q (q (q (q (w 0x27a00cc0190ea2 0x1040728047072a 0x60435e828f04ca 0x225401588c1002a) (w 0x13341f24015846e 0x11ac2bd857d0cfe 0x18c431c874f0bf6 0x19cc0b885dd0652)) (q (w 0x3743a8834511e2 0x1a1c18c82990032 0x3741448b230e9a 0xcc6728862805f) (w 0x6f4050801f1432 0x1d0c14483450e82 0x133c0e083e6803f 0x8c32081b109a2))) (q (q (w 0x57c0b280010052 0xa6444a802b0d7a 0x60c35880050e12 0x841f34001846e) (w 0x23ac0578c790052 0x207405d830f0d7a 0xbc3a14005846e 0x3743a884cb003e)) (q (w 0x10a200fc01907be 0x85c1c24021988e 0xcac21787370042 0x19cc4ba8c4d0e82) (w 0x185c138844d0cea 0x1d441a287530006 0x6400f830d01ba 0x3140d6869a8033)))) (q (q (q (w 0xc0ef8737018e 0x1d4c36080dd0d0e 0x42c02a401f98c2 0x7c011c41b060a) (w 0x1d2c591874d1726 0x354a00fc0190e86 0x17740dc80110c2a 0x19d433981f30a12)) (q (w 0x1a1c1bb83190dea 0x642ca8b230e9a 0xe2c33480dd0512 0x7c3a187410142) (w 0x155454c401f8e96 0x2c5c2858ac7113e 0xa40a9874c8053 0x2c1421785f50e82))) (q (q (w 0xa6083830d0cea 0x643a98003003e 0xaac3ed401f8e96 0x15cc0bf402f8cd2) (w 0x40c01881c68067 0xcc3a7831d0322 0x2841c5802f045e 0xa2418b87a70e82)) (q (w 0x1d2c00c80dd0e86 0xda2018c01f042e 0x19cc080821d021e 0x7c01883090cea) (w 0x74c2a58116803f 0xc659483b5072e 0x1d3454986870515 0xe6c05089b30a6e)))))))) (q (q (q (q (q (q (w 0x1afc35880310e82 0x3740e983971652 0x7c1da87530006 0x6a047c7430032) (w 0x26cc6b5874d08d6 0x1d043a785dd0da6 0xe5c59486730d76 0x3740e987a7041e)) (q (w 0x1d0c1da87530006 0x7c00c808f062e 0x1b8c66381108037 0xe5c5948675070e) (w 0x23e18683b503a6 0x6400f87530006 0x8ec46f40a18036 0x2ce0868386814f))) (q (q (w 0x7c00d80a10dde 0x663a980030032 0x6e5348ae11205 0x19943a784a10691) (w 0x2c8c3a680dd0ea2 0x28609b8018803f 0x3a420d401f803e 0xa6c19d80f68177)) (q (w 0xdf433a842f05a6 0x6dc5498319122a 0x2c8c3a686870142 0x1d2c00f80dd0c2e) (w 0x1d4c00180290e86 0x2fe200fc74b003e 0x1d0414b819f0156 0x7c1528d0702ba)))) (q (q (q (w 0x26aa00fc0190e96 0x89c3a785dd02e2 0x185c095805d122a 0x7c3a9800301ba) (w 0xe4c0d740298032 0x10bc287895305ee 0xc6448a86750bba 0x1d3c32f80a18c2e)) (q (w 0xd42072c0dd0006 0xa4072817b0036 0x185c3a980190ea2 0x84c35e401b81ba) (w 0x14dc4d083410676 0x7c3a9801b1392 0x1840d9401b8032 0xa940ae829d00be))) (q (q (w 0x6c2f981f902e6 0x8200dc0190006 0x19d4626832b085e 0x34d2010c1210ce6) (w 0xc943a0815d052e 0x48424180210be6 0x185c3a8801b061a 0x7c3a9800301ba)) (q (w 0x2ec360401b8032 0x68c44f4029922e 0xe5c0cd82bf00c6 0x5ec42c816e80bf) (w 0xe5c371802900be 0xa61da8b2903a6 0x5cc05380630335 0x74c1cb80290066))))) (q (q (q (q (w 0x6c014c3b51652 0xc3a98019003e 0x230200cc0dd0c2e 0x23d200dc8f1004e) (w 0x15ec159401f841a 0xce4a8822e804f 0x19c202fc6090cfd 0x1a0c51b82fd0646)) (q (w 0x144428640638d02 0x2ee34381de814f 0x37609785e91511 0x25f2072c0130fcd) (w 0x33044b188230442 0x3a630b85fd10ca 0x8c2080c1010451 0x346c2bb85b512de))) (q (q (w 0x4462998b4a821b 0x45e00c80130e91 0xb82096c74b025a 0xe9c117412f8556) (w 0x11403d8bfb142a 0x6f4055812e82a7 0x26c008412f8cce 0x1c5c6c780810912)) (q (w 0x1142088141026a 0x54c09787410932 0x79a040c0190e92 0x2043a1409b9526) (w 0x132c02281130136 0x643a4874d025a 0xc3413e83628103 0x1d040458743066e)))) (q (q (q (w 0x1d3404087371342 0x2c8c09686170032 0xac0878a988103 0x1d4c001850f02de) (w 0xc3433a8b050bd2 0x5fc00c808b0e86 0x17d43a141418ae6 0x5043a089a10136)) (q (w 0x132c3a6802d0c2e 0x11409680190e92 0x2043a880190e92 0x110401940819646) (w 0xe7c457865f07f2 0xd1c2bb838101ea 0x2cf417240338cce 0xc019874f0bbe))) (q (q (w 0x2043ab80ab0ea6 0x199c00c8749068e 0x244c0254033837a 0x197c2c484170ae2) (w 0x177c3a78343074a 0x17f44b182e50bba 0x1d5c3a9800310ca 0x1d4416480190e92)) (q (w 0x1012019c0810066 0xe9432f88ef0a36 0x643a483470aee 0x12c4a5874e8097) (w 0x27a025c0810eae 0x25f46b287a71982 0x1d4c00188650bfa 0x1d0402587510137)))))) (q (q (q (q (q (w 0x1d5c096874d0066 0x17740c940338102 0x15dc1d2865f0b12 0x643a483470066) (w 0x1d241a381628097 0x27e019812d0032 0xc292811107dd 0x202404f87410ea6)) (q (w 0x1d5c025874f0bbe 0x12e09680330102 0xcc0258bc10ea1 0xce09680810eae) (w 0x12e4be8aaf1201 0x45c3a640818bfa 0xcc09b802c813f 0xe9408641178032))) (q (q (w 0x1d3c45780750cbe 0xcc08b87570406 0x4363a680190e92 0x38c12d88710485) (w 0xc0748865047e 0x22bc03a89630ea6 0x80c3a783a5082e 0xcc3a581170eae)) (q (w 0x1d3400c8749013e 0x1d4404d810d0ea2 0x1d2c08b8757021a 0x9c200ccb23013e) (w 0xa240b540338006 0xd5c0e8409b8032 0xfac1448687184a 0xabc29e82b6813f)))) (q (q (q (w 0x5e45c940e3873e 0xa643328577024e 0x15e411b81830e12 0x892086c8430f4e) (w 0x9c43f3411782b2 0x5060f68018825b 0xc096883d106e 0x4b40f087fa825b)) (q (w 0x2222096c019040a 0x113419b8761095e 0x7ec332800304e2 0x73c48541538032) (w 0x11c14c8003024a 0x1bd40e8415d8662 0x7ec1448687013e 0xbd43b1409f8032))) (q (q (w 0x1f7c257815f9112 0x640fd8665013e 0xc94568409f82a6 0x6f41f582d70eee) (w 0x5743f941538032 0xf2c079415382a6 0x26d415741639832 0x58c3f982df0a3e)) (q (w 0x201c0ac83eb0eee 0x4b400c809f02a6 0xb6c6cd8770813f 0x54e3348325066e) (w 0x1cc40a9830b1799 0x1fb20a9c01900fa 0x20020a9c15302ba 0x27c42a8153022e))))) (q (q (q (w 0x1fa204fc12d0032 0x1b9c13d416b82ba 0x19d4013801f0a1e 0xc646948915018a) (w 0xa6442180031726 0x21040fd87e9046e 0x27c41f8019108e 0x5743f3401f825a)) (q (w 0x7c4a58834804f 0x1df411982d6825b 0xfac293807d118e 0x58a0bcc019037a) (w 0x58e00c817902b2 0x185c0b1894b0fd5 0x143c175821a82c7 0x19d408585e3067e))) (q (q (w 0xc645c989150ede 0xa644b180031296 0x4b40b1801907d6 0x252c424410b803e) (w 0x2a5a085c01f0216 0x20fc421812d8006 0x334a00fc01f0216 0xcbc33381bd0e3a)) (w 0x185c41b80270aee 0x1fea013c01f013e 0x13c027069e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1248986027790974776476183407749873721823002644),(1,67),(2,273894909172342392285346397570183148146863319273537557),(3,123155570753623),(4,10268876934),(6,1040457422702567571),(7,1108003719323263016),(8,14631420108),(9,15101255881),(10,152464114720545784971545264895264567918612),(11,1085495068914720932),(12,1245237),(13,88255274450928889432997928),(14,8892362092100639424552),(15,8412174717555877257256),(16,2271892349728134050541301219688492),(17,32439284441109),(18,1459208065542299657),(19,68009973019206383087034408),(20,277330609134566101738886438953),(21,3959857172),(22,132501352513608),(23,968380035039068307),(24,32040334640920161482629164),(25,56079455543349),(26,1044931881714384936),(27,12953264180),(28,262474421710517902988297093150),(29,62129319895071),(30,15369576601),(32,47832446869511),(33,1260140484443054313106445662707626055859249170),(34,132506789158952),(35,34088551882759),(36,69521425950593788385951903),(37,7932608918933052252201),(38,8892344059559316684945),(39,855784545253007506),(41,131948912115776),(42,32989308706842),(43,936859236566360199),(44,35738087759892),(46,277330609060684544903332929577),(47,6912983087),(49,34156065550742352510271532),(50,62127776047145),(52,8523364123394603802664),(53,6510100545),(54,84121834545192),(55,1013430326641549465),(56,110510113611816),(58,123709689569481),(59,84122438541352),(61,110510717607976),(62,123705326968872),(63,596756620619713267872695754793),(64,968336049204289577),(65,110511187370024),(66,1098999269183553684),(67,495228912380657396922425835560),(68,7379346223155702169641),(69,1013416031312281672),(71,262474421378417962866369273900),(72,1941569),(73,125908443381812),(74,100609676443681),(75,9076843019995104477224),(76,118211392823431),(77,8892344059558577479720),(78,1031424929914322984),(79,68006209883415346338504744),(80,4949504700213858278666323846668332),(81,84023517550923424750297094),(82,15053020597939398524959),(83,15053020599040051101762),(85,12819292312),(86,86871619854391),(87,647239),(88,279806489213136862288684687401),(89,32040334640920161482612769),(93,1085491219684401311),(94,127008962437172),(95,1491011),(96,279807395686176675921849172014),(100,77379554490030681598992417),(102,1031442525657808948),(103,135252212383796),(104,125908511039621),(105,10268876852),(106,10000310324),(107,1031430429822206004),(109,3911169147076663017527),(110,6913040461),(111,14647012062339440762884),(113,8855477612803689996328),(114,1013420429291470902),(115,477434891244937247),(116,508965038921785375),(117,477437640024006711),(122,1040457421293019176),(123,279256166205636639),(124,414381199336292383),(125,633899658055117582038206939176),(126,8892235973168259457064),(127,463909248687333417),(128,33853612640333668167303188),(129,1044931881580167208),(130,8191322699276136931369),(131,6912745519),(134,328070587815389429581881968910367310913576),(136,7584014415),(138,32439150059551),(139,1085491219684401305),(140,69521167628613413709619240),(141,6510272578),(142,900806794476707893),(143,1035946125218472070),(144,33853834118356693554806844),(145,70126183859674299409661992),(146,4362510367),(147,9076883578784056729640),(148,508949093990015009),(149,391853303446970375),(150,7584170085),(151,1040432129438277672),(152,968380033025499176),(153,7583834167),(155,6778429481),(156,105563720261665),(157,1013432526134952140),(158,127008492937426),(159,7896075758891352981590),(160,1085494516070653992),(161,153825243883958730333829758527539043967006),(163,1085491218207727668),(168,1013430876330254481),(169,569520428081187615485135855656),(170,819739251532431414),(174,47283362521141),(175,74357239909522245033656375),(176,153825244147664717502069400768077677871108),(178,218259904036963),(179,463926290647785513),(180,103366375186484),(181,8264961052936390582325),(182,1004420928095117408),(183,262474421895003363621527306284),(185,29140078370824),(186,135800693096500),(187,1085494519158644788),(194,10773348927599370608644),(195,9445746398264686805151),(196,4564086920332895758612042070876214),(197,1085494519158644776),(198,90718635196456),(199,125905154768936),(202,3800358077694784905233),(203,1819512527936528433),(204,743166509840703529),(206,574473093125196682601888653352),(210,247725470047789063),(212,292768064330965033),(213,56631627276335),(216,88859811125191751070040070),(218,100617059360808),(219,1153054010859249824),(221,100616522227752),(222,127005875298344),(223,127004801294376),(225,8191322699275465728031),(226,819750800901324841),(228,74357424376948135702872105),(229,950360136957984820),(230,152464945488062958491288792099093595144236),(233,6912925775),(235,64987511306076126002053174),(238,9445818456959444590745),(239,9445818456958974828703),(240,123708011388968),(241,77378373745325516384477342),(242,5192893615457531168700195813924905),(244,968380035038912647),(245,118209781833831),(247,792724804889280552),(248,1044931881714614312),(250,9003042494412235284497),(251,1098968479300739124),(255,4169356013962006962185),(257,62129185398825),(258,123159664861280),(259,4132548110150963568702),(260,87971199098920),(261,7382458423),(263,6778429485),(264,980482364948139551456963952706),(265,8052369180830694199088212418568223),(266,12483674284),(268,120958561230900),(271,2271892349727285432753317824790558),(273,753709),(275,32038969437732522105798662),(277,8892344063958034096168),(278,105007723020320),(279,9798992004),(280,604184865318429929678664278057),(282,8892299031260832145448),(283,3691421743),(284,463909248888594464),(286,33854018585804027250221100),(291,1153045206041075745),(292,8560329707621518287023),(293,15034138720),(295,1080990919531618505),(296,1085491219013312672),(297,508962287793905705),(298,8412683672143465807902),(299,74357461333504272507281448),(303,684608722857107518),(304,8117513260517559533700),(305,35737148137504),(307,32038821863774984626946052),(309,7084234333573859409961),(311,896272954856759337),(313,134154511900725),(314,277330607695589446404865884176),(316,132503634845736),(319,40546322224218208094904409506884681768),(320,8560325195776761331845),(322,824220861128695881),(323,106114751537192),(324,132504104607784),(328,508960090515800137),(329,74357940935341591244529716),(330,100059853537332),(336,1107991623487570092),(337,12282388532),(338,30240126902313),(339,12013690932),(342,125351036977204),(343,1080990919061856388),(344,125908174692405),(347,1031448024693031127),(348,827469),(349,123705729687604),(350,103365100077108),(351,277328795266180803131297194037),(352,115460667506740),(353,1098976176620339252),(354,846774597487591476),(355,135252682399796),(361,33853944789819433645621292),(363,12752183462),(364,900782053719973919),(366,10738671750),(367,6308683807),(371,33539064520726),(372,4169428084202307862559),(374,8560194564996805632040),(375,1031448024357462199),(376,277332120254960645426268094510),(377,8707908163813708087502),(380,990847447385677865),(383,2150150837085366486082543937691666),(392,4362584109),(394,118211258556468),(398,132506789388328),(399,106115557072948),(400,436884901674164241),(404,1062976521021718568),(407,128108608659496),(409,554662123007970878358246834216),(417,128108474212392),(418,132506789404712),(419,128108608430120),(420,9076829532289255456920),(422,106113543643272),(423,1013427576855248949),(425,3154452488),(426,968380035039117471),(429,8560320698773867495464),(430,8080642276071874658451),(431,1182079708142081881879882398859143031306919942),(432,34156176213198993596301358),(434,14942340134596451516481),(437,864775247806136384),(438,8412580023928409727017),(440,869291495843938396),(441,58034601211620937035071528),(442,144296340750057509429225841845938937724932),(444,55529364168745),(445,131954348261448),(447,1085480223628271656),(448,1071983720276615208),(449,14899929271),(452,120960708714548),(453,104465886666792),(454,1013416029299187752),(455,55529699713065),(456,72846377589229610902921256),(458,55530505183240),(459,5167980614),(460,18112881593412004965148078415009923116),(461,88859848194340627136561192),(462,1031446924644360351),(463,127008962027560),(464,1031442522436575284),(465,7181353025),(468,604184865318429932429323214981),(471,508960089106145321),(473,5903647207110897631262),(475,574473094121325366181831811112),(477,123709689569425),(478,463901001746030623),(479,463926292795170823),(480,6510272544),(481,72846340889406145347780648),(482,98410653196308),(488,135252212351028),(491,123705729687592),(492,1783483730649063470),(493,1108003719659225247),(496,2007092),(497,127008492937348),(501,1040455223410417817),(502,106115691372716),(504,16443547700),(506,72544072541028086879649945),(507,8892344059559316553780),(509,62266800977612557794877584),(510,9003002010399939960980),(511,56628540227631),(513,990876039654703156),(515,770095),(517,120960373170228),(518,72544109497566629081940020),(519,968384434159108228),(522,7584096335),(523,13153820725),(525,6174498869),(527,12885778485),(533,4949479940506231163900095326912660),(540,123708817088660),(550,459403450238091317),(554,62128246087753),(556,123160269267102),(558,8302025738899525206175),(567,391843407506776071),(569,62127574949896),(570,55530505183249),(574,127008023134343),(575,53881908666387),(576,8523364142087241146481),(592,1085494519158989007),(598,53332488609865),(602,135254830178519),(619,1098981675453677620),(622,463918594737496105),(624,14899929286),(631,8892371093253386739845),(636,62126769553449),(639,9076807008792956420254),(649,14905446628855638204448),(659,118209782268051),(669,2150173131189928875084353894891550),(677,4095641102958794825772),(683,5302198280),(685,1810540),(698,12617670708),(705,454917440850173957),(713,2150098843603716500108249126813702),(722,10000318516),(723,4362412049),(725,117660629778493),(739,896314743211597958),(742,1062975421309026468),(745,7181492262),(748,6778527789),(749,125908846583941),(762,4362526773),(773,13503521126143398363182),(776,120956547833989),(814,127558717841460),(816,115461875507252),(817,118210654576692),(834,33854018585804027250196524),(843,1810485),(845,1823994134176776196),(850,3252503),(854,3252517),(855,16616688747296235092697038377055305734),(858,118211393167519),(860,1769972931565568044),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(870,124807187562548),(872,14905446623357811671084),(880,110513871855761),(881,14942340130748496445506),(882,14610298737421724516418),(884,1787978535861379090),(889,4169459614897324703799),(899,8892344075503443386521),(902,968380035038961716),(916,83572682702980),(924,73753330478608783041503428),(946,72846562295392469364818062),(954,73752887617111383117824052),(956,118210989957172),(960,1153045214430617760),(962,35737685008401),(964,252569994480491213132006965298),(969,262474118076966323544475885574),(971,73751411710938005415968820),(973,135802303840308),(974,55529028624425),(975,9445818460808271995045),(978,68010305569533958764396599),(979,3691421741),(981,279806488733480985624857493550),(993,17614360255194815450176550299268137004),(995,127006345191476),(1006,13154541620),(1009,8892371098750474723463),(1033,125906027847732),(1035,123709756219444),(1038,6308716599),(1042,116009483796532),(1047,122105677222671446914318380),(1065,14610330271413866733609),(1070,463922444504809545),(1072,6510010399),(1074,7584145470),(1077,47832447229983),(1081,123705729687688),(1085,869283249036984350),(1086,689125516221349918),(1090,127008023134409),(1092,1108009217821393055),(1094,122060220735623),(1095,6308765751),(1101,9445818456959310438560),(1103,262470492037476332793191841836),(1104,1153045214363123871),(1110,1044947826982305928),(1111,125909182669001),(1113,7895931627206777421888),(1116,123709488152735),(1123,118209782366374),(1126,4362526752),(1129,87971199090697),(1131,1810492),(1133,35737819299878),(1138,108307264643142),(1140,35738154885168),(1144,32989040255012),(1146,34088551882790),(1148,15503966423),(1149,753729),(1151,6778798125),(1156,1080989267109191734),(1162,884789),(1164,77380144857964065150337196),(1170,53881573171255),(1171,7181353014),(1179,508942496181952553),(1182,1080950779504222263),(1188,262463237818372264576912883718),(1189,7584129077),(1193,9003096605238333579460),(1195,10738671637),(1197,6510313503),(1199,794655),(1204,53332488495135),(1205,8302025743298779676831),(1210,5839003679),(1211,35738154696735),(1212,113260906135695),(1214,7584145502),(1216,105565935476894),(1217,1040455223410835663),(1219,135254360244371),(1220,118210789040275),(1221,34156176199688194714189870),(1224,123705729687700),(1232,5838921759),(1237,1085497268072390820),(1239,7584129084),(1241,824215363167903817),(1242,10738671749),(1252,5838979103),(1254,9076843046387410083975),(1276,47832917008403),(1281,8892371098750475092104),(1282,73752887693690172526362772),(1287,74357461319984126634999870),(1300,4362526751),(1308,495452590638030889),(1324,6308716575),(1325,7584178256),(1327,15301746755),(1328,876604),(1330,753723),(1332,401455),(1335,3959873574),(1336,127008492937417),(1339,7181475876),(1342,876636),(1350,876638),(1353,106113677393950),(1355,62129521336386),(1356,4362559520),(1361,15503909065),(1366,1548380),(1368,7181475908),(1369,1099001469012164756),(1377,981902380337037398),(1380,463926292258414633),(1382,9003038044147445563524),(1387,794689),(1388,14942340134597927993410),(1390,8228216242957416915008),(1398,7583948848),(1399,35737685065759),(1406,884781),(1410,7248289845),(1418,1810621),(1424,62129185497141),(1425,794677),(1428,56630956449865),(1432,87421443252359),(1447,10810269458237556883522),(1448,134155184300228),(1456,47832447107091),(1458,262470492037476332793527459884),(1473,6510092343),(1477,51682885427219),(1478,1013431976714305617),(1481,3691421716),(1484,1810497),(1485,62127574949958),(1491,135254360342735),(1492,56631627382820),(1494,905310946544746641),(1497,134154513129620),(1498,135254628819103),(1499,125909182554260),(1502,12684501093),(1507,114905475432540),(1509,35737819324436),(1514,110511657263239),(1518,2150170650171030010138756093460486),(1519,13490135173),(1522,131957301805245),(1524,999887088878043199),(1525,127008023060627),(1526,14647102120587555913734),(1528,1049465172316979241),(1530,53330676531260),(1534,7584129089),(1536,1008928926910234782),(1539,13221699717),(1540,118209782030471),(1545,4362584095),(1548,968374535937269895),(1549,1013416029299310728),(1560,6510157841),(1568,1040455223679312073),(1571,262472003526792244406432153644),(1573,77379738971042148947386528),(1574,4362567727),(1591,47834259382345),(1603,963883583378350217),(1604,9999671349),(1605,87971198328885),(1606,59927746158624),(1614,463904850171043881),(1615,10738671763),(1616,463901001410486280),(1617,2150158273491163044391432973639684),(1621,508942496182009897),(1631,689132111210725436),(1638,135255031505111),(1639,10884056434532395089986),(1641,74357793388417197140197542),(1655,436889300593090577),(1656,1085494517682479270),(1667,29140413947945),(1668,328789163828887559),(1688,125908712800453),(1691,6107619350),(1692,30240126918697),(1694,1008890439170834528),(1700,74357424376962982666821766),(1702,887268506998317097),(1704,3800484190580187258921),(1712,454889953395261445),(1719,62129319714871),(1724,35738154827823),(1731,74357424422001727719497865),(1739,262472003526792244406902038574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x27c30b80e3003d 0x78400c409f804e 0x27c0a9880101c7 0x95c0b54027804e) (w 0x6410288410cca 0x211a04fc027003e 0x199412b87e9021a 0x9c00f82051082)) (q (w 0x342a6410b8032 0x1204157822f174e 0x19941cf84af0262 0x27c3fe810b0c2e) (w 0x7c01382051082 0x25d43b0401f8032 0x440a0806f004f 0x1264501837f0792))) (q (q (w 0x8204fc0190106 0x5043f587e5041e 0x107c001830d013e 0xd6400f8019000e) (w 0xf5c4ba87768043 0x6400f80070042 0x5040f087de8043 0x201a04fc019000e)) (q (w 0x64003809f03c2 0x62010c01f0042 0x8ac00487631322 0x77204fc0190fc6) (w 0x5643438251030e 0x10426981b08217 0x146238395072e 0xa6435c86b10e12)))) (q (q (q (w 0xc3d38015046e 0x200c3fc80150046 0x7c3d380030ffe 0x38c4d0809f0042) (w 0x6400383450066 0x52002c01f0042 0xcc02987a712ae 0x215c4d08777029a)) (q (w 0x7c0038003000a 0x1dba002c0210032 0x11342ef833707ae 0x1c001830d0ce6) (w 0x1d8a00ac019003e 0x8600c81e107ae 0x20c33381bd012d 0x6fc1db4023868e))) (q (q (w 0x1f7c1c68c1b0012 0x47404183470046 0x6400380210226 0x178c2878b4e8047) (w 0x245433a801b0222 0x1e9c4a5884b0632 0x54011801f0006 0x1faa002c005003e)) (q (w 0x30c04240159642 0x254c080845d0756 0x1d842ee842f029a 0xc9419a8337160a) (w 0xc3433a844d0a12 0x6432f85790006 0xc2c357401b8c2e 0xa64198804713f2))))) (q (q (q (q (w 0x1c00181410036 0x1400c801f0af2 0x321c12480348037 0xe0407a8cd308c2) (w 0x15dc1978667037a 0x22843c082f28047 0x47428485dd029a 0x1fcc18686750ce6)) (q (w 0xd643458019007a 0x132c00d80230066 0x1401e8577065e 0x6e00c801f000e) (w 0x3b403b84b304e5 0x1e9c0a680010186 0x200c3fc89a10ec6 0x62c0a0809b0fbe))) (q (q (w 0xf42bc80030c2e 0x7c00380050cbe 0x1fca019c01b0032 0x64003802105b2) (w 0x1e9c4ab8000806b 0x14c403885702b2 0x6400f80070006 0x44c0a683b28003)) (q (w 0x8c01a8001023a 0x15e4265801b0066 0x7c0038005007a 0x82407740018032) (w 0x25d43b840058032 0x7c000800707ae 0x564002401b8032 0x400d88010047)))) (q (q (q (w 0x600c801f000e 0xf6a00dc5951646 0x1ac00040338d6a 0x1e9c01840358006) (w 0xc40187df0ff2 0x10600085f50063 0x19cc04780b31919 0xc3402087ef0fca)) (q (w 0xc59180010062 0x2c8c01182048063 0xc600c80310083 0x17d43b1814d1915) (w 0x2c8c10289a10032 0x1bc0c440538032 0x14244ba8761029a 0x1fcc33a837f0932))) (q (q (w 0x14c3ef8015061a 0xc401e8b23040a 0xec01040158032 0x4102822b06f6) (w 0xf7c00a83591646 0x200200ac0190062 0x1fe2018c01b006a 0xd600189b300d6)) (q (w 0x143c0e98ccf0735 0xed429b83970cea 0xc40187f90042 0x23a01dc3190592) (w 0x1dcc3b4871904d2 0xc01d897506d2 0xc6409a83d700fa 0xd41028019000a)))))) (q (q (q (q (q (w 0xc600c80150062 0xd600281350781 0x32c1b9819d05d9 0x201c022828101e2) (w 0xb24010853712fa 0x8140008083007a 0x64018801b006a 0x143c3e14015802a)) (q (w 0x974134832b0bd2 0xda41b186730cea 0x1dcc38c876f0006 0xf5c18c801512ea) (w 0xd4000820500fa 0xc401e8005026a 0x2c8c10240018032 0x640208000802b))) (q (q (w 0x1dac09a89768003 0x2b5c41983d7000a 0x8600c8001061a 0x8459188b30009) (w 0x4fa000c0190002 0xc4436140059646 0xcdc4bb80a5022a 0x9ca010c30d0006)) (q (w 0x1ff4257815f0c86 0x23945a840318fbe 0x25ac1d8864308d6 0x12bc45c814d1112) (w 0xcdc0108682806b 0x1f9401a87610043 0x19d40728509085e 0x41c1868b050fd2)))) (q (q (q (w 0xe8c00f80190bea 0x2c8c01880010996 0x10bc01040318002 0x86582830d0cea) (w 0x19045ee86e907b1 0x14c42e8859701b2 0x23d416880470a72 0xc19f82df0d02)) (q (w 0x414c83ff0996 0x6443d8c8a806b 0x4265801f006a 0xc201ac0311646) (w 0xd459187e90046 0x19a400740238032 0x3e00080230032 0xd8c19283c505b5))) (q (q (w 0x25c4c083908063 0x2c0dd838b03de 0x2e00080230cd2 0x9e201ac1250ff9) (w 0x6ec00588c70552 0x6c08f80230002 0x1da005c0230002 0x8c334801b1b0e)) (q (w 0x2a01dc0010032 0x2c8c01a803b0226 0x7ac403400b801e 0x7c011800b024a) (w 0x2e59180010996 0x3c409a80c30061 0x64011866901e6 0x12dc6a440318002))))) (q (q (q (q (w 0xc2c0188c0900ee 0x19a400d87fd0eda 0x2c8c00080190046 0xc2020c00b001e) (w 0x10401d887d0616 0x2c0078b230032 0xb6c1b7879e8017 0x13fc0da85c70542)) (q (w 0x11411a83c30206 0x3cc1a686690512 0x3e07e808301e2 0x641ac82c90665) (w 0x46400580230002 0x7c0f58847001e 0x8c00d84cb1646 0x600580010032))) (q (q (w 0x600080e30015 0x132c3f4815d0ff9 0xd43b6400b9646 0xe3c12a400f9646) (w 0xe0c0b68bb30cbe 0x6e0898001095e 0x7e00082591af1 0x2c8c3fe801b0015)) (q (w 0xfc69e400f801e 0x30c185801f1292 0xc59187fd001e 0xb2449380010032) (w 0x1d82005c4cb0016 0x7c1d185f50042 0x3334177400f8616 0x19d428482f904aa)))) (q (q (q (w 0xc2c0078669024a 0x132c000800b0aa2 0x6e3c28000801f 0x21cc07780510011) (w 0x2c007814d1172 0xc0c07b400f8032 0xb4411380d90b26 0xc14c833f034a)) (q (w 0xbbc1b6401f8002 0x333400780010632 0x722010c00b0cd2 0x6403c822f17d6) (w 0x1f7a011c6690002 0x200c3b1801f0042 0x2e45f44031801e 0x2004028822f193a))) (q (q (w 0xfac43980ef136a 0x22e4000800f0fbe 0xc42a18019029a 0x1db2005c0210016) (w 0x442087e9077a 0x2010cb23001f 0x7a018c5fd0096 0x2a8c010401f90a2)) (q (w 0x1a1c34b889a8043 0x64005802102b2 0x7e00f8770806b 0x2c01a837b0062) (w 0x3a43f6403b87be 0xdec01d87ef0ec2 0xee00583df006a 0x1c1c3f184ef0f49))))))) (q (q (q (q (q (q (w 0x1d400c8beb0016 0x195c50740419882 0x67c53888850a3e 0x11e1e6866511ea) (w 0x11c19f82530edd 0xdec12783f50726 0x6400083df0082 0xec62080750016)) (q (w 0x24246a640418042 0xd412783f50fd6 0x1d400080190082 0x86010803b1882) (w 0x7a45ef802303ad 0x6400582c9095e 0xfcc1a640218042 0x151c1d484e10462))) (q (q (w 0xcc00886430c9e 0x52c000807f0b7e 0x6401086b50016 0x21040b3883e8047) (w 0x40118b230fd2 0xc459188408047 0xd61ef800b06f6 0x8c01a8b230fd1)) (q (w 0xfea011c0131546 0x52c35a80230dc2 0x8600580190042 0x645918117001d) (w 0xb4c2ad400f8016 0x34c4211865f097e 0x15242a3816d107e 0xc9419c80490a86)))) (q (q (q (w 0xa940108c9d02ce 0x640a580011a72 0x8e59184af0016 0x2c8c01180bb1081) (w 0x3e00786170016 0x464e80311279 0x8a00fc00f003e 0xac442440238062)) (q (w 0x215400084af0406 0x3e007801f0046 0x6459181170fd1 0x1d8407487f30016) (w 0x7e00787ed0fde 0x1a1c19288650fe5 0x22e42a18c4b0092 0x1fb40108b230fd2))) (q (q (w 0x6400f814b001e 0x80c3bb400f8016 0xadc008876f04a2 0xb7c43d876d199a) (w 0x45d388f90a3e 0x6400786650016 0x20fa00fcb23095e 0x445d9865f0f3a)) (q (w 0x7c5da8889174e 0x12bc23e80091646 0x3c33280010032 0x6408b800a803f) (w 0x2edc09d82ae8047 0x260c3f5800901a2 0x4257820308fa 0x8c3f98019001e))))) (q (q (q (q (w 0x7c59187e9003e 0x98430880f0801f 0x2e9c22c8c010012 0x19a4257838303d2) (w 0xd54155804e8013 0x6200fc14b0696 0x3c010800b0012 0x4404680a88013)) (q (w 0x149c1e9828312f2 0xeec4c481c9005e 0x3cc60c8089045e 0x240ac8ccd136a) (w 0x19a400580210002 0x3c00f8019001e 0x1fea004c00b0032 0xbfa005c0090bea))) (q (q (w 0xcb419388f1018a 0x40d4830d1796 0x21ac4c88762801f 0x2c0078c890032) (w 0x245918205083e 0x2cc416e400b8032 0x1c8c0ab81250ec2 0x81400587df0036)) (q (w 0x2e00480191646 0x3e3b4803d0edd 0x64591834f0409 0x174007401f8012) (w 0x64001837b0216 0xdd2007c3590002 0x234c28785170aae 0x30c06280c70cea)))) (q (q (q (w 0x640018b930632 0xd64001800f00ba 0x24591820502b2 0x7c000886b0032) (w 0x1dcc0858856801f 0x245918205001e 0x3e00f886b0032 0x89c06280c702c1)) (q (w 0xa6423780031726 0x8600082030002 0x296c284851f1719 0x3c0108a7d151a) (w 0x24591820502b2 0x3e005801f0032 0x5600480150031 0x182c683863f18dd))) (q (q (w 0xa4109870b0d7a 0xcec33f84070006 0x55200fc0010d06 0x147c3b0801f026e) (w 0x5434381dd0216 0x1fbc00580010032 0x3c3f980090fce 0x2408e87e68043)) (q (w 0xeac0a880848047 0x106c20b80c30a12 0x44c0a1865f0056 0x197c0fa87230046) (w 0x80c3f58155007a 0x1fbc3f38021002a 0xc0058359001e 0x2e00080090032)))))) (q (q (q (q (q (w 0x20d2007c0610aad 0x2edc5614021871e 0x4040a8806f0186 0x313428485170ed6) (w 0x15e418c8675024a 0x81400d872d093e 0x2441e801915ae 0x6e00480010042)) (q (w 0x14ec3718059105d 0x178c2f2810f0a1e 0xda4577867515da 0x2441c80030ce6) (w 0x6c000826d0632 0x143fd401b95ae 0x6c00c80090016 0x2f5403c822e800b))) (q (q (w 0xb4a004cc9f01e6 0x40408782631532 0x245433a8c4d0a2e 0xdac00dc3190002) (w 0xc6400a83790116 0x8600580190002 0x3134576832b06c1 0xc6400189150cea)) (q (w 0x8e000826d126e 0xd2c027402b8042 0x5640048c9f023a 0xc641bc802b06d6) (w 0x4002800b0042 0x6a004c019002a 0x6e000831906f2 0x2c1648537003d)))) (q (q (q (w 0x85c1f6401f800a 0x1dc434381e50142 0x2400580030ec6 0xc6400c801506f2) (w 0x26aa010c65f0002 0x42c40080a10332 0x14242ed801f0042 0x245401486750bba)) (q (w 0x541bc80090006 0x418c8a610032 0x8632f801b000a 0x1ffc085801f0edd) (w 0x541bc80090042 0x418c8a610032 0xafc10f40218036 0xd4c2ab850f0a2e))) (q (q (w 0xa433a801f02e6 0x201c0ac80f300b6 0xde453080210036 0x2c16480030632) (w 0x2400c80150002 0x660118015800a 0x5940fe847f0085 0x44c28786e50286)) (q (w 0x19d408880b10bc6 0xb240018915023a 0x5400483df0016 0x418c8a6106f2) (w 0x2e9a000c019000a 0x12bc069818f02ea 0x261c11740058002 0x26332847d07a6))))) (q (q (q (q (w 0x34c410a80010525 0x5dc2508127003a 0x41f886650aee 0x16d439c840c8017) (w 0x42bb83f1074a 0x15d44e6822e802b 0xd6c21e8be504fe 0x15dc1978329073e)) (q (w 0x40c783f10cca 0xf3c03884008033 0x41d280cd0686 0x12bc1ce84e28037) (w 0x4427b84b4803b 0x34c002838902ea 0x7e0008092800b 0x16000818f0009))) (q (q (w 0x1d44010cc130071 0xc7400b80050ea6 0x400f818f0016 0x418a8004802f) (w 0x5c0998756800b 0x2fc3a183311706 0x5e00f80050592 0x1e6c366801d0b99)) (q (w 0x19d439b85dd05f6 0x428a895b0ce2 0x40c0ad80868047 0x6dc32e81f10246) (w 0x2c18e82890d0e 0x4002801b031e 0x2a4c2a180488017 0x219417483250e6e)))) (q (q (q (w 0x2c3ab80190ea2 0x1400b80230e9a 0xb2405f801f0036 0x3c2002c001031e) (w 0x19841d6822f00da 0xfc4069882503ee 0xca2005c001031e 0x152c00bc7510122)) (q (w 0x15e401686810622 0x660008331031e 0x643ab8865002d 0x63c00587430662) (w 0x2b200bc001000a 0x660008037028e 0x9fc3cd89cd0f2d 0xca41ad843d17ca))) (q (q (w 0x17f43a88577065e 0x92c00c87570de6 0x5c01b87530236 0xfc40c780050996) (w 0x1600082c9017e 0x200400bc32504dd 0x5241f1804909c2 0x33bc3b1872515ba)) (q (w 0xc541d0839310c2 0x2e0c1b587fb0cc6 0x401e80050af2 0x340048d308037) (w 0x198c257847d045e 0xe22004c0010742 0x235a006c0011732 0x122c0ab85670b56)))))))) (q (q (q (q (q (q (q (w 0x21940ca883d0e5a 0x8e19886830a3e 0x4401185ab01b5 0x20cc4138817176e) (w 0xb2405f800d1072 0x6c01e80d3000a 0x5c024400d8002 0x70c3b184e1029a)) (q (w 0x2440b82b71002 0x6c00687fb0ffa 0x26000803d000a 0x3616480bf0235) (w 0x75414b81710589 0x8f434281a111b6 0x48418882fb0602 0x2fc34085d109ba))) (q (q (w 0x5e00083310592 0x205c00884450c2e 0x6e00080d3176e 0x324180898b0c45) (w 0x1814136836711d2 0x1a0400b851f0a5a 0x2fc00d868b0d06 0x205c00884450592)) (q (w 0x3400380d3176e 0x1d8a00bc0010662 0x5c00089a10576 0x14004800d000e) (w 0x147c0828206800f 0xb2405f86170d06 0x263a583310ea6 0xcc400484f90ead)))) (q (q (q (w 0x185c26e82068013 0xcc43a982c9017e 0x4a43a4400d8012 0x5465583671b2e) (w 0x1a0c34087510c0a 0x343ab826d1ade 0x1d4c3a183310012 0x1416480bf000e)) (q (w 0x2d45f686bc800f 0xb5416786090772 0x260d3868101fe 0x75435680610309) (w 0xcf413a86bd1942 0x3600081a70012 0x1d44332801d12a5 0x88c53285dd001a))) (q (q (w 0x1cdc28a8c310ce2 0xd641f8874d10c2 0xb430b874b0ea6 0x3600080370af2) (w 0x147c0e1813d0ea1 0x1a1c0ef873705be 0xdc3a584af001a 0x1454532400d8002)) (q (w 0x1d4c16480bf00c6 0x19c40608290802f 0x5c19c86c3014e 0x11dc1d7841500ca) (w 0x1d243a982c9017e 0x1d344c18348802f 0x1d441278665002e 0x12bc00687570102))))) (q (q (q (q (w 0x3600080370e96 0x2fc08d80190e99 0x400680370592 0x2fc2fe86f2802f) (w 0x133c3c440198592 0x2fc3d5829f05a2 0x7fa00dc52d0592 0x11cc33984d305ce)) (q (w 0x1a0c00d85e31736 0x1bcc30284550032 0x214a00dc2c9017e 0xb2c0ed864102ca) (w 0x1eac2548d37059a 0x6c19c81ff08e6 0x1d2422a86f30c0a 0x1d5c00c8751002a))) (q (q (w 0xdc3a9800d002e 0x2fc2bc8005000e 0x1b42002c0010592 0x1e16a82d10342) (w 0x36254850f01f1 0x2ac16b81bb0b49 0x2c0008741013a 0xa545cc840a8017)) (q (w 0x5625780010e82 0x34c1e84017803e 0x33c00cc0010cd2 0x400f80170cd2) (w 0x1ac1254017800a 0x1414a84cb0006 0x100a00dc001002e 0x4033807311ae)))) (q (q (q (w 0x169c391815701da 0xa54069801b0626 0x4002800b0e82 0x5a458a82188037) (w 0x15c06b401d8002 0x7e13588130e52 0x132c001811b0495 0x7a014c0170047)) (q (w 0x22bc3ab87dd00ea 0x743a4802d074a 0x4151800b0af2 0xe5c54c889e803f) (w 0xed411c81d31652 0x1d4c001809504c6 0x14dc549402b8002 0x1d5c31d83f710ba))) (q (q (w 0x35c0cf82850b3a 0xed42a8802b0e86 0x7400080bd0ea2 0x2c00d8029003e) (w 0x144a002c017000a 0x2e413814506ca 0x43a580370ff5 0x1d942af8636802f)) (q (w 0x33c40e2824d048a 0x183424587e30792 0x7e00082c28037 0xc7a014c001058d) (w 0x415e402b8002 0xbe00080d4805b 0xf82018c001054d 0x415140358002)))))) (q (q (q (q (q (w 0xf600084d68077 0x1dd2020c0010cc5 0x43bc40438002 0x1260008388808f) (w 0x15d2025c0010f8d 0x42d2404f8002 0x14e00081ca80a3 0x1c3202bc001102d)) (q (w 0x406940598002 0x176000814680b7 0x63201bc001006d 0x404a40618002) (w 0x196000821880c7 0xb02033c00102d1 0x407d406b8002 0x1be00082ac80db))) (q (q (w 0xc52038c0010529 0x37c13340018002 0xa4189822c80e7 0x1cda03ac66900c6) (w 0x1de3a1875301ce 0x1e6024850912d1 0x4e403c88cd0ec1 0x1e44ad876280f3)) (q (w 0x2fc03b80490a12 0x20e4073876a8093 0x12605f80490ff6 0x1fa43fe8a290ed9) (w 0x223411740498092 0x65c1b34077808e 0xcc40a2836517ea 0xcc329804280f3)))) (q (q (q (w 0x1040008c07159a 0x14257803500b6 0xce5c187410003 0x1cb4005805b1759) (w 0x20c078400b8642 0x1e4413404180b6 0x20e400588390082 0x2fc01987e70e96)) (q (w 0x1fec00087428017 0x1d32005c0490016 0x12400588330002 0xbc030801e8017) (w 0x643a6401f806a 0xbe0058ad71066 0xbc3fd80190e85 0x2ef4033400b8016))) (q (q (w 0x6600288350e96 0xb2017c0450ead 0x13c028822f00c2 0x25f401788ac805b) (w 0x147c2a387510022 0x103c03b847d0132 0x12bc027802d00f6 0xc41ae402f808e)) (q (w 0xd4028822f1566 0x2ab40174031895e 0x14840b7402f8a2a 0x19c41b887510bd2) (w 0xb40a7828700d2 0xbec18d83070e2e 0xbc3a486751862 0x1d4c28a895b0e6e))))) (q (q (q (q (w 0xdc1ac800300de 0x1d32016c00b000a 0xb6005802d006e 0x2b242b9805f06bd) (w 0x223423e851f0ea2 0xf7c0238031007e 0x18ca017c4af0ea6 0x242fd867d178e)) (q (w 0x1d4c3a88bf11472 0x1d2433885eb0bba 0xcf43424009800a 0x28a018c6830cfe) (w 0x68453482cf1a12 0x2b6444f8b65000e 0x84435280310a42 0x1c5c14680090b2a))) (q (q (w 0xbc3a48c31095a 0x29943ab85eb0bd2 0x1cdc28a8a970ce2 0xdc3a9800310c2) (w 0x14005835900de 0x1644af8736800f 0xdc1ac800700e2 0xdc3a6802d0016)) (q (w 0x2c1ac80170016 0x2601b8756800f 0x1a005c803152d 0x28a401c40078046) (w 0xcc442588150aa2 0x8e002806f000e 0x4c02d80570855 0xb60028035095e)))) (q (q (q (w 0x1bc1988023040d 0x8e002884b102a 0x8c3f5807500dd 0x1dba011c005106a) (w 0x1c03789751322 0xbe002874f00b6 0x174401040238046 0xc00385510d02)) (q (w 0xb43b840218662 0x20e409040018002 0x97a000c0070002 0xc4c00083310042) (w 0xcc400180211452 0x5600a87e68003 0x1d43a58b9900c9 0x2e9a000c001002a))) (q (q (w 0x15c0358a050ca6 0x4c01a84af00b6 0x400b8005000e 0xb4405b86e88027) (w 0x5bc372829f124a 0x14e42b980dd11fe 0x8619f86830a62 0x1d42015c02b03c5)) (q (w 0x17ec48c83450042 0xcfc3a980030d02 0xa2402e802b0e6e 0x1400386870592) (w 0x29a46b080728057 0xbc437281f90342 0x14c4010833f0046 0xcfc16f86810a72))))))) (q (q (q (q (q (w 0xac15c87530006 0x400987430eae 0x2a4c0db40218046 0x1a1c00b85510042) (w 0x1c00087430eae 0x2ac01440218026 0x4c01080710cd2 0x152000c001002e)) (q (w 0xc4c65f40138212 0x9a010c33100b6 0x760008021003a 0x860a6805b01dd) (w 0x311a013c007003a 0xcc444783630026 0x4e1898c4d0a2e 0x8bc0b7812f0ea1))) (q (q (w 0x2ac00f8a990716 0x4c3a0803b00c6 0x176447d85170a1e 0x8c00180270ea6) (w 0x14c03540138002 0x1d8c4d080710076 0x1c01b805b0042 0x17ac1da8398803f)) (q (w 0x1c5c339875108ea 0x1b402682fb0cce 0xc9403883770116 0x27244d08a59080e) (w 0x17414487370a6e 0x1d4c3a180350d0e 0x8c0018013003e 0x1cda009c001000e)))) (q (q (q (w 0x1374075401d803a 0x1d4c00180010e82 0x5bc0258750803f 0x2a6447d85170a1e) (w 0x1d4c00f80630156 0x1764003801d0042 0x4011801312ea 0xdc3b1401d8006)) (q (w 0x945d4401f8e6e 0x1b6434d817d03b2 0x2d8453786c30d82 0x3740d388ff0ba6) (w 0x15cc6a883bf0356 0x42012c0010046 0x10e42dc83fd0036 0x15c0a687f91002))) (q (q (w 0x4601a803700b6 0x2e2c018800f0d35 0x3e00086c1188e 0x207410583070399) (w 0xae40078339053e 0x5f4651400f8046 0xb540ea85330a5a 0xcf40d08a69080e)) (q (w 0xae4012812b001e 0x1d0a007c0230002 0x46008801b80ba 0x200a007c003001d) (w 0x2bf2015c753006e 0x94008800f0bd6 0x1c03889a1003e 0xc00080230026))))) (q (q (q (q (w 0x5ba007c01d0056 0x762008c57311fe 0x1a6c3c9817d0b06 0x12ac07088ff0d82) (w 0x2bc26a84db0c76 0x19fc006801105e2 0xc29b840714b2 0x415c82c90056)) (q (w 0x8400d40018046 0x1c0078001003e 0x1d5a000c01d0026 0x201a001c001004e) (w 0x600080030012 0x1a0c33a824706c5 0xcc4001c313000e 0xd6400086170d16))) (q (q (w 0xc940014007802a 0x2001c6690052 0x1a2c00180070032 0xd640008617000e) (w 0x1e01b874e8007 0x4001800b0ffd 0x1a004c005017e 0x2a5a003c009000a)) (q (w 0x2a5c00040098056 0x2d42005c0bf000e 0x2c5588393006a 0x1c2ef86710a12) (w 0xc03740078002 0x249c000812d000a 0x5a003c0070592 0xe01780070006)))) (q (w 0x22003c00117fa 0x1c0018001017e 0xc52f8a96800f 0xf2002c0050002) (w 0x1453b8171006a 0x1c00189af05f6 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h60 h62 h63 h64 h75 h92 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1868 u108 108),Z2813⟩,⟨Z186,Z1221,Z2034,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z666 u69 69) u78 78),(R u62 Z1504 62),(R u101 Z2316 101),Z3774⟩,⟨Z903,Z1659,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3985⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z372,(R u57 Z1251 57),Z2058,Z3357⟩,⟨Z753,(R (R Z1550 u78 78) u126 126),(R u63 Z2385 63),Z3901⟩,⟨Z941,Z1750,Z2625,Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z455 u75 75),(R Z1337 u92 92),(R (R u106 Z2165 106) u108 108),Z3524⟩,⟨(R u14 Z791 14),(R u63 Z1573 63),Z2413,(R Z3924 u12 12)⟩,⟨Z980,Z1787,Z2686,Z4028⟩⟩,⟨⟨Z157,Z1192,(R u101 Z1996 101),(R u121 Z2981 121)⟩,⟨Z530,(R Z1393 u75 75),(R (R Z2218 u75 75) u108 108),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2475,Z3965⟩,⟨Z1018,Z1825,Z2765,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4079,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u37 Z1879 37),(R u63 Z2824 63)⟩,⟨Z190,Z1226,Z2044,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R u14 Z675 14),Z1511,Z2329,Z3820⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),Z2588,Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4105,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2901⟩,⟨Z403,(R u121 Z1274 121),(R u57 Z2076 57),Z3488⟩,⟨(R Z771 u75 75),Z1556,(R u63 Z2390 63),Z3905⟩,⟨Z946,Z1754,Z2642,Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨Z488,Z1341,(R (R u106 Z2169 106) u108 108),Z3551⟩,⟨Z808,Z1584,Z2426,(R Z3928 u12 12)⟩,⟨Z985,Z1797,(R Z2698 u124 124),Z4035⟩⟩,⟨⟨Z173,Z1196,Z2009,(R u121 Z3041 121)⟩,⟨(R Z534 u12 12),(R u21 Z1458 21),(R Z2222 u75 75),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3969⟩,⟨Z1027,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u62 Z2770 62),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u101 Z1890 101),(R Z2853 u127 127)⟩,⟨Z331,Z1230,Z2048,Z3318⟩,⟨(R u14 Z690 14),(R u62 Z1515 62),(R u62 Z2343 62),Z3854⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2592,Z3994⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R Z1931 u166 166),Z2907⟩,⟨(R u1 Z408 1),Z1305,(R u121 (R u106 Z2096 106) 121),Z3500⟩,⟨(R Z775 u75 75),(R u63 Z1560 63),(R u63 Z2398 63),Z3911⟩,⟨Z959,Z1765,Z2646,Z4019⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨(R u106 Z500 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2185,Z3613⟩,⟨Z812,Z1596,Z2435,(R Z3933 u12 12)⟩,⟨Z992,Z1801,(R u37 (R u21 Z2716 21) 37),Z4040⟩⟩,⟨⟨Z177,Z1202,Z2022,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u85 Z1481 85),(R u37 Z2287 37),Z3694⟩,⟨Z883,Z1646,Z2488,Z3974⟩,⟨(R Z1037 u92 92),Z1847,Z2792,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2862⟩,⟨(R Z347 u69 69),(R u57 Z1239 57),Z2054,Z3323⟩,⟨Z731,(R u62 (R u14 Z1519 14) 62),(R u106 Z2356 106),Z3897⟩,⟨Z930,Z1728,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2911⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2150 106),Z3517⟩,⟨(R u14 Z781 14),(R u63 Z1566 63),(R u63 Z2402 63),(R Z3920 u12 12)⟩,⟨Z969,Z1775,Z2679,Z4024⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4155,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1187,(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨Z524,(R Z1389 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641⟩,⟨Z822,Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3961⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1813,(R u101 (R u85 Z2745 85) 101),Z4044⟩⟩,⟨⟨Z182,Z1215,Z2029,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u14 Z622 14),Z1496,(R u101 Z2307 101),Z3752⟩,⟨Z897,(R Z1655 u92 92),Z2541,Z3981⟩,⟨(R u21 Z1044 21),Z1854,(R Z2804 u126 126),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4073,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),(R Z1869 u108 108),(R u63 Z2814 63)⟩,⟨Z187,Z1222,Z2035,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u78 78),(R u14 Z1506 14),(R u101 Z2317 101),Z3810⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z400,(R u121 Z1265 121),Z2059,Z3424⟩,⟨Z758,(R (R Z1551 u78 78) u126 126),Z2387,Z3902⟩,⟨Z943,Z1751,Z2630,Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z1957,(R u121 Z2930 121)⟩,⟨Z459,(R Z1338 u92 92),(R (R u106 Z2166 106) u108 108),Z3525⟩,⟨(R u14 Z792 14),Z1574,Z2415,(R Z3925 u12 12)⟩,⟨Z982,Z1788,Z2689,Z4029⟩⟩,⟨⟨Z160,Z1193,(R u101 Z1997 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z531,Z1447,(R (R Z2219 u75 75) u108 108),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2476,Z3966⟩,⟨Z1021,Z1831,(R u62 Z2767 62),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u37 Z1885 37),Z2829⟩,⟨(R u14 Z262 14),Z1227,Z2045,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨(R u14 Z678 14),(R u14 Z1512 14),(R u62 Z2332 62),Z3821⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2589,Z3991⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2903⟩,⟨Z404,(R u121 Z1277 121),(R u57 Z2080 57),Z3489⟩,⟨(R Z772 u75 75),(R u63 Z1557 63),(R u63 Z2392 63),Z3906⟩,⟨Z954,(R u106 Z1755 106),Z2643,Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨(R u106 Z489 106),Z1353,Z2170,Z3608⟩,⟨Z809,Z1585,(R Z2429 u127 127),(R Z3930 u12 12)⟩,⟨Z988,Z1798,(R Z2699 u124 124),Z4036⟩⟩,⟨⟨Z174,Z1199,Z2011,(R u121 Z3150 121)⟩,⟨(R (R Z612 u75 75) u92 92),(R (R Z1470 u61 61) u157 157),Z2276,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),Z1634,Z2485,Z3971⟩,⟨Z1028,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u62 Z2771 62),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1891 101),(R Z2856 u127 127)⟩,⟨Z332,Z1231,Z2049,Z3319⟩,⟨Z724,(R u62 (R u14 Z1516 14) 62),(R u14 Z2344 14),Z3866⟩,⟨Z927,Z1712,Z2593,Z3997⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z2908⟩,⟨(R u1 Z415 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 (R u106 Z2100 106) 121),Z3501⟩,⟨(R Z776 u75 75),Z1561,(R u63 Z2399 63),Z3912⟩,⟨Z962,Z1770,Z2674,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u37 Z1974 37),(R u121 Z2938 121)⟩,⟨(R u106 Z501 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2188,Z3632⟩,⟨Z813,(R Z1601 u127 127),Z2437,(R Z3934 u12 12)⟩,⟨Z995,Z1808,(R u37 (R u21 Z2719 21) 37),Z4041⟩⟩,⟨⟨Z178,Z1205,Z2023,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u85 Z1482 85),(R u37 Z2291 37),Z3701⟩,⟨Z894,Z1652,(R u57 Z2490 57),Z3975⟩,⟨(R Z1039 u92 92),Z1848,Z2795,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u101 Z1896 101),Z2863⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),Z2055,Z3325⟩,⟨Z734,(R u62 (R u14 Z1520 14) 62),(R u106 Z2366 106),Z3898⟩,⟨Z932,(R Z1734 u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R u65 Z440 65),Z1319,(R u106 Z2152 106),Z3519⟩,⟨Z785,(R u63 Z1569 63),Z2404,(R Z3921 u12 12)⟩,⟨Z970,Z1782,Z2680,Z4025⟩⟩,⟨⟨Z141,Z1189,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨Z525,(R (R Z1390 u75 75) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644⟩,⟨Z823,Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3962⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1814,(R u101 (R u85 Z2746 85) 101),Z4045⟩⟩,⟨⟨Z183,Z1216,Z2030,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z656,Z1500,(R u101 Z2310 101),Z3756⟩,⟨Z898,Z1656,Z2548,Z3982⟩,⟨(R u21 Z1046 21),(R Z1865 u108 108),Z2806,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1061 85),(R Z1870 u108 108),(R u63 Z2815 63)⟩,⟨Z188,Z1223,Z2042,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 Z1507 62),(R u101 Z2320 101),Z3816⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3987⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2888⟩,⟨Z401,(R u121 Z1268 121),Z2060,Z3425⟩,⟨Z760,Z1553,(R u63 Z2388 63),Z3903⟩,⟨Z944,(R u106 Z1752 106),Z2639,Z4007⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z1958,(R u121 Z2931 121)⟩,⟨(R u14 Z465 14),Z1339,(R (R u106 Z2167 106) u108 108),Z3545⟩,⟨(R u14 Z793 14),Z1580,Z2417,(R Z3926 u12 12)⟩,⟨Z983,Z1791,Z2692,Z4030⟩⟩,⟨⟨(R Z162 u12 12),Z1194,(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨Z532,(R u21 Z1449 21),(R (R Z2220 u75 75) u108 108),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1630 u64 64) u160 160),(R Z2482 u108 108),Z3967⟩,⟨Z1022,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u62 Z2768 62),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨Z289,Z1228,Z2046,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R u14 Z683 14),(R u62 Z1513 62),(R u14 Z2333 14),Z3823⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),Z2590,Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2904⟩,⟨Z405,Z1288,(R Z2086 u42 42),Z3491⟩,⟨(R Z773 u75 75),Z1558,(R u63 Z2394 63),Z3908⟩,⟨Z956,(R u106 Z1758 106),Z2644,Z4017⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨(R u106 Z495 106),Z1358,Z2181,Z3610⟩,⟨Z810,Z1587,(R Z2432 u127 127),(R Z3931 u12 12)⟩,⟨Z989,Z1799,Z2700,Z4037⟩⟩,⟨⟨Z175,Z1200,Z2016,(R (R Z3155 u126 126) u127 127)⟩,⟨(R (R Z613 u75 75) u108 108),(R u85 Z1475 85),(R u37 Z2278 37),Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1640,(R Z2486 u108 108),Z3972⟩,⟨Z1031,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2776,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨Z333,Z1232,Z2051,Z3321⟩,⟨Z728,(R u14 Z1517 14),(R u62 (R u14 Z2345 14) 62),Z3868⟩,⟨Z928,Z1724,Z2594,Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2909⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3505⟩,⟨Z777,(R u63 Z1562 63),Z2400,Z3913⟩,⟨Z967,Z1773,Z2676,Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u121 Z2941 121)⟩,⟨(R u106 Z505 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635⟩,⟨Z820,(R Z1603 u127 127),Z2439,(R Z3935 u12 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1809,(R u101 (R u85 Z2736 85) 101),Z4042⟩⟩,⟨⟨Z180,Z1206,Z2024,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z617 u92 92) u108 108),(R u85 Z1487 85),(R (R Z2299 u61 61) u173 173),Z3703⟩,⟨Z895,(R Z1653 u92 92),Z2511,Z3976⟩,⟨(R Z1040 u92 92),Z1850,Z2798,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4092,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u101 Z1898 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z352 u69 69),(R u57 Z1245 57),Z2056,Z3327⟩,⟨Z736,Z1527,(R (R Z2379 u78 78) u126 126),Z3899⟩,⟨Z934,(R Z1737 u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4002⟩⟩,⟨⟨⟨Z87,Z4129,Z87,Z87⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨(R u65 Z441 65),(R Z1335 u92 92),(R u106 Z2161 106),Z3521⟩,⟨Z786,(R u63 Z1571 63),Z2409,(R Z3922 u12 12)⟩,⟨Z971,Z1784,Z2683,Z4026⟩⟩,⟨⟨Z147,Z1190,(R u101 Z1988 101),(R u121 Z2945 121)⟩,⟨Z528,(R (R Z1391 u75 75) u92 92),Z2207,Z3645⟩,⟨(R Z824 u78 78),Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3963⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1817,Z2753,Z4046⟩⟩,⟨⟨Z184,Z1217,Z2031,(R u63 Z3231 63)⟩,⟨Z657,Z1501,(R u101 Z2311 101),Z3769⟩,⟨Z899,(R Z1657 u92 92),Z2560,Z3983⟩,⟨(R u21 Z1050 21),(R Z1866 u108 108),(R u63 Z2811 63),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4075,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),(R u37 Z1873 37),(R u63 Z2823 63)⟩,⟨Z189,Z1225,Z2043,Z3310⟩,⟨(R u14 Z674 14),(R u62 (R u14 Z1510 14) 62),Z2325,Z3817⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),Z2583,Z3988⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u37 Z1907 37),Z2896⟩,⟨Z402,(R u121 Z1271 121),Z2064,Z3427⟩,⟨Z765,Z1554,Z2389,Z3904⟩,⟨Z945,(R u106 Z1753 106),Z2641,Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨(R u14 Z476 14),(R Z1340 u92 92),(R u106 Z2168 106),Z3550⟩,⟨Z797,Z1582,Z2421,(R Z3927 u12 12)⟩,⟨Z984,Z1796,(R Z2697 u124 124),Z4034⟩⟩,⟨⟨Z172,Z1195,(R u101 Z2000 101),(R u121 Z3040 121)⟩,⟨(R Z533 u12 12),(R u21 Z1452 21),(R (R Z2221 u75 75) u108 108),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2483 u108 108),Z3968⟩,⟨Z1025,(R (R Z1840 u44 44) u164 164),Z2769,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u101 Z1889 101),Z2839⟩,⟨(R (R Z298 u69 69) u78 78),Z1229,Z2047,Z3317⟩,⟨(R u14 Z684 14),(R u14 Z1514 14),(R u62 (R u14 Z2339 14) 62),Z3825⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2591,Z3993⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2906⟩,⟨Z406,Z1294,(R u121 (R u106 Z2093 106) 121),Z3495⟩,⟨Z774,Z1559,Z2395,Z3909⟩,⟨Z957,Z1761,Z2645,Z4018⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨Z499,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,Z3611⟩,⟨Z811,Z1591,(R Z2434 u127 127),(R Z3932 u12 12)⟩,⟨Z990,Z1800,(R u37 (R u21 Z2710 21) 37),Z4038⟩⟩,⟨⟨Z176,Z1201,Z2017,(R u62 Z3178 62)⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u85 Z1478 85),(R u37 Z2281 37),Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),Z1642,(R Z2487 u108 108),Z3973⟩,⟨(R Z1036 u92 92),Z1845,Z2791,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u101 Z1894 101),Z2859⟩,⟨Z344,Z1235,Z2052,Z3322⟩,⟨Z730,(R u62 Z1518 62),(R u62 (R u14 Z2349 14) 62),(R Z3895 u12 12)⟩,⟨Z929,Z1725,Z2607,Z3999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2910⟩,⟨(R u1 Z421 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3506⟩,⟨(R u14 Z780 14),(R u63 Z1563 63),(R u63 Z2401 63),(R Z3919 u12 12)⟩,⟨Z968,Z1774,Z2677,Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨(R Z506 u78 78),(R (R Z1388 u75 75) u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639⟩,⟨Z821,(R Z1605 u127 127),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3936 u12 12)⟩,⟨(R (R Z1012 u52 52) u148 148),Z1811,(R u101 (R u85 Z2742 85) 101),Z4043⟩⟩,⟨⟨Z181,Z1213,Z2028,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨(R u14 Z621 14),(R u85 Z1488 85),(R u101 Z2304 101),Z3704⟩,⟨Z896,(R Z1654 u92 92),(R u121 Z2516 121),Z3977⟩,⟨(R Z1041 u92 92),Z1851,(R Z2803 u126 126),Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4093,Z35,Z35⟩,(R u21 Z1081 21),(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z353,(R u57 Z1248 57),Z2057,Z3328⟩,⟨Z743,Z1537,Z2382,Z3900⟩,⟨Z936,(R u106 Z1749 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4003⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨(R u65 Z449 65),(R Z1336 u92 92),(R (R u106 Z2164 106) u108 108),Z3522⟩,⟨Z787,(R u63 Z1572 63),Z2412,(R Z3923 u12 12)⟩,⟨Z972,Z1785,Z2685,Z4027⟩⟩,⟨⟨Z151,Z1191,(R u101 Z1995 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z529,(R (R Z1392 u75 75) u92 92),(R Z2217 u108 108),Z3651⟩,⟨Z830,Z1620,Z2464,Z3964⟩,⟨Z1016,Z1818,(R u62 Z2764 62),Z4050⟩⟩,⟨⟨Z185,Z1219,Z2033,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z665 u69 69) u78 78),(R u14 Z1503 14),(R u101 Z2313 101),Z3773⟩,⟨Z901,(R Z1658 u92 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3984⟩,⟨(R u21 Z1052 21),Z1867,Z2812,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

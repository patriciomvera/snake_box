import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228341815) (lf 3309861) (lf 155655)) (node (lf 12147925125) (lf 5302181903) (lf 3375461) (lf 12147925125)) (node (lf 55528894341157) (lf 193520556703776) (lf 1335403) (lf 55528894341157)) (node (lf 1450033) (lf 9445818464107210014928) (lf 123159530176596) (lf 1450033))) (node (node (lf 9463472261) (lf 869299194305052832) (lf 3473717) (lf 9463472261)) (node (lf 14429708439) (lf 1080987069898670284) (lf 3482023) (lf 14429708439)) (node (lf 127005875314855) (lf 128108608413863) (lf 131952670539816) (lf 127005875314855)) (node (lf 3691421747) (lf 2072789) (lf 15033262176) (lf 3691421747))) (node (node (lf 2751537159) (lf 6778560517) (lf 3424585) (lf 2751537159)) (node (lf 10478164998020239933460) (lf 1540278906820018198) (lf 3408255) (lf 10478164998020239933460)) (node (lf 1044931881915941000) (lf 1117024664621465828) (lf 138550545711156) (lf 1044931881915941000)) (node (lf 1396149973036711974) (lf 25636585534) (lf 16913465468) (lf 1396149973036711974))) (node (node (lf 927837190414786694) (lf 180325276237832) (lf 3424599) (lf 927837190414786694)) (node (lf 12953329823) (lf 53332555767885) (lf 126454441230366) (lf 12953329823)) (node (lf 15906218149) (lf 9298226494919463764140) (lf 126456722931776) (lf 15906218149)) (node (lf 35738221977645) (lf 3227907) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1597573) (lf 106115691405495) (lf 3457321) (lf 1597573)) (node (lf 30238650327059) (lf 14966989007) (lf 3539301) (lf 30238650327059)) (node (lf 99517145063557) (lf 1876069) (lf 16912449571) (lf 99517145063557)) (node (lf 106114751783081) (lf 1007715) (lf 15772319828) (lf 106114751783081))) (node (node (lf 11074183301) (lf 1153027620231053472) (lf 3408183) (lf 11074183301)) (node (lf 118209782210711) (lf 6107619411) (lf 3252619) (lf 118209782210711)) (node (lf 8486322024707295297670) (lf 1071984270166769830) (lf 105565196386356) (lf 8486322024707295297670)) (node (lf 33538661834773) (lf 2105593) (lf 131956697071716) (lf 33538661834773))) (node (node (lf 9731907719) (lf 5839118407) (lf 3244363) (lf 9731907719)) (node (lf 7010483411371519295630) (lf 1761493) (lf 3539327) (lf 7010483411371519295630)) (node (lf 1532077) (lf 1007723) (lf 117659958689846) (lf 1532077)) (node (lf 12752183462) (lf 141304224751841) (lf 12752183462) (lf 12752183462))) (node (node (lf 7674638256168252850316) (lf 1794253) (lf 3440987) (lf 7674638256168252850316)) (node (lf 15101075617) (lf 6510321741) (lf 11275624488) (lf 15101075617)) (node (lf 3288719399) (lf 7584210991) (lf 14227767363) (lf 3288719399)) (node (lf 8389140541) (lf 3350935) (lf 8389140541) (lf 8389140541)))) (node (node (node (lf 1335443) (lf 106115691307167) (lf 3244331) (lf 1335443)) (node (lf 47832447049751) (lf 1712209) (lf 3457383) (lf 47832447049751)) (node (lf 30239724216359) (lf 1603336999258325028) (lf 11274838056) (lf 30239724216359)) (node (lf 106114751766697) (lf 811059) (lf 123159664394326) (lf 106114751766697))) (node (node (lf 2617434119) (lf 680003) (lf 3522871) (lf 2617434119)) (node (lf 87970997764232) (lf 12544200348022960848916) (lf 3375485) (lf 87970997764232)) (node (lf 1333091880732508196) (lf 132506789404901) (lf 117659824472116) (lf 1333091880732508196)) (node (lf 1387141674136125460) (lf 1007675) (lf 16644882534) (lf 1387141674136125460))) (node (node (lf 11342585993) (lf 6912794631) (lf 3375445) (lf 11342585993)) (node (lf 1318945) (lf 2040021) (lf 116557896908816) (lf 1318945)) (node (lf 1417261) (lf 68727060930605) (lf 12214689846) (lf 1417261)) (node (lf 4228358203) (lf 141304224555201) (lf 4228358203) (lf 4228358203))) (node (node (lf 1220629) (lf 6241787981) (lf 3408225) (lf 1220629)) (node (lf 811043) (lf 122610245099679) (lf 12886237248) (lf 811043)) (node (lf 7449600047) (lf 132507192058063) (lf 15033172035) (lf 7449600047)) (node (lf 106115557187765) (lf 3514795) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 2483101701) (lf 35738356260897) (lf 3227955) (lf 2483101701)) (node (lf 12282159251) (lf 7584096337) (lf 3342703) (lf 12282159251)) (node (lf 88859811084653856798556166) (lf 1612349146651181126) (lf 123156577386536) (lf 88859811084653856798556166)) (node (lf 106114751733905) (lf 2040037) (lf 16644751446) (lf 106114751733905))) (node (node (lf 13355901063) (lf 5704884293) (lf 3522881) (lf 13355901063)) (node (lf 119859250946194) (lf 1531274456545656852) (lf 3506557) (lf 119859250946194)) (node (lf 792726454291169416) (lf 132506789404841) (lf 12080472116) (lf 792726454291169416)) (node (lf 103366241058964) (lf 1711436586065559612) (lf 16912449643) (lf 103366241058964))) (node (node (lf 87420906365063) (lf 963883583311200390) (lf 3490133) (lf 87420906365063)) (node (lf 53330676293663) (lf 14967070875) (lf 98966650126366) (lf 53330676293663)) (node (lf 7315365933) (lf 110016824881924623630434348) (lf 13087801408) (lf 7315365933)) (node (lf 1548349) (lf 1157563659344281824) (lf 1548349) (lf 1548349))) (node (node (lf 5704687637) (lf 14027432077) (lf 3514795) (lf 5704687637)) (node (lf 29140078370853) (lf 193520556802128) (lf 14362632278) (lf 29140078370853)) (node (lf 12819226791) (lf 1657386792662171728) (lf 2031683) (lf 12819226791)) (node (lf 139101174472877) (lf 3522845) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228341791) (lf 3227943) (lf 9518817198302440767492)) (node (lf 14295408773) (lf 7449731087) (lf 3391845) (lf 14295408773)) (node (lf 55528894275589) (lf 1585320401323032608) (lf 16107462768) (lf 55528894275589)) (node (lf 62125695688745) (lf 9445818464107210014896) (lf 125358553464916) (lf 62125695688745))) (node (node (lf 10000343173) (lf 1153027620231151792) (lf 3506485) (lf 10000343173)) (node (lf 12282159239) (lf 5839167571) (lf 3359091) (lf 12282159239)) (node (lf 127004935774343) (lf 131407143297191) (lf 16644374568) (lf 127004935774343)) (node (lf 3691405331) (lf 2072757) (lf 131956428636256) (lf 3691405331))) (node (node (lf 1140924421) (lf 55531042086981) (lf 3457353) (lf 1140924421)) (node (lf 10478164998020239884300) (lf 188022327394326) (lf 3441023) (lf 10478164998020239884300)) (node (lf 10994736881380318609442) (lf 893035) (lf 105565330604086) (lf 10994736881380318609442)) (node (lf 1396149973036711958) (lf 25636487230) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 1187857) (lf 180325276221448) (lf 3473751) (lf 1187857)) (node (lf 106113677910161) (lf 68725987057749) (lf 131951999451166) (lf 106113677910161)) (node (lf 12684992653) (lf 1957999) (lf 131954281152576) (lf 12684992653)) (node (lf 4362575925) (lf 3252619) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 1204359) (lf 106115691405471) (lf 3522857) (lf 1204359)) (node (lf 47830836371475) (lf 16040714439) (lf 3359079) (lf 47830836371475)) (node (lf 99517413499013) (lf 59930162520101) (lf 16912769148) (lf 99517413499013)) (node (lf 106114751783057) (lf 1007699) (lf 131955623329876) (lf 106114751783057))) (node (node (lf 1105927) (lf 1153027620096835744) (lf 3424567) (lf 1105927)) (node (lf 1319063) (lf 5839151123) (lf 3449251) (lf 1319063)) (node (lf 1384489) (lf 127558852591782) (lf 12080144436) (lf 1384489)) (node (lf 29140480991253) (lf 1024123) (lf 16644866148) (lf 29140480991253))) (node (node (lf 11342520455) (lf 6912860231) (lf 3293515) (lf 11342520455)) (node (lf 8191075032088930599054) (lf 1843415) (lf 86871082516496) (lf 8191075032088930599054)) (node (lf 1433763) (lf 1958123) (lf 123157516910646) (lf 1433763)) (node (lf 12752183446) (lf 141304224751809) (lf 12752183446) (lf 12752183446))) (node (node (lf 7674638256168252850312) (lf 1794255) (lf 3490139) (lf 7674638256168252850312)) (node (lf 303139) (lf 8389402717) (lf 12080021539) (lf 303139)) (node (lf 4228259887) (lf 7449927759) (lf 14228676692) (lf 4228259887)) (node (lf 4094074925) (lf 3391749) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 1597587) (lf 864796144299262110) (lf 3309867) (lf 1597587)) (node (lf 47832446984199) (lf 6510223439) (lf 3539303) (lf 47832446984199)) (node (lf 30239321546759) (lf 1603340847750348836) (lf 13087604776) (lf 30239321546759)) (node (lf 106114751766673) (lf 679987) (lf 125358687682646) (lf 106114751766673))) (node (node (lf 4764917767) (lf 811075) (lf 3375425) (lf 4764917767)) (node (lf 3959676955) (lf 1531274456545771540) (lf 3391869) (lf 3959676955)) (node (lf 1333088032240467976) (lf 136904835916005) (lf 123157382692916) (lf 1333088032240467976)) (node (lf 1387137825643986964) (lf 2072701) (lf 138553901154406) (lf 1387137825643986964))) (node (node (lf 1140957189) (lf 56630687948871) (lf 3391829) (lf 1140957189)) (node (lf 2214846481) (lf 2040033) (lf 123154966773776) (lf 2214846481)) (node (lf 3288703013) (lf 68726792429645) (lf 131953610063926) (lf 3288703013)) (node (lf 4228341811) (lf 141303956250817) (lf 4228341811) (lf 4228341811))) (node (node (lf 3556941843) (lf 7315529805) (lf 3440993) (lf 3556941843)) (node (lf 1351843) (lf 122609976598687) (lf 1335363) (lf 1351843)) (node (lf 11879702695) (lf 1080995317913600174) (lf 15033983072) (lf 11879702695)) (node (lf 139101174472891) (lf 3547567) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 2483200005) (lf 1441187619047702576) (lf 3375413) (lf 2483200005)) (node (lf 14429642899) (lf 6510223377) (lf 3375473) (lf 14429642899)) (node (lf 100617059377319) (lf 1612349146651181094) (lf 125355600674856) (lf 100617059377319)) (node (lf 132504104607913) (lf 2040021) (lf 138552827412566) (lf 132504104607913))) (node (node (lf 13356032135) (lf 6778626117) (lf 3547567) (lf 13356032135)) (node (lf 4093861909) (lf 1761367) (lf 3539325) (lf 4093861909)) (node (lf 1044931881915957412) (lf 136904835915945) (lf 15772057652) (lf 1044931881915957412)) (node (lf 1499191) (lf 14020088513050138345532) (lf 16913358972) (lf 1499191))) (node (node (lf 96217938927759) (lf 4765294601) (lf 3539285) (lf 96217938927759)) (node (lf 6509830161) (lf 53332555817045) (lf 116558836432926) (lf 6509830161)) (node (lf 11879686309) (lf 110016824868412175078228012) (lf 116561118134336) (lf 11879686309)) (node (lf 4094124085) (lf 3162371) (lf 4094124085) (lf 4094124085))) (node (node (lf 46732801122309) (lf 5436465223) (lf 3539297) (lf 46732801122309)) (node (lf 55528357437477) (lf 1585320401323032608) (lf 15033720928) (lf 55528357437477)) (node (lf 12819226767) (lf 1657386792662171696) (lf 2031811) (lf 12819226767)) (node (lf 1564735) (lf 3359007) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 4228309039) (lf 3375401) (lf 1106053)) (node (lf 14295670933) (lf 12322920481182758518798) (lf 3424613) (lf 14295670933)) (node (lf 88255274378863047984037892) (lf 6913040483) (lf 2031651) (lf 88255274378863047984037892)) (node (lf 62125695672361) (lf 9445818464106941382832) (lf 126458065109076) (lf 62125695672361))) (node (node (lf 11074084997) (lf 1153027620231151776) (lf 3522869) (lf 11074084997)) (node (lf 14429642887) (lf 6107603027) (lf 3391859) (lf 14429642887)) (node (lf 127005875364007) (lf 130857454854342) (lf 138549740404776) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 1876149) (lf 16644833376) (lf 92484965266054652776169490))) (node (node (lf 2751537157) (lf 55531042021381) (lf 3162443) (lf 2751537157)) (node (lf 10551816850933027127318) (lf 14430036119) (lf 3473791) (lf 10551816850933027127318)) (node (lf 1433773) (lf 909419) (lf 13087719478) (lf 1433773)) (node (lf 1396146124410372118) (lf 210014909087806) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 6493974569610265067656) (lf 12175328519692063703106) (lf 3490135) (lf 6493974569610265067656)) (node (lf 123708011454623) (lf 6510321749) (lf 16644292638) (lf 123708011454623)) (node (lf 15906349229) (lf 7584211047) (lf 16644571200) (lf 15906349229)) (node (lf 68723839311925) (lf 3293443) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1335431) (lf 106115691372719) (lf 3162411) (lf 1335431)) (node (lf 47832446984211) (lf 13893165199) (lf 3408231) (lf 47832446984211)) (node (lf 8412526040113556504708) (lf 1603340847750594628) (lf 98967321215016) (lf 8412526040113556504708)) (node (lf 132504104607919) (lf 1007667) (lf 16644735060) (lf 132504104607919))) (node (node (lf 4764803079) (lf 565315) (lf 3473719) (lf 4764803079)) (node (lf 1237129) (lf 1744981) (lf 3187075) (lf 1237129)) (node (lf 22542605918217) (lf 1071984270166769830) (lf 13087703092) (lf 22542605918217)) (node (lf 33538661720085) (lf 8389615675) (lf 138553766936676) (lf 33538661720085))) (node (node (lf 9731907717) (lf 6912925767) (lf 3342667) (lf 9731907717)) (node (lf 8191210140627843072142) (lf 2040023) (lf 92368640737296) (lf 8191210140627843072142)) (node (lf 1532067) (lf 68727060930661) (lf 125356540198966) (lf 1532067)) (node (lf 12282282134) (lf 141304224686305) (lf 12282282134) (lf 12282282134))) (node (node (lf 1543675923) (lf 1925327) (lf 3318163) (lf 1543675923)) (node (lf 319523) (lf 68725718556749) (lf 12080930868) (lf 319523)) (node (lf 7449485359) (lf 7449927727) (lf 14362001475) (lf 7449485359)) (node (lf 8389107765) (lf 3416479) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 873787397950718084) (lf 1581121) (lf 3326251) (lf 873787397950718084)) (node (lf 10256632915856606773254) (lf 7583965263) (lf 3178861) (lf 10256632915856606773254)) (node (lf 56628540153895) (lf 1062977070777794724) (lf 116559507521576) (lf 56628540153895)) (node (lf 132504104607917) (lf 1666398938913718322) (lf 126458199326806) (lf 132504104607917))) (node (node (lf 11208302727) (lf 1630403) (lf 3408193) (lf 11208302727)) (node (lf 6107160603) (lf 1531270608053633044) (lf 3416479) (lf 6107160603)) (node (lf 1333091880732508168) (lf 128108608659625) (lf 125356405981236) (lf 1333091880732508168)) (node (lf 11363464594523139899412) (lf 1711436586065690716) (lf 2031723) (lf 11363464594523139899412))) (node (node (lf 3020038157) (lf 127008023109831) (lf 3424597) (lf 3020038157)) (node (lf 6509830175) (lf 136354475983060) (lf 16644177936) (lf 6509830175)) (node (lf 4094042157) (lf 68726792429613) (lf 16644489270) (lf 4094042157)) (node (lf 4228341787) (lf 141303956119745) (lf 4228341787) (lf 4228341787))) (node (node (lf 46732801122323) (lf 5167947789) (lf 3473761) (lf 46732801122323)) (node (lf 1368227) (lf 1008928926708973774) (lf 14227767331) (lf 1368227)) (node (lf 12819243183) (lf 1974385) (lf 15302418532) (lf 12819243183)) (node (lf 106115557138605) (lf 3383707) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 4630683653) (lf 1441187619047702560) (lf 3391797) (lf 4630683653)) (node (lf 10671546503) (lf 7583965201) (lf 3408241) (lf 10671546503)) (node (lf 127005338443943) (lf 1612345298024710182) (lf 126455112319016) (lf 127005338443943)) (node (lf 132504104607889) (lf 2039989) (lf 125359358771296) (lf 132504104607889))) (node (node (lf 7305658333200028598407) (lf 6778691653) (lf 3375433) (lf 7305658333200028598407)) (node (lf 6241345557) (lf 188022327492678) (lf 3359103) (lf 6241345557)) (node (lf 1044928033423917192) (lf 136904835899561) (lf 131953475846196) (lf 1044928033423917192)) (node (lf 34638307680279) (lf 25636585582) (lf 16644964464) (lf 34638307680279))) (node (node (lf 113810124972175) (lf 180325276237892) (lf 3359063) (lf 113810124972175)) (node (lf 6510092321) (lf 6510321755) (lf 117658348077086) (lf 6510092321)) (node (lf 15906250925) (lf 132507057823949) (lf 123158187999296) (lf 15906250925)) (node (lf 68723570860085) (lf 3187075) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 12147925139) (lf 7449747535) (lf 3228003) (lf 12147925139)) (node (lf 29139809902597) (lf 193520556802080) (lf 15302156388) (lf 29139809902597)) (node (lf 16040583343) (lf 1657386792661942320) (lf 16912449603) (lf 16040583343)) (node (lf 4362592311) (lf 3178789) (lf 4362592311) (lf 4362592311))))) (node (node (node (node (lf 1335429) (lf 4228309023) (lf 3408169) (lf 1335429)) (node (lf 1237015) (lf 14027448519) (lf 3457381) (lf 1237015)) (node (lf 99517413531813) (lf 106993846205060452603936802) (lf 2031779) (lf 99517413531813)) (node (lf 91882494649641645491191824) (lf 9445818463007429755056) (lf 14227955796) (lf 91882494649641645491191824))) (node (node (lf 11074117765) (lf 9445602264933595480224) (lf 3359031) (lf 11074117765)) (node (lf 14429905047) (lf 5704933395) (lf 3506547) (lf 14429905047)) (node (lf 127005875298439) (lf 130857454854310) (lf 100067638165556) (lf 127005875298439)) (node (lf 1482805) (lf 1745077) (lf 138553498501216) (lf 1482805))) (node (node (lf 2751602697) (lf 1630279) (lf 3195211) (lf 2751602697)) (node (lf 10551816850933027127310) (lf 16711868629) (lf 3506559) (lf 10551816850933027127310)) (node (lf 1417379) (lf 876643) (lf 116560447045686) (lf 1417379)) (node (lf 104465886920854) (lf 141304224751857) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 7674566190327676371080) (lf 1695949) (lf 3391835) (lf 7674566190327676371080)) (node (lf 12953329809) (lf 68725987057741) (lf 138549069316126) (lf 12953329809)) (node (lf 1433647) (lf 7584211023) (lf 138551351017536) (lf 1433647)) (node (lf 68723839311917) (lf 3326211) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1597575) (lf 106115691372703) (lf 3195179) (lf 1597575)) (node (lf 47830836371463) (lf 16040714383) (lf 3424615) (lf 47830836371463)) (node (lf 1368103) (lf 1603340847750594596) (lf 105564391079976) (lf 1368103)) (node (lf 132503030849681) (lf 811091) (lf 138552693194836) (lf 132503030849681))) (node (node (lf 1543626759) (lf 581699) (lf 3506487) (lf 1543626759)) (node (lf 1220745) (lf 1531274456545771588) (lf 3219847) (lf 1220745)) (node (lf 26940786647049) (lf 130857387475110) (lf 116560312827956) (lf 26940786647049)) (node (lf 1387141674136125476) (lf 1007707) (lf 15435915366) (lf 1387141674136125476))) (node (node (lf 11342520453) (lf 5839052807) (lf 3359055) (lf 11342520453)) (node (lf 8191210140077751713934) (lf 1843413) (lf 100065222246416) (lf 8191210140077751713934)) (node (lf 1053944579064430754) (lf 62129722662957) (lf 126456051843126) (lf 1053944579064430754)) (node (lf 1531963) (lf 141304224686273) (lf 1531963) (lf 1531963))) (node (node (lf 1812111379) (lf 1053962173398220994) (lf 3375457) (lf 1812111379)) (node (lf 417827) (lf 8389369941) (lf 12215148598) (lf 417827)) (node (lf 4228243495) (lf 110620845065368920025317422) (lf 14362894422) (lf 4228243495)) (node (lf 8389107757) (lf 3449251) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 1409359877) (lf 35738356260913) (lf 3178801) (lf 1409359877)) (node (lf 10671546515) (lf 6510223437) (lf 3211631) (lf 10671546515)) (node (lf 56628540137479) (lf 1892455) (lf 117659019165736) (lf 56628540137479)) (node (lf 132503030833297) (lf 2072825) (lf 131955757547606) (lf 132503030833297))) (node (node (lf 13355786375) (lf 1613893) (lf 3506497) (lf 13355786375)) (node (lf 102815008776339) (lf 12544200348022960848916) (lf 3441021) (lf 102815008776339)) (node (lf 1333091880732491784) (lf 136905372803303) (lf 126455917625396) (lf 1333091880732491784)) (node (lf 1387141674136010772) (lf 1711436586065690684) (lf 2031851) (lf 1387141674136010772))) (node (node (lf 112161729912964) (lf 127007486173319) (lf 3473749) (lf 112161729912964)) (node (lf 53328528793617) (lf 12765696388745191374874) (lf 138548129792016) (lf 53328528793617)) (node (lf 7315267629) (lf 110016382146554406048989228) (lf 138550679928886) (lf 7315267629)) (node (lf 12819325083) (lf 141303419248833) (lf 12819325083) (lf 12819325083))) (node (node (lf 3556941829) (lf 15906513101) (lf 3490145) (lf 3556941829)) (node (lf 1351717) (lf 1843297) (lf 14228414548) (lf 1351717)) (node (lf 16040468655) (lf 62129856946257) (lf 15436636262) (lf 16040468655)) (node (lf 139101174472885) (lf 3211543) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 78582687194285503361908741) (lf 141300197728417) (lf 3424565) (lf 78582687194285503361908741)) (node (lf 12282224791) (lf 62128917192721) (lf 3457393) (lf 12282224791)) (node (lf 100616656707719) (lf 1612349146650951718) (lf 11275165736) (lf 100616656707719)) (node (lf 8855301943827497320592) (lf 2072805) (lf 126458870415456) (lf 8855301943827497320592))) (node (node (lf 1122313) (lf 5704818693) (lf 3408201) (lf 1122313)) (node (lf 4093911061) (lf 188022327492630) (lf 3383707) (lf 4093911061)) (node (lf 1044931881915957384) (lf 136905372803241) (lf 16644472884) (lf 1044931881915957384)) (node (lf 34638307581975) (lf 210014909087806) (lf 138554572243056) (lf 34638307581975))) (node (node (lf 113810124955783) (lf 180324605132808) (lf 3408215) (lf 113810124955783)) (node (lf 10805829777) (lf 68725718605909) (lf 123155906297886) (lf 10805829777)) (node (lf 12684992677) (lf 132507057823917) (lf 125357211287616) (lf 12684992677)) (node (lf 8389107771) (lf 3195139) (lf 8389107771) (lf 8389107771))) (node (node (lf 14295408787) (lf 7449731143) (lf 3342691) (lf 14295408787)) (node (lf 55528894308389) (lf 1585320401323032608) (lf 15436374118) (lf 55528894308389)) (node (lf 8781505959783715618958) (lf 1657386792527724592) (lf 117661971955796) (lf 8781505959783715618958)) (node (lf 4362592287) (lf 3227941) (lf 4362592287) (lf 4362592287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf022e1c24d0579 0x171e10385c58756 0xf022e4c2a3057d 0x12d424145cb8716) (w 0x173e25f845c8b9b 0x12fc21345d1887a 0x175625a84b28ba7 0x17661da85d788e2)) (q (w 0xd4c17385db85fa 0x81408881c085cf 0xff420881050286 0xf6c1f083dd07c6) (w 0xd941df43db8006 0xf041c681c2877f 0xfbc1f884c3085e 0xafa1eec46108ca))) (q (q (w 0xa8c15943fd8726 0x177e25f84bc8bbb 0xee41e085e18962 0xe241e245e38756) (w 0x179e1d185c08bcb 0xf242ae45e9873a 0xf542b343c98796 0x53a1e4c3c90b4e)) (q (w 0x1142105c20b0422 0xac4108c45d097e 0xc62158c2a3057a 0x12d421a45e58bca) (w 0x111e25784468bd7 0x17b607480e109bd 0x12f42f7c4bf08dd 0xad22f9c3010be3)))) (q (q (q (w 0x128c1ca45f58422 0x12f41e044a387ea 0xbfa25ec43307ea 0x118a2fbc3ed08e2) (w 0xc422fcc4910942 0x12d422945fb871e 0x11722ffc4710bfb 0x11da2f7c2bd0bde)) (q (w 0xc0421b847788f2 0x180e2f5841c8c03 0xef22fbc5f708a5 0x5c0d946058756) (w 0x181e2558454802f 0x11641f884230365 0x182e1c583bc8c13 0x7f41e0460d857a))) (q (q (w 0x252308c3ab0c1f 0x6440a7409587ee 0x109e21381c087ef 0xe74309c3970a81) (w 0x14fc042858c8c2b 0xe5c1d0858c8c2f 0x14f4042858a8c33 0x104c236844a8c37)) (q (w 0x14fa30ec14304ca 0x183230fc3a3072e 0x1052140c2810506 0xaf2141c14307d2) (w 0x17c42e344158b96 0x12d420e460d85fe 0x141c2bd80148c43 0x116423c84228af7))))) (q (q (q (q (w 0x182630482b48c47 0x128422b46258342 0xc4415a8627890e 0xcb6090832c8c53) (w 0xade0da8393056d 0x1162315c5f70571 0x3d409e462d88f2 0x12fc245462f81e6)) (q (w 0x18ce1d783c08c63 0x2c231ac38d0781 0x104c0a1463781c2 0x18e62e582be8827) (w 0x18ee07a81cd09dd 0x87231ec4ab096d 0xfb421a863f83fa 0x19060d081b1083a))) (q (q (w 0xee2321c2eb0771 0x36c17f46458756 0x8742f584b285ff 0x107425a84068bd7) (w 0xb6616c82f4883b 0x191e1fa845d0579 0x125a324c3930361 0x111e1b78265088e)) (q (w 0xfc426184650829 0x704215842f07de 0x12ac230441583fa 0xaf4325c4c3085f) (w 0xe341c9860f0c9b 0x12ac2204415882a 0x130c255842a8883 0x183e1e081c10857)))) (q (q (q (w 0x1044327c4a907c1 0x193c22446518006 0xbe2327c2650006 0x175c1dc45d98bb2) (w 0x194e0d081ae8baf 0x10fa323c64708a1 0x109a32ac453096a 0x6840e0442787ea)) (q (w 0x196607f83108caf 0xf9a32dc5f10781 0xe3c18643e787d2 0xfb42298483055e) (w 0x120e23b82f887d3 0x119232ec5cf0961 0x8642e2465f88f2 0x12c426182fd0772))) (q (q (w 0x11841fa83ef08de 0xeac15182bd08ba 0x7f432b421985c6 0xb9403c82b28cc3) (w 0x11741fa84510cc7 0x199612382bd07eb 0xbf2333c0ff0625 0x17fc17e45ef8bde)) (q (w 0x19ae15182bc8cd3 0x8722f5c5eb0771 0xbf2301c1b10c06 0x5741c0466d8bae) (w 0xe061c08361070a 0xc021a8c351076d 0x8f4157466f853e 0x19ce30384b68ce3)))))) (q (q (q (q (q (w 0x11641dc838b0565 0x108c1f783f1096e 0xf8400143f1883e 0x115415943e187c6) (w 0x12dc1c983e387de 0xfbe1f883b90362 0x107e15186470565 0xe0c1c2827706c1)) (q (w 0xd8611e853484ef 0x102a1c2c2830931 0xfcc218440b87e6 0xfce1f984248863) (w 0x6c2212c6510285 0x191e1c6845587e2 0xc32208c4110285 0x112413246518712))) (q (q (w 0x19d60f8814e8893 0xabc33bc38b0771 0x114e1f684530966 0x11d424fc4a1093d) (w 0x19ee11e825c8cf3 0xbf2221c4a10885 0x3fc2d6467d85ca 0x107a33fc3990c2a)) (q (w 0x1284204468185ca 0xfb425986448813 0x165a1f6c63f086a 0x81c2f146838532) (w 0x1a1e07f81328d0b 0x1a0a344c38d0771 0xaa42f7468384aa 0x1a0603c86808d17)))) (q (q (q (w 0x15a346c4bf0809 0x1a3e0358069009a 0x166c15186650c29 0xb341cb839b0b1e) (w 0x7b403c84548ccb 0x1a4606a82fc88ab 0xbac0f680d50cd9 0xd341da46938756)) (q (w 0xdbc07883848d2b 0x6a413e8171072a 0xd0c0ac837703ba 0xee417c83bd0b8a) (w 0x11bc26184a7076a 0x12fc25584790962 0x107c22e846108ca 0xb8c1d582a30cd6))) (q (q (w 0xb44166857e86ef 0x118614b82f8870b 0x19d2232c4b90d29 0x19ec2c9467583ea) (w 0x10fc22f866b0d06 0xeac1dc84b3096a 0x19b2259c2e3048e 0xbac2ec467b81b6)) (q (w 0x1a0e14c834d0756 0x17ba34bc5830b16 0x14c4151841f017e 0x1a5c25982e303da) (w 0x9b413382870702 0xb441cc82cd04b2 0xec11a8247073a 0x19941d983230642))))) (q (q (q (q (w 0xbbc22a40bf8752 0xc8625f848084db 0xfba191c09f0395 0xc3a1c0c1ed05de) (w 0x19cc1dc43a98722 0x1e417785dd083f 0x62c33a445583da 0x1772259c229044a)) (q (w 0x107c159466585de 0xef234bc2ef083f 0x12ac261469986ca 0x5140a482128d37) (w 0x1a7e199832a8d3b 0x121232ac65504c5 0x844159463d8c7a 0xec0e646a18b92))) (q (q (w 0xa2c1b946a38072 0xdac1b6861c8d4b 0x1aa61c7831c8d4f 0xef22e8c5d104bd) (w 0xc7c24784ab0986 0x1aae1b283ab022a 0xc62356c49b06f9 0xbbc15b46af86ca)) (q (w 0x121215bc07903da 0x18f418744858956 0x3ee1aa80fb0776 0x123a1ddc6270619) (w 0x65410546278d36 0x124231ec2250456 0x7bc07d44918942 0x7be053863a81f7)))) (q (q (q (w 0xeda245c68d0915 0x108415b463b869a 0x128424342b788ae 0x82c0b982288d1b) (w 0x82a34dc1f50cea 0x1ac6112822b0326 0x82c0c5805b02fd 0x1ac40fa86750d36)) (q (w 0x8340ca814e82ff 0x1a6e112822b0412 0x11e41c884230369 0xabc24384590cb2) (w 0xadc17780790942 0x72222cc0ff047a 0x8240a74125824a 0x128632585c8890f))) (q (q (w 0x8e01180250371 0x1ace2c583650b09 0xb04188832108b9 0xc86182824d047a) (w 0x117604884a10b8d 0xa01bc0370655 0xbbc34243e787ce 0x1ad602382628943)) (q (w 0x73235bc18d0ce9 0x83433a4127824e 0x139235cc22b0452 0x5e40e6445d88ba) (w 0xc1418d46bb8396 0x10e621d84388d7b 0xc7235fc173038d 0x8a2360c24d060a))))))) (q (q (q (q (q (q (w 0xf0a361c0e50416 0x12ac24746278c4e 0x7be0dd81ee891f 0x12ae0fc81f3029d) (w 0x1afe10686bf0451 0x16c2350c2a30d41 0xeac22a46c5849a 0x139c04885568d8f)) (q (w 0x1ae435b869a89cf 0x7d40ca822a8d37 0x1ae611e85ac8d6f 0x4a212cc23504b1) (w 0xd2c1b9412981ea 0x436079810c86e7 0x1a9233fc3970cfd 0xd0c1ad434b8696))) (q (q (w 0xd661a1835886b7 0x4621abc34306ad 0x3bc0d240ed81da 0x6961a2836e8233) (w 0x412183c347060d 0x1e41c0410581d6 0xdbe07186b0868f 0x5fa1c0c3450d4d)) (q (w 0x3ac1ed417f81c6 0xf6e1f2800281d7 0x7a001c3df0005 0x10340a1401f87d6) (w 0x50e207814287bf 0x99208cc4190231 0x112c13243e5888a 0x996226826487d7)))) (q (q (q (w 0xb5a142c44f0509 0x11ac16b440d88ce 0xb5e23482d6881f 0xc1a20cc47d060d) (w 0x12941ca430788fe 0xe562538394888b 0xa121fdc4bf07f5 0x12d400f4285897e)) (q (w 0x103625a840c803f 0x103a222c4b50889 0x10ec1fc440f88f2 0xf7e25683de87f3) (w 0xa1f2c4ad07c9 0x12bc0a14003895e 0xffe25483fe8287 0x462201c4a90805))) (q (q (w 0x12a420c41198952 0xf6e23683da8833 0x521f5c46d07d5 0x144c00a4235846a) (w 0x112e2ba80148877 0x52226c56b0029 0x15bc00a444f8ab2 0x11a62a2801488cf)) (q (w 0x52235c5770029 0x14b400a446d8ae6 0x4e009826e802b 0x9ba004c00904dd) (w 0x3c4183400f801e 0x3c6078841884df 0x112a183c4e90875 0x13dc226441989fa))))) (q (q (q (q (w 0x112e278844e8877 0x11a2226c4f908cd 0x13fc235444f89de 0x11a627d846c88cf) (w 0x116200ac4ed0029 0x4c2bd445983da 0x262db8009001e 0x3e05180990af5)) (q (w 0xfcc24283a9035d 0xd341db84bb096e 0x484195401381fe 0x132421881c28753) (w 0x11b60ba819e88d7 0x11e609e815b0219 0xc3a23ec24d0a6d 0x6bc1c484210d1a))) (q (q (w 0x11fe1a680ff0026 0x8940c58193090d 0xe3423f44878456 0x5ec03240138026) (w 0xa94327417582ea 0xa64131447f854e 0x6e407b8310894b 0xae41578071071e)) (q (w 0xfba253c5fd0b9a 0x62c0a743ef8c8e 0x45435e41938326 0x12b62f882fc8953) (w 0x72a257c1a30385 0x2a605484b5841e 0x17f42ef85cb0565 0x12fe17e847108de)))) (q (q (q (w 0x22277c2dd05f9 0x1aba004c2f305e2 0x44c0e242f1860a 0x80e10183c085e7) (w 0xee2278c3490769 0xaba1d6c1df075a 0xf0a289c231045a 0xd62296c16b02da)) (q (w 0xd661a183e5092a 0x61e0c383df082d 0x4660e981190821 0x13c20e9c16b0381) (w 0xcc18e43438686 0x5b40b486bc87cb 0x5b601883e482d3 0xef21f2c3050619))) (q (q (w 0xf021a4c349068a 0xe9c2c744178762 0x1516182816c89e3 0x1566180827d0779) (w 0x13c22b5c651076d 0x12640d244f18746 0x15ce0f4866c8adf 0x16322bac4390439)) (q (w 0x12f410e457785ca 0x191e1028412897b 0x1712327c2eb0b81 0xeac33644ad895a) (w 0x1a9621884928ca3 0x17ae17581e90bd5 0x19d2213c4270809 0xdbc0bf84b302fa)))))) (q (q (q (q (q (w 0xb8c17e417f81c6 0x6540c6814e86df 0xb8c1a683e8832b 0x17661d585d887d3) (w 0x162426d817f09a1 0x17fc15c46a789ee 0x1ac62ff82b28d5f 0x17c41de46c985fa)) (q (w 0xd4c18645f185fa 0x45c0e246cb8476 0x9f413d83188d9b 0x1ac01080688d9f) (w 0x1b4608d81c88043 0xda33ec0dd0cf9 0x173c15f4035806a 0x178a01bc2fd08de))) (q (q (w 0x170a369c2eb03da 0x1e435046a98d52 0x2fc19346d585ca 0x84433840bf864a) (w 0x93416146d78b86 0x196e32d82fc8db3 0xef2199c333017d 0xa0414246db86ce)) (q (w 0x177c2e783670492 0xa162fc83188503 0x8f431446dd8586 0x64c11046df860a) (w 0x10f4130419381c6 0x1b8611e82b884c3 0x70a371c1a10361 0x79400946e583fa)))) (q (q (q (w 0x144e17185128dcf 0xcca374c1fd07b9 0x188c0d846eb86c6 0x78c06e863e8c47) (w 0x1bb601f825e8c7f 0xad2377c0790361 0x1bc6116823100f2 0x2c2379c3f30911)) (q (w 0xbf237ac0df00a2 0x84428946f781b2 0xe5c2b4857d0cd6 0x15c2289c22f0736) (w 0x45420a457d85a6 0x8c411782bc882b 0x1bee10582208df3 0xd42311c6230569))) (q (q (w 0x68437241e783ce 0xd1e1d5834686a3 0x15f617b857d0af1 0x15a22f9c5f30785) (w 0x144c2b642c7858e 0x15e42be8571059a 0x15a60d584448a27 0x183a2b8c1210399)) (q (w 0xdca2bec1fd0756 0x6241fb417782ee 0x198c06a866886e7 0x4b412f43f785ca) (w 0x1872096c6c1049a 0x176a307c201040a 0x17c2334c2e30756 0xf9a2f8c2e30756))))) (q (q (q (q (w 0x114a372c07500f6 0x75c05c46fd85c6 0x7b432140b98196 0x35c18040cb8756) (w 0xcd41d440d78536 0x24c179810483af 0x104c20883db07fe 0xffe219821a866b)) (q (w 0xb0a190c2a30641 0x190e12686c10bf2 0x1b422b9c2eb0ae5 0x35425f46d1841a) (w 0xe7428244bf85ca 0x182e30582be8dff 0x19ba380c0e10449 0xb8c2ee466f81b6))) (q (q (w 0x1bee07086fa8bbb 0xa2e193828b04b1 0x1c0e0cd8339027d 0x1412382c3630c09) (w 0x9b227ac4f505a2 0x13d437f84eb01de 0x13ae0ec81b481df 0x141227ac24d0d01)) (q (w 0x3be0778509072e 0xaf2282c3af0889 0x14262ac827b0716 0x9ba078c23301e1) (w 0x3742f542338466 0xa0614a828084df 0x156616d82e104c9 0xad22f5c3050cb1)))) (q (q (q (w 0x5b421245698ad2 0x6bc0b581d100da 0x195c0e281310366 0x684218840b07e6) (w 0x6ba0b5c0ef022a 0xfcc0b5813102aa 0x55608a81a10816 0x5a40b884270261)) (q (w 0xf6a0b4c4a9022a 0x71400e816d00da 0x17342e981b30622 0x68420384050c42) (w 0x45407f83050a26 0x5c0aa416b81de 0x5e28981a107e6 0x5c244825b0621))) (q (q (w 0x104c0b58133002f 0x5a41828115063a 0x12a41a280ff0342 0xd1400b415581de) (w 0x45418e81330952 0xe040784017860a 0x5640b881d10822 0xd0c1da85c5077a)) (q (w 0x1754222840d098e 0x1bc2e4845f0cbe 0xa8c28981a3011a 0x744323406f81de) (w 0xd0c1da85c502b2 0x117c32f85d5098e 0x56420840f181de 0x13042588349076a)))))))) (q (q (q (q (q (q (q (w 0x74410284450946 0x103a0b4c0ef037a 0x17541a182650176 0x5a41e084c1098e) (w 0xaf4124824d0466 0xf841ed83e701e2 0x5a607785130126 0xd9c1f580bb05ad)) (q (w 0x8141ef849506ae 0x17141de815903a2 0x17542638343076a 0x117c32f842f01e2) (w 0x144c03781690b92 0x8e411f823d0546 0x8cc251406f81de 0x93404681bd07ce))) (q (q (w 0xaf415f85c5049e 0x3bc28985cf0bbe 0xee403782b28177 0x8fc05d84b108a2) (w 0x692037c2a3047a 0xa0c24c8233069a 0x7441028159072a 0xee4124824d037a)) (q (w 0x17141de8349076a 0x177c25c82bd057e 0xabc228862d0b9e 0x1be07782a300de) (w 0xa8c11e8655055d 0x1a3409683108177 0x114422b86310886 0x3c618282a30ce2)))) (q (q (q (w 0x19c415a86e50ab1 0x1bcc188412d81de 0xe4c20f41698366 0x93418c416b871a) (w 0x4f212dc305037b 0xb0216bc04b023e 0x1a940e24319849a 0x68c0e243438d82)) (q (w 0xb442d241a3811a 0x35406d84ca838b 0xd5e0d0857c8693 0xbf21c6c38b0db5) (w 0xe02138c30104e2 0x3bc001438181de 0xe56077847e8007 0xf821f3c0ef07cd))) (q (q (w 0x3bc1ed43e181de 0x1036077841287b7 0x1042141c0ef0505 0x3bc1ef441181de) (w 0x50e077814287bf 0x462209c0ef0c39 0x3bc0c3411981de 0x107e077860e830f)) (q (w 0xcd2212c0ef0dc9 0xa441c340ef81de 0xb441648598866b 0x109e168858a870f) (w 0x7fc31a80d90c05 0x31c01783e688ff 0x1dc05e8073018a 0xc04138827d04ca))))) (q (q (q (q (w 0x10cc1fd834505fa 0x15e4017c43708ee 0x18cc1e180d9043a 0x103205ec47f03fe) (w 0x94418e40c587b6 0x1bc4163856c818f 0xbc2e785fd0df2 0x2f410e8433086a)) (q (w 0xf0c06c863308fe 0x15d4264402f83fe 0xbe06c81ff005e 0x2f608283db0801) (w 0x99206cc29906f9 0xcc13d810587ce 0xbe400e824300da 0xacc15782bd0b92))) (q (q (w 0x131c2fe842f08ee 0x7615184c10986 0x876149824904b9 0x4ea128c0ff0365) (w 0x2f2012c13f004a 0x6e0d781b10036 0x2f60b2815d044d 0x1bba001c0030129)) (q (w 0x8e4082409583c6 0x89e17186f682bb 0x3fc333868d056d 0x1ba138c34d047a) (w 0x45432b406f8756 0x234049810484fb 0xb1e1d583be856f 0x6bc100815902a9)))) (q (q (q (w 0x174c31081a104fa 0x173418784050c62 0x55618280ff080e 0x4da078c23d01e1) (w 0x23415f4137883a 0xfee05080b082b3 0x173c2ef85cb0b85 0x101611e85ea8803)) (q (w 0x173c318824d0d51 0xe741a3853a880f 0xe6c2c483970b76 0x70c036801a883b) (w 0x45c0d0827d0362 0x79433081e70c76 0x13241f984310756 0x7f416384c10baa))) (q (q (w 0xb1e07b814083cf 0x4a21ac2990905 0x934178401383da 0x170c1c781bc88ff) (w 0x1814261842f091e 0x126614c82f88907 0x18ec1bd8217077d 0x12442ea849b098a)) (q (w 0xd941a6848d0c62 0xff423542178756 0xff6339867086f7 0x93435543b5876a) (w 0x126e326869888d7 0x130c1c7848f0379 0x9341b286990936 0x126e07f81ae837b)))))) (q (q (q (q (q (w 0xb1a251c23d0569 0x98e1318311007e 0xf82163c3df0929 0xf82089c4110226) (w 0x10742db43df8556 0xc6e1c4831a883b 0xf8224ac0d50601 0x8f42fd44a98126)) (q (w 0x132e03d83e0898b 0x14ee11f82490209 0x82410680f5029d 0x156620e81cb039a) (w 0x9ee13d827f06f1 0x992101c3b10405 0xf0c1e0827f075e 0x80610084168adb))) (q (q (w 0x3fc0d080f901d5 0xbb416f8448882f 0x8e4127853a8aeb 0x15f607a81c88a77) (w 0x162607c81eb036d 0x16de127804104bd 0x12ba18fc115063d 0x10740a744af811a)) (q (w 0x82e20e820a829f 0x19d213bc41d04ed 0x107431e45bb883a 0x17ae20e869a8ba7) (w 0x12aa2fdc41d0d85 0x107425944ab883a 0x121e20e84868967 0x6520bfc41d02fd)))) (q (q (q (w 0x10740c94195883a 0xdce20e83728327 0xa20ec41d0df5 0x17aa001c51300da) (w 0x17f433845eb87ae 0x84610883188c07 0xdca307c3730451 0x187611582250412)) (q (w 0x27402f80b90199 0x6c0a9821a80bf 0x93c160401b835e 0x75c23e40b98126) (w 0x1ec0014153848e 0x75e14f84ce8007 0x7860f08101035d 0x12aa10dc209029d))) (q (q (w 0xb52160c61d0d7e 0xaec156847d85ee 0x12bc0b780ec899f 0x64410540ed8346) (w 0x17ea0b7c7010456 0x7e40f981a386e6 0x86a257c3d102de 0x8fc0ae421b841a)) (q (w 0x18d6119850482bb 0x15d20a9c15306c1 0xabc03a807b07c2 0x174415e407b856a) (w 0x8cc2224361849a 0x5741f386348467 0x16aa2e8c23f047a 0x7a41d2864507fa))))) (q (q (q (q (w 0xb4c31ac53f05de 0x13b41ce85068c77 0xc642fc86c089db 0xcec145832a8bf3) (w 0x18f6169853e8517 0x17a21bec67906f9 0xab416a82a30c76 0xaba31dc39d0576)) (q (w 0x11c42f785fd02a6 0x14cc33e82e501ba 0x54e151863b0c7a 0x17be33886730d29) (w 0x16ac07485eb0b7a 0x18ee1d185c1074a 0xb5231ec0d509c9 0x17041d582ef0c76))) (q (q (w 0xaec15685650746 0x18ee276839d0546 0x1362323c2d30a65 0x21c04f803701aa) (w 0x35423b84ee8c9b 0x171426c84c7003a 0x72c29a81fb041e 0xb9429583990c2a)) (q (w 0xb4c29982e50c9a 0xa8c31d853f0a52 0xb94358401d82a6 0x1a5a0a9c2a30cfa) (w 0x14da26cc3ab03d2 0x13be34c83bd0dd6 0x15ea294c3fd0c89 0x17ba295c097013a)))) (q (q (q (w 0x14ce1d582a305de 0x15542f7c2ef00dd 0x173c2e4463b803a 0xa8c11e82b508a2) (w 0x195637485c88c9b 0x84615182110ce1 0x9822f3c63b0bcd 0x113a130c2810492)) (q (w 0xff41dc4097812e 0xd9431382f087fb 0xb8c03742f1849a 0x179e1ce85e680df) (w 0x1262313c5ff0ce1 0x43c09e463b8bfe 0x1bc323853e8cc3 0x762f3801d0a4e))) (q (q (w 0x56c14580050219 0x17e407b866082b7 0x4fa293c2a30642 0x15020adc13d02b6) (w 0xaba00ec5e7003a 0x11e409f43bb8776 0x18b41c4846488f3 0xeee1a682af0776)) (q (w 0x876140843d0439 0x179c29f83970039 0x124426385e4803b 0xdac15e84630cbe) (w 0x1bb4293425384a6 0x110c12685ad0d72 0x1196151831908c6 0xc8422f85fd0ad1))))))) (q (q (q (q (q (q (w 0xc1411e82a30632 0xad40d583108633 0x6ae2fe85cd088a 0x99407b84250dbd) (w 0xfc367810f027a 0x97c12e86c102da 0x9340d5843f091a 0x7415183050632)) (q (w 0x40c31241ab847a 0x15d413283e1084a 0x19aa132c2df05da 0xc6612486110c96) (w 0x996046809304ca 0x992190c6c70039 0x1702132c23d0546 0x1e426c45278642))) (q (q (w 0xca61b1832889b3 0x722b4c2d30a4d 0x6a26cc2a309b2 0x57200dc43907e6) (w 0x12ec03d864505be 0x23418c801b08b6 0xa8c0fe86550126 0xa2a03dc1a103ca)) (q (w 0x27404b43198242 0x191432e85c8812f 0x1bc294854c813b 0x10e617181e50546) (w 0xf8a04ec2e30139 0x191401984b70006 0x7941518219005e 0xc2c1db400385c6)))) (q (q (q (w 0x18842ea8445035e 0x70c13283fc805f 0xeac0fe802f0852 0xa8c2a5859d0342) (w 0x272017c51303ca 0x8d2001c1e50006 0x1e40a940338d46 0x54e15186d6813b)) (q (w 0x169a0d7c09d0039 0x13642b4809d813a 0x17d42e14265803a 0x4a2185c2a3047a) (w 0x4a60a0813d02e6 0x1844018801b0991 0x6841ab865503fa 0xb8c0f283ef00ea))) (q (q (w 0xf242e0401b8006 0xeea0b9c2650642 0x133c0b94357847a 0x18b425c80ca876f) (w 0xb8c15180790566 0x9942b3801d0777 0x1a4c271426582e6 0xf8e2ef87048793)) (q (w 0x129412e802d0259 0xa8c35c85ad043a 0x118c221845f0bfa 0xfd42e4402d8532) (w 0x5cc00e82a3010e 0x170c1c48284825b 0x8761b281bd049a 0xf4c2df85710b66))))) (q (q (q (q (w 0xd6c1d882c6850b 0xde41de81570a5a 0x12641b182e101b2 0x11bc26383090666) (w 0x173c32f802d093e 0x8742d9829908c6 0x1744157402d8546 0xb9417c84710bfa)) (q (w 0xaf405c808d0492 0xa6410e802d0b92 0xb60d085130546 0x16fc09682850aae) (w 0x5cc00e82a30642 0x2e61db826507a6 0x17da096c45d0aa9 0x39c26a86630536))) (q (q (w 0x1a4c272415781a2 0xacc2ff82f882e7 0x9960f186228493 0x48418c803502b5) (w 0x6aa01ac3990676 0xff42cf82ed05be 0x144c15183ab0006 0xaec01a801d03ca)) (q (w 0xcfc00e81bb034e 0xc2ce415b8a4e 0x6ec00e815b0357 0x11fa0adc5270732) (w 0xc2cf85a3042e 0xaec01a81bb003a 0x56c293801d034e 0xe640dd801d0356)))) (q (q (q (w 0x54c2b040038a4e 0x157c171803502b7 0x69c15d80030aba 0x149c1cc8569003a) (w 0xc24017801c8007 0xc2421c801c805f 0x1ec2a5402f805e 0x4ac00d85130256)) (q (w 0x15a4017801d0a26 0x1bc2a1401b8006 0x15a400d855d0006 0x15a40d785a68007) (w 0x98a001c0030ace 0x3d409d401b866a 0x13d42d9402f81e6 0xd60d382bb006a))) (q (q (w 0xfc043863709cd 0xc2c1b0846500e2 0xfe11e83090546 0xf140b283890035) (w 0x5bc11481fb0416 0x110c34684e701c2 0x114422b86a10bbe 0xd8c03c866305ca)) (q (w 0x66c01f85b3017e 0xd428582a3067e 0x6e11e82d30b4e 0x16fc00d83990b59) (w 0x169c01a8557005a 0xc05c801d05a6 0x72001c3210a4e 0x21c2b8401b80f2)))))) (q (q (q (q (q (w 0xad422885cf0b92 0xc2415183410036 0xc2d283cd047a 0xd62b885b0805b) (w 0xad4228863108fe 0x8f4151809f00f2 0x91c194403f8b7a 0x173c2ef82bd0786)) (q (w 0x48403c82b508a2 0x13940ff82f10b62 0x15942de802d007e 0xa8c2d283d1079a) (w 0x133c11e8003003a 0x8f41518264805b 0xf442b2801b0342 0x11f4001801d0b4a))) (q (q (w 0xaec156802d0aaa 0x6600c825e805b 0xc01fc39f0b55 0x1414260402d805a) (w 0x2e600d864c80f7 0x173c15e824d0069 0xa8c11e82b508a2 0x15b43354035810e)) (q (w 0x9142e785df07ce 0x254311841b0486 0x7f4049808d03c6 0xa8c01a85550342) (w 0x6c05c8579003a 0x139404885548037 0x159407484af0582 0x169405c80870036)))) (q (q (q (w 0x6e01685070006 0xd600d86d50039 0x155416082e502ad 0x183a04ac5070546) (w 0x5bc0fc81f30416 0x24427280b981c2 0x21c0d78565012a 0xc00e801b006a)) (q (w 0xc01f802d0a0e 0xb61a583328037 0xd600183970035 0x105a04ac631002d) (w 0xb4c28c415781fa 0x5be16984fa82cb 0x6ae07f823d0c11 0x1ad20d7c62705f1))) (q (q (w 0x18ec15941f38536 0x2520ffc2e50546 0xc3c24484810816 0x7fa04ac30501fe) (w 0xe4431441ff80f2 0x3fc11e81ab042f 0x576116815c8357 0x6aa116c363017d)) (q (w 0xa8c1d1853f00f2 0xfc1cb801b0a46 0xdcc09f41ab872e 0x11c417c42438c5e) (w 0xe5c2da81aa848b 0x97e2da801a8357 0x1052131c2e50d91 0xa8c1314265849a))))) (q (q (q (q (w 0xa041b386ac84c7 0x10409a4285852a 0x25e04f80968083 0x14ea09ac2310729) (w 0x2c02f422f845e 0x600080ec8017 0x5a02fc29504c1 0x9ac005401781fe)) (q (w 0x18c420480168017 0x986318831e81db 0xefa135c49f0859 0xdf418042b58636) (w 0xb0607a81cc857b 0x1aa163c5090601 0x17602e80cd0512 0x4ec01281610219))) (q (q (w 0x43611a83a8804b 0x5860ed81eb0819 0x182c1238363065d 0x8d62e785df0586) (w 0x3be07f80f901dd 0xd44374842b0c71 0x68407740f983fa 0xaa415f40ef8a26)) (q (w 0x5661558158848f 0x195a080c1010821 0x15c2102c2050222 0xa3c01e40998132) (w 0x11b201ec257065e 0x24c17942578d3a 0xa0e141856e851f 0xf6a155c21b0395)))) (q (q (q (w 0x1ce0b0807300ee 0x8a411581790955 0x32416c80cc82c3 0x1a1a02ec05b00ba) (w 0x1b02064c6c10916 0x6342554179822a 0xf741bd8638857f 0x1a3a16cc2070122)) (q (w 0x53a034c06902c6 0xe2c10e4163831e 0x904252418f837a 0x173c16341bd808a) (w 0x27c25a421d8bbe 0xb7e04684a8858f 0xb861a2825b0b5d 0x82612182090391))) (q (q (w 0xf9412e827306b1 0xf1c1e785648487 0x944039849a84e7 0xaa403d863280e7) (w 0x946168852280f7 0x1dc0298043003d 0x90a00fc1030482 0xf0c12983810476)) (q (w 0x63c12682010b96 0x10e2008481087a 0x90c11d8241056d 0x130c247825b06d6) (w 0x10f424081e10086 0x1ec0c784010836 0x9340d081fd01f2 0x8f41f44043860a))))))))) (q (q (q (q (q (q (q (q (w 0x5a41c9862880a7 0xc9203dc0ff047a 0x1924159410386e2 0x78634984da82d3) (w 0x19b211dc1fb0da5 0xfb2121c2eb03da 0x94e0f480dd05d6 0x962089c1110225)) (q (w 0x7341b882c50d46 0x65215bc3270656 0x174c2fd819583e2 0x4b42e042ed8d6e) (w 0x6ac30c412d8356 0x1632179c59905e3 0x8f41f2430b859e 0xc660d58598861f))) (q (q (w 0x82a18dc0790dc5 0x6ac2a341f983f2 0xe5c2c7431f8a92 0xc962f086048643) (w 0x18120f0c09f03c1 0x32c25885df045a 0x14bc11d81ca845b 0x16041cb858f073a)) (q (w 0xb4c2c081e105a6 0xe7429783970b1e 0x8ee0c7838483c3 0x4f416b804f0219) (w 0xba086c0990242 0x1440cf402f867e 0x340a3813b0252 0x4a60a580f501e6)))) (q (q (q (w 0x1b9c0cfc39909f9 0xb434f42d78a06 0x5e2016c14b01ea 0xffa194c27d0d4a) (w 0x604021840103ca 0x7f419484e9005e 0x84a017c50109e6 0x113c2be82c1012e)) (q (w 0x52c00680070022 0xb4421d4097829a 0x3400380110356 0x112c01780968297) (w 0xe7400a82cd09f2 0xbe0088007001a 0xcac193837104b1 0x3d401784ff066e))) (q (q (w 0x67c0068507059a 0x10c20c402f8a0e 0xc5c2808129067a 0x79c0dd82cd09f2) (w 0x54279844b012e 0x1c0068507073a 0x10e01785030022 0x10c424884c90569)) (q (w 0xc1c08a827d085a 0xd9404b81fd0086 0x341ce80150896 0xbc2818011000e) (w 0x3414540438a0e 0xe8421d409781ea 0xc1c16b850b0356 0xbc02184ff012e))))) (q (q (q (q (w 0xb3427c839d002a 0x1c008844b0a0e 0x1d4265402f801a 0x113416685068087) (w 0x1c00680110253 0x67e1688506829b 0x142c169806f09f5 0x5340cf84f70356)) (q (w 0xb8c285414d8a0e 0x10640a584f70422 0xb4c27d839905a2 0x13e400680070022) (w 0x51c2ac808703de 0x34003844f005e 0x440a6857b0022 0x8a2017c00d000e))) (q (q (w 0xbc2334147833a 0xe9c00980148297 0x440068007060e 0xb8c02982448027) (w 0x106400984f7002b 0x1c008802d012e 0x142c15d8299001a 0xdd401784ff05e2)) (q (w 0x3400380110af6 0x3400880070252 0x5614c80148027 0x1082016c6af05f1) (w 0x5ba029c41b01da 0x1c0a540138026 0x15ea04bc011001a 0x3400880070026)))) (q (q (q (w 0xc4c0d6856a800f 0x17f42e685d50946 0x5ac0da400d847a 0x1a2424d401187e2) (w 0xaba009c6210baa 0x3b62fe85cd098a 0x4ea081c2550205 0x14c24d41298336)) (q (w 0xe5c01f40538342 0xc341c783b4807f 0x52e34a84b7090a 0x14d20a6c2cd0a61) (w 0x17542ef869509de 0xeac24c847108de 0xcdc05f416b8c26 0x5ae175816a82df))) (q (q (w 0xbe20cfc29f05fd 0x6d617181ad8bae 0x4ce09981bf0781 0x5320dfc2d10a7d) (w 0x14e40df852f003a 0x764328414d8a7e 0x11441f1816e83cf 0xa8c07886710a6e)) (q (w 0xe6429a82cd0a62 0x184c0df852f05c6 0x5360a6850d0a7e 0x53429e816b0c25) (w 0x53629f86470a7e 0x1a20b5c16d0d99 0x1a60c580e300b6 0x972071c3310205)))))) (q (q (q (q (q (w 0x40e14983bd04fe 0x11220b6c29305f1 0x6fe1b585c307be 0x198a0f7c3ab0485) (w 0x11ec1f980790c92 0x15ca109c4710bfa 0x15140df424381ba 0x170c16182410552)) (q (w 0x10bc24786cb0622 0xc1426084c30b9a 0x62122c483049a 0xc415481bf0482) (w 0x170c12d82c30d96 0x173412682450d82 0x123c220842f0982 0xb8400cc3050986))) (q (q (w 0x130c2478513062e 0x1402584788063 0xcec166839d0516 0x1e0038502800b) (w 0x145a051c0a3024d 0x166a093c5150356 0x6fe2bf853104da 0x15ea120c3190b19)) (q (w 0x136a03fc07f0106 0x9a417a408385b2 0x5c4302424584ce 0x3d40b041718b8a) (w 0x5861a2828281eb 0x3b212ac3d705d9 0x74c09840ed847a 0x74e04081b88263)))) (q (q (q (w 0x18220b0c1d102c1 0x48415b41d1842e 0x96e16985c0842f 0x6cc20d85cf02b1) (w 0x19aa03ac1a100ea 0x18b415982db045e 0x6cc20d84230b9e 0x169c15185b90c12)) (q (w 0x1e403a81a104b6 0x14942e0867f0a82 0x7fc2d340758bd2 0x17020acc5bf04b6) (w 0x5660ac81ff8c2a 0xe4407384eb090d 0x7cc32c807909ae 0x110c34686150cfe))) (q (q (w 0x19c422d845707e6 0xa8c28586b905ca 0xf4c292825b0b4e 0x155c0ac83990b5a) (w 0x1d62b385c100ea 0x1d40ff825b0139 0xe2dc800300eb 0x170204ec2d10b81)) (q (w 0xb342cd4159859a 0x5720ffc58f0006 0xae415982a5054e 0x15e13c8056845f) (w 0x166a12dc2e50b1d 0x2742c7800302b2 0x5660908208813b 0x9ba0b1c19702c5))))) (q (q (q (q (w 0xd4c1c041978756 0x10dc23b821c8413 0xeac121421d8866 0xa84144800a8487) (w 0x124035806504f2 0x15c035400b80b2 0x1260a2818b02ea 0xf4c11281950451)) (q (w 0x1661cb859880af 0x4c2032c1fb0959 0x1ae08884310816 0x532088c5bb0299) (w 0xbac12d413183ee 0x172c1c6841e828b 0x65634984dc8317 0x7de2cd80030b1d))) (q (q (w 0x86a12dc2e30565 0x484114812902be 0x4a60cd83390c3a 0x164a085c10b03a5) (w 0xa6400a82490546 0xb342a4415f85c6 0x7fe16881fe83a7 0x722133c2d30b4d)) (q (w 0xd2c1d441c98242 0x5f60e4833b02fa 0x4fc013806704ad 0x2ac056803302b2) (w 0x1c0868099013e 0xa3414381c90242 0xe419d82c504b2 0x4840be832d039a)))) (q (q (q (w 0xd42a440338676 0x154416882cd0a8e 0xbbc1ab40338066 0x6ac29980028073) (w 0x74c2a983990a9a 0x19c168854680cf 0x266106812480cf 0x27e0d583a10b15)) (q (w 0x5342d182c70791 0x2ae04f85bf073a 0x171417180130981 0xc8c16881fb0b16) (w 0x16fc2b181e50b46 0x89c0098470815b 0x138c21381e505c6 0x16a40558563015a))) (q (q (w 0xe740a685210b46 0x27c2df806705a6 0x165a009c3990066 0x1302009c013059a) (w 0xe840f0409f81da 0xe3c0e840ab8356 0x8f403c807b80f6 0xb440f040ad81fe)) (q (w 0x2b603380ad021b 0x11c2092c0db03dd 0x6a424c84250466 0x57c17181b5049e) (w 0x164c14c82a306ee 0x144c18b810d0756 0x2b42c980ab0b5a 0xb3400980670732))))))) (q (q (q (q (q (q (w 0x2ae1d0812680cf 0xb3405586830a49 0xe64033851b0026 0xe740a640678066) (w 0x1462033c0670157 0xe740a6859d04e2 0x4361668590815b 0x2b605685a70356)) (q (w 0x2b409fc2d10b01 0xb4c1cc80330026 0xd1c03a401380ce 0x164409585810356) (w 0x1462019c2d1059a 0x4c19b8033042e 0xce16980ab0a96 0x1522033c2a3035d))) (q (q (w 0xe74166814d08aa 0x1d616885470756 0x155c15d82d1063d 0x1203ac1d300ea) (w 0x1603a83990242 0x79417183250c89 0x3fc04f8604815b 0xb8c056850f0abe)) (q (w 0xb1c3638194813f 0x5341cc81e1013e 0xd8c0028075073a 0x4c19b8033017e) (w 0xb341cb839b03ee 0x8f407f807a800b 0x5c40b083b88027 0x177c25c85c50c0a)))) (q (q (q (w 0x19c41aa84510c5a 0x19c1518293076a 0xc82019c2e30756 0x8b40a6406785a2) (w 0x16041cb858f073a 0x1d6168833b05a6 0x1ee03a806f0009 0x16442d0803500e9)) (q (w 0x6fa01ac07b05a6 0xab4002814d0342 0x1d401a839d0766 0x1ee1cb81f6806b) (w 0xb3403a82ad006a 0x1d62f78004806b 0xb442c082cd0b22 0x4340d5813e813f))) (q (q (w 0x52a04fc09f04ce 0x2b61d5823d069a 0xb4c04f40bf85de 0x1ac1478072813f) (w 0x684289843107e6 0x3b421f407381fe 0x35432d40ed83e6 0xab403d410d840e)) (q (w 0x6fa033c2cd00ce 0x68416882cd0766 0x1ee002839d029a 0x14542c180730991) (w 0xd8c03786050b0e 0x141ce814d02de 0x1ec168809f006a 0x140378426806b))))) (q (q (q (q (w 0x1601a807b013e 0x1d42c1834d0bb1 0xa64168807b05d6 0xe6404f8067000a) (w 0x129c0ec86fc800b 0x7a4292403585c6 0x9ec12e40678a1e 0x1d624e843f052a)) (q (w 0x1ee0d586650005 0x145a010c1630041 0x51c266409f859a 0xe02095c0d101b6) (w 0xb9c345835503be 0x7ec09585db0cda 0x93424180190b8a 0xf4c28f85110a2e))) (q (q (w 0x1428e82eb0756 0x14641cc851b059a 0x4ae1d085248033 0x149409582cd024d) (w 0xe041e240198032 0x6616980188257 0x1428e818f013d 0x89200cc0190a42)) (q (w 0x143a04fc229057e 0x19420a3c01901ba 0x1494171801900ce 0x660a382d10a2a) (w 0x532033c1070299 0x7d40a6410783e2 0x216042814c828f 0x5320a5c1b90299)))) (q (q (q (w 0x2040a6407d80fa 0x5661d3814c8103 0x5320afc3a50299 0x17a40a641098212) (w 0x8e011814c82c3 0x5320b1c4b30299 0x13c40a6416f894e 0x656353814c82fb)) (q (w 0x5320bfc17f0299 0x69c01241a98bd6 0x69e12a814c804b 0x53202bc0570299) (w 0xd40a6410b8216 0x16340028584806b 0x6be0968598829b 0x6e60a681ab0b29))) (q (q (w 0xf6a034c0690221 0xe0a020c1130082 0x1b740878363004a 0x44e0488642804b) (w 0x57a001c1ab0005 0x16f400a85ab07ee 0x57a00ac0030546 0xca0d5c0030d26)) (q (w 0x6ac2d5800306ea 0x1e40af4015802a 0x16ac22f85fd0bba 0x148c00a80f10b86) (w 0xc15182e304be 0xce3638002802b 0xe42de41ab82be 0x141c00182a30352)))))) (q (q (q (q (q (w 0x1b1201cc5ab01d2 0x1e429182b10252 0x141c1eb82ef08b2 0xa8c001823d01d2) (w 0x4c2db80428253 0x1d4291843f0aea 0xd3400d800d076a 0xe41d581290b7a)) (q (w 0xa8c0d585ab047a 0x16942bc85b50006 0x1692006c555002a 0x11c434880158596) (w 0x187c04e82ef02de 0x4440af85ab047a 0x166405385070d76 0x12fa00dc555001a))) (q (q (w 0x16940e581fb00f2 0x5a201cc0a70596 0x1662021c6210bfa 0x3600685550072) (w 0xe1201cc3cf013d 0x174a03ac599068e 0x27e1e7809f03f2 0x2ac03a80590b35)) (q (w 0x17f437040598b32 0x39607281a680eb 0x4a62e785df0c15 0x5a61ed82010819) (w 0x5920d3c2cd0a45 0x69c09385230032 0x78c320401984a2 0x59636c8598824f)))) (q (q (q (w 0x10628980410819 0xa005c0df0015 0x50400c40df80de 0x69e16685a48283) (w 0x4e4197803d02ed 0x16201ec1230e06 0x48e02c82cb034e 0xfea085c1470215)) (q (w 0x434271417781c2 0x2b42d541a78aa6 0x1640ac82cd0b1a 0x2b416685bc815b) (w 0x2b60b0815f00b2 0x2b40ac82cd0aed 0x1302056c12300b2 0x6c2e3823d006a))) (q (q (w 0xb94086801a806b 0xc3c1d682088037 0x12e42d886bd0c66 0x43c31885df0d1a) (w 0x115c316803b007a 0x1b842bd813908a2 0x52c038807d015e 0x7ec0a880670216)) (q (w 0x141c2898221083a 0xeac00d84e505ca 0xbfa01dc1590b1a 0x1c437a84d50536) (w 0x11c425b86070dc2 0xec0ec84530772 0x6c27282e5047a 0x3840ac858d0756))))) (q (q (q (q (w 0xeac00d84e50142 0x16ac0b081590b1a 0x2b40cd80ab02be 0x16aa00dc12300b2) (w 0x19ec26a403b82be 0xf61758177009a 0x171c2aa80a70d75 0x12c42ef803d09ca)) (q (w 0x76408882eb0772 0xf61d580810a0e 0x16340bb803509c9 0x16401e82c90046) (w 0x8e0b080810246 0x36c11e829b0c55 0x48c0a5807105ca 0xf602c82c90b1a))) (q (q (w 0x13604d80a50af5 0xf407b823d01d9 0xb242c682e50032 0x48c00d803b00b2) (w 0x8f40f9403d89aa 0xeac1dc84b70882 0xf40ec8131013a 0x1634172801909aa)) (q (w 0x6c01d80590592 0x804209403d8246 0x121408180fb0d96 0x10fc260838f054a) (w 0x1bf41fe8555096e 0xaac0b383ab0772 0x4c40a38111013a 0x141c2da851303b2)))) (q (q (q (w 0x187c1ec4067847a 0x26e0bf841d033a 0x64c0fd85c50139 0x141c17b809b0292) (w 0x134033816f0982 0xf411e82e50032 0x8c164858d0246 0x187c02c801b0076)) (q (w 0x139401a81608037 0xec164858d0036 0x164166812300b2 0x91429580cc8037) (w 0x6c15d80690042 0xf64088805b020e 0x4c4070850702c6 0x8e17581e68043))) (q (q (w 0xd609885c101b6 0x135401082910359 0x82c1d582eb006a 0x76409881470b82) (w 0xb52010c2f70a0e 0x63c0a6403582b2 0xeac17581a6807b 0x20c2a3405b8b46)) (q (w 0xaec0d7858c80cf 0x2ac0ac801b00d3 0x163405f85aa8107 0x56404e815f0b7a) (w 0x16aa04dc61f0156 0x6c2de858d0a66 0x168c06f8552814b 0x137c16c854a815b)))))))) (q (q (q (q (q (q (q (w 0xaec0558034815f 0xbac08640358036 0x2fe1d5855509ca 0x3361d581450cb5) (w 0x20a057c0af0035 0xd407481a901ca 0xd60a580f30136 0x20e0d780670035)) (q (w 0x6a04dc50702fd 0xb3c04d8067025a 0x20a033c2d30036 0xb3c00d82bb05a6) (w 0xa7405d803a8107 0x135407280470b7a 0x163400c82ef0a0e 0x27403382cf0106))) (q (q (w 0x6c16980350262 0xb3c0af80a48077 0xf5c01a8131013a 0x7201dc2d30076) (w 0xf54167858d0b6a 0x68a033c03b0036 0x41c0a3812d0a0e 0x17ec03440838036)) (q (w 0x20c16784f706e6 0xd408381470036 0xee01d806705a6 0x134a033c15909ed) (w 0x1a61a484df01a6 0xbac1d585d7033d 0x1834272408389a2 0xa7c06d85550042)))) (q (q (q (w 0x1354098809d05d6 0x2740ec808305a2 0x7142c040838262 0x11ac2cf40838106) (w 0xdcc00c85a5000a 0x137c2f6820b0452 0x6c2a582ef0d0a 0x1c083814703b2)) (q (w 0x27401d808306ea 0x75a04dc0350262 0x26c1d581b500de 0x2740ec801b0106) (w 0x20e01a803b0262 0x137a04dc2e30bc5 0x26e04d854b0942 0x2960ca80d50199))) (q (q (w 0x7ec04d80af02b2 0x18c073817f02c6 0x7641ba80070106 0xec01a8131013a) (w 0x29416880be800f 0x5fc0b180af03f6 0xd4098809d00ce 0x18e07380630076)) (q (w 0x67411481fb0135 0x4c404e81d900b6 0x39c003803b006a 0x14283406380c6) (w 0x5fc041c02f09fe 0x842d2406380c6 0x82c02b80ac8043 0x8404dc005012e))))) (q (q (q (q (w 0xec01a81470036 0x82052c0e1000e 0x8a40c6858b05a2 0x29403381110416) (w 0xec01a814701c2 0x8c04e4007800e 0x1c03480af0262 0x1e01a803b00c6)) (q (w 0xf62011c03b015d 0x1c01d837505a2 0x432031c0350262 0xbac2a384db0756) (w 0x177c34c854e80cf 0xeac1dc84b100de 0x1403182eb00ce 0x2740ec837507b2))) (q (q (w 0xd4003803b0262 0x2fa031c01b0046 0x274031805b07a6 0x1c01d80350262) (w 0x120c0a640238046 0xa640da405b8d66 0x51c0ec805b0136 0x1400d83ab043e)) (q (w 0x4c404e800707a6 0xec011802105a2 0x9842584023806a 0xbbc00e83b90032) (w 0xd941d5824d027e 0x141e9859f0b46 0x4c404e81d90036 0x8c2a585a1000e)))) (q (q (q (w 0x8c2d2803b006a 0x8442ce40078076 0x167c0e5808702be 0x44410d82ef0132) (w 0x51c00d84fb0b02 0x1c01a8131013a 0x16c407885aa803b 0x74175801b0156)) (q (w 0x44404c8131013a 0x64003803509da 0x7842c6401d82be 0x8c368801c8047) (w 0x1c01a84ed0222 0x4c41d5809c803b 0x1a44272403b806a 0xee425c84770042))) (q (q (w 0x27417581d90076 0x72010c0350262 0x1694010801d85a2 0x63c00d401d803a) (w 0x6a42de85b10043 0x13b401a81110132 0x1c00e82d301d2 0x3940d4812c800f)) (q (w 0x6c16986170b7a 0x84074802f000e 0x8630b8006803b 0x38406d806500ad) (w 0xeac08684db032a 0xf4c30f809d028a 0x1604017818f0c36 0x7842a3801b003a)))))) (q (q (q (q (q (w 0x7600380850042 0x1ec22885cf0b85 0x74151800700e2 0x12c00c401d8036) (w 0x15542f780028043 0x15ec00e85b10146 0x6c003807d0102 0x740038085029a)) (q (w 0x138201ac2d3005f 0x1bc348854f058e 0x1ec2fe847105de 0x6e404e858500e2) (w 0x6c00382bb010a 0x1400e80350b3e 0x18c400b4007805e 0x5e20281550902))) (q (q (w 0x16200dc347000d 0x6e00d8003059a 0x53200ec0730925 0x6c168802f8476) (w 0x6400e8178806b 0x2440128112803b 0x2e419f819b09b6 0xe642c18305003a)) (q (w 0x151c01a858b049a 0xb442c3814d03c2 0xb3402c81ff0796 0x6c0028097000e) (w 0x7ec06880bc803b 0x17140f7838304ee 0x1604241803106c6 0xcfc169819b070a)))) (q (q (q (w 0xf4c00e83b3000e 0x6c0a685830b16 0x1ac0c38040804b 0x11402381dd0816) (w 0x3240298493011a 0x4540d081790686 0xc604a835501fe 0x6201ac01b0709)) (q (w 0x85418480250062 0x5342c3801d000e 0x6c01a81e10a8e 0x741cc8582803b) (w 0x6c017401d8036 0x10d425c401b803a 0x6a00ec0cb05d6 0x4f400c401b85a2))) (q (q (w 0x17041518634804b 0xb2c16782410b32 0x8e167802305a6 0x37401180ab0b49) (w 0xbe10c80028047 0xa018c4550005 0xd14223403586de 0x1060bd80488077)) (q (w 0x62a023c0fd01dd 0xeec00140498462 0x14e0c880188097 0x6202bc1890031) (w 0x66c00c405b8332 0x19619c801880c7 0x62028c0510031 0x42400c404f809e))))) (q (q (q (q (w 0x1ae08d801880cf 0x62037c11d0031 0x47c00c40738242 0x1f609d801880f7) (w 0xba00cc1390031 0x10ec166844d049a 0x119c169846905a2 0x15ec002801b0896)) (q (w 0x20603981c6805f 0x216002801b0ac1 0x1cc11a80870399 0xeac01880aa812b) (w 0x169416885810006 0x25e02880b08063 0x86010804f005d 0x1642017c071012d))) (q (q (w 0x19dc12d40318062 0x1c617185fd0baa 0x6201800107c1 0x27a04bc0a70395) (w 0x12aa04cc08301c2 0x60c06c406b80d6 0xaec1c3409b86d2 0xb94052c58d0147)) (q (w 0xb9415d8384814f 0xe1c2c640a7814e 0x29c1668014815b 0x15741718566802b) (w 0x1ac11140a78ab6 0x1632035c083038e 0x20c0a740af868e 0x2ee041820a8173)))) (q (q (q (w 0xe205ec0830955 0x20c04f40398106 0xa6410982f88107 0x814135809a813f) (w 0xa942ef8048817f 0xbe4124823908de 0xa6404f81eb005a 0xb62da801500f2)) (q (w 0x3600680a909c9 0x16aa016c02d0aaa 0xb405240138026 0xb62b285bd0b4a) (w 0x1262e080a3015d 0xe1c18182130b19 0x78c06e80150576 0x16942de802d0532))) (q (q (w 0xe2c095402d8596 0x2d4059827500aa 0x30406182b90cc6 0x11bc1fc85fd0bbe) (w 0xa6c17d847b08e2 0x10202ac0d500f2 0x2c400c80bd0052 0x14407a80390456)) (q (w 0x5d2014c06301ce 0x13400c80bd004e 0xa407a80390456 0x6603180e700a2) (w 0x45c044823f01d5 0x70c0d982b90dc2 0x10c41f985fd0382 0x7ac0ed847b08e2))))))) (q (q (q (q (q (q (w 0x135414d805505f6 0x139406a82070032 0x16d400a82730132 0x6842b2802d0af2) (w 0x31a013c5a500f2 0x198c117838f022e 0x11c4246860702da 0x7b40658071096e)) (q (w 0x16d400a80270b82 0x4d2013c5a500f2 0xe3c0b5831d0496 0xae4331823f0472) (w 0x10a424684230c5a 0x1e40d080430636 0xfc0f685c08073 0x9c00b81150072))) (q (q (w 0x16942da8015014a 0x11c200bc5b10aaa 0xe7c17d85ab00ea 0x1a414d80a500f2) (w 0x9cc04c801909aa 0x159401685a5002a 0x2ec00480ce8033 0xd7403080b9016e)) (q (w 0x1bc028802106be 0x50407183150056 0x16ac11b815d00fa 0x5b407b82a7054a) (w 0x4412d86e10572 0x284051858d00f2 0x181c23b85c709ca 0x12c425b84b90bbe)))) (q (q (q (w 0x642e081ed0196 0x16d400a806300ca 0x262d28565005a 0x29403c839f0025) (w 0x155400b80090092 0x28c006858c8013 0xb2c2b280090376 0x78c10982fc8013)) (q (w 0x1694164858d01ba 0x2616580150012 0x22006c1e10a8d 0x9cc0354009859a) (w 0x18642e0401180c6 0x166400ac0030027 0x742de40178012 0xea00ec0170033))) (q (q (w 0x91c0b8827f08c2 0x4a423b81650586 0x12c425c85cf0bbe 0x16642bc82eb0196) (w 0x5c00e83750012 0x41008100802f 0xfcc00f85df0ca6 0x11ec238846f0862)) (q (w 0x172000c18f0cde 0x426a401d80a2 0x88405e8167003a 0xbdc04385b50af2) (w 0x139407080930b82 0x600485990122 0xf6c1bf834f0819 0xaf400f849f06d2))))) (q (q (q (q (w 0x36c0e7847108ea 0x14c26a80b90cde 0x15e40c0805b00ae 0x2c200ec2990b6a) (w 0x144005802180fe 0x177c1b481688017 0x11c423785f3003e 0x2c26a866f01b6)) (q (w 0x40fd80bb02a2 0x9042da8579003a 0x384049808d0532 0x244272839f0b56) (w 0x21c2e085990b7a 0xc02000c00905ee 0x204237820f0c7a 0x16c40008555012a))) (q (q (w 0x21c2de8299031e 0x16c2000c0090b32 0x11bc0fd80950802 0x13542aa80d70022) (w 0x26427280290122 0x15942e0800104e6 0x242cc8017010e 0x6c401784d48003)) (q (w 0xfcc23b82f90536 0xeac1dc84bb0972 0x417580e10342 0x2e2b28017010e) (w 0x163426a80510041 0x71c03d804b024a 0x3840058555041e 0x166400b80870aca)))) (q (q (q (w 0x40b980010012 0x194c10081568003 0x12c421883f30bbe 0x11a005c3b90976) (w 0x4ca008c6530402 0x106c21085df0812 0x11407e8077036e 0xba416e844905be)) (q (w 0x106c0978652803b 0x7e140805f050a 0x1dc0c281370b11 0xb7c206804501fa) (w 0x7422483eb0762 0x15e417482dd003e 0x242cc80170b6a 0x4200ec001017e))) (q (q (w 0x11bc21883f30bbe 0x2fc00e849908f6 0x5c04680010b6a 0x462de80090b32) (w 0x13942de82990929 0x6f404d80c4803b 0x177c220849f0406 0x74237847308ea)) (q (w 0x12d4272808b011e 0x16d42bc839f0b56 0x242cc855902a2 0x442aa80870b7a) (w 0x400b85650b82 0x20c32740118032 0x166404884e501c2 0x15e41d5800b0012)))))) (q (q (q (q (w 0x1704049808d0b6a 0x24427280e10106 0x52005c0090b32 0x66004859905d6) (w 0x125c0a881d50285 0x6942ac82a9081e 0x71c08784070076 0xbe40b681fb052e)) (q (w 0x11dc2e2860502e2 0xee425884b90bbe 0x15e400a83ab0032 0x242cc80870b6a) (w 0x44005855506ea 0x62b280170002 0x166400081ed0029 0x180431f40018012))) (q (q (w 0xebc082400b81ba 0x12f410e829700ee 0x78c31f800b024e 0x24c04681fd01ba) (w 0x7bc009400b81f2 0x242cc80dd0096 0xcc18540018002 0x42d280090b32)) (q (w 0x4600d855a8003 0x42009c2d10001 0x32008c00105a2 0x4400985870016) (w 0x400480590a26 0x1614132800c8017 0xb4c0184011800a 0xcc00480010016)))) (q (q (q (w 0x57c000c00900b2 0x2e00081588013 0x2aa009c00300b1 0x40b040178002) (w 0x6e000817c8033 0x1a00ec0010231 0x403340078002 0x60008022803f)) (q (w 0x180a010c2cb00b1 0x196c17e84710716 0x16ac2aa81fd05ca 0x169405680dd0012) (w 0x65c00c40238aca 0x16942b2809703f6 0xb3400385990046 0x5600a801980b2))) (q (q (w 0x8e00a82530ac9 0xdb41aa801d0889 0x12b401b806d08e2 0x98c01a85f10cd2) (w 0x2c2c682a305c6 0x16ac2da83ab060a 0x242b285550002 0x7c02780248003)) (w 0x1cc03281cd001e 0x16f42aa80010b62 0x5c0118019002a 0x3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008911877164245032),(1,8322211925),(2,2040039),(3,193),(4,229),(5,213),(6,136903425425462),(8,9187433359662752735273),(9,14362312789),(11,249),(12,1835094),(13,1015892),(16,1843286),(24,15034138720),(30,116555816558676),(66,16710942784),(78,2064508),(83,9298167936027263213632),(111,53332153114679),(169,463926293131092053),(173,69520318632479627751891008),(289,8389402689),(377,16980574422),(510,37783433323425292444385340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x90c2af81530109 0x36004800d05c6 0xe00c80030035 0xe00182430ac9) (w 0x4c008400f85a2 0xc00782430576 0x56a000c0190002 0x157c1cb855b014e)) (q (w 0xc002800f0002 0x600380090032 0xaec00080130079 0xf2002c00f0032) (w 0x4007801901be 0x3c0018019001a 0xaec0188007000a 0x5c2d540018032))) (q (q (w 0x8400040038012 0x1615d82f28003 0xa8c0f482ef07f9 0xc1d5800b0b1a) (w 0x15940008005013a 0x17000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z1566 63),Z3495,(R u1 Z9 1)⟩,⟨(R u76 Z499 76),(R u37 Z1971 37),Z3775,(R u76 Z499 76)⟩,⟨Z901,(R (R (R Z2460 u44 44) u47 47) u64 64),Z4007,Z901⟩,⟨Z1182,Z2906,Z4115,Z1182⟩⟩,⟨⟨(R u65 Z62 65),(R Z1653 u92 92),Z3568,(R u65 Z62 65)⟩,⟨(R u76 Z545 76),(R Z2058 u100 100),Z3830,(R u76 Z545 76)⟩,⟨Z971,Z2630,Z4030,Z971⟩,⟨(R u57 Z1239 57),(R u122 (R u121 Z2978 121) 122),Z4135,(R u57 Z1239 57)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1728 36),Z3654,(R u36 Z151 36)⟩,⟨(R u14 Z694 14),(R (R Z2194 u44 44) u59 59),Z3882,(R u14 Z694 14)⟩,⟨(R Z1041 u92 92),(R Z2694 u100 100),Z4048,(R Z1041 u92 92)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z4165 u60 60),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3719,(R Z349 u69 69)⟩,⟨(R u76 Z809 76),Z2340,Z3974,(R u76 Z809 76)⟩,⟨(R u85 Z1109 85),Z2804,Z4072,(R u85 Z1109 85)⟩,⟨Z1511,Z3321,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1580,Z3512,(R u65 Z23 65)⟩,⟨Z524,(R u101 Z1986 101),Z3783,Z524⟩,⟨Z923,Z2541,Z4013,Z923⟩,⟨Z1213,(R u57 Z2923 57),Z4119,Z1213⟩⟩,⟨⟨(R u65 Z69 65),(R Z1657 u92 92),Z3574,(R u65 Z69 65)⟩,⟨Z557,(R u57 Z2076 57),Z3854,Z557⟩,⟨Z988,(R Z2643 u113 113),Z4035,Z988⟩,⟨Z1294,(R u122 (R u108 Z3090 108) 122),Z4144,Z1294⟩⟩,⟨⟨(R u76 Z172 76),(R u36 Z1770 36),Z3665,(R u76 Z172 76)⟩,⟨Z771,(R u108 (R u76 Z2253 76) 108),Z3886,Z771⟩,⟨(R u85 Z1062 85),(R u37 (R u21 Z2720 21) 37),Z4055,(R u85 Z1062 85)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3302,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z403,(R u101 Z1891 101),Z3737,Z403⟩,⟨(R u76 Z822 76),(R u14 Z2344 14),Z3982,(R u76 Z822 76)⟩,⟨(R u21 Z1130 21),(R u63 Z2815 63),Z4081,(R u21 Z1130 21)⟩,⟨(R u14 Z1516 14),Z3328,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1587,Z3521,(R u65 Z31 65)⟩,⟨Z531,Z2011,Z3789,Z531⟩,⟨Z941,(R (R Z2565 u52 52) u58 58),Z4020,Z941⟩,⟨Z1219,(R u57 Z2927 57),Z4124,Z1219⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1677 1) 37),Z3579,(R u1 Z102 1)⟩,⟨(R (R u76 Z612 76) u92 92),(R Z2139 u44 44),Z3873,(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2674,Z4040,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 (R u57 Z3118 57) 63),(R Z4151 u60 60),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1775 36),Z3707,(R u76 Z184 76)⟩,⟨Z777,(R u108 (R u76 Z2265 76) 108),Z3907,Z777⟩,⟨Z1076,Z2768,Z4059,Z1076⟩,⟨(R u21 Z1449 21),Z3306,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z459,(R u37 Z1907 37),Z3759,Z459⟩,⟨(R u21 (R u1 Z849 1) 21),Z2421,Z3988,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),Z2838,Z4085,(R u21 Z1144 21)⟩,⟨Z1527,Z3337,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1609,Z3557,(R u1 Z38 1)⟩,⟨(R u76 Z541 76),(R u36 Z2028 36),Z3825,(R u76 Z541 76)⟩,⟨Z959,(R (R Z2615 u52 52) u59 59),Z4025,Z959⟩,⟨Z1225,(R u122 (R u121 Z2974 121) 122),(R Z4130 u60 60),Z1225⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1723 36),Z3619,(R u65 Z129 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z2143 u44 44) u58 58),Z3878,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1036 u92 92),Z2680,Z4044,(R Z1036 u92 92)⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z3181 u58 58) u64 64),Z4158,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z331,(R Z1813 u100 100),Z3713,Z331⟩,⟨Z787,(R u101 Z2317 101),Z3964,Z787⟩,⟨(R u21 Z1085 21),Z2777,Z4066,(R u21 Z1085 21)⟩,⟨Z1500,(R Z3311 u127 127),Z1500,Z1500⟩⟩,⟨⟨(R u14 Z478 14),(R u101 Z1935 101),Z3763,(R u14 Z478 14)⟩,⟨Z894,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3998,Z894⟩,⟨(R u85 Z1166 85),(R (R Z2880 u52 52) u64 64),(R Z4097 u60 60),(R u85 Z1166 85)⟩,⟨Z1541,Z3458,Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z1569 63),Z3501,(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z500 76),(R u37 Z1974 37),Z3776,(R u76 Z500 76)⟩,⟨Z903,(R (R Z2461 u44 44) u64 64),Z4010,Z903⟩,⟨Z1189,Z2907,Z4116,Z1189⟩⟩,⟨⟨(R u65 Z63 65),(R Z1654 u92 92),Z3569,(R u65 Z63 65)⟩,⟨(R u76 Z546 76),(R u57 Z2067 57),Z3833,(R u76 Z546 76)⟩,⟨Z972,Z2639,(R Z4031 u60 60),Z972⟩,⟨(R u57 Z1251 57),(R u122 (R u121 Z2979 121) 122),Z4137,(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z154 36),Z1729,Z3656,(R u36 Z154 36)⟩,⟨(R u14 Z697 14),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3883,(R u14 Z697 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2710 21) 37),Z4050,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z353,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3721,Z353⟩,⟨Z811,Z2341,Z3977,Z811⟩,⟨(R u85 Z1110 85),Z2806,Z4075,(R u85 Z1110 85)⟩,⟨(R u14 Z1512 14),Z3322,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1582,Z3515,(R u65 Z25 65)⟩,⟨Z525,(R u101 Z1996 101),Z3784,Z525⟩,⟨Z926,Z2548,Z4014,Z926⟩,⟨Z1216,(R u57 Z2924 57),Z4120,Z1216⟩⟩,⟨⟨Z88,(R Z1658 u92 92),Z3575,Z88⟩,⟨(R u108 (R u76 Z598 76) 108),(R u57 Z2080 57),Z3861,(R u108 (R u76 Z598 76) 108)⟩,⟨Z989,(R (R Z2644 u113 113) u123 123),Z4036,Z989⟩,⟨Z1296,(R u63 (R u57 Z3106 57) 63),(R Z4145 u60 60),Z1296⟩⟩,⟨⟨(R u76 Z175 76),(R u36 Z1771 36),Z3668,(R u76 Z175 76)⟩,⟨Z772,(R u108 (R u76 Z2256 76) 108),Z3897,Z772⟩,⟨(R u85 Z1065 85),(R u101 (R u85 Z2742 85) 101),Z4056,(R u85 Z1065 85)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3303,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z404,(R u101 Z1895 101),Z3739,Z404⟩,⟨(R u21 (R u1 Z836 1) 21),(R u14 Z2345 14),Z3983,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),(R u63 Z2823 63),Z4082,(R u21 Z1131 21)⟩,⟨(R u14 Z1517 14),Z3330,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1603 u127 127),Z3524,(R u65 Z32 65)⟩,⟨Z532,(R u36 Z2016 36),Z3792,Z532⟩,⟨Z944,(R (R Z2567 u52 52) u58 58),Z4021,Z944⟩,⟨Z1222,(R u57 Z2928 57),Z4125,Z1222⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1678 1) 37),Z3614,(R u1 Z103 1)⟩,⟨(R u14 Z621 14),(R (R Z2140 u44 44) u58 58),Z3874,(R u14 Z621 14)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2675,Z4041,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3158,Z4152,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u14 Z258 14),Z1782,Z3708,(R u14 Z258 14)⟩,⟨(R u14 Z779 14),(R u108 (R u76 Z2268 76) 108),Z3909,(R u14 Z779 14)⟩,⟨(R u21 Z1077 21),Z2770,Z4061,(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),Z3308,(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨(R u14 Z465 14),(R u37 Z1908 37),Z3760,(R u14 Z465 14)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2426,Z3991,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),(R Z2856 u127 127),Z4086,(R u85 Z1156 85)⟩,⟨Z1530,Z3339,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1628 u28 28) u64 64),Z3563,(R u1 Z43 1)⟩,⟨(R u76 Z542 76),(R u36 Z2029 36),Z3826,(R u76 Z542 76)⟩,⟨Z967,(R (R Z2616 u52 52) u59 59),Z4026,Z967⟩,⟨Z1226,(R u122 (R u121 Z2975 121) 122),Z4131,Z1226⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1724 36),Z3620,(R u65 Z130 65)⟩,⟨(R u14 Z677 14),Z2170,Z3879,(R u14 Z677 14)⟩,⟨(R Z1037 u92 92),Z2682,Z4045,(R Z1037 u92 92)⟩,⟨Z1341,(R Z3183 u58 58),Z4159,Z1341⟩⟩,⟨⟨Z334,(R u36 Z1822 36),Z3715,Z334⟩,⟨(R u14 Z792 14),Z2330,Z3970,(R u14 Z792 14)⟩,⟨(R u85 Z1103 85),Z2778,Z4068,(R u85 Z1103 85)⟩,⟨(R u14 Z1506 14),Z3317,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z479,(R u37 Z1959 37),Z3764,Z479⟩,⟨Z896,(R (R Z2457 u44 44) u47 47),Z4000,Z896⟩,⟨(R u85 Z1169 85),(R (R Z2881 u52 52) u64 64),(R Z4098 u60 60),(R u85 Z1169 85)⟩,⟨Z1553,Z3460,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1571 63),Z3508,(R u65 Z19 65)⟩,⟨(R u76 Z501 76),(R Z1983 u47 47),Z3778,(R u76 Z501 76)⟩,⟨Z906,(R u57 Z2490 57),(R Z4011 u60 60),Z906⟩,⟨Z1195,Z2910,Z4117,Z1195⟩⟩,⟨⟨(R u65 Z64 65),(R Z1655 u92 92),Z3570,(R u65 Z64 65)⟩,⟨(R u76 Z547 76),(R u57 Z2070 57),Z3835,(R u76 Z547 76)⟩,⟨Z980,(R (R Z2641 u113 113) u123 123),Z4032,Z980⟩,⟨Z1256,(R u122 (R u121 Z2981 121) 122),(R Z4138 u60 60),Z1256⟩⟩,⟨⟨(R u36 Z157 36),Z1732,Z3661,(R u36 Z157 36)⟩,⟨(R Z747 u47 47),(R u108 Z2205 108),Z3884,(R Z747 u47 47)⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2716 21) 37),Z4052,(R u85 Z1060 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z400,(R u37 (R Z1888 u5 5) 37),Z3722,Z400⟩,⟨Z813,(R u14 Z2342 14),(R Z3978 u60 60),Z813⟩,⟨(R u85 Z1111 85),(R u63 Z2811 63),(R Z4076 u60 60),(R u85 Z1111 85)⟩,⟨Z1513,Z3325,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1584,Z3517,(R u65 Z26 65)⟩,⟨Z528,(R u101 Z1997 101),Z3786,Z528⟩,⟨Z934,(R (R Z2562 u52 52) u58 58),Z4017,Z934⟩,⟨Z1217,(R u57 Z2925 57),(R Z4121 u60 60),Z1217⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1666 1) 37),Z3577,(R u1 Z92 1)⟩,⟨(R u108 (R u76 Z600 76) 108),Z2117,Z3866,(R u108 (R u76 Z600 76) 108)⟩,⟨Z992,(R Z2645 u123 123),Z4037,Z992⟩,⟨Z1305,(R u57 Z3112 57),Z4146,Z1305⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1773 36),Z3670,(R u76 Z178 76)⟩,⟨Z775,(R u108 (R u76 Z2259 76) 108),Z3900,Z775⟩,⟨(R u85 Z1069 85),Z2764,Z4057,(R u85 Z1069 85)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3304,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1896 101),Z3756,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2346,Z3984,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),(R u63 Z2824 63),Z4083,(R u21 Z1133 21)⟩,⟨(R u14 Z1519 14),Z3331,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1606,Z3525,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z533 u12 12),(R u36 Z2017 36),Z3810,(R Z533 u12 12)⟩,⟨Z945,(R Z2590 u113 113),Z4023,Z945⟩,⟨Z1223,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4126,Z1223⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1698 65) 101),Z3615,(R u65 Z117 65)⟩,⟨(R u14 Z622 14),(R (R Z2141 u44 44) u58 58),Z3875,(R u14 Z622 14)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2677,Z4042,(R (R Z1014 u28 28) u52 52)⟩,⟨(R Z1313 u58 58),(R (R Z3179 u58 58) u64 64),(R Z4156 u60 60),(R Z1313 u58 58)⟩⟩,⟨⟨(R u14 Z261 14),Z1808,Z3710,(R u14 Z261 14)⟩,⟨(R u14 Z781 14),(R u108 (R Z2270 u100 100) 108),(R Z3915 u60 60),(R u14 Z781 14)⟩,⟨(R u21 Z1078 21),Z2771,(R Z4062 u60 60),(R u21 Z1078 21)⟩,⟨(R u21 Z1461 21),Z3309,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z469,(R u37 Z1912 37),Z3761,Z469⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2429 u127 127),Z3995,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),Z2859,Z4088,(R u85 Z1157 85)⟩,⟨Z1537,Z3341,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1629 u28 28) u64 64),Z3564,(R u1 Z44 1)⟩,⟨(R u76 Z543 76),(R u36 Z2030 36),Z3827,(R u76 Z543 76)⟩,⟨Z969,(R (R Z2618 u52 52) u59 59),Z4027,Z969⟩,⟨Z1228,(R u122 (R u121 Z2976 121) 122),Z4133,Z1228⟩⟩,⟨⟨Z139,(R u36 Z1726 36),Z3652,Z139⟩,⟨(R u14 Z678 14),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3880,(R u14 Z678 14)⟩,⟨(R Z1039 u92 92),Z2688,Z4046,(R Z1039 u92 92)⟩,⟨Z1353,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z4162 u60 60),Z1353⟩⟩,⟨⟨Z335,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3716,Z335⟩,⟨(R u14 Z793 14),(R u14 Z2333 14),Z3971,(R u14 Z793 14)⟩,⟨(R u85 Z1106 85),Z2791,Z4070,(R u85 Z1106 85)⟩,⟨Z1507,Z3318,Z1507,Z1507⟩⟩,⟨⟨(R u76 Z488 76),(R u37 Z1961 37),Z3769,(R u76 Z488 76)⟩,⟨Z897,(R (R (R Z2458 u44 44) u47 47) u64 64),Z4002,Z897⟩,⟨(R u85 Z1170 85),(R (R Z2884 u52 52) u64 64),Z4099,(R u85 Z1170 85)⟩,⟨(R u63 Z1560 63),Z3488,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z1572 63),Z3509,(R u65 Z22 65)⟩,⟨Z512,(R u101 Z1985 101),Z3780,Z512⟩,⟨Z920,Z2511,(R Z4012 u60 60),Z920⟩,⟨Z1206,Z2911,Z4118,Z1206⟩⟩,⟨⟨(R u65 Z67 65),Z1656,Z3572,(R u65 Z67 65)⟩,⟨(R u76 Z548 76),(R u57 Z2074 57),Z3840,(R u76 Z548 76)⟩,⟨Z982,(R (R Z2642 u113 113) u123 123),Z4034,Z982⟩,⟨Z1288,(R u122 (R u121 Z2982 121) 122),Z4139,Z1288⟩⟩,⟨⟨(R u36 Z160 36),Z1765,Z3663,(R u36 Z160 36)⟩,⟨(R Z748 u47 47),(R u108 Z2252 108),Z3885,(R Z748 u47 47)⟩,⟨(R u85 Z1061 85),(R u37 (R u21 Z2719 21) 37),Z4054,(R u85 Z1061 85)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3301,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z401,(R u101 Z1889 101),Z3735,Z401⟩,⟨(R u76 Z820 76),Z2343,Z3979,(R u76 Z820 76)⟩,⟨Z1129,(R u63 Z2814 63),Z4077,Z1129⟩,⟨Z1515,Z3327,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1585,Z3519,(R u65 Z27 65)⟩,⟨Z530,(R u101 Z2000 101),Z3787,Z530⟩,⟨Z936,(R (R Z2563 u52 52) u58 58),Z4019,Z936⟩,⟨Z1218,(R u57 Z2926 57),Z4122,Z1218⟩⟩,⟨⟨(R u1 Z99 1),(R u37 (R u1 Z1672 1) 37),Z3578,(R u1 Z99 1)⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R Z2138 u44 44) u58 58),Z3868,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1001,(R (R Z2646 u113 113) u123 123),Z4039,Z1001⟩,⟨(R (R Z1310 u28 28) u58 58),(R u63 (R u57 Z3117 57) 63),Z4148,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z181 76),(R u36 Z1774 36),Z3680,(R u76 Z181 76)⟩,⟨Z776,(R u108 (R u76 Z2262 76) 108),Z3902,Z776⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2766,Z4058,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1447,Z3305,Z1447,Z1447⟩⟩,⟨⟨(R u1 Z411 1),(R u101 (R Z1904 u69 69) 101),Z3758,(R u1 Z411 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u14 Z2348 14),Z3986,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1140 21),Z2829,Z4084,(R u21 Z1140 21)⟩,⟨(R u14 Z1520 14),Z3333,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1608,Z3545,(R u1 Z37 1)⟩,⟨(R u76 Z539 76),(R u36 Z2022 36),Z3820,(R u76 Z539 76)⟩,⟨Z956,Z2594,Z4024,Z956⟩,⟨Z1224,(R u122 (R u121 Z2973 121) 122),Z4129,Z1224⟩⟩,⟨⟨(R u65 Z118 65),Z1712,Z3618,(R u65 Z118 65)⟩,⟨Z656,(R Z2142 u58 58),Z3876,Z656⟩,⟨(R (R Z1015 u28 28) u52 52),Z2678,Z4043,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z3180 u58 58) u64 64),(R Z4157 u60 60),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1810,Z3712,(R (R Z298 u69 69) u78 78)⟩,⟨Z786,(R Z2299 u47 47),Z3916,Z786⟩,⟨(R u21 Z1080 21),Z2776,Z4063,(R u21 Z1080 21)⟩,⟨(R u85 Z1487 85),Z3310,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u14 Z476 14),(R u101 Z1934 101),Z3762,(R u14 Z476 14)⟩,⟨Z883,Z2435,Z3996,Z883⟩,⟨(R u85 Z1159 85),Z2862,Z4090,(R u85 Z1159 85)⟩,⟨Z1539,Z3424,Z1539,Z1539⟩⟩⟩,⟨⟨⟨Z61,Z1648,Z3566,Z61⟩,⟨(R u76 Z544 76),Z2031,Z3829,(R u76 Z544 76)⟩,⟨Z970,(R (R Z2619 u52 52) u59 59),Z4028,Z970⟩,⟨Z1232,(R u122 (R u121 Z2977 121) 122),Z4134,Z1232⟩⟩,⟨⟨Z141,(R u36 Z1727 36),Z3653,Z141⟩,⟨(R u14 Z683 14),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3881,(R u14 Z683 14)⟩,⟨(R Z1040 u92 92),Z2691,(R Z4047 u60 60),(R Z1040 u92 92)⟩,⟨Z1358,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4163,Z1358⟩⟩,⟨⟨Z344,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3718,Z344⟩,⟨(R u76 Z808 76),Z2335,Z3972,(R u76 Z808 76)⟩,⟨(R u85 Z1107 85),Z2792,Z4071,(R u85 Z1107 85)⟩,⟨(R u14 Z1510 14),Z3319,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u76 Z489 76),(R u37 Z1970 37),Z3774,(R u76 Z489 76)⟩,⟨Z898,(R (R Z2459 u47 47) u64 64),Z4004,Z898⟩,⟨Z1180,(R (R Z2885 u52 52) u64 64),Z4114,Z1180⟩,⟨(R u63 Z1563 63),Z3491,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

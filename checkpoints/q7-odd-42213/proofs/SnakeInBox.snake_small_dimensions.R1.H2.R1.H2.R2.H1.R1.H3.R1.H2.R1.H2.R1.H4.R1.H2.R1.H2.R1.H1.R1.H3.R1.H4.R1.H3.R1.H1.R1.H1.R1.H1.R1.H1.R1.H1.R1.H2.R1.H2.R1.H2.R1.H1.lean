import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614297269) (lf 1941739) (lf 109963377180726)) (node (lf 113809185431687) (lf 8486466157489704943750) (lf 1720444884831944766) (lf 113809185431687)) (node (lf 120407060603027) (lf 132506252353737) (lf 3522871) (lf 120407060603027)) (node (lf 1053944579064430754) (lf 123710025162959) (lf 3391869) (lf 1053944579064430754))) (node (node (lf 10000375941) (lf 8523341879) (lf 69826572574799) (lf 126457259802696)) (node (lf 1946361877) (lf 1925327) (lf 141304291852512) (lf 1946361877)) (node (lf 303139) (lf 1540282755446358086) (lf 3539273) (lf 303139)) (node (lf 12819243183) (lf 141302345490641) (lf 15302000656) (lf 12819243183))) (node (node (lf 13355901063) (lf 811075) (lf 1657386792527724592) (lf 139653010145376)) (node (lf 84022336846697872777953286) (lf 7449731087) (lf 3178765) (lf 84022336846697872777953286)) (node (lf 56628003282983) (lf 119311441666201) (lf 3490135) (lf 56628003282983)) (node (lf 7583703057) (lf 1612345298024710182) (lf 10469228572) (lf 7583703057))) (node (node (lf 110512261111941) (lf 56630687899719) (lf 16644866228) (lf 17047683198)) (node (lf 119307280507029) (lf 53331750395977) (lf 3506473) (lf 119307280507029)) (node (lf 10920688686960707141640) (lf 1826911) (lf 3539303) (lf 10920688686960707141640)) (node (lf 169328347742228) (lf 128108608430249) (lf 12215148598) (lf 169328347742228)))) (node (node (node (lf 1204359) (lf 136901614182553) (lf 7584194605) (lf 126456051843126)) (node (lf 10035389090457605750792) (lf 1477224663142154248) (lf 141304358756543) (lf 10035389090457605750792)) (node (lf 156132597514260) (lf 8855378520966094717072) (lf 3473729) (lf 156132597514260)) (node (lf 11879686309) (lf 140202699579599) (lf 3506557) (lf 11879686309))) (node (node (lf 7231862348606289805445) (lf 69823216672799) (lf 140203907735783) (lf 139651399532616)) (node (lf 86321931657363) (lf 14027432133) (lf 3227907) (lf 86321931657363)) (node (lf 1368227) (lf 122610110881991) (lf 3342667) (lf 1368227)) (node (lf 11745419407) (lf 9445746397716005191888) (lf 10200793112) (lf 11745419407))) (node (node (lf 22541129293831) (lf 5167980613) (lf 9445818464106941382832) (lf 16107995248)) (node (lf 100615582834823) (lf 14027448463) (lf 3424537) (lf 100615582834823)) (node (lf 56628540203047) (lf 136904298930329) (lf 3318163) (lf 56628540203047)) (node (lf 132503030833297) (lf 130857454854342) (lf 139648446742556) (lf 132503030833297))) (node (node (lf 6198790635083801870468) (lf 56630687883271) (lf 1153058409375531192) (lf 6198790635083801870468)) (node (lf 119309428007063) (lf 62127843385361) (lf 3309867) (lf 119309428007063)) (node (lf 92919941079177) (lf 69825498701911) (lf 3375473) (lf 92919941079177)) (node (lf 1396149973036711958) (lf 136904835899561) (lf 2031779) (lf 1396149973036711958)))) (node (node (node (lf 872488965) (lf 12685107355) (lf 132507057627309) (lf 1867843)) (node (lf 7674638256168252850316) (lf 7969930299079227113608) (lf 140754602934462) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 6107619411) (lf 3227973) (lf 8117288054694580748428)) (node (lf 12684992677) (lf 193520556818512) (lf 3408255) (lf 12684992677))) (node (node (lf 4764917767) (lf 21475344432) (lf 140203773452463) (lf 131955757547606)) (node (lf 47830836387863) (lf 13758931085) (lf 3326211) (lf 47830836387863)) (node (lf 10773096719422698307588) (lf 999917878962077846) (lf 3424597) (lf 10773096719422698307588)) (node (lf 1450033) (lf 9445746397715736690848) (lf 109961363914776) (lf 1450033))) (node (node (lf 40134926082057) (lf 112713432342661) (lf 1007667) (lf 131956831289446)) (node (lf 118209782145159) (lf 16040845519) (lf 3178789) (lf 118209782145159)) (node (lf 100616656707719) (lf 1794139) (lf 3490145) (lf 100616656707719)) (node (lf 3557187603) (lf 132506789404901) (lf 13422362654) (lf 3557187603))) (node (node (lf 95118293082253) (lf 127007083520135) (lf 8523833435) (lf 95118293082253)) (node (lf 119309428007049) (lf 114912858284177) (lf 3473717) (lf 119309428007049)) (node (lf 8560118005452542083208) (lf 69825364451415) (lf 3539313) (lf 8560118005452542083208)) (node (lf 105015777091735) (lf 132506789159081) (lf 15302197288) (lf 105015777091735)))) (node (node (node (lf 4630683653) (lf 4228341791) (lf 1957999) (lf 17047249022)) (node (lf 10134659219) (lf 12175328519692063703106) (lf 141304358969569) (lf 10134659219)) (node (lf 88521223381137) (lf 186922480205844) (lf 3408201) (lf 88521223381137)) (node (lf 15906218125) (lf 23623114832) (lf 3539327) (lf 15906218125))) (node (node (lf 13355786375) (lf 2621488) (lf 62129856946225) (lf 126458870415456)) (node (lf 30238650327047) (lf 1695823) (lf 3514795) (lf 30238650327047)) (node (lf 6641602578041397330052) (lf 123709622509769) (lf 3359063) (lf 6641602578041397330052)) (node (lf 7583703085) (lf 1062977070777794724) (lf 126454038577176) (lf 7583703085))) (node (node (lf 110511187370119) (lf 1026932878448541828) (lf 1666398938913718322) (lf 2031723)) (node (lf 1261021641035644936) (lf 53331750412361) (lf 3309863) (lf 1261021641035644936)) (node (lf 6715398561535624495238) (lf 122060556427418) (lf 3342691) (lf 6715398561535624495238)) (node (lf 169328347856932) (lf 136905372803303) (lf 15435874334) (lf 169328347856932))) (node (node (lf 112711552966797) (lf 8486466157489772093634) (lf 3113068) (lf 112711552966797)) (node (lf 7969822186296669536392) (lf 132505178579145) (lf 3408183) (lf 7969822186296669536392)) (node (lf 1433773) (lf 69825364418591) (lf 3449251) (lf 1433773)) (node (lf 104465954168998) (lf 893035) (lf 117659824472116) (lf 104465954168998))))) (node (node (node (node (lf 1106053) (lf 101717107875993) (lf 1958123) (lf 117659958689846)) (node (lf 113261375774854) (lf 1646665) (lf 1720444884026638398) (lf 113261375774854)) (node (lf 120409073885339) (lf 123709085524113) (lf 3375425) (lf 120409073885339)) (node (lf 1417261) (lf 140202833862871) (lf 3416479) (lf 1417261))) (node (node (lf 13221601413) (lf 4228243487) (lf 62129856700463) (lf 13422649416)) (node (lf 3556974613) (lf 1053962173398220994) (lf 141304291786976) (lf 3556974613)) (node (lf 319523) (lf 1540282755446358038) (lf 3162443) (lf 319523)) (node (lf 11879702671) (lf 141302345474265) (lf 16644177936) (lf 11879702671))) (node (node (lf 13356032135) (lf 1614019) (lf 141303419363505) (lf 15436906598)) (node (lf 84023517438318590189256710) (lf 100949364644900102929432590) (lf 3457297) (lf 84023517438318590189256710)) (node (lf 30239321546759) (lf 136903762043033) (lf 3539287) (lf 30239321546759)) (node (lf 132503030849705) (lf 1612349146650951718) (lf 98966515908636) (lf 132503030849705))) (node (node (lf 92919001391241) (lf 47833655336967) (lf 17249018073) (lf 92919001391241)) (node (lf 101715631349911) (lf 62127843418185) (lf 3522857) (lf 101715631349911)) (node (lf 1333091880732508196) (lf 53332690034775) (lf 3178861) (lf 1333091880732508196)) (node (lf 1499191) (lf 136905372803301) (lf 1867811) (lf 1499191)))) (node (node (node (lf 1597575) (lf 1116994424628740264) (lf 13429734148749316948012) (lf 131953610063926)) (node (lf 97317584773257) (lf 114912455614661) (lf 140203773386943) (lf 97317584773257)) (node (lf 156132597465100) (lf 712787) (lf 3506497) (lf 156132597465100)) (node (lf 12685025453) (lf 1144036915530088654) (lf 3539325) (lf 12685025453))) (node (node (lf 1105927) (lf 140200551866551) (lf 132507192058063) (lf 123159664394326)) (node (lf 86321931657349) (lf 14832771277) (lf 3252619) (lf 86321931657349)) (node (lf 1351717) (lf 119311441649815) (lf 3359055) (lf 1351717)) (node (lf 16040452263) (lf 8302034753247350751392) (lf 92369177608216) (lf 16040452263))) (node (node (lf 40134925950983) (lf 4899512325) (lf 9445818463007429755056) (lf 2031844)) (node (lf 118207768879239) (lf 14966972615) (lf 3522841) (lf 118207768879239)) (node (lf 56628540137479) (lf 136903761928345) (lf 3375457) (lf 56628540137479)) (node (lf 1080961229026328744) (lf 130857454854310) (lf 11274616862) (lf 1080961229026328744))) (node (node (lf 15944059559941) (lf 118211393167559) (lf 1040507) (lf 15944059559941)) (node (lf 119307280490633) (lf 62128917192721) (lf 3375413) (lf 119307280490633)) (node (lf 128104447402121) (lf 53332690001951) (lf 3408241) (lf 128104447402121)) (node (lf 1396146124410372118) (lf 128108474212521) (lf 17046986878) (lf 1396146124410372118)))) (node (node (node (lf 4630585349) (lf 103916332548268) (lf 130307497500845) (lf 1867971)) (node (lf 7674638256168252850312) (lf 8560262138234951729288) (lf 1153061708313116862) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 5839151123) (lf 3293509) (lf 8117414157133615890572)) (node (lf 11611185293) (lf 23623114846) (lf 3441023) (lf 11611185293))) (node (node (lf 9597689991) (lf 2621502) (lf 8855513644349823500462) (lf 16644751446)) (node (lf 30238650327059) (lf 14832738445) (lf 3350935) (lf 30238650327059)) (node (lf 125905692598437) (lf 122060287959190) (lf 3473749) (lf 125905692598437)) (node (lf 3288719401) (lf 9445746396616225063072) (lf 117657945423896) (lf 3288719401))) (node (node (lf 79791760533807327459983364) (lf 125907571875973) (lf 811091) (lf 16644882534)) (node (lf 819738705199775878) (lf 16040714383) (lf 3227941) (lf 819738705199775878)) (node (lf 127005875314855) (lf 12765696389844703002650) (lf 3514795) (lf 127005875314855)) (node (lf 3959873587) (lf 136904835916005) (lf 14362001438) (lf 3959873587))) (node (node (lf 112710479126669) (lf 127008023109831) (lf 25502367852) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 132506252353743) (lf 3506485) (lf 6789122479188201341064)) (node (lf 8560118009301034123400) (lf 52232909938719) (lf 3359091) (lf 8560118009301034123400)) (node (lf 101717107859607) (lf 136904835670185) (lf 131952670539816) (lf 101717107859607)))) (node (node (node (lf 10000343173) (lf 8523341883) (lf 69826572574823) (lf 117661166649416)) (node (lf 84672462880915) (lf 1695949) (lf 141304358904033) (lf 84672462880915)) (node (lf 123705863938201) (lf 186922480205844) (lf 3424585) (lf 123705863938201)) (node (lf 4228259887) (lf 123710025212121) (lf 83572547584016) (lf 4228259887))) (node (node (lf 11208351879) (lf 565315) (lf 1657386792662171728) (lf 15033262176)) (node (lf 47830836371463) (lf 6376005711) (lf 3547567) (lf 47830836371463)) (node (lf 8412526040113556504708) (lf 136904298930391) (lf 3408215) (lf 8412526040113556504708)) (node (lf 3288670225) (lf 1892455) (lf 10201423896) (lf 3288670225))) (node (node (lf 84122371432581) (lf 1630279) (lf 2040037) (lf 2031851)) (node (lf 153933305790484) (lf 62127843434569) (lf 3408169) (lf 153933305790484)) (node (lf 8486285992611741450374) (lf 123709890977949) (lf 3359079) (lf 8486285992611741450374)) (node (lf 169328347856916) (lf 132506789404873) (lf 16107044894) (lf 169328347856916))) (node (node (lf 918828892453707908) (lf 7896134315035445444742) (lf 2089087) (lf 918828892453707908)) (node (lf 7969822190145161576584) (lf 132506252353741) (lf 3424567) (lf 7969822190145161576584)) (node (lf 1532077) (lf 105785658228184424664121374) (lf 3187075) (lf 1532077)) (node (lf 104465954168982) (lf 909419) (lf 15302295604) (lf 104465954168982))))) (node (node (node (node (lf 1204357) (lf 136901614297257) (lf 1941613) (lf 123157516910646)) (node (lf 10035244958226898321416) (lf 1477224663142154308) (lf 141304358887647) (lf 10035244958226898321416)) (node (lf 119859250946194) (lf 132506252353681) (lf 3408193) (lf 119859250946194)) (node (lf 3288703013) (lf 140202833862863) (lf 3441021) (lf 3288703013))) (node (node (lf 13221666949) (lf 8523341871) (lf 69826438291535) (lf 131954818023496)) (node (lf 3557007381) (lf 1679437) (lf 141303889133792) (lf 3557007381)) (node (lf 811043) (lf 1540278906820018198) (lf 3244363) (lf 811043)) (node (lf 16040468655) (lf 141302345441489) (lf 139647641436176) (lf 16040468655))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 9445818464107210014928) (lf 1867883)) (node (lf 100615582834835) (lf 14027448519) (lf 3211543) (lf 100615582834835)) (node (lf 56628540153895) (lf 136904298930377) (lf 3391835) (lf 56628540153895)) (node (lf 97318390276241) (lf 128108608413863) (lf 15302098972) (lf 97318390276241))) (node (node (lf 110511187435657) (lf 56629748359175) (lf 17249018041) (lf 110511187435657)) (node (lf 101715094462601) (lf 62128917192777) (lf 3162411) (lf 101715094462601)) (node (lf 1333091880732508168) (lf 53332690034719) (lf 3309933) (lf 1333091880732508168)) (node (lf 34638307680279) (lf 132506789388489) (lf 1867939) (lf 34638307680279)))) (node (node (node (lf 1597587) (lf 1116994424494424216) (lf 132507057823949) (lf 16644489270)) (node (lf 6493974569610265067656) (lf 119310502125705) (lf 140754603065566) (lf 6493974569610265067656)) (node (lf 121506572181645) (lf 745555) (lf 3522881) (lf 121506572181645)) (node (lf 11879686285) (lf 1843297) (lf 3359103) (lf 11879686285))) (node (node (lf 1543577607) (lf 140200551833775) (lf 140203907735759) (lf 15302574166)) (node (lf 810733704834072708) (lf 15906513101) (lf 3260675) (lf 810733704834072708)) (node (lf 29140078370853) (lf 122609976533143) (lf 3375445) (lf 29140078370853)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 98966247473176) (lf 16040583343))) (node (node (lf 22541666230281) (lf 11953832472922519257092) (lf 1007715) (lf 17047519358)) (node (lf 118209782161559) (lf 16040714439) (lf 3440925) (lf 118209782161559)) (node (lf 88858040197222780681601030) (lf 1117015867454570696) (lf 3408225) (lf 88858040197222780681601030)) (node (lf 3691421747) (lf 127558852591782) (lf 12080021534) (lf 3691421747))) (node (node (lf 9887797121271134789636) (lf 127008023060679) (lf 1007707) (lf 9887797121271134789636)) (node (lf 119309428007061) (lf 123709085573321) (lf 3391797) (lf 119309428007061)) (node (lf 6789194545579406164104) (lf 53332689936415) (lf 3457393) (lf 6789194545579406164104)) (node (lf 1396149973036613654) (lf 136905372803273) (lf 98967321215016) (lf 1396149973036613654)))) (node (node (node (lf 2483134469) (lf 1564735) (lf 1080994218401956012) (lf 2031683)) (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 140203706269886) (lf 7674638256168252833928)) (node (lf 52228882915351) (lf 22817685572) (lf 3342661) (lf 52228882915351)) (node (lf 15906218149) (lf 193520556818512) (lf 3473791) (lf 15906218149))) (node (node (lf 10134560903) (lf 21475344432) (lf 9372026984762365821102) (lf 139652339056726)) (node (lf 47830836371475) (lf 15906480269) (lf 3416479) (lf 47830836371475)) (node (lf 125905424130181) (lf 118761685827734) (lf 3490133) (lf 125905424130181)) (node (lf 62125695688745) (lf 13060772241828601151522) (lf 123155503644696) (lf 62125695688745))) (node (node (lf 84122371432583) (lf 918844288368394372) (lf 811059) (lf 139653412798566)) (node (lf 963853893275631750) (lf 8781650092566125265038) (lf 3309861) (lf 963853893275631750)) (node (lf 127004935774343) (lf 14967087323) (lf 3539297) (lf 127004935774343)) (node (lf 3691405331) (lf 128108608659657) (lf 15033171998) (lf 3691405331))) (node (node (lf 95118293049477) (lf 118211393151111) (lf 25502367852) (lf 95118293049477)) (node (lf 7969714099905612644488) (lf 123709085573265) (lf 3522869) (lf 7969714099905612644488)) (node (lf 8560118009301034107016) (lf 69825364418639) (lf 3391859) (lf 8560118009301034107016)) (node (lf 105015642742935) (lf 8855486620552901755048) (lf 16644374568) (lf 105015642742935)))) (node (node (node (lf 11074084997) (lf 4228309039) (lf 62129856897103) (lf 123158724870216)) (node (lf 1220629) (lf 1794253) (lf 141303956250849) (lf 1220629)) (node (lf 123705863938193) (lf 22817570836) (lf 3457353) (lf 123705863938193)) (node (lf 7449468967) (lf 123710025179345) (lf 100065222246416) (lf 7449468967))) (node (node (lf 13355835527) (lf 581699) (lf 1657386792662171696) (lf 131956428636256)) (node (lf 47832447049751) (lf 5302181903) (lf 3383707) (lf 47832447049751)) (node (lf 1368103) (lf 123709622509721) (lf 3424599) (lf 1368103)) (node (lf 7583703081) (lf 1612349146651181126) (lf 16644243480) (lf 7583703081))) (node (node (lf 92919001325701) (lf 47834058006599) (lf 2039989) (lf 16644964464)) (node (lf 153933305790472) (lf 62128917192783) (lf 3424553) (lf 153933305790472)) (node (lf 1384489) (lf 123709890863261) (lf 3424615) (lf 1384489)) (node (lf 1387137825643986964) (lf 132506789404841) (lf 2031646) (lf 1387137825643986964))) (node (node (lf 1171471) (lf 8486430125394151096454) (lf 1720444884832075870) (lf 1171471)) (node (lf 7969822190145161560200) (lf 123709085556881) (lf 3473719) (lf 7969822190145161560200)) (node (lf 1532079) (lf 123710025195735) (lf 3219847) (lf 1532079)) (node (lf 101167352037526) (lf 876643) (lf 16644472884) (lf 101167352037526))))) (node (node (node (node (lf 1597573) (lf 136901614297241) (lf 7584194637) (lf 15302311990)) (node (lf 10035389090457605750796) (lf 1477220814650114056) (lf 141304358887615) (lf 10035389090457605750796)) (node (lf 1286173) (lf 8855446076609906966728) (lf 3440961) (lf 1286173)) (node (lf 7315234853) (lf 140202699612375) (lf 3473789) (lf 7315234853))) (node (node (lf 13221798021) (lf 8523341855) (lf 61029808201775) (lf 16644636744)) (node (lf 3556941829) (lf 7315497029) (lf 3195139) (lf 3556941829)) (node (lf 1351843) (lf 1540282755446259734) (lf 3293515) (lf 1351843)) (node (lf 12819226791) (lf 141302345441441) (lf 85772107743256) (lf 12819226791))) (node (node (lf 1122313) (lf 1613893) (lf 9445818464107210014896) (lf 1925348)) (node (lf 118207768879251) (lf 14966989007) (lf 3277079) (lf 118207768879251)) (node (lf 56627600613383) (lf 123709622395033) (lf 3244383) (lf 56627600613383)) (node (lf 132503030833321) (lf 131407143297191) (lf 16644276252) (lf 132503030833321))) (node (node (lf 110512261243017) (lf 56630687948871) (lf 16711884985) (lf 110512261243017)) (node (lf 119307280507017) (lf 53331750363153) (lf 3244331) (lf 119307280507017)) (node (lf 1333091880732491784) (lf 53332690001999) (lf 3285391) (lf 1333091880732491784)) (node (lf 1396149973036711974) (lf 132506789388457) (lf 2031651) (lf 1396149973036711974)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 132507057823917) (lf 139650191573046)) (node (lf 7674566190327676371080) (lf 8560262142083443769540) (lf 140754603065534) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 679955) (lf 3547567) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 193520556818512) (lf 3383707) (lf 15906250925))) (node (node (lf 2617434119) (lf 21475344432) (lf 140203773452495) (lf 126458199326806)) (node (lf 1237015) (lf 14832738501) (lf 3293443) (lf 1237015)) (node (lf 29139809902597) (lf 122060287959238) (lf 3391829) (lf 29139809902597)) (node (lf 16040452239) (lf 9445746397716005126304) (lf 100065759117336) (lf 16040452239))) (node (node (lf 40134926016521) (lf 125907840344261) (lf 1007699) (lf 15435915366)) (node (lf 118209782145171) (lf 13893165199) (lf 3522845) (lf 118209782145171)) (node (lf 127005338443943) (lf 1117012018962432152) (lf 3440993) (lf 127005338443943)) (node (lf 3959857203) (lf 130857387475110) (lf 12214255646) (lf 3959857203))) (node (node (lf 86321394720901) (lf 118210990497927) (lf 1007675) (lf 86321394720901)) (node (lf 119309428072601) (lf 132505178595529) (lf 3424565) (lf 119309428072601)) (node (lf 8560118009301034123428) (lf 69825498701855) (lf 3482023) (lf 8560118009301034123428)) (node (lf 105015777091751) (lf 136905372803241) (lf 100066832859176) (lf 105015777091751)))) (node (node (node (lf 2483200005) (lf 4228341815) (lf 1067481769849749676) (lf 2031811)) (node (lf 1543675923) (lf 8560262142083443753096) (lf 141304358969585) (lf 1543675923)) (node (lf 52228882882575) (lf 22817685524) (lf 3375433) (lf 52228882882575)) (node (lf 15906349229) (lf 193520556818512) (lf 3506559) (lf 15906349229))) (node (node (lf 11208302727) (lf 21475344432) (lf 1974385) (lf 15302656096)) (node (lf 47832446984211) (lf 8707854109071898083468) (lf 3449251) (lf 47832446984211)) (node (lf 125905692565637) (lf 122060220711062) (lf 3539285) (lf 125905692565637)) (node (lf 3288703017) (lf 15638241477) (lf 15302066200) (lf 3288703017))) (node (node (lf 92919001325703) (lf 1026930679425286276) (lf 679987) (lf 16107044971)) (node (lf 1253401) (lf 1712209) (lf 3227943) (lf 1253401)) (node (lf 127005875298439) (lf 14967070875) (lf 3309923) (lf 127005875298439)) (node (lf 1482805) (lf 128108608659625) (lf 1867806) (lf 1482805))) (node (node (lf 112710479093893) (lf 127008023044231) (lf 3113082) (lf 112710479093893)) (node (lf 7969822190145161576596) (lf 123709085556937) (lf 3359031) (lf 7969822190145161576596)) (node (lf 10994736881380318609442) (lf 52232641437727) (lf 3252619) (lf 10994736881380318609442)) (node (lf 855785096552431766) (lf 9150666052579047833768) (lf 100067638165556) (lf 855785096552431766)))) (node (node (node (lf 13221568645) (lf 4228309023) (lf 62129856897071) (lf 15302459464)) (node (lf 3556941843) (lf 1794255) (lf 141304291852528) (lf 3556941843)) (node (lf 123705863905425) (lf 1761367) (lf 3490121) (lf 123705863905425)) (node (lf 11879702695) (lf 141302345490649) (lf 109960827043856) (lf 11879702695))) (node (node (lf 11208417415) (lf 680003) (lf 1657386792661942320) (lf 16644833376)) (node (lf 47832446984199) (lf 7449862223) (lf 3211529) (lf 47832446984199)) (node (lf 30239724216359) (lf 136903762043081) (lf 3473751) (lf 30239724216359)) (node (lf 62125695639569) (lf 1612349146651181094) (lf 139648178307096) (lf 62125695639569))) (node (node (lf 110511187370117) (lf 56630151028807) (lf 1876149) (lf 139654083887216)) (node (lf 101715094462613) (lf 53331750412305) (lf 3457321) (lf 101715094462613)) (node (lf 26940786663461) (lf 121510666272924) (lf 3457383) (lf 26940786663461)) (node (lf 1387137825643986964) (lf 136904835915945) (lf 17046683678) (lf 1387137825643986964))) (node (node (lf 25840603766799) (lf 8486466154191170060422) (lf 1720444884832075838) (lf 25840603766799)) (node (lf 1269787) (lf 132505178579089) (lf 3506487) (lf 1269787)) (node (lf 1925295) (lf 140202833862875) (lf 3375485) (lf 1925295)) (node (lf 104465886920854) (lf 1007723) (lf 139650057355316) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc82331c21f0465 0xd9c190466584c2 0x11ac240466784ce 0x19ae18583228cd3) (w 0x43e0c88193021d 0x646239844f0629 0x76a0c9c44f0901 0xcba336c1cd0146)) (q (w 0x163c29c466f8712 0x19ce2c784f68ce3 0x153433ac5830b01 0x19e620d847e8cef) (w 0x44408982110209 0x120422881e88cf7 0x12e42c984ff0cfb 0x19fe29e8541096e))) (q (q (w 0x7a2340c4570645 0x1a1605e8683839a 0x1632343c30b062d 0x1a2e2bf86898b1e) (w 0x11ac1bc84770902 0xc2c05e83248d1b 0xde433f83228d1f 0xcc2348c30b017a)) (q (w 0x15aa349c38104d6 0xd2430e456b8cea 0xd1c313461d8696 0x16d230ec61d0c7e) (w 0x18742de85b1068a 0x14e42c7852c8b6b 0x1a5e2c185048d2b 0x116234cc58f0a95)))) (q (q (q (w 0x13ba2b9c4bd0ae6 0x15bc29f469b8af2 0x19cc275469d8abe 0x1a861f984688d3f) (w 0x1534351c5830a5d 0x1a6634c85388d4b 0x54c1e646a78722 0x1aae2a985508d53)) (q (w 0x1abe1cb86ad8a16 0x1a5c27646b1846a 0xe5235ac22f0d67 0xcd22cbc5970d56) (w 0x15e429846b784da 0xc84227847c8d73 0xe4635283908d77 0x140a35ec2210901))) (q (q (w 0x131406046bf8b1e 0x131633985028183 0x8bc283869b03c1 0x1b061f684688d37) (w 0x15a2361c3010765 0x8da362c55b0b1e 0x152429346c7898a 0x1b260bb829909d2)) (q (w 0x1aea365c15103f9 0xcd215ec2bd0582 0x64c19042c184de 0xa4c15482948327) (w 0x1b360c481808d77 0x3a367c58309d9 0x13ca30bc5e90c2e 0x774368c5350aa6))))) (q (q (q (q (w 0xd2c31941dd8632 0xd0c30d43198682 0xe6218cc3190c4e 0x8ac0c0461b8d4a) (w 0x163635f858c8da7 0x1acc11c46bf846e 0x1b5e22b831a8dab 0x175236cc5530a69)) (q (w 0x163c2ad46db8236 0x13a627481768ab7 0xa8a36ec15303f9 0xecc1658355055e) (w 0x4041ac46df8762 0x1b8e2c686788dc3 0x1b9609481fd0bc1 0x183c06480c5001d))) (q (q (w 0x131411946e78c32 0x1ba603280f4898b 0x1af2375c45b0c59 0x15fa345c46b0d16) (w 0x11dc0f386ed8ce6 0x8c2377c46b0442 0x13140f346f1843e 0x1bd634b85808de7)) (q (w 0x27407c46f78466 0x2ac07e46f9815e 0x164c2a081928df7 0x13ec27f84b70972) (w 0x64e110836903ce 0x164c29ec5790a79 0x1af437fc3210dfb 0xda40c9845108ae)))) (q (q (q (w 0x1af62bc851a8327 0xe5c380c2890a9e 0x164c2bc84fa8e07 0x12dc28d828889f7) (w 0x1c16027859a8a37 0x427385770951 0x13762bc84dc8e0f 0x1c2625a858108ed)) (q (w 0xe64385c67708ed 0x1c3e0e681d88e1b 0xc82388c5770a49 0x160c28c471386d2) (w 0x11540f347158a5e 0x1c660e681e68e2f 0x12c238dc1a90105 0x116c2db44b18966))) (q (q (w 0x1c76338857e8967 0x13fc38fc5530a81 0x1c8e2a583928e43 0x1c8c25e85390641) (w 0x1c9611087188e47 0x11da393c0a5062d 0x12f42bf872988d6 0x14e61b483210a72)) (q (w 0xe62395c2e5072d 0x15fc23b46778cee 0xe4c35682328e5b 0x1cc622d85fa8e5f) (w 0x13ac336473388ba 0x115c0f384f7097a 0x12e4279866c897b 0x181c25e83170a6a)))))) (q (q (q (q (q (w 0x1ccc0518215027a 0x12cc1e3848f08b6 0x13de37b8476897b 0x76c359c6b30465) (w 0xe4a39ac1cd0def 0x7bc24747378e16 0x11240c784448e73 0x11a4194848c8e77)) (q (w 0x1cf60de82368653 0x1cee222873b082d 0x1bba39fc6f508e9 0x6f40b24741839a) (w 0xa2428f84b909c2 0x1c840f544e185ca 0x1d0e20484748a3f 0x132a3a2c43908e9))) (q (q (w 0x2842e144cb8976 0x170e35c85848143 0x1ae623b844f062d 0x12dc25c85850a6a) (w 0x2277c4ef09e6 0x1932254c4ab0952 0x14c418b44ab88b6 0x161422b84b7896e)) (q (w 0x1d1e277847703b6 0xab420b47498146 0x14e2156c4470892 0xa9c23944178616) (w 0x11ce22e85fa888f 0x1402271c4bb09c5 0x12ec27a45018976 0x13d638381768977)))) (q (q (q (w 0x114429cc4ef03b5 0x1d263a480a30e0f 0x139c0bb474b8966 0x1d362e1831689cf) (w 0x11e2292c5250531 0x113c23b474f8dea 0x12d42978581062a 0x15b62b7856c8ea3)) (q (w 0x11ce22d874b08e5 0x28228ec56f0a39 0x1bc08940a18146 0x1d5622884808ea7) (w 0xc9226fc56f09bd 0x15e4264451f8a3e 0x1d5e10f81ec8993 0x14ba389c30b0e25))) (q (q (w 0x88427b46978d2e 0x12e42c444f788d6 0x119623281fa8973 0x2423acc4c50e31) (w 0x114423b475b80e2 0x13b42c0875d83b6 0x141411944b5896a 0x1624279875c89db)) (q (w 0x24c03983068ebb 0xe62183c119011a 0xb9435346ad8d5a 0xda4300860b0e26) (w 0x16c04741938326 0x1d7e0de86c68e27 0x181c32482210e4a 0x96c09e81928ec3))))) (q (q (q (q (w 0x64c3a086028327 0x8a43484193827a 0x1c6410f85de8c07 0x150434785de8d23) (w 0x96c34884ff0aa6 0x1c9a2a0c6350c1e 0x14e230dc30b0c36 0x87c38c4539814a)) (q (w 0x1a46235864c8c6b 0x177c2c1821f09d9 0x1a4423b86ef0b02 0x13b622d813d039a) (w 0x1606235836f0e6d 0x1d8e30786918b9e 0x1acc0ec44ed89da 0x1d9623587368d67))) (q (q (w 0x12aa3b3c2270901 0x105c2e947698b02 0xccc2e9476b819a 0x1dac3b2836106d2) (w 0x118c27684ab0ed2 0x1bca231c47304b6 0x1d72276c1cd043e 0x1c9c05285350aa6)) (q (w 0x14f629e83208ba7 0xc2c379c36b0e45 0x1c4a3aec6eb04b6 0x844109471380de) (w 0x1dae22d85d68ed3 0x1daa2e9c30b0ba5 0x70411a475d8eba 0x154c28582388edb)))) (q (q (q (w 0x6ec11c476f8aa2 0x2bc26281ec8ee3 0x131624a82150666 0x181a3b9c0cd0665) (w 0xd0c22d8333019a 0x13161a1813d098a 0x154c27f86350bad 0x4f422d83930aa2)) (q (w 0x1194303455186c2 0xcb4244855108b6 0xf1c231875d098a 0x17e2231c73308e6) (w 0x64e12d84170326 0x4f40c985410bfd 0xb2c162848d0e76 0xd2c13d82a10536))) (q (q (w 0x1174234845b0686 0x91409481590412 0x11cc1e383c50086 0x105c316419388c6) (w 0x1234326834304b6 0xd0c1a5827b0596 0x914103846908b6 0x11cc1e383c50086)) (q (w 0x1d842fd447388c6 0x17b43a085ee898b 0x117422d82ad098a 0x5fc0cf814f027a) (w 0x118c239819302f2 0x123c25583c5078e 0x118c2398193034e 0xb2c13d414f878e))))))) (q (q (q (q (q (q (w 0x11a4194834b091a 0x8240ac417f848a 0x123c0d3817f040e 0x5fe02181290956) (w 0x76a0c9c697046d 0x1ce425e419f8d3e 0xd1431b42ad878e 0x116c24682cb04f6)) (q (w 0x91415684690652 0x53c1e383c50086 0xf1c1e2817f0956 0xab62e1831482ff) (w 0x1264194c45b0c6d 0x5fe0a7817f0956 0x11da1e2c3790ecd 0x29434384638b86))) (q (q (w 0x12f620d847c88e7 0x3521e9c3d30799 0xcba262c0050006 0xdf419745418702) (w 0x144026859e8aa3 0x1463a68476809b 0x1a74192455388d6 0x10c0fe459f8786)) (q (w 0x114c1e045c38082 0x15a62b4843e8bdb 0xc922fcc03701f5 0xc2c13086870d2a) (w 0x17fe22683bc8bf7 0x1a5616b83610761 0xec22afc56f0abd 0xd6c1d6469785e6)))) (q (q (q (w 0x17c37d469f86fa 0x1d3612d83ce8e73 0x19a23aec4190919 0x3da3b0c361042a) (w 0x11a200dc0fb0036 0xc923b3c49d07b2 0xc2c31745ed8bda 0x1b360d086cc8c5f)) (q (w 0x23bac0390799 0x55c0fe44b18962 0xc8408a81088eef 0x160c2bc853b099a) (w 0x1a32084c52f0a62 0x8b43694115844e 0x14be2c68482899b 0x7da298c3830665))) (q (q (w 0x10f2346c13d042a 0x106424a46d38836 0x1436287850c8ef3 0x13340fd477b846a) (w 0xf1437e83228efb 0xa1a37ec46b06f2 0xf6c14a428784c2 0x15e42ae477f8602)) (q (w 0x164c1bc853c8abb 0x14d425c84788a7b 0x14d61a286c08973 0xf122bcc2710efd) (w 0x1c4428843c588d6 0x1c6a288c24d0532 0x914140403b8076 0x10ce20184328503))))) (q (q (q (q (w 0x9f213cc24504f1 0x91413d427d848a 0x966121825884f7 0x95a12ac24304a9) (w 0xce434942578486 0x56609481588d27 0x9fa094c12902b5 0x100c21a415b848a)) (q (w 0x1006200841484ff 0x4ea09cc1270271 0x49c366413b824e 0x100e24e8534824f) (w 0x532205c3f90815 0x8ec12641238246 0x9361fe83b4829b 0x1b9a090c1210261))) (q (q (w 0x46438941318bd6 0xb0619f82c0876b 0x1b7a20ac0bd0ead 0x2943a344358486) (w 0xaf61ba82bc8a6b 0x2257c4af0001 0x12b400044a7894e 0x5de27281768003)) (q (w 0xa62256c5230531 0x14a414c44e58a4e 0xb0e29582c28533 0x9321a9c54506a5) (w 0x155c12645238ab2 0x11662ba8458849b 0xd4a161c58f0585 0x160c22c43538b06)))) (q (q (q (w 0x130e2b784c288b3 0x5da267c50f099d 0x15ec25641778af6 0x129e2be84a6895b) (w 0x135a269c57709a5 0x159c00044d78aee 0x143e2a485128003 0x1392257c549095d)) (q (w 0x90c00744e58a92 0x916122800e8487 0x3a289c613001d 0x34151400f8c32) (w 0x1e00382a2801b 0x148a005c00b0545 0x49412642a3824a 0x9362f28512824b))) (q (q (w 0x15e2007c5eb001d 0x73c27a451380b2 0x76c097852383a2 0x3430b452783c2) (w 0x14a632d80070016 0x90e06480c50485 0x8e4295c4b50a09 0x31430b4545814a)) (q (w 0x2f40f445498192 0x14040f44557843e 0x1c9c08485fa8ab3 0x426130830b014a) (w 0x111620682fb0889 0x159e18083f10529 0x15be1bb837309c9 0x15d6113821f0c1d)))))) (q (q (q (q (q (w 0x49a2bbc1cd0aad 0x5cc0b881f90456 0x1a12093c15307ba 0x67e10f81cd033e) (w 0xf2a2bcc67f0cd5 0x15ee1f3842902a6 0x8e22bec6d503b1 0x1b5c0ed45838e9e)) (q (w 0x1d1a2c7c6cf0d46 0x51c27a45eb8e0e 0xd941c946138282 0x19fe0de82388c33) (w 0x1b061fc83fb0879 0x1772366c419087d 0x143411c46d586de 0x1b7e0a181ea8daf))) (q (q (w 0x152c28086890cf9 0xffc23a467d8aaa 0x11bc23b46e787f2 0x1c46136832e8e0f) (w 0xf02389c4290919 0xf2238dc02f0062 0x1d1e21483db04da 0x9323a7c2190465)) (q (w 0x1d5e003800d0016 0x1dfe12d83610661 0x9123c0c42d0919 0x15942054783801a) (w 0x1dbc1c9478589ca 0x1e1e23684768edf 0x6ce0d981b709d1 0x1e2628186890901)))) (q (q (q (w 0x1b5623586d50e6d 0xcd23c5c4290791 0x12423c6c26f01a2 0x1c041cc478f899a) (w 0x132428382328e03 0x14be29782368993 0x192a3c8c25b0661 0x14042b0479388ba)) (q (w 0x1cfe39f82328ac3 0xcd23cac25b066d 0x9bc3c1479784ee 0x19cc0f4478384d6) (w 0x10242c147998a06 0x1aec12c82928b07 0xf240d581588f37 0x7c1474159879a))) (q (q (w 0x1a9418b428f852a 0x6b421946a58726 0x8da3cec491091a 0x1cea11bc46b0dc6) (w 0x89c29746e3885a 0x143c2b2452f86de 0x79a287c40b029a 0xe5a39dc21d0292)) (q (w 0xe1c197479f86da 0xf240bf83ca8f43 0xcb413d47a388f6 0xec23d2c0410596) (w 0x43403d47a785da 0x24c0c680210566 0xe413e4021811e 0x24e01b877480f7))))) (q (q (q (q (w 0xde0fe803701f1 0xc8a086c44f0645 0x1c8a0c6c3930d32 0x113c39b42b384c2) (w 0xe4c2a686a30e4e 0x1dd606683348d33 0x6323d4c2eb0881 0xb2c13e418d86d6)) (q (w 0x120a3d5c3350666 0xd407e47ad8836 0x19dc23c403581ee 0xf240a783ca8cef) (w 0xe5e1b583968f5f 0xb0a3d8c261064d 0x19c4210825d057a 0x1a741de42bd8d12))) (q (q (w 0x1ece180844a8d3b 0x18423dac3010761 0x76a308c61508b6 0x1a8c18a47b7839a) (w 0x1eee02e86fa8f73 0x8c43a2c74508fd 0x15cc28285910afe 0x90411f81cd08b2)) (q (w 0x63211fc22108d6 0xce41d447bd817a 0xc141d747bf8602 0x1de03b867a8f83) (w 0x124e21683850925 0x4823e1c0a503b5 0x15642a147c589a6 0xccc16583348ab3)))) (q (q (q (w 0x1e663cc82328597 0x1f260e687c7843e 0xcca3e5c22108fd 0x4123e6c32f0082) (w 0x9d4198435786ae 0x1f3e08d83ac84eb 0x1f460e6822103d1 0x9d23e9c2f70755)) (q (w 0x66420042758196 0x1f5e1bf83588fab 0x10fa3ecc05f0521 0x141a3edc1c105d2) (w 0x6f421f47dd8d7a 0xbfc03980948fbf 0xbbe177844885ff 0xcba224c12b0771))) (q (q (w 0x8540ff47e184fa 0x7fc09e81648fc7 0x1f9e18082968fcb 0x4d43f4c15302e1) (w 0x32402c80fa8fd7 0xde06480368fdb 0x1c4a36bc1bd0dad 0x6ec0b347ef8936)) (q (w 0x7c01280f882cf 0x1fc601c8774803f 0x1ada3f9c21503f5 0x19c07d47f58682) (w 0x40404d47f7868e 0xa6c17986e28203 0x25c27a46e38936 0x79c39d81eb042e)))))))) (q (q (q (q (q (q (q (w 0x6960d2827e89eb 0xef41e0819d0245 0x27c05384b08247 0xbb417b800a833b) (w 0x148e29181da8ff3 0x1fee066833d0661 0x4823fec3d70d51 0x12bc26980bf0dbe)) (q (w 0x11e23ffc4e909ce 0xb4c2194187830e 0x61c0ec41af835e 0x84a0c3c6750d9e) (w 0x19aa0bec17902fa 0x1a1405e84ff0e3e 0x2006281823085a7 0x36a363c21f0d8d))) (q (q (w 0xda423e40db8992 0xb9c1cc44c988d6 0xf2c166827a9007 0xbbe21682ee900b) (w 0x11a2216c4290f45 0x116c2f348078692 0xd1c36145e38bc6 0x1b0e03380f48bcf)) (q (w 0x8ca163c2c70765 0xf642164809844e 0x202e2c58728885b 0x1ada406c25b0525) (w 0x12240fd46b7818e 0x90409244898666 0x90612082a2824b 0x1ada151c2b50fa9)))) (q (q (q (w 0xd1c28942b58682 0x1ade00487aa8a27 0x160a150c2a10dc5 0xdd415e45838372) (w 0x943cd42bd85b6 0x1c142d840258526 0xe14246404d809a 0x12ec0ec45b1885e)) (q (w 0x12c412085728dc7 0x98c13080b703ca 0x1a2419083230cd2 0x1cb42f186110ce2) (w 0xc520f2c30b0496 0x79618581e508c6 0x142120c49b0f81 0xefa028c45108ae))) (q (q (w 0x9841de43238e2e 0x115e3238756877b 0x118e02b815102e1 0x2600480030159) (w 0x7aa056c2610649 0xc520eac0b703aa 0x111e33a86a3088e 0xeba163c2c70759)) (q (w 0x30a382c2fb06ba 0x30e0f481e7005e 0x11f22a8c26d0aa1 0x149a238c47106e2) (w 0x178c30945278bc6 0x62f180008c27 0x12c2253c5e3094d 0x178c25444b18bc6))))) (q (q (q (q (w 0x12be2f184ae8953 0x139a274c5e309d1 0x178c0bb44e78bc6 0x1b262f186c882ef) (w 0x13d20d9c5e30365 0x178c29144f58bc6 0x6762f1819c8a47 0x5ca2f1c5e30ffd)) (q (w 0x190a38bc05702a2 0x185a1f4c3df07d2 0x13a2396c0a90156 0x9941e04757895e) (w 0x1eae0ce82988f37 0x1f0609084af09a9 0x168c08c806301f5 0x10fa3eac5c70b7a))) (q (q (w 0x15c07d47ff85ca 0x203e3dd85490c2e 0xcca408c4b10531 0x740b74813819e) (w 0x65c089401d82e6 0x5c3e041978332 0xee20ccc1d903b6 0x129c06047c1826e)) (q (w 0x55413b83cc8183 0x1ba61a086e8902b 0x205e1b383630a49 0x204240cc4cd0929) (w 0x4f43a6481b8492 0x20761e883ca8e9b 0x79240fc0cd03f9 0x3f20f2c46b06d2)))) (q (q (q (w 0x1c6204cc0fb0132 0x11ac33c4821828a 0xf0e3c883c29047 0xa123c8c4090d91) (w 0x2ac079482584c2 0x17e601f85f8904f 0x3d405580a90489 0x116c32348298232)) (q (w 0x1f863e687e08c8f 0x17b613480bf0bd9 0x3d2415c77b0ae1 0x1b2203dc33500f6) (w 0x6f4400482d883e 0x7a404b81989003 0x52c0e6882103b6 0x140423587250e86))) (q (q (w 0x164433a85990976 0x13622c8c2211046 0x1b141de44d9895e 0x20be37f84bc8d8b) (w 0x164c229855d0779 0x98420d84bd105e 0xf601e827c905f 0xc820e9c1d303cd)) (q (w 0xc46130831106e2 0x8e22b1c1770ac5 0x191c32d48318366 0x196e18183aa8c8f) (w 0x50e27381430951 0x8c2419c46b0979 0x86c27441b98372 0x17fc33c4835844a)))))) (q (q (q (q (q (w 0x111e18584468bff 0xefa33cc33d0ee5 0x106c25e8837889a 0x209e02e8826897b) (w 0xdac05e86810aad 0x20e605f84a88d03 0x57e118815f0e31 0x131a2f6c14b0bd9)) (q (w 0x12a2000c0c30002 0xaec21f40c3814e 0x10ec32b42bb857e 0x11060e08440857f) (w 0xa62263c0a30b99 0xdc41ba846b088e 0x92c12e88108b9b 0x12f434687ac84bb))) (q (q (w 0x1a360ab83cc897b 0xffe1ff83fd0ae5 0x1e2a2b9c12d03c1 0x46c2f3478b87a2) (w 0x86411184e68bcf 0x924131825c9077 0xc9405d819c84bb 0xc2c124825d0532)) (q (w 0xd1c3da483d813e 0x2076214881c907f 0x602420c1bb0b35 0x191c21a41818c8e) (w 0x133632384cc886b 0x49a3bec6470ef9 0x191c00341278c8e 0x2e323800a800f)))) (q (q (q (w 0x1e0a006c6470019 0x191c3c747838c8e 0x1fe632387f88f1f 0x302323c6471031) (w 0x13a2060c611012e 0xfc43f344e9843a 0x103c1dc481980ce 0x10f2421c3e70266)) (q (w 0x28c2d7443d8ada 0x131c2d445f78bee 0x48e38d8122898f 0x1b0a38dc45103b1) (w 0x61411846c3868e 0x11da0c2c1d90332 0x19c2b3471b8e36 0x98c1924567868e))) (q (q (w 0x20661a38818908b 0x2842d380a50b59 0x3a440683248143 0x1b6c2e040e9815e) (w 0x16b626681f88b4f 0x1706033834701f1 0x2112268c4d10241 0x29c06046db8176)) (q (w 0x2036166848c8183 0xd4a422c0a901ed 0x10643ed435388da 0x10fe20f843e908f) (w 0x8c240dc24b1035 0x1d0c41a847f0872 0xeba21cc46b08ea 0x46c361474385e6))))) (q (q (q (q (w 0x4e00984d8906b 0x13661ef88050799 0x17f2402c3450d41 0xd2407b47318e62) (w 0x117c32548498236 0xdac2ee484b88ba 0x212e4258730909b 0x1bf2427c2e5072d)) (q (w 0x4542ee40b18162 0x1b2e365861690a3 0x14a21e2c53d0789 0xbf4294453d86b6) (w 0xd74294485385ea 0x177242ac38506fe 0x1ef42ee4857831a 0x216e18283b290b3))) (q (q (w 0xfbc42ec49d08d1 0x1c8c1b585d690bf 0x175a431c26110c3 0x180c2ed48658f7a) (w 0x1e46203879090cf 0x62426c80030275 0x3209dc17102e6 0x1d92434c35b06ba)) (q (w 0x1d4014476586d2 0x217e1a4885e8053 0x14a229ec35d0a79 0x1a82435c37f070a) (w 0x1d242de486d8696 0x21c6428866090df 0x2742ee819f0c19 0x1eec07d80fd0a92)))) (q (q (q (w 0xe3430e80670236 0x12e4393461d8c4e 0x21ce3a4884a8973 0xa0243ac09d0bd5) (w 0xa4e1498297058a 0x126432681150bad 0x1c2429d48778c96 0x44a43cc30b015a)) (q (w 0x191c0b680750316 0xef41e08419027a 0xe7c23b8261089a 0x46c055880f0746) (w 0x19d42af87270b8e 0x4d429d853f0d46 0x152406280ad00ba 0x212c2f4830b015e))) (q (q (w 0x5ac0fe439f8ca6 0x2a4365464781e6 0xe9c32386cb8156 0x46c422880e874f) (w 0xe7c08485c7074e 0x177442583d70ca6 0x1743f543a78c4e 0xe9c3138549073e)) (q (w 0x191e36580f2873f 0xa2410a877b0a41 0x70417481fb0a43 0x1b2e02380630b46) (w 0x4242e3811b0c8e 0x1dee31385dd04c2 0x1ff43f4825b0d95 0x1df4099877b0ca6))))))) (q (q (q (q (q (q (w 0x17a431383a7073e 0xe7e24d865d1096 0x6c4269883b0469 0x4ac00a81750242) (w 0x143426781df0216 0x14dc02884ef0812 0x171c05287270972 0xa0c03383eb0c3a)) (q (w 0x57418585dd073e 0x5624d865d1096 0x21ba1cfc42f04f5 0x21dc4288661002a) (w 0xbdc29440159096 0x54101886e874f 0x1b6c0c240159096 0x19cc367871f0a06))) (q (q (w 0x87c04f84f909fe 0x734185819f0aae 0x1c1c10e85e28973 0x19d40c381e903b2) (w 0x150c29d85010976 0x12ec0c2477b839a 0x12e42ee41858a1a 0x18540ae86270fd7)) (q (w 0x672407c84b0c1a 0x13940ed81250bda 0x1164223855f0e3e 0xdd41b886cf0b9a) (w 0x15e427c84fd09fe 0xc2c235822103d2 0x13540904125839a 0x76433581b90ade)))) (q (q (q (w 0x19cc367871f0a06 0x155c10f84f909fe 0x18540ae80a70bba 0x6e632e80af039a) (w 0x3a423c82470559 0x1874033877b080e 0x16f404f80a70372 0x126c32e87490bd6)) (q (w 0xc2c05781250cc2 0x73429c85c70c2a 0xfac141884b0c1a 0x3a643b8015101e) (w 0x171c08d88750d85 0x1a1a092c1cd0a72 0x28c33684f30db2 0x203c07481250b7a))) (q (q (w 0x5642580150c1a 0x16a2074c15309b1 0x21da092c0af0dfa 0xa4a00ac01508b6) (w 0x32409a82530fd2 0x19c1f582030a92 0x29441a85c68527 0x2bc42b42ad813a)) (q (w 0x75c23044478616 0xa1c31344599096 0x1d4402380670a32 0x210c099824702ea) (w 0x15ec3be8653038e 0xa1e1f385e90406 0x135630a815d0fd5 0xa1c26cc8590c19))))) (q (q (q (q (w 0x1d242de8459088e 0xc2c252863f0942 0x19aa22cc0151096 0x12861b487290e3a) (w 0x18dc185818d0bad 0x12da252c015015e 0x1ca401885850182 0xc618584170b02)) (q (w 0xda425087290d16 0xda61f9861e8183 0x1b7420bc8630c85 0x218225bc2090616) (w 0x19c07c802504b6 0x12dc1b4861f0696 0x9631b82090616 0x18dc18588650c0d))) (q (q (w 0x116400a84a5004a 0x9601884a0802b 0x54018c7490b6d 0x170c12240159096) (w 0x128636887c286d3 0x5622c845b0029 0x1fa222cc21f05a5 0xb3c14844a587ae)) (q (w 0x13ce2b1840a896f 0x158e17286a70cc9 0x984332844d0d39 0x1d433d456f905e) (w 0x1234266837f0736 0x10641de4075891e 0x157c43c844d00ea 0x14fc08d80ab0f76)))) (q (q (q (w 0x194c08480ad0b8e 0xc2c3258135094a 0x2bc10185e91096 0x152402e85dd018a) (w 0x189c149864a80eb 0x5418f80750b6a 0x16f442886610c7e 0x1c5c1f3864a80eb)) (q (w 0x209c07980a90c2e 0x194c08485c70236 0x17a43be81c7024e 0xbec12a42938406) (w 0x192c20788430896 0xa4c02e81fd02d6 0x17742f4877d038e 0x191a149c2830406))) (q (q (w 0x194c08485c70236 0x4cc2ee8203094a 0x98436e8652891f 0x212c325848f0d96) (w 0x197410185e90efa 0x2144330884b0526 0xa02149c0150c7e 0x159c09382ef85de)) (q (w 0x19c10181c707e2 0x77c3e2883a824f 0x19740e08051046a 0x133c085806b024e) (w 0x168c29b850d0976 0x171c004811f0e4e 0x18743fb85c1055a 0x60c2ee82930c4e)))))) (q (q (q (q (q (w 0xc7c10180750efa 0x540eb815d0616 0x198431f884b0bd2 0xc52035c5bd10a2) (w 0xdcc351871f107a 0xb4c27c84ff06ee 0xc2c0cf821f0d0a 0x185442580758bba)) (q (w 0x1284393410b8c1a 0x10d440c4127839a 0x11e211ac3010ace 0x101c10f86850dda) (w 0x19742f581b90bba 0x42c2da8627046a 0x49c2e3811b002a 0xc2c425806b0c1a))) (q (q (w 0x1d2085c5bd0c7e 0x212c035860d0c2a 0xab40cf85dc80eb 0x183408580750c4e) (w 0x16f4425863f00d6 0x19840f2802480d7 0x1d6143864a804b 0x212c03a84d50c19)) (q (w 0x12a441d4075888e 0x1ac405a80bb0496 0x15341b5818d0ea2 0x60c0e083990bba) (w 0xc2c101877d0faa 0xd342de85e90c2a 0xb9418f838d0506 0xb9430d84d90cba)))) (q (q (q (w 0x111c01280750cba 0x962de884b0616 0x118203ac0c10cc1 0x75c18584d9050e) (w 0x532060c4471096 0x29c0ce84070a2a 0x19d43a8831708f2 0x6342a680bb0d46)) (q (w 0x42e185836b0726 0x3040a6c65d0bba 0x16f4035802500ea 0x212c3a4884b0c2a) (w 0x1ae1c88316804b 0x175a03ac20910bd 0x1ed2058c30b0162 0x32412640c1868a))) (q (q (w 0x7f20dcc0fb0132 0x15c0b5824d018a 0x171408d87bb0372 0x116c2eb83e90212) (w 0x187c102834908d2 0x16dc22d8205100a 0x54012884b08b6 0x181c25c85d68373)) (q (w 0x2014425815d0c3e 0x9400a820908b6 0x8d6259802483cb 0x8d2143c19f0b51) (w 0x6e60dc861103ca 0x79634787210aad 0x6e642587490371 0x54c07480930275))))) (q (q (q (q (w 0x181a049c3df040a 0x116c049413b88b6 0x21b430f84170127 0xc2c18f86370b6e) (w 0x116c102884b03ae 0x174200ac015004a 0x6e400a42358216 0x1dac012401590e6)) (q (w 0xca409d830b0f7a 0x116c30f4025804a 0x540dc80248527 0x1824216860e802b) (w 0x1aa41468172804b 0x99c40841b982a6 0x156433542ad84d2 0x52c134851e85a7))) (q (q (w 0x85c10e875684d3 0xfa610b84e88723 0x1b7220bc2270f59 0xd241d84447840a) (w 0x123e20d856e88c3 0x1722250c36b0bb1 0x2fc13444a5814a 0xf641f1864284d3)) (q (w 0x133e181859c8973 0xb4a26ac23b1035 0x73405e83790452 0x136602c861685a7) (w 0x136201fc03f0799 0x40c1ac44d980be 0x13a62c6875486b3 0x1fb400781311089)))) (q (q (q (w 0x1a92098c60f0e72 0x106c21e44ff8616 0xd2408d83b2887b 0x1b04362864e8a2b) (w 0x15a21fec3fb07fa 0xaf616d82bd0842 0x8e2210c41d1059 0x4b40ec45378d5e)) (q (w 0x156605587528aaf 0x76a274c4e90ded 0x159e0e682210d6a 0x15422b4c0550c2d) (w 0xe1c19b45518672 0x118e1018462866f 0x1442060c49d0181 0x8f412e423b8476))) (q (q (w 0x6e61f081b884bb 0xab2288c3f90f21 0xfec210423d847a 0x64e10a8192855b) (w 0x521a5c34b08d1 0x9541dc44218b76 0xb4e16985a88adf 0x1a2bcc209100d)) (q (w 0xf022bdc2f705da 0xe143d343c18ac2 0x13a627482328ac3 0xbac2cec6ad0ed9) (w 0x16ee02d80f48b6b 0x9522dac5b50b45 0x1df2145c28b0552 0x54c2d645c18406))))))))) (q (q (q (q (q (q (q (q (w 0x17b608d80088b9b 0x1aa230dc13d03f9 0x3a61ef80e90082 0xa5a0d0c1a10301) (w 0x89c274461d85ee 0x191e26681fe89d3 0x178a335c15703ed 0x4b40b045e3825a)) (q (w 0x18440e685e282c3 0x19b6370800c8bc7 0x14de17281bd0a6d 0x1b7a184c3090755) (w 0x19c434040bf817e 0x114c1e046818ce6 0x1c4a0f5c51f03d6 0xe141d843c186fe))) (q (q (w 0x1a1616c84e48a3f 0x152a0b3c04f02cd 0x113c24746818d02 0x106c238448f905e) (w 0x1a2e05b883888e3 0xafe1fc83fb057d 0xe5a1fdc11d0cb5 0x3343fa465b8d02)) (q (w 0x195c17282be8d03 0x195e1a18334857f 0xe0c23481f10921 0x116c322468f8676) (w 0x8541b084828d3b 0x50a352c1f70666 0x162c3a2413f827e 0x159c27584bb0d12)))) (q (q (q (w 0x50e23581cd03b6 0x772205c2a70815 0x9f20eec12f0496 0x20c04645678f9a) (w 0xce41c087a68d4f 0x10bc13983c88d5b 0x66620481988d5f 0x2072273c70709cd)) (q (w 0x26a021c78b0086 0x116c126409b819e 0x24e22e80928d63 0x53e32b814f03f9) (w 0x17e232bc3490ecd 0x69c09480370bda 0xd2403a81fb03fa 0x6f411b4037840e))) (q (q (w 0x8141ef87e88bdb 0xd2e1f6834a8bf3 0xd2a2f2c45b0bc9 0x17942f446b5892e) (w 0x1b061ae87d28bcb 0x73404f80a70001 0x30e04f80c28003 0x3f2162c2c504f9)) (q (w 0x20ac3ff46c3813a 0x92420381908d8b 0x14be20d852e8323 0x185a365c1cd0f31) (w 0xdf43e646d18d62 0x1bb622783248dbf 0x1c5e06b845f0419 0x1c5c31986590029))))) (q (q (q (q (w 0xc5438a88248e2f 0x1c35847158616 0xdfc17b87f9001a 0x12641d682c70766) (w 0x1bd433f46b1868a 0x1c6a38fc4790e3b 0x1440ef471b8cea 0x1b3c38d41df89de)) (q (w 0x1c6e170839889df 0xb2604a82c90119 0x1b120b1c1bd02c5 0x9840f546c5837a) (w 0xb441974721828a 0xfc0ac42d18792 0xf261398540807f 0x11e21bec37d0665))) (q (q (w 0x1da408945418812 0x1e1c29247458222 0xb8e25482db05c6 0xf8e24e83e308d1) (w 0x14c2087c10f0271 0x9ac003468f8d1e 0xd7403b426b8f06 0x2ac07a4077853a)) (q (w 0x1d5635f84808ea7 0xda3abc11f10b5 0x2a442440378cae 0x19f633e83948ed3) (w 0x17c17884b70769 0x14042ae832285e3 0xe3e385838e8647 0x11fc2cc83230b25)))) (q (q (q (w 0x11fe35f86688647 0x1dca25bc5670f41 0x10c13d455d8682 0x6242e640438f16) (w 0x156c34485fe8acf 0x6411d45938836 0x8ee13583308033 0xc52148c0590521)) (q (w 0x33c0fe45cd8492 0xb6616c879e8bff 0x1da0d6c1ad04fd 0x1de08d80050156) (w 0x8e01182b104a9 0x686107818b0341 0xc9c19084530245 0x1a32107c55b0ce2))) (q (q (w 0x1c5c2de427f84e2 0x324068834e8563 0x55c1e683d507a6 0x14e40528050864f) (w 0x8c4384850480a3 0x114622881ff042a 0x1f7c00b809f05c5 0x19d42b681db03b2)) (q (w 0x8e428285090d9e 0x106401581bd08a2 0x17d432c8615079e 0xf341ea86270ffa) (w 0x55c1e985fd0cba 0xb8e368832708be 0x116c13b8271069d 0x170a193c6d105c6)))))) (q (q (q (q (q (w 0x1e433d434f840e 0x18cc2e985c70a7a 0x3b40ff84cd0bfa 0x55c22f85c301de) (w 0xd3402085e50016 0x9c4193834f04ee 0x118a171c6d105c6 0xc9e1eb85c10266)) (q (w 0x171c04e811b021d 0x18cc0de85d30d36 0x1f8c09585f50cba 0x10413b81570bfa) (w 0xd3c082845f0da2 0x17943688041064e 0x1974362863e821f 0x7fc10a85f50c4e))) (q (q (w 0xf2c20c86d10082 0xc9c1a7827102ae 0x5ec08785e50082 0xdac3b7410f8da2) (w 0x18cc31f85dd037a 0x121c1d485f50cba 0xa2c15781ff0916 0x2c209810f0772)) (q (w 0x1794193827705c6 0x55c1e58041069e 0x55c2f286470da2 0x191a087c6d10082) (w 0x1b440ab80410bca 0x55c02081fe82f7 0x13c2d1428b8da2 0xadc16b82fd0512)))) (q (q (q (w 0x213c31f42af86ba 0x1e435e86ab055e 0x8c42e385070a16 0x18cc2ee81bd0ba6) (w 0x17f42fa86270cba 0xc9c13b825b08be 0x104138834f0bca 0x8541db84130da2)) (q (w 0x2c087817b0516 0x116c106410f8da2 0x43c368845f0b86 0x111c158836882f7) (w 0x9dc020810f02f6 0xd4a087c6d10bca 0xbe414b417b861a 0x8c608e8240841b))) (q (q (w 0x1642120c1190ab1 0x9cc168423f847e 0x1ee165807a84e3 0x20eec0a703b9) (w 0x101422440018c22 0x19d4123847909de 0xa8c0cb87448517 0xa8e2198494832f)) (q (w 0xc5418b86e70031 0xabe24d83c08033 0xada158c0070da1 0xd6c3e742d18822) (w 0xde103803685c7 0xbe617a83810755 0xc5611387891011 0xc9e24c833b0d1d))))) (q (q (q (q (w 0xaae1d682ab0761 0xd361e584190f95 0x1f9a1a7c05f0ea5 0x1b041354353886a) (w 0x1404286815e86d3 0x56613d815882bf 0xc5c186830f09a9 0x31c298430d863a)) (q (w 0xab41de430f867a 0x1b4218ec407062f 0x3ec39c80990082 0x107c0a083be877b) (w 0x9bc03288288283 0xe6436b8554877f 0x9cc1c087fa8783 0xf4e1c187ee84e7))) (q (q (w 0x5da208c0ab0b75 0x87c3b64177843a 0x107e14f879c843b 0x1a5a01ec2cf0079) (w 0xe143a142cf870a 0x111e3758632886b 0x1cc2228c21f0e69 0x57c38744538e92)) (q (w 0x32c3cb415f8976 0x143e153850e88c7 0xad413682910da1 0xe1c19942918682) (w 0x34406786d08a63 0xf6c136828e81a3 0xec41aa83b28a73 0x1a8c33a801886ab)))) (q (q (q (w 0x14141b18367080e 0x6f433f876f0e3e 0xa2c3a840198616 0x156634c85c88517) (w 0x90e2f2824303f5 0xa340d285670bf1 0x1aa41e581b9059a 0x54c10283df0bca)) (q (w 0x1a8424381ac834b 0x1aa41e581a5059a 0x54c10283df03f2 0xcac2438468834b) (w 0x1b7416680e9035a 0xf7c0fc86a90796 0x1932074c153040a 0x3a2058c62d0162))) (q (q (w 0xeca074c13b034a 0x1da436841a585fa 0x46c10387770036 0x2bc37e85d6835b) (w 0x171418581ad0373 0xdfc171428d8ba6 0x3143688077000e 0x12642d881ad0192)) (q (w 0x174c2e2828d0c9a 0x3ec3f8824c835b 0x171408d876900ee 0x3341be84570a8a) (w 0x18b2146c20704e6 0x6b60de828d035a 0x1cca146c71d0e51 0x116c2db85f1035a))))))) (q (q (q (q (q (q (w 0x16da0d6c0e90276 0x1d2422d81ad0692 0x6f42a241ad8e66 0xb8e40485da859b) (w 0x6b622d81ad0c91 0x12ca195c45b0c91 0x114a22bc13b040e 0x80609d84570402)) (q (w 0x4ea22bc45b0be1 0x116c2db8201029e 0x80406685b68403 0x114a100c13b08b6) (w 0x80622d82010f26 0xd4062805b0da1 0x14da229c0f701fa 0x187c31685d706d6))) (q (q (w 0x121e22d832b0402 0x121c31682830031 0x17c422d832b0402 0xca200cc0e908b6) (w 0x171200cc019035a 0xcec06a40e98a6a 0xc00286570ece 0x81c26241ad8032)) (q (w 0x1c140034201835a 0x37442040078d3e 0x202c28684cb0472 0x1e94003811d009a) (w 0x80419d83cd04e2 0x641ec849d015e 0x1e0d681f3040e 0xc041a2853901a9)))) (q (q (q (w 0x640038003000a 0x3a2003c1ad040e 0x1174398846b08b6 0xc041a94007800e) (w 0x116c0038606809b 0x172c11380da800f 0x81c10285ab0146 0x1c22e8731015e)) (q (w 0xcec04985f081bb 0x116c06e87670806 0x34a049c019000e 0x1c04985ef00ea) (w 0xe00180050032 0xc002c42d0c99 0x12001c01908b6 0x36a002c01908b6))) (q (q (w 0x11742fb85cf0aea 0x1423d80af0b5e 0x1e941798460800f 0x91402680c702b2) (w 0x394071803f0082 0x1c03a83490cae 0x6424e83d90bc2 0x17aa003c3290006)) (q (w 0x35439888690142 0x81c24e845d0752 0xfe020827b0602 0x89c26580d90b51) (w 0x11d439f80a10b16 0x22c08e87b3080a 0x96414b804700d2 0xfc1c5829d06aa))))) (q (q (q (q (w 0x11ec057827b0602 0x814103849d08ba 0x93201fc46b0082 0x104215803f019e) (w 0x116c23383cd0796 0x641ec80050006 0xc2c092400383e6 0x13623d80b0807f)) (q (w 0xcec316833b007e 0x1c00186570ece 0xca400c845b000a 0x116c02680048007) (w 0x193427485d6800b 0xc9c19983610146 0xc22d80050676 0xf64194845d0e62))) (q (q (w 0xdc22d85b70032 0x64194845d0006 0x1608a85ce8007 0xe22d80030c0d) (w 0x641dd86910049 0x132431640078006 0x96394857f0d12 0x1064216845b0c9a)) (q (w 0x641ec80030f5e 0x11a41a18030806f 0xf6422e873108b6 0x16a2018c0370032) (w 0x193401bc7490b02 0x1cc422d8031040e 0xc216800708ba 0x3340a740318032)))) (q (q (q (w 0x1e00382070006 0x116c3d784190049 0x1c001801907b2 0x117401b8730800f) (w 0x125c25580070006 0xe3a001c0190062 0x1a241a6400788da 0x1ca4377857f027a)) (q (w 0x82432b401988d6 0x197a012c5b30c62 0x15e432b849910ce 0x10841ef80030412) (w 0x180c2ea4025804a 0x18f4315842d0956 0x52012c003004a 0x2f43e340158c76))) (q (q (w 0xddc13187aa8063 0x11640f2819f06e6 0x18aa01bc1cd0c22 0x642554015802a) (w 0xf7c23484990033 0x171201fc003039a 0x116c0dc404d88b6 0xc2c04e82091092)) (q (w 0x134255800305a6 0x50a034c731014a 0x12ac03480758442 0x1a637587310006) (w 0x15e439882870005 0x131a045c49907be 0x12642bc808b0062 0x1cc40e686eb00d2)))))) (q (q (q (q (q (w 0x9400a83df0006 0xc2c432401588ba 0x54223845b0006 0x60178000802b) (w 0x2bc24184fb0fa1 0x884197833506c2 0xc609e86ee804b 0x162c28080010fa1)) (q (w 0x8843a085810e52 0x6c4095857c8003 0x1b4402e801d02e2 0xcbc199817f018e) (w 0x73425587a3090a 0xd0c10484690006 0x128a034c3df102a 0xf7c2348731007e))) (q (q (w 0xc41e5403f88f6 0xc03483df039a 0x120c37185988063 0x914063833306c2) (w 0xf1c0b7801d0256 0xc420c8443004a 0x20540348221007e 0x12cc104834308d2)) (q (w 0xc22e8731039a 0x562f2801507be 0x1b4200ec0c70665 0x87c2eb40258196) (w 0x1ee2018c00308b6 0x15dc01b84f90492 0x57c40540378616 0x12ac2168648807f)))) (q (q (q (w 0x116c0018031007e 0xf64216801880d3 0xc0e680690be6 0x941994019802a) (w 0x6600c8732804b 0x1c640f48097027d 0x11dc0e6861108de 0x155c0ec81db025e)) (q (w 0x191433986cf0cea 0x115c39e85030a0a 0x116c22e8731039a 0x5401880030032) (w 0x5600e80248007 0xe4200cc221007d 0x1844280815f017e 0xb9432d401d839a))) (q (q (w 0xc62bd828e804b 0xd6c005c00b0561 0x2a01fc35d10d2 0x4740d2400b801a) (w 0x1ccc3a48002801b 0x1a617b800a8007 0xeb4163837f0015 0x158401f400d801a)) (q (w 0x22e1a284990d62 0x24e197880d0fc1 0xea41d8811b06bd 0x208a050c29f0536) (w 0x175c11388090b1a 0x2c60a281628147 0x1f0205fc21702ed 0xdfc20f40cf831e))))) (q (q (q (q (w 0x97c16140d38006 0x366057868281ab 0x1d6c04680390589 0xdea01cc03d00e2) (w 0x984107403d8f0e 0x37613480c281b7 0x38e14f8387096d 0x1c82072c46d0e6d)) (q (w 0x117c39840e9817a 0x4ae0eb820a824b 0x84a09cc1d70271 0x75c0be414383ae) (w 0x260eb8008829f 0x65a0acc1d70e89 0xcf4071415f83ae 0x2f605e87c881c7))) (q (q (w 0xa22004c0090069 0x107a01ac1650e9a 0xee2082c10506ae 0x58e206844b0552) (w 0x1a20b7c52b0cfd 0xe9c1d9406985da 0x1ab419c853d0d3e 0x89c0e0847e82ef)) (q (w 0x9b43ec829082fb 0xdfc1ad823082ff 0x6962178494832f 0x13f4191855f106d) (w 0x6b611087250836 0x1342000c0010bd5 0x50429140bf817e 0x76c096812f08aa)))) (q (q (q (w 0x6d421f41b183c2 0x6e629785dc836b 0x105a0ebc49b0925 0x1f7414441d98b2e) (w 0x80616d843a83cb 0x82e12482e10509 0xc320d4c1a905a9 0x115c2fa420f8056)) (q (w 0x886135866e8427 0x8c631387b10c65 0x1e6a122c3690661 0x74409781b10c26) (w 0x76c0f08455039e 0xf2c1cf83cc8363 0x19842478652839f 0xba422041e18c66))) (q (q (w 0x5d60ba8212849b 0x32e06380cb0c2d 0x84a12cc36b0565 0x31c35b405780ae) (w 0x84a063c3430006 0xbec168417182e2 0xe24005426380f2 0xfc4109426b870e)) (q (w 0x34e24c80d284e3 0x10d213dc1190821 0xe2438842878936 0x5fe1a0817e851f) (w 0x1e12148c3f909e5 0xd041df429787f2 0x3608e800c853b 0x1df2154c12f0bc5)))))))) (q (q (q (q (q (q (q (w 0x84a158c1e30dca 0xace23482098412 0x84a162c3ef0425 0x71c10941c5838a) (w 0xb461f98212838f 0x84a169c3e70425 0xfac10942d587ae 0xb861ee821285b7)) (q (w 0x84a186c3e10425 0x70c1094205840a 0x18e03182128387 0x84a033c0670425) (w 0x80c109405d80ba 0x5ae0b582128407 0x84a0aac1550425 0x4cc109415382a6))) (q (q (w 0x4d609a82128267 0x84a030c0610425 0x544109416982d2 0x5b60b6821282a3) (w 0x4a20b9c1730425 0x57409c412982ba 0x72e0ae81ca8273 0xfd2109c15d07ed)) (q (w 0x574095432382ba 0x5460a881fc8257 0x824162834910b9 0x1742ff86d082bb) (w 0x80c40f43278406 0x71c0e18180865f 0x189c18c823a8387 0xa7c14d831f0bd2)))) (q (q (q (w 0x6f436388208477 0x9bc3ba4319843e 0xd0406680f90e5a 0x1e7a137c20300ce) (w 0x9c414a42dd85ba 0x5ac0fe433180ce 0x1074100416b8406 0x25401980908403)) (q (w 0x3ec06486d08067 0x2a436840918132 0xcee03180fa8133 0x3ec07b87f10131) (w 0xd3600d8099819a 0xd4e06480c50da1 0x17fc0fd822d0251 0x19c02c86d1056a))) (q (q (w 0xd5606680f900be 0xcba1abc48b079d 0x170c13e432f82a6 0xc0668207066a) (w 0x140c33f427d8596 0x85e10b82a88597 0x51410f875f0829 0x1cec10b80b08553)) (q (w 0x19cc26f81e703aa 0x5140e684eb09e2 0xb1424b82b28163 0xd8409e83c283ab) (w 0x156c34484bd0d4a 0xf9410641e78836 0x1dfc2c9420d849e 0xc9a10bc6890f5a))))) (q (q (q (q (w 0x69c09442c582a6 0x54c1708172834f 0xc9e0a981fc82e7 0x74a1afc3290c7d) (w 0x6ce0db81b307d2 0x54c0e9c2d50799 0x6b60a281ac86d3 0x1112050c2f30141)) (q (w 0x17436842f387a2 0x6540ba437380ae 0xafc311418f831e 0x35620e80d4832b) (w 0x5ea05fc017017d 0xaac005417b86ca 0xcf407180a10236 0x15ba050c3830936))) (q (q (w 0x66410040e3881e 0x80639c80908333 0xd1c08d80670406 0xafe1c187728557) (w 0x1e1c292840708f1 0xd6c110800a86f7 0x1efc19c85e506ba 0x1ae2110c3830936)) (q (w 0x2a19cc6a30cea 0xd043d0828f0d76 0xd6e136830d00ce 0x8ac1b981c302e5) (w 0x80c0fe81f9018a 0xbec005417382a6 0x73c02081fc8387 0x1060a982d5079a)))) (q (q (q (w 0x72a0fcc0c30a45 0x14c412241a38346 0x68c04741cb8706 0x6260c4875a8347) (w 0x543d082510015 0xd04136828f02fe 0xf5413f86d082ff 0xf2115c347069e)) (q (w 0xb64272403d8576 0x20ea122c6190e36 0x11e20fcc22303f2 0xa42111c1870a1e) (w 0x102c23c4251854e 0x7e213fc6750ea2 0x12c26a4147828e 0xa460e6855683f3))) (q (q (w 0x11e43a8870704a1 0xbcc00542518cea 0xaee214849b055e 0x18416d813502e9) (w 0x2360e2808c85b3 0x3a0fbc15303ed 0x3ca007c0a90156 0xa22179c203019a)) (q (w 0x13520fcc28503f2 0x33413e41d183a2 0x80c2de427d8686 0x1b543304285840a) (w 0x274228860c85f7 0xcb403086ba869f 0x814234848901a2 0x186135833f05a2)))))) (q (q (q (q (q (w 0xd32068c1190dd1 0x177a135c343040e 0x15cc0d8432d8632 0xbd417e800a869b) (w 0x1984235831485fb 0xc562ee83610706 0x198433c80190c19 0x46c18a83ad0936)) (q (w 0xa1404c4315867a 0xa14066801b01ae 0x20c046409981ae 0x904037814f0286) (w 0x1f5c36f8103002a 0x46c1d582f910a6 0x2361878373067a 0x3d4081c0af0d95))) (q (q (w 0x47e08f833a8287 0xd626f851d0069 0x20c2142c4630e59 0x33c20042f98e9e) (w 0x33e16d82d90772 0x13320c0c5e50301 0x17940d042d98bca 0xcee2f2878e8343)) (q (w 0x5ca14ec5e50539 0x17942d641738bca 0x72e2f281ca870f 0xc9a0a0c1410ca5) (w 0x4cc1dc43278406 0xe2411d4133831e 0x8ee27b860c831f 0x18fa1c5c0510b8d)))) (q (q (q (w 0xdbc0ec438f85f6 0xb9432986610bba 0x766313863f0cba 0x196404e820f0e59) (w 0x11c3ca8288841f 0xae41c4820f01e6 0x1534351886f0716 0x3521c4c54f0d7a)) (q (w 0xc1c107807d06da 0x15342a583890d46 0x18fc32e82e50716 0x21bc03180f30c4e) (w 0x3dc054837280fb 0x143433140d581f6 0xb9407dc3990aaa 0xb942ce420f8cba))) (q (q (w 0x4640e2807c860f 0xc1a03ec86f0716 0x80c31f865d0fe6 0x1f42d1886f019a) (w 0x183406682030562 0x194c4378399041e 0x1774313865d05ca 0xf0203ec63f03b2)) (q (w 0x197431381d985ca 0xb941e0807c841f 0x1f6313863f0cba 0x14140a4818704a1) (w 0x73410f82330eb2 0x97c1b682c2860f 0x94414b807f084e 0x113c23686a30b9a))))) (q (q (q (q (w 0x1c3433b854d0a96 0x14a2161c2e71006 0x1c417f83370592 0x168c03181190072) (w 0xac40c181c70586 0xc1c30680cd0406 0x194c1c586150bba 0x21bc17d84370c4e)) (q (w 0x13bc096827e8073 0x9fc28282f884ff 0x1e1c342427f8aca 0x19d435e820b0e02) (w 0x15342a782650096 0x29c13f8245095e 0xe42ee85eb013e 0x189c32986590c2a))) (q (q (w 0xe631f807d086e 0x9bc025c23f0c19 0x6e203ec38b10de 0x18fc330807d037a) (w 0x44258407d8cba 0xd9404480870532 0xe540a580b3022e 0x1aac31a81e905ba)) (q (w 0x142428586730986 0x7043b682eb0a06 0xcd2008c21f039a 0xa9400885a3053a) (w 0x18540c785310a52 0x18341a082830cb2 0x40c437838b04de 0x9bc30685dd043e)))) (q (q (q (w 0x4632e886f0716 0x6d41ca83650a21 0x6fc17587a905ba 0x197418c85dc810f) (w 0x1c1c04340898022 0x19d42b686ab0b46 0x1414284850b01a2 0x17740b78239013a)) (q (w 0x6f4044860d019a 0x185432e807d0022 0xe431f86530716 0x2cc254401190de) (w 0x61c273407d8172 0x524282807d0cea 0x1b2c11986f7002e 0x177410f86b30eb2))) (q (q (w 0x1854137860d039a 0x5e1c5886f0cb2 0x192a03ec14509d9 0xb7c14b4087841a) (w 0xe540bd8479025a 0x3fc33a84ef0d56 0x26c282850b06c2 0x185c39687711026)) (q (w 0x19402f80590b46 0xe2c30a82a5010e 0x16621b886f0682 0x3340c785310a51) (w 0x177403e860d00b2 0xd040088017071e 0x21bc31f80390506 0x26402540118ca6))))))) (q (q (q (q (q (q (w 0x21bc008811b067a 0x5e329865d0716 0x46c19e8099069d 0x87c0a1838b10de) (w 0x198418783730bba 0xcf404c860d002e 0xe2c43780110236 0x46c04c823a802f)) (q (w 0xe61c5886f067a 0x5c01c80a10cc1 0x12e437838b0022 0x177411382171001) (w 0x19840d6860d019a 0x194c008886f067a 0x183202cc04b0cba 0x1642ee8319057e))) (q (q (w 0x4419e86530cba 0x1ea02cc04b10de 0x89c410860d019a 0x1ca42c585010bba) (w 0xe0413a86610e5a 0x16418a853d0142 0x46c19e86530096 0x12e437838b0022)) (q (w 0x16608d849f02ed 0x21bc1c580110096 0xe601c866080bf 0x4402580170442) (w 0xc6430640178716 0x197402f81cb019a 0x177408d833d0ca6 0x21bc1c580110096)))) (q (q (q (w 0x4ac39c405f802e 0x14f434980cd0196 0x12c00b805f062a 0x21bc008833d0236) (w 0x74c32540118716 0x12e2188180802f 0x5a02fc28501e9 0x5e396827702aa)) (q (w 0xe2c43781190b69 0x87c0fb860c80f7 0x3bc2ee807b042a 0x183203dc01110de) (w 0x155428682f30cc6 0x4400b85dd0732 0xb9403d886f0716 0x5e313863f0cba))) (q (q (w 0xb142d1821d0c19 0x143400b805700c6 0x442ee83990aaa 0x18fc32e886f05ca) (w 0x1e5c39640178c4e 0x21e378860c80f7 0xb1404340898406 0x1ec04480f900ae)) (q (w 0x21bc1cc85550a1a 0x17a03dc0110716 0x7042d180630232 0x21bc00b85dd00f6) (w 0x197417280110716 0x19f200bc63f0c4e 0x3ec306405f86de 0xb9400b80cd0bba))))) (q (q (q (q (w 0x18fc313886f0cba 0x1414145864a802f 0xb842ee821f0466 0x21bc00b832f0c1a) (w 0x83c31f40178022 0x1534122407b802e 0x196430a827f0516 0x192c1e884370c4e)) (q (w 0x1ec00b863f0022 0x2e40f440178bba 0x1ca42c58501030a 0xc2203dc21f039a) (w 0x5429e8077011a 0x1ec33083830d5e 0x183430a864b05aa 0x4419e80990bba))) (q (q (w 0x5c437838b0236 0x1cf203dc5eb013e 0x21e11387290dea 0x61c0f68707027d) (w 0x141405786730cea 0x4ac39e80f70a06 0x2260f181cd043e 0x334139837d0a51)) (q (w 0x5403b80890c1a 0x177404386610706 0x17ac04e80a7013e 0x4432c861500f6) (w 0xe2c00b811b067a 0xe200ac65d10de 0x5c00a801107a6 0xc541e4853c8073)))) (q (q (q (w 0x5c19e80150072 0x56008838b10de 0x160431f855100d1 0xd6c14a86610bba) (w 0x21bc1a0830d00ce 0x5e008801504da 0xf54127844909dd 0x1c7c3258505080a)) (q (w 0xa3c3d085290cfe 0x9b44378341071e 0x5c32e8011002a 0x5c02c838a802f) (w 0x5fa01cc01510de 0x154403480390706 0x54008886f002e 0x17c16b8538802f))) (q (q (w 0x8a419a80af0196 0xd0433086810c1a 0x4400b85dd04da 0xe631f886f002a) (w 0x154428980310c2d 0x5c1ed87470072 0x541a082b504da 0xdea008c86f0022)) (q (w 0x136c06180158cea 0x13840b2826504be 0x116c0084017837a 0x13bc05f82328063) (w 0x15542a6850d096a 0xb8a01cc5830732 0x166394858b0a1a 0x17e32180a30c99)))))) (q (q (q (q (q (w 0x24a034c74b0021 0x176203dc3830932 0x1742044c655010e 0x1be43cc4087810e) (w 0xb943228038811b 0xe6419c854c8073 0x181c06680f9013a 0xdcc22d82e50072)) (q (w 0x19241048343018e 0x4422d863708b6 0x3340f3403980d2 0x8fc39486070afe) (w 0xc32486430c9a 0x1ec1a1820908b6 0x441a180030072 0x4422d861f00d2))) (q (q (w 0x24e0d6832c8073 0x33410381e70595 0x18e432081ad0c0a 0x266001834303b2) (w 0xe404980030111 0x12940b740898022 0x6c36840938236 0x81c049826b0012)) (q (w 0x224146860f019a 0xe404c80c70686 0x197a004c01100d2 0xca2004c00900b2) (w 0xd0c001807b03b2 0x194403e85da8037 0xc8c244846880b3 0xc066820708b6)))) (q (q (q (w 0xc02c407b8686 0x2400d807b0c16 0x2601c801100d2 0x6e31280870c51) (w 0xc31083190ba1 0x6c03d86010c4a 0x4403480390012 0x6e22d85a08013)) (q (w 0x182a01cc00300bd 0xd842ae833301b2 0x15fc28086890902 0x11ac39482270b16) (w 0x116c01c865f0bb6 0x1842ae4039867e 0x734046845080b3 0x19c2eb8607043e))) (q (q (w 0x116c104803900b2 0xc3214039867e 0x17e0d6864c80b3 0x8e428181e70c99) (w 0x1860668207037a 0xe402c805f0c0d 0x4400480690062 0x16401c833f00c2)) (q (w 0x4400480690062 0x175a02fc0310c92 0x18630380590632 0x81c1aa809d02dd) (w 0x192401c833f00c2 0x24034803100be 0x42e740098022 0xc1c2ef40318b02))))) (q (q (q (q (w 0x17e03e85de8073 0x175a02cc45b00b1 0x16422d8437060e 0x1952030c27d0276) (w 0x401c407b8002 0x10dc001831f00f6 0xc7c018400181ae 0x1d842ae403181ae)) (q (w 0x1a2401880cd08ca 0xfb415987290afe 0x1562018c0610686 0x157407c8361001e) (w 0xc430780cd0f1a 0xd0c03382090002 0x69c0fe403180c2 0x81c1a582c108ca))) (q (q (w 0x195201cc003019a 0x17e001801900be 0xc401c80010ec5 0x57431b400180c2) (w 0x17c000c00108b6 0x18400080390276 0x181c03e85d68003 0x116c0ea82070c86)) (q (w 0xd0c03080010d6a 0x44001800900d2 0x443886328003 0x1e420982b68013) (w 0xc605e85dc8023 0xe60e6814503d5 0x19d4338810d08ed 0x17e395854d0a96)))) (q (q (q (w 0x11f2030c4d50e29 0x12c24a40698dfe 0x9601285dc8097 0x1e623581bd0ea9) (w 0x4a03dc05b0ad1 0x36c38183130176 0x9843328231104a 0xb94319836b0c2a)) (q (w 0x1832009c6710c4e 0x43198627004a 0x10432540258cba 0x153c35e80130ca6) (w 0x80c2ee83970a96 0xbec437802503c6 0x197417280010c66 0x213429b40138c4e))) (q (q (w 0x18cc32e80130c4e 0xc431940138002 0x1772012c60d0002 0x21bc0b9865304b2) (w 0x94009862705f6 0xc600086330616 0x15340cd81b704a1 0x21341c9872f0ede)) (q (w 0x4319803100fb 0x1d42009c013086e 0x17ac05386750446 0x18cc30a814c8063) (w 0x4e00982830002 0x19d43a882a708f1 0x153405a80a7047a 0x63427f80e50e46)))))))))) (q (q (q (q (w 0x194c2ee836b0726 0xbec437865902e6 0x18cc1858013004a 0x4c21b807d0002) (w 0x14ea009c0010c66 0x9a405680c3002a 0x194a00ac30b039a 0x1042a08479063a)) (q (w 0x192c330855b0b12 0x11b4237852d0db2 0x11cc3938553089a 0x941018615014a) (w 0x189c185865d10de 0xda203ec0010c66 0xf140f0864b04b6 0x9433085dd06f2))) (q (q (w 0x21e00086330616 0x22607981510e59 0x98428d408d8406 0x54c3b686530a0e) (w 0x7ec0fe82e9042a 0x23402380630b46 0x46c00086330406 0x189c43780130c7e)) (q (w 0x1de42cf4063804a 0x236057813d03ea 0x1db420482190559 0xe1a049c24d0fb6) (w 0x5b404985a3038a 0x15b40c88787011a 0x14fc28686a30cea 0x98405685430a76)))) (q (q (w 0x185402081350ca6 0x177431986270616 0x1dc435864b015e 0x21c031854900ba) (w 0x4313807d0b8e 0x9410180130c7e 0xc6a020c65d10de 0x91c00f82430326)) (q (w 0x192c16d8132803f 0x47c2d181c1003e 0x294185865d0562 0x19c2ee81150cc2) (w 0xaac2e38203068e 0x94009863f0082 0x7e000863310de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761333),(1,2040039),(2,100064081666102),(3,53332622925904),(4,17047683125),(5,14631420108),(6,77380661308244735986737297),(7,9371653138708589232254),(8,69219120677191388044304541),(9,16643792949),(10,153825244208511949940466012224953310691349),(11,153825244208536707229836132340640147218440),(12,69822679785513),(13,16711286800),(14,8782545827965667751368703279775748),(15,1117024659049979944),(16,66800826099900788803485832),(17,13423386765),(18,16644489269),(20,59243748473242993550229637),(24,1878062622096924722),(25,7674638256168252833927),(26,1052320973001596394259549069320),(27,3911101596929872011295),(28,31133049903827740753469462),(29,13825794191),(30,7708226879042207105728449664647198),(31,123709890871453),(32,1117024662405423144),(33,77077913371533560258347208),(37,9408879931164336799916),(38,16711385116),(40,434205),(43,84121834545192),(44,2039910),(46,84121834528808),(47,4169401061505099178006),(48,2150190460839210888403875790995462),(51,110511187370024),(52,38387896273766103323918406),(53,436900846405025812),(58,572019278774444052),(59,1013422626637553797),(60,572019281391763497),(61,1116976830026489993),(68,5030493198954331197702217200107560),(69,9408960997607634895005),(72,65288783485255803556921476),(86,12618036865013211799574),(88,765081100343942785382335553577),(94,47832447229983),(96,9187564039927510933664),(103,4868345343077026880183656298618920),(105,1148554810285105371),(106,65288783381671362860073000),(110,8052371654594968086557776429858837),(113,596757225082618571039243010180),(116,31133049917338539434254367),(128,986374640124461203),(130,77380661375804225942151314),(132,3800421132487480303645),(133,34155733464316328267915295),(135,42374010715946587046437488984683856004),(138,8523538463),(144,1315075283132653572),(145,886453927976544622506294968343),(146,1876020),(147,45083668160541),(148,1035923583015108649),(149,1116994424627699753),(152,5152266890179807130077861703041078),(154,125905155432488),(156,774709854475821097),(157,16711598134),(160,108208011476459914353041449),(163,419245490406791953426038427645489642201092),(167,12685008949),(168,828762946817548328),(169,127005875298344),(172,66497266479428222669914165),(173,1035945575462789254),(174,1121528813467148328),(175,72544293924448578298871861),(176,89462466222551896017911816),(177,77380144830940816575168676),(179,1333105624627838993),(180,91820295004200),(181,8597006981203166830632),(183,62125964075028),(184,8560118003803140194344),(185,9408924972107942797352),(186,8560118009300698333224),(190,572019281391509521),(196,62870525936592130573213838),(200,1711554782961442889),(202,1657456617690325089),(203,9408924968811823866001),(204,4103756363183115978497263405010582165765898246),(206,1842008535035191302),(207,391843407708020756),(208,12819341489),(209,4868293341434057538506059779473449),(210,1148544913472348350),(212,71939277558301698171461799),(215,131957436235919),(216,487335527000796358574159869916609142661140),(217,122112945239815046927032358),(225,1085491219885859022),(227,132503030833192),(231,77077581330131986209357958),(232,262470492037462823643241668614),(235,1148550411231813822),(236,62128917127209),(238,3025594820001578426373),(239,3557064724),(242,1445699465750560776),(252,6652892820489859171374834802565138),(256,534850852282945979700842012808),(257,101717107744808),(258,136901614297128),(260,136901614051368),(265,9150666052579047833641),(277,38386103607222455015710264846781169810),(282,60450460381789114537099317),(283,572019281995743280),(287,572019281995685941),(288,8117414155484079988869),(298,112163609419908),(299,125357748953220),(302,32039855025574245369946130),(305,72846082657519208192385181),(308,3800421137435417001991),(312,132506789158952),(316,1035945575865450695),(317,7969700589106730508421),(320,1035945575865442438),(323,9408924968811891384480),(325,229263745523765),(328,1387138925357015081),(329,16711745608),(332,15053020595190753755202),(336,9408924972660719100111),(337,77077876473537964384174254),(340,4169428079252424957983),(341,8301940157310250983464),(343,1148550411634614491),(344,1148519072331563158),(349,9408924972111030395086),(350,4685981949314176983088),(355,9445746396616225054880),(356,7637744768020833730696),(358,62125964075037),(359,77380661380305078804144288),(360,136904835670056),(361,132506789388328),(364,140200551833772),(365,128108474212392),(375,42540468476323464228437028212485521542),(376,534852666298923245296348700805),(382,123709689569425),(392,12618144960200965808201),(395,487303126865555194244120209429155826581548),(403,1040432129505411112),(405,16712073328),(408,72845750562080487002808360),(413,1153061707239055532),(421,9445854494551147217049),(422,59489200073339399240009749745679802388),(425,100615582834820),(427,9408879931714629525670),(428,999920078253678749),(431,1835104),(441,84122438541352),(451,1148519072331563174),(453,16644276277),(474,7674552683927042113669),(478,534850852836352805511755931784),(482,572004986935361567),(497,9187564042126735638712),(509,68010268698602296885616785),(510,8486011239493997764656),(511,227056332455986),(537,1080995317645164718),(540,122115602805093649527742570),(542,15680304481935450497072),(547,1753174),(553,65288783485255803557019793),(556,423386197420056607),(568,14093884491596093415511),(583,4685981958111276752969),(592,1035883995898568791),(595,1769950938648330244),(596,1787965337157812228),(597,17047691390),(598,14352044320389790793794),(599,1823994134176776196),(601,16711352344),(604,136905372803174),(605,3547445),(609,3481873),(615,8301976196004551507984),(617,3252517),(618,32039854985041848588976134),(619,3252519),(620,1117003218775326857),(622,3449129),(625,3547433),(626,14942340130748496445506),(634,421967749342159458715783104809592705564676),(646,3547457),(648,34156176199688194714189870),(650,77380439947315850935247001),(655,77380661308242536427020448),(656,7047016564264110784520),(658,14610298737421724516418),(659,6247244621162274576897001472032774),(660,136354073264332),(670,1117016417478754461),(672,25502294061),(676,1116993323170717828),(685,3383655),(687,3481959),(689,34155954870293305093668937),(693,3121521),(694,3481969),(697,1387137825308483604),(705,925741),(711,229252738228244),(723,725163659088871452),(745,5838905373),(755,77380144799410671112659097),(757,434196),(758,572019281995743273),(765,463918595274096660),(776,67),(779,136349240836228),(781,101167351906343),(782,70125999545371894375547016),(791,126458199326803),(818,12618036868861838114889),(819,12618036870511105556559),(821,8523251547150365147271),(822,8191345273908451582099),(824,3383639),(826,3416445),(829,66498963579883003948712076),(835,22817726484),(836,3383679),(837,14647106643980540108804),(842,9445746394413442785361),(846,2039915),(849,3416405),(851,510084495341827310257418862726),(858,9408961006403728113817),(862,3449161),(864,68010268680581851062206621),(865,7969822190145161461781),(868,262470492037476332793191841836),(870,1657456062095818800),(871,3416373),(873,13577375657532561612848),(876,3514709),(877,12617964804669790478343),(880,999920078253432979),(883,3113067),(886,1540298698364862486),(889,436896998114246687),(893,65288783381671362859958405),(894,572004986935042070),(898,77380144799411770892746909),(899,3113019),(905,1153061708514517214),(906,463918595744276548),(911,7584186409),(916,3113087),(917,1585329197751713865),(918,1116979029519540358),(921,2039860),(926,175929444253737),(932,434201),(936,3416132),(939,77380144799410672119259281),(941,62870636653085369849487502),(942,140754602934383),(946,8523620439),(949,2039838),(952,21475172369),(955,1040432681274491015),(960,1153061708514443471),(963,3113051),(981,262470492037476332792856092678),(987,169328482099220),(1007,1657386792661942313),(1010,89467521238471766960316424),(1011,72846340934460285912645768),(1035,119687567288493311217205314),(1049,1720444884228038750),(1055,77380144799411770624311449),(1059,1657456062095761425),(1066,9408956494009484419229),(1077,1148554259522642124),(1079,16644243509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x94c09a861d019d 0x7c2a4864b05b6 0x18fc020834700ce 0x21bc01282030026) (w 0xc2c1e285dc803f 0x106193865304c2 0x4242e3811b0111 0x18fc19386530bba)) (q (w 0x21bc01282030026 0x18e00086330c4e 0x5d443581c70675 0x171c169813500ee) (w 0x5cc32981090c96 0x177437e86610936 0x18fc03180af0a92 0x21bc01282030026))) (q (q (w 0x18cc313830b003e 0x31402040638002 0x21bc012806306e6 0x10631380010c66) (w 0x14a203ec16301c5 0x95c150853d04c6 0x171c396810100fa 0x17740e381690212)) (q (w 0x126c158816b03fa 0xc9c32980410cc2 0xdcc02b805d018a 0x4319862700c6) (w 0x9410180130c7e 0xbba020c01f10de 0x126c1588151038e 0x80c00083270012)))) (q (q (q (w 0xc041988271004a 0x21bc0208347003e 0xa0202bc0130c7e 0x54c0fa866103ae) (w 0x3240138171022a 0xcc42ee80570a92 0xc0403382710fce 0x80c00f8041068e)) (q (w 0x21bc0008633004a 0x1e200fc0130c7e 0x198400f822706f2 0x19742ee80010c66) (w 0x6443c384e4804f 0x161c29985950872 0x211c01a40418a12 0xba40f28770806b))) (q (q (w 0x3b40fd4057809e 0xee40c4813880bb 0x1252031c3b504aa 0xa6c17a8063035e) (w 0x4e41dc40638236 0x53c0ac82410046 0x57c03182a302f2 0x84c325811b00ba)) (q (w 0x194c13080570b46 0x9401385d30b8e 0x1974000863310de 0x7c009863f0c4e) (w 0x1e1c1bb87aa8047 0x1b6c33281b10322 0x156c36786a30cea 0x60c28185050ce2))))) (q (q (q (q (w 0xc2c10a82d90e7a 0x44c0c5815880bb 0x7ec07880ed012a 0x8c435839d00e6) (w 0x98402b85a300ba 0x197432c86150ca6 0x7c2e985c70236 0x4c31f80270c4e)) (q (w 0x4319886f004a 0x15b401a40238bba 0x13c17487710a12 0x3b43354035837a) (w 0xd6402540638e5a 0x168c0ac80730a52 0x9c08d865d006a 0x7c2e985c710de))) (q (q (w 0x18cc31380130c7e 0xcc041404b8002 0x12441d280798eb6 0x5e403881130316) (w 0x46c03181a50096 0x171c01180350b46 0x94013886f0ba6 0x189c32e80010c66)) (q (w 0x12e00f80130c7e 0x21bc39680ed0eed 0x3c430d816480fb 0x1e2041c2c9008e) (w 0x1d743ef407980e2 0x20c03c82d7074a 0x15b403e81130342 0x1c4283850909ba)))) (q (q (q (w 0x85416c822d0e7a 0x168c0de811b0096 0x174c2e38023006a 0x18cc012802710de) (w 0x18fc313865d0002 0x1e2025c01f0026 0x44c0ac814f0316 0x55c087835680e3)) (q (w 0x1c439680a900c6 0xdfc1ce807700e6 0x168c025886b070a 0x192c08d8023006a) (w 0x9c31385d30b8e 0x21bc01280130c7e 0x7c00086330cba 0xa7c1d280708047))) (q (q (w 0x44433d8211020a 0x15c2d1824100de 0x4319865304c2 0x18fc08d865d003e) (w 0x1a9a025c86f0026 0x19ec0ac829f0316 0x168c120806f029e 0x384073804b006a)) (q (w 0x8c2a480c50192 0x189c2e985c70236 0x94009863f004e 0x4319865d10de) (w 0x1742484023803e 0x9c32c86150ca6 0x7c2ee865d004a 0xe6c00086330c4e)))))) (q (q (q (q (q (w 0x4c31f80230746 0x12c217848c8097 0x8c01f839b0746 0x18fc01385d30b8e) (w 0x8e00086330026 0x10cc0d781ab0089 0x1b8424a807b0c2e 0xeac17a82fd04f2)) (q (w 0xd32022c27b0236 0x14fc04e84bb0abe 0x12e03980710a86 0x21ac1c283a10cca) (w 0x18cc32c861506c2 0x18fc08d801f0002 0x10ca031c86f0026 0x15241208495029e))) (q (q (w 0x18c1d5804505ea 0x8c08d830b001a 0x168c30a865900ba 0x1774329826100ae) (w 0x9401385d30b8e 0x1974000863310de 0x7c009863f0c4e 0x4a40d581a8808b)) (q (w 0x3d402a815b03fe 0x2b4145853a80c7 0xbd404e8063015e 0x11401f85eb070a) (w 0x98402e80570b46 0x196430a86530426 0x171c325811b0616 0x18fc01386270ba6)))) (q (q (q (w 0x197443780250026 0x177400f80010c66 0x108c0e840458046 0x15b429381db0fbe) (w 0x141428486cf0b1e 0x85416c873d0306 0xac0ab809d03fe 0x1b8403d861701ea)) (q (w 0xeac16b82fd06a2 0x9ec08d86590c2a 0x11401a85a30046 0x9c43785d30b8e) (w 0x19740008633004a 0x7c009863f0c4e 0x55c08783ce80c7 0x1cc038872d0152))) (q (q (w 0xe141bf83a1090a 0x46c13d806310d6 0xd42d18023001a 0x9443780450c96) (w 0x7c2e985c70cba 0x9c00086330c4e 0x73a031c0130c7e 0x7cc09b8029076e)) (q (w 0x16c037845302b2 0x18c2a480c90156 0xd42d180230236 0x174c2e380450c96) (w 0x18cc012802710de 0x18fc313865d0002 0x1bb2014c01f0026 0x1e1c23b84d50176))))) (q (q (q (q (w 0x96c33886750ea2 0x1cf41e785030a0a 0x114c24a821503de 0xe14217809d013e) (w 0xa401f85eb0572 0x8c02280350b46 0x174c2e3811b0bba 0x18cc32c865d004e)) (q (w 0x18fc00f886f0002 0x8e01286270026 0x431981090bb9 0x9e31386530b8e) (w 0x9c24d83850e25 0x24009863f0046 0xa415d864a8053 0x8c00480130c7e))) (q (q (w 0x9842904027804e 0x14a415786530922 0x126c1d7870505ae 0x4bc0a34029850e) (w 0x8bc0b38165025a 0x150c28684e30976 0x192c02186530cca 0x6ec01483610616)) (q (w 0x18cc32c8615009e 0x17740008627003e 0x46c0048023050e 0x21bc009863f004e) (w 0x72401d83868053 0x3b40758033011e 0x14a403980710e5a 0x168c18281970eae)))) (q (q (q (w 0x21bc08d82870052 0x8c01380090936 0x96009863f004a 0x126c1ae886b0f01) (w 0x9c012853d0012 0x8e009863f0046 0x197400f82cd0b8d 0x11540a08526804b)) (q (w 0x76c2b9802b0456 0x185404e872d01be 0x156c32e864b0cb2 0x1dc428286cf0a06) (w 0x2f430684d90402 0x177400f86330b46 0xd1c00080250236 0x21bc01180130c7e))) (q (q (w 0x7c43668494804f 0x1364100802701ea 0xeac16b82ed0cda 0x14242b6865d037e) (w 0x168c05e860d0ee2 0x42ee801f0c66 0x9408d86c10012 0x4c31f886f068e)) (q (w 0x12404240298046 0x1304254807f00da 0x101c25685250d92 0x1c1c15c809f014e) (w 0xfc0b7871f0b06 0x142426181bf020e 0x1dc428286750f0e 0x21bc05480268057))))))) (q (q (q (q (q (q (w 0x11c3f24027804a 0x152416c802701ea 0xbdc03b824f0022 0x1374015802910d6) (w 0x1dc405e85070c1a 0x18542d181bf0bba 0x41a386330cb2 0x46c32e80090c96)) (q (w 0x4c31f801f004a 0x67a013c02310de 0x18cc306812b0d86 0x46c1a3801f0002) (w 0x194009863f004a 0x1774011886f004e 0x1cb404080208053 0x152412982f08043))) (q (q (w 0xd1c01f802101ea 0x8603283030236 0x93c00881a30129 0x841fd886b00e6) (w 0x9c18180650052 0x7c012811b0c96 0x18fc4378023068e 0x20fa008c0090026)) (q (w 0xe2c08d85e710aa 0x8c00480110936 0x2643780130c7e 0x1442008c001088d) (w 0x4542ec401386ea 0x1440268008803f 0x144421e80408043 0x89410d82bd06e2)))) (q (q (q (w 0x8e0de848f0bda 0x96373856b0329 0x1282013c1cd01d1 0x3742fd40298006) (w 0xae18581cd0d16 0x1d44338825d0641 0x1ac2a6854b012e 0xa4395805f000e)) (q (w 0x193c317862105ca 0x111c1af80090006 0x16242a040078002 0x1a1c0ef86d90242) (w 0x102422683168053 0x157c23c84770e0e 0x92429d853f0cea 0x158c1b182e50e2a))) (q (q (w 0x113409140338616 0x145c33a855b08ee 0x2b401682890a32 0xac014819d0066) (w 0x205c14c84d309ae 0x924125836306ce 0x9418587150ac6 0x8d4308826105ca)) (q (w 0x4223835f0c22 0x7643104007800e 0x5a014c0090006 0xd8c030802d005e) (w 0x158c33380ad013e 0xb9418580330bd6 0x9400084470c22 0x111c00382350052))))) (q (q (q (q (w 0x1e000861106be 0x42c00bc76b0011 0x1844000835f088e 0x582003c0070506) (w 0x1dc427a81b300a6 0x141427c84db097e 0x51401884af094e 0x1d2418581cd04d2)) (q (w 0xcaa012c0a7013e 0x16a2003c009000e 0x66400a4029806e 0x12ec2b687b7013e) (w 0x2bc19285430a7e 0xd2408d820901aa 0x18440e682690052 0x1b9a00ac2610616))) (q (q (w 0x54014c3ff0afe 0x12ca00ac30b039a 0xdcc37d402b8236 0xd2406a80c506a6) (w 0x814015845b0b6e 0x1d2402c80150276 0x2401080070022 0x1d200ac0090526)) (q (w 0x19c30480fd013a 0x16e408d82ab0412 0xa52015c3450006 0xde41de817d099e) (w 0x173c08d820900ce 0x8fc16883450b5e 0xaac259402b8056 0x67c098402b8056)))) (q (q (q (w 0x22c07e809d0bbe 0x12cc08d820900ce 0x541a287490056 0x1c01080090022) (w 0x24001801e8023 0x8a00ac001088e 0x89c2e881bd07fa 0x440de8015046e)) (q (w 0x111c30880090006 0x16400440158002 0x162c01e8664803f 0x742a385430ae2) (w 0x2c405b868b0522 0x9841fe803903ba 0xaa40e6830b037a 0xc1c682a90ba2))) (q (q (w 0x111c00a801f0c22 0x2400380110002 0x3c02a8090803b 0x46c10384530156) (w 0x16fc30785a50692 0x1994025800a801f 0x4741d78361070a 0xe6c248400b85fa)) (q (w 0x16bc2cd805d0016 0x15c18586110692 0x2e069849904c2 0x3417e851f007d) (w 0x34c005801b023a 0x1dac02b800f0932 0x6f4001826107fa 0x5400f801d0526)))))) (q (q (q (q (q (w 0x240008749088e 0x2e00880070042 0x20cc23880130da5 0x15fc2c386890ada) (w 0x8dc112821b0e52 0x3630881bd00b2 0x12cc08d808b0955 0x2c3a48447001a)) (q (w 0x8400480010022 0x1e004832b000e 0xdd4212826700d1 0x3622d80088017) (w 0x7c13086f3002d 0x3e00084470616 0x574006c00d0b6d 0x243a4800f06be))) (q (q (w 0xb1c0e14011800e 0x4e1a4849d0a2a 0x111c00f8027002d 0x3200ac0010022) (w 0x12e4234400d8e92 0x12740018609040e 0x341a48015000e 0xe007835f0012)) (q (w 0xc44332869503f1 0x161404f86710d7a 0x1442f585a70afe 0x11ac08a800b0e52) (w 0xd24003849d0616 0x3c1af8009001a 0xc000844704c2 0x2434e84ab0022)))) (q (q (q (w 0xeb41bf80128017 0xfc08d8349093a 0x1714008c11b059e 0x2c22d876b0212) (w 0xd24003849d088e 0x3c1af8009001a 0x12aa001c0030002 0x422380090eca)) (q (w 0x3e35a82928017 0x1c00482090016 0x4ea009c00d0006 0x92007c00f040e) (w 0x16400781cd0052 0x2400985eb0016 0xc1858611086e 0x111c006800706be))) (q (q (w 0x640ae400b8002 0x2c0038009001a 0x81c1f1861e8027 0xc31480130c02) (w 0x1c004800d0692 0x4c00240158016 0xd2c1038001088e 0x1c005849d002a)) (q (w 0x177a002c009001a 0x46c060836108b2 0xc2c30781270b92 0xd2c1038001088e) (w 0x1c005849d002a 0x160028009001a 0x461a4849d0021 0x4400781270b89))))) (q (w 0x34005800508b6 0x1c004830b0006 0x1ccc000c001088e 0x192c00081248007) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h42 h44 h46 h50 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1424,(R u101 (R u85 Z2736 85) 101),Z4053⟩,⟨Z333,Z1817,(R (R Z3234 u59 59) u64 64),Z333⟩,⟨Z651,Z2054,Z3579,Z651⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2413,Z3874,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1560 32),Z2814,Z4107⟩,⟨(R u42 Z472 42),(R u101 Z1896 101),(R (R Z3313 u96 96) u126 126),(R u42 Z472 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2191 u44 44) u59 59),Z3660,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1157 85),Z2469,(R Z3910 u50 50),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1678 1) 37),(R (R Z2885 u52 52) u64 64),Z4140⟩,⟨Z533,(R u37 Z1974 37),Z3372,Z533⟩,⟨Z943,Z2258,Z3722,Z943⟩,⟨(R u32 Z1202 32),(R (R Z2618 u52 52) u59 59),(R Z3940 u79 79),(R u32 Z1202 32)⟩⟩,⟨⟨Z183,Z1773,(R (R u122 (R Z2998 u106 106) 122) u126 126),(R Z4166 u60 60)⟩,⟨Z595,Z2022,Z3514,Z595⟩,⟨(R Z1010 u28 28),Z2382,Z3792,(R Z1010 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2683,Z3986,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1440,(R u62 Z2768 62),Z4058⟩,⟨(R Z378 u16 16),(R (R Z1843 u44 44) u52 52),Z3247,(R Z378 u16 16)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z2060,Z3617,(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u85 Z1103 85),Z2425,Z3878,(R u85 Z1103 85)⟩⟩,⟨⟨Z87,Z1572,Z2837,Z4113⟩,⟨Z486,(R u101 Z1932 101),Z3321,Z486⟩,⟨(R u85 (R u65 Z868 65) 85),Z2201,Z3670,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),Z2482,(R Z3919 u79 79),(R u85 Z1167 85)⟩⟩,⟨⟨Z147,(R u42 Z1723 42),Z2910,(R Z4144 u50 50)⟩,⟨Z546,(R u101 Z1988 101),Z3434,Z546⟩,⟨Z954,Z2268,Z3756,Z954⟩,⟨Z1224,(R (R Z2641 u113 113) u123 123),Z3960,Z1224⟩⟩,⟨⟨Z188,Z1785,(R Z3103 u123 123),Z188⟩,⟨Z601,Z2030,Z3524,Z601⟩,⟨Z1018,Z2388,Z3826,Z1018⟩,⟨(R (R Z1364 u28 28) u59 59),Z2688,(R Z4012 u60 60),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1481 85),Z2795,(R Z4087 u50 50)⟩,⟨Z403,Z1866,(R (R Z3260 u123 123) u125 125),Z403⟩,⟨Z719,(R u57 Z2076 57),Z3635,Z719⟩,⟨(R u85 Z1107 85),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3882,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2850,Z4129⟩,⟨Z519,(R u101 Z1938 101),Z3327,Z519⟩,⟨(R Z906 u50 50),(R Z2218 u105 105),Z3710,(R Z906 u50 50)⟩,⟨Z1182,Z2486,Z3928,Z1182⟩⟩,⟨⟨Z161,Z1751,(R u57 Z2925 57),Z4150⟩,⟨Z558,(R u101 Z1998 101),Z3488,Z558⟩,⟨Z970,Z2276,Z3762,Z970⟩,⟨(R u57 Z1245 57),Z2674,(R Z3969 u79 79),(R u57 Z1245 57)⟩⟩,⟨⟨Z287,Z1801,(R u57 Z3117 57),Z287⟩,⟨Z611,Z2044,Z3568,Z611⟩,⟨Z1039,Z2394,Z3832,Z1039⟩,⟨Z1373,Z2692,(R Z4026 u50 50),Z1373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1556 32),Z2806,Z4102⟩,⟨(R u65 Z434 65),(R u37 (R Z1888 u5 5) 37),Z3296,(R u65 Z434 65)⟩,⟨Z814,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3653,Z814⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3886,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2863,Z4134⟩,⟨Z529,Z1958,Z3337,Z529⟩,⟨Z930,Z2254,Z3716,Z930⟩,⟨(R u32 Z1197 32),(R Z2590 u113 113),Z3933,(R u32 Z1197 32)⟩⟩,⟨⟨Z176,(R Z1763 u106 106),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4156 u60 60)⟩,⟨(R (R Z586 u16 16) u28 28),Z2016,Z3505,(R (R Z586 u16 16) u28 28)⟩,⟨Z983,(R (R Z2325 u105 105) u125 125),Z3774,Z983⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2678,(R Z3974 u79 79),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z293,Z1812,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),Z293⟩,⟨Z615,Z2049,Z3574,Z615⟩,⟨(R u85 Z1060 85),Z2401,Z3861,(R u85 Z1060 85)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u37 (R u21 Z2710 21) 37),Z4040,(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1428,(R u101 (R u85 Z2742 85) 101),Z4055⟩,⟨(R (R Z352 u69 69) u79 79),Z1818,(R (R Z3236 u59 59) u64 64),(R (R Z352 u69 69) u79 79)⟩,⟨Z654,Z2055,Z3614,Z654⟩,⟨Z1076,Z2414,Z3875,Z1076⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1561 32),Z2816,Z4108⟩,⟨(R u42 Z475 42),(R u101 (R Z1904 u69 69) 101),(R (R Z3314 u96 96) u126 126),(R u42 Z475 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2193 u44 44) u59 59),Z3661,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),Z2473,(R Z3915 u60 60),(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),Z2894,(R Z4141 u50 50)⟩,⟨Z534,Z1983,Z3395,Z534⟩,⟨Z944,Z2259,Z3724,Z944⟩,⟨Z1215,(R (R Z2619 u52 52) u59 59),Z3944,Z1215⟩⟩,⟨⟨Z184,Z1774,(R u122 Z3090 122),Z184⟩,⟨Z597,Z2023,Z3515,Z597⟩,⟨(R (R Z1011 u28 28) u52 52),Z2383,Z3810,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1341,Z2684,(R Z4001 u50 50),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1442 u96 96),(R Z2776 u50 50),Z4061⟩,⟨Z396,Z1845,Z3257,Z396⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R u57 (R u42 Z2067 42) 57),Z3618,(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u85 Z1104 85),(R Z2434 u79 79),Z3879,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1592,Z2838,Z4124⟩,⟨Z496,(R u101 Z1933 101),Z3322,Z496⟩,⟨Z883,Z2205,Z3680,Z883⟩,⟨(R u85 Z1168 85),Z2483,Z3922,(R u85 Z1168 85)⟩⟩,⟨⟨Z151,(R u42 Z1727 42),Z2911,(R (R Z4145 u50 50) u60 60)⟩,⟨Z547,(R u101 Z1995 101),Z3439,Z547⟩,⟨Z956,Z2269,Z3758,Z956⟩,⟨(R Z1230 u96 96),(R (R Z2642 u113 113) u123 123),(R Z3963 u79 79),(R Z1230 u96 96)⟩⟩,⟨⟨Z258,Z1796,(R u62 (R u57 Z3106 57) 62),Z258⟩,⟨Z606,Z2031,Z3563,Z606⟩,⟨Z1025,Z2389,Z3827,Z1025⟩,⟨(R (R Z1365 u28 28) u59 59),Z2689,Z4016,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1548 u96 96) u126 126),Z2798,(R Z4088 u50 50)⟩,⟨Z404,Z1868,(R Z3261 u125 125),Z404⟩,⟨Z723,(R u57 Z2080 57),Z3639,Z723⟩,⟨(R u85 Z1108 85),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3883,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2855,(R Z4130 u60 60)⟩,⟨Z524,(R u101 Z1940 101),Z3328,Z524⟩,⟨Z922,(R (R Z2219 u105 105) u123 123),Z3712,Z922⟩,⟨(R u32 Z1187 32),Z2487,Z3930,(R u32 Z1187 32)⟩⟩,⟨⟨Z163,Z1754,(R u57 Z2926 57),(R Z4151 u60 60)⟩,⟨(R Z559 u79 79),(R u101 Z2000 101),Z3491,(R Z559 u79 79)⟩,⟨Z971,(R Z2299 u46 46),Z3763,Z971⟩,⟨(R u57 Z1248 57),Z2675,(R Z3971 u79 79),(R u57 Z1248 57)⟩⟩,⟨⟨Z288,Z1808,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z288⟩,⟨Z612,Z2045,Z3569,Z612⟩,⟨Z1040,Z2395,Z3833,Z1040⟩,⟨Z1375,Z2693,Z4030,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1557 32),Z2811,Z4104⟩,⟨(R (R Z455 u89 89) u105 105),(R u101 Z1889 101),Z3298,(R (R Z455 u89 89) u105 105)⟩,⟨Z816,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3654,Z816⟩,⟨(R u21 Z1131 21),Z2462,Z3895,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1666 1) 37),(R (R Z2880 u52 52) u64 64),Z4135⟩,⟨Z530,(R u37 Z1960 37),Z3339,Z530⟩,⟨Z934,Z2255,Z3718,Z934⟩,⟨(R u32 Z1199 32),Z2594,Z3934,(R u32 Z1199 32)⟩⟩,⟨⟨Z178,Z1765,(R u122 (R u121 Z2974 121) 122),(R Z4157 u60 60)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2017,Z3509,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z985,Z2359,Z3784,Z985⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2679,(R Z3977 u79 79),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z1813,Z3211,(R Z298 u69 69)⟩,⟨Z616,Z2051,Z3575,Z616⟩,⟨(R u85 Z1062 85),Z2406,Z3866,(R u85 Z1062 85)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u37 (R u21 Z2716 21) 37),(R Z4042 u50 50),(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1429,Z2753,Z4056⟩,⟨(R Z374 u16 16),(R (R Z1839 u44 44) u52 52),Z3245,(R Z374 u16 16)⟩,⟨(R (R Z670 u69 69) u79 79),Z2057,Z3615,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),Z2416,Z3876,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1562 32),Z2823,Z4110⟩,⟨(R u42 Z478 42),Z1905,(R (R Z3316 u96 96) u126 126),(R u42 Z478 42)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2194 u44 44) u59 59),Z3665,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1159 85),Z2478,Z3917,(R u85 Z1159 85)⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1698 65) 101),Z2906,(R Z4142 u50 50)⟩,⟨Z541,(R u101 Z1985 101),Z3424,Z541⟩,⟨Z945,Z2266,Z3735,Z945⟩,⟨Z1220,Z2630,(R Z3953 u50 50),Z1220⟩⟩,⟨⟨Z185,Z1775,(R u122 Z3091 122),Z185⟩,⟨Z599,Z2028,Z3517,Z599⟩,⟨(R (R Z1014 u28 28) u52 52),Z2386,Z3816,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1353,Z2685,(R Z4002 u50 50),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1446 u96 96),Z2791,(R Z4062 u60 60)⟩,⟨Z400,Z1853,(R (R Z3258 u123 123) u125 125),Z400⟩,⟨Z715,(R u57 (R u42 Z2070 42) 57),Z3619,Z715⟩,⟨(R u85 Z1105 85),Z2435,Z3880,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1597,Z2840,(R Z4125 u50 50)⟩,⟨(R Z510 u106 106),(R u101 Z1934 101),Z3323,(R Z510 u106 106)⟩,⟨Z894,Z2214,Z3707,Z894⟩,⟨(R u85 Z1170 85),Z2484,Z3923,(R u85 Z1170 85)⟩⟩,⟨⟨Z158,(R Z1735 u50 50),(R u57 Z2923 57),(R Z4147 u50 50)⟩,⟨Z548,(R u101 Z1996 101),Z3454,Z548⟩,⟨Z957,(R Z2270 u106 106),Z3759,Z957⟩,⟨(R u57 Z1239 57),(R (R Z2644 u113 113) u123 123),(R Z3964 u79 79),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z272 u5 5),Z1799,(R u62 (R u57 Z3111 57) 62),(R Z272 u5 5)⟩,⟨Z607,Z2042,Z3564,Z607⟩,⟨Z1036,Z2391,Z3829,Z1036⟩,⟨(R (R Z1366 u28 28) u59 59),Z2690,Z4017,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1553,(R Z2803 u126 126),(R Z4097 u60 60)⟩,⟨Z405,Z1869,(R (R Z3263 u123 123) u125 125),Z405⟩,⟨Z737,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3641,Z737⟩,⟨(R u85 Z1109 85),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3884,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2856,Z4132⟩,⟨Z525,(R u101 Z1941 101),Z3331,Z525⟩,⟨Z925,(R (R Z2220 u105 105) u123 123),Z3713,Z925⟩,⟨Z1189,(R Z2511 u50 50),Z3931,Z1189⟩⟩,⟨⟨Z172,(R Z1760 u106 106),(R u57 Z2927 57),Z4153⟩,⟨(R Z560 u79 79),Z2009,Z3495,(R Z560 u79 79)⟩,⟨Z972,(R u101 Z2304 101),Z3764,Z972⟩,⟨(R u57 Z1251 57),Z2676,(R Z3972 u79 79),(R u57 Z1251 57)⟩⟩,⟨⟨Z290,Z1809,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z290⟩,⟨Z613,Z2046,Z3570,Z613⟩,⟨Z1041,Z2399,Z3835,Z1041⟩,⟨Z1384,Z2696,(R Z4031 u60 60),Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1558 32),Z2812,Z4105⟩,⟨Z459,(R u101 Z1891 101),Z3307,Z459⟩,⟨Z818,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3656,Z818⟩,⟨(R u21 Z1142 21),Z2466,Z3902,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1672 1) 37),(R (R Z2881 u52 52) u64 64),Z4137⟩,⟨Z531,(R u37 Z1971 37),Z3341,Z531⟩,⟨Z936,Z2256,Z3719,Z936⟩,⟨(R u32 Z1200 32),(R (R Z2615 u52 52) u59 59),(R Z3937 u60 60),(R u32 Z1200 32)⟩⟩,⟨⟨Z181,Z1770,(R u122 (R u121 Z2976 121) 122),(R Z4162 u60 60)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2019,Z3510,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z989,Z2370,Z3787,Z989⟩,⟨(R (R Z1312 u28 28) u58 58),Z2680,(R (R Z3978 u60 60) u79 79),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z300,Z1814,(R (R Z3232 u59 59) u64 64),Z300⟩,⟨Z617,Z2052,Z3577,Z617⟩,⟨(R u85 Z1066 85),Z2409,Z3868,(R u85 Z1066 85)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u37 (R u21 Z2719 21) 37),(R Z4047 u60 60),(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1430,(R u62 Z2767 62),(R Z4057 u50 50)⟩,⟨(R Z377 u16 16),(R (R Z1842 u44 44) u52 52),Z3246,(R Z377 u16 16)⟩,⟨Z671,Z2058,Z3616,Z671⟩,⟨(R u21 Z1083 21),Z2420,Z3877,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1563 32),Z2825,(R Z4111 u60 60)⟩,⟨(R u42 Z479 42),(R u37 Z1911 37),Z3319,(R u42 Z479 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2195 u44 44) u59 59),Z3668,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1166 85),Z2480,Z3918,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,Z1712,Z2907,(R Z4143 u50 50)⟩,⟨Z542,(R u101 Z1986 101),Z3427,Z542⟩,⟨Z946,Z2267,Z3753,Z946⟩,⟨Z1221,Z2639,(R Z3958 u60 60),Z1221⟩⟩,⟨⟨Z187,Z1782,(R u122 Z3094 122),Z187⟩,⟨Z600,Z2029,Z3521,Z600⟩,⟨(R (R Z1015 u28 28) u52 52),Z2387,Z3823,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2686,(R Z4011 u60 60),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),Z2792,Z4064⟩,⟨Z401,Z1865,(R (R Z3259 u123 123) u125 125),Z401⟩,⟨Z718,(R u57 (R u42 Z2074 42) 57),Z3620,Z718⟩,⟨(R u85 Z1106 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3881,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2849,Z4126⟩,⟨Z512,(R u101 Z1936 101),Z3325,Z512⟩,⟨Z897,(R (R Z2217 u105 105) u123 123),Z3708,Z897⟩,⟨(R u85 Z1171 85),Z2485,Z3924,(R u85 Z1171 85)⟩⟩,⟨⟨Z160,Z1750,(R u57 Z2924 57),Z4148⟩,⟨Z554,(R u101 Z1997 101),Z3458,Z554⟩,⟨Z969,(R Z2273 u106 106),Z3760,Z969⟩,⟨(R u57 Z1242 57),(R (R Z2646 u113 113) u123 123),(R Z3965 u79 79),(R u57 Z1242 57)⟩⟩,⟨⟨Z284,Z1800,(R u62 (R u57 Z3112 57) 62),Z284⟩,⟨Z610,Z2043,Z3566,Z610⟩,⟨Z1037,Z2392,Z3830,Z1037⟩,⟨Z1372,Z2691,Z4018,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1554 32),(R Z2804 u126 126),(R Z4098 u60 60)⟩,⟨(R u1 Z408 1),Z1870,Z3295,(R u1 Z408 1)⟩,⟨Z742,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3652,Z742⟩,⟨(R u85 Z1111 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3885,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2859,(R Z4133 u50 50)⟩,⟨Z528,Z1957,Z3333,Z528⟩,⟨Z928,(R (R Z2222 u105 105) u123 123),Z3715,Z928⟩,⟨(R u32 Z1193 32),(R u122 Z2581 122),(R Z3932 u50 50),(R u32 Z1193 32)⟩⟩,⟨⟨Z175,(R Z1762 u106 106),(R u57 Z2928 57),Z4154⟩,⟨Z565,Z2011,Z3501,Z565⟩,⟨Z982,(R u101 Z2317 101),Z3773,Z982⟩,⟨Z1288,Z2677,(R (R Z3973 u50 50) u79 79),Z1288⟩⟩,⟨⟨Z291,Z1811,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),Z291⟩,⟨Z614,Z2048,Z3572,Z614⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2400,Z3854,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1388 u89 89),Z2698,Z4034,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1559 32),Z2813,(R Z4106 u50 50)⟩,⟨(R u42 Z469 42),(R u101 Z1895 101),(R (R Z3312 u96 96) u126 126),(R u42 Z469 42)⟩,⟨Z821,Z2170,Z3658,Z821⟩,⟨(R u85 Z1156 85),Z2467,Z3906,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1677 1) 37),(R (R Z2884 u52 52) u64 64),(R Z4138 u60 60)⟩,⟨Z532,(R u37 Z1972 37),Z3352,Z532⟩,⟨Z941,Z2257,Z3721,Z941⟩,⟨Z1201,(R (R Z2616 u52 52) u59 59),Z3939,Z1201⟩⟩,⟨⟨Z182,Z1771,(R u122 (R u121 Z2981 121) 122),Z4164⟩,⟨Z594,Z2020,Z3512,Z594⟩,⟨Z990,(R (R Z2380 u106 106) u126 126),Z3789,Z990⟩,⟨(R (R Z1313 u30 30) u58 58),Z2682,(R Z3980 u79 79),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z308,Z1815,(R (R Z3233 u59 59) u64 64),Z308⟩,⟨Z618,Z2053,Z3578,Z618⟩,⟨(R u85 Z1068 85),Z2411,Z3873,(R u85 Z1068 85)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u37 (R u21 Z2720 21) 37),Z4049,(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

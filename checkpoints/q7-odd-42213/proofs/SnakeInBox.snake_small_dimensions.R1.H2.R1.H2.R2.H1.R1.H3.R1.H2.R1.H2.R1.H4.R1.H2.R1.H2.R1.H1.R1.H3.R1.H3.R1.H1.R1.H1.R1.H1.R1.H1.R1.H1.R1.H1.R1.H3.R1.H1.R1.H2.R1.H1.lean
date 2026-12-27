import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 8412670170696942895236) (lf 8707908163813707907236)) (node (node (lf 13490004101) (lf 100065222246416) (lf 13490004101) (lf 13490004101)) (lf 1925293) (lf 14027432077) (lf 16040714415)) (node (node (lf 46731190509587) (lf 1925155) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 12544200348022960848916) (lf 2056411)) (node (node (lf 120409073901723) (lf 16913031292) (lf 120409073901723) (lf 120409073901723)) (lf 16980091037) (lf 139103053652125) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 16040730831) (lf 2056437)) (node (node (lf 14295474325) (lf 126455112319016) (lf 14295474325) (lf 14295474325)) (lf 1098977826827436180) (lf 12617996332616565440534) (lf 9445872513900345000124)) (node (node (lf 121506572181645) (lf 16644735060) (lf 121506572181645) (lf 121506572181645)) (lf 1564847) (lf 123710025195735) (lf 3326241))) (node (node (node (lf 1543577607) (lf 3424615) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 1477224663142137864) (lf 1117020816129196200)) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 6510223377) (lf 16712114405)) (node (node (lf 10256632915856606773254) (lf 16644472884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1107989974220062870) (lf 14967070875) (lf 1153056760510791870)) (node (node (lf 86441664369572614550765582) (lf 15772450916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17181409456) (lf 8265145767599913156766) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 1925325) (lf 68726792429645)) (node (node (lf 936845489248256136) (lf 12215148598) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702673) (lf 5704933395) (lf 16577781975)) (node (node (lf 10067542152) (lf 14227767363) (lf 10067542152) (lf 10067542152)) (lf 68723570860061) (lf 68725718556701) (lf 3252619)) (node (lf 1335331) (lf 55531042086981) (lf 140752589668560) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 56630151028807) (lf 1892455)) (node (node (lf 110512261177481) (lf 116557896908816) (lf 110512261177481) (lf 110512261177481)) (lf 1532067) (lf 15906611405) (lf 202317522370608)) (node (node (lf 46732801187861) (lf 2031779) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 1098999269653364932) (lf 68727732019293)) (node (node (lf 981886983818403986) (lf 125357748158536) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 118211393151111) (lf 128108608659657)) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218125) (lf 13893165199) (lf 2056439)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 1108007568553951382) (lf 17249034479)) (node (node (lf 990895282651873428) (lf 126458199326806) (lf 990895282651873428) (lf 990895282651873428)) (lf 12819292335) (lf 15101321431) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 128107132035209) (lf 876643)) (node (node (lf 927837191354318991) (lf 117658348077086) (lf 927837191354318991) (lf 927837191354318991)) (lf 11745419407) (lf 123709085556937) (lf 16980549845)) (node (node (lf 14429642899) (lf 109963377180726) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 1810525) (lf 2105597)) (node (node (lf 122606218076303) (lf 15772467302) (lf 122606218076303) (lf 122606218076303)) (lf 680003) (lf 12986944728738600452128) (lf 3522869))) (node (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (lf 128104984289445) (lf 1794243) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 13422362659) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 797232803100295312) (lf 14698586323) (lf 1153058410315284712)) (node (node (lf 1228936) (lf 15033172035) (lf 1228936) (lf 1228936)) (lf 68723570745373) (lf 139103053766869) (lf 3350935)) (node (lf 811043) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 56630687948871) (lf 1612349146650951718)) (node (node (lf 15944059559941) (lf 16644177936) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 1695823) (lf 1007715)) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 1711436586065690716)) (node (node (lf 51129237069845) (lf 16644636744) (lf 51129237069845) (lf 51129237069845)) (lf 1432179320012783646) (lf 53332690034775) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 25840603766799) (lf 15771861020) (lf 25840603766799) (lf 25840603766799)) (lf 7449485359) (lf 1712209) (lf 2056419)) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973036613654) (lf 1794139) (lf 17248936159)) (node (node (lf 52229017165847) (lf 138552827412566) (lf 52229017165847) (lf 52229017165847)) (lf 17248542909) (lf 15101321375) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 1044945627757707400) (lf 1925347)) (node (node (lf 82209907429036952849072136) (lf 10604077086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 1008921229322191048) (lf 16443416757)) (node (node (lf 12282159239) (lf 125356540198966) (lf 12282159239) (lf 12282159239)) (lf 12819325083) (lf 51133398294557) (lf 141304224751841)) (node (node (lf 999903581552459926) (lf 2031851) (lf 999903581552459926) (lf 999903581552459926)) (lf 1728707) (lf 1585320401323032608) (lf 3473719))) (node (node (node (lf 9731907719) (lf 3539325) (lf 9731907719) (lf 9731907719)) (lf 1044931881915957412) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 8043744303020015894674) (lf 140754200477928)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 139103322218709) (lf 3482023)) (node (lf 1859747) (lf 117111478853765) (lf 1603340847750594596) (lf 3539273)))) (node (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 9887797121271134789636) (lf 10940022812) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12685025453) (lf 7449862223) (lf 811059)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 134702859460773) (lf 1540282755446358086) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 125358553464916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819292335) (lf 53332689936415) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 12101424440460528091144) (lf 136904835670185)) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 6510223437) (lf 1859763)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 14967087323) (lf 1153058960071049438)) (node (node (lf 52231030431767) (lf 15772418144) (lf 52231030431767) (lf 52231030431767)) (lf 140750240579760) (lf 14967038159) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (lf 1333091880732508196) (lf 12175328519692063703106) (lf 7315693645)) (node (node (lf 114910844559497) (lf 11275624488) (lf 114910844559497) (lf 114910844559497)) (lf 3288719377) (lf 1008921229187940496) (lf 16712130743)) (node (node (lf 118209782145171) (lf 16644489270) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 68725987057741) (lf 3162371)) (node (lf 53328528793629) (lf 55530505183301) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 9731907717) (lf 9663963152) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 13503516619794991923246)) (node (node (lf 14161240211) (lf 15301640227) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 120407194837147) (lf 1925315) (lf 120407194837147) (lf 120407194837147)) (lf 12685058205) (lf 139103322218653) (lf 3178761)) (node (lf 29139809902597) (lf 125907840311429) (lf 130307766132933) (lf 3342667))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 9003056068993060733092)) (node (node (lf 110512261111941) (lf 9664225296) (lf 110512261111941) (lf 110512261111941)) (lf 1433763) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 46732801122323) (lf 1335403) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1531274456545656852) (lf 2056379)) (node (node (lf 837756402579759250) (lf 116561655005256) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996946589) (lf 9298167940976811344076) (lf 3358995))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 118210990497927) (lf 9076870068535266164902)) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 14027448463) (lf 2007267)) (node (node (lf 12147925125) (lf 11275165736) (lf 12147925125) (lf 12147925125)) (lf 9002857884217955877012) (lf 122609976533143) (lf 9445872513899808129212)) (node (node (lf 121508719730829) (lf 138552693194836) (lf 121508719730829) (lf 121508719730829)) (lf 1564831) (lf 15101321435) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 128107132035271) (lf 1117020815994978472)) (node (node (lf 113811198828687) (lf 13087522846) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 123709085573321) (lf 16712114389)) (node (node (lf 10256777031044682629126) (lf 138550545711156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9076653868811560468630) (lf 14698569883) (lf 1126035162746568894)) (node (node (lf 87421577519247) (lf 16644866148) (lf 87421577519247) (lf 87421577519247)) (lf 1597507) (lf 1843297) (lf 3424565))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 1695939) (lf 68726792429613)) (node (node (lf 936845489248239752) (lf 1597475) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686313) (lf 6107619411) (lf 16577781943)) (node (node (lf 10067542152) (lf 14228676692) (lf 10067542152) (lf 10067542152)) (lf 33538661785629) (lf 123709890978005) (lf 3260675)) (node (lf 303139) (lf 55531042021381) (lf 140752589652176) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 56630687899719) (lf 1612349146651181126)) (node (node (lf 13490266249) (lf 117657408552976) (lf 13490266249) (lf 13490266249)) (lf 1925307) (lf 14832738445) (lf 1657385143260282928)) (node (node (lf 46732801122309) (lf 16912449571) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125476) (lf 990909030104334484) (lf 68727732019261)) (node (node (lf 981886983952621714) (lf 126457259802696) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 9298154428528259072156) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 127008023044231) (lf 128108608659625)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 16040845519) (lf 2023651)) (node (node (lf 117108525670533) (lf 100067638165556) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 1108003719927611542) (lf 17249034463)) (node (node (lf 990895282651873420) (lf 14362173526) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819292319) (lf 123710025162911) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (lf 8486322021408760414342) (lf 1044949476249747652) (lf 1007723)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 114912724066449) (lf 16980549813)) (node (node (lf 10671546503) (lf 116560447045686) (lf 10671546503) (lf 10671546503)) (lf 12685107379) (lf 53332555817045) (lf 17249018081)) (node (node (lf 122608365592731) (lf 16644882534) (lf 122608365592731) (lf 122608365592731)) (lf 811075) (lf 1585320401457348640) (lf 3359031))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 128104447385737) (lf 1925339) (lf 139104127393965)) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14295916691) (lf 1153058410315284712)) (node (node (lf 1212552) (lf 15033983072) (lf 1212552) (lf 1212552)) (lf 12685107381) (lf 121510733455517) (lf 3391749)) (node (lf 1351843) (lf 125907840344261) (lf 15504023779) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 56630151012359) (lf 128108608643239)) (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 5436465223) (lf 1007699)) (node (node (lf 12147925139) (lf 11274838056) (lf 12147925139) (lf 12147925139)) (lf 1387141674136010772) (lf 1098999269653250196) (lf 1711436586065690684)) (node (node (lf 33537050976269) (lf 138551887888456) (lf 33537050976269) (lf 33537050976269)) (lf 12819325111) (lf 53332690034719) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 1646665) (lf 136904835899593)) (node (node (lf 43432789811215) (lf 16644276252) (lf 43432789811215) (lf 43432789811215)) (lf 4228243495) (lf 53331750412361) (lf 2056403)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 6376104027) (lf 17248805055)) (node (node (lf 52231030448159) (lf 125359358771296) (lf 52231030448159) (lf 52231030448159)) (lf 17248542897) (lf 14967070935) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 1044949476249747592) (lf 2056427)) (node (node (lf 82209907429036952849055752) (lf 16644292638) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 941365585509941392) (lf 2040055)) (node (node (lf 14429642887) (lf 126456051843126) (lf 14429642887) (lf 14429642887)) (lf 16845889723) (lf 53332555767885) (lf 17249050873)) (node (node (lf 999903581552459918) (lf 16912449643) (lf 999903581552459918) (lf 999903581552459918)) (lf 1859779) (lf 123710025212113) (lf 3506487))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 1044928033423917192) (lf 7315497029) (lf 1957999)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 1744981) (lf 140754200461544)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 123709890928797) (lf 3514795)) (node (lf 1351717) (lf 125907571875973) (lf 1603336999258325028) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 118211393167559) (lf 9076870068535266394310)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 100949364644900102929432590) (lf 679987)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 1540282755446358038) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 126458065109076) (lf 103914386186389) (lf 103914386186389)) (lf 12819292319) (lf 52232909938719) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 12101424440460528091144) (lf 1117020816129425608)) (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 6510223433) (lf 1728691)) (node (node (lf 30238650327047) (lf 126455917625396) (lf 30238650327047) (lf 30238650327047)) (lf 1107989974220161190) (lf 14832853203) (lf 1153058960071049406)) (node (node (lf 86441664234464075638292494) (lf 16644833376) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 17181425852) (lf 122609976598687) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 1333088032240467976) (lf 1695949) (lf 7315693613)) (node (node (lf 792713258540826760) (lf 12080021539) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288703017) (lf 1728595) (lf 2023655)) (node (node (lf 118208171532423) (lf 138550679928886) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 68725987057693) (lf 3187075)) (node (lf 53328528793617) (lf 55531042054213) (lf 123709958095056) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 14027432133) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 15302156388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 12544200348022960848916) (lf 2072827)) (node (node (lf 120409073885339) (lf 2031683) (lf 120409073885339) (lf 120409073885339)) (lf 16980091061) (lf 139103053717709) (lf 3244301)) (node (lf 55528894308389) (lf 125908377182341) (lf 128108474179749) (lf 3457357))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 1630279) (lf 9003074083391570215076)) (node (node (lf 11342585993) (lf 13087408144) (lf 11342585993) (lf 11342585993)) (lf 1532079) (lf 15906480325) (lf 7449976881)) (node (node (lf 29139004465157) (lf 1925283) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 117112149942421) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 117661166649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 8265136760400524181660) (lf 3490067))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 127007083520135) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 14966972615) (lf 2007251)) (node (node (lf 14295408773) (lf 15771959336) (lf 14295408773) (lf 14295408773)) (lf 1098981675319459988) (lf 1108007568553951430) (lf 9335178535360133824700)) (node (node (lf 846763051944411276) (lf 123159664394326) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325111) (lf 123710025195679) (lf 3211559))) (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 128106595147913) (lf 893035)) (node (node (lf 927828394321764486) (lf 109961766567966) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040468655) (lf 114912858284177) (lf 16712114357)) (node (node (lf 10671546515) (lf 12214362166) (lf 10671546515) (lf 10671546515)) (lf 4228358203) (lf 16846119067) (lf 17249050873)) (node (node (lf 105014032031895) (lf 138553766936676) (lf 105014032031895) (lf 105014032031895)) (lf 565315) (lf 53332689952801) (lf 3473717))) (node (node (node (lf 40133315338247) (lf 3375485) (lf 40133315338247) (lf 40133315338247)) (lf 128104447402121) (lf 1794255) (lf 139104127590605)) (node (node (lf 1204243) (lf 1335363) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 5839151123) (lf 16577650871)) (node (node (lf 1228948) (lf 14362001475) (lf 1228948) (lf 1228948)) (lf 68723570810925) (lf 139103322218715) (lf 3293443)) (node (lf 319523) (lf 97926681079912863791333380) (lf 1859683) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 47833655336967) (lf 1612349146651181094)) (node (node (lf 7379454313395251101828) (lf 123154966773776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430754) (lf 15906480269) (lf 202317522141232)) (node (node (lf 10182836931262867980292) (lf 16912769148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136125460) (lf 1098999269653364884) (lf 68727731888189)) (node (node (lf 1286173) (lf 13422649416) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 9298167940976408625308) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 14966972559) (lf 2023635)) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711958) (lf 1108007568553853078) (lf 17249001711)) (node (node (lf 990895282651824268) (lf 15772336214) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819226783) (lf 15101321423) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 1941739)) (node (node (lf 1187857) (lf 125354929586206) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 123709085556881) (lf 16443547861)) (node (node (lf 12282224791) (lf 117659958689846) (lf 12282224791) (lf 12282224791)) (lf 12685107355) (lf 68725987057755) (lf 2105593)) (node (node (lf 855771350710796430) (lf 138553901154406) (lf 855771350710796430) (lf 855771350710796430)) (lf 1614019) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289417) (lf 1053962173398220994) (lf 1135037413930598572)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 14698602707) (lf 140754200477940)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 139103053766813) (lf 3416479)) (node (lf 1368227) (lf 112713432342661) (lf 1876069) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 56630687883271) (lf 131407277777095)) (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 6375989319) (lf 1007667)) (node (node (lf 14295408787) (lf 13087604776) (lf 14295408787) (lf 14295408787)) (lf 103915996995749) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 85837127537679366701088780) (lf 117661971955796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819325087) (lf 53332690001999) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 138548935098396) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 6510223439) (lf 2056371)) (node (node (lf 30238650327059) (lf 117659824472116) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 8255168603) (lf 16846282943)) (node (node (lf 34636696870935) (lf 126458870415456) (lf 34636696870935) (lf 34636696870935)) (lf 17248526513) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (lf 26940786647049) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 97316511015053) (lf 138549069316126) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 1008921229322190992) (lf 16712130791)) (node (node (lf 14429905047) (lf 12214689846) (lf 14429905047) (lf 14429905047)) (lf 12550824091) (lf 68725987057749) (lf 17249050849)) (node (node (lf 999903581552427150) (lf 16913358972) (lf 999903581552427150) (lf 999903581552427150)) (lf 1613893) (lf 141302345490653) (lf 3522871))) (node (node (node (lf 11342520455) (lf 85771570872336) (lf 11342520455) (lf 11342520455)) (lf 1044931881915957384) (lf 7315628109) (lf 7449927759)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 51132995624981) (lf 2056315)) (node (node (lf 87421711769747) (lf 1925187) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 139103322218701) (lf 3547567)) (node (lf 29140078370853) (lf 125908377247941) (lf 1603340847750348836) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 127007486189767) (lf 9076870068535266394278)) (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 14027448519) (lf 1666398938913718322)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (lf 1098981675319574692) (lf 1540278906820018198) (lf 9445872513900345131228)) (node (node (lf 121506572230805) (lf 14227955796) (lf 121506572230805) (lf 121506572230805)) (lf 1564855) (lf 52232641437727) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 1477220814650114056) (lf 1117020816129425576)) (node (node (lf 113810124972175) (lf 98966650126366) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 53331750363153) (lf 9224480056518695862450)) (node (node (lf 47832447049751) (lf 12080472116) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220161174) (lf 16846135515) (lf 1153058960070918334)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140750240579760) (lf 14967038111) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 1333091880732508168) (lf 1679555) (lf 8389501005)) (node (node (lf 936828446616682632) (lf 12080930868) (lf 936828446616682632) (lf 936828446616682632)) (lf 3288670225) (lf 5839167571) (lf 2023639)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064504349) (lf 68725718556749) (lf 3195139)) (node (lf 53328528777233) (lf 46734143692805) (lf 140752589668572) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 92368640737296) (lf 110510650499205) (lf 110510650499205)) (lf 1417379) (lf 14832771277) (lf 16040911023)) (node (node (lf 1220629) (lf 15435874339) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 1531274456545771540) (lf 16980599003)) (node (node (lf 102815008776339) (lf 2031811) (lf 102815008776339) (lf 102815008776339)) (lf 12684992669) (lf 121510330736797) (lf 3326221)) (node (lf 55528088969221) (lf 7822338331541218279556) (lf 9003074085041039229124) (lf 3359055))))) (node (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 47834058006599) (lf 9003074085041038983332)) (node (node (lf 13490069641) (lf 109960827043856) (lf 13490069641) (lf 13490069641)) (lf 1925295) (lf 13758931085) (lf 202317522370640)) (node (node (lf 46731190509573) (lf 2031651) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 121510330671253) (lf 2072701)) (node (node (lf 981886983952629915) (lf 123158724870216) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 9298167940976811344028) (lf 3522835))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540153895) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 16040714439) (lf 2007219)) (node (node (lf 14295670933) (lf 16644374568) (lf 14295670933) (lf 14295670933)) (lf 1499191) (lf 999917328870719638) (lf 9445872510601273245884)) (node (node (lf 990878240020267148) (lf 125358687682646) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819325087) (lf 123710025162959) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3539303) (lf 2617434119) (lf 2617434119)) (lf 8486322024707362447522) (lf 128107132035269) (lf 909419)) (node (node (lf 927837190414786694) (lf 116558836432926) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 123709085573265) (lf 16980549861)) (node (node (lf 12282159251) (lf 13087719478) (lf 12282159251) (lf 12282159251)) (lf 8254906427) (lf 9224371956933029675162) (lf 17249050849)) (node (node (lf 122606218076311) (lf 15435915366) (lf 122606218076311) (lf 122606218076311)) (lf 581699) (lf 1585320401457348688) (lf 3506485))) (node (node (node (lf 40134925950983) (lf 3391869) (lf 40134925950983) (lf 40134925950983)) (lf 97318121808009) (lf 1925327) (lf 139104127590573)) (node (node (lf 1543675923) (lf 1597603) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 14430150867) (lf 141303956283625)) (node (node (lf 10067542152) (lf 14362894422) (lf 10067542152) (lf 10067542152)) (lf 68723570810909) (lf 123709890977949) (lf 3326211)) (node (lf 417827) (lf 97926681115943859833552900) (lf 6913040483) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 56629748359175) (lf 1612345298024710182)) (node (node (lf 1155085) (lf 125353990062096) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 8707854109071898083468) (lf 202317387923504)) (node (node (lf 10182981046450943836164) (lf 98967321215016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1387137825643986964) (lf 1098995421161226388) (lf 68726792364093)) (node (node (lf 33537319477275) (lf 15772221512) (lf 33537319477275) (lf 33537319477275)) (lf 34638307647519) (lf 1826911) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 126454307012636) (lf 17043571204103) (lf 17043571204103)) (lf 4228259887) (lf 16040714383) (lf 2023603)) (node (node (lf 117110136283269) (lf 13087703092) (lf 117110136283269) (lf 117110136283269)) (lf 1396146124410372118) (lf 9076798001593970114710) (lf 17249001695)) (node (node (lf 1302559) (lf 16644751446) (lf 1302559) (lf 1302559)) (lf 12819341489) (lf 123710025097375) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 26940249612297) (lf 126454441230366) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 123709085524113) (lf 16443547829)) (node (node (lf 14429708439) (lf 123157516910646) (lf 14429708439) (lf 14429708439)) (lf 16845873339) (lf 68725718605909) (lf 2105569)) (node (node (lf 999886538786652302) (lf 2031723) (lf 999886538786652302) (lf 999886538786652302)) (lf 1630403) (lf 1585320401457250336) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 792726454291169416) (lf 1679437) (lf 1067481769849749676)) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 14430134419) (lf 136905708437736)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 16980091067) (lf 123709890928845) (lf 3449251)) (node (lf 1466531) (lf 125908377215173) (lf 1603340847750594628) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 9887797121270329483268) (lf 10469269532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 7449731143) (lf 811091)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 52232641372183) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736280084) (lf 123159530176596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564859) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 1477224663142154308) (lf 128108474212521)) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 5436448841) (lf 1859795)) (node (node (lf 47830836371475) (lf 123157382692916) (lf 47830836371475) (lf 47830836371475)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 16040845503)) (node (node (lf 34636696838159) (lf 15033262176) (lf 34636696838159) (lf 34636696838159)) (lf 12752224432) (lf 14967070879) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 10920688686960707141640) (lf 647245) (lf 8389501029)) (node (node (lf 97316511015049) (lf 11274616867) (lf 97316511015049) (lf 97316511015049)) (lf 3288719401) (lf 1008921229322158224) (lf 16712130775)) (node (node (lf 118208171532435) (lf 15772074038) (lf 118208171532435) (lf 118208171532435)) (lf 16845856923) (lf 53332555767837) (lf 17249018081)) (node (node (lf 18144022470673) (lf 16913465468) (lf 18144022470673) (lf 18144022470673)) (lf 46734412161093) (lf 141302345474257) (lf 3277119))) (node (node (node (lf 13490004103) (lf 86871082516496) (lf 13490004103) (lf 13490004103)) (lf 1044931881915941000) (lf 7315496973) (lf 7449927727)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 51132995510293) (lf 8389615707)) (node (node (lf 102815008792731) (lf 1597547) (lf 102815008792731) (lf 102815008792731)) (lf 12685058221) (lf 123709890863261) (lf 3383707)) (node (lf 55528357437477) (lf 117111747289221) (lf 125909316706469) (lf 3293515)))) (node (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 113812943986823) (lf 8781695141208057757862)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 14966989007) (lf 2023669)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 1098981675319574676) (lf 1540282755446259734) (lf 9445872513900345131196)) (node (node (lf 121506572230797) (lf 15772319828) (lf 121506572230797) (lf 121506572230797)) (lf 12819226783) (lf 12913153249393756454942) (lf 3522847))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 1477224663142154248) (lf 1049465172316979368)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 5436416017) (lf 16980582645)) (node (node (lf 47832446984199) (lf 15772057652) (lf 47832446984199) (lf 47832446984199)) (lf 1107986125593821334) (lf 14832853147) (lf 1153058959534047422)) (node (node (lf 86441664369572614550798350) (lf 126459138850916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17181425840) (lf 14966972575) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 1333091880732491784) (lf 1794253) (lf 8389500973)) (node (node (lf 936845489248256140) (lf 12214255651) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879702697) (lf 6107603027) (lf 2023607)) (node (node (lf 10134659209) (lf 13423370312) (lf 10134659209) (lf 10134659209)) (lf 68723570860085) (lf 51132995575837) (lf 3227907)) (node (lf 1297054836638056464) (lf 55530236715013) (lf 1153045214564942032) (lf 3227973))) (node (node (node (lf 11342520453) (lf 98965710602256) (lf 11342520453) (lf 11342520453)) (lf 1532077) (lf 15906513101) (lf 131407143362735)) (node (node (lf 29139004465171) (lf 15436374118) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 120407194820755) (lf 16912449603) (lf 120407194820755) (lf 120407194820755)) (lf 16980091053) (lf 139103053717661) (lf 3490065)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 9003074085041039229092) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14624ecc40b0a31 0xd024edc4110b2a 0x208a19cc3390d5e 0x1a9c192434190c2) (w 0xbdc19e431b8636 0x4a4105831a93bb 0x278626e851a93bf 0x278e388869309f1)) (q (w 0x1dbc3b8886b100a 0xf6c2fa8835106e 0xe8414649e58cae 0x18c422749e7872e) (w 0x27ae3a785e293d3 0x21444f6c8691065 0x27c624380aa93df 0x1c8e39386a10e45))) (q (q (w 0x1492393c379063d 0x202a4f9c6dd0b72 0x27de3f389f590e6 0x1a6419749f98a3e) (w 0x1dcc42187d30c1e 0x147c40888130ee2 0x1f2a3b8c40b044e 0x21a443349fb90e6)) (q (w 0x181a4ffc82113fb 0x31a300c6010d46 0x1acc39c460785a2 0xd340c54a018d5a) (w 0x146a501c1a7035a 0x1a942854a058d36 0x1acc286450b8a26 0x4f4176832c8a27)))) (q (q (q (w 0x1b2437d871c940f 0x282e26e84fc9413 0x53c506c6dd0a51 0x5140a58014941f) (w 0x284e09e851c9423 0x1ab42964a1589ba 0x169c20d85278a4e 0x285e34f831e8a5b)) (q (w 0x286609783f10a1d 0x1c4450dc9fd10a1 0x1b2c4eb4a1d8d0e 0x1d5c4de4a1f8d8a) (w 0xe7c1464a218ea6 0x179c3054a23872a 0x1e464348790944b 0x1d243904a279042))) (q (q (w 0x21cc3ff4a298df6 0x1a7c3784a2b9016 0xe8c0e646f38de6 0xdec3658a28945b) (w 0x28c6439881e945f 0x1a72519ca2b09fd 0x177242dc77710b6 0x21843e14a358e9e)) (q (w 0x28e61d1873c946f 0x28ee3a6874913ad 0x28f642188571021 0x1bca51fc9fb0f7d) (w 0x25644a48a418c72 0x291634b85f29487 0xcf2523ca431221 0x2002524c6df0756))))) (q (q (q (q (w 0x29364108a4b90d2 0x13ee26e85c909f6 0x202a527c6370bf9 0x294e28c8a519462) (w 0x209a52ac4210c41 0x295e2e688279052 0x1bb252cc4210a55 0x21844014a5b8d7e)) (q (w 0x297e1f4850894bb 0x149a530c6fb0e3d 0x1e340a04a638846 0x227409388a68283) (w 0x2996171828c8f1b 0x299e477899f13cd 0xcaa534c3e90a15 0x49c4984a6b8f96))) (q (q (w 0x21cc4274a6d9306 0x1afc4a14a6f907a 0x49c4d04a718d8a 0x1dcc3ca4a739282) (w 0x1afc36489a08f2b 0x1ee440e87f694eb 0x1bb253bc27908b2 0x1afc4a04a798dae)) (q (w 0x1b643764a7b8d96 0x2644362893094fb 0x2a0617d831e94ff 0x52541c6390ddd) (w 0x81418d4a858846 0x2a261d183be950f 0x1eee13c87690f75 0x1432545c6a50a55)))) (q (q (q (w 0x1b7c19e4a8d89ce 0x2a4611b8338951f 0xeea549c3a303a9 0x1a642f94a95873a) (w 0x2a6637f828c952f 0x24ca507c5bd141d 0x1e363c6811f0242 0x114a54dc2f7063d)) (q (w 0xa3254ec45108f6 0x21a43e04a9f852e 0x24244be80149543 0x2a8e352872092fb) (w 0x2a9640388290f8d 0x2aa627f8aa7861e 0x20dc555c8571009 0x2abe2f984ff155b))) (q (q (w 0xce2558ca4d0ba1 0xe941464ab38462 0xc4434d8500874b 0x2ade5588502956b) (w 0x2a1255cc829100d 0x7b41394a85879e 0xa741464abb83d6 0x20f21cfc39f072a)) (q (w 0x2af6418883d90e6 0x2afe35686bb067d 0x9e2560c6df067d 0x1b4c37647b98f72) (w 0x2b162d885e09587 0x2a4a563c53f0bb9 0x47c0b54a938b62 0x22e446180149593)))))) (q (q (q (q (q (w 0x53c0a981491187 0x259c50888c89597 0x662565cacb11e6 0x28444634acd8ab6) (w 0xcfa508c96311de 0x7b40f788e10dca 0x2b461c083c0959f 0x21aa51bca3710d5)) (q (w 0x28dc38a4ad390c2 0x2b562be8a68946f 0x5aa56bc08702c5 0x7742e64ad980c6) (w 0x2b76043816895b7 0x1ea256fc6c30ddd 0x2b8e3e08ae190d2 0x4cc572c0fd02cd))) (q (q (w 0x2ba608e816a95cf 0x180a575c4850ce1 0x28dc1854aed87de 0xc3251bc3670ab6) (w 0x21844074aef8d36 0x2bce43087ea95e3 0x173c57ac43f1046 0x2be637d873895ef)) (q (w 0x1d7a3e7c8610f9d 0x43da8afb90be 0x180c151867095fb 0xa8c13b4aff8bfa) (w 0xa32580c671053a 0x21843d54b03870a 0xdcc5814b0590a6 0x457d87f49607)))) (q (q (q (w 0x1ad43a14afb88b2 0x1db44338714960f 0x2c2e4ff87149613 0x28c43e54b0d8ba2) (w 0x2c3e176830a9463 0x17c2588c85f0fe9 0xbdc1904b138d22 0x200443487e8962b)) (q (w 0x17f258cc437162f 0xbb41954b1b8cca 0xdd41c3828c963b 0xe1e0fd85f286eb) (w 0x2baa3b3c7690ecd 0x17fc13b8603053a 0x1c0435e4769841a 0x2c7e34b85ee95d7))) (q (q (w 0x1db4400883309f2 0x2c8617e86bc9067 0x1f4c591c8291025 0x2a0608b8a80964b) (w 0xa32593c1fb04b1 0x42427e4b2985fa 0x27fc2e84b2b8aae 0x294e52985ca965b)) (q (w 0xef2597ca4d0b95 0x195c4a84b3186b6 0x2cd626e85189667 0x172a59bc4bb0ba1) (w 0x1c0c1464b399616 0x2cf6592832e9677 0x1ebc3f7c8290fdd 0xefc1be8a22967f))))) (q (q (q (q (w 0xdb41dd4b418782 0x2d04171828d1446 0x2d1626085ce9687 0x1baa5a3c3db09f1) (w 0x29744354b498d8a 0xf5438885031697 0x2d362ff86030caa 0x2d3e38a869309f9)) (q (w 0x1dbc3b9886b100e 0x23e1c7c30f8e 0x29aa3afc7610ebe 0x200c27e47618eee) (w 0xc34435869b0ede 0x17f23b7c7c30e2a 0x2c5c21c47778d82 0x2b8440048038a06))) (q (q (w 0x2b860bb81d094d7 0x24e25a8c6571311 0x25225a9c93107b6 0x1c425aac95107b6) (w 0x2ca419e447388e6 0xc72594c1ed047e 0x12f443f4b5785ee 0xd061a087aa96b3)) (q (w 0x1ec23d5c25d0ba2 0x2d6e12e87b18eea 0x10fa3eac7750fa9 0x5dc0d54b5d8976) (w 0x1dd63ba87c896bf 0x26225b0c2e701c5 0x9e25b1c3e307ba 0x84c5ab4afd95fa)))) (q (q (q (w 0x2d9e3e1830c96cb 0x9e25b4c4bb086d 0x2d2c27e47b58f6a 0x1c425b6c71116d7) (w 0x219427e8b6f8d26 0x1a442f74b718ffe 0x1fd63fa845896e7 0xa325bac36b0519)) (q (w 0x1c521b8c38306e2 0x219c27c83838d26 0x21525bbc76d1002 0x2de6412885590ae) (w 0x10da5bdc5d10d1e 0x5e42a34b7d87b6 0x1fa25bfc7010b6e 0x27b43d44b8193da))) (q (q (w 0x2e1601b831e9707 0x1fb25c3c29f063d 0x3dc1804b8990ae 0xc0658b84fe81ef) (w 0x2e2e25d84c1110d 0x13e25c6c6670bfd 0x1d640004b8f8aa6 0x5d40e847598eb6)) (q (w 0x29c40fd89c48eb7 0x215c3d64b918d82 0xb541ad83b68f5b 0x2e5659e851c9727) (w 0x2cea5cbc39d0e75 0x16dc3a14b3b8ca6 0x1bec39d4b998e02 0x2e76176832e9737))))))) (q (q (q (q (q (q (w 0x21ba5cfc3fb0c05 0xeac3a147738ee6 0x2e8e0fd825a9743 0x1c525d2c1750351) (w 0x2ea61868ba78d2a 0x1db63b687c110ce 0x1f0628f8a510b9d 0x2ea2433c3fb0a15)) (q (w 0x13425d5c86f0f8e 0x2eb606d80e10142 0x2da25d7c9f716b9 0x2ec640588730fce) (w 0x38406d848109a1 0x2ed643987a69767 0x15fc28647cb8f96 0x155c5588b2a976f))) (q (q (w 0x1b543784bb989ba 0x3f40b246f18c32 0x2ef609981689777 0x2d9a5dfc6570e31) (w 0xc425e0c3670212 0x76459c4bc38f86 0x195c3884bc586ce 0x2f2636a8ade978f)) (q (w 0x2f2e1ab83550d79 0x2f3632f83650e25 0x5825e7ca510b8d 0xb240634bd180c6) (w 0x2f56045816a97a7 0x14725ebc1330a39 0x1bba592c333164a 0x21bc5e34bd98d8a)))) (q (q (q (w 0x2dd61bb8b7497b7 0xc32378c74d0de1 0x12142ff4bdd947e 0xf542854bdf8c06) (w 0x2f8e24e85da97c3 0xf6c38c8b4b09f1 0x2f9e3d8825897cb 0x2f025f4c4e70a1d)) (q (w 0x21cc4184bc18ac2 0x2fb634c85f097d7 0x1f2441a8bef861e 0x21c443587db10c2) (w 0x282c5a587148f93 0x2fc61b381090ac2 0x14745f9c6970c15 0xeec1708b7497eb))) (q (q (w 0x15845054bf7877e 0xeec33389e697f3 0x2fee37d837b0e3e 0xeec1e082e513cd) (w 0x1ad414b831c97fb 0x10fa5ffc29d0e3e 0x30c0e94c01897e 0x301605d80e09807)) (q (w 0x29da603c56109f9 0x1bb20b9c17102e6 0x302e3ab8c098d86 0x1b5431385eb0c41) (w 0x303e04f81ac981b 0xba2608c67d0519 0xeec1628c138532 0x2c5c2204c15877e))))) (q (q (q (q (w 0x30663ab8a78982f 0x2b4c41a4c1b8d8a 0x30762fa871315a7 0xa3260fc5a70a49) (w 0xefc1dd829906da 0xbdc5c28b569843 0x13b42d08524970b 0xf0414b831a9847)) (q (w 0x2ed65da880a984b 0x309e4f08a2b09f9 0x30a61b6837d0519 0x1cf2615c58f0e79) (w 0xf543024c2d8b62 0x2dae5b58714985f 0x30c63088a3d0a39 0x9fc17c821b0639))) (q (q (w 0x30d6434883e9867 0x30de02e805f067d 0x176261cc1f30635 0x2e0421e4c3b8b16) (w 0x30fe34b860e987b 0x1bba620c5eb0c39 0x21844294c438c5a 0x311e4208689188b)) (q (w 0xcf4624c2c70491 0x1832625c6bb157e 0x1440b44c47988e 0xcf461b8c48989b) (w 0x31260aa852b067e 0x102c5058a2b0a39 0xb41904c4f89ba 0x183a628c12302d6)))) (q (q (q (w 0x204c34c8829108a 0x314e3ab86f29027 0x4241b385611569 0xf041cc8c28956b) (w 0x204c5924c55877e 0x13242f148138a3a 0x1c5a62bc575164b 0x316e2808c599696)) (q (w 0x17c241ac8611069 0x198c0fb871715a6 0x317e55685ee98bb 0x210a630c8110a31) (w 0x1584627484390ae 0x200661a880098c7 0x10cc26e8b5309fd 0x31761b48c5c986b))) (q (q (w 0x2b3e6248155159d 0x1684624c5670bb9 0xafc0a8824898cb 0x319e19d833d03da) (w 0x1cea634c08115d1 0x2c40b94c6b858a 0x2bc0588afc98db 0x6f40e0817102de)) (q (w 0x195c38940af83ae 0x31be202862482e3 0x146a638c6730e71 0x137409e844113ee) (w 0x1cec30b833a98e7 0x195c60e4c75873a 0x1f1455a4c1d87b6 0x2a942804c77900a)))))) (q (q (q (q (q (w 0x14ac30c833e98f3 0x215c41b4c7b82aa 0x5a40158164906f 0x31fe36086ee98fb) (w 0x1faa640c6d50c4e 0x110434787eb988a 0xefa622c06d097e 0x2dd45118c83857e)) (q (w 0xb945114c8586ee 0xb4a643c3bb0782 0x321451182e10176 0x3216643837716ea) (w 0x1472644c29d0781 0x5dc1ac4c8b987e 0x1b7c1ce833a991b 0xac016831a991f))) (q (q (w 0x324e02d8c4c9923 0x91264ac6df13b9 0x325e163833700b6 0x17cc5f5cbeb1015) (w 0x179c20583db0a3a 0x2a7e1608a9e9933 0x3f408f8c071165 0x327602986209937)) (q (w 0xc7c19282f9153d 0x49c28743258782 0x1c4450d868e993f 0x30161da8c049437) (w 0x328635186b90639 0x1b4651c4bf0881 0x1a8c35c8320994b 0x32a616283be994f)))) (q (q (q (w 0x32ae36884e7193d 0x32b64f38c6b077d 0x2657c47f0bc5 0x24c0b947678ece) (w 0x32c60eb81970332 0x32c2659c13d189d 0x2cc058817306d2 0x1e4c3cd81c1037a)) (q (w 0xa74302479383ae 0x1fb455584f8996b 0x2aae03684408fdb 0xd6c65bc38b0775) (w 0xe64641833a9973 0x1a8434f8b969977 0x32f6121833e972f 0x204a65fc2dd1111))) (q (q (w 0xea41d24cc18816 0x1b3c10b83209987 0x13e40c881bc998b 0x21843ff879b09fe) (w 0x146c405880f10e6 0xcea0c8c4dd07b6 0xb1c19f480b8596 0x1832407c2f713ba)) (q (w 0x1b8c4ee4cc78bce 0x2e1e5c383209993 0x332e002800302b9 0x30e2180c3010879) (w 0xafc19c4c3986b6 0x333e66189dc999b 0x334620585e70c1d 0x3252667c6df199d))))) (q (q (q (q (w 0xfbc10d4c95873a 0x29f2669c3210a1e 0xb744494cd58eae 0x336616a83b699af) (w 0xcea66dca23077d 0x21844204cdd80b6 0x21863ab8ac29083 0x15c42864cdf8d8a)) (q (w 0x338e1628b3a99c3 0xa32672c58f0bb9 0x1a3a673c37f06de 0x4246034ce98962) (w 0x9ec142838899d7 0x339c1628b9a99db 0x33c635a873a99df 0xe741df8cbb058a))) (q (q (w 0xeec60983be99e7 0xefa609c39d19e6 0x309a666c399199a 0x19cc3124c2789ba) (w 0x33d6017850e99e7 0x1c62600c06d1801 0x1e7a3b9c8070ee6 0xdfc4f3479f8fb6)) (q (w 0x33de3618ac2900f 0x339267cc6150e71 0x25cc2364ce58a92 0x194c35887010c4a) (w 0x2c443ef4cfb8e72 0x33f61f28b1188b2 0x292267fc6570cba 0x256a524c2f7029a)))) (q (q (q (w 0x1812680c8d5027a 0x341638e8d038d62 0x2cec14683a70e79 0x1ad4326871e9a0f) (w 0xdec1dd831f064a 0x1cfc3548740864b 0x264c1ed89c48e7f 0xbdc17d815c8e83)) (q (w 0xcc150821a9a13 0x1a7c1d0873c9a17 0x12bc3034d0d8d42 0x27c601a89f08c0f) (w 0x325a5e9c05717a5 0x7ac6854c9783da 0x92e0f6824a9a17 0x10c2123c1ed048d))) (q (q (w 0x193c3414431879e 0x10be1e7842e8d07 0x13c2216c3cf0859 0xf3420144f187a2) (w 0xff61e683fc8807 0x10021ffc3cd07fd 0x7b41224401879a 0x9360f6824c848b)) (q (w 0x19ba124c1ed0491 0x1934338466f8c9a 0x19b6326866c8ce3 0x86210dc1eb0435) (w 0x7ac10e421983d6 0x343e3628b56843b 0x2e42688c6d913b9 0x1b1458a4b918d7e)))))))) (q (q (q (q (q (q (q (w 0x3de1aa80f6962b 0x2a7a1aac6d91691 0x47c3934a9f83d6 0x285e3578a169693) (w 0xf9a117c1e5045d 0xf141f243e7878a 0x105e1e3841687cb 0x19e220cc3c70831)) (q (w 0x19242f446798c8e 0x80e0f182028bd3 0x2e32324c6cd15d9 0x1b345cf4aed8d8e) (w 0x2e7e36a8c42971b 0x3412621c6d1193d 0xe145ff4c9f8d8e 0x2ca63718b28870b))) (q (q (w 0x30ca580c64d1601 0x1ab46254bff8512 0x2f162ad8bc49867 0x3112625c6e118f5) (w 0xed46774c4585ba 0x31d636f8c7498f7 0x1da2677c64519fd 0x1b1c5fd47698d8a)) (q (w 0x2b3e1938ace97f7 0x23b2c7650001 0x1d8c000475d8eba 0x9e3b580268003) (w 0x3a23b1c78301d1 0x1e1c074476b8f0a 0x1e0e3d9827881d3 0xaf213cc7b704f1)))) (q (q (q (w 0x1fcc22c42bd8f7a 0x1e1e3fb84588f0b 0x11e222cc7f908b1 0x1ff424d44798ff6) (w 0x1ece40b85368937 0x17a229bc8190a6d 0x20b42f447b7905e 0x1a7642e869c8bd3)) (q (w 0x126a3b1c8730ec5 0x21a4013449b90e6 0x1ece43487b2804f 0x11e234ec8690d39) (w 0x20a43bf447990ae 0x1e76414879c8eff 0x1e5a3b5c8290ed5 0x1f6c3c047978fb6))) (q (q (w 0x3a63ed80e88f03 0x1e0a3aec8630eb9 0x218c3c2478390c6 0x1e2e42f878a8f0b) (w 0x1f7a3d1c85f0f45 0x217c3f147bd90be 0x642480008fb7 0x1d9213cc84904f1)) (q (w 0x20743c34765903a 0x1df63ec877c8f0f 0x523d0c7d90f41 0x118c00a47d992f2) (w 0xf461e8801488c7 0x521e6c3cd0029 0x25dc00a47df91c6 0xf0e1e180148fc7))))) (q (q (q (q (w 0x521e7c3cf0029 0x117400a43d387a6 0x11a6234801488bb 0x523f9c9150029) (w 0x257c00a47f792de 0x1fee4b180148ff3 0x523fec9810029 0x251c00a481792ce)) (q (w 0x20764b980149033 0x52414c96b0029 0x221400a482d925e 0x564518014905f) (w 0x11b2009c01308d9 0x24236484991ce 0x3e007846c8013 0x1f62236c9051091))) (q (q (w 0x7bc07b47d9920a 0x1f7e0f087de81ef 0xf0a3f1c9030fc5 0x7c41e943c391ca) (w 0x21263628b8487a7 0x17a23dbc1e90f6d 0x23643f945e983d2 0x1fde47d87f68fe7)) (q (w 0x1fea3fcc8eb0ff1 0x24343fe47fb91de 0x205e47988168ffb 0x207240cc8e11031) (w 0x23dc414481d91fe 0x20b646e882c9053 0x52417c87b105d 0x1b2c1c240159132)))) (q (q (q (w 0x215e5948338870b 0x33ba42ec3af18f5 0x18d43b4485f878a 0x218e3a48bfa8ed3) (w 0x2fba434c6e5159d 0x7ec2fa487383f6 0x7ec54b830a90f7 0xbc41778afc910b)) (q (w 0x228e189830d03f2 0xc845c3802d0435 0x2a844f6888491c7 0x3c009897c910b) (w 0xf32473c9d10012 0x25f2482c151028e 0x97a48ac151028e 0x2e444c9892f80da))) (q (q (w 0x2fb418549478d7e 0x21c44358775106a 0x257e0fd86570e26 0xcb24b1c6e30c41) (w 0x16b400749678faa 0xa9c390496b8b46 0x8724b9c66f12df 0x2a3a4bbc273052e)) (q (w 0x102c49d49799986 0x10343af49819262 0x2a5e28d851f09ca 0x2b3e17b820b0641) (w 0x12144b9c9730e39 0x282437d8b298a12 0x1d8a5c2c5710d92 0x7023b1c2f102de)))))) (q (q (q (q (q (w 0x70405981bd18da 0xbb45ee8a068167 0x5440a3882c97bb 0x2fbe14c8ce297db) (w 0xeec39e8bfb8e7e 0x1b742de83a3077e 0x31ee41b85f098db 0xc2c671c6910f8a)) (q (w 0x33be32b81fb12be 0x339c42e83a1077d 0xb8417283a490bb 0xefa1d2c3c10776) (w 0x339c67fc2e10732 0x21741dd4d05874a 0x257c34a8cee90bb 0xc72689c35b12bf))) (q (q (w 0x2ffc17c8d15806e 0xeec1c282c1051a 0x6b25ffc3250782 0x1c4268bc31b1a16) (w 0x27b44fe85f10d22 0x138426f8afa9a33 0x346e25d844095f7 0x1a5c18d81f30be5)) (q (w 0x347628184f901fa 0x347268fc2a30cdd 0x347a68eca4b13da 0x1c7c390831d0912) (w 0x2a6268fc6a90d5e 0x2a663918721053a 0x1dbe3b7869516cd 0x2bf25b3c6d71811)))) (q (q (q (w 0x1cf2114c2230452 0x1b2c5ff4d218df6 0xb841464bff86f6 0x12e422c4d2385ca) (w 0x1acc2954d25896a 0x34a61138cc69a4f 0x1ce2695c2f91919 0x962696c6730b1e)) (q (w 0x2242697c1e503c6 0x34c648489d11a46 0x22fa699c6dd1a41 0x19ba69ac39d0746) (w 0x16cc4734d378912 0x2e6c69984ab1a73 0x18c12f4d3b8dba 0x34fe05a81d49a7b))) (q (q (w 0x1d242de83a31a65 0x350e14b821a9a83 0x1c826a2c2270c1d 0x298469d8d478912) (w 0x106c4f94d3b8df6 0x12242b488e69a93 0x352e37d8a610e42 0x14326a6c57b14bd)) (q (w 0x16d44734d4f825e 0x89419745b58b76 0x26c03e80e29aa3 0x35563a48d209aa7) (w 0x1a1a6abc09f01b5 0x23e26acc6450c8e 0x356e0f181e90be2 0x6f26aec18b0355))))) (q (q (q (q (w 0x195c2f74d5f8f3e 0xf2c4b6897f1ac3 0xe741db4d63878a 0x195c2aa8d189acb) (w 0x78c47c890b1acf 0xe4413c87d69ad3 0xd41ff4279868a 0x192c3884391890e)) (q (w 0x1f5e37c87148c97 0x1b4450c436186c2 0xf241e284f89433 0x35b63a48a609ad7) (w 0x35be37084210a49 0xcaa6b8c6990c1d 0x19143254d73855e 0x19841f088328c97))) (q (q (w 0x35de5b987109aeb 0x331a6bcc0490c1d 0x182a6bdc2b1055a 0x11c6bc4d7d8932) (w 0x35fe2f385ee9af3 0x23526c0c4210c35 0x2dcc3894d838756 0x3616259843e96e7)) (q (w 0x1fda6c3c03b0799 0x36260048013001e 0x27726c5c4e714b1 0x7ac6c34d8d8dca) (w 0x363e37a87429b0f 0x364628784830b11 0x205a6c9c013079d 0x26b40098009001e)))) (q (q (q (w 0x365e35887429b2b 0xbec08d8b8719a5 0x1742669ca190da2 0x137c27c4af595ea) (w 0x17c434887169b33 0x17cc5c1825a9b37 0x183a6cec5e7044e 0x89c2f38d29092e)) (q (w 0x35be2738d6e9b3f 0xffa6d0c4b10b91 0x368e286850f0906 0x211a6d2c0050236) (w 0x1d843d34da78faa 0x36a62de88c08ec3 0x1a3a6d5c74514c1 0x129c3a14dad8cae))) (q (q (w 0x2fdc1678b749b5f 0x1ce2642cc87190a 0x7ac18e4db18ca6 0x193c6d84db383de) (w 0x36d635a83209b63 0x2dda6dbc4050a5d 0x20ca68ecd1d06b6 0x52419c5550cae)) (q (w 0xc6a096c12d025e 0x27b42f74db986f2 0x2704642888e9b77 0x106c2118d929b7b) (w 0x1a3c5bc85cc9b27 0x370637b87109b7f 0x370e54e840308a1 0x91208dc11b0259))))))) (q (q (q (q (q (q (w 0x4b6310861b0596 0x112a6e2ca4d0a05 0x112a6e3c453005e 0xd0412e444b8806) (w 0x1cae39586bc8683 0x13f26e4c35b0e31 0xc7a6e5c5cb149a 0xb3c3414d159a2a)) (q (w 0x34ce6998af91b9b 0x11326d5cd471b55 0x1f41f68dcf8996 0x331c128868880fb) (w 0xf42663c8550be2 0x2840d64dd189de 0x37562aa89e49ba7 0x17ba6bec4091af9))) (q (q (w 0x25826ebc3d90cc2 0x8b41974dd99ad6 0xf1421b895c9bb7 0x8c419d4ddd878e) (w 0x37862d985249bbf 0x378e30d86f10c39 0x129c2174de58da6 0x62a6f4c6151bcf)) (q (w 0x12ec2e34deb81e2 0x163422f85869bdb 0x1636093831e8b0f 0xce26f7c3ef0435) (w 0xc7a6f8c21f0266 0x130c2f04df3823e 0x1cea6fbc5af1beb 0x296a6fcc6d30d06)))) (q (q (q (w 0x1d2c2f14a5b8ea2 0x122c0d080ac9bf7 0x374070829b0062 0x37f6361850e8343) (w 0x37fe040812302d5 0x1d3c4f383771849 0x1d543658324984b 0x5140a587f2864b)) (q (w 0x380e2c785189c03 0x232702c6d914b5 0x5940b481310016 0x1b7c42e4e0798fa) (w 0x1afc430485d873a 0x17e62fc89729c13 0x316a65ec6e31979 0x1c5a62dc6910d2e))) (q (q (w 0x2ae443685010d26 0x382e2f78839106e 0x38361b3856118b6 0x1a4c41c8ab90a01) (w 0x383e62d87170bde 0x2182708c15502c9 0x33346104e138d82 0x10ba610c74f073a)) (q (w 0x14464e4e1580a6 0x7cc3ba8310993b 0x38663ab8cf69c2f 0x2bda561c74d1585) (w 0xe7419c4e1b8816 0x387e3618ac29c3b 0x388619f805102cd 0x146a711c6930a35))))) (q (q (q (q (w 0x1bb2712c5cb14a2 0x1a4c59c4e278ea6 0x292c67583671c53 0x38ae2aa85cb1042) (w 0x2e6a42ec74910b9 0x1e40b54e2d8e92 0x54416582489c5f 0x1bcc19e833b18ea)) (q (w 0x1d345cb86a10d4e 0x389a718c6d91586 0x27f45df4e278d7e 0x55455f852a977f) (w 0xeec1cf871e9c67 0x2b0a1cfcb410702 0x18543414e358d7e 0x14946868739094e))) (q (q (w 0x30a2686c6a50d42 0xf42656c37d195a 0x18cc63f4e3780ee 0x14a4252842e9c73) (w 0x1b5c277852b1c77 0x38fe0a581689c7b 0x10243054e4180e2 0x2de42e84e438cea)) (q (w 0x54c0b44e458d1a 0x39262cb89e09c8f 0x5a2725c11302c9 0x393e2938e4d80a6) (w 0x86a728c6c51585 0x59a729c03b0bf6 0x13c0b54e5582a6 0x39663f98e5782ca)))) (q (q (q (w 0x396e59c86931c49 0x102c4ec8d2d0c15 0x39760a781649a5b 0x113a6f7c3f11bdd) (w 0x1f741f24e5f8962 0x2cb438c43e58eb2 0x2cb65c3821a8fbb 0x115c20c4e618642)) (q (w 0x77426085d088af 0x399606381d49cc7 0xc7a537ca6f0c21 0x30fc4ec4e678da2) (w 0x39a636a86ea987f 0xeea735c109184d 0x3f45e84e6d8746 0x39be1d6873c97a3))) (q (q (w 0x474738c07902c1 0x189c2f587769ce7 0x202e167880a8eef 0x344273ac4e70a55) (w 0x337617b86d919ba 0x147a73bc4ab0d05 0x33c46474e798816 0x922678c23f0cfa)) (q (w 0x348c5a04e7b80b6 0x15fc5144e7d86da 0x17ac6f14e7f8702 0x1baa6f1c6d50c4e) (w 0xee2740c6d50c4e 0x179c6b04e83853a 0x3a1e27385089d0b 0x30a273ece7d190d)))))) (q (q (q (q (q (w 0xe8c1dd873f058a 0x1b4c6904e899682 0x394e5c38e529d17 0x1cf2746cd23076d) (w 0x7cc68c4e8f8e9a 0x3a4e1f785089d23 0x2fd64fa883d17e9 0x10fa74ac2c50e7d)) (q (w 0x317c27f4e978fce 0x3a6e1ed85029d33 0x69a74ec5e70be1 0x79c19541c7838e) (w 0xd4454f4e9f83ca 0x1772750c3c10776 0xe42864ea38eae 0x3a9e3618ea58a12))) (q (q (w 0x1d345618d0d0de5 0x2ba2686c5410dae 0x3a8c4b44ea980fe 0x3ab62aa8d6a9d57) (w 0xc6c18f82fb1b0d 0x3ac607683c29d5f 0x1afc374863312e5 0xf141e38b689d67)) (q (w 0x204475acb8916d3 0x14fc759895d1d6f 0x2302759c45f0a8a 0x3acc28e813d1cde) (w 0x1c84153834d051a 0x23941e386bf0e3a 0x15042a283c912ea 0x20147564e6f8a7e)))) (q (q (q (w 0x4f451c88c09d67 0x3ab43ff89f50a3a 0x25fc37686c312c2 0x15141e483c71cde) (w 0x251468689650a82 0x14fc2a08eab0e9a 0x34362b08d6a9473 0xc3251cc6d31471)) (q (w 0x3aae5958e6f954a 0xe8439f82d103a9 0x3ac60928eb09d73 0x38925a2c1db1689) (w 0x4f475dc59703b2 0x3b407881649d7b 0x28e651c897a9d7f 0x3b0629f85410bb9))) (q (q (w 0x284e1e483c71425 0x1b6c33d841d0c35 0x3b0e106831a883b 0x283a6afcd5f1029) (w 0x169c5f14ec589ce 0x3b1e0528a0297c7 0x25d41e181850012 0x169c26185da9d93)) (q (w 0xf1c6af85209d97 0x16b439f4d5f8792 0x3b3e2d485e09d9b 0x3b4600980090785) (w 0x14aa769c1090619 0xf141c34ed58dc2 0xa8c10c4ed78796 0x3b665b4895c8547))))) (q (q (q (q (w 0x59276dc3810e45 0x2b6421e4edd8266 0x3b8604581669dbf 0x351252cc6e114b1) (w 0x1c82771c3cb078e 0x3b963a486c70702 0x143a750cea10635 0x16c439f4ee787de)) (q (w 0x112e6e3844a9dd3 0x1b1c37d837f0e3d 0x259c40a4dc78cce 0x33863648ce092cf) (w 0x357e09e85971abd 0x2574775c62d12e1 0x201441e8eb51dc6 0xf141e484f90ffe))) (q (q (w 0x25b43198ed89ddb 0x20145c488371dae 0x3b661e283c909f2 0x58a5f3cbe71075) (w 0x3bbe08e81ad0052 0x1d4c07b81291d41 0x3b6437541298702 0x2d0c1cf89130d52)) (q (w 0xeec1a882c10316 0x15fc4b489610782 0x25d447285490af2 0xe7e1c087530d7e) (w 0x2d041dd82c11531 0xe7c39086ff0316 0x1d4c35f897511ca 0x4a468a892d0702)))) (q (q (q (w 0x1afc51c89750702 0x1782094c97b0786 0x1dd441d439f898e 0xeea750c30f1687) (w 0x62476cc34d06a2 0x25ec51c87530252 0x14a4252852a8253 0xf241e3851c9de3)) (q (w 0x3bd636b85289de7 0x1d4c77bc6bf14f1 0x3a2e3a28e8a9df3 0xf240848c790619) (w 0x3b40b24c79878a 0x3bf62ab8c789df7 0x143a094cebf0251 0x143275fc50d0906))) (q (q (w 0x1fc0b54d919b22 0x3c0670f897a9dff 0x3772781c42713e5 0x1ba2782c8051712) (w 0x1b046b14f078e9a 0x20dc3a68a791e13 0x25fc4b48ead100a 0x36a60d78da89e17)) (q (w 0x3c2e4b28f0b12c1 0x25ea786c6c5063d 0x3c2e0948f011e16 0x24b417683671df9) (w 0x5d477688a117b2 0x20404583c31226 0x1b4c50988c10aaa 0x3bb675687ff13ea))))))))) (q (q (q (q (q (q (q (q (w 0x3bb44ae84bb0871 0x20145c483c500c6 0x4cc0b483c71d5a 0x3ab43ff89f51de6) (w 0x19cc305443992fe 0x258421c8f0a9ddb 0x25ec4a289691e02 0xd4439e44398252)) (q (w 0x37ac77d4efd86ae 0x3c1427c4efb8316 0xf0c4b080091bee 0xf244ba81750ae6) (w 0x162a782c549078a 0x12c423e8f051812 0x3bf477d8ac50bba 0x1b0c75f4ac58e96))) (q (q (w 0x3b407c801312c2 0x25d445081851a1a 0x3b2407c850c9df7 0x3ac63618eb10ae6) (w 0x12c400984c91bb9 0x3f42a485e31d92 0x3ac44b084ff09f2 0x20445258b891df6)) (q (w 0x23044b28a13101a 0x2b142d885ad0b52 0xf141e489750e96 0x28e44a286d312fe) (w 0x4a621c812912f6 0x3b8a21cc56f0a15 0x284e4898d63157a 0x216c30586f518e1)))) (q (q (q (w 0xf2c1e483c7107a 0x3b5c0fd8ea09473 0x149402e8528958b 0x35ac75a880498e3) (w 0x54c7274d6b8aaa 0x284e31c8a129d43 0x16a44b48d6b12ba 0x3ac64bf8ea112c2)) (q (w 0x25746b585a912d1 0x3ac44b8862d1ad7 0x3ac64bf8ea112c2 0x3a8475886331ad5) (w 0x6126b5c97f12c2 0x3c75f81211b52 0x31c429585410852 0x54c6b586c309ce))) (q (q (w 0x4a4005894512ea 0x9fc10d4d6b8dae 0x10a621485269b53 0x14aa6b5cef91ad5) (w 0x1bbc0b486a500a6 0x35ac09486d702a6 0x127c276800e9ad7 0x114c54e852b0a4e)) (q (w 0x114e028805b0dae 0x62a750c3fd0c05 0x3045494eb1958e 0x6242ee8577001e) (w 0x1d2c77e800b12ea 0x3ac43a58ac70daa 0x1b54094800b1dfa 0x3b640c54a938e96))))) (q (q (q (q (w 0x1d2c00585410b62 0x2a4c0a58eb0958f 0x2c3a58ac71dfa 0x1a1a549c6d50252) (w 0x195c25d85ef13de 0x189c316896d12ba 0x25fc35086730dd2 0xf14745873d0e7e)) (q (w 0xe8c4f7c6d50796 0x19f46148bfc958f 0x15140ed87391106 0x23040c581831abe) (w 0x3bf44f78ac70716 0x25144ba88e50e9a 0x2594094800b02da 0x2a4c4b486d51ad6))) (q (q (w 0x257475a8c608307 0x15161e483c70c5a 0x25fc59a8a2b1d59 0xf1c36186bf12c2) (w 0x60c2c785451e0e 0x35ac4b28a9312d2 0x2e046b141838daa 0x15161e283c7086e)) (q (w 0x244c4f7c07502d1 0x20f47798ee30266 0x13cc6ec87ff13ea 0xd440a581d49527) (w 0x6140c485af0182 0x25842b78573001e 0x25d42a4853f1526 0x17720c2c9690016)))) (q (q (q (w 0xd446fc45af8b62 0x127c0c5828506ae 0x2c2ee85e30a82 0x25a43ab81850b5e) (w 0x1cf20c2c96512e2 0x1b4c1abc7391b9a 0x284e3198a128b5f 0x25146b581850251)) (q (w 0x1dc71f41858306 0x3b8a094c1291527 0x165c29088111086 0x2b1e09e83c70792) (w 0x23045638a411225 0x25146b589650252 0x4a60c2818312e2 0x20f469686a10dd9))) (q (q (w 0x1b4c25d84370fce 0xf2c1e283c9078e 0x2594094895d1d6e 0x6140c189711ad6) (w 0x1d413a41298e9a 0x6163668ee68307 0x139c563c6c91a99 0x1b240908bb698c3)) (q (w 0x1dc0b44bb789ce 0x357e1b3830c9a9b 0x2a8a6b5c12102cd 0x10942284aa38d66) (w 0x38fe3aa85dc9bf3 0x1c8a701ce030bb9 0xbb434e4caf995e 0x3ac6176830c9d17)))))) (q (q (q (q (q (w 0x376275ac2ed1abd 0x3b0a6ecc5490ae6 0x4a44bd4eb786f2 0x3b261f7850a8253) (w 0x13bc07d4ed9824e 0x3b9e0a4811305f6 0x25d64ba800f1da1 0x19c2214c1530851)) (q (w 0x13ac0c24ed18552 0x3bf603181689df7 0x25d2782ce6f09fd 0x39fa785c5a10b4e) (w 0x128439f4e7f8d92 0x1d3c2f04f0f893e 0x31e61b38c789e23 0x1acc38e4f139142))) (q (q (w 0x1b2423d847f0a12 0x3c5e040844c9e2b 0x178278cc63918a5 0xbb463c4f1b8eae) (w 0x28ac6864c7992fe 0x1b1453c89650a32 0x25fc4508c79125a 0x15d42bb85d512c2)) (q (w 0xf241e385490ade 0x17566fd8f1b0b1e 0x251263ccee312e1 0x25ea2eac97b0baa) (w 0x2cd44b24dfb8dda 0xf1c51c858f1e16 0x37642f14a3993ea 0x244c56281091142)))) (q (q (q (w 0x2ae451c89710c5e 0x358c4b682ed1072 0x1afc360892d12c2 0x25146fd86c50d86) (w 0x25ec36985d512f6 0x15242b38f128bab 0x25ec2ea86f29473 0x218435f8f088bab)) (q (w 0x17564bd85d51062 0x19c2562c6c50dd9 0x1d5c2ea4dd9854e 0x13b463845d592f6) (w 0x175e2eb86ec9bf7 0x25ec2eb8ea312f5 0x284c77545d78baa 0x25c46068d629427))) (q (q (w 0x20f412e8ee3043e 0x1fa43f387b113da 0xb74036843b0fe2 0x131c24e895d1106) (w 0xf141e389750986 0x3432775c7070962 0x2284771883f1496 0x25c42b1856712c2)) (q (w 0x1aa435686d50a8e 0x3c264bd8129128a 0x24b44b082ed1471 0x1a9436286c30a8e) (w 0x3bac78485d70d42 0x17544bd8129128a 0x4a452d897e8253 0x4a64bd86d312f6))))) (q (q (q (q (w 0x4a424f85a312e9 0x1a842d741298baa 0x119437986ed0c5e 0x4a4489897b0b46) (w 0x1ce2094c97b0eae 0x1d5c37685d78d42 0x4a44ba849f0942 0x3772094c5d512f6)) (q (w 0x4a24bac8450fde 0x1512094c97b0da6 0x1b4c3798a5b0c6a 0x13244ae84b112f6) (w 0x358a2a2c5d50252 0x25c436a877714b6 0x1f9c4f6883d1dc6 0x244c036843b0fd2))) (q (q (w 0x25141e283c70a8a 0x11fc23d84b112f6 0x133444184c912ba 0x25ec3ab85d50252) (w 0x4a45b489688253 0x31e448945459712 0x15144ae86390c5a 0x347a2a2c9451086)) (q (w 0x3b5c49686ed06f6 0x3b8c509883f13da 0x18cc489897112da 0x17564a286390c5a) (w 0x175431f86d50dd9 0x25d4771496d849e 0x25144b6862712e2 0x25a42ea895d0976)))) (q (q (q (w 0x1bec69649458252 0x1b4c4f6883d1ac6 0x25946ee87e90fce 0x18bc31a897114f2) (w 0x257425d89451226 0xf242a288110baa 0x1bcc09489690796 0x3acc2a286f28bab)) (q (w 0x4a44b486bf12fe 0x1d342ea86c312c2 0x27644fb8ddc8253 0x15161e4895d0976) (w 0x18822eac4ef14b1 0x108436b812d08a6 0x4cc19644538c5a 0x1dc24f844c928b))) (q (q (w 0x58a4b6c1530a4e 0x49c0b5497580ee 0x4a6094897a93ef 0x5a2509c1271519) (w 0x21a251cc12902aa 0xf0c17f84ef14b2 0x55451c808b00ee 0x13b42944a398252)) (q (w 0x28e4040816898f3 0x17f251cc12902aa 0x1a9435b86030546 0x377608a8efa8547) (w 0x4a44bd86d918fd 0x38860a88e209d67 0x21844b485970a89 0x3884619814d1182))))))) (q (q (q (q (q (q (w 0x37f435d84e712ca 0x25c409486d911ca 0x5446268abe8a8b 0x1fbc5d548c18252) (w 0x1c444184bf0876 0xf141e3816900c6 0x1524094815112ba 0x14243a2897f06ce)) (q (w 0xf0c49688a11182 0x45409281270242 0x1b64376854501fa 0x21844b4443b8252) (w 0x20145c48b690a8b 0x220c5dd84fe9107 0x1512441c3c50792 0x14744068a4b1d5a))) (q (q (w 0x1d144bf88830266 0x1b6437683c9078e 0x10ba2a2c95d0252 0x14ac29484a51c9a) (w 0x149a441c12902aa 0x1aec61b833d0e66 0x25940aa88831866 0x18cc21d89610a8a)) (q (w 0x1b0431a8c810dda 0x3acc09488e50db2 0x1d3c2ef443b92f6 0x358c5568eac8e67) (w 0x4a436c8e2712fe 0x230470f89609183 0x25c64bd843b1183 0x5a2183c3070d39)))) (q (q (q (w 0x1d5c3764aad8116 0x25c466a89689bfb 0xf2427f4cd58252 0x2572710cbbb078a) (w 0x5ac6348063087a 0x1402756c3c5078e 0xf141e481090ac2 0x228408e8eac9d67)) (q (w 0x5440a383c31d66 0x20e43f78ab91c42 0x25a4702897f1ac6 0x24b421d812912e2) (w 0x335436189610d8a 0x1b24284443b92f6 0x1b4419049718ae2 0xe40b34cd5824e))) (q (q (w 0x14c7194e21805e 0x38ce0b486e500a2 0x2982759c62d18a5 0x1b647134ed79d06) (w 0x100436085449dc7 0x3c044b0843b1c42 0x3bae77981330a8b 0x241445080391d59)) (q (w 0x38144bf85451a1a 0x292c5c48b6912d2 0x2394775880d1022 0x3c044b0843b0252) (w 0x3134619454592ba 0x31fc31a8883157e 0x55471084011902 0x10ec472854512ca))))) (q (q (q (q (w 0x100609486d91e02 0x1d2c2ec45459472 0x20c44fa85190b1e 0x100c6b1848308f6) (w 0x3c0421d83c9078e 0x38844fa8bd68bb3 0x38e46b185d91062 0x10ec1e483c71c0a)) (q (w 0x259420081290db2 0x23044b4443b8a8a 0x1b6471c443b8876 0x25ec09484010876) (w 0x83408983208803 0x16a439c443b8d9e 0x176636f8ba08a8b 0x1fea441ca05065d))) (q (q (w 0x267c00780090026 0x23061d38d2a9143 0x149c294842b1ba1 0xbe418e49058dc2) (w 0xb7c5324961841a 0x28e6371833a92d3 0x299601c85070805 0x155c59581d9165d)) (q (w 0x2cbe36d861a957f 0x334420582530879 0x11d4299845896d3 0x14ce3708d8a88eb) (w 0x1d9a590c6e31641 0x2dda5d0c1030216 0xd440c44bd78aaa 0x130c264800e9867)))) (q (q (q (w 0x843b38474989b 0xc2c38a830d0e26 0x1540a680c488eb 0x9ba686cbd30672) (w 0x3782695c0370056 0x58a6b1c6dd09da 0x30cc0e74d8b8296 0x12f40ed85ce839f)) (q (w 0x297e2b78a5e9867 0x1e8c09f8d510405 0x80e3dc87b50eca 0x1a0a149c2930e31) (w 0xc2a3d1c2d1095e 0x27f455083650526 0x32b435a8cba8527 0xe743a783bb1852))) (q (q (w 0x124c20c4dd18dbe 0x1f4c59189e09bc3 0x235a702ca07027a 0x30a403182df04ae) (w 0x2d041dd816105aa 0x78c48081e103ca 0x4cc084889701fa 0xe2c0f381e5065e)) (q (w 0xb7412b4e219d3e 0x11dc04c42578f5a 0x11de26e8c988133 0x102c6688a3d0a3d) (w 0x3ab60918cc49933 0x377a775c4bb15e9 0x102c3074ef38732 0x17c277dc1e903ca)))))) (q (q (q (q (q (w 0x5542954f018cae 0x312e62588689e13 0x3c2e47c86571ab5 0x7a40f183db0be5) (w 0x5440a387de9e27 0x310611f8c408fbf 0x1b8c11f83990675 0x3c7e35d83209e3b)) (q (w 0x2bb2790c1331df9 0x17ac6c04aed8426 0x3c8e3628a789b03 0xff2792c7a91a5d) (w 0x1acc2974f27890a 0x1d2c3754f298e86 0x137434e4f2b8da6 0xcba796c1e903ce))) (q (q (w 0x2ef60f381e5177a 0x102c42287ef16b9 0x1d343794f2f9df6 0x3cce3698bd89e63) (w 0x37b279ac5551415 0x16a42924f378aaa 0x334e2758cd29e73 0x258279dce51120d)) (q (w 0x9da4b0c6cf06d6 0x95c3e84f3d8116 0x18c043832f10f2 0x7940b2816b0266) (w 0x10b212bc1e303ce 0x1f7a43cc61d094e 0x387c48347df9dfe 0x3d0631a8f0a9e7f)))) (q (q (q (w 0x1152783c6d31e0d 0x3cfc4764f4388fe 0x23e44f288e89e7f 0x27b47098f0a9e8b) (w 0x96c790832e9e8f 0x3bec47e862f11ae 0x7947a387a9107e 0x3c8679881e303ce)) (q (w 0x1dd418780fd04ad 0x18e478588d71076 0x79c79088e90c66 0x3cec46d8f3103c6) (w 0xb543a683b884af 0x3a7c593835b0716 0x35a446b87a919de 0x794319863911f2))) (q (q (w 0x3cec46d870703ce 0x3cbc0318bbc99df 0x375447c862711fa 0x95c47a8cef11d2) (w 0x241c79f81e31e62 0x2ef63608ac284af 0x79c185870b1ab6 0x2a8479d88db03c6)) (q (w 0x3cb448387cd13da 0x95e79f82570f9a 0x2f0a677c2fd0675 0x79c1b381090ac2) (w 0x35a679d88db03c6 0x236c0f181e71785 0x1f7c46f4bc39e76 0x3cfc5e180fd04ae))))) (q (q (q (q (w 0x3cfc5e180fd02ca 0x15546e888f48fbf 0x237c48081e10fbe 0x3cfc6b4889704ae) (w 0x314c4188f408fbf 0x155438688f510b6 0x3d1247ac1e903ce 0x3cc40f186350c72)) (q (w 0x3cfc26e87df11ea 0x32b41dd47df920e 0x24040f086f5073a 0x23d434e8f2491eb) (w 0x7840f38c5505aa 0x35a444b81e91202 0x237c36c84dd0e9a 0x241c3ef88d704ae))) (q (q (w 0xaa433742579e7e 0x3b7419747df891a 0x95c771890a91eb 0x38841874bc3920e) (w 0x1f543d88775116e 0x3bec5ca8847027a 0x79431388fd0816 0x236c26e81e303ce)) (q (w 0x225a45bc9071e76 0x152408487210702 0x20e455c8b4709fe 0x3cec46d8f1307b6) (w 0x35a445b88f89ad3 0x137448386fb0d7e 0x2cc245bc2571216 0x34bc185838b05aa)))) (q (q (q (w 0x1f543d887751d3e 0x3cec46d81e303ce 0x1c7c4038b9a9663 0x183436986550ce6) (w 0x2cc441d88471ab6 0x18cc31688d711fa 0x1bec45b88e90c72 0x7a448081e103ca)) (q (w 0x95c48589070d7e 0x2f0c46f89070de6 0x95c48589070ea6 0x201e3a986f283d3) (w 0x2f82423c6b30a21 0x1d4c67b48b781fa 0x95c48581e911da 0x127c2f141e9920e))) (q (q (w 0x237e3718c4084af 0x38b247ec2fd1919 0x242a598c6df073a 0x20dc36086bf1e16) (w 0x29e44784bc38f8a 0x2f0e3a68bc303d2 0x5ac656826d0781 0x7840f3831101fa)) (q (w 0x2ad444b86a11202 0x23e431c88e907b6 0x1b0478588391572 0x78c5e1874d14f2) (w 0x23c436b8e271216 0x23b479d88db03d2 0xe5c4b448979c3e 0x225c1ad83c10776)))))))) (q (q (q (q (q (q (q (w 0x7863a6890103c2 0xd6c44bc2d50781 0x78446b830b04b2 0x242c785883b0f62) (w 0x79453c8e270d82 0x23c436b81e303ce 0x2f0c79d88db03d2 0x7864838f310e9a)) (q (w 0x32ba0f1c1490ba9 0x1b341c841e58aea 0x79e28681ad0a16 0x2a3a0f4c1251b21) (w 0x1aec0aa8391873a 0x17a61e585e88bab 0x3b421e5c3cb0f6d 0x120c532448d891a))) (q (q (w 0x235e3618a8c8f6f 0x371a46dc4e71de9 0x1b4450948e98e92 0x23c63668e9291db) (w 0x3a3a47cc47d1e29 0x1b446a749018da6 0x1d8e07f8762920f 0x334a485c6d11b49)) (q (w 0x15746ba4a138022 0x2a360058e3c94cb 0x2e1255ac6fb1b55 0x1a7c68f4b858e8e) (w 0x2f863648d4a9787 0x36f2620c6dd1a65 0x1b8c6784cad91f6 0x334e3aa8d04995f)))) (q (q (q (w 0x135e26c845b09ad 0x136630f86ab0c45 0x242a21dc2fb0875 0x1d1455a461f89d6) (w 0x242e1d48cae8c47 0x2ad622880391b85 0x32be49380891121 0x152e2a5855308b1)) (q (w 0x13fa1c3c5e7070d 0x1a7c6964307860e 0x154e41f880d0d42 0x1c8c3efc7df0359) (w 0x19ec2d6873899e3 0x2bf2682c6a10d3e 0xabc1a280e71af2 0xcbc12c830f0616))) (q (q (w 0x1f543d88775163a 0xabe0f0822705da 0xabc12c82910615 0x89c17687b10eea) (w 0xae43b082588523 0xabe69482271af6 0x8c6bc80e70ec9 0x27ec18785f3065e)) (q (w 0x1ea43d38aa113da 0x179c193812905da 0xae60f0822703f6 0x1dd41488019061d) (w 0xa46193812905da 0xa4441d86850be1 0xae412d82590523 0xabc2f382270f72))))) (q (q (q (q (w 0x34a432381fb05da 0x191c14842af83c2 0x89c12d82591a52 0x305c27c42918bce) (w 0xd1626e83db0573 0x2be21f2c1e107c9 0x1b6437546858e8e 0x20064008cd08ec3)) (q (w 0x2e2441b8b690be5 0x2d1c3ff8805107a 0x1c8a57ec5e709ba 0x394c66a4b69890a) (w 0x1bb435686af1886 0x27d44414c17824e 0x2d0c2f9488393f6 0x18d41384b43861e))) (q (q (w 0x1c545a58c0684e3 0x1f7268fc6950d36 0xf42696c4bb0cae 0x1aec01688e300ea) (w 0x27046c44d2f83d6 0x1bec36f86bc9a67 0x353e3a48eda9a97 0x356e00580030261)) (q (w 0x167e3c2881b0b3d 0x17ba3c2c40b0a39 0x1a5c1ec86598cb2 0x4e417a832e9037) (w 0x157423984f89ad3 0x19e2239c9fd1496 0x1e240864d75856e 0x38ba086c1e10eb2)))) (q (q (q (w 0x5247254d7b8246 0x1b445968cd49b13 0x49c77f4b2d824e 0x36ae246803c9b4b) (w 0x11a41e685890a21 0x1b446978dbd88ba 0x1362697c1eb024e 0x1ca435e44d98cfa)) (q (w 0x77444847298e5a 0x371e33e87428e5b 0x5c2710c23304dd 0x27b44fe86571626) (w 0x143c5ea83fe9627 0x3b0c18f86bb1d7e 0x5aa717c1270da2 0x34ba135c12704d6))) (q (q (w 0xdec6d282750306 0x5aa0c1c20d06f2 0x22c30f426784ce 0x99c10682750306) (w 0x9840b54183824e 0x38bc093826b0306 0x388414641839b4a 0x36f4235807512d2)) (q (w 0x7bc35d82fb1b22 0xdac1bc81830642 0x1b44717837706f6 0x22520c1cda5024e) (w 0x21d2133c87703ba 0x99e13381d903b6 0x1b6c312864f1821 0x95e12b85dc84d7)))))) (q (q (q (q (q (w 0x187e2e38a5113c1 0x4fc08648758aaa 0xe8c616410d8272 0x304611c8c8e94a3) (w 0x300a616c9ed10e5 0x11c0a14c03875a 0x149a697c32d0656 0x308a6d2c04f00a6)) (q (w 0x10626dec6e10842 0x131c0044e2f8fca 0x1adc2884e3d899a 0x7840574e4b8d46) (w 0x5ce0f08172815f 0x32c23c9c1e10f25 0x7844514cb183c2 0x8a60f082289147))) (q (q (w 0x23acc1e10eb1 0x7843ae400183c2 0x2bee0f08afa8ebb 0x1d7a3b3c1e10ecd) (w 0x7843b2475f83c2 0x1ee60f087b88ecb 0x1eea059c1e10165 0x7843da47bb83c2)) (q (w 0x1e0e0f087828f6b 0x29da54bc1e1152d 0x78413c4a7783c2 0x11d60f0847484f3) (w 0x80a5d0c1e11741 0x18d44df41e183c2 0x4744be42038c5e 0x1140df4e538222)))) (q (q (q (w 0x18a46c04045837a 0x6fe3b287b8837b 0x9ba6c0c6391e79 0x2e8422c4e8f810a) (w 0x1de63ac87789d27 0x1a3274fc6d30dd5 0x27bc4be4ed18976 0x2400788289dbb)) (q (w 0x1162414c9b90026 0x30a41e04ee38ece 0xcbc34c860c9deb 0x2da277dc7d5107a) (w 0x7ec1874b698906 0x3c4e23e844c9e17 0x3c565f886951781 0x62261ecc3d0bdd))) (q (q (w 0x36a790c0f90a86 0x3c9603c8d23013a 0x502741c2a71d05 0x16443fa41418eba) (w 0x4245d4475d8b2a 0x2ea64fe8aa10ac2 0x3b8a796ccc30e85 0x4942854f2f87ae)) (q (w 0xac2264f3b87e2 0x375279ec3f10a16 0x87c6374f3f83f6 0x1b541d98ac498df) (w 0x44402e87d89e83 0x18940b58169023a 0x97c458821f00c6 0x20dc3d88c77164e))))) (q (q (q (q (w 0xf6c0fd887b1076 0x267c4c789250cae 0x34cc316862f13aa 0x32043798e270d86) (w 0x1b547a0893f0dda 0x119c230864f05aa 0x19461d9865108d6 0x193432986c70e3d)) (q (w 0x194632889d098ef 0x310a7a0c1fb04bd 0x1740b44f458d76 0x3d261ce89569e8f) (w 0x1f6e3fa87db0831 0x5aa7a5ce5113a1 0x9727a6c16901d6 0x89c58e8f4f8f96))) (q (q (w 0xb54031826d124a 0x89c7a7832c9ea3 0x15246274f4f85da 0x18e4055898f0356) (w 0xebc230828105ce 0xc3a055c6511392 0x24940fd832d147e 0x267c0988d330156)) (q (w 0x1b4c5618c090d82 0x52c0a9818b135a 0x3d3409980fd0fb2 0xbb47a8816902d6) (w 0x11ac23384610516 0x24fc32889c90716 0xecc4e886f31e96 0x51c0a887d88157)))) (q (q (q (w 0x14413682488503 0x1a9c1408169067e 0x2ac4ab86d90dda 0xecc14389d10de6) (w 0x195c70540ab8ca2 0x1c7a140c3670ac2 0x179c14089d50d7e 0x18d44c78d3307b6)) (q (w 0x119c23086531482 0x267c4e8864d08d6 0x3f401b812504e6 0x3aa403f88b102d6) (w 0xa1c12683af0766 0x3d2c49f80ab0006 0xa1e32889c9073a 0x22c463b8d5f13a9))) (q (q (w 0x7ec07e811d1382 0xb547a8825902d6 0x1eb43e68aa1044e 0x4cc176832d0fa2) (w 0xe4300428b98fa 0x7cc0fd816b1382 0xa2c7a7825900c6 0x89c19687d10f5a)) (q (w 0x255c1768287124a 0x2ac63e8133073a 0xecc1c5864d05aa 0x24fc32889c9075e) (w 0x89c58e40ab9e96 0xa2e36b8e38850f 0x29da230c74d13a1 0x18cc37944678cbe))))))) (q (q (q (q (q (q (w 0x1946369873a88d7 0x193c329846113a2 0x1d3432840ab8156 0x19460a4816488c3) (w 0x397a3ecc22704b9 0x39ec19e48b1880a 0x55419c4a3f8676 0x2f9e5f385f098ef)) (q (w 0xbdc4ee8e7b0675 0x286650c8b2c9abf 0x10da705c12502d5 0x2b8c1854e398816) (w 0x7ec1768e5f84be 0x3d2e36d873a9cf7 0x5aa717c7671c5d 0x1afc38e4f4f81fa))) (q (q (w 0x38b2326c64d0ca6 0x3f456c4f518db6 0x3d5608e81609ea7 0x5927abc1390a35) (w 0x15c0ea4f59828a 0x4540b24f5b80b6 0x2f263168bc89ebb 0x3d7e0a4811502cd)) (q (w 0x3d8601c80ed079d 0x58c08e8111079d 0x3d9627389709ec7 0x10c27b3c14d02d1) (w 0x53c0b04f6980ba 0x194c36e85449ed7 0xc40d445458c9e 0x19344ea41ab8356)))) (q (q (q (w 0xe1e1ed83868c9b 0x1ba329c40b187d 0x4fc645406f8ef2 0x15543264779882a) (w 0x35c4195464d8a92 0x149a61fc7d5107a 0x1abc18e4c8b829e 0x38540b14d718d3e)) (q (w 0x20f43294f6d8a56 0x1eec426465393ea 0x3dc633b8a769edf 0xaba7b9c75d0b8d) (w 0xd7c0fd8e9d157a 0xabe32b895f06ca 0x20827bac08b08a1 0x20dc2f74f779066))) (q (q (w 0x20f441a8cc69ef3 0x179c432886b10da 0x3dee3a686ec998f 0x18b44928f3f131d) (w 0x171a7becf310c5e 0x12ec7bbc3db1eee 0xabc4928a41131e 0x36c45cb858f12ae)) (q (w 0x3cc4373864d0c9e 0x1b0c4cf8f7d1392 0x27547bd86c5127e 0x37f44dc464d9c6a) (w 0x2e5c4ab46e78c9a 0xf041ad830b05da 0x195c2fa883b0eea 0x24944c781fb07b6))))) (q (q (q (q (w 0x2ac327862f0c5a 0x267c71a89d51e62 0x19344dc87571812 0x193e37386c5127e) (w 0x154e2f384dd0aa5 0x27b42a985451359 0x179c32b83db0bde 0x2ae05583be8a8b)) (q (w 0x20ec3ea82871e91 0x18e449281fb1d3a 0x2ac1c58545131e 0x24fc32789c90cae) (w 0x30244cf86e70d8a 0x3cc432689b90eae 0x2ae3698e3513aa 0x2ac4e086c10dd9))) (q (q (w 0x10da055c74d0da6 0x154e2f785459702 0x2d1a326c12102c9 0x2412327c7111696) (w 0x5a2373c14f18fa 0x7ec185492580e2 0x255e02c842e927f 0x263e2f381fb1e01)) (q (w 0x3662177c2ef0615 0x17ca4cfc3db0a9e 0x176a0fec1fd07c6 0x8943af45db899e) (w 0xd7c38949ad8f6a 0x1e924dcca770df2 0xefa117c22f0f06 0x137423947a58736)))) (q (q (q (w 0x2706017850a88e7 0x27263aa85791db5 0x275619682b3065d 0x1832055c0ab13a1) (w 0x89c32949d18d22 0x366603f8f549703 0x1d7a6d8c08701c1 0x8b43bc4edb827e)) (q (w 0x3c0609281668ef3 0x34be69780010f1d 0x29127a4c39d0679 0x42c3af4a4587b6) (w 0x3df609f87669ef7 0x1f9422c899f0831 0xf8427c44198ece 0x96a7bfc54b08b2))) (q (q (w 0x195c68c4f818096 0x3e1610f86209f07 0x11627c3c1770399 0xde468b4f89880e) (w 0x101c7714f8b823e 0x1d541e04f8d87ba 0x125c3434f8f86f6 0x1bec77244938926)) (q (w 0x3e4612186209dcb 0xe4c1cc81ed0519 0x3e4e055833d067e 0x41c2a8855f1dc5) (w 0x3e561eb84588abf 0x3e5e3b384190795 0x1ed27ccc0b500c1 0x1fd27cdc2db05ae)))))) (q (q (q (q (q (w 0xbba7cec55d0a9e 0x3e6c12c42ef86be 0x3e567ca84f89f37 0xd1e195834710b5) (w 0x3e361eb840d1f19 0x3e7e0ea84af0e85 0x96a7c0c0431f01 0x3e0428e80470082)) (q (w 0x1b7c1ce8d54808f 0x7bc0f6833a9f03 0x3e8e031825c9f43 0x1cf27d2c1390a39) (w 0x2d727d3c6df073a 0x89c3084fa980ce 0x5bc09b876a9f57 0x157e080855e826f))) (q (q (w 0x3eb60558c250775 0xa324f3c0ab13cd 0x2ac511428d8156 0x215e05588569447) (w 0x1da25a0c0ab1681 0x2ac1ba47698156 0xdc6055837086eb 0x2dd257fc0ab15fd)) (q (w 0x2ac6144b758156 0x218e05588629853 0x2a7a62ac0ab18a9 0x2ac6614a9f8156) (w 0x321e0558c869987 0x339a66dc0ab19b5 0x2ac5814ce78156 0x341e0558d069607)))) (q (q (q (w 0x2fda667c0ab199d 0x2ac4bc4bf78156 0x26055800892f3 0xe925ffc0ab17fd) (w 0x2ac5fe43a58156 0x2a660558a9897fb 0x3a691c0ab1a45 0x2ac009400f8156)) (q (w 0x25ae055896a8027 0x3212612c0ab1849 0x2ac6104c858156 0x2176055885c9843) (w 0x3a326c9c0ab1b25 0x2ac73e4e8d8156 0x3a260558e889cfb 0x3742669c0ab19a5))) (q (q (w 0x2ac2294dd18156 0x25a6055896888a7 0x38f2626c0ab1899 0x2ac77a4e3d8156) (w 0x3cb60558f2c9deb 0x216a055c0ab1e49 0xbcc1a34f2585e6 0x10040738140868f)) (q (w 0x3ebe5ba831a8283 0x1a1c33c82d70d1d 0xefc1628b749f63 0x3c927d9c74f1f5a) (w 0x1e8c0ea4f258df2 0x28fa7dbc73f1f6b 0xbdc36f839d1976 0x3ee6004882c947f))))) (q (q (q (q (w 0x20627ddc6cf1691 0x30e438c4fbd991e 0x3efe32b85f49873 0x1b2c7e0cdb317fd) (w 0xe046784fc386f6 0x2400988189f8b 0x3f2600987fc9f8f 0x13242618c4d0012)) (q (w 0x3ebe1058fae9f97 0x2d1a7e6c16f01d1 0xddc4f34fcf9496 0x3f4e1df83c11fa3) (w 0xb8c5ba89e70775 0x279a7e9cfd305be 0x3f561df83c106fa 0x23f2515ca2b0f09))) (q (q (w 0xb7c17189691676 0x3ee247ec3a31aca 0x279a7dcc013001e 0x3f5e1dd83c105c6) (w 0x1c00681ed1f79 0x167a7dec01103de 0x14d634885351afa 0x11e22cfc969076d)) (q (w 0x3a244564479812a 0x4c3f94d7d919a 0x25a41df4fd98012 0xdfc1b78fdb93ce) (w 0x3f5a7eec7491fae 0x1d24365837b1b66 0xeec1c989689fbf 0x73c0ea43938782)))) (q (q (q (w 0xf2060c14b0182 0x1a5418541cf8136 0x3f8e04288869fc3 0x3f26004800f1f91) (w 0x14727f2cfe10e29 0x7ac1904fe7881a 0xe9c7db4fe983de 0x3ede683828d0db6)) (q (w 0x371e36d83ad1b8d 0x3f9a7dbceb91f6d 0x1d3c7e94fe7827e 0x330c1b88a869fd7) (w 0xdf47ed4a878752 0x1d3c7edcfd706da 0x3fbe05d80da9fdb 0x2172548c1511521))) (q (q (w 0xb8c59d4ff19f7a 0xe4c7d383bf19da 0x256a7f9c74f073a 0x3fca7fac8e11fba) (w 0x8147c94ff3921a 0x167a50bc31b142e 0x2c6427f459f82ee 0x3fe660886829fef)) (q (w 0x1ce20a0c10b0281 0x3c00a4ffb894e 0x17c27fec0090026 0x2b044704fff83e6) (w 0x1eca470c1ef03da 0x12c422047b38dee 0xbc61788fcc9583 0x1d3c1ce82e3077d)))))))))) (q (q (q (q (q (q (w 0xbf47fc873a9f9b 0x33b41c48b3b0b5a 0x3f5c1ce8fcd1fe6 0x3fd436f8fbd1fe2) (w 0x3f660078fd89fe7 0x1a327e3c00f1f8d 0xd641464ff58cee 0x157c3b38f949ff3)) (q (w 0x18dc4b482768abf 0x362a7cac20d12c2 0x4042af500180ea 0xb8c511455f820e) (w 0x9ba801c3bb0782 0x3cba119c23300ea 0x18ac1394f2f87ba 0x30a42cf50058476))) (q (q (w 0x42c3af8f9c8b3f 0x401e27f84f90206 0x4026081810b037d 0x30a266cc38b19b1) (w 0x402e1c98c5505be 0x33ac2b0836718b1 0x237458a890898b3 0x28f4668500d83d6)) (q (w 0x21e43104a3d8f0a 0x3caa807c62f10f3 0x1802795c6350d82 0x2de43464dab9b56) (w 0x27143a085f2a023 0x333e48a8ccea027 0x1c9e17b86c50e4d 0x2f1a80ac9151f25)))) (q (q (q (w 0x234a5a5cb471696 0x1d5c805501783b2 0x59477f8beca033 0x24541188fae97db) (w 0x3f47d7cc95191e 0x3bcc5ba501b85ee 0x1b64362831f203b 0x406e07e82f72036)) (q (w 0x2fb280fc74d2015 0x2fb607e900d2036 0x2a0c2b08c4f0ff1 0x5600a881d0ffa) (w 0x406e1bc89df1229 0x330a50bc2f7142d 0xcfc19c8d71040a 0x285c08b897d046e))) (q (q (w 0x24241bc89df2036 0x47c393411785ee 0xbdc7d74117822e 0x48c4be47279212) (w 0x325439380eb02a2 0x2dd46618dde8e4f 0x1b6417b8f0d170e 0xbdc80e4a178d8a)) (q (w 0x2f6431780149ae3 0x5446b888491c4e 0x1b1436c8a1701d6 0x1bb200ac1330e4e) (w 0x547d08db30762 0x5639386c50db2 0x35c47c982051a1d 0x1b6400a833f03da))))) (q (q (q (q (w 0x2fb417b81170e4e 0x3cac5418b52802b 0x45e525893709fe 0x2d4a393c7a303a5) (w 0x24dc27f874b1482 0x309c40685551496 0x29c436084dd13c2 0x24e44008c349093)) (q (w 0x1a442f28b4c9003 0x45c4064a178c1e 0x137462787850aae 0x2d3646e901e822f) (w 0x2a3c2c781331091 0xe7435086a71202 0x45c6f888009093 0x18d431c893b1262))) (q (q (w 0x1d3442487610c5e 0x1b645a6889d073a 0x565f680151282 0x25f208bc62f1cd1) (w 0x239a400c1450296 0x133447348498ace 0x2cec4604b4d898e 0x2fd442748c1851a)) (q (w 0x30d64848fea97db 0x2302687c13d1c91 0xe8c1db82e305be 0x359c4064d7186f2) (w 0x165c18d89e103e6 0xde46b888d3023e 0x377e4dd89090266 0x165c6f8cbbb184d)))) (q (q (q (w 0x35c4469813d1c93 0x30d44dd85551bbe 0x35c600a890912b2 0x5a229ac5351669) (w 0x22440318d7b1002 0x2cdc2e281dd068a 0x3474406882113c2 0x26ec2b0899107b6)) (q (w 0x297464d816a9a3b 0xedc1ad871910d6 0x224465782e70cae 0x22cc2b0824f03ba) (w 0x2ec5ba4caf8746 0x224417383b701c2 0x2ee48484b10982 0x2ec3ee8b9316f5))) (q (q (w 0x347465786570116 0x26ec459856109ba 0x48c76e4b938746 0x4cc0b28113195f) (w 0x3af44694b939726 0x158461a89bb1726 0x256426e8d711166 0x38844be4b93802a)) (q (w 0x5840898123062e 0x2d1c25d8ab0862f 0x48c03a897c9563 0xc5e0b283170226) (w 0x2d1a68ec5b711cd 0x2242515c4dd1456 0x3f7c4eb4d7181c2 0x9ba5c9cb931bbf)))))) (q (q (q (q (q (w 0x1d0c03f82cb058a 0x388680083ad12fa 0x40040b0807f12f9 0x3b767f3855e9cd3) (w 0x21d275bc11f1d6d 0x20042c7807f0176 0xe844dd81651c42 0x48c66286af0d6a)) (q (w 0xedc5ba83171002 0x22cc75d88d30746 0x30d44dd85551d6e 0x25a410684dd0876) (w 0x2e4c4e1890912c2 0x10ec6578e688177 0x2ec099813d11a6 0x2e4c4e1801512b2))) (q (q (w 0xc5e333828c8177 0x3cba05dc0bb1bbd 0x47c6dc46678272 0x20143488f7892c3) (w 0x2d2e32b8b471696 0x337c05d4b938ac2 0x17b45998d76986b 0x201455c883710de)) (q (w 0x2d544a78555168e 0x5426e895b1292 0x3792657cc350bda 0x14d26dcc62f0cfa) (w 0x27d441e885b142a 0x179c20585ef1062 0x2f942ae8db9136a 0x14d61ed84dd0cae)))) (q (q (q (w 0xa342f38db91369 0xbac35c82f910b6 0x3fa460e835b063e 0x14d41464ddf8d8a) (w 0xde418f86b905f2 0x20c46ef86950e1a 0x3fa426e89e51f7e 0x37541ed86c5023e)) (q (w 0x23042cb88c48a6b 0x4346dc89e106e2 0x17c41f1898b0bca 0x297441a84f91d3a) (w 0x13745e38b6d10d6 0x359c4068555031a 0x1fe480088c48e1b 0xc7c4f082fb0b2e))) (q (q (w 0x1c641f1835b021a 0x2ae443684fd09f2 0x1a442f88839106e 0x2d446b3880d0e1a) (w 0x82c29a89870aaa 0x3fa44b081f3040a 0x4a426e818d023e 0x17b405d86c5002a)) (q (w 0x22aa29accaf186a 0x2d2a386c3db1726 0x23061ed855509ba 0x1c324b0c62f1e65) (w 0x9da386c4dd1182 0x287414c84c11fc6 0x37946dc8673051a 0x216c2f3898b0c5e))))) (q (q (w 0x27961ad871910ca 0x276c22c87790ecd 0x25864b0898a8ef3 0x279437b8b4b8ef2) (w 0x13e4083810107c2 0x27d441e8a5d180e 0xbe438c886510d6 0x329c190835b05d6)) (w 0x155c26e8fe90636 0xbae2f686c516a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,824251646380515380),(19,126033025614159698469126149),(34,86441664369572614550798343),(35,103374078441400680801665031),(55,21763099804354644795244548),(62,923348437818286213),(76,9887945740058838016004),(85,6862968007225662095493),(87,389300641935207681905832873525591345864708),(89,3189150858733424164177580376726053472253952017),(93,9150400305007063375924),(96,67103426701360601070977159),(116,130869245464505973024653331),(123,100067639189659),(134,215421516141055859897210675204),(139,1153058410180960425),(141,959366236432547868),(148,1491011),(150,609136625549358428175966994566),(155,1062178850868924119162109984787),(160,25691666153878105062809606),(184,1711436586065633340),(185,2150128559605231334346751075393563),(193,123159597981865),(194,1031441426750709908),(200,16783410208714565355257269412828520470),(208,8154397711225463095432),(213,990895282651873413),(222,9076870067985376272585),(223,262463237744553761983627837444),(227,67405731727066671241920652),(231,59243416400319521383055493),(240,28317776298909169624835092882556359134184931999748),(241,127008023060627),(242,1153060607928934588),(243,66498779337645890406162580),(244,623995532539951397781544075397),(254,13134536697925339521029),(257,1121524411662123108),(268,810742502202318980),(269,1026915284316102788),(270,1026919682631049348),(276,2150190453584585897409895756611588),(279,262474118076930293647676858374),(281,792729753027379335),(290,819750800968704134),(291,1035927981531660455),(292,1035923583082487942),(293,1035927981128999046),(294,1035927981531652230),(299,140752589652175),(307,711654512695975969),(309,69823804902881143901438114),(312,9187509969790390550692),(316,3910993503941141299230),(320,309515538814235019913793347604),(323,11437445230550093045801),(325,136904567349449),(326,102266259734690),(328,886454532439467932373360123940),(329,15385147558008279416877),(337,70126147096801536703266948),(343,4612149944718035689513),(348,27808430166968156451012616),(350,126941269622481847775969294),(373,12505212788778679467283896318562711813556136974093443576291357),(375,1387177408666705956),(376,1072080858955935917306779172883),(384,25692699261640218597556232),(387,8458606640825314068308624958464037),(395,9335119980315284979874),(397,103366241058964),(402,1139534412930891924),(412,104465886920854),(416,1589797059492626440),(418,30528771538038851413549064),(419,124833028297934009629335590),(426,1153058409375260853),(427,9445859000901500125390),(432,1711436584052023325),(440,851279847053607069),(442,1139514621251829917),(449,1711436584052219964),(450,1153060604975915181),(451,107598198429891477224464425),(456,12282380438),(457,1153024870982164642),(463,1153045214564835473),(466,1153024870982107281),(481,80273342496835),(485,224307217989731),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(498,247610980104290664207699984388),(499,11953940565911115702276),(510,954875284611965060),(511,1026932878649892996),(512,67),(513,1026937276964839556),(523,12027664488512367419398),(524,31058303734153268455932658215818346623107611017220),(526,1044962122311262409),(532,122060220784775),(534,963883583378350214),(535,1035941177416278150),(536,1035945575865442438),(540,1013427027905642644),(541,125906229469331),(549,70126110207823587592184006),(553,75264155684704446714396840),(555,12027736545556649533446),(556,15053020595190753755202),(558,923326993851793540),(560,137455665529022),(561,932334193106534532),(563,2535571103424878000936832075251758),(564,986377388634980484),(565,140754200338633),(566,119860593524899),(569,15385147574503235821645),(570,34714098371530974360876913147404806476809793323014),(571,31133566489239492302766102),(572,1052281677784264068520481103889),(582,16913375373),(585,202317387915335),(589,124825649582289029129879566),(619,123159329702032),(620,1044962120431952038),(632,981902380739747986),(637,1967626492090101650069814245589012),(645,120960574849172),(649,1130537661654278292),(659,122060220711062),(662,1013428127551529110),(665,1040449725718405270),(666,343037860227735203517085588064811925282868),(667,126941712488478997090025498),(674,1607829052335898692),(677,123314344747336099095494722),(681,32644723813294625893433412),(687,462801633109047799366691617327194348625926),(707,1135030266232471708),(710,1098995419684708530),(719,57430396659829944861565083),(727,9445859002550767567054),(730,1117015317564457119),(746,14430134455),(747,1153056760980685022),(748,1126030763625996447),(749,1013431976714641553),(756,222108194734179),(764,5192923331761572835453108523466949),(768,1062977070777794724),(771,131401304367238),(783,29319919527919615061131286),(785,1139547611298635964),(804,8560320698775009566884),(805,208915598762076),(806,14295474326),(807,309521886043794948981476966473),(808,14429618323),(809,15237474527328594370598),(812,1603336999258398788),(819,144294679154210597713161860815333953298438),(822,138554371768492),(823,130307430383788),(824,138554371571884),(828,1648378493358686254),(833,131407076245678),(834,1139545961628704990),(846,1878068121400131634),(883,1040453574143000735),(888,136904701436071),(889,17181909224),(902,67705601845575715761332297),(913,1153060608667254972),(915,8818579617206003556506),(916,9482725463602595774642),(917,77682560807326758433603762),(918,1116971878934913053),(921,123709958095056),(927,140753462083774),(928,9298185943824139460677),(940,1751936540138848260),(941,8191210140077953040531),(942,119687567288493311217205314),(943,1787965337157812228),(944,1153058410180968631),(945,124824616379946375282081811),(946,1823994134176776196),(947,1842008532686258180),(948,76171514145718916993065096),(949,129660319644891343849947155),(950,15385147558008749203476),(951,4612100396326377136148),(952,31133308234815862091358230),(953,1535796199658586172),(954,3547445),(955,1121526065091354820),(956,32704912707004740883904877098631510030087232831492),(958,3350797),(959,3514641),(960,3547409),(961,1769972931565568044),(962,12618036865013211799574),(963,14942340130748496445506),(965,3252501),(966,81919253839900),(968,3416349),(969,38365811920806453636391324482660539411576364630033),(970,3514653),(971,3547421),(974,3514655),(975,3547423),(976,3350817),(977,16040902799),(978,140749770719391),(981,240188175866910156919629152264),(982,3481897),(984,3547433),(985,126035128804232467466305562),(986,1783483730447679532),(987,125359158239381),(988,1819512527466643500),(989,1842030525603495980),(990,3252549),(992,29319919505397767626555414),(993,11400650838089163833364),(996,14056905428455328612372),(997,2548009),(999,3449143),(1002,3547447),(1003,1711436584052031547),(1004,10920936392637465042952),(1005,2150187984958800258232302042628102),(1006,37782916796576829731733536),(1007,8744783632612264747156),(1009,80273342496875),(1013,3023177),(1014,1481734860644696132),(1015,3514697),(1017,756685010740740136),(1018,14610298737421724516418),(1019,1026900988382969956),(1020,900800198816596040),(1021,954843394345042004),(1022,1134987379439861884),(1024,136350113390724),(1025,227806659853984634505198206984),(1027,16980582632),(1029,1108016912255041711),(1031,1107986125795221654),(1033,255041945254946268964603609110),(1035,963850593599782998),(1036,819735405523927094),(1037,1603336998251765833),(1038,1035908187637710950),(1043,3514721),(1044,1008926177124515936),(1046,810728206269186100),(1047,657604719426961424),(1049,15385147562959034818628),(1050,3449189),(1051,3481957),(1054,3383655),(1056,3449191),(1057,3481959),(1059,9261364524271848161428),(1060,9150598491985956929693),(1066,3481969),(1067,1040435979809554582),(1069,1860053722890649650),(1070,16980041890),(1071,37782953658532082641051652),(1072,16712106209),(1073,139103590326434),(1075,1031445275242299525),(1076,8486470663287281696936),(1081,107605761626495690282967060),(1082,37782510954693660796125206),(1084,609136625549358436973267959942),(1085,13134568224770857803817),(1089,15237433991081509568534),(1090,15385039458423552778281),(1099,17181409329),(1104,981901280825409620),(1105,51177427936563469212387987541813526534),(1112,8560194581487600410695),(1115,120960573808661),(1120,4612140935321905438793),(1121,711649014467035166),(1131,1121517267924459668),(1133,1121518367436087446),(1135,8781695141208258961583),(1136,10939973686),(1137,73752887527039391577047177),(1139,136354073264332),(1140,16980418733),(1142,120960709206197),(1144,1031445275242807497),(1146,1396197252036706342),(1148,1153060607123661005),(1150,6936800023366205694109),(1152,137455665397950),(1154,8523395679379461947524),(1155,990909030104211589),(1157,140752992002223),(1162,136351724003460),(1170,10067517575),(1175,10920801280799883427857),(1183,11363649245956354228265),(1186,1396198901773951026),(1187,732935767929021517622503874577),(1195,1035941177416278159),(1199,563005482785480745),(1200,9187379368149975351368),(1201,8560329705973257527462),(1203,1544768760739938326),(1204,102266461036706),(1205,123710025072775),(1206,7933032307332180639879),(1207,77380587633871627382128813),(1208,1139534415078768836),(1209,77380587633871626778149068),(1210,110510986133639),(1211,574473093641759578005508784260),(1212,824256599887724694),(1214,136349240836228),(1216,8486403092793753395252),(1223,13134644787066249322537),(1231,12544348975607361216585),(1238,17613609726801645310645872814238875652),(1244,517249969098023311461261407400700556984364),(1248,990909025943101573),(1252,139104060448925),(1256,1612356293946564646),(1258,1396146124410445846),(1260,12618036868861838114889),(1261,12618036870511105556559),(1262,1107989974220185750),(1263,846776247090651269),(1264,1540282755446382614),(1265,114860497212369227316109380),(1267,12819202210),(1268,69823140833611887920095368),(1269,15101296848),(1270,3416421),(1271,11342626951),(1272,108313439240333),(1273,118211594543302),(1274,3383639),(1275,14295670920),(1276,1481735960290443286),(1277,3383607),(1278,3416445),(1279,3121505),(1280,140753462083795),(1281,66498963570875804693971084),(1282,1540282755446104086),(1283,11437373172956055117855),(1284,1153060608667254997),(1285,1531274456680013844),(1286,122060220809366),(1287,14430126239),(1288,954846142989500446),(1289,959377233696587923),(1290,12617964806318856790047),(1291,3992165544679353333919145989069743196469510164),(1292,68916630976875698041798824),(1293,4612235516961729675312),(1294,4612235518062315143248),(1295,16443154556),(1296,141303955292256),(1297,105014904504479),(1298,1612349146651205702),(1299,2892061),(1300,139104597278908),(1301,31133566511758590756855830),(1302,87421510402190),(1303,16980345013),(1304,2892087),(1305,1544781406935744532),(1306,15101313244),(1307,37783433305389451108974621),(1308,1040435979809603750),(1309,2105468),(1310,31133566489237843035340822),(1311,1153047960726446248),(1312,140754200109225),(1313,1153021571506962486),(1314,13134536690778379984932),(1315,1153021564997255208),(1316,12282405023),(1317,3416405),(1318,2892117),(1319,73753182891143743537709225),(1320,1153058960070942879),(1321,29319919527919614859722784),(1322,74357498236005668642955430),(1323,15827743316089871400992),(1324,1040449725517078678),(1325,139104933036257),(1326,3449173),(1327,9003024534998502449353),(1328,1153060609204256956),(1329,999917328266346631),(1330,1878069770868924493),(1331,116561051746388),(1332,990909029768831124),(1333,2793769),(1334,900801844728102964),(1335,1661888742552027174),(1336,136905640345652),(1337,136349441753140),(1338,16980549716),(1339,262470492037476332793191841836),(1340,140754200461527),(1341,16980549684),(1342,140754200461495),(1343,134703596765236),(1344,1098981675319402643),(1345,1121531563521679529),(1346,7933005284632488460420),(1347,57732960210173972947640468),(1348,17181311135),(1349,1108020212937572502),(1350,9187514494832574906515),(1351,104465887019158),(1352,104465886945415),(1353,13490184327),(1354,17181409463),(1355,983027757818548728225922727940),(1356,633901773675207329297907171490),(1357,1098981675453816980),(1358,1044947826982305928),(1359,105015844151461),(1360,3416373),(1361,1153060607593439420),(1362,2793781),(1363,1535756613347213332),(1364,25692699239112873404039188),(1365,12101424440460393652241),(1366,13490266262),(1367,30528992889958886600376340),(1368,30528956027997586780135456),(1369,855784546259771542),(1370,70126110207819738898407560),(1371,29319845709414273399390228),(1372,3514709),(1373,127554691555464),(1374,2941285),(1375,29319919496391666742583325),(1376,1477295581642129416),(1377,2040052),(1378,140754200477877),(1379,1139527817807634633),(1380,12147990664),(1381,83021986971678),(1382,703187724824897537175839735820),(1383,9002835366219214913669),(1384,140754468339869),(1385,3121509),(1386,959379434061930644),(1387,110510986133649),(1388,1212425),(1389,106389051217826614903808017),(1390,13490110609),(1391,136905708339413),(1392,8191210155471250104470),(1393,2531625),(1394,10067443733),(1395,9126993941),(1396,10537205893),(1397,9076897086833690296498),(1398,9335097462319832539309),(1399,1387154318989631508),(1400,3449175),(1401,3449161),(1402,29319845686892427106058248),(1403,29319919473868721944264712),(1404,1153060609338491102),(1405,262468981064678267941168398340),(1406,255046176864326375480163336233),(1407,76171329691790631067287748),(1408,9298226493818341236872),(1409,1139514621721690274),(1410,3023145),(1411,1108016365116571827),(1412,1878069772278267964),(1413,1589839396126556220),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,11990861078954968186946),(1417,1878069770868719652),(1418,1121496924677243028),(1419,2793801),(1420,1535771458297970756),(1421,76473561146694288360972484),(1422,1396149973036736550),(1423,1603340847750471748),(1424,75566866777478066511241399),(1425,3514711),(1426,1153045214430601417),(1427,10920927384338698674214),(1428,5192923331761572835450359744471250),(1429,12544222866021097578525),(1430,8412674663849934520452),(1431,1071984270166999238),(1432,16980492471),(1433,1026920778988101686),(1434,1540282755446382662),(1435,1585320401322975264),(1436,37783433305411993916112928),(1437,138000387637410),(1438,1544764912113598486),(1439,2695465),(1440,1153018272503029917),(1441,30528992813381748808515604),(1442,1585320401456848913),(1443,12544240884268099321929),(1444,134152566751389),(1445,147289833557111191736649413513439852133583143280486860283751579652),(1446,1117016417277452433),(1447,114860497212360430753120276),(1448,1026930674592751688),(1449,8412616116498780954676),(1450,8412616117598292582454),(1451,1098981675453816996),(1452,6641476438213530296372),(1453,1950085029682266120),(1454,1477234008990990344),(1455,8117414171977157157004),(1456,936841640957542536),(1457,1026930671908069381),(1458,9003042535651304448173),(1459,140754200223957),(1460,1153060606586691772),(1461,37783433282889047305846804),(1462,37783433354950489835978772),(1463,1711436585126035539),(1464,15200680126069894455316),(1465,114861087508179586625601596),(1466,103915996954786),(1467,15385147558010427047996),(1468,3023201),(1469,3984933619668022067232),(1470,12101519022650443767878),(1471,990912328638914717),(1472,124825391327875845084078121),(1473,2924841),(1474,1139536065151541458),(1475,1098977826827509908),(1476,3481929),(1477,109960827248721),(1478,8560320698775009263749),(1479,12544222866021097775172),(1480,1121531005711491109),(1482,26297162157928486757777430),(1483,140753931976887),(1484,1108016364915245215),(1485,1153060609338491070),(1486,1396146124611698710),(1487,136905574113481),(1488,15089819494550180372486),(1489,10920927384338228887560),(1490,8117414156583860076691),(1491,1711436584052031539),(1492,15385147554160458506269),(1493,15790975927630359339028),(1494,554659404659050865896937603208),(1495,1544788003401547784),(1496,1544788003401547844),(1497,67707446857794294348103816),(1498,2810153),(1499,139102651064477),(1500,29319661241973535297241117),(1501,1228821),(1502,2040037),(1503,1878069770868981820),(1504,562996686222671901),(1505,9445872512250003554485),(1506,37783433305411991298629661),(1507,1711436586065633372),(1508,136904701550793),(1509,9076897086833086128283),(1510,1711436586065240109),(1511,1544788004811014224),(1512,10066501641),(1513,113260906021007),(1514,13490266260),(1515,15385147560759206117436),(1516,136905708339381),(1517,1927609368179417180),(1518,26296424243129542303277076),(1519,9003056068993060806820),(1520,9445872512798752882876),(1521,1013430876867518663),(1522,309517654545131344502293340220),(1523,32644723813277031559643172),(1524,1098996520874180756),(1525,2924887),(1526,13614192578987347722262),(1527,1130534910794539170),(1528,4612235505416387600413),(1529,1612349146651058246),(1530,15237506057473788264470),(1531,1153025970359517329),(1532,12544348967910376710164),(1533,77380513720764852942020770),(1534,140750106149009),(1535,9445872501801488810146),(1536,1477220814649892881),(1537,999912928475078810),(1538,77681158607051135160295560),(1539,12544348966810663755796),(1540,140754200477909),(1541,136905708282069),(1542,1121523316177813670),(1543,8117414164280441471121),(1544,127005875388585),(1545,1153056756819361936),(1546,1153052908998426768),(1547,77380440032891391016607912),(1548,136905574064343),(1549,136904298913973),(1550,37783433323421443348201508),(1551,9076811512392852299974),(1552,1013410532345225366),(1553,1108009218089869510),(1554,1013414931666845844),(1555,3468402264857574031380),(1556,103915527094429),(1557,1153058960070656095),(1558,126041880375618785197236244),(1559,9003074083391569952837),(1560,33249260460539738727956502),(1561,12986944728737324982289),(1562,8301850077616424001588),(1563,1107994922022486151),(1564,114854631251345926030852133),(1565,5192920848324896149781944565596316),(1566,32644723813290777401393160),(1567,130881457447797740938911782),(1568,9445872502903752286414),(1569,117112082825397),(1570,486428896494166033),(1571,4058770141607283261478),(1572,1153045214564933789),(1573,8597151127729539006632),(1574,1013429776953188487),(1575,31133234447846165530722324),(1576,134152566751365),(1577,16712007905),(1578,1153022121733275805),(1579,1153060607928934601),(1580,37783433354946641343717405),(1581,309517654471344368206515503124),(1582,309521885785527021147976441885),(1583,1535786853340037188),(1584,1139528917520589001),(1585,309516142871316460353938964500),(1586,1153045214363574429),(1587,74357424264358147099336872),(1588,13490167941),(1589,9445859000898815402159),(1590,140751918088351),(1591,9076870067985173766183),(1592,1108007568553951367),(1593,1906761930002718150681697443897352),(1594,9445858993754741334194),(1595,118210252169382),(1596,1108007568822427798),(1597,1914089222039158820),(1598,1228933),(1599,136905708339429),(1600,16711999717),(1601,140750240473255),(1602,1153021021282099345),(1603,1153024869572796561),(1604,140753394696365),(1605,122060220711071),(1606,75564874335441879278280861),(1607,12282380454),(1608,103366240837765),(1609,1368199),(1610,12282405014),(1611,105014636109975),(1612,31133566520765789206003734),(1613,102767845067537494347259986),(1614,9076843046387410083975),(1615,77380587570812985120686244),(1616,124807187701924),(1617,1477220814515478536),(1618,1477220814515675153),(1619,124806717800596),(1620,140753528930479),(1621,118211795779765),(1622,9445759885970804342800),(1623,5111662450846063890914947782590516),(1624,3166850113202627131669033295454382120826470417),(1625,255043456596755788029891960852),(1626,73752924623199418436657316),(1627,17181409343),(1628,17180385341),(1629,1153056756819443887),(1630,1040432131183132807),(1631,954842291477291049),(1632,255041945254959779763485720598),(1633,105015642783906),(1634,1031423832416747653),(1635,14056914439506230026281),(1636,1040435979809628310),(1637,963870386419851397),(1638,140749770711190),(1639,9150409318809092767876),(1640,13208332683068834390054),(1641,1139534413065109649),(1642,117110136520868),(1643,1134986279256465449),(1644,12616982577),(1645,1153018273174143135),(1646,1121500773102297223),(1647,16711950517),(1648,1139534415078768788),(1649,1391679912071176228),(1650,140752588628061),(1651,139100905914530),(1652,202324166148144),(1653,12544348966810663952413),(1654,1135011022027219100),(1655,1107989974488637606),(1656,77380587534779238151594132),(1657,9076838540037124833391),(1658,9002970490149545255045),(1659,17181909205),(1660,77380476935386738898747591),(1661,5192905996973433584918596347543654),(1662,2150183033198643116711202311913476),(1663,140749770711185),(1664,9297978755151536250903),(1665,9261364533069014925476),(1666,1153056210285240527),(1667,77380329253315318612508831),(1668,7896021713497137275014),(1669,125355601207437),(1670,927845989125062799),(1671,12618009843415648755743),(1672,1121500773102297238),(1673,851249055828189225),(1674,1098981675319574661),(1675,68916889132202542184505492),(1676,15385147566807594008612),(1677,1477234008990973960),(1678,1117015316960477343),(1679,37782326446705681365180436),(1680,1153060609338359998),(1681,102266460979345),(1682,15053020599039849799746),(1683,1130538760830238870),(1684,13208364209366676987945),(1685,792726454291046533),(1686,37782658542159797328248864),(1687,51509329287318229683920250671667920900),(1688,136351925542928),(1689,1026940575633997924),(1690,12818235422),(1691,130307430523052),(1692,1117015317564473548),(1693,77380587624864426650747068),(1694,1333140809469730852),(1695,8191210140077483237511),(1696,16980304031),(1697,1026918033095172228),(1698,13208332681418425950249),(1699,77380587633871627382005948),(1700,118211594543305),(1701,9335151503865019818162),(1702,13490110599),(1703,139104060407965),(1704,11437229051169969717255),(1705,7674750854955835465861),(1706,139104731513022),(1707,6494033123002691993736),(1708,24696938576),(1709,954862087519248519),(1710,544759510679549846363074347148),(1711,74357424264358147300638888),(1712,1603350193599430724),(1713,14698602694),(1714,12617965744),(1715,15385147562959034818596),(1716,1396163716931960851),(1717,117108525678728),(1718,139104597409980),(1719,1040453574143418569),(1720,9150521906048984481808),(1721,11437229051170506792998),(1722,1648378493358686247),(1723,114861087508179586625798212),(1724,1612345298024325127),(1725,12147892357),(1726,77379665170522063165964316),(1727,1603340847884836932),(1728,1121506819946389668),(1729,1135012121739755550),(1730,12101501004952929615880),(1731,108312969494662),(1732,14429888659),(1733,87421107634311),(1734,968378385771700374),(1735,1108016365116571771),(1736,623995532539951397781544075412),(1737,65894390187793823386845316),(1738,981902380337037398),(1739,1108016365452378302),(1740,92919269867653),(1741,940942028867007173638538887204),(1742,31133566403654604560826376),(1743,13208332683068297371689),(1744,12987449133546267705376),(1745,73752887671172173986431108),(1746,122060220211335),(1747,2941239),(1748,1026923530653311108),(1749,623991905946860888497117528197),(1750,1657393389127729200),(1751,9224480044422792798398),(1752,936859235224002702),(1753,134153036538019),(1754,1130537659036631188),(1755,9076798001593969721415),(1756,1121523315976298665),(1757,1878060425020194884),(1758,1040455223679312073),(1759,32644576221334235246886944),(1760,1711436585126035547),(1761,70126110207819738898301060),(1762,1589821251701473300),(1763,1126026915335233695),(1764,1711471770639106140),(1765,29319919527918515347783700),(1766,131407076245695),(1767,7564070402610823307400),(1768,123707340374173),(1769,8117490733720443977873),(1770,4612140935321771122724),(1771,13134644785966536564809),(1772,138554371571901),(1773,11437445226701466550279),(1774,125908377215123),(1776,12027736547755672788998),(1777,136905171460325),(1778,1121527164670107874),(1779,1076486768202145926),(1780,1076488417469587590),(1781,981886983952621719),(1782,1585320401457348681),(1783,7859218307238809895077),(1784,5534446611061212356630),(1785,1098981675319574685),(1786,1153045214564835529),(1787,1153045213558153375),(1788,8560329692229227577479),(1789,1108007568822427783),(1790,136905708437729),(1791,13490364549),(1792,756692158707171368),(1793,103372603323447402004365382),(1794,28412966877252667945951263),(1795,64080447947945132453707920),(1796,16980582625),(1797,14295302277),(1798,309517654545099809957106393108),(1799,7707625167042179892444456842395668),(1800,14429905044),(1801,16711983329),(1802,1035941177416278153),(1803,15975623494759893843988),(1804,16711950549),(1805,255044968012293734397047472136),(1806,12282282134),(1807,2040021),(1809,1540298698834763798),(1810,29319919527919614859411478),(1811,16980582646),(1812,37782510954696409440813088),(1813,37782510954692559136620573),(1814,139104731644094),(1815,252563344724350999821138575364),(1816,136901949841576),(1817,118209782136967),(1818,2072825),(1819,7785431311700773118084),(1820,12101528030949210136644),(1821,609136020496080754009288392838),(1822,1013429776952729733),(1823,139103322226908),(1824,10671497351),(1825,1612345298024783945),(1826,4058720595962860273696),(1827,14429520007),(1828,45338297318277893882896406),(1829,1022438075987951764),(1830,13355892871),(1831,122060220317831),(1832,2039989),(1833,136349979156614),(1834,118207433212039),(1835,1212551),(1836,756686111057674280),(1837,309514329740872988338164072470),(1838,14429708436),(1839,18135842874297623232413704),(1840,73752887527039391577047172),(1841,1585320401322614801),(1842,549707644132965457223742521478),(1843,959370086871089300),(1845,28413151353713248545513494),(1846,17181409439),(1847,1535760461839351828),(1848,82473305383045),(1849,86321730297989),(1850,1108003720128938134),(1851,131407076384942),(1852,12618036868861838041110),(1853,30527590802285351592599560),(1854,1153010575720292497),(1855,16980287645),(1856,1153058410180960485),(1857,140753394712749),(1858,1603350193733673028),(1859,1098999269787607236),(1860,1153043561270468765),(1861,15385134050509878386741),(1862,855787295776981137),(1863,792726454291169425),(1864,15385327720139007500380),(1865,2150158272886700134584118252052486),(1866,1153043563149664431),(1867,1855527031841275912),(1868,32644723813297375276466196),(1869,12544240884268099248148),(1870,1603340847884836900),(1871,140754200461544),(1872,4949482416688578056024804088381572),(1873,136904298971356),(1874,1098999269653364869),(1875,1121517267790217349),(1876,11342684293),(1877,240186060320566857406815117332),(1878,125906229543045),(1879,9002898420463094104198),(1880,1387141674270367764),(1881,136904701649097),(1882,11363757329598631878676),(1884,1153043562142883990),(1885,29319845718422569682706454),(1886,29319845718422571293335581),(1887,1098995421161300116),(1888,140752589643931),(1889,1031427680908943508),(1890,14430150815),(1891,544759511306613043529272934533),(1892,1031445275242733716),(1893,1013430876867518665),(1894,1153052361591742654),(1895,140752589611216),(1896,1657385142522028080),(1897,11363577188362316300317),(1898,1040449725517054102),(1899,9445872510598185975981),(1900,1031445275242733749),(1901,119989097627488584571437060),(1902,31243388768926479236748423293689065651700307828757),(1903,1477262046537498692),(1904,110512261218452),(1905,262470492037476332790507159556),(1906,139103590645917),(1907,118209647952019),(1908,1153052361591603359),(1909,3579082721602243395592),(1910,1612420065151172678),(1911,990895282651840645),(1912,1108003719927685270),(1913,1107986125593895081),(1914,1153018273308360861),(1915,140754468937943),(1916,16980582615),(1917,130881457479341079802462230),(1918,1228809),(1919,11342610565),(1920,117108055801989),(1921,127008023134415),(1922,25692699239116721896177684),(1923,16712106216),(1924,1108003719927611575),(1925,11363649242107862130708),(1926,1121499673456427156),(1927,140751515803838),(1928,15101313232),(1929,8154384229017440518280),(1930,562997787881807901),(1931,936859236700815493),(1932,136904298799273),(1933,136904298971344),(1934,127005875388591),(1935,1098994319703179412),(1936,116010960257179),(1937,140754200223925),(1938,15237573608719084118071),(1939,1067469673342738564),(1940,74357719556396108056346774),(1941,136904567431337),(1942,75566940595977357905723554),(1943,2150158272886700121074969509773318),(1944,2040040),(1945,16712007861),(1946,12544348973408069525524),(1947,12987070831177568526409),(1948,1108009217821393094),(1949,120960574890117),(1950,8117526773515532419205),(1951,37782658542155949037494313),(1952,10920927384338698674184),(1953,8744801638765309755528),(1954,117111143178419),(1955,13355778183),(1956,135252212596886),(1957,1153058959534121150),(1958,1204360),(1959,1114133),(1960,139104194715838),(1961,172041),(1962,86321730224261),(1963,12617996332616565317651),(1964,10671521939),(1965,999903582089371783),(1966,14295416979),(1967,118211795378312),(1968,7342691439533838475398),(1969,7342533810797765787782),(1970,1139534415213011140),(1971,12282224776),(1972,1035945575865442455),(1973,118208171507848),(1974,609136020496080757307890385044),(1975,1652879341253935148),(1976,2251609940426824538008949281472556),(1977,8032705744873831698113613118668866),(1978,1044945627757707433),(1979,309515538777382077359308013641),(1981,119989023840511190087385094),(1982,123615875086332472095555588),(1983,67797524066769768370557910805874589762),(1984,16980361399),(1985,1878069770868981796),(1986,9076843046387410583591),(1987,7010605008561659625614),(1988,1010191111911895880212456988738),(1989,1026941673467609245),(1990,2150158273491421285300415744196626),(1991,139103321890992),(1992,74357498236005667501957255),(1993,1107986125593870486),(1994,8449514108801221148808),(1995,31058303734153268415367839008515005775213108445188),(1996,59847953106111429574983815),(1997,119694577091753373440720932),(1998,119688268305299409180672066),(1999,75566940523911518000242838),(2001,1333140809469730854),(2002,12617964804669589348371),(2003,140754267390135),(2004,12101501001654193168391),(2005,13208364209364596613161),(2006,9445746379021689831572),(2008,111234678907652679683129385),(2009,8818557081615076704404),(2010,8818579617206003556502),(2011,9445732859425439604886),(2012,981897982156111924),(2013,125906229543069),(2014,1335350),(2015,1603350193599184932),(2016,77380587606841230236229800),(2017,1153060608130064552),(2018,9445872501804105965716),(2019,981897982156128310),(2020,1135026966690889852),(2021,9298172442926567202940),(2022,123707340464297),(2023,15385039471619370270793),(2024,105016045510818),(2025,140749636444322),(2026,140749300842653),(2027,140750106206370),(2028,981897982156013608),(2029,140748831080605),(2030,16979927202),(2032,1387176309222187044),(2034,114859316620739711664037924),(2035,12617964804669790674951),(2036,134152566628500),(2037,123707206213794),(2038,123706400850077),(2039,6494042131301458346120),(2040,16980041782),(2041,77379554300910288608657462),(2042,1657381293090275375),(2043,25692699293167065391202324),(2044,619027450555899340452879679642),(2045,9445859000900963131591),(2046,981897982155915292),(2047,1603372184301772898),(2048,92919404068999),(2049,1153024870042583199),(2050,8523427179288220205191),(2051,56494725384528362084999568864028565510),(2052,2150145887743171664255145149112326),(2053,1153022121263513757),(2054,100616253898804),(2055,5050929127632399317604550258770054),(2056,194071184932912),(2057,881489478710442563079510859812),(2058,9150693046685531472004),(2059,1116979575516307485),(2060,9187491959240171733149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344f2c74d1fa5 0x2e4e08981230ff2 0x21ac41a8e9d12c1 0x2d2a4b0c557178e) (w 0x13e4083810107c2 0x17c441c8ab9180e 0x20fc4b086910dee 0xbac0f98d67101a)) (q (w 0x261c2ab8b511726 0x137429a870d114a 0x17b405d80150252 0x1ff2080ccaf186a) (w 0x432083c07f00ea 0x13fc2f987850042 0x1f9c52589ed13ea 0x179c20584370fd2))) (q (q (w 0x36e41b8410d89ba 0x37ca175c31b194e 0x14d61b8828d05f2 0x136480984050a89) (w 0x14d46dc82350bca 0x18bc17581f3040a 0x47c25d810d139a 0x24343628129031a)) (q (w 0x26f42f687411326 0x224c64288d485d7 0x2ac40ee81d90e9a 0x26f417588b50aae) (w 0x32bc080890d1326 0x2ec00a84dd186a 0xbae24286708203 0x1b1408f8fe913c9)))) (q (q (q (w 0xa9c17544d98176 0x3b0c65386030bfe 0xbae10686350d8a 0x254c10f840b142d) (w 0x1d441e900504e6 0x48c60388190ffe 0x10ec2b082eb01fa 0x254444f8635041a)) (q (w 0x14d636284dd1292 0x301a2a2c6c51bf9 0x165452589f51dba 0x294c410881f0b22) (w 0x17ce2b084dd0ba2 0x764466874d1959 0x1bdc2af470d83ba 0x292c4fe8c070e2a))) (q (q (w 0x17cc4108407081a 0x26cc25d870d0ba2 0x262445685610a8a 0xc84175835b0d5e) (w 0xbae36284dd0636 0x292c410870d166d 0x22b44d98561180e 0x3cca2a2c4dd1312)) (q (w 0x3f466f85450c6a 0x136429a812905d6 0xbae00a80bb0202 0x17cc20582031e65) (w 0x337c4d9870d0976 0xbac1068989115a 0x5409484d90a6a 0x1da2175c1010176))))) (q (q (q (q (w 0x41c31a8bd90d56 0x40417589c50876 0x100c22a41018176 0x2ad402f824c85d7) (w 0x36041398321057e 0x1b54357808b0c72 0xbaa201c6c51506 0xbae6e1845b093a)) (q (w 0xbac21dcf470861 0x1da4201820b1b86 0x2a0c04586ab0daa 0x145427981010c72) (w 0x40605d86c5002a 0x1e1421b85910ccd 0x3f9c20589d913b6 0x38d4080420b89ba))) (q (q (w 0x195c2a940bb8176 0x12e0258e2e8203 0x180c2ff80391e4d 0x1054116881285d7) (w 0x27d441e87788807 0x19dc115860c89b3 0x119e32e84668a6b 0x179c61e8f531d31)) (q (w 0x24c426e893b1302 0x314a2a2cb531272 0x195c2a2855f8c5e 0x151649c8941126e) (w 0x18bc49d84bb0415 0x19cc76845f39282 0xb5415f824d1bca 0x24ea333c27304ee)))) (q (q (q (w 0x199c10f823b19a2 0x2d641a2466784e6 0x199a386c063010a 0x20f44a08dd503e6) (w 0x20145c485f310aa 0x13745a387ff13ea 0x1c3400a81291256 0x35822f9c0bb0aaa)) (q (w 0x201441b85f30bca 0x13742a28555168e 0x2ec5a989391262 0x403c001821c8a8b) (w 0x1a7c1398275052e 0x15dc00945f38d46 0x15144a146678ace 0x18d478345458176))) (q (q (w 0x25042a2870d8d82 0x317c27c45458176 0x17c4bb82748ed3 0x114424e84310006) (w 0x179c3b483d508aa 0x18e426e85151276 0x2f6a3bcc9391282 0x13e43b48ab90d22)) (q (w 0x359a4b0c6571027 0x1a1c139885103e6 0x115422884b10de2 0x3794339896107aa) (w 0x137449c86570ef2 0x1b044a086390aaa 0x24dc3698a830d46 0x250c4a0808b1e32)))))) (q (q (q (q (q (w 0x24022a2c5450176 0x1de645e86f18746 0x2ec4a08e090a89 0x1fa42ab8fce92ef) (w 0x260425d8b7d021a 0x2d4c3a281171276 0x24ac09484dd1262 0x25042a286bf002a)) (q (w 0x2ec49c8977126e 0x5431c8806802b 0x5605d85451282 0x250400a8635100d) (w 0x204a00ac0bb0a8a 0x1d0a05dc66107c2 0x15dc424410d8d02 0x168c2d688e68a8b))) (q (q (w 0x201e2df8d1c8cc3 0x1da2409c5390b09 0x165c3bc484987b6 0x107c00747798b1e) (w 0x15942ba8fb892ef 0x203452583069303 0xf6c26e878508ee 0x40c7cb43078bce)) (q (w 0x13fc2f78493081a 0x297441a88550a3a 0x2194435886d13ea 0x30740b883070402) (w 0x195c5f2855d07b6 0x103420c447789ba 0x21443c2851d0926 0x20e44f689f51572)))) (q (q (q (w 0x17bc081810b1062 0x157423b86911d32 0x195c26e83db17ca 0x115424e84308833) (w 0x51c3fb447788a2 0x22b475481651cae 0x2c1a4f2c0fd0212 0x1e8c3a14a178f46)) (q (w 0xfcc3004a8383aa 0x752558c637041e 0x13244734a17942e 0x2c1e11c900e956b) (w 0x2cde34f86ab0c05 0x278419784950095 0x3ffa025c4dd0a3a 0x18e44c54b4b906a))) (q (q (w 0x3f43b74b598c5e 0x2df63f48b7c9727 0xf3a5eccd251ee5 0x102c7fb4bdb986e) (w 0x2f9626e83db0976 0xcba60ec2bf0499 0x2e241054c35843e 0x82e3ff880513ea)) (q (w 0x30de3a6874f1375 0x3a6262fc2d50d19 0x18d463f4cad8cae 0x26441738d5298ff) (w 0x76c25884bb1122 0x3aec71288751166 0x53448a88d30b2e 0x32be099855509ba))))) (q (q (q (q (w 0x22ca68ec3db12c1 0x24241ad836711fa 0x32bc4eb48fd93ae 0xb9c3158276995f) (w 0x106444889cb1386 0xd9c0ee8037189e 0x22cc0b581091772 0x234c4008ea900fe)) (q (w 0x5425d88750b2e 0x1066099855512f6 0x2cbc25886731439 0x10144e5863113d2) (w 0x216c28e85e50bce 0x195c5e3886513ea 0x1f544fa804a8bcb 0x40c176887110ca))) (q (q (w 0x1f34406804a90b7 0x216c38c83091ace 0x40c32b82ed0aaa 0x1c6418485f08097) (w 0x12c26c88651062 0x155405d86570206 0x275453b404b89ba 0x27ec41b85f103fe)) (q (w 0x309c5b888050b2a 0x1bdc37c804b09fa 0x2ec1ea85e50d22 0x25ec26e865712c2) (w 0x264400a82ed0aaa 0xfcc7a18b008097 0x12c4e186371562 0x22c09989d7002e)))) (q (q (q (w 0x12a447344d99322 0x18dc0508531089e 0x270c07183d519fa 0x12c17380e109f2) (w 0x203408588911496 0x76c25884b9096a 0x21d44f08c271166 0x234c2cb8ebd1c4a)) (q (w 0x264404584d91002 0x15544bd84dd0832 0x4cc657895913ae 0x9e226cc015186e) (w 0x5a2159c32f0566 0xe74548897d00fe 0x136436f8f4905fe 0x3e3477e82b88a63))) (q (q (w 0x17964bd84dd0976 0x13744b083e30095 0x15c1e6404b8aaa 0x195413986011562) (w 0x18dc188871903e6 0x22cc16f859e90b7 0x216c1ad8367076e 0x22c02589c30b3f)) (q (w 0x3b407485e51322 0x7540e8851d02da 0x16443ba89f510de 0x20243ff8ab90b1e) (w 0x59407e84fd184e 0x155448484dd0746 0x234a025c01505da 0x14c44ac804b1c92))))))) (q (q (q (q (q (q (w 0x136461b89d70aaa 0x3f447e876e81d3 0x14c64eb855502ca 0x145c0318f2f0879) (w 0x171c0b485950b22 0x2f622f2c97b0976 0xf8c37b875f0ece 0x13744b080bb178e)) (q (w 0x3b42cf40bb8aaa 0x3f448481d503a2 0x171c1f588b08b3f 0x167c2c788070a32) (w 0x22c05d89c30c6e 0x4e409f85e51322 0x21bc298895905da 0x1dd44fa8b891042))) (q (q (w 0x1ffc4028a4b1572 0x59407e84fd1012 0x15544bd84dd0746 0x30dc26c80e913ae) (w 0xbfc4be40bb802a 0xe747a48a911b32 0x2afc4ac88b30dbe 0x2ec4698597027a)) (q (w 0x30dc00a84dd01d2 0x2f3c4ec40bb89b2 0x2c6480340e98976 0x16542c885171e5e) (w 0x1d3405d44d989ba 0x28ac38485ee8177 0x27b42f383db060e 0xc1e26e8785101a)))) (q (q (q (w 0x22ca1d3c3a715c1 0x16b4341459fa016 0xbf47d3873b1822 0xe747e683891676) (w 0x402c1c98ced0dbe 0x1c9a2f2c9090606 0x1cfc1a687098db6 0x16c417189691a0e)) (q (w 0x1c9e7eb8a890746 0xb8c1d78b3b0e79 0x2146518890875f 0xccc10f826f00c6) (w 0x3e341d783bf0716 0x272c2c7859b0db6 0x285462782f1184e 0x7cc39388d3027a))) (q (q (w 0x1dd44fa8b890622 0x20243ff88050faa 0xd6c0848ceb0ac2 0x3fb47eb88b319da) (w 0x13742f2895905da 0x275c484897b0606 0x14c2178c0150176 0x2afc2cf4531829a)) (q (w 0x137429888d30b2e 0x29342e345319212 0x4fc26c859f89fa 0x59402580fd0272) (w 0x15544bd801509ba 0x21d2025c4190976 0x12c4698597027a 0x26ec25d853112b2))))) (q (q (q (q (w 0x5405d89d705e2 0x356c393815c8097 0x3d347f68fd719da 0x26ec5568bd50bca) (w 0x2424181851509e6 0x2ee2178c9910116 0x224445984c103ba 0x400c4b482e706da)) (q (w 0xefa20cc9091512 0xb9c0708c29059a 0x12c426088911fae 0x4f475e88751166) (w 0x256420c88d30b2e 0x22c17885550a62 0x5426e804b1322 0x12e4eb89090176))) (q (q (w 0x1c04760870914a1 0x178423e8f0f11ce 0xe8c2d8873f0bba 0x10662d188e685e3) (w 0x1d8226cc6d9160d 0x1bca298c6350d82 0x51c19f45e58c5e 0x51c0a887f88e13)) (q (w 0x996132833e8e4f 0x2d6410183db1959 0x3a645e88c3c8ec3 0x136464e85f290b7) (w 0x45c35186d90472 0x1baa26cc5310c5e 0x1da243ac6350d82 0x195c084856118b6)))) (q (q (q (w 0x262c457835b07b6 0x23fc52090190726 0x1a9c1324393936a 0x1b6462986ed02d2) (w 0x22c6183813304cb 0x23f647b900b1155 0x23f4140c1090501 0x22c62f383db1162)) (q (w 0x1584613858f1f4d 0x3aa40b588a501fa 0x994099872700fe 0x290437689870d42) (w 0x13641c947278db2 0x145439384331162 0x1d821c9c30309ba 0x22bc084856118b6))) (q (q (w 0x195c7eb8fed06b6 0x13744da88ff18a6 0x1d866148fd68e4f 0x1d8445581091c19) (w 0x157c47b8db90cae 0x1c9c08b86a307b6 0x2d64379455f87b6 0x18c180455f8abe)) (q (w 0xc060b2816901fa 0x4cc32b83db10b5 0x179c26e840b060e 0x4cc4f043078abe) (w 0x3a8c0b289f50b1e 0x17bc2a480fd1062 0x179c26e87691d32 0x1fe40088fec8e4f)))))) (q (q (q (q (q (w 0x5ac72b88a500fe 0x29da3b4c0fd0212 0xc4429a859d03fe 0x4f43ba883d184e) (w 0x20243ff86f70df2 0x33ac2b08c59118a 0x1a84452835b14a2 0x1b4c4308fed1fae)) (q (w 0xf8417685e709ba 0x1da42f68b510e4e 0x5402580bb1482 0x2904521898711d6) (w 0x541c9855f060e 0xc1e200804b0176 0xc1c1c9c5551a39 0xd9c3b9455f89ba))) (q (q (w 0x1da62aa8b2b0e4f 0x2d443b48fdb1149 0x17b426e8a4111d6 0x2e5c1188e768ed3) (w 0x1a9c3508c8f1f4e 0x118473b89008ee7 0x216e17182df13ce 0x54183855f0ed1)) (q (w 0x403a183c04b0176 0x402c456455f8daa 0x27644068a4b19d6 0x136446689bf0b2e) (w 0x14c452087a51312 0x1da618184dd0a2a 0x318a3d2ca411311 0x99445682030266)))) (q (q (q (w 0x1e944f2901918a6 0x99629889b311f6 0x1bca458cc531365 0x1e963d288fd8c6a) (w 0x4242b08cb31199 0x3fb435088ad14a2 0x26cc47d86d310c2 0x99431a820312a2)) (q (w 0x22c43608e9e84cb 0x2ec00a87a504ca 0x216a132c3070096 0x1da417182df1676) (w 0x1da6181851509b2 0x163c2cb8ceb1af9 0x155426e80e90416 0x2a22105c4bb11f6))) (q (q (w 0x2014466885518be 0x1d844568b2b1d7a 0x1a8c6f28db90ce6 0x82c10189bf0dd6) (w 0x12ec369876912a2 0x100400a84dd11f6 0x99418384330aaa 0x2ec47e80bb0096)) (q (w 0x12c05d87a50096 0xbb47824203860e 0x22d47f9835b0212 0x3cac7f687411fae) (w 0x2904486830309ba 0x22d40848be48417 0x145426c89cd2016 0x29044c9890d0606))))) (q (q (q (q (w 0x13ea132c20b137a 0xebc449858f03ba 0xc440f9827705ce 0x155c084890d06b6) (w 0x45c2f982351fae 0x346c4e680630c5e 0x256c17684bb17ca 0x14542f683db04ca)) (q (w 0x29044c986d30606 0x2e2440487750212 0x3f6c45a8b2b100a 0x137410589bd121a) (w 0x80c3698875138a 0x12e02580bb002a 0x12c05dc7071475 0x82e4b389e08407))) (q (q (w 0x99655786990621 0xc1e2b2857511cd 0x17842b284a111cd 0x26ec4c88c570bba) (w 0x13ee4848fdc875f 0x99627f8aa504c9 0x239a2f9c4b1086d 0x315c2ee8df70aca)) (q (w 0x10545ca47619322 0x10b43124415845a 0x26ec62b89908ed3 0x22cc2bc8fc48f4b) (w 0x239a47ec0fd0212 0x152a2d2cdf70b4a 0x19ec57c454b9742 0x1d863b089ba92c3)))) (q (q (q (w 0x16924b3c35b0359 0x26ec4c887610f4a 0x12e27d804a8b4b 0x262a27dc58f1f01) (w 0x2de42e747619482 0x20f414849d58d0e 0x27a659e851a93cb 0x2a6220ac13f0829)) (q (w 0xf6c5544a438582 0x339427e4a4d83f6 0x1f1c4fa8ab90a36 0x2caa548c4dd0f7e) (w 0x10345ca4a999572 0x12742ef4aa5844a 0x18b437445df894a 0x12f45554ab18daa))) (q (q (w 0x20c43d889e495c3 0x179c0fd85f11076 0x2c0647489e693cb 0x19f439d4b078e7a) (w 0x22bc44c8ce713ce 0x226637d837f0702 0x99258cc06d16b9 0xd1a132c3db03f6)) (q (w 0x12ac690434793f6 0x19ba59ec6fb0e76 0x2a9c5954b799912 0x1a645574aa78212) (w 0x1a2a526ca4d0d33 0xf6c5264bb98ce6 0xf147974bcf83f6 0x1dd441b887297a3)))))))) (q (q (q (q (q (q (q (w 0xce25ecc809100a 0x19544394be58596 0x2034391877513da 0x309c28d8549102a) (w 0x1dd4189487389ba 0x21cc4f0835b102a 0xa744f3487383f6 0xe045688a610776)) (q (w 0x30de16586829823 0xc3a61ec29f0431 0x163c1054a919522 0x19ec59e8af90716) (w 0x15b42c088e71396 0x7ec1768aa71166 0xa32105ce3509ba 0x14e44734c5b817e))) (q (q (w 0x339c5308a290912 0x34847a88b3d0cfa 0x1b1c48488e913ce 0x4fc11289e898bf) (w 0x353c09e820a98c7 0x279c1d1829d11a6 0xe0456883bb0db6 0x13741768aa71166)) (q (w 0x7ec71a89cb1212 0x2a9e7f889588417 0x38d402589270416 0x2b46121897c8417) (w 0x12c1058bff1281 0x82e2f68e351212 0x2264459857919e1 0x2a4407e81090db6)))) (q (q (q (w 0x22664e582ed027a 0x4cc3d88d3d02d1 0x42427e88731012 0x272439188b30a92) (w 0xeec1e08cc3053a 0x224416e81fb09ba 0x21ca4e4c90919a6 0x22cc66681090266)) (q (w 0x13ec4e4838119ce 0x1694469889912b2 0x7ec4dd85ed1212 0x13ec47e8bce89f7) (w 0x82c4dd8bff1282 0x249c48484dd0bda 0x317a105ce350096 0x272c10589c30db6))) (q (q (w 0x2047aa420b9c6a 0x1c1c51d820a89f7 0xfcc10b86028417 0x226602d862090e7) (w 0x23f655d896904e9 0x2aea4e4c67d1ea1 0x82a548c8eb0116 0xa42105ce35139e)) (q (w 0x7ec3e887ad1086 0x2f3e65b82869577 0xebc39f4bff9576 0x4f44f4858f0b2e) (w 0x270c58083ba875f 0x12c493890917fe 0xb143414bff939e 0xee459e8e2d18bf))))) (q (q (q (q (w 0x2ffc4ac839d0dbe 0x218c7e04bff8c12 0x12c5ff8a7b1282 0x38d41058909139e) (w 0x32263838a3b17ff 0x234c3e38a990b49 0x89c17683af061a 0x25621d7c10909ba)) (q (w 0x249c4f383af10ba 0xdfc1ad820b0096 0xe044598909139e 0x38d4644837b1282) (w 0x25465840bb8176 0x12c49340958332 0x974571830c875f 0x34c411382ed00da))) (q (q (w 0x21741df895905aa 0x137413289c31602 0xebc4a081091212 0xdbc1c0837b1166) (w 0x2ec1058bff06b6 0x1c1c51d8e35139e 0xdfc4f389c88177 0x3c3fc420b99ce)) (q (w 0x2c6a132c0130012 0x29c47343af87d6 0x29e0d481ad02f2 0x1c922d2cabb050d) (w 0x2e6a42ec6fd0ada 0x203402349c98d06 0x1bfc18b40478f52 0x19942c0871c862f)))) (q (q (q (w 0x25ce23f89729533 0xdd439083170e45 0xdd659e89c8862f 0x346a4b9c9730e39) (w 0x19d47b849c9967e 0x5347da85d895c7 0x10642ee4b1b8756 0x2ffe0fa830a8833)) (q (w 0x32260d4814b1ca5 0x3e607c854309e1 0x2a922a1c07112f9 0xb443b44aa5827e) (w 0x188a05fc0c3017e 0x1b5c52d40c38d7e 0x6f637081bc85a3 0x3a02311c2f71d59))) (q (q (w 0x16fc60147698d82 0x29463a78a5094b7 0x2a62439c6cf10e5 0xf2457d4a998d8e) (w 0xf961e283e495f7 0x3cb2601c6c3182d 0x10040374c178dbe 0x4de272813680df)) (q (w 0xc5a656c3271fe1 0x158468f43178d8e 0x2ae00380aa995f 0x1b9a1e2c3c519f9) (w 0xf1c3ed46e78b56 0x32ce1e38f8c8fb7 0x30265bc74f1f59 0x1d2460840c18016)))))) (q (q (q (q (q (w 0x119e32284669823 0x100a178c74f05e1 0x191c5714403827e 0x2fe16480be8c8b) (w 0x2ca148c1fb0521 0x17e437940b383ae 0x1c743568509090a 0x1afc60486a90ae2)) (q (w 0xf6c57e45f98ea2 0x2b8e1b38ba88ea3 0x13fa060c4650181 0x1ac7714afd87b6) (w 0x1eb4148406b896e 0x2de438f4291907a 0x1aa435a834296f3 0x202461f87fe9753))) (q (q (w 0x33366d3860e987f 0x10f221ac43504b9 0x2982035c43700d6 0xeb40ea4a619a8e) (w 0x6060c0835899a7 0x19e24b0c6db12c1 0x5e40e846799ede 0x5ac3db844c99cb)) (q (w 0x106612b84188f6f 0xc1c67ec5ad1be9 0x1d1c4c887a50832 0x272412f43079376) (w 0x16fc1d6810c8833 0x188c5c38cce821b 0x37921d6c90905ee 0x1e962f586270cf6)))) (q (q (q (w 0x227a4e4c2271981 0x333e4958cc18212 0x341e45281091261 0x300268fc1091159) (w 0x10941e74c019712 0x30b65508c2c9a43 0x2cf269ed0110b9d 0x82c5144d47873a)) (q (w 0x354e01b850a9a9f 0x1b2437d896f1411 0x7bc0f6833e92df 0x35f611f828c9ac3) (w 0x4ae04d812b0359 0x228205ec0bd03a9 0x19226c0c5650aea 0xf026ccc5eb0c52))) (q (q (w 0x239a521c3bb1486 0xa326d3c5690af6 0x2b1c47342c18582 0x2e326dcc6b30dfa) (w 0x1ee26e1c5eb041e 0x1fd26efc35d06c6 0x146c54b84e31036 0x46608c8ba49037)) (q (w 0xf3254bcb3d1b4d 0xfd4236800f0026 0xf2428c4ba587f6 0x7d40f043c7878e) (w 0xc9c09482ed03f6 0x37961c58a0683c3 0x17026f9c4cd1141 0x146a706c45b08be))))) (q (q (q (q (w 0x1e240874e2189c6 0x3d5a3acc4010eb2 0x2d406e478989ca 0x2de05b80da9c5b) (w 0xc4a6a8c13f1aa1 0x215a442c885116e 0x4143b248579986 0xffc4b840ff81fe)) (q (w 0x3fe07f8dde916f 0x7426efc2ed127d 0x1b7c6a34e2f900e 0x1ab43578a189a8f) (w 0x300e60186f29433 0x1b242b484e90a11 0x369c3328a089c93 0xc72734c5bf100e))) (q (q (w 0x1a5c6664e77840a 0x1882666cb95065e 0xf5443d4c35986a 0x3a661138cd09d03) (w 0x15c43648ea5116d 0x11a403880b6916f 0x3a7e2b88256816f 0x22da754c2d51f45)) (q (w 0x1b244b988f90d66 0x11b41e848b78ae2 0x3ade07e8cf09d5b 0x1632337ce830cdd) (w 0x90c51c458d9e8a 0x36ce6d988dc9473 0x3df2741cde51679 0x2892760c3c70f12)))) (q (q (q (w 0x1132512c6750822 0x1243ed497792ee 0x1902024c5190a36 0x180630286010bd6) (w 0x206a76ec0790ff1 0x18dc22a481b880e 0x20ba77ec3ef0116 0x340f581ed1d1e)) (q (w 0x2eb2747c011000e 0x4e476d4bad88ca 0x10dc00e83e69db7 0x145c61a43e7887e) (w 0x1adc1d74c35880a 0x192631b8648875f 0x37741f78d2108a1 0x36640f58dc30116))) (q (q (w 0x3c1d78ac69a43 0x3924228849d0862 0xfbc364808b1dfa 0x2b1e00483d0875f) (w 0x2dfa6ccc1250545 0xca43084b7f89d2 0x147a194c83d17ea 0x39c3ac46119036)) (q (w 0x3c2c07f893e81cf 0x244034802681ff 0x9e10083df020a 0x160a3acc3db1065) (w 0x55452c45838a7e 0x20ce25d8d589037 0xe446acc6a71585 0x2d0c34d8aae9b87))))))) (q (q (q (q (q (q (w 0x3c02557c1fb07b6 0x1a942924e498102 0x3c161ed82809e03 0x1732783caef09f9) (w 0x8844d64f198b32 0x1dd40f0830a935b 0x1422793c2ed0faa 0x1a226ccc50b1b32)) (q (w 0x1abc6464f2b8cae 0x39bc6754f2d8d52 0x16c47444e6f8212 0x7e41ee8aa89e5f) (w 0x320e1638c829e87 0x3d1622f846509a5 0x10ba71fc5651c7d 0xdfc3914f4798e2))) (q (q (w 0x38fe2d08e3e9e93 0x3d464d780bb14e9 0x23ba7a9c5a31f4d 0x35fa7aac8f30176) (w 0x1fa44f68f5787b6 0x18940f68d7c9edf 0x169c6fa4d7d8bd6 0x1b963728f089ee3)) (q (w 0x3c266ca80bb1141 0x3dce098808d02d5 0x1b8429286b70c49 0x128436e86849ef3) (w 0x24342c5a70bc2 0x381c0a981491ee6 0x15942bc85750eaa 0x327c0f98e5e8af3)))) (q (q (q (w 0xd6c65f8e7b1332 0x11fc23d806d05da 0x2224499894b03ca 0x32b44c188a11232) (w 0x17742d082570bc6 0x16a42ee4c9f8eaa 0x381e3aa8579195b 0x1492656c7551959)) (q (w 0x11b41e783d10dba 0x174c71e800f0026 0x15962b28575098e 0x15e22bac7551d9d) (w 0x15d465684f30aca 0x169c1cf8e068acb 0x15943aa85711b02 0x11b41e68f64873f))) (q (q (w 0x38f4450800f0026 0x23e42694575899a 0x95c2d08575193e 0x15941cf85e30bba) (w 0x36cc431439f8eaa 0xc0c3658fc306f6 0x3f721cfc755073e 0x339a2b2c39f0506)) (q (w 0x1d5477b81e51212 0x7942368fdc83cb 0x7961cf8e3f0aca 0x7921cfc69f1e01) (w 0xeea0f2c7550d0a 0x1b7479c4565953e 0x4c23683d11b26 0x38fc62b8009001e))))) (q (q (q (q (w 0x7963aa81e51ee2 0x2dfa236c6a91a4d 0x2fac4ec45758ad6 0x16222bcc4dd1eae) (w 0x1b44285850f0a76 0x21fc04389308a77 0x21dc0a2882e8ba7 0x3b72342c0870102)) (q (w 0x1a144628887028a 0x1a160b581651cae 0x3ea354c36517fd 0x56627782ff02b2) (w 0x21de35786bb0a49 0x22861e783d10a49 0x180a5bfc36712bd 0x1a9c63a4beb8c4e))) (q (q (w 0x1b643a686ed0d42 0xd2c63a4bff9e62 0xeec14c828d1676 0xd2e1ce890b077e) (w 0x1c5462bc6f708cd 0x315a64fc55b06c2 0x29bc7684c578df2 0x11842558c3694df)) (q (w 0xe4419c86b51202 0x320c1244cad873a 0x32644cc874d0a62 0x5440998bff1336) (w 0x5544ca8597043e 0x14c66e1814d118e 0x29045cb880b0491 0x2ffc36c874d1586)))) (q (q (q (w 0x260c6e1833502a2 0x98c63345318a62 0x265c3ab8c53077e 0x1b6419b83350a62) (w 0x323a19acdc317fe 0x1d3419a8a7d0d4e 0xcde3228686866b 0x1362298cc290775)) (q (w 0x2bf226cc62f06aa 0x18825cbcaaf0d2e 0x3ee2633c1ed03e2 0x3d52641c5b90b66) (w 0x1e0a2fcc5f905a2 0x105c57d87e1068e 0x17fc1f58670882f 0x102c25d87c08f07))) (q (q (w 0x7ac0f78cd48fc3 0xffe75f83fe9933 0xbb4081810b1a5d 0x12a42578f289a4f) (w 0x3dea257c1d50dba 0x16ec2574d2f8206 0x176c0ce8130895f 0x12a4063842f15ae)) (q (w 0x16ac0ea81d10a4e 0xa0c00680070022 0x176e3a683ba8b57 0x3f42ed835b0edd) (w 0x16ec0634ad782ca 0xa0c00681cd03a2 0x24342aa8ad6818f 0x23dc48486d71c4e)))))) (q (q (q (q (q (w 0xc0c304838b0b56 0x3400888171172 0xa0e27980071596 0x1c1dd874d12f9) (w 0x1fda2d5c011001a 0x1bbc401863507b6 0x14a448686a50aaa 0x12f448486d71c4e)) (q (w 0x10142178be311ee 0x66c2d581cb0a4e 0x2ab43fc8609033a 0x442798131001a) (w 0x6760b48063000e 0x205c0ce83a3018d 0x344178acb1172 0x59418180070022))) (q (q (w 0x31e0038acb11b2 0x3340cec2e71d1d 0x23641168d27018e 0x23941418287163a) (w 0x195c7b78440818f 0x9c43fb84bf07b6 0x7ac00680070022 0x101454541cb83da)) (q (w 0x18c136843f0dde 0x12fc48486d702d2 0x340038aad0ff2 0x72c48642718022) (w 0x18c48486d71c4e 0x7b40f5827104de 0x340038aad0ff2 0x67441741cb8022)))) (q (q (q (w 0x3400380110396 0x72e5de8908833b 0x6743f98abb11f6 0x205c06387d11712) (w 0x1c565800d0022 0x16ec222842e818f 0x2b7c46d81690a56 0x18244be84e70dae)) (q (w 0x1fec0068011000e 0x4440b8acb018e 0x31e45c800d000e 0x2cda0cece1f1211) (w 0x1b0431986ef0f06 0x2aec20588fb11d6 0x7ac13e832f172a 0x137405d82ed03e2))) (q (q (w 0xe2c61f4271844e 0x1d7c7ce84fd15ae 0x23940b280fd1e86 0x105405d890d1206) (w 0x4e411384dd05da 0x23bc3f982710266 0x1c3fc840b033a 0x9f60638011001a)) (q (w 0x18cc141c2af0fed 0x443f98f3104fa 0x2ec486800d000e 0x9f6063819d11de) (w 0x16ae21986391521 0x1d341a2887511f5 0x18c2aa84bb0da6 0x7b462988fd11ee))))) (q (q (q (q (w 0x1fe405d890d0512 0x4400680070b56 0x12ec2f088f68513 0x15e42a9858f0962) (w 0x1fdc2f3865707b6 0x102c14486350406 0x1c00885ab0ff2 0x2ec4868903001a)) (q (w 0x23bc063827d0513 0x1fca063c909033a 0x34003801104e2 0x1492138c13d0512) (w 0x208420285c70b1e 0xf6c3ac84bb0aa6 0x1a943fb85e70cae 0x15543a68a7910ea))) (q (q (w 0x1fe436b8e27121a 0x4400680070b56 0x214651882e84fb 0x34003801100c6) (w 0x1a40328afa8513 0x2bf42818ca30aba 0x5ac17380fd105e 0x1fbc55c828904de)) (q (w 0x195c1ed8f571072 0x23dc3ab88750fee 0x7ac2d587f904fa 0x389c486890303da) (w 0x31c13888170dae 0x1960068011000e 0x1fcc56186c10505 0x1b5c713890d00ca)))) (q (q (q (w 0x1c0088271102e 0x1fea032c0c7001a 0x4403280699c3e 0x2be2032c00d000e) (w 0x1944be40c78e92 0x19600680070022 0x3ef2138c56f1649 0x1b2c6d9406580ca)) (q (w 0x242213ec8dd06f6 0x19603288dd1ca2 0x1b143fb82af1059 0x2b0c3f9846b121a) (w 0x24242d5874d1c6a 0x1c00888eb1f7a 0x16642e34283801a 0x2a2441388c30513))) (q (q (w 0x29bc7d582d5108a 0x3400380110cea 0xa0c03284090966 0x23bc2aa8fbd044e) (w 0xd163a686d31812 0xe1e6cf8abd070d 0x23cc1a280bb1219 0xe1c47d86c114f2)) (q (w 0x23bc7de828300ca 0xe1e3a686d31812 0x10dc3f3883d1c85 0x21d43fb85e707b6) (w 0x3024477838711b2 0x1c00886d30e9a 0xa0c20484b3001a 0x1c008897d00ca))))))))) (q (q (q (q (q (q (q (q (w 0xd144844283801a 0xd16141827d121a 0x1d34791801511e5 0x23644be88dd1206) (w 0x237466a88ef068a 0x1c0f780110506 0x23ca0f7c1eb001a 0x195c2c785a90af2)) (q (w 0x1b0c3fb88ef0b5e 0x444308e130d42 0x1244304800d000e 0x1d5c2fc890d00ca) (w 0x2372032c1ef11ee 0x1fdc32b89e51ca2 0x23ac2d5846b0fe6 0x1d5c4868fbd00ca))) (q (q (w 0x3400380110bf2 0x1c4be81ef11ee 0x3b3a032c00d0022 0x7ac5ef41ef8e9e) (w 0x19440e41f183e2 0x12ec2aa8f768507 0xe1e6e285c6868b 0x3400380110505)) (q (w 0x95413788d88507 0x1a3c22082d500c6 0x375432b87e910a2 0x12ec0f681eb0eb2) (w 0x6760ce88ef07b6 0x1fdc0ce8e351219 0x25f400680070022 0x67600680070022)))) (q (q (q (w 0x9561eb865d13c5 0x34003801112f9 0x6760e5819c8af3 0x23fc0e5c62d1e61) (w 0x15346e0459980ca 0x16ee3488c7a8b57 0xa463df82910f89 0x67447585990af1)) (q (w 0x124c25b89b8833b 0x10f422082ad05b6 0x5ac0318ba304be 0x23944cf8b9701fa) (w 0x20ec3d881fb1206 0x21b44f688510fde 0x21ec41c8ab9106e 0x1b1441683db0cae))) (q (q (w 0x1b5460488ef0dda 0x1fe43ab806511fe 0x23dc2fc890d0b32 0x1c00887f7033a) (w 0x18bc47f42ad801a 0xab446c806518a6 0x142a156c19d11ee 0x1da4141443d8ae6)) (q (w 0x67447b8757055a 0x34008800712fa 0x6762ef842c801b 0x195424689670e25) (w 0x12de36b8524855b 0x1c522bcc5bd0a5d 0x157412a45998a9e 0xeec54f83c084ab))))) (q (q (q (q (w 0x177e3a68b668abb 0x1fca25bc5a9096d 0x18b4520881d055e 0x5541a2881904ca) (w 0x20b43fd87f70b1e 0x1b04450852b0de6 0x29e47918c090ffa 0x1d3425b88291c6a)) (q (w 0x11a423183d1079e 0x25f436e800d08ba 0x3e9c35a833c8bf3 0xeea365c6d3073a) (w 0x1cfc1df871397de 0x5745dd8afc8f07 0x18fc41c834b1572 0x384c006824f10f6))) (q (q (w 0x21843508a5118a6 0x1fe61ed84330da6 0x257c40c835b1529 0x18cc40e87f7055e) (w 0x200e62987570c5a 0x205e31986c115fd 0x118c234880311cd 0x3c22401c00d08ba)) (q (w 0xf3440187fd12e2 0x117423185f907a2 0x2012401c00d08d2 0x16ee27e8b6d0b76) (w 0x20bc26082dd0d1d 0x16ec07e816b010e 0x195c0fd8d6710a2 0x1ff440b85550fee)))) (q (q (q (w 0xf4c3fd8f0909ba 0x20a42fc8d95079a 0x11a422e84631006 0x9944be8e1f001a) (w 0x3422e846308d2 0xd940ff8fe09007 0x1d3c3b94817979a 0x239c31c8f74905f)) (q (w 0xf3c1e688030fe6 0x1174231846904ca 0x46c2884803801a 0x46e36885490ab6) (w 0x1f8c00a8c430ff5 0xf441e68c429173 0x11a456188e691b7 0x2396006845d08c6))) (q (q (w 0x20b447286c512f9 0xc0c45c48039006 0x17e46ca83cd07a2 0x34234845d08c6) (w 0x236e00688da9173 0x3a42cb8a491185 0x365440184dd0aaa 0x11a422e84630bf2)) (q (w 0x218441448e5801a 0x1fec40e88e511d7 0x17e446d8f090ffa 0x34231845d08d2) (w 0x1ddc69948e58d8a 0x86a47dc6550cae 0x19cc58a8b871bc6 0x12ec5b68a1d01fa)))))) (q (q (q (q (q (w 0x23f617b86c50aaa 0x23ec47e8cdf1051 0xbdc35e86f511ca 0xf441e683d30db2) (w 0x1fec26e88b90d8a 0x3c243fe88031b2a 0x117423485f911b6 0x3ff2472c00d08c6)) (q (w 0x23f62a485611f16 0x189c3fb84dd0c9e 0xf3c1e986d5025a 0x1ff447d88b911ca) (w 0x236c3fd83cd1e12 0x117423185f91b2a 0x193e401800d08d2 0x20e455c88fd09f1))) (q (q (w 0xf6c32786910bde 0x23ec09686270fee 0xf3c1e683d30daa 0x200c6ca84dd1172) (w 0x11a42fc8f090ffa 0x1fec006846308ba 0x23aa2f7c8e511b6 0x3c243fe86c50aaa)) (q (w 0x11742fc88db0ff6 0x193e006846908c6 0x4e45e887ed00d5 0x1cfa035c4dd027e) (w 0x30c41c586730e9a 0x16542c8806b1392 0xf0c3f180e90b1e 0x2064205822709ba)))) (q (q (q (w 0x207445c87f311ca 0x365446d87fb0bde 0x118c22e88030bf2 0x23ac327800d08d2) (w 0x11a422e84630d8a 0x384c69945ef801a 0x1ff42f7882d055e 0x11a42fc8d950176)) (q (w 0x20a4006845d08c6 0x34234846308ba 0x4c41368b408c9f 0x80c379816502d2) (w 0x4f4461864f0fe6 0x365427985ef0fc6 0x117423181330bf2 0x3082136c00d08d2))) (q (q (w 0x19c4302464f801a 0x193c7fe47ed8432 0x20a413688191e2a 0x2ec3fe85ef105a) (w 0x117423185f91b2a 0x9b6099800d08d2 0x9241d58ba90bb1 0x1ac13d88190d06)) (q (w 0x2bfc31a87f30fda 0xf0c3f183d30d82 0x182409985ef079a 0x16442ca858f0816) (w 0x155407485971186 0x137440180bb0ffa 0x117423185f91b2a 0x1ae136800d08d2))))) (q (q (q (q (w 0x1fdc1ed85e70201 0x102c13684bb00d6 0x365405d87fd1006 0x11a422e84630bf2) (w 0x1d645be406b801a 0xc245b941018976 0x27b44fe8afd0bea 0x2bf2136c3db1496)) (q (w 0x21ec41c8bbb1572 0xb5454443c387b6 0x4f433988c30d12 0x136431788190c36) (w 0x21441e187f30406 0xf3c3f183d304da 0x13742f7882d0866 0x23ec36a81331006))) (q (q (w 0x2ec3fe806b103a 0x118c22e85f91b2a 0xf0e0068469079a 0x34cc360862715fd) (w 0xf4c035881d0786 0x17e46ca80bb079a 0x34234845d08c6 0xa5e14b8cb480d7)) (q (w 0x9ec006874d1de9 0x292c6758ffd052e 0x20743f68785101a 0x1b0457f86270c6a) (w 0x20b426e83cd07a6 0x2ec3fe88030bde 0x117423185f91b2a 0xf0e035800d08d2)))) (q (q (q (w 0x3cfc41487570ff1 0x1ff41e187f70cae 0x17e46ca84dd0176 0x34234845d08c6) (w 0x17d640185ef105a 0xccc28d838b1855 0x206410f86a105da 0x80c26c855f022e)) (q (w 0x207436a85f50fe6 0x9b43e6880d0f0a 0x1ac1e187f70cae 0xf4c05d84dd0ffa) (w 0x118c2fc8d950fc6 0x10cc006846908ba 0x1a42f7882d1006 0x1ae1d183b680d3))) (q (q (w 0x38e208bc06912f9 0xf0e26e84f9162e 0x21221e9c4cb089d 0x143a234c6930d22) (w 0x16c64744d9824a 0x1c422afc2f7192a 0x49c73345f588d2 0x183442082bc8c9f)) (q (w 0x4c0048068857b 0x178c2d184c9189a 0x1a63a585dd04ae 0x2daa039c0731c59) (w 0x1f0c18886950d36 0x27f45d3893e8d07 0x27f47f246899542 0x1a4438a47599542))))))) (q (q (q (q (q (q (w 0x1f8e1b38e6e8f87 0x292c4f68a4509f1 0x1b0c1ff8c428fdb 0x89c2f38be687ff) (w 0x1fe61138b9c8fef 0x30a23fdc03b1aa5 0x102c666480385c2 0x165c3f0481d844e)) (q (w 0x165425987c09053 0x212634a8170905b 0x22e67c982fd0519 0x307a44cc8990259) (w 0x2d0a461c6e1084e 0x1c140c048db8bce 0x62e29f818a8303 0x1c62382c35f1359))) (q (q (w 0xcb21b4c3690cbe 0x7ec46d42b38566 0x1b042f58bea91b7 0x21b4424831091cb) (w 0x3a7441d88370eea 0xfc426c48eb8cae 0x10f6090843c89b3 0x26f247dc37b1bb1)) (q (w 0x23f62e18e3510c2 0x23fe22d84650b11 0x240e6c9841b0011 0x14e424f847d1f71) (w 0x10e61fa843892cf 0x25c626684c71f71 0x267e22f85771d8d 0x178a4dcc39f1269)))) (q (q (q (w 0x5449949c992e2 0x24aa4f1c93d1812 0x12c463a806d18e6 0x1a9c498863f16a6) (w 0x1a42f189330d42 0x243c5de8c0b1586 0x21fc369874b13c6 0x24d43a58c531392)) (q (w 0x1f4c3ce80b29393 0x89c3fb833103ee 0x644498862d1276 0x4f40eb893d125a) (w 0x7de60a873a8323 0xe2c1ce81911255 0xb7456186a103ee 0x24e43a586d30cae))) (q (q (w 0x2274066824f177a 0xd6c5fe419188de 0x11a455c886f0e2e 0x195c26e88dd168e) (w 0x37402c84308e2f 0x24c42e9862d089a 0x24e40c8887f0e2e 0x314c49a874b177a)) (q (w 0x64400a890e8323 0x120c24589431266 0x26044b3856f0aee 0x3ee449a89c90a92) (w 0x168c2d485ad117a 0x6462c7893d0b62 0x18b426945d39d46 0x1ce448084a11b9a))))) (q (q (q (q (w 0x1bcc36988610d42 0x174c0c885e108fa 0x1c5c30a89b88f3b 0x1b4c43085af0e72) (w 0x1bcc4998bbd1272 0x24c44b8853d098e 0x15242f0879d099e 0x38244a181910ba6)) (q (w 0x36ea0c8c7571c32 0x1a1c50e88510d22 0x10c478945d38cae 0x1c5e71a89428c2b) (w 0x24da3cecb011679 0x55c45047f78322 0x1f620abc90502b6 0x387c499415b80da))) (q (q (w 0x228633985d28fb3 0x24e4499858f0689 0x1a8436086c30e72 0x1d724b3c7170da6) (w 0x13746e549719db6 0xa3c4f349818aaa 0x26e633986450e76 0x272639d8c5f0771)) (q (w 0x76c1be8bfd10fd 0x4f475e8e25113a 0x279c1ce88bd1256 0x27224f1c8dd0746) (w 0x19cc2558cc71b92 0x243c4f1873b0e7a 0x195c2aa84dd002a 0x1b0c3bc89391266)))) (q (q (q (w 0x1b4c49e86a10d82 0x12ae49d87170e9a 0x278a3bcc62d0de5 0x15541d188bd0b2e) (w 0x387c49983bb09ba 0x1fdc4a0874d0e2e 0x6444a049c99282 0x76c37a8b3893c7)) (q (w 0x1554691887f03ee 0x387c7ed8933077e 0x1b4c3a687170b2e 0xe841b6835b1282) (w 0x24dc46e89c91852 0x2c2c2e34a1d93c6 0x1f64537c555148b 0x163c0fb84c10dea))) (q (q (w 0x2d04744887f05be 0x24dc50e88bd1cfa 0xd6c61483a113c6 0x1b4c38b88dd1392) (w 0x1f6649a89410e9a 0x27264388efb10c9 0x1782179c2f31359 0x251450649e39e1e)) (q (w 0x1a5442c858f0faa 0x76c50d868f1b7e 0xe5c691887f0982 0x155463688bd0716) (w 0x64449b8e1f1266 0x3f6c3528c4b1256 0x24e432b86a70de6 0x1c5c3ec8a790d82)))))) (q (q (q (q (q (w 0x25043a68fd505aa 0xb14614487f91ba 0x3f5443f873b0776 0x1b4c46e8a790d42) (w 0x1f663ec89410e9a 0x174c339896714f1 0x24e438b855b0976 0x21d45208b531262)) (q (w 0x64449b874d0da6 0x177c49987d9113a 0x2d4c450487f9282 0x10cc36089671272) (w 0x29e4450c4bb0e2e 0x64449b855b0e9a 0x24cc38b87d9113a 0x17324a2c9410bbe))) (q (q (w 0xb5c4138a77096a 0x331c623884506d2 0x1bdc37c89b91a52 0x89c2f386570ab6) (w 0x105c1c58044908b 0x183c0fe873b02e6 0x20d433986750cee 0x21ac663879f107a)) (q (w 0x2f1c62e887110ca 0x312c4958227108a 0x320c45e846f03b2 0x16bc2f3858f0b7a) (w 0x18b46a486571276 0x1a8435286a71272 0x24c453c828b0de6 0x24cc43f890f128a)))) (q (q (q (w 0x237449e892d0bbe 0x156c28a874d0da6 0x1f6444e8191126e 0x2502022c9410e2e) (w 0x228449841918fee 0x1b0c25589330c5a 0x156c3a68ac30de6 0x227402289350322)) (q (w 0x1164a087170fb2 0xe920c8c2db0d1d 0x10ba1d2cc551006 0xcba20bcd631bf6) (w 0x10be34d84e1135a 0x128424e8a0113e5 0x16be2608ada8957 0xf12307cd791bb5))) (q (q (w 0x1b743ce40238046 0x1e760a781688e2f 0x1f663a486dd160d 0x149a38bc7490e2d) (w 0x1dc22647f79206 0x21fe0408e36908b 0x2b244ec3d7171d 0x10ac76a40ad854a)) (q (w 0x22f60928cf49143 0x2bda46ec1251381 0x14ac29484050b1e 0x14247b085468a53) (w 0x348c6148b5e8a8f 0x1c041ab490f85c2 0x3ce07987289257 0x1dd40848aef1655))))) (q (q (q (q (w 0x24b64108a4b1056 0x24ce4f689fd16e5 0x24d6002811d133d 0xd601a848707f9) (w 0x24c6498811f1149 0xf6c32b8b1f15f9 0x69a49bc9ed1496 0xa64160493981e2)) (q (w 0x111470a42c18692 0x1ca222cef10a56 0xe547c3493b8996 0x12946d743959a46) (w 0x11c41f2493d885a 0x3e42238c4ff09fa 0x2d5a4a2c6e3084a 0x259e10985ff054e))) (q (q (w 0x8fc46f82cf0685 0xd2454d42cf8dc6 0xd2407a8cc88693 0x3322077c6cf01de) (w 0xd3c1a98a9b01d6 0x17ac37180ef0d7a 0xa32077c6cf05ee 0x1b3c2f5823f12ce)) (q (w 0xcfa07ac0ef0022 0x1b8c07a82f701d6 0x17fc1538322867f 0xa32153c6cf0426) (w 0x187419f82a71016 0x1b8c00880ef01ea 0xa32077c2f70bd6 0xa9c191867106e6)))) (q (q (q (w 0x180c2ff82eb07f2 0x90c1e7821710e6 0x187430d88df03da 0x1b3c17b85eb0dc6) (w 0x2c0c7fc40f581de 0x1bec33e8cc301f2 0xbdc2f58aed1a96 0xff207cc0f50d9e)) (q (w 0x17fc10b8d87128a 0x13c422f867115fe 0x17ac3718b3b0d7a 0x3e407786cf05ee) (w 0xbac4a283cc81f3 0x84c15386030072 0x3bc36782f70bd6 0x10b207cc0f903db))) (q (q (w 0x258c02e83cf10e6 0x3e411f867f059e 0x3d407782f70bd6 0x2e341e640f5801a) (w 0xf3c10b80f98c06 0x17ac30e861b0486 0x3d400680ef0d9e 0x85c08b42cf8dc6)) (q (w 0x180a19fc6cf01f2 0x1af410982a70a0a 0x1741a187351986 0x17ac19f824312c6) (w 0x3407786cf05ee 0x3d616786e301ea 0x3bc07c8d871955 0x3436785eb01ea)))))))) (q (q (q (q (q (q (w 0x1b8c2158f9081f3 0x17fc1b98670854f 0xe46c383f90646 0xe636785eb079a) (w 0xe430182170bf1 0x319c11f81ed051a 0x1b3c17b86e30c42 0x3d415380f901de)) (q (w 0x1c6c33840398bd6 0xc8c00484ed0d7a 0x180c2ff82eb07f2 0x1b8c0f683cf042e) (w 0x3e407786cf05ee 0x109c21085eb054e 0x3a82077c0f50072 0x3bc00381eb03e2))) (q (q (w 0xa9c07c80390842 0xe636785eb01ea 0xbdc311870917b5 0x1b8c01c800d0c32) (w 0x3be4058d7c8073 0x2a6c5c3836b16ea 0x3436782f70dc6 0x15ec39240f58072)) (q (w 0x330c5ba8b6481f3 0x54465e41ed8d9e 0x28e440581ec83e3 0x90c312800d05ee) (w 0x8fe01c85eb0dc6 0x1b8c664880f03d9 0xddc07741ed801a 0x45c68a836b16ea)))) (q (q (q (w 0x3d411f81ed01d6 0x3436782f70dc6 0x2ec48d40398072 0x42465740ef9232) (w 0x2e942fe40f59782 0x264c5e088a483db 0x13743f1423f9306 0x275c5e088b28487)) (q (w 0x7b2153c9a11282 0x2ec4d741ed8d9a 0x153c3d942cf9342 0x49423142eb89be) (w 0x19ac7a44323822a 0xd0e00689e6867f 0x1bd43488eed0e85 0x158c2b788e68693))) (q (q (w 0xd4e0bb81d2869f 0x351a1b9c6bf1ea1 0x15c46c043f98e92 0xe661cc8ab2884f) (w 0x39da055c27f0155 0x18dc690442b86ee 0x17e63808f5289db 0x1b2a30cc6c311f9)) (q (w 0x16e4255466b8e9a 0x3e636480f88957 0x55a2c6c6d10b19 0x54471941578dc2) (w 0x3d61b380f48cff 0xeb235ec00d1f6d 0x13b41d743ad8d9e 0xffe09383fe875f))))) (q (q (q (q (w 0x1fb2276c4071059 0x1b346cc46cb87b6 0x1c6e7788f6c8e13 0x25239ac10b1e85) (w 0xf1c308409583ae 0xf261e4842e878f 0x38c06e82c30195 0x10be1a681d28587)) (q (w 0x13e427e864b0045 0x18466618cee8047 0x2062325c009022d 0x1b961e783d10dca) (w 0x9623d9ccc30675 0x48c77f47ed9ae6 0x17ac3148a549017 0x48c18d480f8dc2))) (q (q (w 0x21ce050893a905b 0x99626384cd04c9 0xeda46fc08713ed 0x16dc67248fd85c2) (w 0xcb465c830c9277 0x29c4376494185da 0x15446598e02928b 0x264c50584ff0a92)) (q (w 0x15464d184dd13a6 0x1ce437984431bd1 0x3f246118dfb0e02 0x17742f0847d0956) (w 0x110e2d4874b0da6 0x258e26e8a330f09 0x26c420584dd0601 0x1b0431c87411326)))) (q (q (q (w 0x18bc4e686c31346 0xc0422281688603 0xc0631786a50d3e 0x3f44088b891dbd) (w 0x102c26e89630f0a 0xc0409984431362 0x18bc4c98741139a 0x1b0c4d186c10c72)) (q (w 0xe7a180c92918a6 0x137457e462f9e8e 0xc06180886092c7 0x323a30cc6191345) (w 0x5441a58cbb0492 0x15dc73588b48697 0x110c4d885e30a92 0x163c36989450266))) (q (q (w 0x268c2d685a31f92 0x2aac59f894692cf 0x264c3a08cd71126 0x259c2588fcb099a) (w 0x168c7e488611c26 0x251e4d183010b5a 0x1d0445a81091499 0x3f243168c491326)) (q (w 0x1774250847d1b9a 0x26c426e89450bc2 0xc045c886f30886 0x1cf439c8e13138a) (w 0x259e36988610d42 0x186630c84f3128e 0x15441c5808703ed 0x27ec4fa8ab9140e)))))) (q (q (q (q (q (w 0xbb418787bf0f8e 0x4c4072839112b6 0x110c4d8824f116a 0x1b4c4a28cf70606) (w 0x1a9c3508c7d02d2 0x3f418088611722 0x3d022a8c61902ca 0x264c66b896314d6)) (q (w 0x15dc2f18449099a 0x16b42d18fc90aa2 0x259c4e280fd00c6 0x384c379816502d2) (w 0x26c436989450602 0x33dc4d186190886 0x23542d889668603 0xc0667b89a30602))) (q (q (w 0x1edc29184a51ed1 0x21c2f085e302d2 0x110e3bc846b099e 0xc02224ccd704bd) (w 0x2aa2180c5c31442 0x158c47844a58d32 0x360c39e455189d2 0x275a30cc58f0b2e)) (q (w 0xbfc1c846998602 0x275a4a2c1470ef3 0xfac3bb49478de2 0x2cec3808fc90cd2) (w 0x2ac23bbc7a5121a 0x1ddc36089470e62 0x275c6f1867d1326 0xc21983fc8eef)))) (q (q (q (w 0x1014680812d0eee 0xc9c2798b3513c2 0x17ac4eb86270daa 0x3f42a481ac928f) (w 0x2cac27f84f9116a 0x12344a3880d1496 0x17fc1ea84851bb2 0x271431385eb11ca)) (q (w 0x275c0f98b9103f6 0x1a644de892909ba 0xe8c50388d489ff 0xd6c51d83bb0716) (w 0x20543ea87750616 0x251e4e684ff05da 0x259e1ad8a3b1cd9 0x58416a80631cf5))) (q (q (w 0x24344b3874d1faa 0x3f408488b50266 0x18c0438448933f 0x1f1431684510f5a) (w 0x2aa418783d50e82 0x112617685ed133e 0x1f141a387ad1f35 0x2b9418743478f7e)) (q (w 0x3b0476d83cb068e 0x4b410f873500a2 0x189c2f58c0d0eee 0x4cc6808449138a) (w 0x251c59a89e1080a 0x13744bf89d309fe 0x1b5417683271252 0x6921a3c9d7139a))))) (q (q (q (w 0x3f2457f8179006a 0x42422c88b508de 0xc3c1ad80fd1742 0x13cc4bf89d30616) (w 0x22744b8851c82f3 0x27ec4fa8ab9186a 0x112626e87bf0f8e 0xc096c42d0259)) (q (w 0x23942ff848507fa 0x1cd4224817903e6 0x17ac3bb8433154a 0x274c36087a50c4e) (w 0x1374279851512fe 0x1b5417683271252 0x23542c8859513ae 0x5e634c89bd0b2e))) (w 0x23541768967127d 0x271434c89bd0b2e 0x24a44e6834702f2 0x7fb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,761166616981053492),(17,517285692445196139661858342065528107532360),(19,126034243265919892595023877),(26,116561655931021),(28,127008962437301),(34,1474612),(35,15348082927576656674823),(36,56826647007791321735487001621160362056),(37,1116985623434682453),(50,1335399),(52,136904298954953),(53,12617908383),(55,2656412220204165152772),(57,7674750845609181282439),(62,923348437818286213),(74,386578382959305066761281567924922548912145),(76,9887945740058838016004),(83,614084758006532751171282772116),(85,95117487751301),(86,918838238302544004),(87,389300641935207681905832873525591345864708),(89,389300641935232441916208542080267184160785),(91,542270936400149693301561327748),(93,16979255381),(94,8191286718314182787217),(95,609136323133382041685091147919),(96,999912927401312391),(97,139104932700348),(99,139104731644126),(115,3099179117818564100100),(116,31133418946815949248544841),(119,1139528367697362984),(121,77682486997832464585646227),(122,68725181423645),(123,100067639189659),(124,9335178530960543686844),(127,51177428023221085351112044226535464966),(128,4612140935321771122758),(131,1135000024628928636),(134,1126035160665809055),(139,9798992004),(140,8117526762517597233299),(141,527425932573040667241065750621),(148,1491011),(149,8117526762517462917253),(150,40878466961410820634118651451989622918),(155,129660504112334830194294803),(160,25691666153878105062809606),(171,8523395679379462021252),(172,968374535534575763),(173,89464311009554755685261329),(184,1711436586065633340),(185,2150128559605231334346751075393563),(188,41875367670870610984686254622043988021),(192,8080529691580627828895),(193,123159597981865),(194,1031441426750709908),(197,995397782834733202),(200,1657384041869320233),(206,77379554481079015668506758),(208,8154397711225463095432),(213,990895282651873413),(222,1071983720276877513),(223,262463237744553761983627837444),(227,67405731727066671241920652),(229,16711999689),(231,59243416400319521383055493),(240,421967749017621098016838501415330152333316),(241,127008023060627),(242,16980386007),(243,66498779337645890406162580),(244,623995532539951397781544075397),(246,71335183677961896652873934),(247,15101255888),(248,127005875388551),(251,9445859000898815328400),(254,13134536697925339521029),(257,1157518020081016917),(261,139103724609698),(268,810742502202318980),(269,1026915284316102788),(270,1026919682631049348),(276,2150190453584585897409895756611588),(279,262474118076930293647676858374),(281,792729753027379335),(287,76170148956014583069712434),(289,4612077878327770497053),(290,819750800968704134),(291,1035927981531660455),(292,1035923583082487942),(293,1035927981128999046),(294,1035927981531652230),(298,14021056788617746817097),(299,140752589652175),(306,8302016732800453058632),(307,711654512695975969),(309,69823804902881143901438114),(310,1032479775680821736645954445365),(312,1153045213960839369),(316,3910993503941141299230),(318,16979877940),(320,37782658546659548329320477),(321,1884323),(323,11437445230550093045801),(324,12986944727638283509791),(325,136904567349449),(326,102266259734690),(328,11400551763843150684201),(329,15385147558008279416877),(331,9003042556542897758381),(337,70126147096801536703266948),(339,9298276022417515315250),(342,940910600928272299739285790842),(343,4612149944718035689513),(345,767554863141906060573401137174),(348,27808430166968156451012616),(350,272377942098479825194458595342),(352,105016045478050),(353,62871743390167550533894278),(359,139104865665236),(360,139104932864215),(373,15385147559110341468186),(375,1387177408666705956),(376,16644841631),(377,2150098842696874520912291057254404),(384,138555177050236),(387,139104864698440),(395,77380587539282836839481501),(397,103366241058964),(401,959380530956247174),(402,1139534412930891924),(404,124825649622825273462874167),(410,136903426236500),(411,7464194160325460987491691713216556),(412,104465886920854),(415,1153060607593390253),(416,1589797059492626440),(417,1564844),(418,4612140935322375200841),(419,5111583205453884801837814027575349),(420,108207937653497155371720774),(421,633899657649027995390866374807),(423,1117016417478811854),(425,8191210155471250104462),(426,1153058409375260853),(427,9445859000901500125390),(432,1711436584052023325),(436,1711436584051908637),(440,851279847053607069),(441,16980549846),(442,9445872511700381974702),(449,1711436584052219964),(450,1153060604975915181),(451,29319919527918515213860884),(456,12282380438),(457,4612140935321771196489),(458,53500944979185885357678734),(460,100617059377302),(463,134705074331846),(466,1153022120793710737),(467,999901932285042838),(470,1117018613951668372),(471,76473118411317473239965865),(481,31133234447846166000902212),(482,262473514794756239832910438404),(483,7221384601927126756510013545693188),(484,51509734982558371181429147004546760708),(485,224307217989731),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,70125261608051102956265608),(498,30225949719762040749342724),(499,812186592452325406393152118854),(508,16980238519),(510,6247606130483973997994004313464885),(511,75264044945690460455084164),(512,67),(513,3800421137435886804999),(522,3800421137435417001991),(523,74357424408493128867758280),(524,29319144656560684773179400),(526,1044962122311262409),(531,1139534415615606868),(532,122060220784775),(533,1098977826827509929),(535,8191210156572640796814),(536,1035945575865442438),(538,89463204195910830438817830),(540,1031448024021835924),(541,1035945575865442440),(542,123709353918621),(545,1153058408905646225),(546,74357535124984168784773257),(549,70126110207823587592184006),(553,75264155684704446714396840),(555,12027736545556649533446),(556,15053020595190753755202),(558,923326993851793540),(560,137455665529022),(561,932334193106534532),(563,37782953658532082238308398),(564,4538385486423817625673),(565,140754200338633),(566,138003139313814),(568,6896266878942124277306173086023684),(569,15385147574503235821645),(570,34714098371530974360876913147404806476809793323014),(571,70126184003803232857030790),(572,1052281677784264068520481103889),(582,16913375373),(585,202317387915335),(589,124825649582289029129879566),(594,30528513261094473681895444),(597,140751918473423),(599,968387732090118294),(603,1121520016703504582),(619,123159329702032),(620,1098995421161267333),(630,3579060206902842753046),(632,981902380739747986),(637,110511455912069),(645,120960574849172),(649,1130537661654278292),(659,122060220711062),(660,4990005140189343627692524196593672),(662,1013428127551529110),(664,1153025969889755293),(665,1040449725718405270),(666,1612345298024587311),(667,126941712488478997090025498),(669,623989487504961895271482228884),(673,1116972981668618372),(674,1117016417478754461),(675,340322912878049595222002457726033773895814),(677,2150175606465360032561456377667590),(680,1031448024424554697),(681,32644723813294625893433412),(686,140750106345637),(687,12282404999),(690,1153024871183556773),(698,120410818732189),(700,9076766473646993825942),(705,9298167940976408625307),(707,1135030266232471708),(710,117111143235765),(716,14020088513048997437500),(719,29319919527918515348176916),(722,3800484176835083935785),(725,1711436585126076507),(727,12986944728738600034321),(730,1117015317564457119),(733,309517654545131344502293037076),(745,4612181469917910532164),(746,14430134455),(747,1153056760980685022),(748,1126030763625996447),(749,16711663804),(751,16711868629),(754,140754200354985),(756,222108194734179),(759,1121495822816559236),(761,1477295581642145860),(762,114852565035852490252918857),(764,140752589643959),(768,614092012668439745799516389540),(771,131401304367238),(775,108210298300759652438523911),(776,9076640358012275703970),(778,4665501443022380666878840074731654),(780,5192920855881567808414542046421079),(783,29319919527919615061131286),(785,125906363785349),(791,609140554521360682522584400072),(802,33551491928950896100589612),(804,8449626716386238996644),(805,981897982155833478),(806,14295474326),(807,117110606307506),(808,14429618323),(809,15237474527328594370598),(812,1603336999258398788),(816,136354543165644),(819,1013431426018943123),(821,136904097325206),(822,138554371768492),(823,1153051812037230782),(824,138554371571884),(828,33551602663459632861003820),(831,14429905031),(833,37782326446705681499455508),(834,81368692539408),(836,126035128835757662777286697),(844,16913277052),(846,1878068121400131634),(852,11363757328498919055401),(862,1153043561941557398),(869,15385039471619370197028),(882,7932829615108083712054),(883,1040455223410442399),(888,137455665397919),(889,17181909224),(898,170158797070203461017491916287379673071620),(900,70126147137343280272277672),(902,16711983273),(905,9445863500650152075426),(907,1139536614236217506),(909,74357424376962982666748052),(913,1153060608667254972),(915,12581242467603137863709),(916,9482725463602595774642),(917,77682560807326758433603762),(918,1116971878934913053),(921,123709958095056),(922,25692699261630871540932613),(927,140753462083774),(928,9298185943824139460677),(936,31133566511758590756855849),(940,15385147558008749203492),(941,8191210140077953040531),(942,119687567288493311217205314),(943,1787965337157812228),(944,9445854488501685108808),(945,124824616379946375282081811),(946,1823994134176776196),(947,1842008532686258180),(948,140754200355045),(949,129660319644891343849947155),(950,15385147558008749203476),(951,4612100396326377136148),(952,31133308234815862091358230),(953,1153056210217787561),(954,3547445),(956,12282151059),(958,3350797),(959,3514641),(960,3547409),(961,1153059508215857314),(962,12618036865013211799574),(963,14942340130748496445506),(964,1540282755446136851),(965,3252501),(966,81919253839900),(968,3416349),(969,38365811920806453636391324482660539411576364630033),(970,3514653),(971,3547421),(974,14429708424),(975,3547423),(976,3350817),(977,16040902799),(981,240188175866910156919629152264),(982,3481897),(984,3547433),(985,9076622340864987152546),(986,1783483730447679532),(987,8412710707491904209032),(988,1819512527466643500),(989,1842030525603495980),(990,3252549),(992,29319919505397767626555414),(993,1711436584522055740),(996,14056905428455328612372),(997,2548009),(999,3449143),(1002,3547447),(1003,1711436584052031547),(1004,9335178527112857051298),(1005,262474119257666047147497807878),(1006,37782916796576829731733536),(1007,8744783632612264747156),(1008,31133418946813199529541654),(1009,4612068869479248314397),(1013,3023177),(1014,767612286896954306927079505956),(1015,3514697),(1017,756685010740740136),(1018,14610298737421724516418),(1019,67103426737414140121596054),(1020,11437445226701668032534),(1021,120960574595205),(1022,1134987379439861884),(1024,136350113390724),(1025,851277647225004177),(1027,136354408792223),(1029,12148088965),(1031,1040457422434017446),(1033,8265145769249046364316),(1035,14020912673430744506413),(1036,819735405523927094),(1037,1040449725517078711),(1038,31133049917338539434254358),(1043,3514721),(1044,31133418915280302805082134),(1046,103366241058949),(1047,1103508367643959465),(1049,202317320953929),(1050,3449189),(1051,3481957),(1054,3383655),(1056,3449191),(1057,3481959),(1058,936859236700815495),(1059,9261364524271848161428),(1060,1711436584656011315),(1066,3481969),(1067,1040432130780577942),(1069,9224493559617707909282),(1070,9335151509363181977757),(1071,37782953658532082641051652),(1072,16712106209),(1073,139103590326434),(1075,1031445275242299525),(1076,8486470663287281696936),(1081,7564070381167729320071),(1082,1153058410315161769),(1083,122060220711091),(1084,609136625549358436973267959942),(1085,13134568224770857803817),(1087,950370033166598281),(1089,15237433991081509568534),(1090,8458527442285725207711897794977828),(1099,17181409329),(1100,609136625549358428175966994583),(1102,12544222866021097775177),(1104,1040449725516660871),(1105,51177427936563469212387987541813526534),(1112,1121523865865715808),(1115,77380587534781988608811208),(1116,9076622338665963864214),(1118,1098995421160743045),(1120,4612140935321905438793),(1121,1040455223410835663),(1131,1121517267924459668),(1133,31133566403653505653219348),(1134,120960574365829),(1135,117111478722705),(1136,10939973686),(1137,73752887527039391577047177),(1139,136354073264332),(1140,16980418733),(1141,37782732347132897147518996),(1142,120960709206197),(1144,1031445275242807497),(1146,1396197252036706342),(1148,1153060607123661005),(1149,130305819648181),(1150,104466222538897),(1151,1135030266232430748),(1152,137455665397950),(1153,8043748802220925706402),(1154,8523395679379461947524),(1155,990909030104211589),(1157,140752992002223),(1159,66497450955877259135819916),(1162,136351724003460),(1170,10067517575),(1173,9445840977706360725710),(1174,13023838211936069525533),(1175,10920801280799883427857),(1176,900801843922632732),(1177,15385147566807593812028),(1178,1013422626704695429),(1179,15385147562958229413908),(1180,8117274540596761092236),(1181,986392782670373014),(1182,75566940487878873294815366),(1183,11363649245956354228265),(1184,93703115367434910857084948),(1186,1499283),(1195,1035941177416278159),(1199,563005482785480745),(1200,1153060608331727055),(1201,12544240881519320178708),(1204,102266461036706),(1205,123710025072775),(1206,7933032307332180639879),(1207,1153060607593455789),(1209,77380587633871626778149073),(1210,110510986133639),(1211,65894131933376791251583111),(1212,824256599887724694),(1214,136349240836228),(1216,37782510954693660795731988),(1223,13134644787066249322537),(1231,343046001302884943316497246490798120427541),(1238,2150098843603716459575852614696964),(1252,14056914436754229215254),(1256,1612356293946564646),(1258,4058770138308480204832),(1260,12618036868861838114889),(1261,12618036870511105556559),(1262,1107989974220185750),(1263,846776247090651269),(1264,1540282755446382614),(1265,1153045214564835518),(1266,3984960646211910934569),(1267,12819202210),(1268,28412966863738020437475350),(1269,15101296848),(1270,3416421),(1271,11342626951),(1272,108313439240333),(1273,118211594543302),(1274,3383639),(1276,1481735960290443286),(1277,3383607),(1278,3416445),(1279,3121505),(1280,140753462083795),(1281,66498963570875804693971084),(1282,1540282755446104086),(1283,11437373172956055117855),(1284,1153060608667254997),(1285,1531274456680013844),(1286,122060220809366),(1287,14430126239),(1288,954846142989500446),(1289,959377233696587923),(1290,12617964806318856790047),(1291,74357424408477183532851350),(1292,9113718510239037694120),(1293,4612235516961729675312),(1295,16443154556),(1297,105014904504479),(1298,1612345298226176079),(1299,2892061),(1300,139104597278908),(1301,31133566511758590756855830),(1302,87421510402190),(1303,16980345013),(1304,2892087),(1306,15101313244),(1307,37783433305389451108974621),(1309,2105468),(1310,31133566489237843035340822),(1311,1153047960726446248),(1312,140754200109225),(1313,9445872510600199241890),(1314,37783433305411993916276796),(1315,1153021564997255208),(1316,12282405023),(1317,3416405),(1319,73753182891143743537709225),(1320,137455464095903),(1321,29319919527919614859722784),(1323,15827743316089871400992),(1324,1040449725517078678),(1325,113811198828698),(1326,3449173),(1327,9003024534998502449353),(1328,9445872513900344877244),(1329,999917328266346631),(1330,1878069770868924493),(1331,116561051746388),(1332,990909029768831124),(1334,900801844728102964),(1335,37783433305411993446514748),(1337,136349441753140),(1338,16980549716),(1339,262470492037476332793191841836),(1340,140754200461527),(1341,16980549684),(1342,140754200461495),(1343,134703596765236),(1344,1098981675319402643),(1345,75566940559948561356415126),(1346,7933005284632488460420),(1347,57732960210173972947640468),(1348,17181311135),(1350,9187514494832574906515),(1351,104465887019158),(1353,13490184327),(1355,77380587624865526565216446),(1356,9445872513899338244253),(1357,1098981675453816980),(1358,1044947826982305928),(1359,105015844151461),(1360,3416373),(1361,1153060607593439420),(1362,26297162171439285639913479),(1363,16980574262),(1364,25692699239112873404039188),(1365,12101424440460393652241),(1366,13490266262),(1367,30528992889953937791459348),(1370,9150598490336890831049),(1371,29319845709414273399390228),(1372,3514709),(1373,11474338740137988890665),(1375,29319919496391666742583325),(1376,1477295581642129416),(1377,2040052),(1378,140754200477877),(1379,65894242622850079749456006),(1380,12147990664),(1382,703187724824897537175839735820),(1383,9002835366219214913669),(1384,9150625492690382504068),(1385,3121509),(1386,959379434061930644),(1388,1212425),(1390,13490110609),(1391,136905708339413),(1392,12101501001654058950673),(1393,1878069769794920477),(1395,9126993941),(1396,10537205893),(1397,9076897086833690296498),(1400,3449175),(1401,3449161),(1402,29319845686892427106058248),(1403,29319919473868721944264712),(1404,1153060609338491102),(1405,32039670540121858879045636),(1408,139103590408354),(1410,3023145),(1412,1878069772278267964),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,11990861078954968186946),(1417,1878069770868719652),(1418,1121496924677243028),(1420,12101501001654193168401),(1421,1126026365579485343),(1422,1396149973036736550),(1424,75566866777478066511241399),(1425,3514711),(1427,10920927384338698674214),(1428,5192923331761572835450359744471250),(1429,12544222866021097578525),(1430,8412674663849934520452),(1431,1071984270166999238),(1432,16980492471),(1433,1026920778988101686),(1434,1540282755446382662),(1437,138000387637410),(1438,1153060609338237118),(1440,1153018272503029917),(1441,30528992813381748808515604),(1442,1585320401456848913),(1443,12544240884268099321929),(1444,134152566751389),(1445,1896106160080855138),(1446,1117016417277452433),(1447,114860497212360430753120276),(1448,1026930674592751688),(1450,8412616117598292582454),(1451,1098981675453816996),(1452,1121524411662123080),(1453,1950085029682266120),(1454,1477234008990990344),(1456,936841640957542536),(1457,1026930671908069381),(1460,1153060606586691772),(1462,37783433354950489835978772),(1463,1711436585126035539),(1464,15200680126069894455316),(1466,103915996954786),(1467,15385147558010427047996),(1468,77380587633871626778017980),(1469,3984933619668022067232),(1471,563005482315620381),(1472,124825391327875845084078121),(1473,2924841),(1474,1139536065151541458),(1476,3481929),(1477,109960827248721),(1478,8560320698775009263749),(1480,1121531005711491109),(1481,5497692734502107316277),(1483,102762421292392473237463060),(1484,1108016364915245215),(1485,1153060609338491070),(1487,136905574113481),(1488,15089819494550180372486),(1489,10920927384338228887560),(1490,1031444175731146949),(1491,1711436584052031539),(1492,1130507972356915350),(1493,15790975927630359339028),(1494,554663333667964613441755398280),(1495,1544788003401547784),(1496,1544788003401547844),(1497,67707446857794294348103816),(1498,2810153),(1499,139102651064477),(1500,1657456061760274480),(1501,1228821),(1502,2040037),(1503,1878069770868981820),(1505,9445872512250003554485),(1506,37783433305411991298629661),(1507,1711436586065633372),(1508,136904701550793),(1509,9076897086833086128283),(1511,93701196599832858816061481),(1512,262470492295739760873408970758),(1513,113260906021007),(1514,13490266260),(1515,15385147560759206117436),(1516,12581165902558564524052),(1518,26296424243129542303277076),(1520,9445872512798752882876),(1522,1076464776828543126),(1523,32644723813277031559643172),(1524,1098996520874180756),(1526,13614192578987347722262),(1528,4612235505416387600413),(1529,1612349146651058246),(1530,15237506057473788264470),(1531,1153025970359517329),(1532,12544348967910376710164),(1533,77380513720764852942020770),(1534,140750106149009),(1535,16711999671),(1536,1914069978504830993),(1537,1153058408100176040),(1538,77681158607051135160295560),(1539,12544348966810663755796),(1540,140754200477909),(1543,8117414164280441471121),(1544,139104596803741),(1545,1153056756819361936),(1547,9224444015624163000482),(1548,136905574064343),(1549,136904298913973),(1550,1035927981732978822),(1553,1108009218089869510),(1554,1013414931666845844),(1555,3468402264857574031380),(1556,103915527094429),(1558,15385071001762416369684),(1559,9003074083391569952837),(1561,12986944728737324982289),(1563,131407076245671),(1564,114854631251345926030852133),(1565,5192920848324896149781944565596316),(1566,851279296895164548),(1568,9445872502903752286414),(1569,117112082825397),(1570,486428896494166033),(1574,1013429776953188487),(1575,31133234447846165530722324),(1576,134152566751365),(1577,16712007905),(1579,4612240021110173220910),(1580,37783433354946641343717405),(1581,6862963503626974257287),(1584,1139528917520589001),(1585,28412966863738020437499911),(1586,1153045214363574429),(1588,13490167941),(1589,9445859000898815402159),(1591,9076870067985173766183),(1592,1108007568553951367),(1595,118210252169382),(1596,1108007568822427798),(1598,1228933),(1599,136905708314793),(1600,16711999717),(1602,1153021021282099345),(1603,1153024869572796561),(1604,74961518230263592691908759),(1605,122060220711071),(1606,75564874335441879278280861),(1607,12282380454),(1608,103366240837765),(1609,1368199),(1610,12282405014),(1611,105014636109975),(1612,14295670947),(1613,102767845067537494347259986),(1614,9076843046387410083975),(1615,7707625167344263710334683779022877),(1616,124807187701924),(1617,1477220814515478536),(1618,1477220814515675153),(1619,124806717800596),(1620,140753528930479),(1621,118211795779765),(1622,136904634196118),(1624,3166850113202627131669033295454382120826470417),(1625,262470492369558262365773406226),(1627,1013413282399404180),(1628,17180385341),(1631,954842291477291049),(1632,6715317451105015078933),(1633,105015642783906),(1634,1031423832416747653),(1637,963870386419851397),(1638,31133049903827740552118294),(1639,6715425576530815139861),(1640,13208332683068834390054),(1641,999895335215218830),(1642,117110136520868),(1643,1134986279256465449),(1644,12616982577),(1645,1153018273174143135),(1646,1121500773102297223),(1648,1139534415078768788),(1649,1391679912071176228),(1651,139100905914530),(1652,202324166148144),(1653,12544348966810663952413),(1654,1135011022027219100),(1656,77380587534779238151594132),(1657,9076838540037124833391),(1660,77380476935386738898747591),(1661,5192905996973433584918596347543654),(1662,140752589545673),(1663,140749770711185),(1664,9297978755151536250903),(1665,9261364533069014925476),(1666,1153056210285240527),(1667,7379508363184359145493),(1668,7896021713497137275014),(1669,125355601207437),(1670,927845989125062799),(1671,12618009843415648755743),(1672,1121500773102297238),(1673,851249055828189225),(1675,68916889132202542184505492),(1676,15385147566807594008612),(1677,1477234008990973960),(1678,4612140932572992127049),(1679,8412417914134711410709),(1681,102266460979345),(1682,15053020599039849799746),(1685,792726454291046533),(1686,37782658542159797328248864),(1687,14647097636781151133702),(1688,136351925542928),(1690,12818235422),(1691,130307430523052),(1692,1117015317564473548),(1693,77380587624864426650747068),(1694,4058720597062371901472),(1695,8191210140077483237511),(1696,16980304031),(1697,1026918033095172228),(1698,13208332681418425950249),(1700,118211594543305),(1702,13490110599),(1703,1139544861647274146),(1704,11437373169107428777991),(1706,139104731513022),(1707,6494033123002691993736),(1708,2039987),(1709,954862087519248519),(1710,544759510679549846363074347148),(1711,74357424264358147300638888),(1712,135252212474006),(1713,14698602694),(1714,12617965744),(1715,15385147562959034818596),(1716,1396163716931960851),(1717,117108525678728),(1718,139104597409980),(1719,1040453574143418569),(1720,9150521906048984481808),(1722,1648378493358686247),(1723,114861087508179586625798212),(1725,12147892357),(1727,1603340847884836932),(1730,12101501004952929615880),(1732,14429888659),(1733,87421107634311),(1734,968378385771700374),(1735,1108016365116571771),(1736,623995532539951397781544075412),(1739,1108016365452378302),(1741,940942028867007173638538887204),(1742,31133566403654604560826376),(1744,12987449133546267705376),(1745,73752887671172173986431108),(1746,122060220211335),(1747,1139547059999383758),(1748,1026923530653311108),(1749,623991905946860888497117528197),(1750,1657393389127729200),(1752,936859235224002702),(1754,1130537659036631188),(1755,9076798001593969721415),(1756,9335183041157240832201),(1758,1040455223679312073),(1759,32644576221334235246886944),(1763,1126026915335233695),(1765,29319919527918515347783700),(1767,7564070402610823307400),(1768,123707340374173),(1769,8117490733720443977873),(1771,13134644785966536564809),(1774,125908377215123),(1775,11363649245956488470569),(1776,12027736547755672788998),(1778,11437841561061196996639),(1779,1076486768202145926),(1781,981886983952621719),(1782,1585320401457348681),(1783,7859218307238809895077),(1784,5534446611061212356630),(1785,68010121088617062234988628),(1786,1153045214564835529),(1787,1153045213558153375),(1788,8560329692229227577479),(1790,136905708437729),(1791,13490364549),(1792,756692158707171368),(1794,28412966877252667945951263),(1797,14295302277),(1798,1008928926440464542),(1799,7707625167042179892444456842395668),(1800,14429905044),(1801,16711983329),(1803,15975623494759893843988),(1804,16711950549),(1805,255044968012293734397047472136),(1806,12282282134),(1807,2040021),(1808,1540282755714834454),(1809,1540298698834763798),(1810,29319919527919614859411478),(1811,16980582646),(1812,37782510954696409440813088),(1813,37782510954692559136620573),(1815,9150503899348197392534),(1816,136901949841576),(1818,2072825),(1820,12101528030949210136644),(1821,609136020496080754009288392838),(1824,10671497351),(1826,4058720595962860273696),(1827,14429520007),(1828,117111478468741),(1829,1022438075987951764),(1830,13355892871),(1831,122060220317831),(1833,136349979156614),(1834,118207433212039),(1835,1212551),(1836,756686111057674280),(1837,309514329740872988338164072470),(1838,14429708436),(1840,73752887527039391577047172),(1841,1585320401322614801),(1842,549707644132965457223742521478),(1844,77380587624856180850598047),(1848,82473305383045),(1849,86321730297989),(1850,1108003720128938134),(1852,12618036868861838041110),(1853,30527590802285351592599560),(1854,1153010575720292497),(1855,16980287645),(1856,13134969048988199067689),(1857,6288180878905766767126911962751007),(1858,1603350193733673028),(1859,1098999269787607236),(1860,1153043561270468765),(1861,15385134050509878386741),(1862,855787295776981137),(1864,15385327720139007500380),(1865,2150158272886700134584118252052486),(1866,1153043563149664431),(1867,1855527031841275912),(1868,108202661339699891323461673),(1869,12544240884268099248148),(1871,1153060607929000143),(1873,136904298971356),(1874,1098999269653364869),(1875,1121517267790217349),(1876,1333162805674975270),(1877,240186060320566857406815117332),(1878,65894242622850078675615876),(1879,9002898420463094104198),(1880,1387141674270367764),(1881,136904701649097),(1882,11363757329598631878676),(1883,77380587534779238151594005),(1884,1153043562142883990),(1885,29319845718422569682706454),(1886,29319845718422571293335581),(1889,1031427680908943508),(1890,14430150815),(1892,1031445275242733716),(1893,1013430876867518665),(1894,1153052361591742654),(1897,11363577188362316300317),(1899,9445872510598185975981),(1900,1031445275242733749),(1901,14647106643980540108804),(1904,110512261218452),(1905,262470492037476332790507159556),(1906,139103590645917),(1907,118209647952019),(1908,1153052361591603359),(1909,3579082721602243395592),(1911,990895282651840645),(1913,1107986125593895081),(1916,16980582615),(1918,1031441426616492201),(1921,127008023134415),(1922,37782658546659548664864797),(1923,102770058275970783923052564),(1925,11363649242107862130708),(1926,1121499673456427156),(1927,140751515803838),(1928,15101313232),(1930,562997787881807901),(1931,936859236700815493),(1932,106389051208812818512216095),(1933,136904298971344),(1934,127005875388591),(1935,1098994319703179412),(1936,116010960257179),(1937,140754200223925),(1938,15237573608719084118071),(1939,589386673542727774707744133008072867201028),(1941,1657393389731881008),(1942,9113547359708362563741),(1943,1153045210537910429),(1944,2040040),(1945,16712007861),(1946,12544348973408069525524),(1947,12987070831177568526409),(1949,120960574890117),(1950,8117526773515532419205),(1952,10920927384338698674184),(1954,120410550632592),(1957,1153058959534121150),(1958,1204360),(1959,1114133),(1963,13134568225872584286281),(1964,10671521939),(1965,999903582089371783),(1966,14295416979),(1967,118211795378312),(1969,7342533810797765787782),(1971,12282224776),(1973,118208171507848),(1976,1153045214095073481),(1980,8781690632659889864870),(1983,67797524066769768370557910805874589762),(1984,16980361399),(1985,1878069770868981796),(1986,9076843046387410583591),(1988,1010191111911895880212456988738),(1989,1026941673467609245),(1991,139103321890992),(1994,8449514108801221148808),(1996,59847953106111429574983815),(1998,119688268305299409180672066),(1999,75566940523911518000242838),(2002,12617964804669589348371),(2003,140754267390135),(2004,12101501001654193168391),(2008,111234678907652679683129385),(2009,8818557081615076704404),(2013,125906229543069),(2015,1603350193599184932),(2019,981897982156128310),(2024,105016045510818),(2025,140749636444322),(2026,140749300842653),(2027,140750106206370),(2028,981897982156013608),(2029,140748831080605),(2030,16979927202),(2037,123707206213794),(2038,123706400850077),(2039,6494042131301458346120),(2042,1657381293090275375),(2045,9445859000900963131591),(2048,92919404068999),(2052,2150145887743171664255145149112326),(2053,1153022121263513757),(2054,100616253898804),(2058,9150693046685531472004),(2059,1116979575516307485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b65a3854b172d 0xf843b387db1f49 0x13745d08aa907c6 0x11c2168f7f05da) (w 0x1f1c55089f51572 0x27140fd83fd0f7e 0xd1c2ca859102f2 0x13744bf89d3139a)) (q (w 0x250c4948699137a 0x2aec4cf832e82f3 0xc3a1a3c2ed044e 0xcbc68083470522) (w 0x89c19389d71576 0x11c21a3c2ed1252 0x2ae46b4825b003a 0x1f143e389fb0f5a))) (q (q (w 0x89c554830f0f7e 0x7626e82ed082a 0x96c12c82dd00dd 0x1e9c4fd88f480df) (w 0x3f4085810300de 0x24a41138347003a 0x250c1768179082a 0x22743ae401d89ba)) (q (w 0x1ea43d38a4b0ca6 0x28ec544434789ba 0xd1c12c83fd85aa 0x1cd409c8d010ebe) (w 0x25fc4e9801d103a 0x10544948227064e 0x26f44a182ed02f2 0x3aaa00ec4dd0d32)))) (q (q (q (w 0xeec07e88b506b6 0x1d341d181611cfa 0x18c0368893121a 0x3b6c1a383fd04ba) (w 0x274c40e81331a02 0x89c19389d712fe 0x1a644de82ed1252 0x28ec235434789ba)) (q (w 0x264c4eb81fb138a 0x7449481f9068e 0xf4a00ec94302f2 0x287c561417987d6) (w 0x7600e834793ae 0xd5417b834b1929 0x186450243558db2 0x27d43758b910622))) (q (q (w 0x1ffc099834b0eea 0x2cac08483911012 0x348c59d88b505fa 0xa646098cff074a) (w 0x250c1df83bb06b6 0x26f426e890d06aa 0x275c36c89290d32 0x1d3400e895b073a)) (q (w 0x155c1e1401d93ae 0x3f6c43a88b50e82 0x264c25d890d0da6 0x275c4e982031482) (w 0xd5634c89bd003a 0x80c1aa85e51399 0x764eb801d13a6 0x80e45e86bb18a1))))) (q (q (q (q (w 0xd5603c80710ff9 0x32041ff86bb1659 0x1b4410143d39792 0xff63508db48407) (w 0x2f421ffc6a51e3d 0x140c27e84df09c2 0x11260a98d4c885b 0x1bac1df82630695)) (q (w 0x323c3a6839d0dbe 0xdfc76b42638722 0x375c0fe8afa8697 0x4840b541fd8d2e) (w 0x13040ed85d088e3 0x19dc111860c89ff 0x152e2038d848447 0x18ba1fbc3f70a15))) (q (q (w 0x2b4c7ab460d8d4a 0x10141cf46198bea 0x18be1a281010b1e 0x194e0d4848b0349) (w 0x1a6621180871ec5 0x2bda375c6931611 0xb4a39ac4b3080e 0x15043a147778cfa)) (q (w 0x17e63a785f88f4b 0x1f6e1468b3b1641 0x3fb41d2c3a51825 0x83c32047fd8e9e) (w 0x6422fec5fd0c0a 0xe8c25741918cbe 0x119449544af829e 0x12a625489568cbf)))) (q (q (q (w 0x602449cc0516e9 0x3a320c0ce8d05f2 0x30244ec1a502ee 0x36c24084d1093e) (w 0x30605a807101c2 0x36e17d81131e19 0x8843ea87b10fd9 0x22f60848eb48fdb)) (q (w 0x11246ac5a31469 0xdec02248e596ea 0x2436380873c86f7 0x27d41e3492b8db6) (w 0x155c4d1494393da 0x30a44878fee928f 0xb945118352921f 0x7c04c49579a46))) (q (q (w 0x34e200fc2950326 0x45408b40998b72 0xfde2b783f6852b 0xbca4b3c1531141) (w 0xbdc66a42f385ea 0x4f43498eba85eb 0x165c4a5855b178a 0x25c64638335114e)) (q (w 0xd9c59586931619 0x15542e888211496 0x267e1ce8e3092ff 0x1e4a4dcc145022d) (w 0x744d147cf8f9e 0x16cc32f49c19362 0xbb41488f0a93a7 0x1b0431986e88523)))))) (q (q (q (q (q (w 0x27de2aa84fc8dd3 0x1c42496c92d0b91 0x16f437847c98f92 0x936163824c943b) (w 0x142a163c6a308a5 0x114e2a4870f1d02 0x78c2108845022d 0x288603b8116908b)) (q (w 0x31e2519c4fb02c6 0x28d251cc6dd0b66 0x15bc5344a4d8ac6 0x3624224811694ab) (w 0x395c08b4a699bfe 0x1b447578be894d7 0x44c0a48ee094e3 0x2a4651c8d909517))) (q (q (w 0x21a254ac08b1f29 0x45c17f81e309de 0x5542248aad18fa 0x2aa60a3811690d3) (w 0x146028804f0671 0x229a108c2111059 0x38a2556c5550ab6 0x118a558cebb03b2)) (q (w 0xc044de402b8056 0x26f62d1892a88c7 0x14922f2c74d0bc9 0x2ace202858f09b6) (w 0x114a461c8c31f8d 0x27b468c8c2d01fa 0xb1c5cf445383f6 0x34740e58948858f)))) (q (q (q (w 0x2ec00e84dd0aaa 0x2b0255ecc8112a2 0x152441c85e30fde 0x25245aa8d1d10f6) (w 0x5ac3ab8eb300c6 0x7432b84dd008a 0x253c64089510176 0x39823f7c0fd157a)) (q (w 0x35ec72b881905f6 0x25245aa8c451102 0x3f43f786c5173e 0x254405d801d0cae) (w 0x1fbe2f289111902 0x2af44a786d51bf9 0x258c75989489033 0x2064362804517b2))) (q (q (w 0x195c55e894f0fde 0x179448880bb003a 0x178a3f7cc8112a2 0xf042a482d519d2) (w 0xc4c34d835b0a02 0x20ec3ab87751e16 0x30b45ec887b10a2 0x112189c65703f6)) (q (w 0x256c48883131836 0x230a168c95105a2 0x1b9463286a5126a 0x395c0a487571832) (w 0x3f460d8ccf02ca 0x2d5400686e705a2 0x17943f7894d058e 0x2acc1c942d19902))))) (q (q (q (q (w 0x256a080c3450202 0xb444a781011df2 0x1fbc4a682c71292 0x32044a885e50daa) (w 0xb4470f894a85a3 0x165c37888be85a3 0x2ffc16843138b1e 0x7ec550888485a3)) (q (w 0x1b942a486888dcb 0x1b9603c81168d13 0xe921a5c39d0695 0x51c37243a58e9a) (w 0x1b960b2816b1cae 0x129655786970949 0x2142373cc7d022d 0x19c0fe47ef9a32))) (q (q (w 0xf6c5c488370882 0xf6c0fd84a483fb 0x2ec79a801c894b 0x160e2c181a49033) (w 0x20e63e288371f7d 0x2e0c5d1488587b6 0x26b40b580631f7e 0xbbc07e81030216)) (q (w 0x22164428f0b0d52 0x3c2a461c5911c41 0x35da49ac1fb1072 0x2abe32b89ed13fa) (w 0x2ace32b83671b35 0x213a55ec6c31d0d 0x1c624a1c8511286 0x26e40b249ff93fe)))) (q (q (q (w 0x4fc206851e9583 0x153437b8a449597 0x2b5e2de8156948b 0x195c2b0846918b1) (w 0x24dc27a826c88d3 0x2e8a136c657155e 0x1aa41778063135a 0x42c3d8877502d6)) (q (w 0x24d441d80fd0206 0x11417681fb10f6 0xf6c32b874d1e46 0x26cc4db891d130e) (w 0xb4419382c70252 0x225c7a044f59902 0x5ac49f806306b6 0x20ec07e87b10eea))) (q (q (w 0x225e0fd8fbf126a 0x225a557c153022d 0x33e425b4adb87b6 0x1a9425bc6d50b52) (w 0x13d43ab8c190d42 0x221227ac5e51e62 0xf6c17683270252 0x1144c3888583f6)) (q (w 0x1bb437986c50c5a 0x247464089b30e9a 0x179416886d5136e 0x1aa4177900895cb) (w 0x1f543ba87ed1aa2 0x4a443d89351076 0x7ec1768657064e 0x199c06c85e285df))))))) (q (q (q (q (q (q (w 0x3f54665815d011a 0x395c0b58f2f1a0a 0xc9c07e8d0702ca 0x1141768adb001a) (w 0x1d5c36a86ed0d8a 0x12206cceb305a2 0x3a8c2c785190926 0x182427e85490a9e)) (q (w 0x203442884dd131a 0xf8406c8bd9185a 0x2b6c4c2898d05de 0x1141768eb30cae) (w 0x1d5c36a86ed0d8a 0x328c43e40d985a2 0x5a445d8c8700c6 0xc34099813d06b6))) (q (q (w 0x1f343f487751282 0x344b189371012 0x1fa2249c3db05da 0x39f443e8ca304da) (w 0x245c1ed800d0eae 0x200c5fe426d9d66 0x9b4665808d1faa 0x59472b816b00c6)) (q (w 0x1f8c44d849301fa 0x36448b891b09ba 0xbb4759800d064e 0x1b5437686c5008a) (w 0x2b9427a82d10eae 0x2b1402240d98bca 0x19f44f3846084db 0x341be84939852)))) (q (q (q (w 0xb4417687e3115a 0x15dc269454f89ba 0x163c354ca350bc2 0x34145fe88cd1c0a) (w 0x153c1dd838b1e5e 0x11417687e3115a 0x18b437686a10d8a 0x1da44d388b109ba)) (q (w 0x13d416886d5001a 0x36606c8ae50eae 0x13d66298adf132d 0xeec5fe87370d51) (w 0x1aa63ab800d1852 0x26f40fb8df30bc5 0xcb4559838b0a92 0x1dd44fd883710e2))) (q (q (w 0x4f449f87bf0f8a 0x294445388c706ce 0x1a84682867d0d52 0x1b1402281fb05da) (w 0x1b5460489190dda 0xf1a354c2d10eae 0x1f343e989ed1646 0xe2c2c7813d140e)) (q (w 0x29442308739118e 0xf7c4ce87570daa 0x225c35086a905a2 0x1b1402282ed1232) (w 0x30244c182d10dda 0x26521e3c7570daa 0x1a8435283c7096e 0x1b5460486ed1332))))) (q (q (q (q (w 0x17943ab862d0c4e 0xcb466c8f40878f 0x19340b5813300c6 0x22ac3e687a90242) (w 0x257c1ad836708a6 0xf7e32b891d05da 0xf4c093820302d5 0x265c4d983df008a)) (q (w 0x36427a8627078e 0x3662f282d10daa 0x1b5406c8e2708c5 0xcb4179833081b3) (w 0x3b32179c3270252 0x22dc2f143c78cf6 0x2abc48243d38ae2 0x4544b383cc87bf))) (q (q (w 0x139c46b8abd1d4e 0x1fb46a880fe88c3 0xc9c09487d50eea 0x11207fc1fb05da) (w 0x26b4037446394e2 0x1ea402383e30206 0xbbc2dd836506be 0x195c0fd895f1ace)) (q (w 0x13742aa83270252 0x4a41b28704808f 0xbbe1858129864e 0xc2e1ef81491209) (w 0xf7e57086cb0fd1 0x12de63e829502c9 0xde46c48c9114d5 0x33ca27acac9023e)))) (q (q (q (w 0x14a47228405192e 0x223c03681db1dd6 0x247c25d8bfd0776 0x16ec14c84928b77) (w 0x3d44568fd505aa 0x1a8c0068101119a 0x1143508a1d0d4a 0x2b0c36a874d158a)) (q (w 0x124e06c85e51902 0x2ff416a8b8b0d1d 0xd9c42888a51faa 0x7ec4af8d1906b6) (w 0x344c4891716a2 0x1a3c16a8fd48b77 0x34641b38851114e 0x24640fd865712be))) (q (q (w 0x16ec25d84931332 0xb440068327058e 0x1b543a68ac5008a 0x3642f28c810bbe) (w 0x22243d8892e8927 0xd6c3478bfd10b2 0x195c4af84bb05aa 0x260c48c8fd503f6)) (q (w 0x124c2aa8aad1332 0x1d342ef8ac5008a 0xc9c16380d90daa 0x3464085e505a2) (w 0x5ac1aa8cd68927 0x59456c81490832 0x268c252874101fa 0x264c006854908c2)))))) (q (q (q (q (q (w 0x11464089c503f6 0x346a1aacef9068e 0x12943f480fd15b2 0x7ec4c987410d96) (w 0x177c4d14419938a 0x1141aa841908c3 0x32042498929068e 0xb441938ef9058e)) (q (w 0x3022163c0d90bca 0x1b5471389c11476 0x7f44364355858e 0xe4c2e985f50932) (w 0x155432b83db068a 0x3f445fb41fd8976 0x1d345fe441997fa 0x1a3c5828f408927))) (q (q (w 0x124c4448cbf00da 0x3448c895f06b6 0x195c2f280d90976 0x4f430f449986aa) (w 0x321c0fb45bb8b2e 0x11c53f45d38746 0x263406c82d11586 0x32044c485e5122e)) (q (w 0x177c70f89828bbf 0x72e0e582c7130a 0x246c4d581fd134d 0x153c2e988cc83fb) (w 0x11425d88c10b76 0x1d345618ac50d42 0xb4436a855503fa 0x320416380d90bca)))) (q (q (q (w 0x266206cc1cb001a 0x2b1460480450932 0x72c64086d50e9a 0x4a206cc35501b2) (w 0x1120e5c1030216 0x35ec56041fd9e1a 0x30e46b342c79c82 0xb462aa865713fa)) (q (w 0x13242618c4d158d 0x109464e845086ab 0x260048eac8933 0x241c09787fb1e3d) (w 0x153e007864a825f 0x159e2bb86670ace 0x2be22a7c0130a9d 0x21aa2ddc67b0b72))) (q (q (w 0x27e42a545d39696 0x222efc595080e 0x14e42a74009801e 0x1d1435f80c30e42) (w 0x16042a7400f8df6 0x15ec2a740c38ada 0x13242a7456d8ad2 0x1dd4177832e8b03)) (q (w 0x3f5a177c2ed0faa 0x168c2a745e58e9a 0x1a467e85668beb 0x3fec306461f8e96) (w 0x16a4306c6a1073e 0x116c2508c3a8c4f 0x18b632f83570e72 0x1e4451285351961))))) (q (q (q (q (w 0x2bc3c987991082 0x2d82057c13d0bce 0x2bc443808504ca 0xe2c4f3828f054a) (w 0x163c2d185e5077e 0x231431389850c5a 0x341c4a483e116c6 0xa041b3885b14a2)) (q (w 0x1b144178a7f0ac2 0x389c43083010d42 0x179c4c6895d01b2 0x347f688a516b2) (w 0x1b4c3a58c091306 0x314c31c86351312 0xc3427b8718815f 0x212455089fd1266))) (q (q (w 0x13e2132c65713fa 0x18fa152c4dd0aaa 0x36437986ed0d82 0x2ec5fc801c8603) (w 0x10cc36983008bcb 0x18e60a68e728c6b 0x1432325c6dd0cbd 0x1bf42b486c90a8e)) (q (w 0x15a61bc80448a8f 0x1bc231ac7570c69 0x178423e8fd90a7a 0x18d448b8df70bba) (w 0x197a29ec5b10eae 0x168e06c86d30b46 0x18d636987570601 0xd9c084838b17b9)))) (q (q (q (w 0x110c44d81f70cbf 0x22ec3ab891b0c3e 0x386448c86d30a7a 0x218436280450d42) (w 0x16a41ab453d8c6a 0x199e35286a11a92 0x199c29e899f1221 0x1b4c31a80d910c2)) (q (w 0x29e4077453d8eae 0x1d5c29e89290d7e 0x19741f340ef9c32 0x1c4c544453d8cae) (w 0xc72351c3a30e9a 0x396218ec21306ee 0x1aa6564811f1922 0x17bc0ec8e411175))) (q (q (w 0x226c0ee887d1af6 0x3bc48e80db0d52 0x35ec08985ee81b7 0x22ec43e82c71c82) (w 0xde444d81d903ba 0x36e077891d01b6 0x21f43a682e11fa9 0x1fcc0a288bb03b6)) (q (w 0x226c0b288d91852 0x1dbc07e8e5701ea 0x155406d804506b6 0x2f42170c0ef123a) (w 0xbb420a80e90b22 0x244426e85df0786 0x22ec0a7814d1236 0x245c43e8b8b03b6)))))))) (q (q (q (q (q (q (q (w 0x18c170808100f2 0x40c0b2816b0266 0x248c1ad876f01fa 0x1142aa80d91242) (w 0xb86077891d01b6 0x76c45d81c50bb5 0x1e4014887d034a 0x247408e8c7d02d6)) (q (w 0x1d3474441c581de 0x236426e859f0b1e 0x38040b280fd0aaa 0x3d444d82e1038a) (w 0x3bc48e80db008a 0x163c26d859e86f3 0x246c36b8da50a56 0x14c07e855506f2))) (q (q (w 0x5a40b28111022e 0x226c17081c51c02 0x247406d804501ea 0x2a4c48b84bb01de) (w 0x38040b28111022e 0x3d444d82e1038a 0x3bc48e80db008a 0x76c249887c80a7)) (q (w 0x236417080531176 0x124a029c0ef123a 0x2e4c0b540db91b2 0x10640438045038b) (w 0xd6c3a686d30602 0x24742aa88d901b6 0xd7c19b40db81de 0x299440b85ab04ca)))) (q (q (q (w 0x2b1448f80450cae 0x1d3436983010dd2 0x1dd406c89211226 0x215441089fd1056) (w 0x155402985d1104a 0x21f426080ef123a 0x14e077891d01b6 0x14e0298e1f1231)) (q (w 0x2d0a06dcc030089 0x24a2077c3e30402 0x2be2029c0531c6a 0x1b742dc89f3094e) (w 0x12d42ca85c68403 0xb86204849a84cb 0x2b5219bce930859 0x46c02243798242))) (q (q (w 0x6c60d8832c8237 0x3e7a029c053124d 0x16fc05e44098b7e 0x1a84359850e817b) (w 0x106620c80448937 0x25b2253c6a1108d 0xfbc38445ab8836 0x47e08f80448bb7)) (q (w 0x105a2f7cd110089 0x11220bc4650b66 0x17ec73042fb85f6 0x142c09783ff0dde) (w 0x1b0c28686bb0d5a 0x17ee3508d02825f 0x3f721fbc12507ed 0x16c475c46a991de))))) (q (q (q (q (w 0x7bc3a784aa8d7f 0x20244388b4e8957 0x81610280448d87 0x112365cb490089) (w 0x277402243218642 0xc7e18f80448dab 0x1121b5c36b0089 0x49c022437786ee)) (q (w 0xc6e18d8044824f 0x4c2376c9df0089 0x44c02241318606 0x48e09180448227) (w 0x112362c6c50089 0x1b3c02246d18da2 0xbde17b80448d9f 0x1121c4c3030711))) (q (q (w 0xbe40224315862a 0x836106804485f3 0x112109c2130089 0xc0c10c4217842e) (w 0x876181821c8433 0x11218cc3190089 0x2d5c02246ef943e 0xdc61b880448dfb)) (q (w 0x3da382cb150089 0x218c02240f78606 0x1c4e64a80448e13 0x11239bcc910089) (w 0x310c02247419492 0x1d2e65580448e8b 0x1121c2c3850089 0x314402247699936)))) (q (q (q (w 0x1e4e66280448f23 0x1123f9cbf70089 0x329c02247fb9942 0x20be1818cec902f) (w 0x112423cbc30089 0x238c02248499a12 0x21ee6c6804490c7 0x11243eca9b0089)) (q (w 0x28bc022488f9426 0x226e6128044912f 0x112458cc850089 0x345c02248b799ba) (w 0x23166ff80449177 0x11246bced90089 0x3abc02248d99d86 0x2416773804491c7))) (q (q (w 0x112483cf230089 0xc0c151491199aa 0x23b647680448547 0x1120c1c1830089) (w 0x3ccc02249139b12 0x24661818d5a922f 0x11248ecd5f0089 0x3e3c02246238c46)) (q (w 0x248665b8044923f 0x112491cf8b0089 0x28fc02249299f66 0x24ce7dd8044925f) (w 0x11249acfeb0089 0xc9402249379fa6 0x25065438044864b 0x1124aeca810089)))))) (q (q (q (q (q (w 0xc0c68343ad875a 0x193e327804492c7 0x112215c42b0089 0x1634022496d9432) (w 0x262664c80448b1b 0x11229dc53b0089 0xc0c61e48fb91f6 0x268e73080449327)) (q (w 0xa9a2afc55f0089 0xe402242a78606 0x237e46f80448073 0x112405c80b0089) (w 0xff40224347868e 0xffe1ff804487fb 0x112416c82d0089 0x80c02249dd959e))) (q (q (w 0xbd617a80448407 0x1124efca690089 0x224c02241818302 0x84610880449127) (w 0x1124f9ca8b0089 0x13d402249f9952a 0xb1e163804489eb 0x112168c2d10089)) (q (w 0xc0c2ed431d863a 0x11609780448607 0x4be4d080d91335 0x4a22edc2ed1da5) (w 0x246472b412983f2 0xefc75481609233 0xe341c787b89337 0x43b2878f0286)))) (q (q (q (w 0x974637843e8003 0x1d9608e81ce8287 0x15ae2b5857d0a9d 0x2c0459e800f0e79) (w 0x1d4c47986d30df6 0xe743a789e2801f 0x3643b9457d8b5a 0x26bc4cf875714fa)) (q (w 0x130c2c04753934a 0x3463c080d08987 0x22ec18d85491d21 0x16041ad8b128b03) (w 0x16c08b45818cae 0x1b5419d86ed01e2 0x3436f894105ee 0x26bc0ac897c8ee7))) (q (q (w 0xdc400a87730dda 0x1b5419d823100b6 0x3436f894105ee 0x14fc0c34159939e) (w 0x4241b38bdc8677 0x130c6de864a86e3 0x178a36ac5a90bc2 0x3dc42a28c65156a)) (q (w 0x144424486048a8b 0x1bb61fa86bb062a 0x1dce25884c11ae1 0x13043b983951121) (w 0x16044e143959212 0x3c5c4224581823e 0x82c39147738842 0x1e3e48489d71476))))) (q (q (q (q (w 0x76c16e8dbf0cae 0x21162de8c8a8f73 0x1ee42c7882d0615 0x7ec1ad884511a6) (w 0x27f468c871903e6 0x1e3c32b868f10a2 0x1ee621082dd1212 0x18c47bc8c970e85)) (q (w 0x1acc293841d0cf6 0x108437085250d6e 0x17ac36d8898908b 0x35fc5698e0e9133) (w 0x4944c986049177 0x2506284850b0d6e 0x130a433c12510cd 0x192a4c9cf3d1846))) (q (q (w 0x16866de85a10e9e 0x297c34f874f0ccd 0x16842a7464b89ce 0x192e32585a19d96) (w 0x3ac226804f022d 0x192c29984211326 0xfa452a8a5f0d3e 0x3ae27385a10992)) (q (w 0x158c00981490a59 0xaa009c0eb0ade 0xae283844d1b4a 0xac28783f1155d) (w 0x240c29685a7073e 0x139c006854f0986 0x4c075856f0ac6 0x7605d801c8027)))) (q (q (q (w 0xae34f86af0641 0xcbc195860f0001 0x12a075c69b09c2 0x1dec00f4321939e) (w 0x36fc069875f148a 0x76c16e840d1966 0x5ac44880631632 0x42c08182a50dca)) (q (w 0xe43c08a4b15e6 0x20ac410882301fa 0x270c2e3859f1396 0x13741a284bb01d2) (w 0x742aa897b139e 0x7e2cb8321124e 0x7c4dd89091ba1 0x4cc50287e28073))) (q (q (w 0xefc1dd82991172 0x272c371839d1216 0x1ffc4fa890913b2 0x26ec26e8ceb0e9e) (w 0x7401c88b3003e 0xe743c18fa68073 0x24243a780390b1e 0xe4201cc01f1376)) (q (w 0xe417b8623122a 0x158449188b28073 0x12c68e83218a92 0x270c4e7801d09ba) (w 0x374423488b28097 0xe44e1804b1212 0x7c4dd801d09ba 0x1de44be401f92b2))))))) (q (q (q (q (q (q (w 0x394c0b0403982aa 0x22446988d568097 0x19fc01c434584fe 0xe40aa8c7c8073) (w 0xd2e3a4834a8073 0xe7e5508a4b1e0d 0x7c4ac8039135d 0xe60da8b1c803f)) (q (w 0x6d6112813b065d 0xe61768039065d 0x5be09a816f0ed5 0x116c232858b04ad) (w 0x7bc23e8a34844b 0x53c6f543e98b52 0x39521f8cbcb0a5e 0x44422e450780ee))) (q (q (w 0x49c72b452d823a 0x14ce015826c8a5f 0x22a22c5c5e71e09 0x2bc7f683db0502) (w 0x3644d485e711e6 0x4022140ce351362 0xa44331838d071e 0x279455d85a5036a)) (q (w 0x294446482811236 0x1a844d882ed132a 0x2b0c71a826d1812 0x1d4c3ab894d0da6) (w 0x26a44b289ab134e 0x2ef44d785c301b2 0x195c30c4281935e 0x134416145a18aaa)))) (q (q (q (w 0x26c501846508be 0x14001811d0c72 0x13462d0899488bf 0x26122d0c74d135d) (w 0x16845208c0909a2 0x3644d48c7f134e 0x13464d78281134a 0x26bc2688e271361)) (q (w 0x16860ee897e89a3 0x13422d3cccb18f9 0x2742268c9af0da6 0x1ba44c2460f8c8a) (w 0x18cc0464619935e 0x395c2998863005a 0x1abc37986c502d6 0x1b14561426d84da))) (q (q (w 0x265231cc9af0a67 0x3aa325c9af1c3e 0x13f400d81f50d2e 0x20fc55c825d04b2) (w 0xe7c3e387cd0f52 0xeec16a835b061a 0x25944d5874d077e 0x89c14089a50aae)) (q (w 0x246c31c810905da 0x3644d4864b09a2 0x3c4d8401b935e 0x2a84186835b06ce) (w 0x6c1c582870f9a 0x4241768291134e 0x134448d86390c96 0x3e4d780d91352))))) (q (q (q (q (w 0x1344007899f1299 0x23cc7ea400f935e 0x26c200dc00f1152 0xe0426086f514de) (w 0x163c44581f706b6 0xe8c7448e7d0776 0x1b43d540eb91e6 0xabc2aa89a70c32)) (q (w 0x3644d4891b044e 0x76c260801b05aa 0x30244ca80eb1192 0x134400788a90da6) (w 0x3ae14089a5135e 0x124a0fac3731821 0x26c4075888b1006 0x26bc479801b03ea))) (q (q (w 0x26bc3a6800f1152 0x3ae36c83a48037 0x23cc268800f1152 0x15947ea41f5935e) (w 0x47c17c831b0e9a 0x6c36286cb0ad2 0x3c45481f5129a 0x266a007c8f3135e)) (q (w 0xac0fb401b8266 0xbec18f41f587fa 0xe960908184873f 0x85430282a90079) (w 0x107c191816a842b 0xfbc6ee887f089a 0xd9c4ad42a9801a 0xaa421d4493913e)))) (q (q (q (w 0xfbc22a844d0c52 0x3774006887f09ce 0x19dc16d88a28553 0x1dd442a86870d1e) (w 0x100438c887110da 0x1a446a242db939e 0xbb43b68a37107e 0xe442ad836712b2)) (q (w 0xb6c32a860503e6 0x22cc4e583670ab6 0xfc49389d71376 0x49415183d10c66) (w 0x1aec1f786cd01fa 0xaa41aa84b10d6e 0xa8e6ee84e9001a 0x2eaa21dc47d0b11))) (q (q (w 0x7642cb84d194ae 0x156c1b3880111a6 0x1a4429a8c568acb 0xbb43b68a37107e) (w 0xe442ad836712b2 0x1954208860503e6 0x18a44e582db0546 0x22cc1b3855b0aca)) (q (w 0x18cc49389d71376 0x10041f786cd0606 0x3c25886b70d76 0xfc76480fd09ce) (w 0xd5421d8f3b07a2 0x346ee84e90552 0x82423f86708547 0xfbc3668649149e)))))) (q (q (q (q (q (w 0xa8a104c2a90d6e 0x3774006887f08e2 0xb5c7fa42098412 0xd9c2ad876c8547) (w 0x11fc24e800885b7 0x1b3431b8a4f08a2 0x21fc27486b707de 0xc0e1548ddd001a)) (q (w 0x15b423f894101f1 0x13a435986cd0012 0x127c35680c681f3 0xfbc10480f90942) (w 0x3e61818ddd0552 0x127c06389330875 0x235c23e80090942 0x13a4154835501f2))) (q (q (w 0x377400686ad0d76 0x3e61ad8d6c818f 0x15442b78c4d12ed 0x45c03b88f107de) (w 0x1b3406384d91bba 0x113402c81a08413 0xaa63148df88343 0x11342b685390875)) (q (w 0x54c21185ab0a4e 0x2b7426a430380ee 0x23fc23e835580ba 0x18dc1d78efd08a2) (w 0x45c104830300ee 0x23c436684d91bba 0xebe1f780c7074a 0x45c104849d06a9)))) (q (q (q (w 0x11f436684d91bba 0x2b721aac0c711e2 0x15b426a89d70aca 0x22cc4dd847d0962) (w 0x176466982468877 0xa8c07c8094893b 0x209432a879710aa 0x165c2e68dbf1056)) (q (w 0x3e60ee82dd139e 0x234c400849d00c1 0x128c44886fb01f2 0x131424f88ff0942) (w 0x22cc493843b0922 0x114431989bb1396 0x1d1420084b106aa 0xaa42a4818501fa))) (q (q (w 0x824181800f00ee 0x1b3426c8ddd022e 0xfbc06383a511e2 0x208473140f9875e) (w 0x68416d88910553 0x275c03b854901fa 0x107c4dd88b30ada 0x3e422a844d0c66)) (q (w 0x377408b80770412 0x13641d283ef0e8a 0x31c47881850d9a 0x13ac2748008818f) (w 0x3e63558d968013 0xbdc48e823d0f65 0x6863308f10830b 0x1462181c6291131))))) (q (q (q (q (w 0x10444fa883d17e6 0x65a1aac5950cea 0x10c3b343a5944e 0x85e10b882c8087) (w 0x160a1d7cf150039 0xfbe2c380350906 0x8a208cd2f0859 0x137452589fd08e6)) (q (w 0x21841834023803a 0x10cc2e181e506e6 0xa0605d8280883f 0x10b64c88e79135d) (w 0x1aa221dc7551d3d 0xb3a228c1e50502 0x10ec0f2837310c2 0x11565f686868877))) (q (q (w 0x343aa83731485 0x794140842703ca 0x1afc46343738876 0x14c40e8133027a) (w 0x339c176875508a2 0x4bc20f8983001a 0x794140899506e6 0x338408a80b688a3)) (q (w 0x2b42a780091a46 0x178c43388f909a6 0xe04673845107a6 0xa04213837306de) (w 0x1d5421d800d03ca 0x49c53340ad883e 0x247c19283bb070a 0x1d540f2828104fa)))) (q (q (q (w 0x153a056c0ad06f6 0x28440b240b78cca 0x298c4c8427d8f22 0x34dc390428182a6) (w 0x165c2cf43258e3e 0x17fa1b9c4dd0aaa 0x16621c2c605088e 0x6402143d38dee)) (q (w 0x4ba00cc441086e 0x182406c89d70aaa 0x2ab44a388b48087 0xfbe1f781ac883f) (w 0x109e22d84650b09 0x15a41b5833b1209 0x1b444c488e3079a 0x49c72e874b11da))) (q (q (w 0x8b61168ee28677 0x14a1e6c74d120d 0x48c0b5427784ee 0x3c1e689ba8877) (w 0x1d3c44d873c888f 0xb41fe802b0b52 0x1c091844702d6 0x244c08b4007801e)) (q (w 0x11ce2b4831a88a3 0x1e007800708a1 0x35b2228c6dd1219 0x12261bd88970912) (w 0x1216242847f0899 0x14a244ca7b0911 0x36920adc88d02b6 0x54c22381690b52))))))))) (q (q (q (q (q (q (q (q (w 0x45a003c00f000e 0x80c19d44478246 0x11ce08f84728677 0x12760aa839d10f5) (w 0x752108c3770421 0xece05a80c10766 0x118e093852f08c5 0x27ba262c9e7076d)) (q (w 0x111c77044d582a6 0x155c452444793e6 0x1d408b452f9306 0xecc458453998fa) (w 0xeec17c8a9e8767 0x244c4be45518782 0x44c1cf45658892 0x2644542852a873f))) (q (q (w 0x160e4be81531212 0x16260a4815312f9 0x26421efc3db07bd 0xbe41ac45658aca) (w 0x21dc6f387428b33 0x1b7446287930d6a 0x26422d5c1230006 0x1d2c4d083db13be)) (q (w 0x21ac41a8e8507aa 0x16ac4e186570e32 0x279c1bd834706b6 0xf341bb89091396) (w 0x13bc72783ce8b57 0x16ac2c48a0d0a4e 0x15a4459855b1212 0xf3e1bd8347079a)))) (q (q (q (w 0x5a4649804d05a5 0x11b22d5c3b50e62 0x16ac654873b1c9a 0x239436e858908ba) (w 0x264484837713ce 0x16f40c38905079a 0xf3c2d9836b0ad2 0xed439882d28bb3)) (q (w 0x92c1fe80c503ee 0x239403f802d00f2 0x48c001837713ce 0x16e42ec812302d6) (w 0x127436e83cf0b7a 0x123a062c3cd1212 0x12f426b87dd0caa 0xa444885871322))) (q (q (w 0x1e419d8081005e 0x156c1ad85c30876 0x76404c837b068e 0x15a445985bd11a6) (w 0x3d2a014c003079a 0x117445085ab0d66 0x61c48280290b12 0x15a42de85b30132)) (q (w 0x19f41bb89e706d6 0xf3448488e5018a 0x1a8435a87908053 0x19f4014830b0e86) (w 0x279c47286dd018a 0x1c1e6890906ee 0xecc4484029801e 0x163c0ec81dd11a6))))) (q (q (q (q (w 0x170c1c38ab7005f 0x47c45980fd1212 0x27f45b78768818b 0xbc2e8424b9496) (w 0x12ec48485c31e6e 0x225c1a3402f9166 0xc2a169c5490aaa 0x2644f38c410422)) (q (w 0x225c2448d3b084e 0x24241a386ef1476 0xcee27a8463079a 0xc6c3fd8c2f0189) (w 0x4044e182130cd2 0x118c4d084330976 0xe7c108897d0b12 0x91c3dc89c2870f))) (q (q (w 0xc74260806100a6 0x1aec44880c90856 0x1dc56e8a85090a 0x2641c389910b06) (w 0xe1c47340618b72 0x8444be84290502 0x16f403040c9873e 0x16244be8a390192)) (q (w 0x127436e827b0422 0x13d438385871212 0x118c4d082d30676 0x1c00785c3079a) (w 0x1592030c029073e 0x3260078003079a 0x31465288d900a5 0x14a2062c4bb0866)))) (q (q (q (w 0x59c18f80630d76 0xf5424786550496 0x224426b80a9018a 0x20844118af3124a) (w 0x12ec080802f1386 0xc0a980c90866 0xcec38385870dba 0x76404c80610b86)) (q (w 0x13d445985bd11a6 0xa423189a105a6 0x2a600783cd000e 0x359c24788211b41) (w 0xec4e1866d03e6 0x117410b882d0066 0x26446981d90152 0x22cc484858f0b7a))) (q (q (w 0xcec27a87070b0e 0xf3423189a105a6 0xe7c003800f0b86 0x5aa030c0610052) (w 0x31609180a98e6e 0x59c4108a4b0ed1 0x369426d8a85005e 0x25f450685270502)) (q (w 0x13d4484839f00c2 0x170c19d80c50b12 0xa423189a105a6 0x18600783cd000e) (w 0x241418d8da9030d 0x160c21184470226 0x14ac4e1862f1322 0x18435286cf141e)))))) (q (q (q (q (q (w 0x1b7406285891472 0x118c4d0833b09ea 0x1c2e18029079a 0xa9400e4007801e) (w 0x256407e83ac8053 0x13742cb8ebd1b96 0x1912030c1d9000e 0x274425c886f06d2)) (q (w 0x2ae441e86f70df2 0x20645b88b6d0b3e 0x5c4be40c589ba 0x2644047809700e6) (w 0x171425d877d032a 0x1a3c25884b91a4a 0x34c42cc816d02fa 0x1bd41ad83b705aa))) (q (q (w 0x25ec4e78b6d0e32 0x234c1d1859109ba 0x215440487970b2e 0x2ae44378369100a) (w 0x292c4108e631122 0x34fa039c0071032 0xe7c10b897d1002 0x270c15586cf11ca)) (q (w 0x2244039865708ce 0x208443783611cc6 0x242440c8a4b1572 0x16542c8858f12f6) (w 0x1c2cb88d30746 0x47c72b897c80e7 0x25e367895d042e 0x1b6c2f582410c49)))) (q (q (q (w 0x101420586731396 0x156c0ee8eeb1c8a 0x25c16e806d1166 0xb7c11940c98982) (w 0x25f40648053041a 0x1c3678217073e 0x1a3c08d87ee8193 0x86c01d82dd0006)) (q (w 0xc6c02986bb03e6 0x268453981830c9e 0x3244e186571182 0x224426085c3000e) (w 0x32648489e711fa 0xb4401d858d1341 0x92a08dc123105a 0xc6c4598a730ab6))) (q (q (w 0x214408d821b08e6 0x130412782dd0d1e 0x268208dc9c30cae 0x46c0298183002a) (w 0x46e2e18007139e 0x292c0a5876902c1 0x398c030882111a6 0xb4c26e80771166)) (q (w 0xe7c4d0897d012e 0x46c3678217018e 0x23f444880c91322 0x2424146800713ce) (w 0x3af46c588d28193 0x21f44ac80971166 0x1b3c1cf897d000e 0x1cc4594097842e))))) (q (q (q (q (w 0x155407e811f0b3e 0x91a08dc00709ba 0x1cbc0bc8bcb0c26 0x75447384f11f32) (w 0x2d420282f906b2 0x2cec0a58181017a 0x23f44698b35051a 0x157c03080730832)) (q (w 0x13044fa889113ce 0x1da408d88b30ffe 0x145404b80fd023e 0x13742aa890913f2) (w 0x1dc00380c71342 0x85c367839f12fa 0x34c403588d280c3 0x46c4ac84c11d7a))) (q (q (w 0x11cc18d86fd1166 0x1374030827f0426 0x1b3c06389a10aaa 0x52c4ba4061800e) (w 0x2a47ac8a6a80d7 0x1c4c0998eba812f 0x155426e8ebd12b2 0x20344f040a9803a)) (q (w 0x1c4c0ac81330b02 0x13120a9c007003a 0x1604448820505ce 0x343c712880d03b6) (w 0x7cc0a98959027a 0x22cc2cb855509ba 0x7418f86cf0152 0x24844dd809711a6)))) (q (q (q (w 0x7f4003831b03d6 0x212402a8db08153 0x171c0b289910962 0x207c4488d311e6e) (w 0x165c71289f503b6 0x1554469813d1a1e 0x1d344dd809712b2 0x7ac49085150aba)) (q (w 0x1c26e801d0636 0x2a605482f705f2 0x22cc46985551d79 0x137400e89bb12b2) (w 0xa3463583b882a7 0x154418d415993ce 0x346441085ca82cf 0x1c2cb81d90ab6))) (q (q (w 0x5e64e186571376 0x22cc0d2818b1245 0xc6c0f98d0b02f2 0x25e0c1809711a6) (w 0x28ec04b82130191 0x35644dd89a102ce 0x7ac49082f905f6 0x268204bc0a90636)) (q (w 0x2a404b81fd0c9e 0x265c2cb88c6812f 0x5ac01681168153 0x2e9c197402d9cae) (w 0x101418189cb044e 0x27f44fd89f50a42 0x7cc12f87a90f4e 0xefc0fa858f1a86))))))) (q (q (q (q (q (q (w 0xe843a789290e7e 0x224426e856105ba 0x1c45989591342 0xdec1a3856906b6) (w 0x5ac043806300a6 0x223c00688e50266 0x231404b8165022e 0x9b2064cbd51cae)) (q (w 0x5ac04380c90eae 0x4420c40c997aa 0x395c003851502ba 0x2682008c2c702ca) (w 0x395c04641678a66 0x27820bcc16b0406 0xb542c7825f176a 0x1b41df873f03e6))) (q (q (w 0x4f41d0892903ea 0x26444ac889111ca 0x25c0b3890911a6 0x5e4003853300a6) (w 0x3ba2008c0c90022 0x23945118cdb058a 0x25c00883771212 0x52008c74f0a66)) (q (w 0x3449a40c9939e 0x125c52940118022 0x2dec7228b0d18ae 0x13040ee873f0b1e) (w 0x2a2444882d5058a 0x22cc0a98aad1162 0x23944f382ab1376 0x15a41ad8401001a)))) (q (q (q (w 0xd1c26e84f306ee 0x25c003853306f6 0x262447741798022 0x60609e8e5a82fb) (w 0x252c05488c7155a 0x15a41ad8007132e 0xffa054c37b068e 0x1b44285850d1bde)) (q (w 0xddc4f383be830f 0x62e04b817902fa 0x234c133855b0301 0xd6c4dd89591166) (w 0x1c1bd83470ad2 0x22ac0eb888c8303 0x6020cac2671196 0x15a40ca80a901b6))) (q (q (w 0xdac4b48d230022 0x62c162873f0b1e 0x5e40be89e711ca 0x327a054c09706ee) (w 0x6062ad871904ca 0x391458c8497193d 0x195c4e180c71322 0x208c4fe8af30e32)) (q (w 0x13040ee85af1042 0x26ec45988910ab6 0x15a41ad840101b6 0xaac008837b068e) (w 0x25a4691805305aa 0xb1439f858f06d6 0x5f44f388e50316 0x9f404b837702f2))))) (q (q (q (q (w 0xc5418c80a9035e 0x62c4b48d2303ea 0xddc0bc817d13ce 0x26ea054c09706d6) (w 0x36e05480110e9a 0x165c09e855b1561 0x1d3446989591166 0xd1c2b4835b000e)) (q (w 0x36c04b80a906f6 0x15240228aac81b7 0x59440589b8808b 0x1f720bcc0db2002) (w 0x16542608b0d18ae 0xb1c44881dd1c4a 0x59415584010266 0x137448488b311ca))) (q (q (w 0x2ab400380db06b6 0x25c2b4837b068e 0x17dc4d1417d9342 0x1d1440b86b90076) (w 0x5f436881790d6e 0x754790872a8077 0x62e36d80bf039a 0x2e244fe88250301)) (q (w 0x272c2058b5d0fd2 0x20040b080630316 0x100406387931322 0x22cc15586d10a2a) (w 0x62c3c8821a8317 0x62e368835b062a 0x3a64321812d1395 0x224434288df0182)))) (q (q (q (w 0x21bc41e88271cc6 0x270c32b871910ca 0x14c0d7835b0a2a 0x434459855b12b2) (w 0xec0c5802b07fa 0x2a41da83b102f2 0xddc1b5837b068e 0x262447280070ad2)) (q (w 0x36c04b801102fa 0x17fc6e386408057 0x31c37688fb100e 0x62c1fe89110056) (w 0xddc2b480070076 0xec41bd834706d6 0x262447286d102f2 0x2a404b80db02fa))) (q (q (w 0x2a2015c0a90e9a 0x4401589bb0e9a 0x26ec36282628023 0xae00882f711ee) (w 0xee008802d0e09 0x4cc0a68ebb11a5 0x1c00884dd02c2 0x20404b85691166)) (q (w 0x272c4e187511322 0x2ab400380050076 0x15a41bd83470056 0x25c80688e51e3a) (w 0xae029801105ee 0x268c34f86c52029 0xbdc04b83770056 0xeb4008402b8022)))))) (q (q (q (q (q (w 0x17bc45b8aa88077 0x330c01586230076 0x4404b8377201a 0xee19a89a08057) (w 0x1a7c36c89dd1229 0xec0158ef30732 0xbdc04b900d11ca 0x165c28f402b8022)) (q (w 0x1c4c3a0813311a6 0xee17b800704c6 0x1162ad80451165 0x4cc10f8a3d1385) (w 0x1a4c3898c8f075a 0x2a600882f7000e 0x1c5443289f50075 0x1b444c4835b0152))) (q (q (w 0xac0c180450022 0x25c2b4837b068e 0xb201dc0070816 0x330c17a85ef028e) (w 0x25c1bb802b1312 0x23fc30a402d8022 0x37bc29d8863030a 0x2644063896d030e)) (q (w 0x15a41bd80070a2a 0x330c17a81830da2 0x26244728f1d06ee 0x4417b80970056) (w 0xec4e54045805a 0x26244728f1d005a 0x4417b80970056 0xae01689bb008a)))) (q (q (q (w 0x3c743a78937125d 0xbdc04b900d11ca 0x2182008c0110056 0x682015ca730d8a) (w 0x1fec302838507d6 0xeec1e08397153e 0x1c444e1835b0caa 0xb63a78bc70e2a)) (q (w 0x19d41988cb90129 0x27243ea87970cee 0x940df403b90e2 0x5bc28082590446) (w 0x1f4c52587ad1086 0x1a4419787cd0fa2 0xd841b4802d0d2a 0x234c2b08227139e))) (q (q (w 0x313c4c8803b05e2 0x158416e88d3027a 0x273c44882f1044e 0x100443089591166) (w 0xfc00e84dd01fa 0x48c08981170abe 0x19449b80530832 0x1c3a78011023e)) (q (w 0x4f43e78330804b 0x234c1c5822708de 0x2244190858f0cc2 0x7dc4ac88b3139e) (w 0x1b14367835714a2 0x894012869f0d42 0x49c08f80fd0802 0x1c05d801d0c12))))) (q (q (q (q (w 0x48c08981170abe 0x24dc02984190022 0x2022012c0650e9e 0x94015402d96b6) (w 0x224c03040258022 0x224432b84191386 0x1cc25884c1018a 0x2564556811b044e)) (q (w 0x10040a989bb1166 0x49c08f80fd000e 0x14cc03b802500ca 0x48c08981170abe) (w 0x442998a730022 0xd5c38488468057 0x1bec24484271026 0xd1c1bd8749112e))) (q (q (w 0x1824093811f0056 0x14c008802500ca 0x1c29980c88057 0x14cc539402b8056) (w 0x42015c0110056 0x107c775403b94e6 0x18fc0ee806d0e12 0x106449b888900a6)) (q (w 0x102c01d874d122e 0x1c3c6899714da 0x18240088127023e 0xee015802500ca) (w 0x2c6445b87f31101 0x5476d80531a6a 0xf5c1ee88330fea 0xd545c488550b22)))) (q (q (q (w 0x3a41e18c4f06e6 0x2ab425d87ff100a 0x102c00e84dd1032 0x2014600888c808b) (w 0x542f2841900a6 0x102c02289b71156 0x49c08f80fd0802 0x94003803b00ca)) (q (w 0x440918113022e 0x292c1548886802b 0x261c2978c070832 0x47c07e80151262) (w 0x740328011024e 0x1c015803b09ba 0x264200ac74d004a 0x25f2022c0150056))) (q (q (w 0x20846278133005e 0x3f440c8aad1496 0x44c093811f0246 0xac01d801d0022) (w 0x26ec0228015000e 0x14a00ac025002a 0x2004017402580ea 0x157c4ac8d0f11a6)) (q (w 0x1584089812312fa 0x292c41087ff13ea 0x7407e89910bca 0x1c008811f1166) (w 0xbe17b81f08057 0x18040a186551771 0x270c0f986cf0bd6 0x1b41ea83db04be)))))))) (q (q (q (q (q (q (w 0x224416e84bf194a 0x26ec3a786db0832 0x1ec45c488550056 0x26442f28809100a) (w 0x2424064805301fa 0x272c008811f1166 0x178a015c015000e 0xf8c280403b8f6e)) (q (w 0x21443ea8a4b05e6 0x279c345828f10b2 0x33ec49586730716 0x12c426484c312d6) (w 0x270c16e86570076 0x106409983031122 0x1d3c6498169044a 0x137405d812701fa))) (q (q (w 0x273c48480c900a6 0x7408f88b30ac2 0x109403b802f12b2 0x44c091897d0056) (w 0x1c4e586db0022 0x63c29b402f802a 0x260402486f707a6 0x27d443784b9096a)) (q (w 0x2ae452e811b00e6 0xbc4dd88190ffe 0x15844e784dd01fa 0x5400e811f1166) (w 0xac21980070022 0x14cc008812702ce 0x163c37888ce800f 0x1c5479b83730dea)))) (q (q (q (w 0x15841b380d90976 0x2ae44378a4b1042 0x1c08484dd180e 0x384c23489be8023) (w 0x3640038011136a 0x3a24467401189ba 0x32ca00ac58f0b2e 0xa9459a8e8b0dee)) (q (w 0x2e8452589f50796 0x167c410881f0206 0x254c1768aa51e6e 0x100407583930976) (w 0x14c4e384dd000e 0x18d44da80150aaa 0x4445784331fb6 0x4606c82830e9a))) (q (q (w 0x7dc467865f115d 0x26d42218a510c3e 0x26fc3508953008e 0x11ac0298ac3133e) (w 0x271c008898b0ec2 0x1b4c3a680d9000e 0x124c04a889e8023 0x152444088bf1982)) (q (w 0x1a42218a510c3e 0x253c4aa8a250446 0x20c44f28797107a 0x179c4c786571076) (w 0x1d3438380070802 0x22b200ac0110da6 0x187c0fb88cd0cbe 0x25444d9844314a2))))) (q (q (q (q (w 0x14c180899f002a 0x1b0435086d3000e 0x261a00ac74d1586 0x1d3400a80af1482) (w 0x2d4439384fc802b 0x29047ed8963114a 0x1c06c828310ea 0x2292015c6d30e9a)) (q (w 0x2f3a017c00701ea 0x1dbc404835b0faa 0x2164151404589fa 0x2ff43da8b8b0fda) (w 0xd6c1b2835f0612 0xf4c42f404785da 0x21c415289db0e32 0x155426e8809102a))) (q (q (w 0xcbc1c5801a8093 0x1243ea87b1050e 0x3f4697810b008e 0xbb41138415008a) (w 0x263401780eb1292 0x1c06c82830802 0x155401580530e9a 0x6e00884dd002a)) (q (w 0x1c176822711e9 0x263a017c0fd00a6 0x2ccc4a8871915a6 0x155402487d5005e) (w 0x11e003810b00a6 0x3f542f382d517cd 0x2ccc24989510452 0x364141840112aa)))) (q (q (q (w 0xd7c1b2874d0e0e 0x1f2c0374049800e 0x1241138415005e 0x42c0238309060a) (w 0x4402980070206 0x6c4cf874d08d6 0x137400a85550056 0x263c0228950805f)) (q (w 0xbc27e8805106e 0x14c00d846b133e 0x1c00a85550056 0x56008874d09ba) (w 0x22fc69a86a30e7d 0x20cc3fa8edb0626 0x20140998855195a 0xa0c20084fd189e))) (q (q (w 0x163c3a684dd01b2 0x6e2ca85910b2e 0xae3a687831201 0x34d420188d117a1) (w 0x40c015838b0746 0x16541eb83dd0036 0xf0c2c785970b22 0x36414184bb01d2)) (q (w 0x5400884dd000e 0x2074029401b8aaa 0x3f6c456402f85da 0x1d3406c828310ea) (w 0x2d542f940458da6 0x10cc4a78e131e36 0x27642c7866b0bb6 0x4cc3ba89f51712)))))) (q (w 0x313c40487ff100a 0xd9c0848561180e 0x4420584dd000e 0x14a023c01b002a) (w 0x22544668fdb0ea2 0x28ac022802e8093 0xa0c0038049027a 0x24c74d01b2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17614015394803177156301048845757890564),(3,52),(4,117112150016204),(6,163),(7,1753174),(8,1121465033537806421),(9,123709488275657),(10,1121465032531157064),(12,1012734087004457316413960527890),(13,1121465033202262101),(14,8322211925),(15,1116939441731452959),(17,8458066892318872296220172021776456),(18,9195020328),(19,126034243265919892595023877),(20,1531277205459083332),(21,136904097382562),(22,1535753863964180488),(23,50778684844946912952360982),(26,116561655931021),(28,11437229052819035906075),(29,77379665184058157594886280),(33,1135034113918247005),(34,136900539875356),(35,1121465032531157021),(36,41376846149415324773615667758173184028),(37,1116979029318107270),(40,104465886683271),(41,1376296),(53,110511590113415),(62,923348437818286213),(76,136354408882380),(83,614084758006532751171282772116),(85,95117487751301),(86,16980385847),(87,136904298537032),(89,389300641935232441916208542080267184160785),(91,1139541013222342862),(93,16979255381),(94,932349587141869713),(95,609136323133382041685091147919),(97,139103053660317),(99,15369674953),(104,130869171668525777130995720),(108,2040039),(115,3099179117818564100100),(116,31133418946815949248544841),(117,1121496923804811421),(119,30528992889942942473682949),(121,77682486997832464585646227),(122,68725181423645),(123,100067571884085),(124,130857119236286),(127,1072088114281993252032808820765),(128,74356870569256874620395593),(131,1135000024628928636),(134,1126035160665809055),(139,9798992004),(140,8117526762517597233299),(148,2535563662182935433296210846588946),(149,8117526762517462917253),(151,14227914836),(152,7822122130718134927413),(155,129660504112334830194294803),(160,25691666153878105062809606),(161,446499651826177397732060062507843207897096),(171,8523395679379462021252),(172,77380476935361996866814114),(173,6004147890598691845882737953529904),(184,1711436586065633340),(185,2150128559605231334346751075393563),(192,7708187196957802591970401326579741),(200,1657393387718156329),(206,77379554481079015668506758),(208,136354543042764),(213,990895282651873413),(216,93695256180761182676983839),(218,11437229051169969790983),(222,1071983720276877513),(226,5018077388585658974261),(227,67405731727066671241920652),(229,2535563669436711720926666868187157),(231,59243416400319521383055493),(240,421967749017621098016838501415330152333316),(241,127008023060627),(242,16980386007),(243,66498779337645890406162580),(244,623995532539951397781544075397),(246,71335183677961896652873934),(247,15101255888),(256,1153060607257886927),(260,125909182619849),(261,139103724609698),(266,604183958513249633632395526277),(268,774711505958502453),(270,1026915284114505781),(274,9445867996554674692252),(278,17614360255192095367082411884791611396),(279,262474118076930293647676858374),(287,76170148956014583069712434),(289,4612077878327770497053),(290,819750800968704134),(292,1035923583082487942),(294,1035932929870848134),(298,14021056788617746817097),(299,140752589652175),(306,1585320401323089999),(307,711654512695975969),(309,69823804902881143901438114),(312,1153045213960839369),(315,1044931881580167208),(316,3910993503941141299230),(320,1117014767808077896),(321,1884323),(323,11437445230550093045801),(324,12986944727638283509791),(325,136904567349449),(326,102266259734690),(328,3800484172986658922516),(329,15385147558008279416877),(330,117107988676740),(331,9003042556542897758381),(337,1657381293090267177),(339,9298276022415903858738),(342,940910600928272299739285790842),(343,4612149944718035689513),(345,767554863141906060573401137174),(348,27808430166968156451012616),(350,272377942098479825194458595342),(352,105016045478050),(353,62871743390167550533894278),(359,139104865665236),(365,15385147560757058314260),(368,1022571721710216170903888797710),(373,15385147559110341468186),(375,71947000835518941093781409164471451652),(376,16644841631),(384,1153058410314924200),(387,139104864698440),(389,1040453574143000708),(395,77380587539282836839481501),(401,959380530956247174),(402,77380587633871626777886892),(404,124825649622825273462874167),(410,136903426236500),(411,462801633149624998881082190203459379568646),(412,104465886920854),(415,1153060607593390253),(416,1589797059492626440),(417,1564844),(418,9150364269616666050576),(420,108207937653497155371720774),(421,139104596975789),(423,1117016417478811854),(425,8191210155471250104462),(427,9445859000901500125390),(432,1711436584052023325),(436,1711436584051908637),(440,309511307094147432856978448413),(442,9445872511700381974702),(444,117111747322013),(449,1711436584052219964),(452,9298010295745312423989),(456,12282380438),(458,614066320079831555023018139729),(466,106691098052134158999961620),(467,999901932285042838),(471,47834460495901),(481,31133234447846166000902212),(482,262473514794756239832910438404),(483,1153048513301045438),(484,51509734982558371181429147004546760708),(485,224307217989731),(488,950348591616016516),(489,1711436583985127484),(495,250093207781356225952919879697),(498,30225949719762040749342724),(499,812186592452325406393152118854),(500,15101255885),(503,5111721881338268821715183434104972),(504,4990076945549982334363380362035355),(507,123709353992325),(508,16980238519),(512,67),(516,9224480036175314411670),(520,65969835572562788519445135619644628998),(523,1108011966868938952),(526,1044962122311262409),(527,1135023664799686749),(531,1008927826794635420),(534,103372308125991632708026390),(535,8191210156572640796814),(536,1035945575865442438),(538,89463204195910830438817830),(540,1031448024021835924),(542,123709353918621),(546,74357535124984168784773257),(548,14430052487),(549,70126110207823587592184006),(552,1153043565096132798),(553,1032506372676074090985997901865),(554,33249445000040819311820822),(555,12027736545556649533446),(556,15053020595190753755202),(559,554663635899451042296440619141),(560,1135044009724444756),(563,37782953658532082238308398),(564,37782658488111104241606685),(565,140754200338633),(566,138003139313814),(568,14295474312),(570,34714098371530974360876913147404806476809793323014),(571,70126184003803232857030790),(572,1052281677784264068520481103889),(578,1067465825119158408),(582,16913375373),(588,74357498236005667703390343),(589,138003005079700),(594,3726625148993387438100),(595,1130524467044843668),(596,126457260597391),(597,15101255887),(599,14430101663),(603,14295416966),(609,123709689569481),(616,2535541389237231488941044099448852),(618,14429790343),(619,123159329702032),(620,1098995421161267333),(630,3579060206902842753046),(637,110511455912069),(639,1585320401322631185),(643,118210990080135),(645,120960574849172),(649,1130537661654278292),(659,122060220711062),(662,923326994590113926),(664,1153025969889755293),(666,1612345298024587311),(668,92918800072841),(670,812186593374775202268605653062),(673,1116972981668618372),(674,9445849982156366487709),(675,626464763342024317485643481222),(677,12101501009351378804744),(679,14631420108),(681,32644723813294625893433412),(691,123709890871453),(693,121510330744989),(694,139103053717710),(698,120410818732189),(700,9076766473646993825942),(702,15101190327),(708,136353871487108),(709,37782732347146642385182749),(719,29319919527918515348176916),(720,37782510914157413711192081),(721,140754200305883),(722,3800484176835083935785),(723,117659959279749),(727,12986944728738600034321),(730,1117015317564457119),(733,9445872511700449288399),(745,1715962174986035298),(746,14430134455),(747,1153056760980685022),(749,11363577188362450542621),(751,3579060206902842671112),(756,222108194734179),(762,123710025089228),(764,15101288631),(765,1130533264211607716),(766,5030641767779895421698669698121861),(771,131401304367238),(774,77380329356928899723485384),(775,7261407202490122826640569569476646),(776,9076640358012275703970),(787,77380329356928899924811976),(790,5192920855881568020139258259603612),(794,136904298791080),(802,33551491928950896100589612),(806,14295474326),(808,14429618323),(809,923341288241315988),(812,1603336999258398788),(816,136354543165644),(823,1153051812037230782),(828,33551602663459632861003820),(831,14429905031),(833,37782326446705681499455508),(836,126038375570805974517588009),(844,64987179291709346206105745),(846,1878068121400131634),(862,1153043561941557398),(865,15938549880221713530900),(874,140752589611209),(882,12282134673),(883,10067525766),(885,1878069770264928316),(889,17181909224),(902,16711983273),(907,1139536614236217506),(909,74357424376962982666748052),(913,1153060608667254972),(916,9482725463602595774642),(918,1116971878934913053),(921,123709958095056),(922,29319919505397218072068104),(927,140753462083774),(940,15385147558008749203492),(941,8191210140077953040531),(942,119687567288493311217205314),(943,1787965337157812228),(945,124824616379946375282081811),(946,7231862353554427674757),(947,1842008532686258180),(950,15385147558008749203476),(951,4612100396326377136148),(952,31133308234815862091358230),(953,1040449725382860996),(954,3547445),(955,8523251542751781896334),(959,3514641),(960,3547409),(962,12618036865013211799574),(963,14942340130748496445506),(964,1540282755446136851),(965,3252501),(967,1117022465463910524),(970,3514653),(971,3547421),(974,14429708424),(975,3547423),(976,3350817),(977,16040902799),(978,9224480053219691053211),(982,3481897),(984,3547433),(986,1783483730447679532),(987,8412710707491904209032),(989,1842030525603495980),(990,3252549),(992,29319919505397767626555414),(993,1711436584522055740),(996,309521886043794948979329105940),(1002,3547447),(1003,1711436584052031547),(1004,9335178527112857051298),(1005,604184562976222496841069330594),(1006,37782916796576829731733536),(1007,8744783632612264747156),(1008,31133418946813199529541654),(1013,3023177),(1018,14610298737421724516418),(1019,67103426737414140121596054),(1020,11437445226701668032534),(1022,1108009215673516189),(1024,136350113390724),(1027,136354408792223),(1031,1040457422434017446),(1036,1531277205459083284),(1037,1040449725517078711),(1038,31133049917338539434254358),(1043,3514721),(1044,31133418915280302805082134),(1047,1135011021691519029),(1050,3449189),(1052,1391681011112771620),(1054,3383655),(1056,3449191),(1057,3481959),(1058,1040453574143369417),(1066,3481969),(1067,1040432130780577942),(1069,9224493559617707909282),(1070,9335151509363181977757),(1071,37782953658532082641051652),(1072,16712106209),(1076,14430052535),(1081,7564070381167729320071),(1084,609136625549358436973267959942),(1087,950370033166598281),(1089,15237433991081509568534),(1090,309517050082190005391432523817),(1102,470474040419427630577121108108),(1104,1040449725516660871),(1116,9076622338665963864214),(1117,2535568626638510956890274725855252),(1118,11363757346091440709661),(1120,4612140935321905438793),(1121,1540284404982276118),(1130,15101296859),(1133,31133566403653505653219348),(1134,120960574365829),(1136,10939973686),(1139,136354073264332),(1140,16980418733),(1141,37782732347132897147518996),(1150,104466222538897),(1151,1135030266232430748),(1153,8043748802220925706402),(1159,544750745008005350728160870536),(1162,136351724003460),(1164,116558702633013),(1174,1967626492090027840564525147619357),(1180,8117274540596761092236),(1181,986392782670373014),(1182,75566940487878873294815366),(1183,11363649245956354228265),(1185,913631789253496119636640579588),(1186,1499283),(1195,67101913865684573723173006),(1199,563005482785480745),(1200,1153060608331727055),(1203,127008023134343),(1207,1153060607593455789),(1208,5050844925644248758731558154305589),(1209,77380587633871626778149073),(1212,824256599887724694),(1214,136349240836228),(1215,37782510914157413711216669),(1229,89469956240214700723609638),(1231,16711606440),(1238,2150098843603716459575852614696964),(1246,1153048513301143742),(1248,138552828133500),(1257,1153056759973896407),(1258,4058770138308480204832),(1260,12618036868861838114889),(1264,1540282755446382614),(1266,3984960646211910934569),(1267,12819202210),(1268,28412966863738020437475350),(1269,15101296848),(1270,3416421),(1272,108313439240333),(1274,3383639),(1275,12544348973407935283220),(1277,3383607),(1278,3416445),(1279,1589839395187032124),(1280,140753462083795),(1282,1540282755446104086),(1283,11437373172956055117855),(1284,1153060608667254997),(1285,1531274456680013844),(1286,122060220809366),(1287,14430126239),(1290,12617964806318856790047),(1291,74357424408477183532851350),(1293,4612235516961729675312),(1294,137455665340575),(1296,110510717608068),(1297,105014904504479),(1298,1612345298226176079),(1300,139104597278908),(1302,87421510402190),(1304,2892087),(1305,905309846831792274),(1306,15101313244),(1308,14698602646),(1309,2105468),(1312,140754200109225),(1314,4612122919274396909628),(1315,1153021564997255208),(1317,3416405),(1318,123709958086869),(1320,137455464095903),(1323,15827743316089871400992),(1324,1040449725517078678),(1325,113811198828698),(1326,3449173),(1328,9445872513900344877244),(1331,116561051746388),(1338,16980549716),(1339,262470492037476332793191841836),(1340,140754200461527),(1345,75566940559948561356415126),(1348,17181311135),(1350,9187514494832574906515),(1351,104465887019158),(1352,5111771402567171170161966808481940),(1353,13490184327),(1355,77380587624865526565216446),(1356,9445872513899338244253),(1358,1044947826982305928),(1360,3416373),(1361,1153060607593439420),(1362,26297162171439285639913479),(1363,16980574262),(1365,12101424440460393652241),(1372,3514709),(1373,11474338740137988890665),(1375,29319919496391666742583325),(1377,2040052),(1381,12617996332615961337863),(1382,703187724824897537175839735820),(1384,9150625492690382504068),(1387,1040449722295509124),(1390,13490110609),(1393,1878069769794920477),(1395,9126993941),(1396,10537205893),(1397,9076897086833690296498),(1400,3449175),(1401,3449161),(1402,29319845686892427106058248),(1404,1153060609338491102),(1408,139103590408354),(1414,37783433305410893599178784),(1415,1387141674270367780),(1416,11990861078954968186946),(1417,1878069770868719652),(1420,12101501001654193168401),(1421,1126026365579485343),(1422,1396149973036736550),(1427,10920927384338698674214),(1428,5192923331761572835450359744471250),(1429,12544222866021097578525),(1431,1071984270166999238),(1432,16980492471),(1434,1540282755446382662),(1437,138000387637410),(1438,1153060609338237118),(1440,1153018272503029917),(1442,1585320401456848913),(1446,1117016417277452433),(1460,1153060606586691772),(1467,15385147558010427047996),(1468,77380587633871626778017980),(1469,3984933619668022067232),(1471,563005482315620381),(1472,124825391327875845084078121),(1474,1139536065151541458),(1476,3481929),(1478,8560320698775009263749),(1484,1108016364915245215),(1485,1153060609338491070),(1488,15089819494550180372486),(1490,1031444175731146949),(1492,1130507972356915350),(1493,15790975927630359339028),(1494,554663333667964613441755398280),(1495,1544788003401547784),(1496,1544788003401547844),(1497,67707446857794294348103816),(1499,139102651064477),(1501,1228821),(1503,1878069770868981820),(1507,1711436586065633372),(1512,262470492295739760873408970758),(1513,113260906021007),(1515,15385147560759206117436),(1518,26296424243129542303277076),(1520,9445872512798752882876),(1522,1076464776828543126),(1524,1098996520874180756),(1528,4612235505416387600413),(1530,15237506057473788264470),(1533,77380513720764852942020770),(1534,140750106149009),(1543,8117414164280441471121),(1547,9224444015624163000482),(1550,1035927981732978822),(1555,3468402264857574031380),(1556,103915527094429),(1561,12986944728737324982289),(1563,131407076245671),(1568,9445872502903752286414),(1570,486428896494166033),(1575,31133234447846165530722324),(1579,4612240021110173220910),(1581,6862963503626974257287),(1584,1139528917520589001),(1585,28412966863738020437499911),(1588,13490167941),(1592,1108007568553951367),(1595,118210252169382),(1598,1228933),(1604,74961518230263592691908759),(1606,75564874335441879278280861),(1607,12282380454),(1609,1368199),(1617,1477220814515478536),(1633,105015642783906),(1637,963870386419851397),(1638,31133049903827740552118294),(1640,13208332683068834390054),(1649,1391679912071176228),(1651,139100905914530),(1656,77380587534779238151594132),(1670,927845989125062799),(1671,12618009843415648755743),(1673,851249055828189225),(1677,1477234008990973960),(1679,8412417914134711410709),(1681,102266460979345),(1682,15053020599039849799746),(1685,792726454291046533),(1686,37782658542159797328248864),(1687,14647097636781151133702),(1688,136351925542928),(1694,4058720597062371901472),(1696,16980304031),(1698,13208332681418425950249),(1700,118211594543305),(1703,1139544861647274146),(1704,11437373169107428777991),(1706,139104731513022),(1710,544759510679549846363074347148),(1712,135252212474006),(1713,14698602694),(1714,12617965744),(1715,15385147562959034818596),(1717,117108525678728),(1718,139104597409980),(1719,1040453574143418569),(1722,1648378493358686247),(1735,1108016365116571771),(1736,623995532539951397781544075412),(1742,31133566403654604560826376),(1745,73752887671172173986431108),(1747,1139547059999383758),(1749,623991905946860888497117528197),(1750,1657393389127729200),(1752,936859235224002702),(1755,9076798001593969721415),(1756,9335183041157240832201),(1763,1126026915335233695),(1767,7564070402610823307400),(1769,8117490733720443977873),(1775,11363649245956488470569),(1776,12027736547755672788998),(1778,11437841561061196996639),(1781,981886983952621719),(1782,1585320401457348681),(1784,5534446611061212356630),(1786,1153045214564835529),(1794,28412966877252667945951263),(1797,14295302277),(1798,1008928926440464542),(1800,14429905044),(1801,16711983329),(1803,15975623494759893843988),(1805,255044968012293734397047472136),(1806,12282282134),(1807,2040021),(1809,1540298698834763798),(1810,29319919527919614859411478),(1813,37782510954692559136620573),(1815,9150503899348197392534),(1818,2072825),(1820,12101528030949210136644),(1821,609136020496080754009288392838),(1824,10671497351),(1826,4058720595962860273696),(1827,14429520007),(1828,117111478468741),(1829,1022438075987951764),(1833,136349979156614),(1837,309514329740872988338164072470),(1838,14429708436),(1841,1585320401322614801),(1842,549707644132965457223742521478),(1844,77380587624856180850598047),(1848,82473305383045),(1850,1108003720128938134),(1853,30527590802285351592599560),(1854,1153010575720292497),(1855,16980287645),(1857,6288180878905766767126911962751007),(1858,1603350193733673028),(1861,15385134050509878386741),(1862,855787295776981137),(1866,1153043563149664431),(1867,1855527031841275912),(1869,12544240884268099248148),(1873,136904298971356),(1874,1098999269653364869),(1880,1387141674270367764),(1883,77380587534779238151594005),(1890,14430150815),(1901,14647106643980540108804),(1906,139103590645917),(1911,990895282651840645),(1916,16980582615),(1921,127008023134415),(1925,11363649242107862130708),(1927,140751515803838),(1932,106389051208812818512216095),(1938,15237573608719084118071),(1939,589386673542727774707744133008072867201028),(1941,1657393389731881008),(1942,9113547359708362563741),(1943,1153045210537910429),(1947,12987070831177568526409),(1949,120960574890117),(1952,10920927384338698674184),(1954,120410550632592),(1958,1204360),(1959,1114133),(1965,999903582089371783),(1966,14295416979),(1967,118211795378312),(1971,12282224776),(1973,118208171507848),(1984,16980361399),(1985,1878069770868981796),(1986,9076843046387410583591),(1988,1010191111911895880212456988738),(1998,119688268305299409180672066),(2004,12101501001654193168391),(2008,111234678907652679683129385),(2026,140749300842653),(2029,140748831080605),(2053,1153022121263513757),(2059,1116979575516307485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac09e8fdb005d 0x122030c0071196 0x1847098ea30a92 0x364141802b0746) (w 0xf6c74240498e9a 0xe2c1438053008a 0x27b440a87d5000e 0x1242c789d9101a)) (q (w 0x1374008801b008e 0x1a8442d4065802a 0x36414188610c6a 0x3f6c73e815a80d3) (w 0xb5403488ab00c2 0x20543d88065077e 0xa0c024858f13b2 0x443a684dd01b2))) (q (q (w 0x6c02380150866 0x22ac80580ea8023 0x1d3406c8283129e 0xefc1ce889e8093) (w 0x4402480691faa 0x54219801b008e 0x4606c82830e9a 0x8fa00ac74d1481)) (q (w 0x364141874d1fb6 0x1c176870709e6 0x14b43284015802a 0xa0c6348449022e) (w 0xe40cb401b81b2 0x2eac3e680478f2a 0x347c1b381d915c6 0x26cc4668555115a)))) (q (q (q (w 0x26fa024c227055e 0x6c02488af16fe 0x1a9450e8d490a9e 0x1d3456189d30d42) (w 0x1b5c06c80070516 0xc0200dc011001e 0x3c36b801b0e9a 0x5600a80530022)) (q (w 0x6e0a484451e99 0x1d5c05786d50601 0x4400786d7002a 0xd9c08488ea802b) (w 0x227c235895103f6 0x5544a98949148e 0x1c48c811718fa 0x1a9400d801509e6))) (q (q (w 0x1b5c3a686f31586 0x5606c8011001e 0xc042248c69022d 0x1a9400d80151fb6) (w 0xa0c3a68ac30de6 0x4400786d701b2 0x19fc54686e6802b 0xc02024c0d902aa)) (q (w 0x1b5c080874d008a 0x542198011001e 0x32a022c00701ea 0xb9405580e30946) (w 0x26ca030c07904f6 0x3f6c4da88ab0b16 0xa0c00383010c4e 0x5421986d701b2))))) (q (q (q (q (w 0x1143a68a790d82 0x14e2008c011001e 0x3640a7879d151a 0x267c148895a802b) (w 0x3644e6800700a6 0x3be456186c1138a 0x116008801d001e 0xefc0b5824d1a55)) (q (w 0x135442d8107022e 0x1a8414180490602 0x1a943a686f30036 0x3c36b8ef91586) (w 0x12606c8011003a 0x11463481091169 0x1242248a41022e 0x2b0c37986a50036))) (q (q (w 0x1b5c06c80070e9a 0x4400e800f1df2 0x4477c84608023 0x6c70f89c08037) (w 0x116594871c8037 0x3ac200dce350035 0x1e9c3df899b01fa 0xac1ad858f1702)) (q (w 0x4f446383a30776 0x364141802f0266 0x1c340298227000e 0x260c19a894b025e) (w 0x29e4007801108d6 0x8b2015c6c10e9a 0x14846688a2509c6 0x1e6c0138af11082)))) (q (q (q (w 0x21444480b30f32 0xa3c23780e51e9a 0x153c2c7813d022e 0x231c2d3838b14ce) (w 0x229c48c82250c5a 0x168c3508a89077e 0x1b4c56180691fb6 0x3641418401132e)) (q (w 0x102c28a899d0e0e 0x27940298a411306 0xcd44a5801b0cae 0x4bc0158999000e) (w 0x774444402f8022 0xd9c5448d2d05ce 0x3f6c20f88a712e2 0x1c1c06c8283005e))) (q (q (w 0x27940298a411306 0xcd44a5801b0cae 0x4bc0158999000e 0x27fc2e6402f8022) (w 0x229c2c7836703b2 0xa0c7ed860d083e 0x29e436b870701b2 0xbc0078015118e)) (q (w 0x14c52089830976 0x252c00d865713ca 0xac4cc8007066a 0x265a00ac011025e) (w 0x1b5c53c80150c4e 0x364520802f001e 0x6c32b89e500a6 0x266400383351296)))))) (q (q (q (q (q (w 0x1d34008812f0056 0x460a88116801f 0x561b3855b0e31 0x11a007ce1f001d) (w 0x6e3df87c713f6 0x220a015c27300a5 0x151c481402f827a 0x11e21184e718c2)) (q (w 0x12600784491ca5 0x1966d38db90e41 0x2982010c02101cd 0x16e42a740698df6) (w 0x53c2bc406f8b66 0x1b744e940738dba 0x25636d85ba80eb 0x211204bc6dd082d))) (q (q (w 0x1e43b240a98b72 0x2be5f8801c8157 0x1f62060c74f1e5d 0x358445c40c58df6) (w 0x32e006830a8193 0x18206cc6470cf1 0x165439a40618006 0x39e08580ee81b7)) (q (w 0x21e2075c3710039 0x279c22840ef8db6 0x11636480448203 0x2083c1f903c1) (w 0x1c1c15640018802 0x46e22986888227 0x47e19388e112f1 0x14a091c2e300a5)))) (q (q (q (w 0xb7c0294127840e 0x4be1738052825b 0x14a0a9c62b00a5 0x18c4029415b8c6e) (w 0x5be134805282cf 0x14a042c08500a5 0x22c02940898112 0x1fe03f80528117)) (q (w 0x14a03dc07b00a5 0x8d402941798462 0x60e11d805282fb 0x14a0c2c23900a5) (w 0x20c0294187841e 0x62e13080528107 0x14a0c7c23700a5 0x9d4029419584de))) (q (q (w 0x6fe127824480a7 0x8620e6c24f0491 0x93c17441e1849e 0x7c6127864083d7) (w 0x2320fac24f0c79 0x1dd4587408d849e 0x7f611582bc83ef 0x2101c21d04ed)) (q (w 0x61419c40018082 0x81636686048083 0x34a0c7c18f022d 0x275a0c9c1dd0326) (w 0xf7c4d0857f1f06 0x28ec67842078a92 0x22cc1038dad13ae 0x216478580fd0326))))) (q (q (q (q (w 0x1ec41ad8aa10efe 0x3d0473d87a90f5e 0x12f403682ed05ba 0x26420c9c1fb0bda) (w 0x119422d89090fee 0x1acc25483f0840f 0x7540e886a10d62 0x1b742de893b1506)) (q (w 0x12d478c420d829e 0x61c1f98daa841f 0x84e0c28c8e8423 0x37e071804d01bd) (w 0x123c150803303c1 0x14408b40338c0a 0x85e03f8e0a83c3 0x54410cc02502d1))) (q (q (w 0x5a210dc11702a3 0x3d72008cf4d0022 0x7840084147828e 0x85c0a3821a83c3) (w 0x19fc08881168437 0x87e0aa8e1118fa 0x46a093c1270329 0x94723411b8cae)) (q (w 0xb1418b8cf08447 0x2e6c59e83bd0186 0x1fc0b542298702 0x8b63598a828457) (w 0x3512118c5d51035 0x1dd441e88710f86 0x38ec73a42338f7e 0x17ac0c38b8c846b)))) (q (q (q (w 0xfec5f4423782a6 0x8ee04581688473 0x8d2008ce0b0021 0x3074015423589ce) (w 0x5e4146423f84ee 0x25e466182fd0672 0x5dc62d811682f3 0x9060e881d502ea)) (q (w 0x8ea0a3c147022d 0xadc59342458266 0x182123c2d71e56 0x1fc0934061813a) (w 0xbfc3ed81170246 0x61435386b90d76 0x146a04ec21302a2 0x1a1a093c51d092a))) (q (q (w 0x24f20c8c19101b2 0x1ae4135861d02ce 0x9ec142867d0d6a 0x2741098151030a) (w 0x184204ec39d0db6 0x7fc2f842138dbe 0x7cc0ca42498cc6 0x9361bf83c08497)) (q (w 0x15b42d980b71411 0x175a05bc717018a 0xfa42a7424f8d3e 0x48c146426180ea) (w 0x1cfc1de87030cfa 0xe8c03042638e7a 0x153c26989bd0202 0x12ac0f783e90196))))))) (q (q (q (q (q (q (w 0x982030c5a9001a 0xfdc2a741018956 0xe744a2857d03c2 0x25c2a741ef8bf2) (w 0x130a130c3e90956 0x9a62f085dd0ac6 0x9c413485ad0be9 0x9403f811684d3)) (q (w 0x9b633a82e080ff 0x140c1ad80fd07dd 0x292c1ea803517ae 0x12cc14440358aaa) (w 0x9c62c982ea84df 0x153a139c4130c15 0x37c07080a10172 0x37e0a586068173))) (q (q (w 0x2a0c25486b300e5 0x3861d1820c80e7 0x48c09683430a61 0x63a106c74f1faa) (w 0x58419c84fb0222 0x63e04583ab029a 0x1962108c15b0421 0x197438c427587c2)) (q (w 0x9f67ce83d30fea 0x292c4fe838313ed 0x17c11f427f8aaa 0x2a642a7402b8056) (w 0x1d2437d871700ea 0x1a42a7405f801a 0x1d2438b86c700ea 0x19d41394075801a)))) (q (q (q (w 0x197442f869107ca 0x2f5c1e987190e2a 0xeda139c9fd0aaa 0xfcc23b4283825e) (w 0x4bc0448276850b 0x21a414281168113 0x56c045894502a2 0xefc0968530850b)) (q (w 0xec11284308513 0x1d3c045810102a2 0x130c00686df0ffa 0x2a742a7403b8bf2) (w 0x59c0458d630152 0x30c2c241018842 0x3146a780690b66 0x254006820b0d8e))) (q (q (w 0x2b9c712428b8e92 0x137426081db0b3e 0x31dc04e42a18b2e 0x2d120c2c39d030a) (w 0x340c242a58b2e 0x2a245fd8262830b 0x1b6c2d883a314a2 0x169c09842638e9e)) (q (w 0x305a098cf4d02d6 0x9ee13d83a917ca 0xaa65988c371c39 0x112a156c40f1f51) (w 0x7d422d841b0942 0x340628c4115f2 0xcda0fac7490dba 0x954156826f0b26))))) (q (q (q (q (w 0xab62aa84011e6e 0x1b740a7822d141d 0x732116c5bd0746 0x1b5403041cd8592) (w 0x371c73240618e9e 0xaf6113860e856f 0x6fa03ac28b00e9 0x18a42f584990cfa)) (q (w 0x1b741f581bd101e 0x75436e8072837b 0x30a46b24073829e 0x1ad417e827b1a46) (w 0x31f40f041bf8722 0x2ea402b81cc84f7 0x7360a681d51636 0x1f5a033c06717a1))) (q (q (w 0x7240d242c786be 0x1bc0238524834b 0x3427386dd18c2 0x1540278bb2808f) (w 0x1be7058116809f 0x374a0e4c6cd0471 0x49408b42398242 0x1be7af806e8593)) (q (w 0x10fa133c267010a 0x1c92033c43700ce 0x259c08b42d18d4a 0x270a169c4e7022a) (w 0x13342a742df8522 0x30dc39d42e1898e 0xb8e54783390d6a 0x243a117c2b5045d)))) (q (q (q (w 0x34095809b00f6 0x26e0568aa680f7 0x50a056c95f1385 0xa52095c7ad1712) (w 0x139c2868ea50446 0xeea15ac9a114ea 0x1bec0918159072e 0xe0451d86dd1faa)) (q (w 0x155c459800d13ae 0x275c4dd8549056a 0x270c51d80b682b3 0x19fc4ac82ed11b6) (w 0xb4c1ea81171396 0x3a9428480fd022a 0x268453a84e70a1a 0xb9e00689d70a92))) (q (q (w 0x22cc4eb85491dc9 0x26ec0ac82e70aae 0x196c0008d9c85d3 0x39c3fc810309ee) (w 0xa442d289e51576 0x179c10f895905da 0x155c45989cf0a2a 0x3f46e9400183f6)) (q (w 0x39e0c984a51122 0x21fc242846d05a1 0x26440f1842114b2 0x3bbc06585b501ce) (w 0x25641c08549029e 0x342ab88b3043e 0x39e3a48cf08197 0xe042a484a501fa)))))) (q (q (q (q (q (w 0x26ec4e185571166 0x217437f8dea85a3 0x6a43ef8a330e4a 0xbae0f183810092) (w 0x1a944b38e5301cd 0x32c168899105d6 0xba44e180011396 0xb9c2ab88b30702)) (q (w 0x275c4dd854902b2 0x5940a4807e8003 0x2646b740cb82d6 0xd6c4e581e706f2) (w 0x270c4ac895f055e 0x139c2a4850d0d9a 0x268410f81210196 0x42ad88b30aaa))) (q (q (w 0x85c14a40019376 0x162410c40e78446 0x1584459811d1ca6 0x275c06580e71342) (w 0x982065c00103ca 0x2684009812505a6 0x40f289d70ac2 0x24fc0fd88388027)) (q (w 0x1b341ea82ed1386 0x3844286850b12b2 0xd9c4d084e70026 0x7944eb85490ac2) (w 0x2009c0010196 0x1d3c2a240cb84c2 0x400988b30196 0x6007800100c2)))) (q (q (q (w 0x4e1af83650f69 0x842065cd131385 0x3414640838106 0x5660068a2281cf) (w 0x2cea0f2c00d1681 0x346144211801a 0xa560068ce6851b 0xf42168c00d17f9)) (q (w 0x3474642e7801a 0x9ae006826a85d3 0x2c02105c00d0415 0x346a742eb801a) (w 0xbd6006885685e7 0x3f52060c00d0181 0x340ab42f7801a 0x31600680c482af))) (q (q (w 0xb0217cc00d0645 0x3438b42c1801a 0xbf6006869885f7 0x227217fc00d15ad) (w 0x344ab4301801a 0x90600682408607 0x83204ec00d0139 0x3405b420d801a)) (q (w 0xa260068288816f 0x8a2182c00d0a61 0x340bc4229801a 0x84e006821282f3) (w 0x6fa131c00d04c5 0x8ac6d1400d801a 0x88c2b682f905f6 0x268415a8a7509ce))))) (q (q (q (q (w 0xdd409683be837f 0x28ec36e82eb0516 0x8ae0df84f30e0e 0x35541a181230499) (w 0x234c0ec85c90b1e 0x208451d86dd1a82 0x8ac4e18e9b1496 0x22cc00081bf0212)) (q (w 0x1c1c4dd89910976 0x114100856c837f 0x2de37d84e7016e 0x1d42c7835b1259) (w 0x42425289c3018a 0x234c0ec80b71342 0x1c1c0df8a3b1a82 0x264425d88b30002))) (q (q (w 0x45403f40b79376 0x3160a781691cba 0x8d404b81e90b11 0x2a420dfc6dd09ce) (w 0x8dc0f4c58905a6 0x80627386cd037e 0x5242c4807f1c15 0x209c2e6858f141a)) (q (w 0x270c32b801510de 0x88c06282670402 0x12ec459800109ce 0x3164dd89d71322) (w 0x3b41a68b990311 0x1cc0e883b70c2e 0x53c2c786dd0746 0x3cdc13b81951ed6)))) (q (q (q (w 0x7cc042812f11a6 0x1a0c44881d91042 0x4242d0897f04fe 0x12ec00080c51342) (w 0x275c45983671322 0x1342039c9bb016e 0x364463880fd0b1e 0xd9c0008097037e)) (q (w 0x76427386dd13ae 0x22cc4dd8ec511a6 0x7a409281c8812f 0x25e27386cd012e) (w 0x22cc04b8b7f1385 0x26444dd89d70976 0x25c07a89a0812f 0x22cc05b89d700e6))) (q (q (w 0x3d7c26c811680e7 0x268453a84e70446 0xc42c440978116 0x4bc56e80e302d6) (w 0x22c25884c11122 0x35241bf8aa28063 0x35541ab8343084e 0x92a05bc6fb0dba)) (q (w 0x2e6c188812d0596 0x1c8c1a1835b052a 0x1214226847d067e 0x22c2c4852307da) (w 0xbb411d80990dba 0x20ac3ba80970212 0x5541ce82e2818b 0x3142e640e38dba)))))))) (q (q (q (q (q (q (q (w 0x163c2dc80e312b2 0xc451d8101016e 0x234c0ec809709e6 0x22cc000808b0f3a) (w 0x25e38380731376 0xc32023c0471341 0x270c03a835b0036 0x256417682270522)) (q (w 0x234c2dc81d901c6 0x272c51d8d4103ea 0x42427987070002 0x26ec0398097008e) (w 0xbb4785401b9166 0x11fc23e878e808f 0x358c4738b690ee6 0x108451d80a90416))) (q (q (w 0x6e03987070036 0x1be045822300dd 0x162408b84ef1419 0x10cc140823f030e) (w 0xaa04bc15b0116 0x173454e882b1c2e 0xbb404b858f0132 0x4142815b12b2)) (q (w 0x5ca015c0310116 0x36b4343820f0562 0x1e5c42a8827032e 0x21c4436886f07c2) (w 0x23ac00a88bb03fe 0x42401589c30cae 0x234c0ec806f1342 0x404580310f3a)))) (q (q (q (w 0x272c1b3897b139e 0xf4c32e82bc8057 0xda416387150e32 0x2b8c3ba883f10e2) (w 0xd9c4bd89590bb6 0x270c06389a110d2 0x44e5802b16fe 0x6f4056402b9166)) (q (w 0x2a46b188e70462 0xd9c01584210202 0x22cc039801b13ae 0x16e4103401b9376) (w 0xc610d89a08057 0x1be00d806104c1 0x1bc039c74f0da9 0x2444d6401b8036))) (q (q (w 0x5641dd406f8126 0x7940968123051a 0x594088807e8123 0x1fc574409382d2) (w 0x6c04981490b12 0xb741a084fe812f 0xe2c2d2409980da 0x28ec02f82291386)) (q (w 0x6c36e89cb13ae 0x27f45c482ac815b 0xa1c3e687d11496 0x12ec79b85d10366) (w 0x9c41368a76816f 0xb1c15181b70372 0xa1c3fc803904aa 0x292c4fe829310aa))))) (q (q (q (q (w 0x208440f88250faa 0x89c25d80b71056 0x3f416f403985da 0x17e4eb80ad00be) (w 0x7244e140398072 0x275c38d82af0b12 0x272c73f812109ce 0x6c10f89590dba)) (q (w 0x2b401c89a0815b 0x234c04b821f12b2 0x273c4bd800101c2 0x26444e589bb0036) (w 0x2b67208e528073 0x17e4e5805f0035 0x12601c80490035 0x28343d7858f14ad))) (q (q (w 0x28cc03184ef04ba 0xb74260804902c6 0x8b4469800103b6 0x6c10f8959044e) (w 0x272c4dd8039012e 0x21c17e8dce8093 0x239c1f580491122 0x10cc00d802b1472)) (q (w 0x31a42c4402b8072 0x17c15789c30056 0x25c00d821f12b2 0x1d7a015c9cb0072) (w 0xaa01cc13b026a 0xae015807304c2 0x66c1208123076d 0x17e33e80e68093)))) (q (q (q (w 0x394c27e84db1141 0x3adc252407381fa 0xa2c04a89c30186 0x6c015820b0e92) (w 0x36dc03340959342 0x209c79b826f0b1e 0xcac3e887d31712 0x136c26f84e1135a)) (q (w 0x12ec18784fd03f2 0xbb41498a4b1542 0x6205bc9fd058e 0x116403382d7086a) (w 0x3cdc137859314ee 0x1f4c3d68b89104e 0x2c7400cc4bb0fa2 0x2dc0858103135a))) (q (q (w 0x27f414982c704aa 0x1742033c2ed1496 0x1f344108f370362 0x224205bc2ed0976) (w 0x7cc4d680ab0132 0x25ec27e830f09c2 0x26600b82ed139e 0x40c4d680190661)) (q (w 0x4cc2c480170132 0xd403382c704aa 0x2a8452589fd0526 0x273c4bd8001016e) (w 0x264401586e10036 0x25c17689a11376 0x28c4137403593ae 0x7e453b80390792)))))) (q (q (q (q (q (w 0xbb427e830f09be 0x640da40398f6a 0x42c0818d2f135a 0xa4c12a87b50072) (w 0xbb45508a4b13fa 0x3cdc0d985d08033 0xe341c780191042 0x273c4bd8001006a)) (q (w 0x26444dd84bb012e 0x32a00cc9d71342 0x15ac28681e70d9a 0x48427389d71e06) (w 0x25c00d802b176e 0xc73882b6806b 0x16f425783a30d66 0x292c0398a0f05fe))) (q (q (w 0xac0a7801b0002 0x101458c88908073 0x55c293811d1ce2 0x1fa44108f370b1e) (w 0x6c6a089d70072 0x6201cc14f0056 0x268401c88d3012a 0x25644dd8991006a)) (q (w 0x6604b801b043e 0xd641286730255 0x18401540399c8a 0x259c72940198032) (w 0x1d240618cf11546 0x2edc1c080a900ea 0x19e00d80190056 0x7ec3e48ce3008d)))) (q (q (q (w 0xb7403e8890808f 0x72c2838b2712fa 0x359c3d4804701fa 0x26840fd865712be) (w 0x239c0de83791386 0x19c4eb80a91ac6 0x273c000886912b2 0x6421081e30036)) (q (w 0x1844dd80970056 0x2b2a000c00f0056 0x144a00cc40d1762 0x121c473401b8d42) (w 0x1d0c146867b035a 0x1b6c285801b1b8e 0x91a015c5750746 0xeda023c7a910a2))) (q (q (w 0x1ae405f4061851a 0x4b414a83ba80cf 0x1ce3a48a890746 0x1f546d38e8312b1) (w 0x20ac17981850db6 0x165c41485cf1396 0xb3c3a4807311a6 0x26bc00e89d714ea)) (q (w 0x1d64c884bb0002 0x355440e86db1395 0x234c4ac83a305da 0x26442c785971f02) (w 0x270a03ec001135e 0x281459e893f05d6 0x1b6c3ba89f51b4e 0x272c415881f05e6))))) (q (q (q (q (w 0x1d2403e87e10b9e 0x275c53a82cf00ea 0x12ec00089af003a 0x1cc46940759322) (w 0x405c459407d8b2e 0x1d404ace7f00e6 0x25e00089d7059e 0x28ec1d1820b0775)) (q (w 0x275c176881d1396 0x25c00089af1322 0x22ca04bc9d7154e 0x25c46981d91cfe) (w 0x44eb82cf00ea 0x5ac092880080eb 0x1414226409782d2 0xa52022c04512e6))) (q (q (w 0x1edc5bc8f0f0742 0x1740228da70af6 0x3d340b585a712fa 0x26bc00e8a7502d2) (w 0x1bec1678097018e 0xc9c51d804593ae 0x17600080750116 0x22c02e801112b1)) (q (w 0x44eb82cf00ea 0xbcc36d8a9680bb 0xcb44e5838b1476 0x377c3df89fb0ff2) (w 0x26bc00e8a7505da 0xb3c03a80c71386 0x17602e800113ae 0x440408077028d)))) (q (q (q (w 0x256400089d7059e 0x333202ec07500ba 0xe2203ac2ed044e 0xeec3d18123085e) (w 0xe8c39f8a890122 0x239c29f81d28123 0x3e447f848b0f46 0xf424685fd1c96)) (q (w 0x5204cc18707f6 0x195c2f3823f0ba6 0x49404c89c30c76 0x272c38385c30006) (w 0xe9473140039166 0x45c05a889103ba 0x75407e811502da 0xc400816103a2))) (q (q (w 0x39a001c8b30ab6 0x4340d1819f06b2 0x239c35586b91c96 0x28c05285fb0bfa) (w 0x61c1fd803d091a 0x1394087403d8aea 0x1d74406878b0f0a 0x7cc1ec8b1311d6)) (q (w 0x195c2f3823f0aa6 0x5c01e89c30c76 0x4840b088010296 0x273c4bd8003031a) (w 0x234c2c784bb0e0e 0x272c20584f30b2e 0xe4c88001135e 0x5d433b81811165))))))) (q (q (q (q (q (q (w 0x7444fe8bf5104a 0x5143f487e71712 0x25ec031807f087e 0x44d7840b0976) (w 0x195c22a403d9322 0x1b343a189c30ce6 0xf4001869f0d42 0x264425d89cb0816)) (q (w 0x26bc2cb88d30b1e 0x5f43bb40038002 0x48c0734099825a 0x70c0bb809900c2) (w 0x1bd458640618746 0x22cc3a1855b03ba 0x7440ea81750c0e 0x9404281451122))) (q (q (w 0x1b6c04b809980fe 0x163c4c884bb0006 0x26bc2cb88d30746 0x3d3a001c05d0002) (w 0x26bc4e58c4f007a 0x26842aa80011322 0x16840978890807b 0x394c01b88b304ee)) (q (w 0x5a40b588010296 0xf436d81530132 0x12ec4d088c11386 0x234c1d1858f1322) (w 0xde00089af0b2e 0x53419e86b51635 0xdc00186df013a 0x163c2cb88d30746)))) (q (q (q (w 0xe02e8001135e 0x1a3429e86751621 0x1ec40040378d1e 0x1d0c340804e807b) (w 0x13e35684eb05ce 0x1b341a481711385 0x129c02785110d3e 0x2424f80b8809f)) (q (w 0x1ee27484eb05ce 0x1444366863b0405 0xdf40278e0d00f6 0x272c20583b7051a) (w 0xf44c88001135e 0xd0a027c12102c2 0x332a03dc3b1181e 0xf403d804f08be))) (q (q (w 0xb5406782f71122 0x22cc0908161006e 0x18c2a485590ab6 0x38e421f85c707aa) (w 0x2e244218855103e 0x203440889f513fa 0x272c3f0840b085a 0x170c52289cf12f6)) (q (w 0x44d789910976 0x388c38a403789e6 0x208440f89fd13ea 0x296c473403d9bda) (w 0x6ac0d3828d014a 0x3ea027c0611002 0x5d41468a2d00ce 0x58403f84eb0232))))) (q (q (q (q (w 0x1b6c0008575009e 0x3cc08b404f8242 0x17ac3108b2f0306 0x5c44e186cd02a6) (w 0x101428d869309b6 0x207c3e089fd13ea 0x12ec61981db1042 0x54c10e40678db6)) (q (w 0xdf40be819500a6 0x14e0978283051a 0x14c44880670511 0x156c459812102c2) (w 0x14e00089af007a 0xbdc04f80671121 0xd0c1468123035a 0x58466580530742))) (q (q (w 0x156c45981210a92 0x44d78185007a 0x62c2ff405391a6 0x1b340a985eb01de) (w 0x1a4c0b881131386 0x207c4fe89f50a36 0x2144488c331042 0x13c4698053004a)) (q (w 0x15242ad88b30242 0x26bc4c88037007a 0x155401e40258002 0x264400180251342) (w 0xe00089af00ba 0x23c25880dd1121 0x209c56685cd0b5e 0x54438886f0f2e)))) (q (q (q (w 0x22cc02a855b03b2 0x3d3407e812102ba 0x165c0b5801102d2 0x25c4e188d30cae) (w 0x4600089af018e 0x195c044815b1385 0x21bc73180151122 0x1a0c55c882103e6)) (q (w 0x13740848b2b04fe 0x26842aa8001135e 0x12200ac08b0022 0x22c0b081d109f6) (w 0x9d41248a76804b 0x20f42f38f250a6a 0x181c07c861a806f 0x12c43ee81df019a))) (q (q (w 0x1843d0844f03a6 0x272c22c81670db6 0x101401b83d507c2 0x297441a851d09f2) (w 0x1c64432886b13ea 0x47404189c30cae 0x165401288010296 0x273c4bd858f0b22)) (q (w 0x6bc2aa89af09ba 0x1c1c0c789590746 0x444d080151166 0x402e80030116) (w 0x1c64132885e802b 0x27f45bb881f07a6 0x96085880d13ea 0x10cc00a8c2713c2)))))) (q (q (q (q (q (w 0x26842aa8001135e 0x174001808b0022 0x343c0128c26802b 0x26bc2cb855512b2) (w 0x2efc40640258002 0x27414289e11386 0x544698597004a 0x22c00889a10aaa)) (q (w 0x44d780030866 0xdf44f8400380ba 0x13ac08c8511034e 0x25c4d0401582ea) (w 0x77401c8e62806f 0xe625d806d05ba 0x2c3c12882530255 0x21b43ea8775065e))) (q (q (w 0x1d0c37a871510e2 0x34f2024c6db05da 0xb740ed8b45006a 0x256201ac4bb00da) (w 0x272c0e6840b00ea 0xa9a029c001135e 0x17438382ed012e 0x19e7b3895880c3)) (q (w 0x1ca4544406180c2 0x74427580d701ee 0x1e4400897d03aa 0x12401c889100e2) (w 0x257c4e185eb0d9a 0x1c1c19382ed054e 0x156c36d83a30976 0x53413d40759166)))) (q (q (q (w 0x2264ac8083928a 0x163c029806100ea 0xc4c8805d0746 0xa3464680e680c3) (w 0x144425386bb1b8e 0x19ec02440758746 0x85403a85490ad6 0x1b340b0880107f6)) (q (w 0x257c4e185eb0242 0x712024c3a300a6 0x1c1c02489a10086 0x26441d180530976) (w 0x484015404980ce 0x11041ea849a8057 0x1bd438a886b15e6 0x15242b5867b0e86))) (q (q (w 0x264425d81210056 0x19e03186db0746 0x57c729804d03a9 0x1dbc5528ba0809b) (w 0x5940a6895905da 0xae41eb8459009a 0x19c4d0804309ba 0x14c030804900c6)) (q (w 0x25ec2c785910b2a 0x44d78707139e 0xc1d189910976 0x294400404d80ba) (w 0x1240b08807038e 0x264403380528093 0x2ebc21640618746 0x28e4d789910816))))) (q (q (q (q (w 0x1a7442a8c570d0d 0x203440882211aea 0x144426d851b13d2 0x270c2f486cd07ea) (w 0x26bc4bd82ed12be 0x29a052c84b0002 0x25640a682f506fa 0x16fc05189cb014a)) (q (w 0x177c3c38061100e 0x22cc090804900c6 0x15642aa855b1342 0x134522803d0a92) (w 0x44d789cf12f6 0x17400189910976 0x155423889a08093 0x165c01e855b1166))) (q (q (w 0x44d7899111a6 0x1fc40fc81f6809b 0xf5400c8d1b0ebe 0x45c07284eb0a22) (w 0xd4448807100f2 0x257c4e185eb0d9a 0x44d7859712f6 0x237408b401980c6)) (q (w 0x25644a2839d00a2 0x1fd44e586db0032 0x13403185df0146 0x156c4d088b30242) (w 0xf42a485590aaa 0x1244698597148a 0x273c4bd89910976 0x44d7800300ba)))) (q (q (q (w 0xdc07a88b28033 0x1f444218272806b 0x40c4af87f90f9a 0xf62aa876f0216) (w 0x34bc5eb87cd1aa1 0x1dbc085875d078a 0x16542c882ed0aaa 0x36ac0f982ee8093)) (q (w 0x1c64400887107e6 0x42c314865d02c2 0x270c02480fd0206 0xf44af876f1396) (w 0x10cc38389cf12f6 0x1262aa8001135e 0x58419c8f5b1ca5 0x163c0248959029a))) (q (q (w 0x3c9c37c8e8a8093 0x42c40a880d0796 0x257c5d082210206 0x27a4613803d13c2) (w 0x155426e82ed18c6 0x167c02b8394807b 0xce407e8e53009b 0xf44ac814d02c2)) (q (w 0xd42aa83a30092 0x273c4bd803709ba 0x1262198001135e 0x22ca028c58f0eb5) (w 0xf2030c9a10c9a 0x31c4d082a700a2 0x2564176895f1386 0x273c4bd83a3128a))))))))) (q (q (q (q (q (q (q (q (w 0x10cc00089af0e0e 0x20403b8801022e 0x37c44d7403d8092 0x203428d40499342) (w 0xfcc0e781f30eb2 0x44d7895f1386 0x22440248915023a 0x2afc72d88b303b6)) (q (w 0x268426e8555004a 0x26bc2cb84330022 0x24e2012c8d30002 0x34c090864d011e) (w 0x156c3c089a11166 0x396c41585490aaa 0x76c2608597168a 0x1dc448811705ba))) (q (q (w 0x9403180870102 0x26bc00c803d11a6 0xe001805d0002 0x2044008f5d12f9) (w 0x5e200cc0971526 0x234c09e89590696 0x275c53a813300e6 0x44d78025803a)) (q (w 0x2f441e1403d8006 0x2143968af48093 0x1244d0809700c6 0x12ec4e788b30ab6) (w 0x16444c889cb0816 0x12600089af0b2a 0x122028c07f1ad5 0x1bac41040498126)))) (q (q (q (w 0x17625d85c701d2 0x5d407d86a70029 0x58403f808509d6 0x156c4d088b30242) (w 0x17200ac5490aaa 0x544c889cb0092 0x5a2024c001135e 0xc099858f0132)) (q (w 0xf436d83a30976 0x5fc0e840819322 0x5c0f681170b6e 0x104476d81831342) (w 0x17ac0a987f50c42 0x14644e18405080e 0x195432b865d0812 0x1c5438c86f50d26))) (q (q (w 0x207c52589fd13ea 0x20452285c71042 0x12ec1d180490db6 0x544c889cf12f6) (w 0x4fc09c8133007a 0x5e00089af0006 0x1b7c1c8858f142d 0x5400089af00ba)) (q (w 0x25641cd80411396 0x26440018133002e 0x25140284017807a 0x26bc02e855b1166) (w 0x6144e540418002 0x7c4d089910082 0x234c2cb813d12b2 0x26bc4c8803d002e))))) (q (q (q (q (w 0x91400181330002 0x1e417340178006 0x39a435e403d80e2 0x41a020c74911d2) (w 0x97c23a82210df2 0x1ec43ba89fd04ba 0x2c643f887e90faa 0x4e417685950a2e)) (q (w 0x12616e806d027e 0x180c08b817f1749 0x3e458781f3171a 0x272c0f887a30466) (w 0x1464af89c30d9a 0x19743b38f890a31 0x1c5438c81050d26 0x207c4fe82db13ea))) (q (q (w 0x29142ad8ded1042 0x2e0474b40718976 0x20625e806d0816 0x2084437826504f9) (w 0x15540148bd71572 0xdbc0c98d308053 0x10454483bb1386 0x4f44698a3b0746)) (q (w 0x5c0018133135e 0x44eb82cf1322 0xfe417a82a8811f 0x29d404789590696) (w 0x44d789d7003a 0x3ac2047c0030266 0x1ec43ba825b0042 0x102c113843f0fe2)))) (q (q (q (w 0x19f40a14097827e 0x214c14687b115e6 0x123434781ad10b2 0x135c16e80330caa) (w 0x1444275803d1122 0x17ac015880707ea 0x18c04b89cb0db6 0x22cc366812102c2)) (q (w 0x15242aa855b1342 0x264425d85c30266 0x270c09e88d30e0e 0xae00089af12be) (w 0x224405a80bd00a1 0x163c02481d103aa 0x25ec4e5840b00ba 0x234c4c88133139e))) (q (q (w 0xce00089af027a 0xf9c0fc87590fd1 0x145c3ae87bd1db6 0x2457588e6807b) (w 0x2f407b803d08de 0xe42c7889103a2 0x4cc4e7897b00e2 0x4e419389910976)) (q (w 0x13cc09e88d3027e 0x270c2f586db0d9a 0x2600089af12be 0x20843b680210eb1) (w 0x584033858f1bda 0xcc00488b30242 0x4fc4c8813309e6 0x26bc09e88d30746)))))) (q (q (q (q (q (w 0x1dba004c02b0002 0xac00489a11776 0x23c00b80030266 0x25141ce827a8013) (w 0xc099800912b2 0x15542ad80608013 0xfe417a82e28043 0x256436f839d0696)) (q (w 0x29d400c88d3027a 0x275c00e8a3b059e 0x38ba015c133135e 0x25f41f2817508de) (w 0x42c27d806b0052 0x1dbc15380fd1a5e 0xe8c4e180c71342 0x4e409f88d312be))) (q (q (w 0x273c4bd82ed027a 0x843838001135e 0x2882014c1330866 0xd2008c0111c92) (w 0x10246868087001a 0x163c2cb88d303aa 0xe7436f8001135e 0x1cb2006c3910d6a)) (q (w 0x22cc01a8e2b010e 0x1dc0a0804c8067 0xcc27d8117007e 0x268426e802111a6) (w 0x44d781330022 0x32415083448067 0x45c03b8057047a 0xcc55f88b309f6)))) (q (q (q (w 0x444d084dd001a 0x25644a28e1d0dbe 0x26bc01580210052 0x5c00181330002) (w 0xb345d640038012 0x5841a880e71bd6 0x2140978283013e 0x10409980528013)) (q (w 0xe8c403866f12c2 0x362006c001059e 0x1dc45bd89d505ae 0x234c2cb813d03b2) (w 0x8bc0e0400d801a 0x1e7c59e838b0666 0x272c41586db0faa 0x1f043f085cd081a))) (q (q (w 0x9404a807d11a6 0xfe44ac89cf00e6 0x12ec00684bb13ae 0x28a42a480691322) (w 0x7453a8d6d0caa 0xd8c1ae8491135e 0x25641768e7f1166 0xd6c51d8be107f2)) (q (w 0x275c00082cf0006 0x15246448014801b 0xc1b388b306b6 0x1d0c06f83528023) (w 0x15ac0274015874e 0x278421689a11396 0x24a00bc001135e 0x207c4fa80170266))))) (q (q (q (q (w 0x542c785bf1bda 0x39c0bb8f2d0022 0xa0c09681230422 0x26441ad83a3076e) (w 0xc00683671166 0x1e7c05881ba8023 0xa94276882b14ee 0x5b4004889103b6)) (q (w 0x268409081a9035a 0x15242aa854d0ab2 0x170c4c889cf12f6 0xcca004c8d30b2e) (w 0xe3c0a985eb1f0a 0x2f1c23389c3002f 0x101420386db0e22 0x146c28f89cb0d26))) (q (q (w 0x27f44fa842d1186 0x20ac410881f0faa 0xbb409e80091bda 0x26441ad897b12b2) (w 0xd9c459836506be 0x234c2cb8003001a 0x2600089af0022 0x224409981db0fc1)) (q (w 0x1fc141804b1396 0x25141ce8151013a 0x4446985970012 0xd9c459899106b6) (w 0x44d78003001a 0x119c110832e8013 0xb740958a1b0fa2 0x884016401180da)))) (q (q (q (w 0xf5c3ae8a770822 0x12ec03682dd0572 0x137455285950b22 0x4a412f402185da) (w 0x2c643f887b104ba 0x41a012c06d05ba 0xb7412f825d0442 0xaac108402980da)) (q (w 0x124433d8a770e86 0x17c3a1402b8db6 0xac473870102f6 0xae36d89cf12f6) (w 0x88420384670321 0xbc42a88c30a3e 0x37b440f882513ea 0xf5414b81ea805b))) (q (q (w 0x29dc62286cd0556 0x25ec2ac870f0086 0x17ac4488707139e 0xa6c4f880748067) (w 0x363c0084035835a 0x1b3401a856b0cf6 0xcc01089a10242 0x22440c989c30bd6)) (q (w 0xd941af89cf12f6 0xedc2ca85910976 0x14c36d82ed06b6 0x341b388b30746) (w 0x26bc2cb88d30006 0x163c00489910002 0x35472983008023 0xba418183a700aa))))))) (q (q (q (q (q (q (w 0x92010c3a3076e 0x273c00881390a2e 0x8444880091322 0x44d7859711a6) (w 0x341b388b30b1e 0x1022008c00306b6 0xe440ea8bd30d6a 0x256436f814d0672)) (q (w 0x234c1d180210022 0x44d7858f0b2e 0x341b388b306b6 0x153401940118006) (w 0x27d43c48028804b 0x20ac40f87d50f62 0x1a3c3f5854a8067 0xcc6f6870f004a))) (q (q (w 0x64c04089c31396 0xd7c4e7889100da 0x26bc001800d06ca 0x264400484bb0002) (w 0xc02012c2d50022 0x8440380a1015a 0xd6c1d183b7004a 0xc00683671166)) (q (w 0xce01982a4804b 0x213c53b8221005d 0x15042e0868f0922 0x27c1db802b05aa) (w 0x8e40d481ad00f6 0x156438780430242 0x273c4bd85490a9a 0x234c4d787070b86)))) (q (q (q (w 0x2244016835b05a2 0x4f43b889cb0066 0x273c4bd802511a6 0xd9c459836506be) (w 0x44d78003001a 0x444c880090976 0xae1ce8082804b 0x20ac06c82bb01a1)) (q (w 0xa9406d8e1b1a7a 0x1b401588d303b6 0xae4c884bb135e 0x32402d8e530dc9) (w 0x34c447e82e50426 0x359416a802b1122 0x944ac86df073a 0xd6c00080090022))) (q (q (w 0xd9c459836506be 0x52004c003001a 0x84407388b31e5a 0x4bc096812306ce) (w 0xd6c03983b713ae 0x31c337400d8746 0xb3c53a8d6d00d2 0x26bc4eb801d1476)) (q (w 0x2154385868e8023 0x563e687d10046 0xa8c33b8329109d 0x1fe4143851704f2) (w 0x31c4d08555002a 0x10cc4e782af1386 0xd942ca85910012 0x165c469800d05ba))))) (q (q (q (q (w 0xc2c78001135e 0x46c42840158982 0xb7406389c31b5a 0xc2412c40238982) (w 0x292c3d688190396 0x181a012c7cd0fa2 0x2f4c30e8621084a 0x1b6c31485eb083a)) (q (w 0x36b46b388508057 0xaca016c9c303f6 0xac01281d50266 0x268401680151396) (w 0x224416e84c10046 0xd941d18009139e 0x165c469800d05da 0xc2c78001135e))) (q (q (w 0xce427d8ad0802b 0x25644a281cd029a 0xd9c4598021002a 0x234c1d1800d0022) (w 0x44d7858f0b2e 0x46004800306b6 0x275c16780190011 0x3f432940158002)) (q (w 0x39c260859f02ee 0x48c44884dd0aaa 0xa0c01b8807025a 0xd6c045800d076e) (w 0x4400089af0012 0xc00a83671166 0x115c1f2400d8746 0x215427c8b350546)))) (q (q (q (w 0x4c3f28a4b13ea 0x2e84410881f104a 0x17b4081810b1a5e 0xb42cf8c630b8e) (w 0x8c4d084dd0aaa 0xc4e7897b05da 0x44d780090866 0x3416e80150022)) (q (w 0x361d180890982 0x21cc06e8e530349 0x8440380a10996 0x22cc0068891010e) (w 0xc1ad801506ce 0x22c022400d8012 0xb3c3a4806507f2 0x275c4d7801d14ea))) (q (q (w 0x12b46d888908027 0x20ac4b085af093e 0x4c4f280ff1396 0x19541fc829d12b2) (w 0x22cc03283250a92 0x1bec3a48a291ada 0x29d406389c31cfe 0x273c4eb801d059e)) (q (w 0x26bc004800306b6 0xa0a009c0110002 0x205444887d51bca 0x234c1ad8d0f0542) (w 0x155400089af001a 0x2404584711342 0x4c00183671166 0xa0c1508890802b)))))) (q (q (q (q (q (w 0x155400a8959073a 0xd6c04584711342 0x234c00089af0012 0x4c1b388b3001a) (w 0x6c3d240158006 0x12442b588e70352 0x1b6c3438fb10ce6 0x138c29040199396)) (q (w 0x213400c8d251bc2 0x281c3dd838b0fca 0x20344288047036a 0x195c157811b0f9a) (w 0x31c09083791386 0x10cc1ad89cf12f6 0xd941af80110012 0xc00983671166))) (q (q (w 0x34469813d05da 0x6600a8001135e 0x155461381cb13d1 0x4f400c89a109ba) (w 0x44d789cf05da 0x3446980110006 0x782006c0150026 0x25644a2839d18d2)) (q (w 0x4c1b388b3001a 0xb22001c0090006 0x1e42a14009822a 0x200410c84b6801b) (w 0x324c0ca4011842e 0x2608a800900fe 0x1b6c4e5864503f9 0x119c39c80b105b2)))) (q (q (q (w 0x1c6437a86910cba 0x4e4bd83610e2a 0x4c4358af31945 0x5ac287806307aa) (w 0x48c1e0829f0012 0x22441c58343051e 0x2d347878a01049e 0x15242b1834f0942)) (q (w 0x166c2ce8a350bc2 0x1d3c4d788d30b1e 0xd9c00889910002 0xc4dd809b13ae) (w 0x5bc0f6401592b2 0x1b3428486b7040a 0x2414f83428033 0x250a004c3bf0782))) (q (q (w 0x195c3478851004e 0x2416a80191386 0x11ec23f88910a16 0x95c2588661169a) (w 0x273c2f185dd11aa 0x26c4eb8001135e 0x4a00cc0031376 0x11e2009c7150dee)) (q (w 0x21b43cf80b30cba 0x143c1ea801310e2 0xd0c14781230012 0x280412788910716) (w 0x12c42508b4d1e1e 0x15bc24885ad0342 0x642a48563069e 0x25ec4c8874f002a))))) (q (q (q (q (w 0x26c4eb8367139e 0x44469813d1376 0x44d789590006 0x243a782688013) (w 0x242004c0031376 0x463a782630b62 0x272c23386db002d 0x28546278127080a)) (q (w 0x1f544fa886f0e32 0x1bdc37c87ff1572 0x2bc50586c31386 0xd9c176897b08d2) (w 0x4f42b0810909ba 0x4e00089af12b2 0x4c4c8808b0261 0x244d0801111a6))) (q (q (w 0x26c4eb80011166 0x26ec10680031376 0x11ec33040098006 0x22009c5dd0bc6) (w 0x4446940158062 0xc9c00189bb003e 0x5405d89910012 0x47a008c001135e)) (q (w 0x3cec35d896f122a 0x8242b88b850e8e 0x5e10d8008802b 0x26ec04e82850075) (w 0xb3c00880090006 0x27aa004c001002e 0x12841a74011899a 0x1d3c51a85e10e7e)))) (q (q (q (w 0x462b78010802f 0x22cc2b980130879 0x1eb409b80288027 0x1f143e3889113f6) (w 0x3ac4006838d0f7e 0x3f408a836717ba 0x5944eb88d31166 0x26c178864d02d2)) (q (w 0x2400089af139e 0x256400189bb05da 0x1f44503400d9322 0xf1c33d838b0256) (w 0x3a5418240198db6 0xb046ae401b8e9e 0x134c240801b072e 0x159c06087331e8a))) (q (q (w 0xc14162812a8037 0x38144f0838b1022 0x12fc00c801b0b1e 0xb543a780cd00da) (w 0xb4200dc6db027a 0x864488d3106da 0x14005808d0095 0x17ac01080cd0036)) (q (w 0x234c09e881d1396 0x270c3a780c105ee 0x90c45989cf110a 0x256417680091322) (w 0x26bc00689a1003a 0x1600189bb0002 0xa433080111121 0x27ec3d68137002e)))))))) (q (q (q (q (w 0x1f143e3838b071a 0x273c7588bdd0f7e 0xbb40048001135e 0x26ec04d89d706ce) (w 0x2e24555400d8006 0x143c50383d50fa2 0x128400b8a010716 0x10e40d0866109a6)) (q (w 0x12fc73d89c30d9a 0x26bc448806d05ba 0xd9c3a780090002 0x3407e809b13ae) (w 0xc4dd82f111a6 0x2934170400d9322 0x4600881a10cc2 0x1d3c008800d0025))) (q (q (w 0x234a006c0031376 0x44440082f70036 0x90c459874f023a 0xbb440e89cb0bd6) (w 0x22144e18001135e 0x14099800d1342 0x275c4e789591322 0x2400189bb0136)) (q (w 0xdf415f826a8027 0x6740d4836d051a 0xbdc00d800b01e2 0x12fc00980190ace) (w 0x1d3c448806d05ba 0x270c40e89cb0bd6 0x30446989cf110a 0xbb400482431166)))) (q (q (w 0x344d08001135e 0x26c4eb89590266 0xc4dd80051322 0x33401082f6800b) (w 0x268412188b3000a 0x26c4eb874f001a 0xc4dd8001135e 0x2682002c95905da)) (q (w 0x1400189bb03de 0xc9c00f89908017 0x44413d400d800a 0x234c0a681650736) (w 0x141d788b3001a 0x1600089af0016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,16643792949),(2,16644636725),(3,52),(4,16643432488),(7,249),(8,136354543083665),(10,9335169517713974960311),(55,17613609726801645126155907480527446029),(77,16980574433),(117,26297272802364132197392413),(208,136354543042764),(245,797232803100098601),(274,9445867996554674692252),(308,140752589594825),(353,62871743390167550533894278),(359,139104865665236),(376,16644841631),(387,139104864698440),(691,123709890871453),(816,136354543165644),(945,124824616379946375282081811),(970,3514653),(1047,1135011021691519029),(1118,11363757346091440709661),(1269,15101296848),(1277,3383607),(1306,15101313244),(1786,1153045214564835529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x2e00182f11375 0x1e54197806f0331 0x1f1c1c689fb0ec6 0x158445e80eb0f7e) (w 0xd9c4d084dd0212 0x26c3a789d704d2 0x25ec4ac82ed027a 0x2400089af139e)) (q (w 0x75c00280031376 0x26ec00a82ce801b 0x20bc14c81ea8027 0xe743a783bf0776) (w 0x2c469800d0026 0xc4dd80011122 0x645980050012 0xb0c06e80590899))) (q (q (w 0x684112848b0906 0x133c008874f13d6 0x4183800b010e 0x1421980031376) (w 0x28d46fa85668003 0x15dc4f540098e9e 0x400486610992 0x3c00189bb000a)) (w 0xe 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h63 h64 h76 h80 h92 h96 h108 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1762,Z2590⟩,⟨⟨(R u76 Z182 76),Z3902,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R u127 Z2852 127)⟩,⟨⟨Z466,Z4006,Z466,Z466⟩,Z1282,(R Z2142 u58 58),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,(R u96 Z1542 96),Z2375,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,Z1799,Z2644⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z498 76),Z4027,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1338 u92 92),(R Z2196 u59 59),Z3207⟩,⟨⟨Z715,(R Z4121 u60 60),Z715,Z715⟩,(R u127 (R u96 Z1588 96) 127),Z2409,Z3475⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,(R (R Z1844 u44 44) u52 52),(R Z2698 u120 120)⟩,⟨⟨Z344,Z3967,Z344,Z344⟩,(R u85 Z1157 85),(R u56 Z2031 56),(R u121 Z2974 121)⟩,⟨⟨(R Z533 u12 12),(R Z4047 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1392 u92 92),(R u101 Z2317 101),(R u127 Z3262 127)⟩,⟨⟨Z749,Z4143,Z749,Z749⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2430,Z3564⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,Z1018,(R u101 Z1892 101),Z2770⟩,⟨⟨(R Z404 u80 80),Z3986,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1216 96),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4081,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1510,Z2348,Z3322⟩,⟨Z830,Z1729,(R (R Z2486 u80 80) u108 108),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1771,Z2594⟩,⟨⟨Z186,Z3907,Z186,Z186⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z478,(R Z4012 u60 60),Z478,Z478⟩,Z1305,(R Z2164 u108 108),Z3166⟩,⟨⟨(R Z669 u69 69),Z4106,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,Z2379,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,Z1809,Z2676⟩,⟨⟨(R Z294 u69 69),Z3951,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,Z1358,(R Z2219 u108 108),(R u127 Z3239 127)⟩,⟨⟨(R Z720 u80 80),Z4126,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u127 Z1597 127),(R u127 Z2414 127),Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,Z1863,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z350 u69 69),Z3971,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1167 85),Z2048,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z542 76),Z4053,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1475 85),Z2329,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z765,Z4149,Z765,Z765⟩,(R u37 (R u1 Z1677 1) 37),(R Z2457 u44 44),Z3570⟩⟩,⟨⟨⟨Z154,Z3875,Z154,Z154⟩,Z1028,(R u101 Z1898 101),Z2798⟩,⟨⟨Z429,Z3993,Z429,Z429⟩,(R Z1231 u120 120),(R u121 Z2096 121),(R Z3099 u108 108)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4085,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1520,Z2361,Z3328⟩,⟨(R u21 (R u1 Z849 1) 21),Z1749,Z2511,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1782,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z258,(R Z3915 u60 60),Z258,Z258⟩,(R u21 Z1078 21),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z486 76),Z4018,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1313 u58 58),Z2168,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z678,(R Z4111 u60 60),Z678,Z678⟩,(R (R Z1577 u32 32) u63 63),Z2383,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,Z1817,Z2683⟩,⟨⟨Z308,Z3956,Z308,Z308⟩,(R u21 Z1133 21),Z2011,(R u121 Z2939 121)⟩,⟨⟨Z510,Z4038,Z510,Z510⟩,(R (R Z1366 u28 28) u59 59),Z2276,(R u127 Z3245 127)⟩,⟨⟨Z731,Z4131,Z731,Z731⟩,(R u96 Z1636 96),(R u127 Z2418 127),Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z378,Z3975,Z378,Z378⟩,(R u85 Z1171 85),(R Z2058 u120 120),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z546 76),Z4057,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1487 85),Z2336,Z3302⟩,⟨⟨(R Z773 u80 80),(R Z4157 u60 60),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2461 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3879,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1037 u92 92),(R u37 Z1910 37),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2112,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1532,Z2367,Z3335⟩,⟨(R u85 (R u65 Z875 65) 85),Z1753,(R (R Z2563 u52 52) u58 58),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,Z930,Z1788,Z2630⟩,⟨⟨(R Z272 u5 5),Z3942,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4023,Z492,Z492⟩,Z1332,(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,(R u96 Z1584 96),Z2391,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R Z1840 u44 44),Z2693⟩,⟨⟨Z333,Z3962,Z333,Z333⟩,(R u21 Z1144 21),(R u56 Z2025 56),(R u121 Z2943 121)⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R Z1388 u92 92),(R u101 Z2304 101),(R u127 Z3258 127)⟩,⟨⟨Z743,Z4136,Z743,Z743⟩,(R u96 (R Z1654 u92 92) 96),(R u127 Z2425 127),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56)⟩,⟨⟨Z398,Z3982,Z398,Z398⟩,(R u56 Z1192 56),(R Z2063 u120 120),(R u121 Z3029 121)⟩,⟨⟨Z554,(R Z4062 u60 60),Z554,Z554⟩,Z1496,Z2343,Z3317⟩,⟨Z781,Z1724,(R Z2482 u108 108),Z3613⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3898,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 (R Z1059 u5 5) 21),Z1931,(R Z2832 u63 63)⟩,⟨⟨(R u65 Z450 65),Z4001,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z648,Z4094,Z648,Z648⟩,(R u96 Z1538 96),Z2371,Z3351⟩,⟨Z897,Z1757,Z2579,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1763,Z2591⟩,⟨⟨Z183,Z3904,Z183,Z183⟩,(R u85 Z1065 85),(R u101 Z1936 101),(R Z2855 u120 120)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,Z1288,(R (R Z2143 u44 44) u58 58),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z665 u69 69),Z4103,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1543,Z2376,Z3401⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,Z1800,Z2645⟩,⟨⟨Z290,Z3948,Z290,Z290⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z499 76),Z4028,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1339,Z2214,Z3208⟩,⟨⟨Z717,Z4122,Z717,Z717⟩,(R u127 (R u96 Z1589 96) 127),(R u127 Z2411 127),Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,Z1850,(R Z2699 u120 120)⟩,⟨⟨Z346,Z3968,Z346,Z346⟩,(R u85 Z1158 85),Z2042,(R u121 Z2975 121)⟩,⟨⟨(R Z534 u12 12),Z4048,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1393,(R u101 Z2320 101),(R u127 Z3263 127)⟩,⟨⟨Z761,(R Z4145 u60 60),Z761,Z761⟩,Z1659,Z2435,Z3566⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1022,(R u101 Z1894 101),Z2771⟩,⟨⟨(R Z405 u80 80),Z3990,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1219 96),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4082,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1517,Z2356,Z3323⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,(R (R Z2487 u80 80) u108 108),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,Z1773,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u76 Z187 76),Z3908,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1073 85),(R u101 Z1940 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z479,Z4013,Z479,Z479⟩,(R (R Z1310 u28 28) u58 58),(R Z2165 u108 108),Z3167⟩,⟨⟨(R Z670 u69 69),Z4107,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,Z2380,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,Z1811,Z2677⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),(R Z2220 u108 108),(R u127 Z3240 127)⟩,⟨⟨(R Z721 u80 80),Z4127,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u127 Z1598 127),Z2415,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,Z986,(R Z1865 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),Z2050,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z543 76),Z4054,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1478 85),Z2330,(R u127 Z3296 127)⟩,⟨⟨Z766,(R Z4151 u60 60),Z766,Z766⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,Z1031,(R u101 Z1901 101),Z2799⟩,⟨⟨(R u65 Z434 65),Z3994,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u121 Z2100 121),(R Z3100 u92 92)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4086,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1527 96),Z2362,Z3330⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,(R u121 Z2516 121),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1784,Z2624⟩,⟨⟨Z261,Z3916,Z261,Z261⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z488 76),Z4020,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1314 u28 28) u58 58),(R Z2169 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z688,Z4112,Z688,Z688⟩,(R u96 Z1580 96),Z2386,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1818,Z2687⟩,⟨⟨Z309,(R Z3958 u60 60),Z309,Z309⟩,(R u21 Z1140 21),Z2016,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,(R Z1367 u59 59),(R u37 Z2278 37),(R u127 Z3247 127)⟩,⟨⟨Z734,Z4133,Z734,Z734⟩,(R u96 Z1641 96),(R u127 Z2420 127),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z379,(R Z3978 u60 60),Z379,Z379⟩,Z1180,(R Z2060 u120 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u76 Z547 76),Z4058,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1488 85),Z2340,(R u96 Z3303 96)⟩,⟨⟨(R Z774 u80 80),Z4158,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2463,Z3578⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,(R Z1039 u92 92),(R u37 Z1911 37),Z2806⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),Z2117,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1533,Z2368,Z3337⟩,⟨Z883,Z1754,(R (R Z2565 u52 52) u58 58),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1796,Z2641⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,(R u85 Z1105 85),Z1983,(R u57 Z2928 57)⟩,⟨⟨Z495,Z4024,Z495,Z495⟩,(R Z1335 u92 92),(R (R Z2193 u44 44) u59 59),Z3193⟩,⟨⟨Z703,Z4117,Z703,Z703⟩,(R u96 Z1585 96),Z2395,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,(R Z1841 u52 52),(R Z2694 u120 120)⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u21 Z1145 21),(R u56 Z2028 56),(R u121 Z2944 121)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R Z1389 u92 92),(R u101 Z2307 101),(R u127 Z3259 127)⟩,⟨⟨Z746,(R Z4138 u60 60),Z746,Z746⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2426,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1889 101),(R u56 Z2766 56)⟩,⟨⟨(R Z400 u80 80),Z3983,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u56 Z1195 56),Z2064,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,Z1500,Z2345,Z3318⟩,⟨Z786,Z1726,(R (R Z2483 u80 80) u108 108),Z3620⟩⟩,⟨⟨⟨Z179,Z3899,Z179,Z179⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u127 Z2849 127)⟩,⟨⟨Z455,Z4002,Z455,Z455⟩,(R u121 Z1271 121),(R Z2139 u44 44),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z654,(R Z4097 u60 60),Z654,Z654⟩,(R u96 Z1539 96),Z2372,Z3375⟩,⟨Z898,Z1758,Z2583,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1765,Z2592⟩,⟨⟨(R u76 Z184 76),Z3905,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,Z1294,Z2152,(R u121 Z3150 121)⟩,⟨⟨(R Z666 u69 69),Z4104,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1544,Z2377,Z3408⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1801,Z2646⟩,⟨⟨Z291,Z3949,Z291,Z291⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z500 76),Z4029,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1340 u92 92),(R Z2217 u108 108),Z3209⟩,⟨⟨(R Z718 u80 80),Z4124,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u127 Z1592 127),Z2412,Z3500⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,Z983,Z1854,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3969,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1159 85),Z2044,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z539 76),Z4051,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u21 Z1449 21),(R u101 Z2322 101),(R u127 Z3291 127)⟩,⟨⟨Z762,Z4146,Z762,Z762⟩,(R u37 (R u1 Z1666 1) 37),Z2444,Z3568⟩⟩,⟨⟨⟨Z148,Z3873,Z148,Z148⟩,Z1025,(R u101 Z1895 101),Z2796⟩,⟨⟨Z406,Z3991,Z406,Z406⟩,(R u96 Z1222 96),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4083,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1518,Z2358,Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,Z2488,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1774,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z190,Z3909,Z190,Z190⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4014,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1311 u28 28) u58 58),(R Z2166 u108 108),Z3168⟩,⟨⟨Z671,Z4108,Z671,Z671⟩,Z1565,Z2381,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1813,Z2681⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,(R (R Z1364 u28 28) u59 59),(R Z2221 u108 108),(R u127 Z3242 127)⟩,⟨⟨(R Z723 u80 80),Z4128,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u127 Z1599 127),(R u127 Z2416 127),Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,Z988,(R Z1866 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,(R u85 Z1169 85),Z2052,(R u121 Z2980 121)⟩,⟨⟨(R u76 Z544 76),Z4055,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1481 85),Z2332,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z771 u80 80),Z4152,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z437 65),Z3995,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,(R u96 Z1529 96),Z2365,Z3331⟩,⟨(R u85 (R u65 Z868 65) 85),Z1751,Z2541,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z928,Z1785,Z2626⟩,⟨⟨Z262,Z3940,Z262,Z262⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z489 76),Z4021,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1319,Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z693,Z4114,Z693,Z693⟩,(R u96 Z1582 96),Z2387,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1822,Z2688⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,(R u21 Z1141 21),(R u56 Z2019 56),(R u121 Z2941 121)⟩,⟨⟨Z524,Z4040,Z524,Z524⟩,Z1381,(R u37 Z2290 37),(R u127 Z3252 127)⟩,⟨⟨Z736,Z4134,Z736,Z736⟩,(R u96 Z1647 96),Z2421,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1001,(R Z1870 u108 108),Z2753⟩,⟨⟨Z382,Z3979,Z382,Z382⟩,Z1182,(R Z2061 u120 120),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z548 76),Z4059,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1490 85),Z2341,(R u96 Z3306 96)⟩,⟨⟨(R Z775 u80 80),Z4159,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1712,Z2464,Z3579⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3896,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),Z2124,Z3105⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,Z1536,Z2369,Z3339⟩,⟨Z894,Z1755,(R (R Z2567 u52 52) u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,Z1797,Z2642⟩,⟨⟨Z285,Z3944,Z285,Z285⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z496 76),Z4025,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1336 u92 92),(R (R Z2194 u44 44) u59 59),Z3205⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,(R u127 (R u96 Z1586 96) 127),Z2400,Z3465⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,Z979,(R (R Z1842 u44 44) u52 52),(R Z2695 u120 120)⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,Z1154,Z2029,(R u121 Z2945 121)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R Z1390 u92 92),(R u101 Z2310 101),(R u127 Z3260 127)⟩,⟨⟨Z747,Z4139,Z747,Z747⟩,(R u96 (R Z1656 u80 80) 96),(R u127 Z2427 127),Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1890 101),(R u56 Z2767 56)⟩,⟨⟨(R Z401 u80 80),Z3984,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u56 Z1201 56),(R u57 Z2067 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,Z1506,Z2346,Z3319⟩,⟨Z792,Z1727,(R (R Z2484 u80 80) u108 108),Z3632⟩⟩,⟨⟨⟨Z180,Z3900,Z180,Z180⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u127 Z2850 127)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R u121 Z1274 121),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z656,(R Z4098 u60 60),Z656,Z656⟩,(R u96 Z1540 96),Z2373,Z3380⟩,⟨Z899,Z1760,Z2588,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1770,Z2593⟩,⟨⟨(R u76 Z185 76),Z3906,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z477,(R Z4011 u60 60),Z477,Z477⟩,Z1296,Z2161,Z3158⟩,⟨⟨(R Z668 u69 69),Z4105,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,Z2378,Z3410⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,Z945,Z1808,Z2675⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z501 76),(R Z4031 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1341,(R Z2218 u108 108),Z3210⟩,⟨⟨(R Z719 u80 80),Z4125,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u127 Z1595 127),Z2413,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3792,(R u1 Z102 1),(R u1 Z102 1)⟩,Z984,Z1856,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3970,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),Z2046,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z541 76),Z4052,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1462 21),Z2325,(R u127 Z3293 127)⟩,⟨⟨Z763,Z4148,Z763,Z763⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨Z151,Z3874,Z151,Z151⟩,Z1027,(R u101 Z1896 101),Z2797⟩,⟨⟨(R u1 Z408 1),Z3992,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1225 96),(R u121 Z2093 121),Z3089⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4084,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1519,Z2359,Z3327⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,(R u57 Z2490 57),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1775,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z247,Z3910,Z247,Z247⟩,Z1076,Z1957,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4017,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1312 u28 28) u58 58),(R Z2167 u108 108),Z3178⟩,⟨⟨Z674,Z4109,Z674,Z674⟩,Z1570,Z2382,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1814,Z2682⟩,⟨⟨Z305,Z3954,Z305,Z305⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨Z505,Z4037,Z505,Z505⟩,(R (R Z1365 u28 28) u59 59),Z2222,(R u127 Z3243 127)⟩,⟨⟨Z724,(R Z4130 u60 60),Z724,Z724⟩,(R u96 Z1634 96),Z2417,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z370,Z3974,Z370,Z370⟩,(R u85 Z1170 85),Z2055,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z545 76),Z4056,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1482 85),Z2335,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z772 u80 80),(R Z4156 u60 60),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2460 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1036 u92 92),Z1905,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R u96 Z1530 96),Z2366,Z3333⟩,⟨(R u85 (R u65 Z873 65) 85),Z1752,(R (R Z2562 u52 52) u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,Z929,Z1787,Z2627⟩,⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4022,Z491,Z491⟩,Z1331,Z2188,(R Z3183 u58 58)⟩,⟨⟨Z694,Z4115,Z694,Z694⟩,(R u127 (R u96 Z1583 96) 127),Z2389,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R (R Z1839 u44 44) u52 52),Z2689⟩,⟨⟨Z332,Z3961,Z332,Z332⟩,(R u21 Z1142 21),(R u56 Z2023 56),(R u121 Z2942 121)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1384,Z2299,(R u127 Z3257 127)⟩,⟨⟨Z741,Z4135,Z741,Z741⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u127 Z2424 127),Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1010 u28 28),(R u37 Z1873 37),(R u56 Z2764 56)⟩,⟨⟨Z385,Z3981,Z385,Z385⟩,(R u56 Z1189 56),(R Z2062 u120 120),(R u121 Z3028 121)⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,(R u85 Z1493 85),Z2342,(R u96 Z3309 96)⟩,⟨⟨Z779,(R Z4165 u60 60),Z779,Z779⟩,Z1723,Z2475,Z3610⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3897,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1041 u92 92),(R u37 Z1915 37),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),Z2135,(R u57 Z3111 57)⟩,⟨⟨Z647,Z4093,Z647,Z647⟩,(R u96 Z1537 96),Z2370,Z3341⟩,⟨Z896,Z1756,Z2577,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,Z936,Z1798,Z2643⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z497 76),Z4026,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1337 u92 92),(R (R Z2195 u44 44) u59 59),Z3206⟩,⟨⟨Z706,Z4119,Z706,Z706⟩,(R u96 Z1587 96),(R Z2406 u63 63),Z3467⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,Z980,(R (R Z1843 u44 44) u52 52),(R Z2696 u120 120)⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R u85 Z1156 85),(R u56 Z2030 56),(R u121 Z2973 121)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R Z1391 u92 92),(R u101 Z2311 101),(R u127 Z3261 127)⟩,⟨⟨Z748,Z4141,Z748,Z748⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u127 Z2428 127),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1891 101),(R u56 Z2768 56)⟩,⟨⟨(R Z403 u80 80),Z3985,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1213 96),(R u57 Z2070 57),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u76 Z593 76),Z4080,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1507,Z2347,Z3321⟩,⟨(R (R Z798 u12 12) u32 32),Z1728,(R Z2485 u80 80),Z3635⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3901,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2851⟩,⟨⟨Z465,Z4004,Z465,Z465⟩,(R u121 Z1277 121),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,(R u96 Z1541 96),Z2374,Z3397⟩,⟨Z901,Z1761,Z2589,Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

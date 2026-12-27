import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819341499) (lf 9003074085041039229092) (lf 3391859)) (node (lf 30238650327047) (lf 125908377215173) (lf 1007699) (lf 14227767331)) (node (lf 1026915284316102818) (lf 16040730831) (lf 17249018081) (lf 15301640259)) (node (lf 7449468967) (lf 53332555816989) (lf 3547567) (lf 7449468967))) (node (node (lf 1368199) (lf 16980091053) (lf 9076870068535266164902) (lf 86871082516496)) (node (lf 51129505521691) (lf 127008023060679) (lf 2056403) (lf 2064547)) (node (lf 127004935774343) (lf 53331750363153) (lf 3326223) (lf 16644636744)) (node (lf 3288703017) (lf 139103053717661) (lf 3375445) (lf 3288703017))) (node (node (lf 9887797121270329483268) (lf 105015911309471) (lf 1007723) (lf 100066027552796)) (node (lf 104464276209806) (lf 15638012101) (lf 16712130743) (lf 12080144436)) (node (lf 15637815465) (lf 14698602707) (lf 3227941) (lf 16913186902)) (node (lf 12282388627) (lf 123710025195679) (lf 3375457) (lf 12282388627))) (node (node (lf 1204243) (lf 1614019) (lf 7449927727) (lf 117658348077086)) (node (lf 1466531) (lf 7315628109) (lf 139104127525053) (lf 117659958689846)) (node (lf 3020201997) (lf 1108007568553951430) (lf 3375413) (lf 2031851)) (node (lf 11437260579666835947542) (lf 123709958095056) (lf 3408231) (lf 11437260579666835947542)))) (node (node (node (lf 1204359) (lf 1548349) (lf 9003074085041038983332) (lf 3449251)) (node (lf 10256632915856606773254) (lf 1026937276964839618) (lf 679987) (lf 15033172003)) (node (lf 30239724216359) (lf 13893165199) (lf 3195139) (lf 1925187)) (node (lf 12819243183) (lf 53332555702301) (lf 3342663) (lf 12819243183))) (node (node (lf 13356032135) (lf 9298010295745849426076) (lf 128108608659625) (lf 100065222246416)) (node (lf 10478164982626875817996) (lf 7896134315035445444742) (lf 9224480056518695862450) (lf 13087604776)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3424531) (lf 125358553464916)) (node (lf 11879686313) (lf 1826911) (lf 3490133) (lf 11879686313))) (node (node (lf 25840603766799) (lf 17248542897) (lf 1941613) (lf 123155772080156)) (node (lf 18144022470673) (lf 1695949) (lf 1153058410315284712) (lf 117659824472116)) (node (lf 1417379) (lf 186923151433810) (lf 3408169) (lf 15772418144)) (node (lf 11363464596172608782372) (lf 122610245099679) (lf 3490145) (lf 11363464596172608782372))) (node (node (lf 1728659) (lf 1613893) (lf 7449927727) (lf 16644292638)) (node (lf 55528357437477) (lf 14832738501) (lf 9445872513899808129212) (lf 12214689846)) (node (lf 15906250925) (lf 135254830145734) (lf 3506485) (lf 15906250925)) (node (lf 105015642841255) (lf 1859683) (lf 3539303) (lf 105015642841255)))) (node (node (node (lf 1597587) (lf 12685107381) (lf 1612345298024710182) (lf 3359103)) (node (lf 10404369013426501156891) (lf 47833655336967) (lf 2007267) (lf 15435874339)) (node (lf 56628540203047) (lf 1712209) (lf 3326211) (lf 2064579)) (node (lf 11745419407) (lf 139103053766869) (lf 3457353) (lf 11745419407))) (node (node (lf 1384593) (lf 4228309039) (lf 136904835899561) (lf 117657408552976)) (node (lf 12684861595) (lf 1477224663142154308) (lf 16712114357) (lf 123156577386536)) (node (lf 31339370061861) (lf 1728595) (lf 3375389) (lf 16644735060)) (node (lf 3691421747) (lf 6510338135) (lf 3424599) (lf 3691421747))) (node (node (lf 113810124955783) (lf 140750240579760) (lf 13429720636300764741676) (lf 16912711708)) (node (lf 1297054836638056464) (lf 1695939) (lf 140754200477928) (lf 12080472116)) (node (lf 1925295) (lf 1098999269653364932) (lf 3522857) (lf 15772450916)) (node (lf 1387141674337476644) (lf 1004422578034032798) (lf 3342691) (lf 1387141674337476644))) (node (node (lf 1745043) (lf 55531042054213) (lf 7315529777) (lf 12080021539)) (node (lf 55528894341157) (lf 1695823) (lf 210014909087838) (lf 13422362691)) (node (lf 15906349229) (lf 14967087323) (lf 3424567) (lf 15906349229)) (node (lf 135252212596902) (lf 1876069) (lf 3285391) (lf 135252212596902)))) (node (node (node (lf 1170973288927690757) (lf 12685058221) (lf 9076870068535266394310) (lf 3473791)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 2023651) (lf 1925283)) (node (lf 100617059377319) (lf 5436448841) (lf 3514795) (lf 125357748158536)) (node (lf 16040452239) (lf 139103322218701) (lf 3244363) (lf 16040452239))) (node (node (lf 15944059559941) (lf 12819325087) (lf 1117020815994978472) (lf 16912613392)) (node (lf 18144022454295) (lf 180325276262470) (lf 16443547861) (lf 15771959336)) (node (lf 1333096279248805926) (lf 6107619411) (lf 3440927) (lf 126458199326806)) (node (lf 3691405331) (lf 6376087639) (lf 3359067) (lf 3691405331))) (node (node (lf 10035389090458612408334) (lf 565315) (lf 1135037413930401964) (lf 100066161770526)) (node (lf 417827) (lf 1053962173398220994) (lf 1007675) (lf 12214362166)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3309867) (lf 15772467302)) (node (lf 34638441930775) (lf 12986944728738600452128) (lf 3457381) (lf 34638441930775))) (node (node (lf 116560313417874) (lf 55531042021381) (lf 1657385143260282928) (lf 1335363)) (node (lf 125905692598437) (lf 7449731087) (lf 1720442135247568958) (lf 14362001475)) (node (lf 4228259887) (lf 14698569883) (lf 3473723) (lf 4228259887)) (node (lf 1531963) (lf 1603340847750348836) (lf 3457393) (lf 1531963))))) (node (node (node (node (lf 155653) (lf 12685107355) (lf 8707908163813707907236) (lf 3506547)) (node (lf 47830836371463) (lf 125908377247941) (lf 1007667) (lf 14228414548)) (node (lf 1026919682362613922) (lf 14027448463) (lf 141304157634784) (lf 15302418532)) (node (lf 4228243471) (lf 51133398294557) (lf 3178821) (lf 4228243471))) (node (node (lf 1630343) (lf 16980091037) (lf 9076870067985174806694) (lf 10939924496)) (node (lf 33537051025421) (lf 118210990497927) (lf 2056371) (lf 98967321215016)) (node (lf 127005875364007) (lf 5436416017) (lf 3440913) (lf 16913072200)) (node (lf 3288670225) (lf 139103053652125) (lf 3391829) (lf 3288670225))) (node (node (lf 95118293082253) (lf 105015642808479) (lf 1941739) (lf 10469531676)) (node (lf 122056462254222) (lf 15638077641) (lf 16577781975) (lf 13087703092)) (node (lf 1044931881915957412) (lf 14430134419) (lf 3227943) (lf 125359358771296)) (node (lf 12550824083) (lf 123710025162959) (lf 3408225) (lf 12550824083))) (node (node (lf 10109185075051814371347) (lf 1630403) (lf 909391) (lf 123155906297886)) (node (lf 1859747) (lf 14027432133) (lf 9445872513900345131228) (lf 123157516910646)) (node (lf 7315365933) (lf 122060220809414) (lf 3391797) (lf 2064491)) (node (lf 11437233557518980268054) (lf 140752589668572) (lf 3424615) (lf 11437233557518980268054)))) (node (node (node (lf 1335431) (lf 33539064504349) (lf 1892455) (lf 3187075)) (node (lf 17044376608787) (lf 1630279) (lf 1666398938913718322) (lf 15033720928)) (node (lf 56628003282983) (lf 16040845519) (lf 3227907) (lf 2031683)) (node (lf 11879702671) (lf 123709890978005) (lf 3375433) (lf 11879702671))) (node (node (lf 1187975) (lf 1564735) (lf 136904835915977) (lf 9664225296)) (node (lf 10478164998020239958042) (lf 8486430125394151096454) (lf 16980582645) (lf 109962437656616)) (node (lf 1384489) (lf 123709085556937) (lf 3522835) (lf 126458065109076)) (node (lf 11879686289) (lf 53332690034775) (lf 3539285) (lf 11879686289))) (node (node (lf 9961593105864873598982) (lf 12752224432) (lf 7315693645) (lf 125354795368476)) (node (lf 53328528793629) (lf 1679555) (lf 1153058410315284712) (lf 123157382692916)) (node (lf 1532077) (lf 186922681647172) (lf 3424553) (lf 16644833376)) (node (lf 1387141674337476658) (lf 122609976598687) (lf 3514795) (lf 1387141674337476658))) (node (node (lf 14161240211) (lf 46734412161093) (lf 131407143362735) (lf 16912728094)) (node (lf 29139809902597) (lf 15906480325) (lf 9335178535360133824700) (lf 15772074038)) (node (lf 12684992677) (lf 1108007568553951430) (lf 3522869) (lf 12684992677)) (node (lf 104465887019174) (lf 6913040483) (lf 3178861) (lf 104465887019174)))) (node (node (node (lf 106663500726406) (lf 12685107357) (lf 1612349146650951718) (lf 3383707)) (node (lf 102815008792731) (lf 56629748359175) (lf 2007251) (lf 15436374118)) (node (lf 56628540137479) (lf 53331750412361) (lf 3350935) (lf 116561655005256)) (node (lf 16040452263) (lf 139103053766813) (lf 3490121) (lf 16040452263))) (node (node (lf 1646737) (lf 4228309023) (lf 136904835670185) (lf 123154966773776)) (node (lf 14832345243) (lf 1477224663142154308) (lf 16980549861) (lf 125355600674856)) (node (lf 10920724719606218145828) (lf 5839167571) (lf 3391773) (lf 16913170516)) (node (lf 3959857203) (lf 53332690001951) (lf 3473751) (lf 3959857203))) (node (node (lf 113811198828687) (lf 17181425840) (lf 139104127590605) (lf 10603487262)) (node (lf 1335331) (lf 1794255) (lf 140754200461544) (lf 15772057652)) (node (lf 1532067) (lf 1761367) (lf 3162411) (lf 16644866148)) (node (lf 12685058213) (lf 1843297) (lf 3375461) (lf 12685058213))) (node (node (lf 1482909) (lf 46734143692805) (lf 202317522370640) (lf 12080930868)) (node (lf 55528894275589) (lf 5436465223) (lf 210014909087806) (lf 13423370312)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3473719) (lf 8707709976289488437388)) (node (lf 135252682399910) (lf 1603340847750594628) (lf 3375473) (lf 135252682399910)))) (node (node (node (lf 1105927) (lf 12685058205) (lf 9076870068535266394278) (lf 3506559)) (node (lf 981886983818403986) (lf 98531217821735768159698950) (lf 2023635) (lf 2031651)) (node (lf 127005338443943) (lf 6510223437) (lf 3547567) (lf 126457259802696)) (node (lf 8781505959783715618958) (lf 123709890863261) (lf 3293515) (lf 8781505959783715618958))) (node (node (lf 24740957921293) (lf 12819292335) (lf 893035) (lf 86871887822876)) (node (lf 17044242358287) (lf 180325276262468) (lf 16443547829) (lf 16644374568)) (node (lf 1333096279248805924) (lf 5839151123) (lf 3522847) (lf 14362173526)) (node (lf 12282405043) (lf 6376054863) (lf 3391835) (lf 12282405043))) (node (node (lf 10035389090458612408332) (lf 581699) (lf 1957999) (lf 10603749406)) (node (lf 811043) (lf 1679437) (lf 16980599003) (lf 13087719478)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3326251) (lf 16644882534)) (node (lf 31339772698647) (lf 1585320401457250336) (lf 3506533) (lf 31339772698647))) (node (node (lf 30238650327059) (lf 97926681079912863791333380) (lf 202317522141232) (lf 1597603)) (node (lf 125906229469349) (lf 100949364644900102929432590) (lf 141304224751841) (lf 14362894422)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3178813) (lf 7449485359)) (node (lf 4228358203) (lf 130307766132933) (lf 3482023) (lf 4228358203))))) (node (node (node (node (lf 155655) (lf 12819325083) (lf 9003056068993060733092) (lf 3539315)) (node (lf 47832447049751) (lf 954875284611965122) (lf 811091) (lf 14362001443)) (node (lf 1026919682631049378) (lf 14966972615) (lf 3162371) (lf 15435874371)) (node (lf 91277957943850287122137102) (lf 53332555767885) (lf 3227973) (lf 91277957943850287122137102))) (node (node (lf 11208351879) (lf 139100905971885) (lf 136904835916005) (lf 92368640737296)) (node (lf 51131384569883) (lf 127008023109831) (lf 1859763) (lf 100066832859176)) (node (lf 127005875298439) (lf 6510223377) (lf 3522833) (lf 117661971955796)) (node (lf 11879702697) (lf 8265136760400524181660) (lf 3424597) (lf 11879702697))) (node (node (lf 112711552868493) (lf 860289795624386718) (lf 1958123) (lf 109961632350236)) (node (lf 122058542669978) (lf 1044949476249747652) (lf 16577781943) (lf 109963242962996)) (node (lf 10994736881380318609442) (lf 1744981) (lf 3326247) (lf 126458870415456)) (node (lf 1482805) (lf 123710025162911) (lf 3440993) (lf 1482805))) (node (node (lf 1269907) (lf 1728707) (lf 909359) (lf 125354929586206)) (node (lf 1351717) (lf 14832771277) (lf 9445872513900345131196) (lf 125356540198966)) (node (lf 11879686309) (lf 135254830145746) (lf 3424565) (lf 2064619)) (node (lf 11437260579666835849238) (lf 140752589668560) (lf 3457383) (lf 11437260579666835849238)))) (node (node (node (lf 1597575) (lf 33538661785629) (lf 1612349146651181126) (lf 3219847)) (node (lf 32437673631771) (lf 47834058006599) (lf 2023669) (lf 15301640227)) (node (lf 30239321546759) (lf 14966972559) (lf 3252619) (lf 2031811)) (node (lf 16040468655) (lf 139103322218715) (lf 3408201) (lf 16040468655))) (node (node (lf 1384583) (lf 4228341815) (lf 136904835915945) (lf 13087408144)) (node (lf 10478164998020038606860) (lf 1646665) (lf 16712114405) (lf 116559507521576)) (node (lf 26940786663461) (lf 123709085556881) (lf 3326231) (lf 14227955796)) (node (lf 11879653521) (lf 6510338139) (lf 3359063) (lf 11879653521))) (node (node (lf 96217938927759) (lf 140750240579760) (lf 7315693613) (lf 126454307012636)) (node (lf 53328528793617) (lf 1794253) (lf 140754200477940) (lf 125356405981236)) (node (lf 1433763) (lf 1531274456545771588) (lf 3457321) (lf 16913268832)) (node (lf 1387139475112869924) (lf 1008928926708973774) (lf 3539297) (lf 1387139475112869924))) (node (node (lf 1286291) (lf 55530505183301) (lf 131407344681134) (lf 11274616867)) (node (lf 55528894308389) (lf 15906611405) (lf 9445872510601273245884) (lf 16644489270)) (node (lf 11611185293) (lf 6241869851) (lf 3359031) (lf 11611185293)) (node (lf 1107989974220161190) (lf 106993846205060452603936802) (lf 3309933) (lf 1107989974220161190)))) (node (node (node (lf 4630618117) (lf 16980091067) (lf 128108608413863) (lf 3408255)) (node (lf 120407194837147) (lf 56630687948871) (lf 2007219) (lf 1925155)) (node (lf 88859811084653856798556166) (lf 5436465225) (lf 3391749) (lf 117661166649416)) (node (lf 12819226767) (lf 123709890928845) (lf 3539273) (lf 12819226767))) (node (node (lf 1646761) (lf 4228243487) (lf 1049465172316979368) (lf 126453501706256)) (node (lf 990895282651873420) (lf 1477224663142154308) (lf 16980549845) (lf 126455112319016)) (node (lf 1333091880732508196) (lf 6107603027) (lf 3440925) (lf 123159664394326)) (node (lf 3557187603) (lf 6510338127) (lf 3490135) (lf 3557187603))) (node (node (lf 927837190414786694) (lf 17181409456) (lf 139104127590573) (lf 92369580261406)) (node (lf 303139) (lf 1794243) (lf 2056315) (lf 16644472884)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 3244331) (lf 16913301604)) (node (lf 1098981675319574692) (lf 1585320401457348688) (lf 3391845) (lf 1098981675319574692))) (node (node (lf 1745053) (lf 55530236715013) (lf 202317522370608) (lf 12214255651)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 210014908956734) (lf 14227767363)) (node (lf 1433647) (lf 16846151899) (lf 3506487) (lf 1433647)) (node (lf 1107989974220161190) (lf 1603340847750594596) (lf 3408241) (lf 1107989974220161190)))) (node (node (node (lf 4764917767) (lf 16980091061) (lf 8781695141208057757862) (lf 3539327)) (node (lf 981886983952621714) (lf 118211393167559) (lf 2023603) (lf 2031779)) (node (lf 100616656707719) (lf 5436448785) (lf 3383707) (lf 13422649416)) (node (lf 1450033) (lf 139103322218653) (lf 3342667) (lf 1450033))) (node (node (lf 42333143965709) (lf 12819292319) (lf 909419) (lf 92369446043676)) (node (lf 86441664369572614550798358) (lf 128107132035271) (lf 16712130791) (lf 16912810024)) (node (lf 11879653543) (lf 14430150867) (lf 3211553) (lf 15772336214)) (node (lf 12550840499) (lf 6376054815) (lf 3440987) (lf 12550840499))) (node (node (lf 14026940559) (lf 680003) (lf 909415) (lf 109961766567966)) (node (lf 1351843) (lf 6241755205) (lf 16980598971) (lf 109963377180726)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3440943) (lf 16913317990)) (node (lf 34638307581975) (lf 1585320401323032608) (lf 3539301) (lf 34638307581975))) (node (node (lf 47830836371475) (lf 117111747322053) (lf 202317387923504) (lf 13422362659)) (node (lf 125906229502117) (lf 14027448519) (lf 17249050873) (lf 15033172035)) (node (lf 4228243495) (lf 1810525) (lf 3277117) (lf 4228243495)) (node (lf 8254890043) (lf 130307766132901) (lf 3506545) (lf 8254890043))))) (node (node (node (node (lf 9518817198302440767492) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 3252619)) (node (lf 47832446984199) (lf 1026932878649893058) (lf 811059) (lf 14362632278)) (node (lf 1368103) (lf 16040714439) (lf 3187075) (lf 15436636262)) (node (lf 11879702695) (lf 53332555767837) (lf 3227975) (lf 11879702695))) (node (node (lf 13355835527) (lf 139100905906333) (lf 128108608659657) (lf 98965710602256)) (node (lf 51131384602653) (lf 127008023044231) (lf 1728691) (lf 11274838056)) (node (lf 6715398561535624495238) (lf 123709085573321) (lf 3391763) (lf 123159530176596)) (node (lf 11879702673) (lf 9298154428528259072156) (lf 3473749) (lf 11879702673))) (node (node (lf 17043571204103) (lf 17248542909) (lf 2056427) (lf 117658213859356)) (node (lf 122058542669966) (lf 12175328519692063703106) (lf 16577650871) (lf 116560312827956)) (node (lf 1433773) (lf 1531274456545771588) (lf 3375401) (lf 15033262176)) (node (lf 33538930286629) (lf 123710025097375) (lf 3473761) (lf 33538930286629))) (node (node (lf 1466515) (lf 1859779) (lf 7449927759) (lf 126454441230366)) (node (lf 29140078370853) (lf 15906513101) (lf 9445872513900345000124) (lf 126456051843126)) (node (lf 12685025453) (lf 135254360342726) (lf 3473717) (lf 2064632)) (node (lf 11437260579116744491030) (lf 140752589652176) (lf 3506535) (lf 11437260579116744491030)))) (node (node (node (lf 1335443) (lf 1423171021246398492) (lf 1612349146651181094) (lf 3416479)) (node (lf 50029859676187) (lf 56630687899719) (lf 2056437) (lf 15302156388)) (node (lf 56628540153895) (lf 16040714383) (lf 3293443) (lf 2064451)) (node (lf 12819226791) (lf 123709890977949) (lf 3424585) (lf 12819226791))) (node (node (lf 1646727) (lf 4228341791) (lf 136904835899593) (lf 116557896908816)) (node (lf 10478164998020239958028) (lf 44535120453701) (lf 16712114389) (lf 117659019165736)) (node (lf 31339370061863) (lf 941365585509941392) (lf 3277083) (lf 15772319828)) (node (lf 797232803100295312) (lf 53332690001999) (lf 3408215) (lf 797232803100295312))) (node (node (lf 96217938911367) (lf 17181425852) (lf 7315497005) (lf 16644276252)) (node (lf 53328528777233) (lf 1925325) (lf 136905708437736) (lf 126455917625396)) (node (lf 1532079) (lf 186923151433796) (lf 3506473) (lf 126459138850916)) (node (lf 1387141674136125476) (lf 1008928926708908190) (lf 3228003) (lf 1387141674136125476))) (node (node (lf 1482899) (lf 42336097181701) (lf 7449976913) (lf 11275624488)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 7449862207) (lf 16912924726)) (node (lf 15906218149) (lf 104576584825608357357961242) (lf 3408183) (lf 15906218149)) (node (lf 135252682399922) (lf 15504023779) (lf 3342701) (lf 135252682399922)))) (node (node (node (lf 4630814725) (lf 139100906021021) (lf 131407143297191) (lf 3441023)) (node (lf 102815008776339) (lf 56630687883271) (lf 2056439) (lf 1335403)) (node (lf 88859811120685952352403462) (lf 6510223439) (lf 3449251) (lf 123158724870216)) (node (lf 16040583343) (lf 139103322218709) (lf 3195211) (lf 16040583343))) (node (node (lf 109962438246534) (lf 12819325111) (lf 1117020816129196200) (lf 16644177936)) (node (lf 1302559) (lf 180324806475844) (lf 16980549813) (lf 11275165736)) (node (lf 1333096278779019300) (lf 5704933395) (lf 3522845) (lf 125358687682646)) (node (lf 3959873587) (lf 6510338079) (lf 3539287) (lf 3959873587))) (node (node (lf 927837191354310790) (lf 1597507) (lf 1067481769849749676) (lf 98966650126366)) (node (lf 319523) (lf 1925339) (lf 1007707) (lf 16912908340)) (node (lf 1417261) (lf 1540282755446358038) (lf 3260715) (lf 15435915366)) (node (lf 1499191) (lf 1585320401457348640) (lf 3424613) (lf 1499191))) (node (node (lf 1745077) (lf 55531042086981) (lf 1657385143260282928) (lf 12215148598)) (node (lf 99517413531813) (lf 5302181903) (lf 210014103650366) (lf 14228676692)) (node (lf 3288719399) (lf 14967070875) (lf 3522871) (lf 3288719399)) (node (lf 31339772813353) (lf 1603336999258325028) (lf 3441009) (lf 31339772813353)))) (node (node (node (lf 1171591) (lf 12684992669) (lf 9076843046387410583718) (lf 85771570872336)) (node (lf 1286173) (lf 127007486189767) (lf 2056419) (lf 2064419)) (node (lf 127005875314855) (lf 6510223433) (lf 3178765) (lf 15772221512)) (node (lf 3288719401) (lf 139103053717709) (lf 3359055) (lf 3288719401))) (node (node (lf 42334217805837) (lf 12819226783) (lf 876643) (lf 98966515908636)) (node (lf 86441664369572614550765582) (lf 15638012103) (lf 16712130775) (lf 100067638165556)) (node (lf 11879653541) (lf 14698586323) (lf 3178789) (lf 16644751446)) (node (lf 12550856883) (lf 123710025195735) (lf 3318163) (lf 12550856883))) (node (node (lf 936845489248256140) (lf 811075) (lf 7449927759) (lf 116558836432926)) (node (lf 1368227) (lf 7315497029) (lf 141304224653501) (lf 116560447045686)) (node (lf 4094009381) (lf 135804653068487) (lf 3457327) (lf 2031723)) (node (lf 11437260579666835947558) (lf 123710025212113) (lf 3359079) (lf 11437260579666835947558))) (node (node (lf 47832446984211) (lf 125907840344261) (lf 1007715) (lf 13423108168)) (node (lf 810742502202319010) (lf 14966989007) (lf 17249050849) (lf 15033983072)) (node (lf 3154436111) (lf 53332555817045) (lf 3350935) (lf 3154436111)) (node (lf 94905178124558541550665754) (lf 9003074085041039229124) (lf 3359091) (lf 94905178124558541550665754))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd523b4c28f06a9 0x4a1d7c295075e 0x12740f9476b8056 0x6ec0f741eb83d6) (w 0x1db6199835683e7 0x4a3b7c48109e9 0x183c2ea4771805e 0x13b424784e88ee7)) (q (w 0x13a630985ac891f 0x184c2b644ed8b16 0x100c24884088adb 0x8c408481de8807) (w 0x14fc2aa80f5028a 0x141428585070a1a 0x129420d4409800e 0x120c0f0453f893a))) (q (q (w 0x185c2ba877589ea 0x16c42da85170a32 0xf1c1e082d88a2f 0x1dde24483568a33) (w 0x1de604281b103c1 0x4a3bdc3330691 0x184c308477d80de 0xccc04283588eff)) (q (w 0xd8c24d83688f03 0x1e0e1e1829d06c7 0x1e160e081bf0135 0x1b5c25584fd09c5) (w 0x13f427247878daa 0x1cc439984ab043a 0x12c425b87668f13 0x13f4280874c8f17)))) (q (q (q (w 0x1e3e24b84e28f1b 0x5523c8c4fd099a 0x13e23c9c239047e 0xfac206479589aa) (w 0x170c30785328f2f 0x16b430985a08a67 0x134c24684d08f33 0x134e255879089a3)) (q (w 0x18443cdc6130b81 0xd2a3cfc3db0f3b 0x17fc24547a18f32 0x18242b245ff8a3a) (w 0x17942fd85b28acb 0x1e9621984d08f47 0x12141fb47a78dba 0x1eae30785a28f53))) (q (q (w 0x1e6c2d647ad8b86 0x15823d7c3550f37 0x172c2e447b18a3a 0x1ece26381ee8b93) (w 0x13323dac2a106cd 0x18242d247b78956 0x2bc1a685350f73 0x1ef624084f08f77)) (q (w 0x9f41a847bf86aa 0x1f060d4815484fb 0x5fe0c1817f03bd 0x2a6054853307b9) (w 0x60e38980770d89 0x177c299c6130be5 0x12c425586d68f87 0x1b5403b87308f8b))))) (q (q (q (q (w 0x83410581448f8f 0x12ac25a87308f93 0x15642df859a8f97 0x13323e6c145058e) (w 0x12ac36a47cf897e 0x4740f847d1896e 0x1f5626084cc8fa7 0xbde17b82f90f7d)) (q (w 0x4a17cc433099d 0x87427342a38546 0x82427347bf896e 0x144c2ad47d786fa) (w 0x13740aa455b828a 0x14b6289852c8fb3 0x158a3edc16502a9 0x1c3400947dd8c1e))) (q (q (w 0x172c2b447df8d3a 0x1f8e0e687e18b52 0x17ec2d347e58696 0x1fa61a587e78bb2) (w 0x1eb41ee47eb87ee 0x1fbe08c81ea8fdb 0x16a23f8c7ed069d 0x98c15147f38b96)) (q (w 0x8e40b481548547 0xf141b1423f847e 0x1fde30985de8feb 0x135c27a47f98ba6) (w 0x126c25381f08ff7 0x1ffe2ac81448ffb 0x11ec299c5330c21 0x1dbc1ab480189ee)))) (q (q (q (w 0x14742d686111007 0x19dc26381f08a3b 0x952402c0df01c2 0x13f43a048078446) (w 0x202e25784ce9013 0x20360c781870495 0x1522407c06d0025 0x1dc22b1c5630c1e)) (q (w 0xddc1e6481180da 0xf3606380c1060a 0x16c2409c4890395 0xd5430b88158c12) (w 0x163e304858e902f 0x206e15c88198b8a 0x18242b8481d87b6 0x13d40ef85718c2e))) (q (q (w 0x8bc11a8144903f 0x2086303850a846b 0x1162411c0070aaa 0x11661ff840502de) (w 0x17de2fb86090a95 0xb1c00388210b31 0x20960d881c89043 0xd52413c6070b31)) (q (w 0x183c2c648298762 0xe4c1bd482b8b46 0x114c200482d812a 0x20c60d881de905f) (w 0x85e10b822702a9 0x1442113c0ed07ed 0x17241ea45118a26 0x20ce13483fe8a27)))))) (q (q (q (q (q (w 0x15d441ac5cb0b69 0x8ac26a84f4906f 0x20ee0df81549073 0xf5a41ec3870691) (w 0x1eb41eb47af8f5e 0x21061048250907f 0x78a421c33306a9 0x172c2c94845906e)) (q (w 0x1e4a2a7c54f108f 0x212612a8253043e 0xd1a425c32507b5 0x142c003484d84e2) (w 0x20ac159450d8a1a 0x1e6441442b3869e 0x1b32427c3330692 0x7ba428c6c504e2))) (q (q (w 0x20ee06f81231076 0x1542429c1bb03a9 0x146c2bb45518a36 0x215618f82b88aef) (w 0x51228dc51b0ad5 0xc7c158456b9046 0x15562aa81449047 0xb1a42bc48703bd)) (q (w 0x8440aa48598b32 0x21762fd85f890b7 0x9c4158485f8b8e 0x218e3b9858c90c3) (w 0xd2a2c8c5fb0b21 0x115420048659056 0x21a624184f490cf 0x14162838505000d)))) (q (q (q (w 0x12b43e280ed0ea9 0x21ae41e86508a0f 0xd622a6c5fb0a99 0xccc414486d908a) (w 0x21c61d4836490df 0xf6a439c1ab00bd 0x1aba43ac35b0f36 0xe1c42748778762)) (q (w 0xacc1c38650909f 0x1d54138831f101e 0x12ac25687330e46 0x98c14580df099e) (w 0xace25e84150052 0x168441e88110ca1 0xa2c43785ad0c26 0x1ccc3a0833304c6))) (q (q (w 0x37c15084cf0956 0x203e25e84151016 0xaca408c4ab099d 0x105425e880b101e) (w 0x203e30985468567 0xccc1c387ed1079 0x21e619e83648fdb 0xd6243dc4bd1015)) (q (w 0x133a41bc1e7106e 0x86442d487d8962 0x17de2fb813890b7 0x40243fc19100ad) (w 0x87437748818cee 0x22160b282549107 0x220644181d51102 0x13e2441c8850201))))) (q (q (q (q (w 0x1032442c40d08fe 0x216a443c359090a 0x2226129824f034e 0xe5c266849b06a1) (w 0x13941fe81d49117 0x13442668497093a 0x5940ea43fd8962 0x22360b484e50946)) (q (w 0x93c44180fd0f25 0x1174278488f83aa 0x23404787cc9123 0x225630486169127) (w 0x107a44bc4af0999 0x226625e842507de 0x1f3a415c82b0575 0xd9a44dc6c90a02))) (q (q (w 0x227e263889d8686 0xd222d6c80f0b59 0x216a450c76d0f32 0x552451c21d0eca) (w 0xd62109c213043e 0x75210fc4130f46 0x4060a581bd0202 0x1782452c88303a9)) (q (w 0xa40f848a78c1e 0x22ae183846c9153 0x22b623384690f99 0xada457c4850821) (w 0xfbc20d48b189da 0x22d621584ce9167 0x7bc45bc18f0251 0x22da45cc4a70ffa)))) (q (q (q (w 0xd9c0f881ef1152 0x63c0108128916f 0xd6245dc1f103de 0xccc147877b0f32) (w 0x79c244835c917b 0x79a45fc5730b66 0x185c2b984f90906 0x178c2f286090bf6)) (q (w 0x230600f877c8907 0x121c2e585e70821 0x140426845b58b6a 0x95411d82129187) (w 0x16d441b48c584a6 0x86444745b586b2 0xef445f48378f26 0x120a45fc233010a))) (q (q (w 0xbc3be48c7877a 0x1a843bec7230e22 0xf9a465c21d1193 0x31a466c3990656) (w 0x1e4c129818b0a32 0x21446348cf82aa 0x233446786570466 0x103c36b8221042a)) (q (w 0x1b1421786cd07d6 0x232c33986c30da6 0x115a463c45d0a02 0x1b5c27288cd02d2) (w 0x123436986c5085e 0xff43be48cb892e 0x232c0ea80dd1106 0x123428088c704aa))))))) (q (q (q (q (q (q (w 0x120c2074883893a 0x232e047836e918f 0x102468c6090bad 0x2ac1a680150192) (w 0x10629885a1015a 0xff40ea80dd1149 0xa3c44140ad843a 0x2292469c10f0256)) (q (w 0x1d0446ac21d07fa 0x4ac46986870d92 0x12fc24e848d0a02 0x1f9e3f383f291a7) (w 0x234e46181f711a5 0x1f24163808f0155 0x16fc30385590b32 0x1c064850f0a16))) (q (q (w 0x1dc401980610c52 0xccc1a6827704f2 0xe7432c86df0c82 0xf9c28c837d072e) (w 0x1afc085831107ca 0x22042d3840f08ee 0x17ec2f085f50a6a 0x175c2ec860f0c12)) (q (w 0x19dc36d812b0baa 0xfac37486750dd6 0x142e466845d0dca 0xfd22ccc21d1149) (w 0x1afc07683eb0a16 0x1b9409586770b32 0x73c3d886108a17 0x8d426c81b309f2)))) (q (q (q (w 0x184c0204235828a 0x135c04788cb0b72 0x16fc28f859b058e 0x8d42a985590c16) (w 0x233c1998659077a 0x5d41be83970dbe 0x115c32081550f22 0x8241108223042a)) (q (w 0x12fc370848d0a02 0x19d437586770db6 0x1392020c4c10dd2 0x1134020808f8892) (w 0x1b8424b850b0896 0x3b4466845d097e 0x127433b85990d7e 0x1b940958501091a))) (q (q (w 0x1b7421786ef0982 0x1b8414a828f052e 0x12fc461825b11a6 0x166437742358982) (w 0x19dc280812b0d7e 0x22542f1450b87e2 0xe3417882d88a3f 0x113427287910082)) (q (w 0x174c1fa84490896 0x233420685df0c26 0x3b4377843508ba 0x4ac1f883eb0a16) (w 0x125c24688c30a02 0x1bac36d8235093a 0xf92020c4c10db2 0xae41aa83110752))))) (q (q (q (q (w 0x168c307858d0b5e 0xff2285c3330ef6 0x142c36f4559843a 0x1bbc1be8501072e) (w 0x10bc36e84bf0dc2 0x16cc1aa450b8982 0x1b7c2fd83330b33 0xfec23b888b0bf2)) (q (w 0xc4437787910892 0x142c1f183e70752 0x1b8402086e508ba 0x12fc24688c30a02) (w 0x1e22020c2350982 0x1e4403b87411086 0x12fc24b848d0f0e 0x104c2f285fb0b66))) (q (q (w 0x2304063450b88ba 0x1c4445f866b106e 0x1d0436b86a10eca 0x226c42186c68b73) (w 0x16e41cb84e5043a 0x1234280850b07be 0x16cc25f849d092e 0x11dc22485e50bf6)) (q (w 0x177c30985f30622 0x195a285c45d0826 0x1b4c44d88cf117e 0x88410a86730d86) (w 0x16e417284e5043a 0x112428583a907c6 0x1234280831108ee 0x17ec25f849d092e)))) (q (q (q (w 0x177c30985f30bca 0x195a285c45d0826 0x156436186d30a32 0x220c45f82ad086a) (w 0x104c2f285fb0a02 0x2354364455988ba 0x14041cc85590d0e 0x156625f849d091a)) (q (w 0xbb417481d3080d 0x19ac21a888f0a32 0x1c4444188bf055a 0x1d0436b86a10eca) (w 0x142c1f283e70ab2 0x117420985e50bf6 0x127424c848d0a02 0x1404056450b897e))) (q (q (w 0x1792056c49d091a 0x229c2d145198bf6 0x43c0fb850a8ab3 0x230c09582350082) (w 0x8d61e283e48083 0xf8a285c805116d 0x203c2ef45b9871e 0x1f140fb86ee8bab)) (q (w 0x16c41ab45d78956 0x175c26645b18c12 0x1242b545f98a02 0x2fc046808b008e) (w 0x13da023c0c9017a 0x1a8445d408d8c36 0x12ac24a812b0bf2 0x1060208501099a)))))) (q (q (q (q (q (w 0x1b9a2b5c5b10c2d 0x130405686cf03ee 0x1043ae84ab099a 0x108a020c12b0a02) (w 0x17e2056c45b0516 0xef433545b1897a 0x7bc2d845f98e82 0x12f428084cd092a)) (q (w 0xd9c20a81f08c23 0x89c23f84f4882b 0x183c2e586150bb6 0xccc1a585a30b52) (w 0x1c8c3a085f904e2 0x10ac21287330eaa 0x8f411584af0956 0x12542d884150c22))) (q (q (w 0x140426884cd0926 0x140426687c5097a 0x17ec2ec45b1897a 0x184625684ce8bb3) (w 0x1daa3b8c4bd084a 0x16c4020478780de 0x16c60c382528083 0x1e2610c885b0f26)) (q (w 0x93c12a81ab0f25 0x69c026819a8f23 0x86442d87890f26 0x5a412a419b8f22) (w 0x1ec609181ec8f13 0x5523e4c8af06b1 0x22a4009480f846e 0xda61b2836900d2)))) (q (q (q (w 0x107a3edc1890fb5 0x164c15c48378046 0x1e1c0d745938b96 0x93c12a8189111a) (w 0x4ac3868767043a 0x13fc3b348818082 0x220602088811107 0xaea3ccc7990ed9)) (q (w 0x634129488f8646 0x229617383e6912b 0x224a288c511000d 0x32405580af0076) (w 0xef404287988077 0x5a420347998ef6 0x22de115824e914f 0x7c2440c78b1101))) (q (q (w 0x12c43ea48bf824a 0x68c3c386369183 0x216a3c3c5010e1a 0x233e12a82530476) (w 0x954467821d0ec9 0x18be0d1862e91a7 0x22040ce878711a5 0x120c147841291a7)) (q (w 0x1d74042845d0efa 0x1d0425e866b0bf2 0x1d943e784cd0f26 0x8ac37787670f16) (w 0x954129821d0432 0x234c440812f033a 0x103a241c8810f0e 0xe6422b477d87d6))))) (q (q (q (q (w 0x139427383fd02de 0x133424e81d5092e 0x219415b47878962 0x41c11581ea90cb) (w 0x234e22e84749103 0x90c0f58191018d 0x61e0c381ea91ab 0x235e14783eb0821)) (q (w 0x87e22e828f043d 0x94a46cc1a30c71 0x147c27b48db8f26 0xa3c22e84130a3f) (w 0x178e30485e291bb 0x1a82402c1d71009 0x1a7425881d5043a 0x120e24180dd01c2))) (q (q (w 0x61e11d818704a5 0x4a46fc3a907c5 0x8540aa48e18042 0x8c00948e38442) (w 0x131c25381c106ce 0x114196887291cb 0xb6443f82a1006e 0xf0c0aa889f0252)) (q (w 0x8ec4708021077e 0x7c41b4823d046e 0xda626388e503de 0x8a60a3814f0451) (w 0x1d9a439c5a10691 0x1d840c3887f91c6 0x228619988a091c3 0x14e40578039008d)))) (q (q (q (w 0xb12472c0c90a6a 0x3b41348753084e 0x152c2d28135069a 0x16c18e88928a97) (w 0x2f405f80a30092 0x324291853911ca 0x224c23281848093 0x2ac05780bb007a)) (q (w 0x135c465405b8192 0x9e413b88208147 0x9a416284270ea6 0x2ae34d870b0ebe) (w 0x168c30785490269 0x71c05180ab069a 0x16f4024808300b6 0x152c30485350aba))) (q (q (w 0x22ec14f8327020e 0x704178803703e2 0xb64199800900c2 0xe3439880790c9e) (w 0xdf41cb839d0732 0x1c343af812b091e 0x8ac0ce869b0e16 0x55c11e8669077a)) (q (w 0x5540d5863702d2 0x1d840c3824f046e 0x120c36a88e104aa 0x116c21140498ece) (w 0x126441804880b7 0x5540b484e50ecd 0x1d8412a824f046e 0x12343b0818710fe)))))))) (q (q (q (q (q (q (q (w 0x1264418049092e 0x1cfa051c23d03d5 0x1d84386804906d2 0xcc46c40498256) (w 0x2ae02084cd0956 0x176c15d847107f1 0x16a430785cb0b1a 0x1c8c138834b0b46)) (q (w 0x12ac05583330eaa 0x4c426084cd095a 0x14ea055c0490082 0x2ac39940bb8b02) (w 0x130426684ab095e 0x1c43b540ab8092 0x12428080aa817f 0x125420a850a8157))) (q (q (w 0x75c3e784d10926 0x12ac3a041318982 0x2ac28084cd0262 0x12609580490982) (w 0x1b54055c1f70dd9 0x1b3c042821e8263 0x133446d84bd0cae 0x140436984ab0442)) (q (w 0xccc01986c50dae 0x189c280819d04aa 0x1afc020812f0346 0x71e24180490262) (w 0x189c0e380bf0d8d 0x4c402086c30346 0x226a05fc4830092 0x12409880bf0bae)))) (q (q (q (w 0x175c09840bf8906 0xc761be88de838f 0x16842d9877b06aa 0x177c2f286130bf6) (w 0x1b9c22e828f0826 0x1b740e384cd097a 0x140409783330066 0x4c402081a30c52)) (q (w 0x2fc0fb80490906 0x71e1fd84e2825f 0x1bbc25783971116 0x133424b84bd086a) (w 0x4bc36f84af0066 0x18a428084d10256 0x120c09880410346 0x10605f81f70092))) (q (q (w 0x10437085d70f9d 0x4c405f81f70a02 0x1a82020c4830092 0x140426084cd0956) (w 0x19cc0fb869d0cee 0x1612020c4830082 0x12613d82c7104e 0x2fe33580850ddd)) (q (w 0x4be271849f080d 0xda633380850dcd 0x11c639182710ea9 0xaa2155c2630555) (w 0x98414442a984c6 0xa1613082848513 0x49a143c261050d 0x37c094412781be))))) (q (q (q (q (w 0x11b6222846c8253 0x3fa22bc44308ad 0x37408140ff81ba 0x41606e81048207) (w 0x141a241c4b110a5 0x12fc40545078956 0x14e606e87da8a47 0x1142222c4451155)) (q (w 0x35c08b44518876 0x45606b8114822f 0xa6a13dc25904f5 0x96c14c429b84b6) (w 0xfb621f83ec8533 0x20ba07ac0d501e9 0x12cc433453b8966 0x157625e88b48a97))) (q (q (w 0x4ba2c2c4fb1115 0x894446412f8966 0x168e262883a844b 0x22e2080c1530201) (w 0xeec17b41538936 0x1056261841485ef 0x142a2d2c43d1159 0x354204450b83ae)) (q (w 0x143e28780068813 0x62003c509000d 0x149c03140198a2a 0x145629480628a13) (w 0x512031c52b00c5 0x155c0a245278aa6 0x6162af8184828b 0xb1a0ffc57903fd)))) (q (q (q (w 0x166c16345298b2e 0xb1e2ce82c68a57 0xdba17dc59f05f5 0x173c1f6436f8b76) (w 0xfb62e883ec8aa7 0x122a2abc6010915 0x180c245455f8c0a 0xbee30982fa8917)) (q (w 0x142200cc60f0031 0x183c1b745098c1e 0x155e307855686df 0x14520c2c5fb0309) (w 0x160429b45158c12 0x14962c085248a6f 0x149a031c58100c5 0x183400345278c16))) (q (q (w 0x14a63068528800f 0x150a2a0c6070a81 0x181c2c345438c0e 0x154e30385528af3) (w 0x143a0a2c5f10289 0x16fc295450f8b7e 0x14862bf85208a57 0x4a2a2c57f0a89)) (q (w 0x99400942d185a2 0x986130801284cb 0x4a12bc2570025 0x99c009426384c6) (w 0xb2e165801284cf 0x4a16ac2d50025 0x1c0c009457f8d52 0x161e37980128b03)))))) (q (q (q (q (q (w 0x4a2cbc6f70025 0x1bec009459b8e22 0x167e36d80128b3b 0x4a2d4c7070025) (w 0x1b0c00945bb8dfe 0x4e31680128b7b 0xb62008c01105b1 0x3416c45bf8cf6)) (q (w 0xb6634c85be801b 0x99a12bc67904ad 0x36c1f6426781c6 0x154e06d855287db) (w 0x16022bfc66f0afd 0x19fc2c345818d1e 0x165e34185968b0f 0x16722cdc6a10b35))) (q (q (w 0x19dc2cf459d8d0e 0x16a634985a88b3f 0x16f22ddc68b0b75 0x188c00945bd8ce6) (w 0x161625785848027 0x7aa112c4b70449 0x131c28545a38b46 0xfe607683f88a17)) (q (w 0x1d8400680110fbd 0x172e283813a8b7f 0x173e08f84c5083d 0x18742e8c57703c1) (w 0x115c0b884e68baf 0x176e038857e82e3 0x177e362828f0d9d 0xd6c19d82910a19)))) (q (q (q (w 0x117436745e586ae 0x5c60b884e28be3 0x1eea2fdc35105d6 0x1db2300c2790072) (w 0x6ac40746038a2e 0x181612a824f034e 0x69c303c23b04a5 0xf62304c60511c6)) (q (w 0x1484025460b86fa 0x62408081548097 0x40612a824f044a 0x148619b83351041) (w 0x115a306c31f0575 0x139c0ea82ed02de 0xbb624b849d09ca 0x123c27381690fb1))) (q (q (w 0x184e25f88968c1f 0x40610e84b70201 0x188e0d581a702a9 0xfac22e810f081d) (w 0x18b61d687fa8c4f 0x19ee18b831b058d 0xd9a347c44b08e5 0x35409946998942)) (q (w 0xd0441646a981ae 0x18da361c4db0792 0x1b6e34e87610c46 0x18a437586770c45) (w 0x14ac2f684508c53 0x18b43ce83d68bdb 0x782379c37f075a 0x8f40f746f78372))))) (q (q (q (q (w 0x1bfe3d5834a8df7 0x1eac3bf876f0691 0x1c0e1eb85c30b82 0x13da383c10f0821) (w 0x9f2386c233076e 0xf242df427d873e 0x4340f147118796 0x1e7622e840c8ed7)) (q (w 0x8bc27a47bb87d6 0x1f6604e80b4845f 0x17042bb877f0ee9 0xf2c1b147758b9a) (w 0x97412c83468fb7 0x5e40bd84f6901f 0x209e21f83f49043 0x20b625b821d10a5))) (q (q (w 0x20be220843d09e1 0x209a170c2e107e5 0x342c048278876 0x1a84451483b8022) (w 0x8ac27a4867843a 0x220e1d4836290ff 0x1364279488b8516 0x44006859c911b)) (q (w 0x206415d489b8e7a 0xf72455c3db1033 0x1374275481b9036 0x22e63888362915b) (w 0x4da465c5d50271 0xa2c1b148df821e 0x23962bb85e891c3 0x239e1da83ad10b1)))) (q (q (q (w 0x66c444819710b5 0x3740ea419b8f22 0x20641ea485b81c2 0x10640c981269033) (w 0x1eb41a74127883e 0xa2614482c49113 0xb161eb87ad0691 0x792047c209011d)) (q (w 0x4b423a41e591ca 0x23961a18264825b 0x1bd23d8c2430f61 0xac4378480f901e) (w 0x7b2158c25b04b2 0xc7c1ea48e98232 0x23b619383e491d7 0x65402a48ef878e))) (q (q (w 0x6561e080c50186 0x23c6193832b0022 0xe9a0cac2d30329 0xf1c47783e109f6) (w 0x233435e48f38022 0x23c40ca88f30a02 0x15fc2ed806500da 0x65635c802f0066)) (q (w 0x11c01d803f015d 0xfe06480bb0a6e 0x144429a808b0a29 0x135c13b82c70076) (w 0xfc2d5855f069a 0xccc46386010226 0x117417881b10466 0xf4435280850d5a))))))) (q (q (q (q (q (q (w 0x1abc1be8397071a 0x13343e784d30982 0x32446684ab08ae 0x1a9c336863d0452) (w 0x8240e286550d6e 0x1acc21586b507d6 0x5d41d484d1085e 0xfc11186bc807f)) (q (w 0x94c0b38625035e 0x1af20b3c501049e 0x1ae40b381a711c6 0x1404129824f0cde) (w 0x8a616183e482cf 0x59e28084d102ce 0x59a28ac4fb0f6d 0x40435e4167832a))) (q (q (w 0x19bc35c84d1085e 0x59e28081670d46 0x95201fc03f0451 0x8060a58201035e) (w 0x19bc26081c11175 0x10ac017857f048a 0x1404019820109a2 0x201c01f86a28403)) (q (w 0x62412a86bd0202 0xcc3128201028e 0x59c28084d1085e 0xfe33786b9032a) (w 0x1aea0b3c225035d 0x18140b3403f807e 0x13fc10e88cf030e 0x14520b3c66f0d72)))) (q (q (q (w 0xb3419741958982 0x2401b420187a2 0x5a40d7422980f2 0xe74127848f0476) (w 0x13fc30488070446 0x93a122c6b90cde 0x157e11e818711c6 0x176a300c3450451)) (q (w 0x131c19e83670046 0xf8c17f82010d6f 0x1804356839707ce 0x13fc30482450abe) (w 0xfc33786b902ce 0x1fdc22e841282cf 0xa3c45e85a103b6 0x12f435786b50ef6))) (q (q (w 0x1aec25585150f9e 0x1a9401f86ab06fa 0x22120b3c4ff02ce 0x146430d82530456) (w 0x11742d988350c46 0xa3c421832f042a 0x1ad41d482ff09ce 0xf8c24b86af05ce)) (q (w 0x1f3c26984bd07ce 0x19bc35c84ab0a2a 0x59c35d84ff0d56 0xfec0b8403f807e) (w 0x161424b82e702cf 0x1aec28a84d109a6 0x1ab425a839707ce 0x22fa01fc4ff007e))))) (q (q (q (q (w 0x1fcc1a64201898a 0xfee01182aa848b 0x134e1b283670786 0x20da2afc8e10825) (w 0xfc35e46018042 0x12140ed8410807f 0x13a43fb835506b6 0xae419086248f6f)) (q (w 0xbc2ed48378056 0x1edc2c588369177 0x1ad445d86ab051e 0x13343578877097a) (w 0x1aec35e84fd0c26 0x184e2ed803f0d62 0x21dc35a828f1039 0x189426280cf0642))) (q (q (w 0x8401586ab03e2 0x176c35b86af005e 0x13da3dbc0750c7a 0xa3c3bf86b500b6) (w 0xec41ed881d0b82 0x189411580cf0642 0xac01186ab03d6 0x1274252802f0042)) (q (w 0x1a9435b87b70d5e 0x176c01f86b10c26 0x1aea02dc0750c7a 0xd5a02dc05b095e) (w 0x1aca2edc3d70f36 0x185c21785e30efa 0x117446e84f70d56 0x189627e84cc8c27)))) (q (q (q (w 0x1ede35e86b78956 0xd9a40ec6bb0982 0x8fc27248378ffa 0x8fe4248223049e) (w 0x22840ed81d90c25 0x1ad411f863d070e 0x1adc2688497097a 0x21dc35e84ab09fa)) (q (w 0x1ac435d866f0d72 0x1abc02d86ad007e 0x234a11fc81d0d4a 0x13940ce86b50892) (w 0x88c4038497097a 0x1af425584fd0d6e 0x1eac42e883d0c7a 0xecc1ab85af0b66))) (q (q (w 0xccc11f8655010a 0x1ab401f86b10d5e 0x207435286bb00b6 0x16e2178610807f) (w 0xfc11fc4bf0f6d 0xafc1b3403f8d76 0x1ede18282aa8c27 0x12fc1a1836706ca)) (q (w 0x212622e84f6903b 0x21de23d885f07b9 0x9ea45fc02306c5 0x18f213dc5050b06) (w 0x115427545838446 0x233e0b484ea8c7b 0xbd423284d90f99 0x1dfc1aa84f709ea)))))) (q (q (q (q (q (w 0x136427a48d389d2 0x6ae0d5824a91bb 0x132a457c8af0ed1 0x172447548e1897a) (w 0x23ce04288a091e3 0x23d620c82b30835 0x1da422e88350119 0x10941f788f4811b)) (q (w 0x109426548f7897a 0x118c27848f9897a 0xa3417b82fa91f7 0xbde3bf84e908c6) (w 0xd6c17dc7a30819 0x14ce29984728f47 0x92a47ec2710fd5 0xa041a848ff8c46))) (q (q (w 0x13a43fb88868503 0x214c11b8538910f 0x240e2c582b89203 0x2f2482c397091d) (w 0x1f9c1a540a5814a 0x1f9e138834e817b 0x77e06b80d903bd 0xdcc1bb850107c5)) (q (w 0xef428b835c920f 0x242e03282569213 0x208e12c825b1045 0x243e2d9890d8b22) (w 0x1c3a488c45b11ed 0x13ec1f1491389fa 0x245e3f081ca922b 0x176a48cc0cd1095)))) (q (q (q (w 0x176e04283b30196 0x246e1b9837707c5 0x21412e825b1211 0x247600882569213) (w 0xc0e1f28303018d 0x86e101821b0135 0x89a48fc4c306cd 0x1ed2490c25f04b2)) (q (w 0x96c38347b58986 0xe84275470784be 0x8ac0f04923896a 0x17462e885b6924b) (w 0x97c12e84d50bfd 0x24a619483e4924f 0x734495c51b0bb9 0xd941828366925b))) (q (q (w 0x24c627e824e925f 0x17fc499c5610395 0x24de24b86b6926b 0x13f449cc4ab0f9d) (w 0x24f611582529277 0x3b4496493f833a 0x24ec387492d9242 0x250e28f840c9283)) (q (w 0x14ee29d82850809 0x10ac378890d0b31 0x1c3a2ccc25d04b6 0x1664267890d8956) (w 0x1bf22ccc4bd0762 0x13322ccc5990a02 0x1be42cc84bd121a 0x218c11345999282))))) (q (q (q (q (w 0x109435387011046 0x218e12f8259085a 0x1c243c3c21d0f0d 0x138a4a2c6fd0a02) (w 0x161424b828705d6 0xab41cb84ab099a 0x80c48242878a02 0xddc006809b08a6)) (q (w 0x196c48a8075078e 0x17a42bb81e3010a 0x1a9c08787070082 0x2438482870862) (w 0x251436081b10a02 0xa1e38286fd072e 0x2c404d83771229 0x132424b84e70406))) (q (q (w 0x12ac2808009050e 0x139a101c6fd072e 0xd2c05885a1124e 0x6c412c825d00f2) (w 0x140400486c10dea 0x2c64a284ab0dfa 0x14410283c7018d 0xe6404c809b001a)) (q (w 0x80c0588373073a 0x14637e80090e12 0xf9c1bb82ff07a1 0x14438740b187c6) (w 0x2c437e40518df2 0xdcc05980988163 0x1bf428080090162 0x2334483800c8133)))) (q (q (q (w 0x264384870f11de 0x1bf402886f10a02 0x1b6448589410b32 0x266017890a80a3) (w 0x243c12e825b1051 0x1be404c86f10163 0x9f2028c0511282 0x1e4c1254099896a)) (q (w 0x80e27f83e28167 0x155a102c8a5091d 0x6c40e5427d8362 0xdce19583e0850f) (w 0x2472028c0510e15 0x10121f0c709001a 0x245c1a5458587de 0xefc1e183e08b33))) (q (q (w 0xd4425084e2920b 0x241e25a82e305ce 0x1c3a485c4331185 0x14041f3490f8732) (w 0x14643dd490f921e 0x245e3838704922b 0x1c2a487c90f0e15 0x96c3dd491d899a)) (q (w 0x24b2493c7010fee 0x1c1421686a70082 0x1b0438081b1124e 0x1b6448e84b1095a) (w 0x1e74382491d8e16 0x97c12d891d097a 0x1c2c26887f70e16 0x2476268870a8f3b))))))))) (q (q (q (q (q (q (q (q (w 0xf8404283c70cb5 0xf9c1d4837106ba 0x20d43e786f907ca 0x243422e840d0bce) (w 0x1b6412f825d04b6 0x13321aec90f0e16 0x1a9c11386c10962 0x12f4212842d0e02)) (q (w 0x174c48e835d0e0a 0x1c2c12f82590f3a 0x95a1aec70b0a02 0x1454387479d80e2) (w 0x11da48ec70b121f 0x68c22e87070f86 0x11241f083290c56 0x14436c84e306f6))) (q (q (w 0x1c2c27d84ab0622 0x68c465870680a3 0xe341f083290c56 0x12f4382810f00a2) (w 0x1c3c48e84970936 0x1041ae870b0db2 0x196c119890880a3 0xbfc37c83e10782)) (q (w 0x1b640208051120a 0x10b4267405186ba 0x179c42382b087c3 0x96c156862b881a) (w 0x12f4382845d04be 0x196c3d286f08cb7 0x144353835d0622 0x1c2c280870b123a)))) (q (q (q (w 0x1c2c32d890e80a3 0x14419586f10622 0x5942a5405186ba 0x14441186fc86bb) (w 0x245c353465b8b22 0x196c37884330856 0x133232dc6d90a32 0x20a437c46d9897a)) (q (w 0x96c32d85b30f9e 0x134402886fd04ba 0x13b41584051921a 0x974378831f0ed2) (w 0x13b61a187b48563 0x12fc0938021083d 0x18aa093c42b0542 0xa8612f825b08ba))) (q (q (w 0x142315c79f09ed 0x142a028c70b1226 0x196e0e083430f6a 0x7c2383c34106c9) (w 0x1304308479f8382 0xac2308c0510e16 0x1440ca86fd0762 0xc141fd42b18e1e)) (q (w 0x250a3dac36706ca 0xd8c11583a908ba 0x54c25388a903de 0x1c1415886f90f6a) (w 0x13042188771085e 0x14412f867904b6 0x7d20a9c70b0c22 0x24542d942b1898e))))) (q (q (q (q (w 0x133c21588290e0a 0x97412d870f0956 0x1bc402884c10e02 0x2c638581530162) (w 0xcf41b380230f39 0x2c437c8051098e 0x13ac10b86428c23 0xdf41c3870f0892)) (q (w 0x1eac3b9880f07e6 0x97c12c87090cf2 0xa412b46438dea 0x7bc25381c106ce) (w 0xa602884c703d6 0x10ac17c802f0251 0x1bd626384cf031e 0xacc15580350251))) (q (q (w 0xd941b383051152 0x1440f484c70926 0x1be43858029031e 0x207412b43058162) (w 0x95e028811f023a 0x128441186430b19 0x1bc412b8435082a 0x63c18284cf0dea)) (q (w 0xa402884c703d2 0x1be40a987010e16 0xc7c15040298162 0x7a637888630e0a) (w 0x1a9c49087f90f75 0x7a421582f90e0a 0x12540dd84cf0d82 0x131c12d802903e2)))) (q (q (q (w 0x1c2c0a9870100a2 0xa630880b10df2 0xa437e81950e1d 0x12d41a8402980a2) (w 0x47c0f840b1872e 0xa6014870a82a7 0x131c0108023106d 0x95e263887883d3)) (q (w 0x1ada150c4c1112d 0x25c10342f98982 0xc163bb81e2812f 0x1cbc00680110b2d) (w 0xd9415388e48c23 0x11b2321c4c306c6 0x6f40ea418d831a 0xa5443746a781f6))) (q (q (w 0x1bd60d287c08de3 0x20420f6c4c503d9 0x32c41f46fd897a 0xada380c387107a) (w 0x8c43e642b7851e 0xfbc2e74705845a 0x55410b88ac8e13 0xc9c195800c8f3b)) (q (w 0xc8406683da8f6b 0xa94186836a8f83 0x10a438447c380aa 0x21c3b580f48e13) (w 0x1ffc2aa850f0a82 0x203e17982988ff3 0x2142ba88350ed9 0xdf445047798ef2)))))) (q (q (q (q (q (w 0x130425886249023 0x208e11d88e88c4b 0x36c06b828f0821 0x1896312869e8823) (w 0x103a20ac4150a15 0x9c41fb450b88ba 0x22ca41bc0db01aa 0x8ec0f5483f8246)) (q (w 0x1896312869a908f 0xe1c381c0cb0e05 0xe1c1db870290c7 0x1ef63de83568e07) (w 0x142e06d80d70a15 0x1a6c34a84fb0f0d 0xe6422b84e48f0f 0x77c49f86a890f3))) (q (q (w 0x93c11287929153 0x87434a80d304aa 0x34c119865281a7 0x133234ac6250cea) (w 0x22b625b842f05da 0x1a4434084bd112d 0x22b433e84110eda 0x15cc2ba8519106a)) (q (w 0x2141d9869503ce 0x35c10e80d30ca6 0x1a24312867501b2 0x1f3a069c4d10f0e) (w 0x1a6c0698685096e 0x33c42540d389fa 0x34e069869a8aeb 0x1a7a28fc51f081d)))) (q (q (q (w 0x142c34840d381a6 0x8443534625897a 0xc1c15442118976 0x146c0e643078836) (w 0x194e10481ce8977 0x1a7a344c223049d 0x1a9e34d869585f2 0x7dc3c3c4bb0bd1)) (q (w 0x10c4348866d0822 0x19c406a80d9084a 0x1fa2208c69b01a6 0x1a323f4c83704e2) (w 0x104619987e90822 0x724115819d1081 0x154428d81df0d52 0x7dc06a80d90aee))) (q (q (w 0x142a0efc0d30ce2 0x19b434881df0bd2 0x104433e84330856 0x19d434d84d10d36) (w 0x1a7c34d84fd0d4e 0x10461ce84e683bf 0x1a7c285c4fd09a1 0x112432984e48d4f)) (q (w 0x178428d877307ea 0x1a3424b86250bd2 0x19b427e8431112e 0x36c06a80d903ee) (w 0x36e25a80d30ce2 0x1a34348878711ad 0x10cc218842d0cfa 0x19c406a80d901ae))))) (q (q (q (q (w 0x1a5433a80db01a6 0x1a7c0ef86810d4e 0x15b42a688a881af 0x3640e685610ace) (w 0x77c34080db01aa 0x19d406b866d09fa 0x19c4353869f0d2a 0xbfc1f340d381a6)) (q (w 0x35e26b855681ab 0x1a6a06cc4c5107d 0x1f841a440d381a6 0x34c49d868481b7) (w 0x67412a40d38d3e 0x34c34d41df8412 0x8161cc820481a7 0xfb217fc25f0aa5))) (q (q (w 0x12f447a425f84be 0x154e26287b087db 0x241a140c4b90501 0x131c3e945e985ca) (w 0x194e21586fc8c4b 0xbb2336c0091039 0x10ec2f642ed891a 0x182627f86088bdb)) (q (w 0xbda338c4c30f85 0x126421042f78776 0xec4046441d883a 0xbde18a82f6811b) (w 0x10861bf8385058d 0x732113c3eb044d 0x3b40d885490fba 0x19d6076810f026e)))) (q (q (q (w 0xd1a33ec0f30399 0xccc13886819056 0x9ee069827a8d0b 0x742265c4c10995) (w 0xdf410483490fc2 0xada346c4e309ca 0xccc42685a70b22 0x15b427483048d23)) (q (w 0x73449583f6860b 0x1a6e42b840e8d2b 0x10320bcc17b02f2 0x1a7e1f5817b851e) (w 0x1e2353c7511075 0xa3c1ac46a98012 0x9b422583f28dfb 0x6e40f143f3890a))) (q (q (w 0xec433041b980fe 0x8cc4014787876e 0x18ea3d8c085077a 0x187a310c621019e) (w 0x187e31080cb019a 0x23ea06ac0d507c5 0x5742f646218902 0x1f322f6c47308f6)) (q (w 0xfdc1fa82df089a 0xee427842df81a6 0x162414c463b89ae 0x11e06980468f87) (w 0xea3e9c0d31125 0x34c2d2403b81a6 0x141606985048b4b 0x1482003c0d3000d))))))) (q (q (q (q (q (q (w 0x34c288452181a6 0x1436069850c8a23 0x1ffa287c0d30a1d 0x34c2ad47e981a6) (w 0x155606985548ab7 0x512293c0d30a4d 0x34c2f2414581a6 0x1f3606987cc8bcb)) (q (w 0x1c123ffc0d311a5 0x34c3fc470581a6 0x1fe603687de81a7 0xd5a40ec50f0fd1) (w 0x10a420d48378106 0x1aba41dc3ef023e 0x147a41fc73701da 0x13da28fc3eb08ba))) (q (q (w 0xc7c40048418776 0x215e18f847a9097 0x1a7c13886ff0bc1 0x22a601687de9127) (w 0x16ea456c3eb11f9 0x16ee3a48011001a 0xb1a459c7ab0691 0x136c1d248cb8a22)) (q (w 0x732469c4e5091e 0xde404d48d781da 0x126c0f7406b80d6 0xaac1b14379894e) (w 0x9ac46548e58c86 0x54e262815291d3 0x1d9247ac5510275 0x139247dc4bd0d6e)))) (q (q (q (w 0x23f622184470966 0x15e642c85790531 0x1392482c37d1179 0x43c41849078956) (w 0x110c22389069213 0x16e25f805a920f 0x1342486c4fd0ec9 0x121c0bd490f885e)) (q (w 0x146c3fb81cb1227 0xccc1a485ab0b42 0xe5c487872f0e3e 0x138c1be88fd0412) (w 0x23f625684470886 0x5443b28867120d 0x219e0fb867482a3 0x72248ac5630275))) (q (q (w 0x6c448bc13b0ac6 0x14443e1491d81da 0x248603f83568f87 0xfa493c027018d) (w 0x10ac43d492d8082 0x24fe19e80b090f7 0xfd24a0c7fd06c9 0x215a4a1c15f02c6)) (q (w 0xa3c457494588ba 0xa5c04387c8915f 0x8409e81288f93 0x13a43fb88ae827b) (w 0x251e48684d0915f 0x1eec18f85130bcd 0xec43d2871f051e 0x25263fb86268a27))))) (q (q (q (q (w 0x1ae407681c90ac2 0x1dea4a5c1b10a26 0x25360e585690fe6 0x252c3a483970e5e) (w 0x82436c875906fa 0x12ac223844309c6 0x1bac0d884bf0e7a 0x87436986b70982)) (q (w 0x23c24a5c4fd120e 0x104c3a485e70762 0x43c22e828f11fa 0x10c421786b90e3e) (w 0x110c271837d128e 0x1d42478c4ab088e 0x1bac39e88f11296 0x1d6435b84c1097e))) (q (q (w 0x241c10e86d30db2 0x1eea36cc4ab09fa 0x164c2f348f1851e 0x179e36c87648b27) (w 0x1f3c1be85130e79 0x110c22384ab09c6 0x10c43a888fb0eb2 0x224a289c765128e)) (q (w 0x1cbc36cc45d0666 0x138c3e783970e7a 0x110c22387650956 0x10c43a888fb0eb2) (w 0x1d244a384330e3e 0xa8437545138a26 0x88c36983a503ee 0x544255890709c6)))) (q (q (q (w 0xb5c16784470eca 0x144c49686b90886 0xf520a8c90d0bce 0x4ea167c31f0762) (w 0x112c3e642d781ca 0x1ddc2eb43a5889a 0x111e40b88908887 0x185c24285e302f5)) (q (w 0xa3c22e8891088e 0x72607681c882f7 0x17aa223c0270555 0x9e41fb45138a4e) (w 0x43428640ef81de 0x11942aa45278aaa 0x11ec0ae84728baf 0x5460a887608bcf))) (q (q (w 0x22442f5c47f081d 0x21c28646b988ba 0x1bae0dc83050da7 0x11f238fc1130f91) (w 0x9c43d4416382c6 0x1cf604385108e5f 0xb8613b82e1068d 0xd1a3a4c80f06a9)) (q (w 0x5dc08b475184ee 0x15f208bc1370276 0x4da0bbc20f028a 0xa3c087827b002e) (w 0x9cc14688ca8afb 0x87427f82548eb3 0xa5408587cc8ec3 0x7f60fe85fe8217)))))) (q (q (q (q (q (w 0x12429680030111 0xdfc16e80290842 0x14b603986508113 0xbce17982f508e5) (w 0x1d9635c88811091 0x93a3d4c7f70efe 0x7ba3e4c4e71072 0x205e24b84d510fe)) (q (w 0x8dc11d80df02a9 0x20e60a881ef03e2 0x21fe220843f0bfd 0xb1a117c4d9045d) (w 0x13dc27a82f509ae 0x224611e824e9103 0x1022449c22d11b9 0x237607681b101ce))) (q (q (w 0x23ee26c81fb09e9 0x155247ec2230c81 0x9ea483c1a1033e 0x24361a4834b05ba) (w 0x251e25984e1080d 0x252e13582910eb1 0x253e073820d03a1 0x43c48484ef0825)) (q (w 0x254e087841292a3 0x3fa37bc07f0ded 0x5440aa495588aa 0x1e4e0a8879282ab) (w 0x85a2d1c1510b45 0x54422c421782a2 0x84e0a8821288b3 0x14e2462c1511189)))) (q (q (q (w 0x5443c8453982a2 0x236e0a888da8f23 0x402471c15111c5 0x544302410182a2) (w 0x183e0a8860e8c0b 0x32311c1510c45 0x544008400d82a2 0x66e0a8819a8023)) (q (w 0x182247fc15111fd 0x544480460982a2 0x1bd60a886f49203 0x1e723dac1510f69) (w 0x544059479d82a2 0x5460db81fc8167 0x4020dbc7ab0ef5 0x87425b81fd90b6))) (q (q (w 0x2566008859a92af 0x1ed619583270f6a 0x16f2031c08b00c5 0x21e2045c011001a) (w 0x1bd4307821109ba 0x8743b081a5044a 0x8dc37a4211896e 0x181a43cc255049e)) (q (w 0x21e410a88e30dea 0x161621485848c0f 0xd624acc00d12b1 0xfac1fb495b8522) (w 0x256e043895a87ef 0x5524aec5590d3d 0xf52120c2430482 0x6d40314243864a))))) (q (q (q (q (w 0x6d601a872280c7 0x5523ecc06d0fb1 0x61c471495f846e 0x1bdc0be811492c3) (w 0x13fc108417d8372 0xabe15785ec8423 0x1e4a37bc02d0b35 0x258e12782550352)) (q (w 0x88410a86f511b5 0x259e27f896592c6 0x8424afc23b12bd 0x23a24b4c4b710b6) (w 0x151408a48e984e6 0x151623284f2822b 0xb8206bc25f01ad 0x25ae3b987ab07d6))) (q (q (w 0x131438484451075 0xa3c45883548e13 0x22c633f86069077 0x161a082c1050285) (w 0x144406b4143805a 0x35e139827111d2 0x21e446281a50425 0x10b4183841e90f3)) (q (w 0x25b6222841a860f 0x111242fc85f08f5 0x208c451496f832e 0x25c6474834a9047) (w 0x864451895f0fdd 0x81c03287de9147 0x1fbc0f58155023a 0x3dc41c895f092e)))) (q (q (q (w 0x1a74451878b10a6 0x6ec411411d8376 0x20e407b8482840f 0x13040f880df040e) (w 0x104208ec1bb023a 0x25bc2e7420789f6 0x12940f5842d0a7e 0x25c2208c4c103e2)) (q (w 0x25741a544838f56 0x10cc36688510d8a 0x13f426585f10862 0x1b5419986cf0dae) (w 0x104608f84108b9f 0x47436a87c50b9e 0x173e21688e0823b 0x1fbe194832d0b7d))) (q (q (w 0x1c82411c5db0cd1 0x4542104853806a 0x2124231846503ce 0x193a08ac4f710d2) (w 0x22a20f3c38700e6 0xa34481486980de 0x1bc37b48a385ee 0x240e3c9824e9153)) (q (w 0xebc163871f0a21 0x5c445284e292bb 0x25be01685a8914b 0x25bc0a18271056d) (w 0xdf41a485a70b22 0x1adc24b84bd114a 0x9520a1c33309f6 0x216c0ea81bd0dea)))))))) (q (q (q (q (q (q (q (w 0x6f6258821d09fa 0xb3a15bc7ad1099 0x13f4481484d8f5a 0x1c5c1c385db0cba) (w 0x13f445b45db8c8a 0x16841d8877f09ea 0x1fac1a5874508fe 0x12f41998271115a)) (q (w 0x22b42ed86dc915b 0x1bc0e981430d6e 0x374258833300e6 0x22a40de80f701ca) (w 0x20a206ec11d10d2 0xbb207bc2cf0f36 0xe1c07b411d89f6 0x74c325811d0e86))) (q (q (w 0x12f43a7828f00e6 0x6f406e87190d6e 0x37645488690666 0x1bc01682670a75) (w 0xd1406e843101f6 0xd445488690962 0x3de2bb892481bb 0x11d207dc4bd07c1)) (q (w 0x44c2da411d82b2 0x4442074143852e 0x13ec3d241bd88c2 0xf8606e86d683a7) (w 0xd1a230c4311185 0x21443dd837d0ab2 0x125c21888a50d9a 0x1b3c19986b709a2)))) (q (q (q (w 0x12ac27d85cf0bbe 0x37436a83e103a6 0x11d627e85ce83a7 0xb7a258c3331075) (w 0x11d4367453b88fe 0xf8425583b10962 0x1b140e986cb0daa 0x142a0e9c0dd10a2)) (q (w 0x1b540e984b18866 0x142a0e9c0dd07c2 0xf8436a81d30862 0x60427940dd81ba) (w 0x74e14284588303 0x20d428c861b1109 0xeec23383550b66 0x244c0f04285852a))) (q (q (w 0x16dc2d985770a32 0x11543c943e18dfa 0x219222cc4e5049e 0x142e1998467851e) (w 0x15661dd82950f45 0xc1a2dac2911195 0x211c3844307823e 0x1d9a2edc75b023e)) (q (w 0xf4c28145df8f1a 0x7043ef46fd8bbe 0xf540db85c28e13 0x1644238860c836f) (w 0x21223cdc2ad0b66 0x11fc17d483b8466 0x11fe0bd828f0ed2 0x6d4423c45d0762))))) (q (q (q (q (w 0x144a432c4110eba 0x574410845109b2 0xe1442b847309e2 0xfc447b82cf08b6) (w 0x1e6c42e85c10c36 0xec42d984e9106a 0xccc423875d063e 0x169c2c8860c82bb)) (q (w 0x1d643cdc34b0a27 0xa4199838506fe 0x1eac06b83468eb3 0xa343ac83d50b86) (w 0x1db41aa895b00fe 0xccc18f884702ba 0x35e0d883b10052 0xccc43286ef036a))) (q (q (w 0x57637e85df01ba 0x20d428c861b0ec9 0x1d241ea41b58b66 0xd243d683d48bbf) (w 0x1d2606787ec8dfb 0x130430084c1060d 0xc1e21685cf0922 0x1eb61f583330179)) (q (w 0x1fb620080e5039d 0x134238cc7a50e31 0x1c6638c88658862 0x10c43ae847108cd) (w 0x1c8c19988c3085a 0x213c43c865088cf 0xd4c183875d051e 0xc1e3d287230d42)))) (q (q (q (w 0x1d3418380d70ddd 0x3743d2872308ce 0x5763b380d782ba 0xc1e14b82951195) (w 0x119e0ae84ff0e95 0x9c4434c3330f35 0x119e390846710f3 0x176c14781b506a9)) (q (w 0x13fc3a583b10666 0x13fc0ae45db8e42 0x115409f80b29153 0x9a41ff840509be) (w 0x4fe259869d10d2 0xb3c08a82910571 0x15dc2c885c10c36 0x16dc2d984e9106a))) (q (q (w 0x19a404282330eda 0x1d6c1f78429027e 0x1d2c1d8831f108e 0x1c2c09583331152) (w 0x1d4c2ed86ed0e42 0xb7a08ac15d08ce 0x13640de87e901e2 0x1dcc2ab85190a56)) (q (w 0x16bc2d9838506fe 0xccc3b688a10ab2 0x11741f581b10762 0x19f426b895c827f) (w 0x25ac2ab88150bc6 0x185430b81db0a36 0xccc424851f0c3a 0x1fc1f581b10762)))))) (q (q (q (q (q (w 0x5c1a5413f827e 0x1f743d581cd121a 0xc1c2804883b7 0x1eac0ed834b0692) (w 0x45601a811488cf 0x11f22abc37f1295 0x17443b6455990ba 0x13fc1d8874a8ba3)) (q (w 0x1fac24381ce8bb7 0xe341cc85be90d3 0x259c1de86689153 0x1f8443448ad8d3a) (w 0xe342df47e18696 0x1c8446683e311de 0x574456874a9197 0x44c14b886c9227))) (q (q (w 0x244e1d88912924b 0x1c824aec2a90845 0x214a4b5c74b119a 0x16bc3d5834b04e2) (w 0x214e48983330eda 0x244e47783c10b7d 0x258c31b89190cd1 0x193c4038223035a)) (q (w 0x13a43d585c1107a 0x1a74199876d0b5e 0x117c17d83ae92df 0xe141bf8421060e) (w 0x181c37642fb8666 0x259433443af8d3a 0x57442983af010a 0x1d2a1d7c1150d3a)))) (q (q (q (w 0x25ac489445f9196 0x117e3a5872108be 0x201c11181a50c1d 0x29605380a490a7) (w 0x1d6c22e83071109 0x73c07280170b0a 0xb741c18269014a 0x193c03188a10696)) (q (w 0x12cc385833310a6 0x3740d883af0ea6 0x16dc28d80bb0466 0x16cc28c85af0f56) (w 0x2143b688350c36 0x19a408a86070dda 0x1d2c456869d12ce 0x1bb4042881102ba))) (q (q (w 0x22b44b386690c0e 0x45434e815d0e96 0xf5418d87fe814b 0x1a7430343af8c5a) (w 0x19a4042896e8b0b 0x1a7411189630762 0x19a41d988f290a7 0x214c327838712ca)) (q (w 0x57405285850dda 0x5da052c1150d3a 0x7ee0fd811582be 0x18522c2c44511ed) (w 0x1d64167485383b6 0x1eac27485c31086 0x13f405248858b42 0x6543a2415d82ba))))) (q (q (q (q (w 0x117423f48ad8dce 0x12ac2e788ac88ff 0x9c419987a09197 0x23ce288825e8f43) (w 0x166449a827304e2 0x24d63d2871a9227 0x1e5a4b1c7d50f4d 0x16342f0886108de)) (q (w 0x9c41f580bd0dfe 0x11be3eb81ca817b 0x130437284610dc5 0xa3c19980bd0d6e) (w 0x2f625589631196 0x181a230c333108d 0x173c23086e70d26 0x2f60ae80bd0956))) (q (q (w 0x1e9c26584331161 0x2f60ae84ab017a 0x201c0d689190c69 0x1eac2e0883d0c9a) (w 0xecc1ab85af09d2 0x1a4c4b283690cce 0x5742e7833308c2 0x118605e81d70956)) (q (w 0xd5c41a861b1075 0x259432e80850766 0x132e19987a50cfe 0xec4042856b0e19) (w 0x118426589348ad7 0x2f4255815d0b9e 0xdf43cc865c88c3 0x1c5c33f88a512ca)))) (q (q (q (w 0x13343d283f1092e 0x120a265c4ab0e32 0x16dc2d7838300c6 0x1e0445e8143050a) (w 0x1bd2031c0850466 0x88c103825509ba 0x241445241438956 0x1adc3328497010a)) (q (w 0xa1625586d90e86 0xa144b2800f00f1 0x198a142c1c5068a 0x1a2c324896500c6) (w 0xccc14284311186 0xa3c01480dd02ba 0x57405e84610996 0x112442e847680c7))) (q (q (w 0xc8c22e84e50b66 0x198c31984dd0f02 0x12ac4b281430dea 0x6b40ce8223051e) (w 0x125c1034143900e 0x88c0a1868b0d6e 0x118426580630956 0x2042031c15d017a)) (q (w 0xda433388a5077a 0x1adc4b38431092e 0x18c3a2869309a2 0x75c255815d0b9e) (w 0x302031c461017a 0x15fc03288e30316 0x8ac1278253005e 0x15ac32a866f027e))))))) (q (q (q (q (q (q (w 0x10bc359833308ba 0x19601486ab09a2 0x15f43f983850691 0xccc0e585990ad2) (w 0x237205ec1f70362 0x674099813f81d6 0x8b405e8209049a 0x16bc48488290456)) (q (w 0x21c0ed856f0a92 0x43c0d8833300fe 0xd5a05ec86703ee 0x7dc05e8133908a) (w 0xccc1d88065021e 0x1eb2032c1b10052 0xa543e683a504ee 0x6f426b84d91286))) (q (q (w 0x17fc2ec81cb0f76 0x16842d3851b0fee 0xdf41f583490b56 0x1ac448788a50d66) (w 0xa419986ab007e 0x19426684970362 0x3ac20440658956 0x4e409b822d02b2)) (q (w 0x76c2b785491212 0xccc03f8087017b 0x219c0fb810f0362 0xc16e80488287) (w 0x1eac0ed83490696 0x4cc2b782950772 0x50c49281e310da 0x6c4014833310ce)))) (q (q (q (w 0x2492024c1f7021e 0x1240324143810e 0x188c114404980c6 0x88410a822311b6) (w 0x21432a845900cb 0x1adc24b866f0956 0x158423788bc82b3 0x1acc22e8159110e)) (q (w 0xfc35b84970db2 0x6c40e284ab068a 0xd520acc28f055a 0x15b427487f712a2) (w 0x24dc273415d83ee 0x72c1a4820906fa 0x62430741bd8956 0x6f2126c24f03c7))) (q (q (w 0x7dc0ae85610b42 0xccc024828f02b2 0x1ada024c1b100c6 0xa1635a8159897a) (w 0x19410387910451 0x125c25e869306d2 0x1f9214ac4ab0d6e 0x1d0a1b4c0ed04e2)) (q (w 0xd221d2c74511f2 0x1fcc1ab831d863a 0xccc2b0856909d2 0x16ac07b824e8813) (w 0x10240e581bd0412 0x7141998345052a 0xa140fb81b103ae 0x12ac1998369074a))))) (q (q (q (q (w 0xa140fb82ad0362 0xd2c03f888481ef 0x9c43d0895b06ae 0x1ad447084250d66) (w 0x20a214ac3b10666 0x158426b84e91296 0xccc0e585991226 0xd242ab834a874b)) (q (w 0x15a427487f31052 0x4fa204c3330ac2 0x16ac2d0857702a2 0x20d41aa415183ee) (w 0xdfc26c894b0916 0x20f41a4834b041e 0x141412f857b02a2 0x7340af80eb0a22))) (q (q (w 0x1fc04383a50812 0x6c40fb83690762 0x4540e6415f8666 0x8c42db851b0396) (w 0x17443b68387045a 0xec40d8815f1142 0x23e4325411583ee 0x45414a415f8c9a)) (q (w 0xa403184ab01ee 0x1f8c1a440f78092 0x5c43a7837d01da 0x1d1438d88cd121e) (w 0x13340fb8497097a 0x83e0d884ab050a 0x97e35a86530d55 0x57c2b487f31079)))) (q (q (q (w 0x12ac10482230396 0x3ac4798150850b 0x16ac28d81cb039a 0x4ea0a8c1f70362) (w 0xd2c00b8255033a 0x15241428151121a 0x5e0fb81b103b6 0xa1632286530c99)) (q (w 0x93c273822b0f29 0x15e417a82850446 0xd241be837f070a 0x1dfc3f98829107a) (w 0x7342b0856909d2 0x12ac199801701da 0x1fc0fb83b10362 0x1a241424017810e))) (q (q (w 0x22842e883870456 0x7dc1d881b1002e 0x12407b820f04be 0x5e01480630666) (w 0x8b4024c13f026d 0x6c401480bc81ef 0x132205ec867021e 0xaa209fc4bd0856)) (q (w 0x4fc36e4027804e 0x4fe25582f90dce 0x1a02107c2b707a9 0xa16203825f84d2) (w 0x95214ac3210575 0x137414a88170c52 0x112410484e50946 0x12ac07683f910d2)))))) (q (q (q (q (w 0x16843bf85ab0a36 0xd2c2d385d90b22 0x160c3e442a984e2 0xaa4167837d070e) (w 0x16843d5877f0b86 0x12ac19982710696 0xd22154c13f0762 0x156215bc333109a)) (q (w 0x1f2424786190892 0x67418f82b706fa 0xec40af8223100e 0xe1c15b415f8956) (w 0x4fc154815f05eb 0x4fc0ac88ac827f 0x81a09fc063002e 0x1304371864111fa))) (q (q (w 0x167a0afc4ab092e 0x190436e806d005e 0x1364085420785f2 0x117435c863b09e2) (w 0x89c1fa8277089a 0xfac1d886a501da 0x1fdc3bf85d905f2 0x20f442785a10b4e)) (q (w 0x89e0318333040e 0x9de36e842f0dc9 0x81c41e85a10f52 0xec419984d1044e) (w 0x5c0148333108e 0x13843c44207827e 0x233434688a508ae 0x9dc0768041085e)))) (q (q (q (w 0x130435286e30dba 0xccc26886b7092e 0x121c20642278956 0x146c3d58519037a) (w 0x6f62db85af0b66 0x1aa401b80650f21 0x6f41aa83bd0cb2 0x1adc0af845d013e)) (q (w 0x1a9437186770082 0xab40e28333068a 0x81c17c8227051e 0x5e00b8063027e) (w 0xfd42ee855111bd 0x1f8209fc3eb01da 0x115a0afc27101da 0x18ec18341bd8f12))) (q (q (w 0x25242d042079052 0x1a8c35f86cf0692 0x130425e82ed0d9a 0x125c25584e706fa) (w 0x243c1fe86c4844f 0x89e35b8333044e 0xdf41c388a50d95 0x103c2f087ab0692)) (q (w 0x243c36683eb0be2 0x1afc36786c5021e 0x88c10e863f0d46 0x125c25e84c1044e) (w 0x18c25583330d6e 0x227802e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524871),(8,119860593524883),(9,80274013601808),(11,77380587629292151385006133),(12,1878038430424858629),(19,963883583378350223),(20,67),(29,386578382959305069783817540949021254983697),(31,11274756136),(32,15099961385),(35,389300641935207681905832873525591345864708),(36,3457018417708290704880724841978397441873035270),(37,15089787958356128948230),(40,1491011),(45,136904567349449),(49,9335173990520095170645),(50,5192923320275154019433722261291167),(53,116010960257179),(68,1182075624587667325345406371240480246419611654),(69,981897982156111924),(70,3800466176182281904190),(71,9445872513900344090685),(75,75564874335441879278280851),(76,1139527817807634633),(81,12282282143),(82,1116985623434682453),(84,29319845686869884366176268),(85,1116992766971650089),(86,9076838540034976899143),(88,1139534415078768836),(89,846773498512949407),(93,3547423),(94,144296839109131499539900294594270576394246),(95,1135007172259405847),(105,231979223440663917566649083371293077455485437705601028),(106,140752589652175),(107,9298280502372676067413),(108,8781695141208258961583),(109,169880721203282),(110,92914571714612),(119,13134536697925339521029),(122,10773348923201055662084),(123,3457018417708290717260125234832200190864277510),(125,136905574113449),(127,98967590600869),(128,9445872501801488810146),(129,125356406538405),(130,70126110063690805182537894),(133,144296839210555928168030771995941166981159),(138,17614339990116372680574369274322657321),(139,732949363068074820290069430278),(142,1657385143259996197),(147,75264155684704446714396840),(148,1035923583082487942),(150,13577299093585620426789),(151,77380587570812985120686244),(152,1116992775226073129),(153,232759024547746369773009944598),(158,126455716888743),(159,32644797613768524266119209),(161,31133049957871486172020743),(162,1806001728584532012),(168,464162762820157606665100919322827068424198),(169,127005875388585),(170,102266259734690),(172,16980582631),(174,1022569605499681986249430048809),(175,30528513261097222930866217),(177,1657368647431487533),(179,5192923331761572835453108523466949),(184,77380587633871626778149068),(187,3910984495092619116572),(188,886458763679633921591971536934),(189,549495785696976969),(190,6288274916705936020898976387719174),(191,11437233557518980341775),(192,1720442132025958439),(193,109956800512052),(194,128452426897000134244352014),(195,17181368495),(198,16040706225),(202,139104932864183),(205,1153021021282099345),(213,104466222522513),(218,188578525929566),(219,3579091739247999885392),(220,11437373169657520111635),(222,1153051812037230780),(227,633901773896676369315980345541),(228,93091014622876103306788905),(233,623995532835148849703758168264),(237,567607605098280528745254906696817048698886),(239,17180368945),(241,633901773675207330947912835234),(242,13245041498890371907606),(243,1116992219900518485),(244,14429905031),(245,12752183462),(246,1040435979809603750),(249,135252682399925),(253,3910993503941141241884),(254,77380587606841230236229800),(255,128150638163960843855085594),(256,127005875388551),(257,139103322226908),(258,1153060607928934588),(259,4259907857476331996356888170047886361530351620),(263,250093207855174734044971270217),(264,1139534412930949282),(265,103915527094429),(267,1139514621251829917),(269,981888634763567250),(271,3800421137436624863254),(274,1153060604975915181),(275,77380587629292151385006152),(276,7822320306145646051472),(279,210013029621791),(282,1153045214095081631),(287,136903627440168),(288,860288145685758111),(289,1585320401457348625),(290,1932094823381745732),(294,77380587606836832189685922),(299,122060220833975),(303,7268431542942029185097),(304,108312768168070),(305,109412279795846),(306,116009349562502),(307,15234908294),(317,247610980104290664207699984388),(318,15385134050509878386741),(320,1031445275242807497),(322,40546241087151244270244993419222581321),(323,1387141674337493045),(324,70126110207823587592184006),(330,1477234008990973969),(332,12027736546106405347334),(333,12027736550504854511622),(336,140754200207543),(337,968384434159239314),(341,1035941177416278150),(343,61146719118777743403373532314102964290),(344,968378385771675814),(345,1121523314164293729),(347,436899747228983369),(354,3579091739247865643040),(355,15053020595190753755202),(357,112710814679174),(359,1585320401323089993),(360,113810326306950),(362,120407396073606),(363,1333156203169447977),(364,119860593524899),(367,59152795997940253360276976861945643044),(368,107606942186589563183054925),(374,9445872512250003554485),(377,202317387915335),(378,436896998315597853),(379,227054990254153),(380,16980582583),(381,555358437175246577251247934885010264440836),(383,218259904036963),(385,9445746397715132563615),(386,124825059254940277282226198),(398,12544939015328536109138),(430,9335097462319832506541),(433,14899929286),(436,250089580634908448050632867881),(439,126035018123768025208995866),(441,1013431976714674377),(444,14161526967),(471,4605623893441410862842364117251976384364396588),(486,8265105224756295360654),(496,2231320098346938706413961194430486),(502,9187550532977523703905),(505,1603336998251765833),(507,1603338098971279396),(509,126457663258823),(510,9445872513349582291125),(513,1062977070777794724),(520,136904701305001),(522,8597151127729539006632),(526,1071984270166769830),(528,123314344747336099095494722),(545,948365436718558074480762478614),(546,16040648878),(547,1035941177416278159),(552,1639370194458083372),(556,633901773896676367114205151391),(559,9445872512795128102984),(563,312046129140213718320428267579240853250857319914684422),(566,16040706222),(568,1135032463845400645),(570,1139547611298848937),(575,463922444504809545),(583,1153060608667254972),(600,139104932667561),(605,1950089428534181924),(616,17181909224),(617,9076834035888882860232),(628,3383639),(630,127008023060627),(643,136905639665701),(644,15384953880132746133523),(645,463918596079820868),(646,1787965337157812228),(647,1823994134176776196),(648,1842008532686258180),(649,187473242693700),(650,139104933036257),(651,12654889807018344243222),(652,3481959),(653,3547445),(654,1860038328989499414),(655,463926293265104934),(656,262468981064678267941168398340),(657,136904768676053),(658,3547409),(659,17613609726801645310645872814238875652),(660,14499618272979467206722),(661,14942340130748496445506),(662,16912916508),(665,210563859578960),(667,3547421),(668,105015844151461),(669,59153140811283822525892697686089777188),(671,1071984270166614182),(672,3252517),(673,3252519),(674,210014908694575),(677,9335097462319832473764),(678,3481897),(679,2695465),(680,3547433),(681,1040432131183337631),(682,1783483730447679532),(685,1842030525603495980),(686,136905574113481),(687,13208868674098198011942),(689,2531625),(690,3449141),(693,4058720593214215479327),(694,3383607),(696,3137847),(698,1585320401456832529),(699,3547447),(700,2150187984958800258232302042628102),(703,92368775725096),(704,125354124558436),(706,9187519006128716759137),(707,109960961769544),(711,3449161),(712,3481929),(713,197367706492998),(715,116558031536212),(716,25692699239116722097528882),(717,16912629894),(718,117657543163990),(719,100065357119542),(721,127006345191596),(722,33551491928950896100589612),(724,126453636186214),(726,2810153),(728,140750240473255),(730,17614096576439607659686152916426702852),(732,1153045214564933789),(733,1008926177124515936),(734,98965845491764),(735,136354073264332),(740,3514721),(741,10921594022637202702377),(744,232759024658453856363122933782),(746,2941225),(747,1783486482448072748),(748,3481957),(749,1157564209098907735),(751,479174403733819261588376388718254826782726),(753,3449191),(754,983027757818548728225922727940),(755,202317522141229),(756,1153060607123661005),(757,1612356293946564646),(758,911157118063833467322133741634),(760,126455917699124),(763,1661859052046852134),(764,138552827691103),(765,5192923331761572835450359744471250),(768,1108013067185963143),(769,28412966877252668013076502),(770,1153024870982107281),(771,1153060605110067362),(772,1139534413065109649),(773,12987503176741796053024),(774,180326417113156),(775,633901773675207329297907171490),(776,981901280825409620),(777,1108013615867904201),(783,711654512695975969),(784,210013029818447),(785,102266460979345),(786,968374537145360519),(787,1612345298225913897),(789,4058720597062372016160),(790,210013231210558),(791,954842291477291049),(797,210014103625815),(798,76473782561666368001245357),(801,127008492937378),(809,139104932913353),(813,968384433085546643),(822,1121522765482492051),(824,69823399128548118870745222),(826,3800484173536549052457),(829,15053020599039849799746),(830,11363649243757330972677),(832,3394583760616230035524),(834,3726656681889508229193),(839,1657385142790520909),(840,31133566511758590756855876),(842,30528992813383398277398564),(844,138005219827910),(845,886458763938100011655152197670),(847,13208364209366677250121),(851,1026940575633997924),(852,116560313417863),(859,16980582646),(860,1720571877149884454),(865,1139531116677685405),(873,119989097627488584571437060),(876,463926292795531337),(877,136351925542928),(885,68629448166560168975544797959681261572),(888,12618036870511105581135),(889,436899197338763296),(891,16912818322),(893,135252212596895),(894,3579091739247865643088),(896,3579091735399373201437),(897,436895897260122141),(898,262470492037476332793527459884),(899,135254830178519),(900,136351724232838),(904,1117015317564457119),(911,13209409044479287418887),(919,13134536690778379984932),(926,123615875086332472095555588),(932,3579060210201847373841),(936,12544240884268099321933),(940,2150175606465433851066798106099718),(944,139103321890992),(946,1720571882518667358),(948,12618036868861838114889),(949,93693817303195486557224967),(950,1540282755446382614),(951,210013029818430),(952,16711999717),(953,3416421),(954,13023824688492535275542),(955,1540282755446104086),(956,232759024658453856363122958367),(957,186923151450197),(958,1612349146651205670),(959,3383679),(961,123709488226505),(962,981885336094474395),(963,117658348167263),(965,2007221),(966,17249017952),(967,9445872512251077689564),(968,1153024869572796561),(969,105014904504479),(972,414379000178597919),(973,436895898602643524),(974,626471413061253001856599474333),(975,135252212498579),(977,33249260510085932839911446),(978,140754200109225),(980,227061432901726),(981,3416405),(983,29319919527919614859722784),(984,1720563079982800927),(985,118210252169394),(986,1135030815786934473),(987,1035950523265114246),(988,3449173),(990,14094852763866106617878),(991,1153060609606779061),(992,12986944728737324982289),(993,252563344724350999821138575364),(994,16712114228),(995,16643686452),(997,16980549716),(998,262470492037476332793191841836),(999,140754200461527),(1000,16980549684),(1001,2150128559605231334346751075393563),(1002,140754200461495),(1004,66498963705999737104867468),(1005,118211393142943),(1006,3416373),(1007,16644194438),(1009,1535758262816096292),(1010,25692699239114522872922148),(1011,1531279404817883209),(1012,1819512527466643500),(1013,3726683702387559399460),(1014,6247586343999069434111790217076786),(1015,1117016417277452433),(1016,3579082728199984545824),(1017,3514709),(1018,123709488152735),(1019,3383655),(1020,16644284550),(1021,210013029883966),(1022,14161469606),(1023,68623545450574200442419604513853259820),(1024,495447641426477104),(1025,14094852755069543628822),(1026,14429905059),(1027,140754468339869),(1028,141303956029526),(1029,136905708339413),(1030,12617900199),(1031,12027736547755672788998),(1033,1387154318989656117),(1034,3449175),(1035,1720513058647195742),(1036,3579091739247530025028),(1037,3579082725450735730720),(1038,262463237744553761983627837444),(1039,36875705765386014138187814),(1040,210013029539887),(1041,614066015634506123501996793885),(1042,11363464596172743024676),(1043,195720251220004),(1044,1540284404713799750),(1045,187472101843012),(1046,139100503318692),(1047,25636462686),(1048,11437260579666835972134),(1049,9003074085041039228997),(1050,3514711),(1051,12617996332616565121031),(1052,135252212596908),(1054,1531277205324840989),(1055,8412679160296561352741),(1056,1720435536634175550),(1057,1540282755446382662),(1059,463924093772251209),(1060,210013633888318),(1061,4058720597061902254128),(1063,436896998315573277),(1064,8412616116498780954676),(1065,521329203197032897714235960086096571940870),(1066,180326417113158),(1067,1657385142522028080),(1068,14610298737421724516418),(1069,134153036538019),(1070,3481969),(1071,194071184932912),(1073,3579091735398031024157),(1074,140754200338601),(1075,463926290647785513),(1077,12544920962997009686610),(1079,1540284404713824326),(1080,135254360342623),(1081,226505570033746),(1082,29319919505397767626555414),(1083,4058720595962860273696),(1084,454916894517534793),(1085,136904701550793),(1086,136905708339381),(1087,227056332455986),(1088,1010274528383776625181474701374),(1089,14430027871),(1092,194069977014340),(1093,14429184071),(1094,210014103388219),(1095,180324806459409),(1096,140750106321055),(1097,210013029621815),(1098,140753528930479),(1099,140754200477909),(1100,1121523316177813670),(1101,981902380337037398),(1102,135254360244371),(1103,118210789040275),(1104,423388948346871830),(1105,47834125164617),(1106,77380587633871626778190044),(1107,73752924623199418436657316),(1108,1139547060267884750),(1109,3579091732649990455328),(1111,15237474527328594370598),(1113,229254349103186),(1114,1121531563521925321),(1115,17181409343),(1116,1117010918779699359),(1117,117111478616104),(1119,14899929223),(1120,140754199961781),(1121,16712007905),(1122,1153022121733275805),(1123,272377942098623948079652716566),(1124,16912916552),(1126,1153060607928934601),(1127,76473782561661418051346605),(1128,3449189),(1129,5192923329947888899567644306800796),(1130,122058073039007),(1131,11363649243757330972713),(1132,138548129177641),(1133,1153018273174143135),(1135,10920936393187690618916),(1137,139100905914530),(1138,8191322755910046335110),(1139,14610298741271156064322),(1140,2150158272886700121074969509773318),(1141,1585320401457348681),(1142,1153045214564835529),(1143,1153045213558153375),(1144,1612345298226176073),(1146,1950089428198563876),(1147,1121527164602982497),(1148,1153058410180960485),(1149,210013029638203),(1151,855787295776981137),(1152,9002871398865464369329),(1153,1153024870243909791),(1155,1783483730447704105),(1156,93695551328666912121331753),(1157,136904298799273),(1158,6896266878942124277331461853462532),(1159,140754200338633),(1160,1121523316177100897),(1162,1391643074404622372),(1163,18135953568273964353265700),(1164,1585320401456848913),(1165,140752589643931),(1166,30527590806790051067199529),(1167,127008023134406),(1168,12617996332616565317651),(1169,9335178530960543547549),(1171,999908531435200647),(1172,1153045214564835473),(1173,2924853),(1174,15100870713),(1175,135254360342735),(1176,139104932577468),(1177,1855516035584008242),(1180,140754468937943),(1181,16980582615),(1182,17181311039),(1183,1139534415213011140),(1184,1108007568553730214),(1186,1657381294231330864),(1187,76473007717346079250292900),(1189,2150158273491421285300415744196626),(1190,27808503967444253914079282),(1191,11363446580124294914077),(1193,13208364209364596613161),(1194,9335119980314882277541),(1195,1153060608130064552),(1196,138553096519884),(1198,4990062091780815740251610734182534),(1199,105015642783906),(1200,1153060605512835234),(1202,1153060604170485919),(1203,1139534412125585567),(1204,1139534413400809641),(1206,74357498236005667568992422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8412782250f25 0xaa61be860e84ef 0x1b3442886910d9d 0x195a176c2ad05da) (w 0x43c10f8459010a 0x1a8c33986cf0d7e 0x139c1be82ed07fa 0x12f424b84ab0666)) (q (w 0x195a176c6b70982 0x43c10f808500ca 0x1a8c33986cf0d7e 0x12f426082ed043a) (w 0xd1411382ad0d6e 0x5e00b80630666 0x5a031c7e31079 0x121c3f5401789fa))) (q (q (w 0x241a10fc36900cb 0x45e08b813b0a86 0x89e0768271043d 0x1742176c25911d1) (w 0x13e2183c3bd0466 0x18541ab840f03ba 0x22ca190c5af0bc2 0x9f436887bf06fa)) (q (w 0x110421f84c10dd2 0xc8427e84970666 0x10f422083330762 0x1ba425e8757087e) (w 0x168418e43a58982 0x6c413e887f0642 0x10fc21e84410666 0x8441fe81fc863b)))) (q (q (q (w 0x84610e84fd0956 0xe943a3831d0da2 0x12f426087570dd2 0x5c34b84fd0d6e) (w 0x5ae0b580fe802f 0x13a406885c10485 0x1c42187af0a7a 0xec401483330f86)) (q (w 0x36e06d867c800f 0x2284043807f000d 0x36c2df82f1000f 0x193c1be83930746) (w 0xccc07681b100c6 0x12ec2db40db802e 0x3b40d8833306ae 0xd2c13c87c28487))) (q (q (w 0x15a427487f31052 0x6c401481cd0ac2 0x155218ec33301da 0x8c40d082790dd6) (w 0x11ec1a581dd045a 0x1dfc42e87f31082 0x15842b385690ada 0xc742318317039a)) (q (w 0xa4121808700fe 0x1aec07681b10e96 0x90e00b8333014a 0xccc1be81510691) (w 0x5c05286bb0052 0x7403f8150863b 0x20f41c3884f1142 0x214183401d8666))))) (q (q (q (q (w 0x13bc1dd82ae860f 0xccc0f0876d06b2 0x418e42af84d6 0x6c418380070006) (w 0x29435d83b1003a 0x61be8029002e 0xe4c00082f10b7d 0x4ca000c0170746)) (q (w 0x4b2001c087021a 0x217423381cd08c6 0x16bc2d9837f0a36 0x1db409988a10b6e) (w 0x1e19981b10006 0x1e4c0b480db091d 0x1a7418383b10cd2 0x193c111824f100e))) (q (q (w 0x7dc07681b100c6 0x1ffa031c0170666 0x17041be87ab0ea2 0x1bcc1ed848f0b86) (w 0x334192815702d2 0x93c31b822b12be 0x1a7419988070c0a 0x36e44886690762)) (q (w 0x19a4096c7010c9d 0xec4199889101b6 0xc864af85a2863b 0x1a7418e83598442) (w 0xa403186ed0eb6 0x18e00b80a50d76 0x18c18ec1010da9 0xfc400b869d014a)))) (q (q (q (w 0x6c40fb836880c7 0xbd432743698666 0x8240af439381b6 0xccc1b486ed0726) (w 0x18c18e80a50d76 0x5c052869d0052 0x6c4183406387e2 0xd2447a85aa82bf)) (q (w 0x257c0b4848f06fa 0x104199824f04aa 0x182431b81a301da 0x1bb44b0831d8d3a) (w 0x1a7422f866902be 0x1b54113874b0082 0x18c3a580410202 0x1aec34e833307e2))) (q (q (w 0x193a031c017014a 0xa41d88001003a 0x5c05286bb03ee 0x88c12688068003) (w 0xa4000801d0c9e 0xec425986bb0d3a 0x5c05280630ea6 0x89e1ae895e8203)) (q (w 0x1c043278807049e 0xd6434e88910cd2 0x1a7419981010dda 0x1c8421383b107de) (w 0x5c3ad80630ea6 0x8943c988228203 0x87434e824f04aa 0xffc13f88d2849b)))))) (q (q (q (q (q (w 0x93432743598966 0x131441c435d80e6 0x11541ae86ed0376 0x1cc327838706b2) (w 0x109c08086d5043a 0xfbc19983450e42 0x5c3ad80630ea6 0xdf415b410187a6)) (q (w 0x201c12781890c1e 0x1a7417a864f0446 0xccc12643598966 0x936039864f070e) (w 0x18c3a983590201 0x89c12a4101802e 0x225406c4227849e 0x89c11088e312be))) (q (q (w 0xaa445040d987de 0x8743b0824f0312 0x1bb4042815f0daa 0x109c33483bd01b2) (w 0x12cc34e872108be 0xdf412f40d98e96 0x18dc30784070646 0x1e440c4845502ca)) (q (w 0x1a7412782551206 0x1fc4a542278966 0xae43bd8383055e 0x13a42c8885d0fe6) (w 0x15842b385690ada 0x193c19181cb0b32 0x85411188db0db6 0x19a411382090442)))) (q (q (q (w 0x1a74199815f0362 0x29435d80410ea6 0x5941be8284844f 0x6244af860f08aa) (w 0x2584259824f04aa 0x1bb430486370646 0xfbc34e8333044e 0xdf43cc42278ea6)) (q (w 0x240c376860f0cd2 0x93c11289010312 0x89c36a821d0ec2 0x4043a5804101b2) (w 0xa403187530966 0x29435d875b0d3a 0x13fc1214063802e 0x29435d81f70bb6))) (q (q (w 0x20ca06cc01700c6 0x1eac003834b0892 0x7dc199876d0b5e 0x3ac09d40078052) (w 0x5440ed890d0a92 0x92c0ce800700fe 0x7dc19981b10006 0xfbc01480a50d76)) (q (w 0x1d6c3908753084e 0x135442984f4800f 0x180c22a807f09d6 0x88c003822b0f26) (w 0x400e84b30c9e 0x19a400180d90ea6 0xccc0fb815f0362 0x29435d869d0052))))) (q (q (q (q (w 0x18c27f874b0bb6 0x4943844001802e 0x1e26281eb03de 0x14ea00ec4650f99) (w 0x13dc27a846508c6 0x8f400340d9845e 0x176431680d88203 0x5462d085a70efe)) (q (w 0x18dc021810302e5 0xbcc40084490346 0x20a42bc8463062e 0x36430b8815106e) (w 0xdfc3ff85d30be6 0x55c0a8877b070a 0x1c115824912be 0x40433487010c9e))) (q (q (w 0x1d2c3ad869d0666 0x1aec07683f1038a 0x8842d14103814a 0x170c1d74151848e) (w 0xd1c2d087ab0efe 0x1b404e41738666 0xdf427580b509b6 0xffc0b6826902e6)) (q (w 0x8dc0ab84550a96 0x193c003822b12be 0x12cc1f784270e02 0x40c08087530cd2) (w 0xccc00086ed02a2 0x176c3ad869d0052 0x1c8403184ff0e96 0xc940db4001802e)))) (q (q (q (w 0x2760198636800f 0x1c843a581e7000e 0x13fc2ed80010daa 0x1bb2000c01700c6) (w 0x128c26a855304fa 0x2164275879d05fe 0x215c23e84630892 0x1a742d785b310ba)) (q (w 0x1d4c259831f0eb6 0x168c03f86ec800f 0x20a41ab82910eb2 0x1d6c0148333000e) (w 0xe141be82f50c9e 0x1e00b866906fe 0x59420382690f35 0x1e7205ac4b308aa))) (q (q (w 0x1f042248637034e 0x13a442e85c108fa 0x67418f869d0b66 0x2142d186ec8203) (w 0x2d4003810106ae 0x193c111819d0492 0x1d4c1f784b305ea 0xadc1be875b10f2)) (q (w 0x13fc3a580010666 0x1e00b80630bb6 0x1f6205ac1150dd9 0x136c3e086370086) (w 0x19a43ff84eb0b82 0x8f411b815708aa 0x92c11580b512be 0xdf41c2837f000e))))))) (q (q (q (q (q (q (w 0x21e43a984b3056e 0xccc17a864f0446 0x29435d869d0052 0x13fc000874b0bb6) (w 0xada003c01700c6 0x400386d503ce 0x5c03184ff0e96 0xffc4aa84048003)) (q (w 0x170c1ea40078966 0x5c3af80008087 0x1bb409886748003 0x18e0e2875f01b6) (w 0x3b42b9854d11bd 0x2d445b8908816b 0x135440f40b583ee 0x93c22c83b10456))) (q (q (w 0x1a740af866908be 0x7dc3a984b30362 0x29435d810f016a 0x18c09640b58ebe) (w 0xc743a540638666 0x29435d802900c6 0x224433483bd0ebe 0x7c2031c0b50dda)) (q (w 0x4a427284970946 0x93c4af823b08aa 0x18c3a984b3005e 0x294390869d0816) (w 0x18e05a86ed0ebe 0xef41198487118d 0x24b43348307010a 0x43c126874b08be)))) (q (q (q (w 0x1b543af80a50d76 0x93a05ac45d00c6 0x7f406dc0fd12be 0x1bb2080c69d105a) (w 0x1f4436a8101016a 0x43af80a500c6 0x1fc05e4063802e 0x6c40fb80030266)) (q (w 0x29435d8333021e 0x203409e40b58ebe 0x102c11e81eb0496 0x18ec117810a8203) (w 0x20d428c861b0efa 0xfac3b687a30b66 0x135c05c836e8207 0xbec163861507ae))) (q (q (w 0x6d428882070de2 0x19a4081808300fa 0xb841fa844d0202 0x1d4c1f580ed01de) (w 0x1d7c05286bb08ba 0x1ea42e985c10b42 0x2241a540b98666 0x20a41ab82970692)) (q (w 0x16843af81b50de2 0x22619986ed0f52 0x7ac0ce81070269 0x246404e41018496) (w 0x170405c83f10112 0xa405a86ed0f52 0x22627f874b0e42 0x2d63fb877f0d71))))) (q (q (q (q (w 0x1cc327838710e6 0x29435d8333021e 0x168441e40b98ebe 0x1bb403987a90c9e) (w 0xccc04486d50172 0x18c2ed84ff0e96 0x6e2031c001002e 0x72c05e85610ada)) (q (w 0x43c0fb81b10286 0x61c37640898666 0x1d7c05286bb0112 0x1a7447182090002) (w 0x5c031821d0daa 0xb14067809c8113 0x13fc2ed874b070e 0xccc390864f0112))) (q (q (w 0x18e0318223002e 0xee057803d0075 0x19a437683bd0ef1 0x8ac34e879312be) (w 0x9a42018752807b 0xc8c1be86810d0a 0x5940b486db091e 0x1d2c496803d0296)) (q (w 0x9541158437011a 0xab42058333049e 0x29435d40898256 0x18c0008089011b) (w 0xf82044c0170ebe 0x1e4c3768669010a 0x93c11289010456 0x211c3a58761125a)))) (q (q (q (w 0x4ac34e833308ba 0x29406e86ba814b 0x404487d10daa 0x1bb2044c01700c6) (w 0xae42c5818702ba 0xf412986db0646 0xccc427874b125a 0x23436a812b051e)) (q (w 0x88c10e88e30c9e 0x40448221042a 0x5c34e875f00c6 0x13fc423874a807b) (w 0x400b8333007a 0x25b420f400180c6 0xf62598752802f 0x18e008800d0b0d))) (q (q (w 0x168a044c3c70605 0x15c4424408d8482 0xb9c0b840a59212 0x6644ae40b989c6) (w 0x1452027c053009e 0x12b447c4053897e 0x37612e8520817b 0x2502081c25904f5)) (q (w 0xedc48c410b898e 0x13e0c8804e822b 0x205a096c11102f1 0x140be41358946) (w 0x4f618a88a2800b 0x11620a8c25b1101 0x209c16f415d8966 0xbac0b384d082e7)))))) (q (q (q (q (q (w 0xe5c271849b06a2 0x13ec2558897092e 0x5e60fb890882cf 0x5420bec21d12d1) (w 0x7dc0524151905e 0xec4488884a814b 0x136c1c688a4830f 0x6de0de84e4836b)) (q (w 0x127c2a582c1080d 0x257c29c845509ca 0x12cc12a824f046e 0x43c0f28626837b) (w 0x79642e857283b7 0x79e1c683c107c5 0x7f624c84a503dd 0x116c0fa822b09ed))) (q (q (w 0xa2c20f841d094a 0x1314274877f1052 0x217c1ed42078762 0x38406f81f0844f) (w 0x17e311805e846f 0x154408b81b30399 0xe6430841178a36 0x78c12a41b3871a)) (q (w 0xe7c2df41e3849e 0xc64239423b8722 0x116c29f81f48483 0x12043b784f10456) (w 0x1dfc26283b1040e 0xb1c225824083eb 0x8343f442078c76 0xfcc42c42418416)))) (q (q (q (w 0x90e1ab85e50672 0x91e27483b105ee 0x8ac21184a503d9 0x1ef43b7828b08b6) (w 0x13a43bf835706b6 0x4413041ed898a 0x92614182d9001a 0xaec15c826d0b69)) (q (w 0x96c12e8354849b 0x3b407380d284b3 0x88c27f81e281a7 0x1440d880d284b7) (w 0xe7c04540d383ae 0xce41ab425f8722 0x175a13dc3b904db 0xc6423e847b089e))) (q (q (w 0x179213ec859120e 0x2482142c50d0106 0x3c42aa42978676 0x8c408488308553) (w 0x13dc0568354855f 0x69c12940ad8ede 0xade043876a834f 0xb0609d856303a1)) (q (w 0x12d41c8833f06a1 0xfe0fb803e85bf 0x6c409f808f0391 0x341308350811f) (w 0x128403885e905b2 0x12d445283e7036a 0xac16a413f872e 0x7261cb80d4836b))))) (q (q (q (q (w 0x4fe1cb80d5027d 0xb7c038802b04c1 0xf9c2f4832f0b7e 0xb8634e839701aa) (w 0x12d426d81c705bd 0x76e11981da838f 0x21428b84431005 0x188c12942df8466)) (q (w 0xbce31188da85d7 0x11fa0d3c95f034d 0x2d20bdc17b0902 0x216c33942f5821e) (w 0x179403e828485f7 0xbfe0a588fe850b 0x1cf2181c2750c19 0x91c183c259052e))) (q (q (w 0xc0c1c48381058e 0x13a412c82cf05ee 0x168a123c77f105e 0x10da163c23d05fe) (w 0x394203840307de 0x11f409d82690892 0xbfe15681a30576 0x9f6117828504f9)) (q (w 0x2360468221058d 0x1b4a121c28d0485 0x13fc09f431580fe 0xc5e478867e827f) (w 0x24f2121c24306b5 0x134439043198c46 0x1d6c2ed817a863b 0x5ea19cc4fd0e42)))) (q (q (q (w 0x1d2c3ad817b8762 0x10d419c831d09a2 0x43e3431d827e 0x9f43344339838a) (w 0x404115823d0c5a 0x2174091830311c6 0x1dfc17b81f50b1e 0x17142e3855109d2)) (q (w 0x1d7c38585cd0b82 0x18da080c3b10d3a 0x32c0678669011a 0xc7c34e810107b6) (w 0x1724123408d8762 0x159c2b485910bb2 0x6c446b83b10ac2 0x23437681310203))) (q (q (w 0x3b43a580750c9e 0x10e419c87530daa 0x23639086bb063a 0x23206cc7fb01b1) (w 0x59c046c31d02b2 0x23609f808c8263 0x6209fc3bd05bd 0x6607982750072)) (q (w 0x9c434a84890fd5 0xea427b403981da 0x42e0f5810b0456 0x10620acc8130691) (w 0x42429341f58856 0x63e0c785b08213 0x91e16682d3065d 0x136c12382810171)))))))) (q (q (q (q (q (q (q (w 0x1cc43e5833f071a 0xefc1c682028173 0x1b1c00086c88407 0x1cfc00087ca848f) (w 0x80c0ca873e84eb 0x2e40d388e284fb 0x8843ea83e70d3a 0x9f400087cb09ce)) (q (w 0x2e626d838d09fe 0x69e27f82e10e61 0x1a1c13ec0010d05 0x20b410e80da8503) (w 0xb7e1e188ec81b7 0x6f627f89610379 0x40de88050d0d 0xe5c0ca8730837b))) (q (q (w 0x4403c41bd837a 0x1cfa18ec2df05c3 0x65419cc7310002 0x2e4466839d063a) (w 0x13fc0de8957072e 0x131c1b341bd806a 0x1844000889b063b 0x98413182650162)) (q (w 0x6f406a82d90022 0x2e427f802f119a 0xcbc4b082048173 0x2e427f80d507ce) (w 0x430841bd8c12 0x2014140433f9136 0x69a0dec1bd06b3 0x2e40ca81bd068a)))) (q (q (q (w 0x181c06d8956834f 0x13fc0d3839706b2 0xd6430386090452 0x2e40d38397073a) (w 0xe7411440b989fe 0x4bc072891681b7 0x824317891d0e52 0x81417382e30362)) (q (w 0x184435686c70dbe 0x3541f3892d0172 0x69e27f83e3077e 0x159c097854d05ad) (w 0x68c48e81cb0ea6 0x81417382e30412 0x6c435d85bf0c6e 0x3541f38939125a))) (q (q (w 0x1bb427f83e3077e 0x4be27f89390172 0x13fc49c80db0daa 0xf9c045832d037b) (w 0x13fc1f183bf01aa 0x22c3f7812e8117 0x24e41f383e3077e 0x2392045c34509fe)) (q (w 0xca41ef800d05b2 0x22a2097c38d0732 0x13fc49c83e50786 0xd1409780da85af) (w 0x22e04582d70116 0x6cc1e189290379 0x36e04584ff072e 0x4416c8261127d))))) (q (q (q (q (w 0x4be1968611001a 0x4bc0d385e9065d 0xf9c1f180d5077e 0x22e27f808b01b6) (w 0x22a406dc3c31251 0x93c0f18189035e 0x1d8410e82fb044a 0x24e404581c5096e)) (q (w 0xe34170408b89fe 0x5f419783e7072e 0x22c0d288070062 0x12343c7412f89fe) (w 0x2040ff881c834f 0x3c423180470fa6 0x643bf81cf09f2 0x162c2c880bb0a36))) (q (q (w 0x9c415a85950b1a 0x19a4390864f0ea6 0x8ac0d887310ebe 0x1bb436a81bd8622) (w 0x135420d84290c6e 0x5f405c8051093e 0x5344b2818f02ea 0x65c12a8209100e)) (q (w 0x63e27f81a504a6 0x14320ffc17d0da9 0x3c402385550102 0x2ec28d8019039e) (w 0x9c415a85950b1a 0x1c84327875309b2 0x6c422087cb0cd2 0x18dc37681ff037a)))) (q (q (q (w 0xa2c0c784e30966 0xd0c0d3836709a6 0xb9c1d4807900c2 0xf9c1f183110bd2) (w 0x14409782db0732 0xc40be89390172 0x201c0a6896502ea 0x94c11582550412)) (q (w 0x11e04584ff034a 0x24e4102869d11c5 0x24e402385bf09fe 0xd8a023c4ff0406) (w 0x11c1e183e505fa 0x23342df404789fe 0x24e402382df0406 0x125c34c404789fe))) (q (q (w 0x1e611e87b280c3 0x22e26e8215012d 0x25e0a5814f035d 0x114205dc32305fd) (w 0x1a3a097c55b0bde 0x130437d414f8636 0x130435b8732831f 0x11ec1918632835f)) (q (w 0x59c0298280837b 0x37c2c2889883ff 0xc7c43a4203829a 0x1edc1b34205851e) (w 0xa0619e84c704ae 0xd3a15ac39b06e5 0xa4c20942d784d6 0x1adc35041138226)))))) (q (q (q (q (q (w 0xa4e2ce869d097e 0x12216cc00b001e 0x12634b8679021e 0xd421883170b01) (w 0xa5c44980490cde 0x1fdc3bf854d0e3e 0x15842b3856d09d2 0x15fa024c00b001e)) (q (w 0x9541158141014a 0x1240e58209049e 0xec435084fd09a2 0x126007800b0362) (w 0x7fe34581ff0d41 0x164a024c69d0092 0x10c42c083170646 0x3c0058587051e))) (q (q (w 0x230c0bd868a85b7 0x161c018801305b6 0x12401f869d006a 0x4e16c800b001e) (w 0x3840a484c11071 0x1f7c007800b0b3e 0x4e005800f0026 0x19cc10e84b705f5)) (q (w 0x4e00986a10093 0x16a2070c13104f9 0x80c07041318026 0x43e5869d08ea) (w 0xab400986930d42 0x52644483d481c3 0x2c00780e10525 0x2c007813081c3)))) (q (q (q (w 0x80e116888c8263 0x1a4c21584bd002d 0x53407180df0026 0x2c00787de8027) (w 0x37e0e28048802f 0x38433f8013002d 0x8cc052401383fe 0x38617283e2802f)) (q (w 0x1f7a071c38b07c5 0x2e005800f0026 0x98c1b384bf0fbd 0x11b2007c00b04ca) (w 0x4e20f84190326 0x15dc28c861d0d71 0xbe42cf414d8ae6 0x64a0ffc1f70327))) (q (q (w 0x64e0ff88d70362 0x13042d486270b3d 0x15843fb86b7097a 0x10bc00341938326) (w 0x99c2cd81930d4e 0xb4409581c504c2 0x1f7c00582d50596 0xb2c16882d500c6)) (q (w 0xd403140078016 0x2c16582d105aa 0xcfa003c0070afe 0xb54007859b00ee) (w 0x16f400582cb05a2 0x42cd4007800e 0xb2c168800f1136 0x229a031c00b05aa))))) (q (q (q (q (w 0x10b4405416582ca 0x2c42dd4193897a 0x166c0c985a902f6 0x3c44d826504c2) (w 0x2c16a82cb05a2 0x7fe0318597000e 0x99413080b10b35 0x2c603185970016)) (q (w 0x4c212808d0b35 0x99c0bd85a9097a 0x18c2cb82ad04c6 0x16ec007889b03fe) (w 0xb5416582d10162 0x1e3ef80070016 0xa22007c06f0b39 0xd1a031c42b053e))) (q (q (w 0x2c63d587730e5e 0x5520ffc3c90e0d 0xd820dfc839037e 0x98626184190616) (w 0x99e07683eb0d29 0x92213ec3bf0e0d 0x12ac01e42898792 0x4e42ea8952807b)) (q (w 0x43c46c845d0527 0x133425e875d051e 0x24b435e87230f1a 0x166c37b802f0056) (w 0x1d041e9816700e2 0x59c1e9878d0f9e 0x59c3c687d50dde 0xc04031429f87a6)))) (q (q (q (w 0x18e0fa80130592 0x1b5c49c829f048d 0x7d628086d70956 0xb2e3e284fd0f9d) (w 0x3a40b942d58dae 0xd14165824681d3 0x7d436542cb8dae 0x18ec074870483eb)) (q (w 0x8b4178814f0c32 0x174c2f985190462 0xfac313851f04be 0xec4366817105ea) (w 0x10bc2f88099021e 0x125c24d86bf0d92 0x1adc3ea82d509a2 0x1f1436886c109fa))) (q (q (w 0x1b5c0b386cb0d46 0xb2c363887b0d9e 0x12c436b40998d8a 0x202a04cc6c50132) (w 0x5ec36784bd084a 0x1b5c1a982470132 0x64c0bd86ce81d3 0x1b5c1a982470132)) (q (w 0x53c074808c829f 0xd4c1238099055a 0xb5436440998dae 0xcc443840998132) (w 0x53e2a088e681d3 0x5c62bb85e30d35 0x134204cc09903e9 0x77427a41938856))))))) (q (q (q (q (q (q (w 0x5c430b41f5826e 0x133a0b8c4f30c3a 0x91e25e83ed0922 0x12a2082c1470209) (w 0xcf4033836506ea 0x97e1f784c30972 0x1c1a165c4c706d5 0x6ac2d142d5897e)) (q (w 0xed418983d48357 0xb6e05a85c085b3 0x1e7a16fc2a7123d 0x204c41e42e1898e) (w 0x170c3d585cd0a36 0xd0c309866c85c7 0xafc1fd42e7897e 0x40a17dc92f06ce))) (q (q (w 0x40e1a5834905ba 0xbfe35680010d5d 0xc0625c824907fd 0x9da168c07105a1) (w 0xd9a13bc21d09fe 0x189426381530556 0x9d6255827482a7 0x6ca155c4ab08e9)) (q (w 0x12fc43e41b3872e 0xb561e482d48627 0x22a06fc0df0421 0x12bc14f408b8472) (w 0x8e60fb82ae8423 0x71a12dc39d04b5 0x10ec09741c78722 0x9861528260825f)))) (q (q (q (w 0x1792058c2710161 0x964142429f84b2 0x23e0fb808e850b 0x34a01dc0c90075) (w 0x12f403140c983ee 0x34e12c824280c7 0x2ea06cc82701b1 0xb241d340bb8256)) (q (w 0x99418e859e8487 0x12540c7425984c6 0xf14070823484c7 0x4be097847281c3) (w 0x133210bc2171245 0xf0407142658f8a 0x1c8c285874081c7 0x1ccc256843308e2))) (q (q (w 0xbec216875d095e 0x230c2168493091a 0x1b6439142a58d7a 0x84439942af8eaa) (w 0x10b4218875d055e 0x1d0435e88c30866 0xabc3c687ce855f 0x2562152c2a507a6)) (q (w 0xb54070823505fa 0x98c3ea40e18fea 0x11c40d887e4846b 0x98e25687c50a0e) (w 0x43c3b485ad0271 0x172c2a7888e855f 0x12f405e84cd08e2 0x8d437782af0eba))))) (q (q (q (q (w 0x236431c83e30752 0xa94020832d05ca 0x1c8c10887330666 0xa4a16ac0e10e82) (w 0x1bbc087845d051e 0x12b405e87d50eba 0x23641be86850eaa 0xb544ac832901aa)) (q (w 0x1ed439182110e66 0x3843a082a50082 0x6c44a640bd8622 0x66c3c886d70412) (w 0xa9402086a1065e 0xb3416980e10e82 0xf8c1be80e30e66 0x134206ac0bd0782))) (q (q (w 0x15206ac0d50586 0x235406186a900ba 0x38c06a86ef1182 0xb4c1e085b91236) (w 0x219c3ae4055817a 0xa9448781930eaa 0xa9409586d70452 0xf1c4ac839b072a)) (q (w 0x1541f383e50782 0x166a02ec2350dde 0x236415740bd80de 0x10405e802f0e46) (w 0x1ccc19983a9054a 0xf041e38959072a 0x1d0402a83e707ca 0x1d7411a86ef01c2)))) (q (q (q (w 0x1740e28265097a 0x141c131811680bb 0x1d7414884bd099a 0x1684274876906aa) (w 0x1043b1877b0b56 0xccc1be83a9054a 0x38439187410e66 0xf041e38959072a)) (q (w 0x15602a83e707ca 0x1a8402a819b0131 0x15602e803300ba 0x76c04282e70e81) (w 0x90c1e8405d8eba 0x1b41f283e706e2 0x166c02e86ef113e 0x1d5416182bf005e))) (q (q (w 0xa94020890f0326 0x134410880550cd6 0x1d54238821e80bb 0x1bbc3ea84ad0a0e) (w 0x1043a0833302be 0x1ccc02a866b054a 0x30e02e87230422 0xdf42b484850489)) (q (w 0x6c41f388d70d2a 0x1bbc3aa8471065a 0x1054256850712b2 0x12fc3e780db04fa) (w 0x19c03486d70186 0x4ac004803700de 0x84439982a50082 0x166a004c05d09a2)))))) (q (q (q (q (q (w 0x124c17d8367054e 0x2426884bf0f9e 0x2fc11986028013 0x99202ec66b0dde) (w 0x17e402e84c10186 0xa9402080090e82 0x1e34108873300aa 0x1943f2400987a6)) (q (w 0x2541c7837a8083 0x176004876680ab 0xf32032c7710ecd 0x13e222804f032e) (w 0xfbc00982c903a5 0xccc23887e480cf 0x11ec18a890680d3 0x21743b68893012b))) (q (q (w 0x159c13c84e90efe 0x118c46b87e50ac2 0x6c4199867b0842 0x2fe1bf80ed0762) (w 0x9e427483070ed9 0xccc46b87e50ac2 0x252061c0ed0362 0x1dcc42e83e901de)) (q (w 0x170c2e3806308c6 0x224c1458299101e 0x1dfc437876d0bbe 0xec4199834509d2) (w 0x235a031c42b055a 0x162405f80630ac2 0x1d5407680690186 0x1d9c387876300ca)))) (q (q (q (w 0x1d341d880030eba 0x6c435e833300ba 0x4da001c6d7007e 0x43c0e685670a9a) (w 0xfc00186bd0362 0x5ec3a640638dae 0x1684081406580ba 0x43c03f83b1016a)) (q (w 0x1d340d8803f0286 0x194076833300ba 0x4ca032c6bd01d6 0xfc08780650762) (w 0xccc02e874d0362 0x1b5c00180630d7a 0x18e1c3852c8007 0x1c8a032c31f041d))) (q (q (w 0x1e2c1998065116a 0xc3aa875d097a 0x1743a687670762 0xc02e874d00c6) (w 0x19c027866a80c7 0xd141a9855d0ad6 0x12f4001878b0666 0x23dc22d83ef084a)) (q (w 0x1d343ae876700c6 0x1cc435404f80ba 0x1743a680030b42 0x22bc46440638666) (w 0x1af4087800300c6 0x1743a683b1009e 0x13e015859a8007 0x18e00186ef0382))))) (q (q (q (q (w 0x84032c06d0b35 0x7c433587010ca2 0x13041998063031e 0xec400186ef0ece) (w 0x22aa010c05d0e9a 0x61c3358471019a 0x4940f5822b047a 0x1d9c391817b0eba)) (q (w 0xc941d880030dde 0xe017805d0e9a 0xc03287490ca1 0x8431c88d9064a) (w 0xe02e874d0d7a 0x1d9c001876301ad 0x8614f85548007 0xd2419a833705d9))) (q (q (w 0xcc4162405d869e 0xe1c1b383a9019e 0x194401188bf0c72 0x12fc03980bd0056) (w 0x1d043b380090e9a 0x8e03b87330006 0x17043b9877f01b1 0x18f2031c1150b86)) (q (w 0x125427540658966 0x1f34382854480cf 0x25604c86d480d3 0x3a04cc309088d) (w 0x874498400f8056 0xe341cc889a817b 0x30e10e8094817f 0x1c1206ac3870e65)))) (q (q (q (w 0x1a06bc76f0c42 0x1c400340d985be 0x386037800681b7 0x38e3a080030e65) (w 0x152077c491024d 0x4b40c240558782 0x8c40bf84690222 0x44601780068207)) (q (w 0x1bc088411789da 0x4b60e08006824f 0xbc01a865b000d 0x4b609681ee8267) (w 0x50e062830d0181 0x1bba0afc0090e99 0x15720bfc4110556 0x400140ef81de))) (q (q (w 0x1b8449d86ee8007 0x1c412c41858006 0x61e005833d05be 0x1bba0c9c1850dbe) (w 0x1dc40c986e1011a 0x61436f887b02fe 0x6140ca8008830b 0x65643d808c8327)) (q (w 0x12f444e82b305c1 0x1c09287fc832f 0x3660c2819701b2 0x65e000808d035d) (w 0x9c401c84850081 0x49401b403981da 0x7040f58041809e 0x63e335818f047a))))))))) (q (q (q (q (q (q (q (q (w 0x1060f580710081 0x1c402780630c71 0x63c1d980410456 0x65c01480d901c6) (w 0x3b43b8817f030a 0x13e35b87408083 0x2c40214063897a 0x36402080628087)) (q (w 0x18e01580068083 0x10439b81970ea9 0x3640c2817f0ee2 0x21ec32980e28083) (w 0xbfa020c0d90082 0x10435e86af032a 0x10606c817f0ee2 0x2540dd820101c1))) (q (q (w 0x1cd2020c1850082 0x3663a680011276 0x61c39a808d02bd 0x5fc06c872710f6) (w 0x10602081930ee2 0xd6a06cc3ab04d9 0x11e20bfc0870522 0x1cca0c2c24b033a)) (q (w 0x10b425e880b0556 0xd1415580e2830f 0x230c39a4187830e 0x63420b8104831f) (w 0x12f41238013088a 0x124c13087710626 0x61c21680fb0922 0x4e07d84ab02be)))) (q (q (q (w 0x57a03bc0770129 0x163207dc4bd0d6e 0x302058c2950162 0x1bc10d8007003e) (w 0xcf416f80da820b 0x1d5401c872281b7 0x61c06d8732830f 0x1af40118095007e)) (q (w 0x75c49d80ef0ee2 0x402077c0130082 0x21ec04a8723007e 0x1af401186510eaa) (w 0x1adc3b880e30e82 0x3ec0098041097a 0x1d4071401381de 0x3bc25e80130d6e))) (q (q (w 0x106086805c8027 0x36008800d000d 0x32008c4630c55 0x32077c391073e) (w 0x1b400340fb8656 0x1c4c00087148203 0x242c004816700a6 0x1ce039809480a7)) (q (w 0x1af20c3c24906a1 0x11c17f416782ce 0x7520b3c1670d7a 0x1aaa07ec0fd0432) (w 0x59c358817b1176 0x1abc17f80130d6a 0x59e35d86bd047e 0xfd20c9c29d0fb5))))) (q (q (q (q (w 0x25208ec44d023a 0x1bc04a419583e6 0x3fe0e280fe80df 0x1aa20cbc2250129) (w 0x5f404a419b838a 0x37e06f809482fb 0x5aa0ddc3130129 0x9dc04a416b838a)) (q (w 0x8e0118094838b 0x252093c1270129 0x2f404a400f801e 0x3860708094817b) (w 0x252082c1050129 0x4c395409581fa 0x4fc32f40fd8e62 0x14cc42441d38e4a))) (q (q (w 0xf8c1f383a90622 0x2e43a041d588ba 0x9d412d41db8e6a 0x806218818e83e7) (w 0x1a1c32381f30e81 0x197c000866083e7 0x3ee19380fa841f 0x170205ac3b10169)) (q (w 0x1cc327421985ea 0x11c381874a8437 0x131c0ca822b0ece 0x1bb4001873f0436) (w 0xcb4022805e832b 0x15c0a985bf006e 0xd0c34e827d125e 0x70441c814b028e)))) (q (q (q (w 0x193a022c4c70fbe 0x7bc11587f910c6 0x1143a583b7098e 0xab43ef81c1016e) (w 0x1eac0ac404583d2 0x11439f40578fba 0x1d02022c0030dda 0x219c357405f81be)) (q (w 0xfcc07980dc828f 0x2344089834d039e 0x14d43fb87b90aca 0x2fc178803b0a62) (w 0x238c0ba88a506fa 0x50431882550412 0x125c33082710062 0x1adc4b3872503e6))) (q (q (w 0x11743a0821104ea 0x17c0d8814700a6 0x1ce437c86870e76 0x1b8428087370026) (w 0x1cfc1e9818f03b6 0x22c11082f28077 0x77c09c405f8f22 0x15cc3ee854d0396)) (q (w 0x198411981790ade 0x6c42ce803700be 0x84406f825b0336 0x1334087849d0e82) (w 0x76c28086e1121e 0xf4c00987390d0e 0x1abc39f803b095a 0x14642f5405f925a)))))) (q (q (q (q (q (w 0x17a05fc57302e2 0x1cfc1e9803b0402 0x17e2ec83f68077 0x138a027c04f0e7d) (w 0x191c22480cb0c16 0x21742e4880708e6 0x200430c861b033a 0x1ce422e831f1092)) (q (w 0x1c5424b848d0026 0xec39a87870f4a 0x13f44b286610466 0x13c26086e10d0e) (w 0x552027c7410e7e 0x9540cb8189012e 0x13f405e80c3001e 0x1d0439f804f0d0e))) (q (q (w 0x43c05f8178801f 0x3040e3809a817b 0xb040c58071107e 0x67410488e3042a) (w 0x8cc129824f0cc2 0xfc22e80bd0456 0x13f417c84d10dc2 0x1ce434387250e82)) (q (w 0x1cfc02786af0026 0x17d204dc00f013e 0x674104885700ae 0x1d0427e8253049e) (w 0x2fe009873908ba 0x2fc38a8809121d 0x1cdc01d8735070e 0x1abc007803f0cea)))) (q (q (q (w 0x4c39c809b009e 0x251438a409b8e7e 0x202412a890f033a 0x1f7442e81cb0412) (w 0x8ac0bc856f0ae6 0xfc33a87370136 0x3c01d87350362 0x4c39c804f0d5e)) (q (w 0xbe439f409b8e7e 0x26c37080bf8e82 0x191c40387408137 0x17dc42b409b8136) (w 0x1cdc48787150187 0xec39a845d10ce 0x4c39c86af021e 0x674027803f0e7e))) (q (q (w 0x3c39f88090136 0x442007c0bf0dc2 0x1dfc3de404f80e2 0x140c128409b89d2) (w 0x13a41d887bc817f 0x224c3f440dd8efe 0x9ac15d41118a1e 0x13fc0ea80fc8227)) (q (w 0x6000803a8273 0x83c22482330271 0x3ec26d81e709c6 0x13c00084ff07ce) (w 0x59c02983388077 0xea41198127014a 0xc9c47783e5041e 0x13c07e803b0366))))) (q (q (q (q (w 0x1f2c00082ad09fe 0x72201dc0470002 0x156c103405389fe 0x18640ba811d0406) (w 0x146447187730be6 0xfac0db85e10fee 0x75c02883f10d3e 0x14622e82f10592)) (q (w 0x8ac11980890cbd 0x21940b3892d017a 0x125c22e80510e52 0x1a0c07e872d0d6e) (w 0x3c13a83390e26 0xec27f80470002 0x9d40f1405180a6 0x6cc023800b09fe))) (q (q (w 0x14e02880470002 0x114c197831903a9 0xf9c24b800b114a 0x6cc35b81a70892) (w 0x9d427f80470002 0x14401d80fd0672 0x14c10a80470002 0x3403881b480a7)) (q (w 0x14c1f385e9065e 0x2c02380010366 0x3601d84ff00a2 0x24b40e2807703a5) (w 0x11c000804902fa 0x2e43764001801a 0xc4019808c801b 0x9c402f85a68077)))) (q (q (q (w 0x60441840498fce 0x146118856d0efe 0x57a029c0d50ca1 0xb40b3405f9276) (w 0x3c02f874a8113 0x17c023802280bf 0xac0704023801e 0x296016800680bf)) (q (w 0x8cc38140b980de 0x1dc398821b032a 0x12c2c440d58cd2 0x1194292829b00b2) (w 0x206c2e6846308ba 0x68c06783dd10ee 0x193c1c3802b0c6e 0x1c8418f80b70036))) (q (q (w 0x3540398023024e 0x59c011806f0fbe 0x6e03b87310172 0x1cca025c2710161) (w 0x14e029861f058a 0x304059809700d5 0x2540298793020a 0x129c19883410752)) (q (w 0x1c00f82fb117e 0x4c4093806f086a 0x24ec25f807700e6 0x17c00987c50376) (w 0x8c00780b90036 0x1dc19c87668037 0x2200fc01b06a6 0x60a004c01f01be))))))) (q (q (q (q (q (q (w 0x1dc393812702f6 0x6c001801b0012 0x6e001801a8013 0x1dc00d800901f9) (w 0x6e0bd86e68013 0x4c0f4866d000d 0x4c3368062803f 0x4c33680a48047)) (q (w 0xab445f803680a7 0x11ec17a85f2806f 0x59c01b88d90752 0x7c02980230dde) (w 0x11740af82ad063e 0x3c49d80130eba 0x219c0b3401f8006 0x4cc01a87550dde))) (q (q (w 0xc007872300b6 0x2400f80130eba 0x7e001800f1276 0xbea011c0a502cd) (w 0x7c3998523067a 0xde00984bf1276 0x3c0bd804f0e45 0x38c0af80130eba)) (q (w 0x6e407b4053806e 0x151c0a6871d056e 0xa405a83b102f6 0x117405e810f0362) (w 0x17cc0de40598012 0x67410a87f70c46 0xa3c129824f12a6 0x2f411580590e2e)))) (q (q (q (w 0x3c009813108ba 0x13f40b38009007e 0x16601b821100a6 0x22ac134894706a1) (w 0x1e4c1758635019e 0x574110821502d6 0xec418f813f0cce 0x1643a2871b0c9a)) (q (w 0x4c4004803f011a 0xdc00782750026 0x1d424c84970422 0x14c27e86b70936) (w 0x1662fd84e2807f 0x164077802d05a1 0x9d4009813110ca 0x126c24b84fd006e))) (q (q (w 0x1b8a016c0530d6e 0xb401f86dd0036 0x84401b800f0026 0x13c02984fd0542) (w 0x23c17a85608027 0x1adc3948167092e 0x5ec389890f006a 0x3c13a80090762)) (q (w 0x1c9c07e84fd006e 0x14c0d786df0002 0x3a009c01f0026 0x3e1d483b104ae) (w 0x1fe200dc1e90501 0x22a00fc013005e 0x8dc0df402d8386 0xfe0058642806f))))) (q (q (q (q (w 0x322029c1f70179 0x97406b405981d6 0x17e0d4816680b7 0x59a031c1a502cd) (w 0x10a40b3406b835a 0xc6018816680df 0x59a01ac03502cd 0x46c0b340738232)) (q (w 0x22e090816680ef 0x59a046c11f02cd 0x4ac094408f81f2 0x25e09580fe812b) (w 0x29620283ff02de 0x101c177816d012d 0x2c603a864e812f 0x7c411584a50159))) (q (q (w 0x13a4262808d03d6 0x1c401140ad8efe 0x2d60f481008167 0x109c1f78601000d) (w 0x5405740b98986 0xea4083855e817b 0x1fdc3bf87650216 0x26406340c988ba)) (q (w 0x2e206bc36301ab 0x23c20040b989da 0x1832047c4b308aa 0x56c0b140df85da) (w 0x37e1bf80de81c3 0x162a180050a19 0x252071c5a5025d 0x28a012c0250322)))) (q (q (q (w 0x1cc4714095811a 0x2c11e81eb0496 0x128c24a88ce80e7 0x67c42b40a38496) (w 0x7ec0e640f788ca 0xed400840f98396 0x76315801d0023 0x19a071c5e701c5)) (q (w 0xf2c14440678946 0x9f424b805481f7 0x8ac02940558682 0x80c07140fd88ba) (w 0x1fdc3bf885d0206 0x11742b085670ada 0x3fe49382ca81c7 0x257a000c0010019))) (q (q (w 0x3600588c500be 0x37a059c0b30e61 0x442c7807b0102 0x45406685c50eea) (w 0x1ee11983b7063e 0x1fe2040c0310c6d 0xe1c32780898112 0x352066c74b0166)) (q (w 0x1d6c07d88b901fa 0xa0c02781e90dda 0x5e1db801681bf 0x99c3a980df0cd2) (w 0x7a437680ab0362 0x36c13480070eb6 0x1f2c19e835100e2 0x37e3b3837d0e62)))))) (q (q (q (q (q (w 0x1c8418f80e301f1 0xe141bf875f0052 0x14c11881b107e2 0xa606f838708ba) (w 0x18405282bd012d 0x9fc22984eb093e 0x2ac01481930b7e 0x88c1be80b50dda)) (q (w 0x193c3b386c30966 0x1d2c06680df070e 0x1fe425082de8053 0x190c388845309d6) (w 0x88c1be80290eb6 0x33406f83870c9e 0x2c3b384b30e96 0x1ec01586368053))) (q (q (w 0x2d4376875f0ff2 0x2e439083870c9e 0x1bb405580170eb6 0x193c0148669016a) (w 0x1d2c06680df070e 0x2d405580388053 0x1d2c3a983870c9e 0xac00f87208057)) (q (w 0x37c1c3864f0052 0x1d9a00fc74b019a 0x4c00f8029808e 0x1dfc07c876e803f) (w 0x17342e080510a36 0x6c437e83d50902 0x129c01282b08057 0x19c2012c0990596)))) (q (q (q (w 0x16fa023c0c701fe 0x552028c78300aa 0x2c3c940558016 0x1ee005821280c3) (w 0x23fa04bc00b11c5 0x2c0f140998016 0x2e60058320814b 0x85a066c00b058d)) (q (w 0x2c15140df8016 0x16c0a780f48017 0x6c40e780af02c2 0x16c1da8068815f) (w 0xcd4057820d0416 0x1eac3bf83490902 0x170c2e0851b0a6e 0xf74139826b0b9a))) (q (q (w 0x202034c31f0fe2 0x7c3768069019e 0x1d2c327870b0ebe 0xda034c3f10e42) (w 0x19a4039805f00c6 0xde0eb84c7008a 0x1a2039c06304a5 0xde39080b3006e)) (q (w 0x9c400f85130fcd 0x2cc01b87210ea6 0x43c06140378e96 0x3bc0c3406988ba) (w 0x20619e892f03fe 0xd8c07780fb06a1 0x352057c33d0fb6 0x14c11580af06be))))) (q (q (q (q (w 0x204261875b08ba 0x1a057c7310f96 0x24bc1b283cf04be 0x2ce261833d05be) (w 0x2bc33480170eb6 0xa02057c7310e96 0x131c0f480810166 0x1cc43e580af0dda)) (q (w 0x219c06d875a8103 0x36c14040af8ea6 0x20405786ed03d2 0x8641ea40818e62) (w 0x4342778830815f 0xeb416b805d0bda 0xb642b785f50fe6 0xb8c02b856907aa))) (q (q (w 0x15e0fb831f050e 0x1f34135882b069d 0x3da02ec20b041a 0x172059c23903ca) (w 0x16a02ec3ad076a 0x9ac2e083350efe 0x1740a483d50dfa 0x2cc18f8057041a)) (q (w 0x1c84385875f003e 0xba4388405787e2 0x6ac125804702ca 0x2e4091822100ca) (w 0x128c11e81fd0966 0x94063404780f2 0xea416d83d4804b 0x11c3ad802500b7)))) (q (q (q (w 0x8f41bc81eb020e 0x15c37680450cd2 0x11e390831f003e 0x2e433482210199) (w 0x2ac3ad8637076e 0xe4024804b0086 0x204023875301da 0x1c843a5831f003e)) (q (w 0xde3b3864f006e 0x222c4a94043806a 0x3242e486ed07b2 0x11ec2f985fd0fee) (w 0xcc31b80cf0346 0xce327845d003e 0xcc023c3250139 0x1d2c01b80430eb6))) (q (q (w 0xfa019c037022e 0xa401940378752 0x1a201fc0890067 0x88c04c40438346) (w 0x12403d80be8093 0x10c31b86db009a 0xea406380c50126 0x2ac02980af0456)) (q (w 0x117418f801f0dda 0x16a021c74b0066 0x8f40f58025020e 0x1c8418f801f0086) (w 0x963a5875b007e 0x114376801b0e61 0xfc0128669002e 0x5e390874b0eb6)))))))) (q (q (q (q (q (q (w 0x2e441806d0015 0xbd42e0804707a9 0x1bb401f801f0016 0x5c3a58033016a) (w 0xf1406b400b8eb6 0x14c11582330cd2 0x2c05a86ed08ba 0x5e3ad803f0066)) (q (w 0x6e1e282b500a1 0x1bb422e823300a5 0x19a43ad803f016a 0xcc00580170036) (w 0x1eac02088308017 0xf742e685c30aee 0x460fb831f0022 0x34429e81130a51))) (q (q (w 0x185405d82d90c5a 0x15242c685c30bea 0x7dc0154017863e 0xc7c3af8045076e) (w 0x9603a80328037 0x1eac01580e90691 0x130c04f875f003e 0x1bb4055831f0016)) (q (w 0x5a015c033016a 0xac01c8753007a 0x1d7c385801f0022 0x1bb405b80ab013e) (w 0x3e2008c033016a 0x2ac04f875f0fba 0x2d437680b30362 0xf52008c0110066)))) (q (q (q (w 0x7c00885c3006e 0x463b3831f0016 0x1cc4008801b0cd1 0x1c8404f801f004a) (w 0xa401f80330e96 0x4408b800a8023 0x25c03080728017 0x2a008c0a50442)) (q (w 0x1ddc0e5400b8026 0x17342e0851b09d2 0x2c39f83b107b6 0x1a00bc721063e) (w 0x1dc0458055005a 0x1bc1f7841d0a96 0x1d4c07980d28037 0x1cfc3af80e50036))) (q (q (w 0x5cc3a9401b8016 0x19a400d81ce803f 0x1ddc22d86ed0f62 0x13a43bf809b015a) (w 0x170c2e0851b0ee6 0x21d41ed828b0b9a 0xc7c0bd83b10eb6 0x1d9c390800b0e7e)) (q (w 0x494115812c804b 0x13a426281ed1006 0x1d6c2e080298efe 0x2ac007820507b6) (w 0x1d9c19c8017004a 0x1c8418f800b0e7e 0x9604a86ec802f 0x19a4015c0cb0161))))) (q (q (q (q (w 0x1c40458006805b 0x612003c06f083a 0x443f6844909be 0x17042f982cf06fa) (w 0x1c22d80dd0ac2 0x1bc1f7808f00c2 0xc7c00187cb0672 0x1cfc0bd875b0ece)) (q (w 0x3cc01040118016 0x24ac0b9402181e2 0x11942428021039e 0x26c13d83571126) (w 0x860d884e90efe 0x1424050836d0121 0x1fa4297850f0676 0x20844004033828a))) (q (q (w 0x224c01984650462 0x34c2d788350c36 0x73c16780f101e6 0x842b085c10ba6) (w 0x1d7c38580110ea6 0x6c405b83b1063e 0x1cfc148828d0516 0x9a008c7210016)) (q (w 0xae2010c3cd0612 0x441ad85b30b22 0x1cfc1d88721063e 0x1d6c012800b002e) (w 0x1c84005873f02f6 0x2c3b38339005a 0x224c0844011802e 0x13a43bf8305052e)))) (q (q (q (w 0x6c407380eb1266 0xb7438240258762 0xb3c09d860d0342 0x16442e481e104f6) (w 0x15a42b684e90a9a 0x940e885610ace 0x742013c1b1051a 0xd6c2db851b004a)) (q (w 0x1c840fb83b1004e 0x1c2c3af800b0e7e 0x33c32740118022 0x92c0b486db01be) (w 0x7bc0a582210946 0x1d6c26280b90246 0x1bb411e81eb02f6 0x1d9c19c873f0022))) (q (q (w 0xb400b87210016 0x2c3b38339002e 0x2c3b38339009e 0x2c02783388023) (w 0x1c43ef40178ece 0x18c04b4025805e 0xc02013c24f04a6 0x11ac06380c106ee)) (q (w 0xfbc04b84df0332 0xc3c18580c6805b 0x9c016824b031a 0x23c0308021000e) (w 0x8619c83ef00de 0x209400288930551 0x15dc28d80190efe 0x15d42e685c30b82)))))) (q (q (q (q (w 0x18b4126400582f6 0x643bf82f70b1e 0x170c2e085c503b2 0xc431b8575000a) (w 0x1c2c125809702ea 0xc7c3b383b10ebe 0x1cfc043807f0e42 0x11343f440058016)) (q (w 0x2174232850f08fa 0x170c2e382270032 0x1542ba80cf03f2 0x1ac031805f0c6e) (w 0xc7c3af870b033a 0x119408840278e42 0x170431580190efe 0x18dc2ba80cf0b86))) (q (q (w 0x8ac03081570062 0x1c2c3278027000a 0x1fc18f83b10ebe 0x19a40108753010e) (w 0x1cfc0bd875b010a 0x1c8400583d30ece 0x2c3b3833900ea 0x7c40e08022800b)) (q (w 0x14376808d098a 0x1cfc390817b0eb6 0x1601a80110016 0x159c3bf854d03e9) (w 0xc5407581d10ac2 0x7dc1c4838110b2 0x1d419c40238762 0xbe0058767005b)))) (q (w 0x3ac0d08915129d 0x14ac26c83150fd2 0xe0409e802310b2 0x1c2c017864f0712) (w 0x2c39f80110ebe 0x1c8400280b303ee 0x47 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980574433),(1,712789),(2,1116946037928796200),(3,8781690636508046344232),(4,52),(5,1761333),(6,1153026520249507880),(7,117110270074975),(8,1116946037928796182),(9,249),(11,16644644917),(12,126034243265919892595023877),(13,266422068858458152028026645444190259622001324675342358),(14,144295842370696156745078775175650589638688),(15,59155676414540741875963767196005810212),(16,5132063717807273866329576053137448),(17,74960779950636787825041461),(18,16644743369),(19,337593342275702171706690869856401486921734),(20,15238051037009635106838),(21,1117009812086071327),(22,139104865665181),(24,1187880),(29,1139536064345677911),(44,51509734987502575441508606129801043986),(50,9335178527112722612397),(51,1139540462862303411),(77,1860047125552488470),(81,9335043397681277198509),(84,29319845686869884366176268),(86,15238051037009635106856),(88,16644743196),(89,3578997143312577978409),(92,15503646892),(94,85837127704329595746754565),(108,1540284404982276118),(110,1860047125753815062),(112,202315508719661),(123,1657377994085621801),(154,210023566729310),(161,113812205461658),(168,15054263590886797008958),(187,3910984495092619116572),(189,56631359103049),(191,12617996332615961337863),(279,210013029621791),(285,1139547059999383758),(288,14905446626656480772125),(322,119998505593084561550729220),(331,1540282755446136851),(359,1585320401323089993),(379,227054990254153),(385,1477236209624883205),(394,14647106643980540108804),(412,139104865665236),(628,3383639),(647,1823994134176776196),(653,3547445),(654,1860038328989499414),(661,14942340130748496445506),(667,3547421),(680,3547433),(682,1783483730447679532),(685,1842030525603495980),(699,3547447),(711,3449161),(740,3514721),(747,1783486482448072748),(953,3416421),(954,13023824688492535275542),(959,3383679),(962,981885336094474395),(984,1720563079982800927),(992,12986944728737324982289),(1001,2150128559605231334346751075393563),(1012,1819512527466643500),(1036,3579091739247530025028),(1038,262463237744553761983627837444),(1042,11363464596172743024676),(1066,180326417113158),(1070,3481969),(1097,210013029621815),(1141,1585320401457348681),(1149,210013029638203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1dfc44980591049 0x17342e085770a36 0xec4059802311d6 0x140fb87210ebe) (w 0x2c39f801100fe 0x19a401583da8047 0x7bc30d823d0b92 0x11540328067026a)) (q (w 0x7ba015c221001e 0x884262823d0146 0xec31b402f8172 0xce4390873f0f82) (w 0x2072019c6690016 0x2174117830301ee 0x17142e3877f0b1e 0x1f404180330b82))) (q (q (w 0xac3a9802f0cd2 0x3c18f875f0e16 0x2e40ab84c50672 0x2c39f817b0eb6) (w 0x1e140a1402b8e42 0x2062017c23d03de 0x8bc3f4850f017a 0x19a403e80830196)) (q (w 0x1dfc42e80f7005e 0x17342e085c70a6e 0xe441d088eb0c9e 0x55c015837d0476) (w 0x5ec3ad84c50172 0xc7c39f875f0e16 0x2c19c800f0e42 0x443b380230dda)))) (q (q (q (w 0x732002c017000a 0x13a4116829700b2 0x17043ba85770a36 0x3e0d883b10b9a) (w 0xf6c29582f70b81 0x29c12083890702 0x542008c31f0762 0x4dc42a826f03ba)) (q (w 0x1fa402c850f1032 0x217444980e10ab6 0x15dc2a8877f0b1e 0x17342e085c50b8e) (w 0x2cc18f83b1059e 0x7200bc08700fe 0x29c1c483810462 0xec4105820d0022))) (q (q (w 0x1d7c38580b1063e 0x1cfc0018731000a 0x7a00ec7210016 0x1214145801b000e) (w 0xd5c1ad823108b6 0x1c2c28e80dd01b2 0x5ec3ad80030e62 0xec4449872105ee)) (q (w 0x1cfc3bf87b10cd2 0x175a003c4e90016 0x8ac00c84f7062a 0x9c018824b0c6e) (w 0x8243af870b0c9e 0xec4449817f052e 0x1c01080e10ea6 0x1ec433485c30ee6))))) (q (q (q (q (w 0x1d6c2e084e90efe 0x1418f83d302f6 0x7416785c710ba 0x1d4005873f0e42) (w 0x2c39f80030e62 0x3412740038ece 0x29c327802d0a06 0x2b42e082cf07b6)) (q (w 0x82418f817b0eb6 0x1cfc1d883d30e42 0x2c00280030dda 0xb3c00b800e8007) (w 0x143af870b003a 0x2cc0fb800b0e7e 0x1702003c7210006 0x441ed84650136))) (q (q (w 0x2c418f83b1014e 0x1d7c385837d0056 0x1c3768003000a 0x1cfc3b383390e42) (w 0x1f4c054400d8016 0xa1440c826f002a 0xe4401786690196 0x27c014802b0476)) (q (w 0x3dc070855502ee 0x1dfc17b885d11f6 0xb3c2e085c709d2 0x1c2c3b38339001a) (w 0xc7c1d880050ebe 0x5ec3ad84c50006 0x1bb4390800b0e7e 0x1d9c19c8025000e)))) (q (w 0x43b340038016 0x2400980030e96 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  intro h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1475 85),Z2589,Z3835⟩,⟨Z529,Z1752,(R u57 Z2924 57),Z3995⟩,⟨(R Z932 u66 66),(R u101 Z1987 101),(R u96 Z3309 96),Z4087⟩,⟨(R u21 Z1142 21),Z2333,Z3620,(R u21 Z1142 21)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u96 Z1541 96),Z2645,Z3897⟩,⟨Z675,Z1799,(R u121 Z2940 121),(R Z4014 u62 62)⟩,⟨Z972,Z2029,Z3390,(R Z4111 u60 60)⟩,⟨(R u56 Z1195 56),Z2374,Z3707,(R u56 Z1195 56)⟩⟩,⟨⟨(R Z270 u5 5),Z1591,(R u37 (R u21 Z2720 21) 37),Z3945⟩,⟨(R (R Z771 u75 75) u80 80),(R u68 Z1860 68),(R u121 Z3029 121),Z4036⟩,⟨(R u68 Z1034 68),(R u121 Z2102 121),Z3491,(R Z4131 u62 62)⟩,⟨(R u121 Z1277 121),Z2412,Z3758,(R u121 Z1277 121)⟩⟩,⟨⟨Z406,(R u101 (R u65 Z1692 65) 101),(R u56 Z2813 56),Z3971⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),Z3204,Z4055⟩,⟨(R u21 Z1082 21),(R Z2217 u108 108),Z3563,(R Z4157 u60 60)⟩,⟨(R Z1364 u59 59),(R (R Z2483 u80 80) u108 108),Z3786,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z2593,Z3861⟩,⟨(R Z533 u12 12),(R Z1763 u66 66),(R u57 Z2928 57),Z3999⟩,⟨Z941,(R u101 Z1997 101),Z3319,Z4092⟩,⟨(R u85 Z1157 85),Z2344,Z3651,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1551,Z2677,Z3902⟩,⟨(R Z693 u10 10),Z1813,(R u121 Z2945 121),Z4021⟩,⟨Z985,Z2046,Z3405,Z4116⟩,⟨(R u96 Z1219 96),Z2382,Z3713,(R u96 Z1219 96)⟩⟩,⟨⟨Z308,(R u96 Z1641 96),Z2753,Z3952⟩,⟨Z779,(R u101 Z1889 101),(R Z3099 u108 108),Z4040⟩,⟨(R u85 Z1061 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3509,Z4136⟩,⟨(R Z1310 u58 58),Z2421,Z3762,(R Z1310 u58 58)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1712,(R u63 Z2824 63),(R Z3978 u60 60)⟩,⟨Z896,(R u101 Z1936 101),Z3208,Z4059⟩,⟨(R u85 Z1106 85),(R (R Z2221 u75 75) u108 108),Z3569,(R u85 Z1106 85)⟩,⟨Z1378,Z2488,Z3792,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1527 96),(R (R Z2618 u52 52) u59 59),Z3880⟩,⟨(R Z642 u5 5),Z1774,(R u121 Z2932 121),Z4003⟩,⟨Z954,Z2011,Z3327,(R Z4100 u62 62)⟩,⟨(R u85 Z1167 85),Z2361,Z3656,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R u63 Z1571 63),Z2688,Z3908⟩,⟨(R u74 Z703 74),(R (R Z1839 u44 44) u52 52),(R u121 Z2976 121),Z4025⟩,⟨Z1000,Z2064,Z3451,(R Z4121 u60 60)⟩,⟨(R u57 Z1239 57),(R u63 Z2388 63),Z3719,(R u57 Z1239 57)⟩⟩,⟨⟨Z344,(R u96 (R Z1656 u80 80) 96),(R Z2778 u62 62),(R Z3959 u62 62)⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1894 101),(R (R Z3103 u92 92) u108 108),Z4044⟩,⟨(R u85 Z1068 85),(R Z2164 u108 108),Z3515,Z4143⟩,⟨(R (R Z1314 u10 10) u58 58),(R Z2434 u127 127),Z3774,(R (R Z1314 u10 10) u58 58)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z1726,(R u56 Z2875 56),Z3983⟩,⟨Z901,Z1958,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4079⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3575,(R u85 Z1111 85)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2541,Z3823,(R (R Z1391 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R (R Z61 u4 4) u10 10),(R u96 Z1537 96),Z2641,Z3884⟩,⟨(R Z666 u69 69),Z1788,(R u121 Z2936 121),Z4008⟩,⟨Z967,(R u56 Z2023 56),Z3337,Z4106⟩,⟨(R u85 Z1171 85),Z2369,Z3665,(R u85 Z1171 85)⟩⟩,⟨⟨Z258,(R u96 Z1582 96),(R Z2699 u120 120),(R Z3916 u62 62)⟩,⟨Z725,(R (R (R Z1843 u4 4) u44 44) u52 52),(R u121 Z2980 121),Z4029⟩,⟨(R (R Z1014 u4 4) u52 52),(R u57 Z2076 57),Z3463,Z4126⟩,⟨(R u57 Z1251 57),(R u63 Z2394 63),Z3733,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z378 u4 4),(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),Z3965⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3118 57) 63),Z4051⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3524,Z4149⟩,⟨Z1347,(R Z2459 u64 64),Z3780,Z1347⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z1732,(R (R u56 Z2883 56) u64 64),Z3991⟩,⟨Z922,(R u37 Z1974 37),(R u63 (R Z3237 u59 59) 63),Z4083⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3594,(R u21 Z1131 21)⟩,⟨Z1447,(R (R Z2567 u52 52) u58 58),Z3829,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1481 85),Z2590,Z3840⟩,⟨Z530,Z1755,(R u57 Z2925 57),Z3996⟩,⟨(R Z933 u66 66),(R u101 Z1988 101),(R (R Z3311 u120 120) u127 127),Z4088⟩,⟨(R u21 Z1143 21),Z2336,Z3632,(R u21 Z1143 21)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u96 Z1542 96),Z2646,Z3899⟩,⟨Z679,Z1800,(R u121 Z2941 121),Z4017⟩,⟨Z980,(R u56 Z2030 56),Z3394,(R Z4112 u62 62)⟩,⟨(R u56 Z1201 56),Z2375,Z3708,(R u56 Z1201 56)⟩⟩,⟨⟨Z287,Z1596,(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨(R (R Z772 u75 75) u80 80),(R u68 Z1863 68),(R u121 Z3039 121),Z4037⟩,⟨(R Z1037 u92 92),(R u121 Z2106 121),Z3501,Z4133⟩,⟨(R u121 Z1280 121),Z2413,Z3759,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z429 u10 10),(R u101 (R u65 Z1698 65) 101),(R u63 (R u56 Z2814 56) 63),Z3972⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),Z3205,Z4056⟩,⟨(R u21 Z1085 21),(R (R Z2218 u75 75) u108 108),Z3564,(R Z4158 u62 62)⟩,⟨(R Z1365 u59 59),(R (R Z2484 u80 80) u108 108),Z3787,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1506,Z2594,Z3866⟩,⟨Z619,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩,⟨Z943,(R u101 Z1998 101),Z3321,(R Z4097 u60 60)⟩,⟨(R u85 Z1158 85),Z2356,Z3652,(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),Z1553,Z2681,Z3904⟩,⟨(R Z694 u10 10),Z1814,(R u121 Z2973 121),Z4022⟩,⟨Z989,Z2048,Z3410,Z4117⟩,⟨(R u96 Z1222 96),Z2383,Z3715,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z326 u5 5),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u56 Z2765 56),Z3953⟩,⟨Z781,(R u101 Z1890 101),(R Z3100 u92 92),Z4041⟩,⟨(R u85 Z1062 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3510,(R Z4138 u60 60)⟩,⟨(R (R Z1311 u10 10) u58 58),Z2426,Z3763,(R (R Z1311 u10 10) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),Z1723,Z2851,(R Z3979 u62 62)⟩,⟨Z897,(R u101 Z1937 101),Z3209,Z4060⟩,⟨(R u85 Z1107 85),(R Z2222 u75 75),Z3570,(R u85 Z1107 85)⟩,⟨(R (R Z1388 u75 75) u92 92),(R u57 Z2490 57),Z3810,(R (R Z1388 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u96 Z1529 96),(R (R Z2619 u52 52) u59 59),Z3881⟩,⟨Z647,Z1775,(R u121 Z2933 121),Z4004⟩,⟨Z956,Z2016,Z3328,Z4103⟩,⟨(R u85 Z1168 85),Z2365,Z3658,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),(R u63 Z1572 63),Z2693,Z3909⟩,⟨(R u74 Z704 74),(R (R Z1840 u4 4) u44 44),(R u121 Z2977 121),Z4026⟩,⟨(R Z1011 u52 52),(R u57 Z2067 57),Z3452,(R Z4122 u62 62)⟩,⟨(R u57 Z1242 57),Z2389,Z3721,(R u57 Z1242 57)⟩⟩,⟨⟨Z346,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2796,Z3961⟩,⟨Z830,(R u101 Z1895 101),(R (R Z3104 u92 92) u108 108),Z4045⟩,⟨(R u85 Z1069 85),Z2170,Z3517,(R Z4145 u60 60)⟩,⟨(R u74 Z1331 74),Z2435,Z3775,(R u74 Z1331 74)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z1727,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3984⟩,⟨Z903,(R u37 Z1959 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4080⟩,⟨Z1128,(R u101 Z2311 101),Z3577,Z1128⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z2562 u52 52) u58 58),Z3826,(R (R Z1392 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1538 96),Z2642,Z3885⟩,⟨(R Z669 u69 69),Z1791,(R u121 Z2937 121),(R Z4011 u60 60)⟩,⟨Z969,(R u56 Z2025 56),Z3339,Z4107⟩,⟨Z1180,Z2370,Z3668,Z1180⟩⟩,⟨⟨Z261,(R u96 Z1584 96),(R u37 (R u21 Z2710 21) 37),Z3940⟩,⟨Z735,(R (R (R Z1844 u4 4) u44 44) u52 52),(R u121 Z2981 121),(R Z4031 u60 60)⟩,⟨(R (R Z1015 u4 4) u52 52),(R u57 Z2080 57),Z3467,Z4127⟩,⟨(R u121 Z1265 121),(R u63 Z2399 63),Z3735,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z379 u4 4),(R u37 (R u1 Z1672 1) 37),Z2806,Z3967⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u121 Z3137 121),Z4052⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3525,(R Z4151 u60 60)⟩,⟨Z1349,(R (R Z2460 u44 44) u64 64),Z3782,Z1349⟩⟩,⟨⟨Z524,Z1735,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3992⟩,⟨Z924,Z1983,Z3302,Z4084⟩,⟨(R u21 Z1133 21),Z2325,Z3598,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),Z2579,Z3830,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1487 85),Z2591,Z3841⟩,⟨Z531,(R Z1760 u66 66),(R u57 Z2926 57),Z3997⟩,⟨(R Z934 u66 66),(R u101 Z1995 101),Z3317,Z4089⟩,⟨Z1154,Z2340,Z3635,Z1154⟩⟩,⟨⟨(R u65 Z126 65),Z1544,Z2675,Z3900⟩,⟨Z681,Z1808,(R u121 Z2943 121),Z4018⟩,⟨Z982,(R u56 Z2031 56),Z3399,Z4114⟩,⟨(R u96 Z1213 96),Z2377,Z3710,(R u96 Z1213 96)⟩⟩,⟨⟨Z289,(R Z1605 u127 127),(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨(R (R Z773 u75 75) u80 80),(R Z1865 u108 108),(R u121 Z3040 121),Z4038⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,Z3506,Z4134⟩,⟨Z1288,Z2415,Z3760,Z1288⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u101 (R u65 Z1703 65) 101),(R u63 (R u56 Z2815 56) 63),Z3973⟩,⟨Z883,(R u101 Z1933 101),Z3206,Z4057⟩,⟨(R u85 Z1103 85),(R (R Z2219 u75 75) u108 108),Z3566,(R Z4159 u62 62)⟩,⟨(R Z1366 u59 59),(R (R Z2486 u80 80) u108 108),Z3789,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1517,(R (R Z2615 u52 52) u59 59),Z3868⟩,⟨Z621,Z1770,(R u121 Z2930 121),Z4001⟩,⟨Z944,(R u101 Z1999 101),Z3322,(R Z4098 u60 60)⟩,⟨(R u85 Z1159 85),Z2358,Z3653,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R u63 Z1566 63),Z2682,Z3905⟩,⟨(R Z696 u10 10),Z1818,(R u121 Z2974 121),Z4023⟩,⟨Z990,Z2052,Z3430,Z4118⟩,⟨(R u96 Z1225 96),(R u63 Z2385 63),Z3716,(R u96 Z1225 96)⟩⟩,⟨⟨Z334,(R u96 (R Z1654 u92 92) 96),(R u56 Z2766 56),Z3954⟩,⟨Z786,(R u101 Z1891 101),(R (R Z3101 u92 92) u108 108),Z4042⟩,⟨(R u85 Z1065 85),(R (R Z2142 u10 10) u58 58),Z3512,(R Z4139 u62 62)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z2429 u127 127),Z3764,(R (R Z1312 u10 10) u58 58)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z1724,(R (R Z2856 u120 120) u127 127),Z3981⟩,⟨Z898,(R u101 Z1939 101),Z3210,(R Z4062 u60 60)⟩,⟨(R u85 Z1108 85),(R u37 Z2285 37),Z3572,(R u85 Z1108 85)⟩,⟨(R Z1389 u92 92),Z2511,Z3816,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1530 96),Z2630,Z3882⟩,⟨Z648,Z1782,(R u121 Z2934 121),Z4006⟩,⟨Z959,(R u56 Z2017 56),Z3330,Z4104⟩,⟨(R u85 Z1169 85),Z2366,Z3660,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),(R u63 Z1573 63),(R Z2696 u120 120),Z3911⟩,⟨(R Z721 u80 80),(R (R Z1841 u4 4) u52 52),(R u121 Z2978 121),Z4027⟩,⟨(R (R Z1012 u4 4) u52 52),(R u57 Z2070 57),Z3454,Z4124⟩,⟨(R u57 Z1245 57),(R u63 Z2390 63),Z3722,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z349 u69 69),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2797,Z3963⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z3105,(R Z4047 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3521,(R Z4146 u62 62)⟩,⟨(R Z1336 u92 92),(R (R Z2456 u44 44) u64 64),Z3776,(R Z1336 u92 92)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z1728,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3985⟩,⟨Z906,(R u37 Z1970 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4081⟩,⟨Z1129,(R u101 Z2316 101),Z3578,Z1129⟩,⟨(R Z1393 u75 75),(R (R Z2563 u52 52) u58 58),Z3827,(R Z1393 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1539 96),Z2643,Z3886⟩,⟨(R Z670 u69 69),Z1796,(R u121 Z2938 121),(R Z4012 u60 60)⟩,⟨Z970,(R u56 Z2027 56),Z3341,Z4108⟩,⟨Z1182,Z2371,Z3670,Z1182⟩⟩,⟨⟨Z262,(R u96 Z1585 96),(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨Z747,Z1850,(R u121 Z3027 121),(R Z4032 u62 62)⟩,⟨(R u68 Z1021 68),(R u121 Z2093 121),Z3470,Z4128⟩,⟨(R u121 Z1268 121),(R u63 Z2401 63),Z3737,(R u121 Z1268 121)⟩⟩,⟨⟨(R u68 Z386 68),(R u37 (R u1 Z1677 1) 37),(R u63 (R u56 Z2811 56) 63),Z3969⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u121 Z3138 121),Z4053⟩,⟨(R u21 Z1080 21),(R Z2196 u59 59),Z3539,(R Z4152 u62 62)⟩,⟨Z1358,(R (R Z2461 u44 44) u64 64),Z3783,Z1358⟩⟩,⟨⟨Z525,Z1749,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3993⟩,⟨Z927,(R u101 Z1985 101),(R u96 Z3303 96),Z4085⟩,⟨(R u21 Z1140 21),Z2329,Z3602,(R u21 Z1140 21)⟩,⟨(R u21 Z1456 21),Z2580,Z3831,(R u21 Z1456 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1496,Z2592,Z3854⟩,⟨Z532,(R Z1761 u66 66),(R u57 Z2927 57),Z3998⟩,⟨Z936,(R u101 Z1996 101),Z3318,Z4090⟩,⟨(R u85 Z1156 85),Z2342,Z3645,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1546,Z2676,Z3901⟩,⟨Z687,Z1811,(R u121 Z2944 121),Z4020⟩,⟨Z983,Z2042,Z3403,Z4115⟩,⟨(R u96 Z1216 96),Z2380,Z3712,(R u96 Z1216 96)⟩⟩,⟨⟨Z305,(R u96 Z1636 96),(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z3041 121),Z4039⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3508,Z4135⟩,⟨Z1299,Z2417,Z3761,Z1299⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R u101 (R u65 Z1704 65) 101),(R u63 Z2823 63),Z3974⟩,⟨Z894,(R u101 Z1934 101),Z3207,Z4058⟩,⟨(R u85 Z1104 85),(R (R Z2220 u75 75) u108 108),Z3568,(R (R Z4165 u60 60) u62 62)⟩,⟨(R Z1367 u59 59),(R (R Z2487 u80 80) u108 108),Z3791,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1524 u32 32) u62 62),(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨Z622,Z1773,(R u121 Z2931 121),Z4002⟩,⟨Z945,(R u101 Z2000 101),Z3325,(R Z4099 u62 62)⟩,⟨(R u85 Z1166 85),Z2359,Z3654,(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),(R u63 Z1569 63),Z2687,Z3907⟩,⟨(R Z697 u10 10),Z1819,(R u121 Z2975 121),Z4024⟩,⟨Z994,(R Z2060 u120 120),Z3446,Z4119⟩,⟨(R Z1231 u120 120),Z2387,Z3718,(R Z1231 u120 120)⟩⟩,⟨⟨Z343,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u56 Z2769 56),(R Z3958 u60 60)⟩,⟨Z792,(R u101 Z1892 101),(R (R Z3102 u92 92) u108 108),Z4043⟩,⟨(R u85 Z1066 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3514,Z4141⟩,⟨(R (R Z1313 u10 10) u58 58),(R Z2432 u127 127),Z3769,(R (R Z1313 u10 10) u58 58)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z1725,(R u56 Z2862 56),Z3982⟩,⟨Z899,Z1957,(R u63 Z3231 63),(R Z4063 u62 62)⟩,⟨(R u85 Z1109 85),Z2299,Z3574,(R u85 Z1109 85)⟩,⟨(R (R Z1390 u75 75) u92 92),(R u121 Z2516 121),Z3817,(R (R Z1390 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1536,Z2639,Z3883⟩,⟨Z656,Z1785,(R u121 Z2935 121),Z4007⟩,⟨Z962,(R u56 Z2019 56),Z3333,Z4105⟩,⟨(R u85 Z1170 85),Z2367,Z3663,(R u85 Z1170 85)⟩⟩,⟨⟨(R u68 (R Z190 u66 66) 68),(R u96 Z1580 96),(R Z2698 u120 120),(R Z3915 u60 60)⟩,⟨Z724,(R (R (R Z1842 u4 4) u44 44) u52 52),(R u121 Z2979 121),Z4028⟩,⟨(R (R Z1013 u4 4) u52 52),(R u57 Z2074 57),Z3458,Z4125⟩,⟨(R u57 Z1248 57),(R u63 Z2392 63),Z3724,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z352 u69 69),Z1659,(R Z2802 u120 120),Z3964⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),(R u63 (R u57 Z3117 57) 63),(R Z4048 u62 62)⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3522,Z4148⟩,⟨Z1341,(R (R Z2458 u44 44) u64 64),Z3778,Z1341⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z1729,(R u56 (R Z2882 u52 52) 56),Z3986⟩,⟨Z920,(R u37 Z1971 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4082⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3579,(R u21 Z1130 21)⟩,⟨Z1396,(R (R Z2565 u52 52) u58 58),Z3828,Z1396⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u96 Z1540 96),Z2644,Z3896⟩,⟨Z671,Z1797,(R u121 Z2939 121),(R Z4013 u62 62)⟩,⟨Z971,(R u56 Z2028 56),Z3372,Z4109⟩,⟨(R u56 Z1189 56),Z2372,Z3680,(R u56 Z1189 56)⟩⟩,⟨⟨Z267,(R u96 Z1587 96),(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨Z749,(R u68 Z1854 68),(R u121 Z3028 121),Z4034⟩,⟨(R u68 Z1027 68),(R u121 Z2096 121),Z3488,(R Z4130 u60 60)⟩,⟨(R u121 Z1274 121),Z2409,Z3756,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z403 u80 80),(R u37 (R u1 Z1678 1) 37),(R u56 Z2812 56),Z3970⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),Z3199,Z4054⟩,⟨(R u21 Z1081 21),Z2213,Z3540,(R Z4156 u60 60)⟩,⟨(R Z1363 u59 59),Z2463,Z3784,(R Z1363 u59 59)⟩⟩,⟨⟨Z528,Z1750,(R u57 Z2923 57),Z3994⟩,⟨(R Z930 u66 66),(R u101 Z1986 101),(R u96 Z3306 96),Z4086⟩,⟨(R u21 Z1141 21),Z2330,Z3613,(R u21 Z1141 21)⟩,⟨Z1470,Z2588,Z3833,Z1470⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 13490266249) (lf 11274838056) (lf 13490266249) (lf 13490266249)) (lf 12819226767) (lf 14027448465) (lf 140203773452495)) (node (node (lf 117110136283269) (lf 16913170516) (lf 117110136283269) (lf 117110136283269)) (lf 12685107355) (lf 14967070931) (lf 2056315)) (node (lf 52231030448159) (lf 55531042021381) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 7315529805) (lf 128108608659625)) (node (node (lf 2951623176328392572936) (lf 116560312827956) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879653521) (lf 5839151123) (lf 130857454665904)) (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 16980091061) (lf 123709890978005) (lf 9335178535360133824700)) (node (lf 303139) (lf 1630279) (lf 53332622934048) (lf 3178813))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 8707854109071898083468) (lf 1925227)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 270246767524986900) (lf 121510330785941) (lf 2023635)) (node (node (lf 87421711769747) (lf 17046683755) (lf 87421711769747) (lf 87421711769747)) (lf 12819325087) (lf 9298167940976811344076) (lf 1148553160883421374)) (node (lf 99517413531813) (lf 118210990497927) (lf 55531981545509) (lf 3162439))) (node (node (node (lf 40134925950983) (lf 15771877406) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 13893165199) (lf 15906480301)) (node (node (lf 10182981046450943836164) (lf 117661166649416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30789681332246) (lf 1108007568553951430) (lf 16443547861)) (node (lf 51131384569883) (lf 565315) (lf 69825364418639) (lf 3211535)) (node (lf 6912548903) (lf 110514274869385) (lf 9003074085041038983332) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 3837174991453258285064) (lf 1679555) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 117659019165736) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 15101206733) (lf 16040960177)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 16846119067) (lf 13946306040904549089338)) (node (lf 999886538786652302) (lf 117111747322053) (lf 140202699514015) (lf 3227943))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 7315628109) (lf 136904835915977)) (node (node (lf 114908697059465) (lf 126455917625396) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 14698602707) (lf 1007667)) (node (node (lf 10067542152) (lf 136354743648356) (lf 10067542152) (lf 10067542152)) (lf 139100905971885) (lf 121510733455517) (lf 69827243532351)) (node (lf 1351717) (lf 56630687899719) (lf 123710025212113) (lf 3326269))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 7449747535) (lf 1007723)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1098999269653364884) (lf 2056371)) (node (node (lf 120407060603027) (lf 17047715966) (lf 120407060603027) (lf 120407060603027)) (lf 17114325151) (lf 1826911) (lf 3195139)) (node (lf 125906229469349) (lf 127008023044231) (lf 486444291670442020) (lf 3293511))) (node (node (node (lf 9740205152082650513412) (lf 11274616867) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3154436111) (lf 8781650092566125265038) (lf 1957999)) (node (node (lf 99516339626131) (lf 13422649416) (lf 99516339626131) (lf 99516339626131)) (lf 8120639541) (lf 1108007568553853078) (lf 16712130791)) (node (lf 2213753419977885646860) (lf 1614019) (lf 105785658228184424664121374) (lf 3227927)) (node (lf 88859811084653856798556166) (lf 114912455598217) (lf 56631493189671) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 1794255) (lf 57731273269289)) (node (node (lf 87420906365063) (lf 11275165736) (lf 87420906365063) (lf 87420906365063)) (lf 11879702697) (lf 14027399313) (lf 15906709713)) (node (node (lf 5838725143) (lf 16913186902) (lf 5838725143) (lf 5838725143)) (lf 1423171020843745308) (lf 53332555816989) (lf 17114816731)) (node (lf 8191210140077751713934) (lf 117111478853765) (lf 9371954918371161129118) (lf 3195179))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 15906513101) (lf 15638241449)) (node (node (lf 936845489248256136) (lf 16912908340) (lf 936845489248256136) (lf 936845489248256136)) (lf 483379) (lf 1744981) (lf 67076786634802)) (node (node (lf 1228936) (lf 15772467302) (lf 1228936) (lf 1228936)) (lf 1564735) (lf 123709890928797) (lf 69827176415294)) (node (lf 55528894308389) (lf 56630687883271) (lf 15101313232) (lf 3309887))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 7449862223) (lf 2056427)) (node (node (lf 29139004465171) (lf 1925315) (lf 29139004465171) (lf 29139004465171)) (lf 1098977826827436180) (lf 1761367) (lf 9224480056518695862450)) (node (lf 837756402579759250) (lf 12819341489) (lf 69825498701911) (lf 3293443)) (node (lf 810742502202318980) (lf 1646665) (lf 130307766132901) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 14227767331) (lf 110512261111943) (lf 110512261111943)) (lf 4058562945784431820814) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 12147990677) (lf 139651399532616) (lf 12147990677) (lf 12147990677)) (lf 4228358203) (lf 8255152219) (lf 16577781975)) (node (lf 846763051944411276) (lf 1613893) (lf 123710025162959) (lf 3244315)) (node (lf 95668787273862) (lf 8560226109437932765320) (lf 468430992672604198) (lf 3309923)))) (node (node (node (node (lf 106662426886276) (lf 9664225296) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 1053962173398220994) (lf 66527500509225)) (node (node (lf 113810124955783) (lf 139649252048936) (lf 113810124955783) (lf 113810124955783)) (lf 11879686313) (lf 5839167571) (lf 130857723298000)) (node (node (lf 14429642899) (lf 15033262176) (lf 14429642899) (lf 14429642899)) (lf 139100906021045) (lf 53332555702301) (lf 1139548161054703836)) (node (lf 53328528777233) (lf 125908377182341) (lf 53332690051105) (lf 3326251))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 128655344124076) (lf 13758931085) (lf 16712016073)) (node (node (lf 3422724115) (lf 14227767363) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 50583239802948) (lf 2007251)) (node (node (lf 32437673631771) (lf 16643981419) (lf 32437673631771) (lf 32437673631771)) (lf 4228243487) (lf 139103053717709) (lf 1148555360443678942)) (node (lf 55528894275589) (lf 118211393167559) (lf 106993846205060452603936802) (lf 3227973))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 16040730831) (lf 15906676941)) (node (node (lf 46731190509573) (lf 2064579) (lf 46731190509573) (lf 46731190509573)) (lf 3422871575) (lf 47834259308566) (lf 16712114357)) (node (lf 981886983952621714) (lf 12752224432) (lf 69825498701855) (lf 3211529)) (node (lf 1368103) (lf 360328107062231048) (lf 9003074085041039229092) (lf 3178833))) (node (node (node (lf 13490004101) (lf 1925155) (lf 13490004101) (lf 13490004101)) (lf 16040468655) (lf 123709085573321) (lf 16040911023)) (node (node (lf 14295670933) (lf 126458065109076) (lf 14295670933) (lf 14295670933)) (lf 8254906427) (lf 4501428942933745877018) (lf 16712122612)) (node (lf 990895282651824268) (lf 46734143692805) (lf 123710025097375) (lf 3211553)) (node (lf 22542605918217) (lf 647245) (lf 9076870068535266394310) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (lf 57727649128485) (lf 876635) (lf 9076870067985174806694)) (node (node (lf 7379454313395251101828) (lf 13087604776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 139652204838996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325083) (lf 16846151899) (lf 8523833435)) (node (lf 3468267126628559306774) (lf 97926090784102505085681668) (lf 140202699579599) (lf 3309861))) (node (node (node (lf 4630618117) (lf 15771762704) (lf 4630618117) (lf 4630618117)) (lf 1044931881915941000) (lf 6241755205) (lf 16712016103)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450153) (lf 14430150867) (lf 129757943038128)) (node (node (lf 118208171532423) (lf 126459138850916) (lf 118208171532423) (lf 118208171532423)) (lf 12684992669) (lf 139103322218715) (lf 1139544861982818492)) (node (lf 319523) (lf 47834058006599) (lf 436900847076114464) (lf 3244349))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 1695823) (lf 893035)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 252230719546621972) (lf 121510330671253) (lf 2023603)) (node (node (lf 102815008792731) (lf 17047576702) (lf 102815008792731) (lf 102815008792731)) (lf 17114325179) (lf 8265136760400524181660) (lf 9408965512754617893054)) (node (lf 95119098552453) (lf 127007083520135) (lf 486445941139456068) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 136350046027806) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 16040845519) (lf 139104127590573)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 34088618868758) (lf 999917328870719638) (lf 16443547829)) (node (lf 33537319477269) (lf 581699) (lf 52232641437727) (lf 3244303)) (node (lf 56627600613383) (lf 128107132035271) (lf 1892455) (lf 3342685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3837174995301750325256) (lf 1794253) (lf 57731273498665)) (node (node (lf 918828891648401540) (lf 123156577386536) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 123709085556881) (lf 16040927441)) (node (node (lf 5838659603) (lf 14362173526) (lf 5838659603) (lf 5838659603)) (lf 33539064504349) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 999903581552459926) (lf 125907840344261) (lf 9371954918371161194702) (lf 3309863))) (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 6241755149) (lf 128108608430249)) (node (node (lf 792713258540826760) (lf 12080472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 434227) (lf 14430134419) (lf 811091)) (node (node (lf 10067542152) (lf 16913301604) (lf 10067542152) (lf 10067542152)) (lf 139100905971869) (lf 139103053766813) (lf 69826438225983)) (node (lf 29140078370853) (lf 47833655336967) (lf 123709958095056) (lf 3211583))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 6375989319) (lf 1941739)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 1098995421161226388) (lf 1859795)) (node (lf 120409073885339) (lf 140200551866527) (lf 53332690034775) (lf 3227907)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 486445941139210276) (lf 3342663))) (node (node (node (lf 9731907719) (lf 12080021539) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 1712209) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 15772221512) (lf 117108525670547) (lf 117108525670547)) (lf 8120639529) (lf 9076798001593970114710) (lf 16712130775)) (node (lf 3394471143134332141580) (lf 1630403) (lf 123710025195735) (lf 3277079)) (node (lf 96218610196615) (lf 128106595131529) (lf 61029808136231) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 1925327) (lf 66527500738633)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 11879702697) (lf 15101206673) (lf 15906709681)) (node (node (lf 5838659591) (lf 139652339056726) (lf 5838659591) (lf 5838659591)) (lf 12685107381) (lf 51133398294557) (lf 17114816699)) (node (lf 18144022470673) (lf 125907571875973) (lf 9371954918370892693662) (lf 3244331))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14027432077) (lf 136904835899593)) (node (node (lf 936845489248239752) (lf 139650057355316) (lf 936845489248239752) (lf 936845489248239752)) (lf 417811) (lf 51132995624981) (lf 2023669)) (node (node (lf 1212552) (lf 136354877866086) (lf 1212552) (lf 1212552)) (lf 4228341791) (lf 139103322218701) (lf 69826371108926)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 15101296848) (lf 3326271))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 6375989263) (lf 1941613)) (node (node (lf 46731190509587) (lf 16643981379) (lf 46731190509587) (lf 46731190509587)) (lf 9002857884217955877012) (lf 52232641372183) (lf 16980582645)) (node (lf 981871590655615122) (lf 12752224432) (lf 53332690001951) (lf 3326211)) (node (lf 1026915284316102788) (lf 44535120453701) (lf 128108474179749) (lf 3260747))) (node (node (node (lf 9731907717) (lf 14362001443) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 14295474325) (lf 117661971955796) (lf 14295474325) (lf 14295474325)) (lf 4094124083) (lf 6376087635) (lf 2039929)) (node (lf 990878240020267148) (lf 46734412161093) (lf 140202833862871) (lf 3277083)) (node (lf 126455515504774) (lf 1044945627757707400) (lf 495453140528185382) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 1679437) (lf 15638257893)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686313) (lf 6107603027) (lf 130857723297968)) (node (node (lf 10671546503) (lf 15772418144) (lf 10671546503) (lf 10671546503)) (lf 139100906021021) (lf 51132995575837) (lf 1139548161054703804)) (node (lf 1297054836638056464) (lf 7822338331541218279556) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 15906611405) (lf 16712016041)) (node (node (lf 1812127763) (lf 14228676692) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 50583239802900) (lf 2007219)) (node (node (lf 10404368998033204142098) (lf 16644923512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341871) (lf 121510330736797) (lf 1148555360443678910)) (node (lf 88253503491431971867082756) (lf 127007486189767) (lf 15504023779) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 125354929586206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 14027448463) (lf 15906676909)) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (lf 4228177943) (lf 51682885550102) (lf 16980549861)) (node (lf 1286173) (lf 1556656) (lf 69825364451415) (lf 3326217)) (node (lf 3154452519) (lf 468414498119122952) (lf 8707908163813707907236) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 16643981347) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 14027448521) (lf 17114718415)) (node (node (lf 99516339626117) (lf 14227955796) (lf 99516339626117) (lf 99516339626117)) (lf 8254873627) (lf 14967087323) (lf 136905708437736)) (node (lf 1302559) (lf 55530236715013) (lf 140202833862815) (lf 3244321)) (node (lf 57727112241189) (lf 630851) (lf 9076870068535266394278) (lf 3211631))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (lf 57728186064937) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 9887797121271134789636) (lf 109962437656616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 14967070875) (lf 8523833403)) (node (lf 3468267126628559306766) (lf 97926681079912863791333380) (lf 122609976598687) (lf 3326245))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 7315497029) (lf 15638257865)) (node (node (lf 2951695242168969052172) (lf 123157382692916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879653521) (lf 14698586323) (lf 1007715)) (node (node (lf 963857191810515078) (lf 15301697636) (lf 963857191810515078) (lf 963857191810515078)) (lf 16980091053) (lf 123709890977949) (lf 2089087)) (node (lf 417827) (lf 56630151028807) (lf 53332622835744) (lf 3277117))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 5436465223) (lf 909419)) (node (node (lf 12013707411) (lf 15301640259) (lf 12013707411) (lf 12013707411)) (lf 270245118056103956) (lf 1098999269653364932) (lf 2056419)) (node (node (lf 120407194837147) (lf 16913465464) (lf 120407194837147) (lf 120407194837147)) (lf 12819226783) (lf 9298167940976811278492) (lf 3162371)) (node (lf 125905692598437) (lf 127008023109831) (lf 486445941139456036) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 16912728094) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 14966972559) (lf 139104127393965)) (node (node (lf 12147925139) (lf 125357748158536) (lf 12147925139) (lf 12147925139)) (lf 34088216215574) (lf 1108007568553951382) (lf 16443416757)) (node (lf 51129505521685) (lf 680003) (lf 69825364418591) (lf 3178773)) (node (lf 6912598055) (lf 128106595147913) (lf 61029942616103) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3309947) (lf 1106053) (lf 1106053)) (lf 3837174995301750308872) (lf 1925325) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 14027432081) (lf 16040927409)) (node (node (lf 2080563207) (lf 15772336214) (lf 2080563207) (lf 2080563207)) (lf 33538661785629) (lf 1810525) (lf 16980599003)) (node (lf 999903581552459918) (lf 112713432342661) (lf 8265145767599913156766) (lf 3326247))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 14027432133) (lf 16712016101)) (node (node (lf 936828446616682632) (lf 15772057652) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959857203) (lf 14698569875) (lf 811059)) (node (node (lf 1228948) (lf 139653278580836) (lf 1228948) (lf 1228948)) (lf 139100905906333) (lf 123709890928845) (lf 69827176546398)) (node (lf 55528357437477) (lf 56629748359175) (lf 15101313244) (lf 3244351))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 7449731143) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098981675319574692) (lf 9003002017000365523092) (lf 1859763)) (node (lf 120407194820755) (lf 140200551768223) (lf 69825498701915) (lf 3252619)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 125909316706469) (lf 3162443))) (node (node (node (lf 11342520455) (lf 1597475) (lf 11342520455) (lf 11342520455)) (lf 4228243471) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119913) (lf 1794139) (lf 17114783975)) (node (lf 121508719730843) (lf 1728707) (lf 140202833862875) (lf 3326231)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 495453140528414790) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 1794243) (lf 66527500738601)) (node (node (lf 113810124972175) (lf 136350717116456) (lf 113810124972175) (lf 113810124972175)) (lf 11879702673) (lf 8265082710607389065360) (lf 15906513073)) (node (node (lf 10256777031044682629126) (lf 125359358771296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107357) (lf 53332555767885) (lf 139104664527069)) (node (lf 53328528793629) (lf 125908377247941) (lf 1843297) (lf 3260715))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 14832738501) (lf 136904835899561)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 46734814781461) (lf 2056437)) (node (node (lf 1269787) (lf 16913317990) (lf 1269787) (lf 1269787)) (lf 8523341883) (lf 123709890863261) (lf 572024230268092478)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 1859683) (lf 3350935))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 14027448519) (lf 1639370194860736556)) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (lf 1098981675319459988) (lf 51682885648454) (lf 16712114405)) (node (lf 981886983952629915) (lf 12752224432) (lf 69825498701903) (lf 3350935)) (node (lf 1026919682362613892) (lf 40136939708425) (lf 130307497435301) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 15301640227) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 12396644407632502292552) (lf 17114718439)) (node (node (lf 12147925125) (lf 123159530176596) (lf 12147925125) (lf 12147925125)) (lf 8254890043) (lf 8255168603) (lf 136905708437736)) (node (lf 990895282651873428) (lf 55530505183301) (lf 123710025162911) (lf 3326235)) (node (lf 1384489) (lf 1044949476249747592) (lf 131407277777095) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 5436448837) (lf 136904835916005)) (node (node (lf 927837191354310790) (lf 13087703092) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686289) (lf 5704933395) (lf 1071986469257216176)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (lf 12685058221) (lf 12839366271999406604316) (lf 1139548161054572732)) (node (lf 1297089471455674396) (lf 8412634141899923931268) (lf 53332622934096) (lf 3211569))) (node (node (node (lf 1105927) (lf 125354795368476) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 14832738445) (lf 15638012073)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 46734747664404) (lf 2056439)) (node (node (lf 10404369013426501156891) (lf 2064491) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8523341855) (lf 139103053717661) (lf 1148555360443547838)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 1053968771944571074) (lf 3293509))) (node (node (node (lf 1122313) (lf 126454441230366) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 14966972615) (lf 16980484301)) (node (node (lf 46732801122309) (lf 17047249022) (lf 46732801122309) (lf 46732801122309)) (lf 34088618967078) (lf 423386199232135190) (lf 16980549845)) (node (lf 18143888236565) (lf 1540272) (lf 52232909938719) (lf 3178765)) (node (lf 56628003282983) (lf 468418346611163144) (lf 9003056068993060733092) (lf 3178845))) (node (node (node (lf 11342585993) (lf 2064419) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 15101206735) (lf 17114718383)) (node (node (lf 117108525670533) (lf 15772319828) (lf 117108525670533) (lf 117108525670533)) (lf 4501284810151336230938) (lf 16846135515) (lf 16712122600)) (node (lf 34636831121431) (lf 55531042086981) (lf 140202699612375) (lf 3178789)) (node (lf 26940786663433) (lf 745549) (lf 8781695141208057757862) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 3837174995301750325284) (lf 1695949) (lf 66527500755045)) (node (node (lf 86321394720901) (lf 116559507521576) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 114912724066449) (lf 16040960209)) (node (node (lf 2080563219) (lf 125358687682646) (lf 2080563219) (lf 2080563219)) (lf 9224227824150620029082) (lf 14698569883) (lf 8255135803)) (node (lf 855771350710796430) (lf 97926681115943859833552900) (lf 140202699579551) (lf 3211559))) (node (node (node (lf 4630683653) (lf 16912613392) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 5167947789) (lf 15638257833)) (node (node (lf 79724190736521) (lf 125356405981236) (lf 79724190736521) (lf 79724190736521)) (lf 1450129) (lf 14295916691) (lf 1007699)) (node (node (lf 10134659209) (lf 15772450916) (lf 10134659209) (lf 10134659209)) (lf 16980091037) (lf 139103053766869) (lf 69827243663455)) (node (lf 811043) (lf 43435608825863) (lf 53332488618016) (lf 3309885))) (node (node (node (lf 4765048839) (lf 16912711708) (lf 4765048839) (lf 4765048839)) (lf 4094009357) (lf 6376005711) (lf 876643)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 270246767524872212) (lf 990909030104334484) (lf 2056403)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 17114325167) (lf 9298154428528259072156) (lf 3187075)) (node (lf 99517145063557) (lf 118211393151111) (lf 468429893160960036) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 139648580960286) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243495) (lf 16040714383) (lf 9298226494919463764140)) (node (node (lf 14295408787) (lf 126457259802696) (lf 14295408787) (lf 14295408787)) (lf 3825639465) (lf 1108003719927611542) (lf 17114800375)) (node (lf 51131384602653) (lf 811075) (lf 69825364353055) (lf 3211543)) (node (lf 6912532487) (lf 128107132035269) (lf 61029808365607) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3342715) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 1695939) (lf 66527500754985)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1369121227842879504) (lf 15101206729) (lf 16040730801)) (node (node (lf 47830836371463) (lf 136353804124246) (lf 47830836371463) (lf 47830836371463)) (lf 1423171021246398492) (lf 53332555817045) (lf 16980598971)) (node (lf 999903581552427150) (lf 125908377215173) (lf 9371954918371161194654) (lf 3162411))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14832771277) (lf 15638241481)) (node (node (lf 936845489248256140) (lf 136351522422836) (lf 936845489248256140) (lf 936845489248256140)) (lf 3557187603) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 10067542152) (lf 15435915366) (lf 10067542152) (lf 10067542152)) (lf 9298010295745849426076) (lf 139103322218709) (lf 69827176546366)) (node (lf 29139809902597) (lf 56630687948871) (lf 123709958095056) (lf 3277119))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 5302181903) (lf 1925347)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 1098981675319574676) (lf 1098999269653250196) (lf 1728691)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 53332690001999) (lf 3260675)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 13490004103) (lf 13422362659) (lf 13490004103) (lf 13490004103)) (lf 7449600047) (lf 44535523123217) (lf 69826438094895)) (node (node (lf 10537312389) (lf 16913072200) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 6376104027) (lf 17114783959)) (node (lf 103914386137229) (lf 1859779) (lf 123710025195679) (lf 3162395)) (node (lf 127004935774343) (lf 936859236700815496) (lf 495453140528414758) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 1925339) (lf 57731139051561)) (node (node (lf 113811198713999) (lf 16912810024) (lf 113811198713999) (lf 113811198713999)) (lf 1450159) (lf 1728595) (lf 15638077617)) (node (node (lf 10671546515) (lf 126458870415456) (lf 10671546515) (lf 10671546515)) (lf 16980091067) (lf 53332555767837) (lf 139104127525053)) (node (lf 53328528793617) (lf 117111747289221) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 15906480325) (lf 128108474212521)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 51132995510293) (lf 2007267)) (node (node (lf 17044376608787) (lf 139653412798566) (lf 17044376608787) (lf 17044376608787)) (lf 69823216705567) (lf 139103322218653) (lf 140203773386943)) (node (lf 55528357404677) (lf 98531217821735768159698950) (lf 6913040483) (lf 3178821))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 14966989007) (lf 16980484325)) (node (node (lf 29139004465157) (lf 2064451) (lf 29139004465157) (lf 29139004465157)) (lf 3825524759) (lf 51682885648406) (lf 16712114389)) (node (lf 981886983818403986) (lf 1556668) (lf 53332689936415) (lf 3178761)) (node (lf 1026919682631049348) (lf 468418346611163204) (lf 9003074085041039229124) (lf 3342667))) (node (node (node (lf 11342520453) (lf 15435874339) (lf 11342520453) (lf 11342520453)) (lf 11879702671) (lf 12396576851988690042896) (lf 16040911055)) (node (node (lf 14295408773) (lf 125358553464916) (lf 14295408773) (lf 14295408773)) (lf 4228341787) (lf 8255135771) (lf 136905708437736)) (node (lf 990895282651873420) (lf 55531042054213) (lf 140202833862863) (lf 3178785)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 128108608413863) (lf 3244397)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 6241787981) (lf 128108608659657)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 1450157) (lf 6107619411) (lf 130857723101360)) (node (node (lf 14429642887) (lf 16913268832) (lf 14429642887) (lf 14429642887)) (lf 12685058205) (lf 12839352759550854397980) (lf 1139548160517701820)) (node (lf 1297089471455674384) (lf 8412670172895966150788) (lf 436900847076114464) (lf 3244337))) (node (node (node (lf 1543577607) (lf 126454307012636) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 15906480269) (lf 9150634525732254580904)) (node (node (lf 3025491222364862709779) (lf 14362894422) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 270246767524986916) (lf 50583239688212) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 2064619) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11732696719070832476190) (lf 139103053652125) (lf 1148555359906676926)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 1876069) (lf 3342661))) (node (node (node (lf 22541129293831) (lf 10604077086) (lf 22541129293831) (lf 22541129293831)) (lf 8707709976289488437388) (lf 16040714439) (lf 16980484269)) (node (node (lf 10182836931262867980292) (lf 116561655005256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34088618967062) (lf 122609976533143) (lf 16980549813)) (node (lf 51129237069837) (lf 1597507) (lf 69825364451359) (lf 3244301)) (node (lf 2751782919) (lf 468418346611146760) (lf 9003074083391570215076) (lf 3244381))) (node (node (node (lf 13490069641) (lf 98967321215016) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 123709085573265) (lf 16040714415)) (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 12819341499) (lf 14832853147) (lf 16712106216)) (node (lf 52229017165847) (lf 46734412128261) (lf 122610245099679) (lf 3195173)) (node (lf 57727649128487) (lf 876621) (lf 9076843046387410583718) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1352384c6490e11 0x153c26a494b8752 0x1aec16a494d875e 0x126426b42cb8596) (w 0x94c12a8170929f 0xd0c1a3823892a3 0x2556353873092a7 0x1c7e39186b50e3d)) (q (w 0x1382391c31f059d 0xf6a4abc6ef0b06 0xb824acc3a90c22 0x136a4adc5f10d5a) (w 0x1adc2f0495d8752 0x76c16e45db8bb6 0x1e4c0de822b0676 0x1d2c3a3874d0efa))) (q (q (w 0x17ea2f0c00b0e8a 0x1ce24afc6c30d9a 0xe724b0c6c10d8e 0x131426486570072) (w 0x129436e870d0e32 0x546061815092c7 0x1cc44b2c6a905bd 0x15e42b7841892cf)) (q (w 0x25ae35784d692d3 0x131e26786b9098d 0x1b7438c86c70991 0x25b615582de899f) (w 0x1c2c38c496f8222 0x126425d49718dba 0x25d637784e492e7 0x25de08b811b0031)))) (q (q (q (w 0x135a4bcc11109b1 0x25ee24c81110aca 0x138e27186c109d1 0xb3a274c5710772) (w 0xe44265497d8d66 0x229a4c0c10112ff 0x23da4c1c8b10cae 0x25124c2c9010cae)) (q (w 0x1c624c3c6d90dbe 0x262e37c89898d7a 0x26361a083450471 0x1c724c7c5b70bd9) (w 0x3e426449918e16 0x1b9c38d89489327 0x13524cac6f90d7a 0x1acc37e49978932))) (q (q (w 0x20243e746fd8dfe 0x262e369898a8dff 0x266619086df1321 0x25d24cdc34d0471) (w 0x228445984a30b0e 0x171a4cec8a3109a 0x195c2eb499f8d56 0x268e31b85d69343)) (q (w 0x17fa4d2c2e90585 0xbec09f49a7877e 0xefc273413f89ee 0x13de36986f885f7) (w 0x1cb24d4c57509c9 0xe2426249ab8d4e 0x26be385871a935b 0x138a4d8c6e51325))))) (q (q (q (q (w 0x18e437e49b38782 0x20bc07c8836936b 0x26e63b38114936f 0x240a4ddc2990471) (w 0xb724dec8fd12a6 0x131a134c26d04d2 0xa8c1ae49bf8712 0x270e24785b29383)) (q (w 0x22c24d2c2ab1349 0x168a4e2c6d90da6 0x195c38f45a38a92 0x1b4c36e88fe938f) (w 0x240407c88b09393 0x273636e88a09397 0x273e45980f91205 0x1f524e6c6df1399))) (q (q (w 0x8ac20287970fd2 0x193433e823893a3 0x275618b832513a7 0x22ba4ebc6eb0df1) (w 0xd524ecc6df0da6 0xf0400c49db8546 0x277e33e869a93bb 0x1b7438e49e18cae)) (q (w 0x2796190871c93c7 0xd241ad49e78dbe 0x8ac3aa879893d3 0x27ae35c84e68f33) (w 0x63a4f6c4a30991 0x254c1aa49ef8692 0x171a4f8c3210382 0x1c3c11c49f38d5a)))) (q (q (q (w 0x1da6402876893eb 0x26dc07880f31141 0x14f436e84c8936f 0xfcc21683f493ef) (w 0x1db63aa876c93f3 0x624fdc24b0471 0x1ae438e48d591aa 0x14fc32e871e93fb)) (q (w 0x14ec07584c693ff 0xdac4ee4a018712 0x280e151822293bb 0x194c38f4a058392) (w 0x282624c84bc940f 0xd141a082510471 0x28362ba84e29417 0x142a507c7030e61))) (q (q (w 0x195c34d4a118e1a 0x285635784bc9427 0x1be23cbc7970455 0x9ec1a74a178dce) (w 0x7bc1104a1985fe 0x10d420c4a1b8c56 0x16c42d9845d09f6 0x12b40a4850a943b)) (q (w 0xa640e082228293 0x2886151835a943f 0x135a4f7c57b13dd 0x3c40994a2392aa) (w 0x21464288018944b 0x289e08e811f0232 0x289c45f897710ad 0x88c12b869a92ef)))))) (q (q (q (q (q (w 0xa8c1104a298c7a 0xc9c1ae4a2b8c7a 0xf141dd88e0945b 0x28c627e86d0945f) (w 0x4aa519c53b137d 0x1740994a3580fe 0x9ec1398352946f 0x28ee067812e9473)) (q (w 0x3bc0994a3d820a 0x29061c785dc947f 0x1fea521c6af0581 0x1bfe33884050dfe) (w 0x1d2a522c70b0e71 0x2c3c98a47900a 0xc6419482389493 0x2c52387d09497))) (q (q (w 0xaac15f4a47880a 0x293e40287d0949b 0x142a528c55109a9 0xb72529c1450a56) (w 0xcb411c4a558556 0x6c42e3431b8636 0x1d4e3aa875294af 0x1d5625c86ab0b85)) (q (w 0x12ea52cc1b1040d 0x171a52dc51701b6 0xd6252ec1b10c2e 0x198420c4a5f8612) (w 0xdac350869b08aa 0x1a84128869894c3 0x2996389823894c7 0xd741ad83231319)))) (q (q (q (w 0x29a61bb84b894cf 0x2a535c6d90ded 0x175a3a5c74d0e96 0x1abc25d474d8daa) (w 0x10c43334a6d8586 0x229a537c69b0d42 0x8e2538c89f06ee 0x29241154a7383da)) (q (w 0x1e4e3c9822a9493 0x101253ac6ad05b9 0xc4c11c47d18fa2 0x16040a2850a94ef) (w 0x94c1674a798e22 0x29f6043817894f7 0x1cc253fc6630bb1 0x145425c46a98d52))) (q (q (w 0x1d1c3a2800a9503 0x27140d8892a8e8b 0x145c25d47478daa 0x1682542c8471507) (w 0x19445324a878a2e 0x2a262a485a094cb 0x2942545c70b0e75 0xaac1704a8d8932)) (q (w 0x2a461cc85dc951f 0x63a3b7c8070edd 0x154444c4a93820a 0xd2c3a14a959112) (w 0x2a6628b8972952f 0x1bf254dc0730159 0x36c54c45f78bee 0x2a7629e84c89533))))) (q (q (q (q (w 0x61a54fc14502e9 0x33c0964aa18282 0x2a9608281309547 0x622553c0db0581) (w 0x33c25d4aa98186 0x2ab60ca85a09557 0x4a2557c4a309c9 0x21c54d4ab180ba)) (q (w 0x2a5e3898a969537 0x4ca13ec27d0135 0x5040c44ab38102 0x2ade08284d8956b) (w 0x63c0c6811702ad 0x29de18e8a76831b 0x1a8255cc11110a9 0x128c2654abb88aa))) (q (q (w 0x2afe35685c4957b 0x10c434d4ac18586 0x92c1ae4ac38d42 0x2b16167803703a6) (w 0x2b1e26c86ab0bd9 0xd6c1ab829514ed 0x1c6c2e882cc9593 0x1bf437c86bd0d86)) (q (w 0x198c4a945d18db2 0x1c2c190871b06ae 0x1b2412582cc9597 0xfba566c2510e36) (w 0x1b5c37c4acf891e 0x1ba431186f695a3 0x2b56341823895a7 0x138256bc6d913ad)))) (q (q (q (w 0x15ac2704ad98ae2 0x92c1654adb8952 0x15944a34add86ba 0xc8449f8a7695bf) (w 0xc54191823895c3 0xad40e982cc862b 0x2b141664ae3845e 0x19ac33689d0958b)) (q (w 0x2b9e35585f095cb 0xb42574c03b03a5 0x2bae07a8133005e 0x2972576c29706b5) (w 0x2bbe2db8a5d86ee 0x2bc629984830b65 0x23aa579c63911dd 0x17445624af58c72))) (q (q (w 0x7d45798af78642 0x227a579c6c30d66 0x2bce1d48af30c72 0x244209cc13905f9) (w 0x7d43168ac50642 0x2be635986c30dd6 0x228a57dc3d30971 0xb9c3758af315f2)) (q (w 0x36c4b94af38dfa 0x22b44b4884c95f3 0x1acc57b4969913a 0xa7c4c64af78d86) (w 0x17c257ec35706ba 0x18b44538aff8b6e 0x24aa580c60515ee 0x1814580862d15fe))))))) (q (q (q (q (q (q (w 0x126453884bc9603 0x11f42d84b0387a2 0x7841738b00960b 0x2bce37e81f515e6) (w 0x1be2580c5750b61 0x15c42d84b07938a 0x14d42d94b0988fa 0x14942d64b0b8912)) (q (w 0xea426c4b0d8ad6 0x2c1a588c499161f 0x28fa579caf305ce 0xb9c4594b1380f2) (w 0x2c5e17388a8962b 0x2c5a58cc111129d 0x24d436986f915ee 0x16ca579c1f515e6))) (q (q (w 0x15944324af788d6 0x1bf258bc9111292 0xb40964b1b8c46 0x1b5437d4b1d8262) (w 0x2bca58fc6e90c3a 0x9cc1ad4af39636 0xc7453b898d1643 0xd7414e898c9647)) (q (w 0x24c1434b2586ae 0x29dc591898d052a 0xb3a143cb25063a 0x1362591c71d0d92) (w 0x50c1834b2795ce 0x2cae1b885c69653 0x2cb6016802f0595 0x239a597c14302e9)))) (q (q (q (w 0xd72598c6190c1e 0x1540f84b33853e 0x1c6a59bc27b166b 0xbac49d4b398cae) (w 0xc1459c8ac49677 0x2b3411c8ac5856a 0x27ea59ec35d04ea 0xad41ae89fb84ea)) (q (w 0x17fa16ac2cf05aa 0xc1459c4b3f809e 0x2d0607c84ca860b 0x25141908b3d06ad) (w 0x2bcc59d81f505d6 0x180c362873a967b 0x1b341664b438dda 0xdc41ef4b458d6e))) (q (q (w 0x2d260678972968f 0xb425a5c6750e71 0x2d025a6c6b70d9a 0x16ca5a7c6e50946) (w 0x1d4c0054b518862 0x2d4e2b584e28ea7 0xa5c1ad82830d3d 0x186c37885fe96ab)) (q (w 0x18c1ef4b578b76 0x2d6e4a98aec96b3 0x261a5aec33106ad 0x244259ecb3d05d6) (w 0x16dc2e34b5f929e 0x2d8e1bb84be96c3 0xb425b2c0910161 0x17ba5b3c6e3039e))))) (q (q (q (q (w 0xf0c1fa4b698b6e 0x29ee53d82d096d7 0x2db6007800d0249 0x1cea5b7c3a915fd) (w 0xe3c0e94b7194ca 0xfd25b9c2d10996 0xd6a5bac48f0c4a 0x14bc2644b77931a)) (q (w 0x2dee2a485ac96f3 0x2df619283170471 0x2dfe1168233065d 0x180a5c0c5bb0bf1) (w 0xc42654b838cd2 0x3dc5c3c133170b 0x22ba5c4c6c10d66 0x2bcc5c5c2e705d6))) (q (q (w 0x14345bd4af3967a 0x2dd61e18b74967b 0x1d0439e867d14c9 0x101452787b8971b) (w 0x2ba416847b9870a 0x133c367865f0cae 0x3e42978993098e 0x2a5c4cd8b8c899f)) (q (w 0x21924c9c6ed0cea 0xc74599499b8222 0x2a5e36285de949f 0xd2c39e4b338e32) (w 0x1c6a1a5ca650472 0xb3c16a86c90c96 0x1d0216ac32106ae 0x217239fc73f0d7a)))) (q (q (q (w 0x27d438e47418222 0xddc4954b8f959a 0xadc0924b9191de 0xcc12a81d2824b) (w 0x146028827c9727 0xf3a13ec64d0d09 0xdac1e643cf86d6 0x16f61b785bc879b)) (q (w 0x12ba1e5c36b0795 0xda41cf44af86da 0xe6e1b4839a873f 0x199a1cec3690739) (w 0x1b4c3a346678c96 0x1c8e07887228d0b 0x25f232ac6430ca9 0x68c0f447478d86))) (q (q (w 0xe1e1b0838683d3 0xeca1c2c3610709 0xd8c1db43b386c6 0xed61b183b4876f) (w 0x19ca0ddc1a10375 0xd841c146738c8a 0x19c632286708707 0x6f22dcc6470b71)) (q (w 0x6840df41bd8342 0x25f60388a1a837f 0x29fa50dc6e11481 0x1b845484a418db6) (w 0x2a463728b4094ff 0x2cca5a0c60916dd 0xca45664b338db6 0x28a614d8a28959b)))))) (q (q (q (q (q (w 0x298250ec3691439 0x10544b14a618462 0x2b963228ae492c7 0x1782565c6db1595) (w 0x1d4400545e18342 0x1d263a4800a8ea3 0x8aa005c74f0015 0x1e44115474f8f1e)) (q (w 0x8ae3ca822a8f1f 0x10123c8c7cd0809 0x1f4c20247958f9e 0x1f3e3ea84048f9b) (w 0x16e2202c7d70809 0x1fcc2dc47d38fde 0x1f5e3f685b88fab 0x1c222dcc7f10b71))) (q (q (w 0x203c38447ed9016 0x1c2640687088fdf 0x1d3a3e0c8070f81 0x201c3c8474f900e) (w 0x1dfe404877e8f23 0x1e3a3a4c8090e91 0x20243ca478f9012 0x1f5e40487d68f2b)) (q (w 0x1e223c0c8050f01 0x20143e24789900a 0x1f4e40287d28f8b 0x1f1a3ddc7ff0f75) (w 0x1ffc00547c78ffe 0x8ae3ff822a8017 0x1ef23e6c7ff0f99 0x1fa43e447bd8fd2)))) (q (q (q (w 0x1d463f487508f93 0x1eca3e7c7e90f9d 0x1ed43c247b38f6a 0x1dd63da87748f0b) (w 0x1d6a3c6c7b50f19 0x1ed43d4475b8f6a 0x1ed646880188f53 0x62207c40f0031)) (q (w 0xda400c436d86da 0x1fa6436801886d3 0x623f8c8cf0031 0xdac00c435f86be) (w 0xdbe1b7801886d7 0x62204c4090031 0x220c00c4415882a 0x1ffe46380188fe7))) (q (q (w 0x62402c8b70031 0x236400c48079176 0x202e46e80189013 0x62406c8bf0031) (w 0x230c00c480f9196 0x220e44e801890db 0x6240dc81b0031 0x5c20c40199066)) (q (w 0x460088418802f 0x1f5200ac0150831 0x69c2dc4419834e 0x1f560d387d68b73) (w 0x2b323e9c1a70fa5 0x102c4b147d78dbe 0x22760d88ac09067 0xafa45bc1b10b95))))) (q (q (q (q (w 0x22fe0d888bb93e6 0x2392461c06f16e9 0x2922463c6190c2a 0xfda465c2af055a) (w 0x233e247862f071e 0xb4453d802f03a5 0x5400b88d491a3 0xfda46cc93b0022)) (q (w 0x2376317848f0726 0x25f410f824b03ad 0x25ba4b1c1ef0c56 0x2b0619e89f385d2) (w 0xba4566c2ab0581 0x39c07b87f296df 0x2e5631e83f496eb 0xea44544b97891e))) (q (q (w 0x19d434d4b99913e 0xeac3a54b9b8c4e 0x2e7626b84db0942 0x2e7e47886131259) (w 0x2e8642d861310a5 0x2e8e47b861311bd 0x15dc5d2c47d0b55 0x2ea62538368974f)) (q (w 0x229a5d5c4c71362 0x23ba5d6c89f0c26 0x29925d7c92b0c26 0x1cec2fd865b03da) (w 0x16ec37686751736 0xdc42664bb18c62 0x9d414080aa9767 0x2ede01b82cc976b)))) (q (q (q (w 0x8e4571cae3056a 0xd741ab87d704ea 0x2e4c0bc4bb985aa 0x126c5234b938596) (w 0x6a42e34a47893a 0x2ef650a82c09777 0x1c7c38e825113e9 0x27d63758ad084a3)) (q (w 0x2efe0ee81e31491 0x2ee25e0c70b0e79 0x74a5dcc3210dbe 0xb34167803704ae) (w 0x2f0e38f871d0d92 0x2b8e15a8ae3059d 0xa7614e82950471 0x21525e2c33106a5))) (q (q (w 0x15345074bc7867a 0x2ee05d813a9793 0x2da25e5c6c709cd 0x6841034bcd83c2) (w 0x12a45294bcf8346 0x180a529c70d0afe 0xacc16f4bd1877e 0x2f5606784bc97a7)) (q (w 0x16825ebc50f0971 0x2f6e2878bd98a9a 0x2f7637785871781 0x281a5efc6ef1781) (w 0x15f446c4be18a1a 0x2f96387871c97c7 0x2f9e2c3834917bd 0x2325ecc51117b1)))))))) (q (q (q (q (q (q (q (w 0x7842f84be98872 0xcf42ac873297d7 0x1524082896697db 0x1c725f7c4e109ce) (w 0xee44ab4bf18876 0x10ec29388d897e7 0x2fd638589af0e3a 0x13925fbc5391359)) (q (w 0xddc1ef4bf9820a 0x2ff60ef82e097f7 0x250c00880151015 0x30061a4835897ff) (w 0x26ca19bc3370e61 0x8ac3d741238246 0x13223d7c2f1067e 0xd41ce49b3819e))) (q (q (w 0x16142714c038872 0x26063728980980b 0x301e1b283610971 0x1952604c65f135d) (w 0x302e32187910fea 0x3036147874f0f35 0x1f62607c0270b95 0x13823ecc4770f22)) (q (w 0x1952608c6f1077e 0x1d4c3df4c138482 0x30561b080270706 0xb8a60bc6470b89) (w 0xb7260cc26304c2 0x6841044c1b84c6 0x1142f84c1d8346 0x9941308b68983f)))) (q (q (q (w 0x308e33a89349843 0x1712612c32105a5 0x11442f64c278b6e 0xc8418f88469853) (w 0x307e0218c1e9857 0xe0a616c58710c9 0x30b44a44383883a 0x30be19882dc985b)) (q (w 0x1a82618c2f9067d 0x16dc2e14c338cea 0x303e0d98c0e986b 0x26ba61bc46d0fa1) (w 0x172a61cc6df0642 0x263261dc4230852 0x1e643fc4c3d8cbe 0x1cb261fc6431826))) (q (q (w 0x2502620c6490c8a 0x170a621c93d1332 0x19d439f4c458852 0x31263728900988f) (w 0x1894625c3bf0bf1 0x128c2664c4d8cea 0x1694224872c989f 0x190c60b4c518aaa)) (q (w 0x314e01d8368982f 0x82262ac65f03a5 0x543ff4c57804a 0xbea62cc011002e) (w 0x1b7c6244c5b8946 0x1bbc33a86009893 0x317e198873098bb 0x318620e84210ea9))))) (q (q (q (q (w 0x20a2631c7fd0ce1 0x191c2e14c65854e 0x1c143974c678c86 0x31ae2da85c698d3) (w 0x31b626584350a89 0x31be36f83291811 0x120433b83c508d1 0xdaa234c585012a)) (q (w 0xa7c1ac4c71802e 0x19c2639c349171a 0x443ff4c759006 0xd6461e86a298ef) (w 0x4400a880c987b 0x17e263cc90d002e 0xefc33a84eb0d96 0x1b143a14c7b8c4a))) (q (q (w 0x317463d85f9166e 0x2cde1df86f10cea 0xadc0768a7b16e5 0x12e25b9c9810dca) (w 0x14ac46c4c5d8936 0x254c5c64c7b8a7e 0xa5c4a98b7098fb 0x20043384b71853e)) (q (w 0x2cde3128b3698ff 0xd62640c96109c1 0x124461e4c83854e 0x11342f84c3d854e) (w 0x7842db860b179a 0x189433a8ac2990b 0x322633a8b71190f 0xfd2608c4a31821)))) (q (q (q (w 0x2362645c625077e 0xe72646c47b090a 0x323e26484cb086a 0x1c6a007c00f01da) (w 0x15644a44c918e1e 0x197c38d4c9390ca 0xf6a64ac2391496 0x15642d04c9786e2)) (q (w 0x326e00a8c529933 0x132c21a80110739 0x1b142fd4c9d8992 0x327e31186750e72) (w 0x17dc39c86c50bf1 0x327e3118c9f0cea 0x1f3a650c34d1719 0x1f42651c5550a9a))) (q (q (w 0x1802652c5550a9a 0x2f5a517c677145e 0x5c5ff4bd78936 0x5463b4bff9286) (w 0x161c42a4c77924e 0xa0c53b4ca79206 0xa1e59282871592 0x2b2614f82970471)) (q (w 0x193432887391285 0x31be63789529953 0xd72655cac906a9 0xa9c4114cad854e) (w 0xee41e08c70995f 0x32c620e85c298e3 0x2602659c0ed06d5 0xefc2714cb58946)))))) (q (q (q (q (q (w 0x27e41cf83f2996f 0x17e413f81f09973 0x193c2de4cbb8bfe 0xfd401883ec8b7b) (w 0x32fe1cf83ec997b 0xb3a076c0ed0995 0x2fc44d74bb7976e 0x330602583ee97e3)) (q (w 0x1d41c6848707dd 0xe36255836c80eb 0x25c2243c08902f1 0x1bd2661c65d0a72) (w 0x130c1694cc58dce 0x32ae5718caa998f 0x1c6c5db8c550599 0x169262ac6bd0d86))) (q (q (w 0x332623683d70896 0x22e2614c3a51851 0x10dc1ce4ccb980e 0x333e0f9821c999b) (w 0x22d2668c1e705c1 0x334e1b1836107ae 0x13822abc5570b49 0x1bbc6264cd58afa)) (q (w 0x17e42fb85fa989b 0xf3266bc6e70bef 0x17d62fa8cd988be 0x212a66dc62d1119) (w 0x3e41674cdd8aa6 0x2c4015808c99bf 0x11e42d84ce1815e 0x26a672c57919c7)))) (q (q (q (w 0x339e0c581890502 0x132a674c07f0265 0xba443f4ceb8dae 0x39403787f299db) (w 0x8e2677c12d0262 0xd7413a87d7060a 0xc1636d88930642 0x33c603c80f50265)) (q (w 0x2b764a9831d15b9 0x1fca16ac6df05a9 0x25ca679c1170236 0x195c38c4cf58a1a) (w 0x1c3467cc6db19ef 0x40c009808299f7 0x33f658e812d0262 0xc141ab4cff820a))) (q (q (w 0xc1644983211772 0x1b4c4eb89731111 0x21fc17480db112a 0x143429b882d060a) (w 0x262c34885b2860b 0x9d45c74d018dfa 0x1b7c190835706ba 0x340444a82e910fe)) (q (w 0x262a182c893060a 0xba444a86fd0d22 0x14bc2d984cf10fe 0xc1618288870dba) (w 0x133e376867516e1 0x1bf44c5c2e91129 0x21fc5b8868d171f 0x2b241a1835714ee))))) (q (q (q (q (w 0x262a680c893052e 0x29dc43f8d010dce 0xa5c564834306ae 0xddc25e4d019126) (w 0x341602783cc9a07 0x341e27284e70ae2 0x2cfa4d4c11d1351 0x19643514b3f809a)) (q (w 0xd1c53b8cec9a13 0x3404449835b06ba 0x340636a8a1699db 0x17c2182c305112d) (w 0x135426d86ab05ae 0x1a4c38d42d78752 0xb5c4424d0b86ba 0x2a54374888f0c72))) (q (q (w 0x285c4fa86f91112 0xc1444582e9112a 0x2e0c39942d78c0a 0xb5c36b898a9707) (w 0x4643f942d7971e 0x2e3e32985c29317 0x2df41aa8689135d 0x2222686ca8b0cfa)) (q (w 0x1cc0994cdd99ba 0x344654a85a09a1f 0xc9c1ab8a0b0e35 0x2a644164a0b94ce) (w 0x1b4c27b86bd1416 0xba444a8893112e 0xb5c44383051116 0x154c26b4a0b9112)))) (q (q (q (w 0x1264505884b0222 0x221c182888b1112 0x13dc44b42d785ae 0x1bc1b64a0b8dd6) (w 0x225450582d69a27 0x1b8c0e942d785d2 0xadc064872312a2 0x12c59682cb0fe6)) (q (w 0x3c4512831f025a 0x282e15b87f292a3 0x2cb616b895110fd 0x3456272845d0799) (w 0x45c08d80730fe5 0x4c268bc12d0266 0x346e0358d198236 0x345c07a80e50fe5))) (q (q (w 0x254c1ab4d179a36 0x345c40a4d1d949e 0x345e0ca81991096 0x253a68fc11f0261) (w 0x18344474d218aa6 0x3940964d23910a 0x349458e87f29a4b 0x45c08c8cdc9a4f)) (q (w 0x34a668b8a8699bb 0x2a54271804f0261 0x349e6938d290a92 0x4744258559150d) (w 0x33b444c8d271a22 0x20b468b88870a2e 0x222c16b887f165a 0x275c6884ced860a))))))) (q (q (q (q (q (q (w 0x1b6450b8d170a2e 0x174462a4d11910e 0x2252693c4f70642 0x2cb44168ced1a22) (w 0xb5c43f83051116 0xb5c190887e965b 0x95c2ea8ae899db 0x1b24367871b1522)) (q (w 0x3e467682cf0596 0xb5c43f8b2d0dca 0xec2e981d295d3 0x344608f812e99db) (w 0x2bac099804b0fe5 0x3e436784a7025a 0x17340e94d298dca 0x17361688a7b0da2))) (q (q (w 0x34ae096804b0265 0x3e42e682b70fe6 0x10d42a284fd0dca 0xc1457489511522) (w 0x21fc5968d291362 0xc409945cd85ae 0x3e46948a910b9a 0x173616b887f165a)) (q (w 0x12c3f98cdd0b41 0x20b409681331a2e 0xb44286803b12a2 0x1b043618a911362) (w 0x3e4182888b0b9a 0xb5c43f8b2d0dca 0xc1608e812c85af 0xe122e6c32b1645)))) (q (q (q (w 0x20b24d8c7450f6e 0x1c143984ae9864e 0x2b9e573894a9647 0x2cb632d81cd0bb1) (w 0x1cf266ecaad1095 0x16ec2ec4d17869a 0x34b631686f69a53 0x1fca697c4a309cd)) (q (w 0x31bc68640e981d2 0x34c6235869e9a1b 0x34ce193853d1321 0x1ba430e85bb0bed) (w 0x34de34983549a6b 0x34e62e382451815 0x1b5432b89891a59 0x34f63c087d09a77))) (q (q (w 0xc5269fc4a30989 0xd241ab873f04f2 0x29ec676427994ce 0x33b61bb85c694f7) (w 0x1c7a6a0c999112d 0x123c3514d438a5e 0x3a607d80e89a8b 0x12fa07dc48f0b61)) (q (w 0x13cc25d437f86fe 0x69416e44f389de 0xe42644d478346 0x352e36b8d49898a) (w 0x353637584f711ad 0x314a6a7c5ad1181 0x354616582cf056e 0x22026a9c0c306bd))))) (q (q (q (q (w 0x188c31d88c917d6 0x35561b383630c0a 0x44446d8d17109d 0xc0411c84d914a2) (w 0x1b4c38c871d04b6 0x14241b288cd06c6 0x22f446b84ff0a0a 0x13fc2828d4f1a9a)) (q (w 0x16b452888c09a2f 0x22f468b86e711b6 0x14141b283631a9a 0x19f439f4d1789fe) (w 0x1cfc142818e9aaf 0x26cc1604285868e 0x354a6acc2e90556 0x356445c4d5381ee))) (q (q (w 0xc24193883114b6 0x141c284871d06ca 0x226a283c8d709fe 0x13fc284850713ca) (w 0xd9425e450791ae 0x2b241ae450986c2 0x20c40a58327119a 0x22e444d850901b6)) (q (w 0x235c28386dd0dbe 0x141e2a98aac8297 0x353a284c0c90259 0x13fc68b88d30296) (w 0x2814462414b8a0a 0x1864309805d1102 0xd8c1eb83d90c0a 0xe4426343d986c2)))) (q (q (q (w 0x184c2e149e581fa 0xd843298657118a 0xd8c4bc4a0586ce 0xeec2fc497986ca) (w 0x353e37686811a2f 0xb2a6acc6150b8d 0x1bb45a54d5b8392 0x35763788c4a9697)) (q (w 0x357e1ed86191101 0xd841b1805d00ee 0x358e2bb873e9ac3 0x441af4d658cf6) (w 0x35a623e8d67802e 0x4a402e807d1abd 0xd8c1ec84731032 0xc7c0ab43d986c2))) (q (q (w 0x14346654d5f8602 0x23146ac88809ad7 0xb2c0d481cf038e 0xd9c1b0835f1abe) (w 0x357e6a985091aa6 0x2ada6b0cd611169 0x354c096836506c6 0xf7a6b6cd6b156f)) (q (w 0x186429888c108e6 0x206445a888102a6 0x1cc03c8077023a 0x22f40998b1d00ba) (w 0xd84284835f1ada 0x14260a58d6b1aa6 0xd841b1861907b5 0x35b637884e69ad7)))))) (q (q (q (q (q (w 0xd9c1b081b11ab1 0x35be12b81d09ab3 0x28b26b8c3270e3d 0x4140964d738546) (w 0xf6a6bbc4d91aeb 0x1b844628613146e 0x2adc45e84a30992 0x2ade6a9836106c6)) (q (w 0x22046bcc081025d 0x23141af8d590192 0x2adc45a838f0722 0x354c2638d5f1136) (w 0xd7c03c8132956f 0x4cc064835f1ac2 0x1bc417d4d53825a 0xd9c1b18bea85f7))) (q (q (w 0x3586193871c9abf 0x2f546a94d7b8db6 0xd841b28ab71172 0x359a284c5090296) (w 0x16b4263842d08ae 0x35a255bc8cd0b66 0x71c1af4d538912 0x35a616782cb056e)) (q (w 0x1cfa6bec38f0995 0x32fa6bfc67b0b12 0xc9438d4cbf997a 0x198c36d870b1b03) (w 0xd9438086b09b07 0xac0954d8586ce 0x332a015c0ef02f2 0x9426c3c50d0a7a)))) (q (q (q (w 0x564533835704ea 0x23346c3871d0e1e 0x234c0a583270da6 0x11fc2d845098a12) (w 0xc0418183569b0f 0x52e0a5850902ae 0xc06272845d09cd 0x14261b2836309b1)) (q (w 0x275a6c4c6eb09c9 0x1f40944d8b8da6 0x324061812c9b1b 0x10d4265414b8296) (w 0x31b42644d8f8992 0x364633c869c98db 0x255a6c9c0770265 0x18446af4d95878a))) (q (q (w 0x52e0a588d69b2f 0x34b26ccc6d9059d 0x23346a94d2d8daa 0x366e25c88b89aa7) (w 0x14341b083650a62 0x367e15586b09b3b 0xd6a6d0c6050df9 0x36961448da38662)) (q (w 0x369e270805709c9 0x521e3c3c709c5 0x195c2ec4da988ae 0x36b602a84e69b57) (w 0x22e264fc6e9193d 0x1bd41b186d7132e 0x22f464f85491aaa 0x265a6aac6e91a9a))))) (q (q (q (q (w 0x2a3446084b9167a 0x188c37a86d71172 0xd941b18d5511b6 0x1ba46a688bd06c2) (w 0x1adc33a8cd6951b 0x335e37486230dee 0x526aac62d0df9 0x16cc28284570912)) (q (w 0x1b40984daf8b5a 0xc0c08d818e9b63 0x54c0ab85790132 0x22e42968531002a) (w 0x233428684ff180e 0x23346d788c10026 0x175a0a9c14b1182 0x1bc68c4c07871e))) (q (q (w 0x13726d7c14b1a33 0x4441b183650aa6 0x353445e8daf109e 0xa945b244dd82a6) (w 0x1b423584731032 0x1bdc36a88c4854b 0xa941eb86050c12 0x294442788db0dce)) (q (w 0xd841b2836312f2 0x137445a8d971102 0x23246a688bd0296 0x8820a9c153151a) (w 0x1b846be42a580da 0x128c36e8bf689bb 0x1b740798a9c8def 0x4c254ec4a3151b)))) (q (q (q (w 0xd946cf4b6580de 0x26341a94bf786ce 0x27f636389fc9a9b 0xb526bec68906b1) (w 0xf0c1f94daf81f2 0x16b421b8da89b67 0x369a6d4c7190b66 0x1c7a6dac6bd0d8e)) (q (w 0x142445e4b5196a2 0x22026dbc105023e 0x35ae02e806d1ad6 0x35ac6dccdb70261) (w 0x22d40378db89ad7 0x52c0a988d31ad6 0x54e15186a28297 0x354a6b5c3211381))) (q (q (w 0x122423e8d53802a 0x195c38c85b30e1a 0xe3c2634db9919a 0x36e446b4dbb81f2) (w 0x12ac0664db98dc6 0x36f608c80e5056e 0x36fe31e808107ed 0x22d43098af719a5)) (q (w 0x36e66dc88c51386 0x359a6e0c70f1591 0x357c4404d67802a 0x186c3188dc39192) (w 0x9ec1ad4dc58c0a 0x3726149821b1b8f 0x354a648c6571921 0x354e217847d119a))))))))) (q (q (q (q (q (q (q (q (w 0x135445e8b091acd 0x14b46a985b10a92 0x23341b18ccb0a42 0x354e6dc850d06ca) (w 0x1a7a6b3c8cd1acd 0x47c1e34db984ea 0x237603c88dc878f 0xf6a6e5c4a709b9)) (q (w 0x4c26e6c36106c6 0x1b6c59c4dcf80ba 0xd841b28bd49673 0x15ac45e4bd59172) (w 0x10cc22b84d51ace 0xd8c2d685b30a92 0x2f540a5817306ca 0x36c25e4bd59b3a))) (q (q (w 0x20c26cec36106ca 0x226c45c8d9d17aa 0x1b746994bd59aa6 0x15b4388850a9a67) (w 0x115c22c873e9b3b 0x12946d48ab69ba3 0xb0406784c716f2 0x235c36e871d0612)) (q (w 0x1c0417482ab119a 0x354c44d8bd517ee 0x2adc29788d6956f 0x1b1c38c4ab797aa) (w 0x1b742168431098a 0x1bc41df860096f3 0x2fde31d86fc97ab 0x213a6a9c6d90df1)))) (q (q (q (w 0x365c4404da9867a 0x1bf44da863b116a 0x234c6cbcb1b1192 0x12a46d34ab7956e) (w 0x375625582fa9ba7 0x2ca6ebc0f10259 0x271a044c48d0112 0x376628688d70656)) (q (w 0x1a6a6edc47b0d41 0x2fba6eec6a308b2 0xe3c1f64bef9b52 0x36a61dc847b0c5e) (w 0x37146efc1a90bb5 0x132c44d80cf134a 0x128c6cb88d3169e 0x378e33f869a9bc3))) (q (q (w 0x361459c8b7d052e 0x379632b88cd0556 0x36f42078db707b1 0x23040a58de51136) (w 0x37146cb88d3156e 0x22d46f083990986 0x359c36e86571b52 0x1a621ecc5390a4e)) (q (w 0x117c22a88b5140a 0x28166cb88d30772 0x2324378846917dd 0x1fe43ad80651abe) (w 0x91423986551032 0x170c6e685c719a6 0x2400283d10c26 0x23041fd836706c2))))) (q (q (q (q (w 0x236c6cb88d3156e 0x36f41af446992ae 0x22046ac889b197a 0x11ec1fa806f0102) (w 0x52c5028469116a 0x370a1afcd9711a6 0x2066302863d0c4a 0x194502c1f50c7d)) (q (w 0x11a46e68473078a 0x1d6c40c88b519a6 0x171c12286550ff2 0x23141af86050b86) (w 0x2400284a307b2 0x23041fd836706c2 0x149c6b38d97156e 0x119c39f40058a72))) (q (q (w 0x4140a583490322 0x142442788db0a92 0xd8c4bc8a5109aa 0x22f455b88c106ca) (w 0x14e42938d67000a 0x1b46db812e800b 0x226c07c83211ad2 0x1417582e91102)) (q (w 0x1636e8d9711a6 0xfba004c33d12ed 0x47c271806f08ae 0x1600288d68323) (w 0x4aa1afc3490315 0xf3427043d980de 0x11a66e8869e87f7 0xd9428680051b35)))) (q (q (q (w 0x3c40ba400586c2 0x206615380b28eb7 0x213c082854906bd 0x236c4bc850909aa) (w 0x52c1b2836314a2 0x170a1afcab71182 0x14261b383610c0e 0x20464586950445)) (q (w 0x6a43028613116a 0x17242e188811192 0xd9c1b08d590a12 0x365c469835f117a) (w 0x41417045098ca6 0x1a566c287188b93 0x20c452d88b90dba 0x23041b2871f064e))) (q (q (w 0xaac46b8005156e 0x145c66545098a12 0x2adc46084b1109f 0x232607c89ec916b) (w 0x140a5832b0eb5 0x52e284889b11ae 0x22e40a5884f1061 0x142444d86df1192)) (q (w 0x1455b88c1118a 0x52e1af88bd11ae 0x332c45a8dd91061 0x22f400288c91172) (w 0x235c0a586db06be 0x226c155869486bf 0x195c36d800506be 0x34fa002c8d70296)))))) (q (q (q (q (q (w 0x764105414b871e 0x142625484e486bf 0x175a34ac6cb0bad 0x1ae436585dd1ade) (w 0x213e24783f69063 0x268245ac0e71b95 0x1c2c67b48bd8db6 0x20451548c18db6)) (q (w 0x234e04081309193 0x25de29786dd0989 0xb424bcc52f12e1 0x4ba55bc0f90dca) (w 0x16425f7c0310072 0x394168440b8816 0x1ce2665c6e30392 0x9540e84cd38ae6))) (q (q (w 0x32f421b839e99ef 0x25ac1704d3f87da 0x4400b88069abf 0xe326b3c8fd002a) (w 0x1bc427184e50792 0x72415a82cc871b 0x26ee14889ba9ad3 0xa4e0f682930441)) (q (w 0x35be01c84c3073d 0x10126c2c6ed0bf1 0x316a6cbc42909de 0x1bb43004c5b8de2) (w 0xcec4e84d9b8cea 0xec0e84db7866a 0x88c139821e9b7b 0x1d4a164ca4b0592)))) (q (q (q (w 0x2aa26e1c0d501ba 0xc0c0ab4aa98182 0x11e424180149b8b 0x37364b582de9b97) (w 0x96c6ecc2ff0471 0x8626f0c71d0e32 0xb026f2c037005a 0x1b840a548cb9196)) (q (w 0x1bbc2548cd48297 0x37166e2818899ab 0x11cc6f3c1970b49 0x37ae25b8acc9bd3) (w 0x1adc36283270e35 0x26b629689ac9bdb 0x1e040898bfd0379 0x37be3cb87930ea2))) (q (q (w 0x44c170804709b1 0x37ce22283b49be3 0x17c26fac3a109b5 0x37de0d381a30752) (w 0x69e0d381a119d9 0x1fa607280f50fd1 0x2ab26fcc5490e7d 0x15645564dfb8a2e)) (q (w 0x1f626fec517155b 0x26ac26b47d9883a 0x37fe2dd8c4c9357 0x4c411c806d1589) (w 0x1fa43eb8275023e 0xc8416a835d06ae 0x32ea562c6df10f2 0x195c6944e018de2))))) (q (q (q (q (w 0x183443a88770392 0x380e30286df0c26 0x18146fb863910dd 0x13dc37e86e910ee) (w 0x373a562cac510e6 0xbac1708c1d020a 0x21ec0d281a310d2 0xb2260ecd6b158a)) (q (w 0x21bc5a68b450102 0x21e432b8e030bb2 0xb2643a81c90dbe 0x18646a38da5179d) (w 0x35ac4344b4d85d6 0x265a5a6c87b169a 0x7345204bcf8752 0x373e25184dc9b4b))) (q (q (w 0x19d46fbc6ed1515 0x181430382c89c07 0x2ce41518caa8593 0x1b7c43c832106aa) (w 0x8e415a82ce9957 0x25f41498a1f0fd2 0x189c15188790102 0x25f65628b4c8fd3)) (q (w 0x21e46558dc106a9 0x1fa443448798642 0x21e41988d4705d6 0x1b7c190897d10de) (w 0x21da3f4cac510f6 0xbac43487e90592 0x351c60e8ac510f6 0x312a164c8790662)))) (q (q (q (w 0x19a46fc47e98b76 0x25f621b839a90f3 0x1d0c50fc6c709d5 0x2d36376873c958b) (w 0x13aa164c2c910f9 0x3e4559487d820a 0x2dce2538b72983b 0x29ba625c6790d35)) (q (w 0xc4c6b44cab8cea 0xf4c2ce4d478dc6 0x293c5ad8a7687a7 0x17240964a779a3a) (w 0x347633d8dda96b7 0xb0c06781a316b5 0xb2443581a50342 0x21da0d2c2e90343))) (q (q (w 0x188c43788751682 0x1bf40d186390c5a 0x21de15082208347 0x1692503c309140d) (w 0x14dc38e4dc18336 0x381636384cc9bb7 0xd5a703c05d1475 0x19f45be4e098612)) (q (w 0x383622b85b29c17 0x147a707c7030d61 0x1a9c528451f883e 0x21ea708cc51088a) (w 0xb2443581a3034a 0x21bc30b81a68347 0x1bf4316863910ea 0x21c20d2cbf710d2))))))) (q (q (q (q (q (q (w 0x68c43981a513ea 0x6961848be08347 0xe6a0d3c1191ba9 0x122435148698076) (w 0x14cc5a8486f8cba 0x21ce19389fe90e3 0x14cc43ac4890b65 0xb24174886a96a3)) (q (w 0x300a0d1c1a310f6 0x13240bc84c70dc2 0x6860d181a08593 0x16e20d1c30906b9) (w 0xd9c3e945b986ce 0x10661b384188fa7 0x35ba1b3c3670fa9 0x1b5c4f647d5886a))) (q (q (w 0x21ee2518d8890d7 0x2bfa5f0c6e709ed 0x181c5b44aff8c0e 0x300e1538c0096d3) (w 0x2de22fbc6e90bed 0x1b6c6484b79885e 0xa4e31382929923 0x365a3adc31f0eb5)) (q (w 0x1b8c6b44d6f8c86 0x20ce29388329ad3 0x3a6c4c607184d 0x1c2c5f8400f8dca) (w 0x258e006896297e3 0x2fd25d5c0f91755 0x1bb46444bf58dba 0x31563598c549913)))) (q (q (q (w 0x32525e1c6df1785 0x182c5b04c958dbe 0x163c20885929b2f 0x17f435f86008b1f) (w 0x17f615b8cca8b27 0x3a300c60b1799 0x1c44b1400f894e 0x2f362068c8892c7)) (q (w 0x3432630c41f18c1 0xe465c4c898dbe 0x18544914ccb87e6 0x6c44d24d0d8c1e) (w 0x143c28a84049bab 0x295e2db8a569c27 0x173264dc0171935 0x3fe36e853d01fe))) (q (q (w 0x295a2e6cb311a45 0x69445b4d238c0e 0x184c17688bf14d2 0x2dc60f8a48834b) (w 0xb0c15f826305e2 0xaac52a82e1040e 0xafa524c1a103c2 0xaac5248207047e)) (q (w 0x741614a4983c2 0x292600282ab1492 0x7843058e158412 0x191470bc1b10b6e) (w 0x19145244e198c02 0x78430582090c02 0x1ff43394a498b6e 0x387620c86b09c37))))) (q (q (q (q (w 0x29a20dcc1b90585 0x6844d84e1f8932 0x1c6428684ba9363 0x388e0f082e09c43) (w 0x2ada712c4370e3d 0x1b043618a9114f6 0x21a253dc0f90df2 0x175c2ec8ab7886a)) (q (w 0x384a713c6571a76 0x68453484bd1b86 0xbc417982dc9c53 0x29d653a85ee85e7) (w 0xe72715c26504c6 0x174e6c7803b0ba6 0xbc468806d06d9 0xea42f64e2d8d9e))) (q (q (w 0x1c2c5a64e2f8b6e 0x31664938c58969b 0xca632f83290e3d 0x38c608f81191015) (w 0x40a719c6151131 0x15a271ac013001a 0x32ca71bc7950fca 0x32ce26481018202)) (q (w 0x38e637784a909d5 0x38ee08582b305c1 0x6843a2876501bd 0x265c22383dc9c7b) (w 0x8f40df4e3f8746 0x390e07a8d0e9c83 0x364a692c1191a49 0x6642d34e4581f2)))) (q (q (q (w 0xda42a284cc9c8f 0x244a724c409082a 0x219a725c5590aa6 0x392e72588570aa2) (w 0x3e43728e2d1c91 0x159419e8a229c5b 0x7ac10c4e4d8222 0x39462fe800e9c9f)) (q (w 0x363c2658ab30739 0x1b946ad82cf0d9e 0x8540994e5381f2 0x38b272ac0f9042b) (w 0xc847228221054a 0x4ca152c1c9063e 0x20400742138426 0x84c0e48221054a))) (q (q (w 0x83c099421381f2 0x394c07c8e550426 0x393c11c420f9c8a 0x392420b806d1376) (w 0xb4436782b718da 0xc84189831f041e 0x3e43728e53063a 0x664415420f9c8a)) (q (w 0x65c40842139026 0x2b52109c213032a 0xa9637686030c9a 0x171c2e182450ca9) (w 0x5c40d4ad58d56 0x206e41180150022 0x13aa706ce0d0b59 0x3762716c6ef0ae6)))))) (q (q (q (q (q (w 0x5cc0ba828104b2 0x4520b9c18b0312 0x376616f82dd0086 0x12e025804f09c5) (w 0x391637883bf15b5 0x392619e811105c5 0x393e381855b0e59 0x2742729c7cb0769)) (q (w 0x39560d0855b0ac2 0x395e245847f0021 0x39662d2841f0b41 0x2efa572c1a115c9) (w 0x6843a24bbf8342 0x2e0d0800a8e8b 0x291a3a4c1a10e91 0x6843a94a478342))) (q (q (w 0x1d2e0d0874a8ea7 0x1e5a3a8c1a10ea1 0x6843cc47978342 0x1e4e0d087928f33) (w 0x1e3a3a7c1a10e9d 0x684115478f8342 0x2e760d08b9c8457 0x30324e8c1a113a1)) (q (w 0x68460a4c0d8342 0x30fe0d08c3e982b 0x36da3d7c1a10f5d 0x6844654db78342) (w 0x370e0d08dc29197 0x16320d0c1a11bdd 0x3bc46a4def89f6 0x1e2c0f44e5b81c6)))) (q (q (q (w 0x1f343f04e5d8ea2 0x13ec2c8451f8a3e 0x1fa630f87e89cbf 0x1ff2730c7510f2d) (w 0x11341d586710e96 0x209a3fec94b14a2 0x1012731c8ef08e6 0x9f434e4e659b86)) (q (w 0x95c125869c9ccf 0x39ae3a287569cd3 0x39b60de87510f05 0x1cca737c5610e65) (w 0x1ba449b4e718aa2 0x544364e738dce 0x39d648d80170022 0xd7273bc7530809))) (q (q (w 0x1ab42f74e79862a 0x195c3514e7b85c2 0x10d47124e7d891e 0x1c7c38685429c4b) (w 0x6c41614e7f8e36 0x382e7058a8a9d03 0x3a0e110802f0435 0x1c2c54586b30e31)) (q (w 0x97412d81789d0b 0x3a1e539859284bb 0x3a2608f804b0255 0x3a2e1c683cd09c5) (w 0xafc16080251cd9 0x12f415e85ca9d1b 0x1352747c3770c26 0x3a4e2b08e918746))))) (q (q (q (q (w 0xea41d58dc30831 0x3a5e0da82be9d2b 0x1bc40f783c90bfd 0x3a6e05b8e3c9d33) (w 0x3a762a7854b0fa1 0x32a2132c2650ce1 0x32a60088bff0dde 0x131a74fc3731ced)) (q (w 0xc1a750c39101ee 0x32ba366c6c50d9a 0x184c144820d00c6 0x224a657c1b105da) (w 0x24ec6578ea38546 0x25cc4864caf9636 0x19343158ea59aba 0x6c45364ea78c9e))) (q (q (w 0x24ec753889305da 0x3aa60f886029d4f 0x5c2755c6151d45 0x1ed403f80c90116) (w 0x2c4c6958133025a 0x8c406780db1086 0x14344e14b13881a 0x23ac5898b1b1d4e)) (q (w 0x1a62657c351195e 0x3ab6325864d091e 0x3abe65789270c3e 0x193c326835f0bf5) (w 0x175c43485d886bf 0x1864031835f0d66 0x186c151889305da 0x104c20682891036)))) (q (q (q (w 0x12c4327864b082e 0x3abc4758b1b1276 0xb7a1afccaf124e 0xa9c1af4869954a) (w 0x32be0ec85fa86bf 0x1a6430d8bfb18b1 0x206c24a847300c6 0x192c3268893054e)) (q (w 0x105c20684131cea 0x3a8a24ac2a311d6 0x24ec47584950c32 0x1c7c49f44959636) (w 0x3a925fdc64b0a1a 0x2fec75389270c3e 0x19341af84951626 0xd7e58d83510c9e))) (q (q (w 0x192c370861f180d 0x1b7438d44958c9e 0xf2a589c64b0ca2 0x2c4c49f4bfb809e) (w 0xd7e1a8835f11fa 0x7e409480cf1349 0xaac16f8a55020a 0x17ea589c05d05da)) (q (w 0x6c41064c078c36 0x35443678a909d4b 0x1b9407c8d2b059e 0x17ec02c85f89aa3) (w 0x3542753c64f0c9a 0x3abe1af88ad06a2 0x24fa758c0570261 0x6a41668eb38dbe)))))))) (q (q (q (q (q (q (q (w 0x8444498b3b040e 0x1814456828903b2 0x12bc75986d08423 0x3a9c10886030792) (w 0x105c32686510026 0x1ed2108c8ad0c9e 0x2edc16786d1018e 0x22b2063c64f0ca2)) (q (w 0x844063835f1d66 0xd7c45683511d5e 0x1f141da40c79636 0x1c6c49f42118fa2) (w 0x194406386b306bf 0xd7a063c3510c96 0x192c32883510d76 0xbac10340c7818e))) (q (q (w 0x12be0f08b4086bf 0x192c32886df0e35 0x3abe0f082dc976f 0x3ace1a88bb7127d) (w 0x3aba75ac1e10415 0xcc41768eaf8556 0x25b6174896c9d6f 0x31c4988eb71d45)) (q (w 0x4ca75bceb3115a 0x3aba75cc1310182 0x85c4498ebb85ce 0x22c67a8176842f) (w 0xd4420682310542 0x224c17382de82ef 0x23f4081817706a3 0x56448686e715a2)))) (q (q (q (w 0x1ed408d811f069e 0x4cc75c8105019e 0x8d415582170262 0x24c41988417046e) (w 0x1bf475988ad018e 0xd42063ceb71276 0x2c7408282ab0546 0x3acc4568331018e)) (q (w 0x5663078ea2818f 0x192c1c786e10bad 0x2d6447541778c9e 0x105c20982a71036) (w 0x193c2eb8371081a 0x1934325869908d6 0x66428b85a6842f 0x10342098e751086))) (q (q (w 0xfa451288fd082e 0x11ac10b8ead02ee 0x175c2ec86991b7a 0x193c325864d0462) (w 0x104c153881b1126 0x3ad20bbc40d082e 0x18bc4758af300c6 0x206c449828902ee)) (q (w 0x103420b8413054e 0x5666aa893b02b2 0x24fa0bbcdbd0bb1 0x1ed20acc1590db6) (w 0x85e75c8131023e 0x1cea0acc159124d 0x2b8416643518dce 0xd7c0d481b1115a))))) (q (q (q (q (w 0x1ed2512c2350512 0x7845124ea381ce 0x182c39d86b30d86 0x31c1a8893b1126) (w 0xd460ac86510c9a 0x3ab60f0833d05c5 0x41408e88611676 0x3ad61758eb49d67)) (q (w 0xa24098889300ba 0x1bcc0ac860b1d66 0x31e444983511286 0x3ace2068413082e) (w 0x3ade0d881e1040d 0x224c0ac860b0512 0x105c56b8c789d7b 0x22b275fc40d0826))) (q (q (w 0x3acc49d8ebf1d7a 0x3afe17388929d7b 0x3af475f8d531159 0x31e4759893b0dd6) (w 0x354e20b8413081a 0x19442a18719127d 0x3ace3258417081a 0xc842a386970b65)) (q (w 0x29ec3918eb306ae 0x1b0c37e8417081a 0x31e06386d90df2 0x3ae4678811b0f69) (w 0x3ad4430805d0262 0x23ac0f0860b1c92 0x250c0ac82891682 0x2cec49d8d5306a2)))) (q (q (q (w 0x31e44981e1018e 0x81a1a8c0f70265 0x22b40d881e105ce 0x5643058289018e) (w 0x2eda063c2a31126 0x56611a893f15c2 0x394a34bc6ed0e75 0x1e6463a4bb78ea6)) (q (w 0x354e067813298eb 0x23ac62c80631d49 0x103430286250c36 0x1762729c4170826) (w 0x6c42fd89270d66 0x82c10681d90352 0x3a96327864b0c9a 0x3ace2ec8dbd0bad))) (q (q (w 0x3ae6327864b0462 0x224c0fc8d531349 0x193c2fb893b0546 0x17406389310c9a) (w 0x1acc75c8c59144a 0x3a9415d85fb12be 0x193c2fb893b05da 0x19342068413082e)) (q (w 0x31c49882a31126 0x3a9c0f8495f8512 0x249c2ec86b3144b 0x76410381a90362) (w 0x192c11a828912be 0x24ec151889305da 0x193c06389310bee 0x28942fd495f8c9a)))))) (q (q (q (q (q (w 0x3aac4938eb90d66 0xaec11a82a312be 0x31c49885f71276 0x23f22fbc64d0c9e) (w 0x394c40d495f81aa 0x104c2068289054e 0x28960638931082e 0x4a2729c0cf16dd)) (q (w 0xbb45124ea581de 0x188c4984a259276 0x17dc4498a25018e 0x17de08584d6818f) (w 0x1ed2063c2a3018d 0xb5a512c0e501ea 0x39c0964ea795e6 0x151e2a385ac9d57))) (q (q (w 0x22b275cc377124d 0x4ba063c0c702b2 0xdaa75ec11901ce 0xdaa75fc0390186) (w 0x3b0609580ef01c6 0x192c32886dd0e31 0x1aa635482dc9d87 0x3a8a762c4a312ed)) (q (w 0x2cac2664ea381ee 0x3b1e15e84be9657 0xb8a764c5870e85 0x3b3657f8ecb89a6) (w 0x1712767c0250375 0x4a2768c2430492 0x1bbc6694ed3823a 0x3ada669c64d0ca2)))) (q (q (q (w 0x1fc1fa4eb78c16 0xecc3a987ca9dab 0x3b661bb8a569daf 0x2b9a4dcc7491371) (w 0x39ac0334ae78752 0xec40898b269cd7 0x3b6e07187b4964f 0x36b276ec11d09c5)) (q (w 0x31c34d4dad80b2 0xb1a76fc64b0c9a 0x1ac10b4ee18352 0x85e6928e430f6a) (w 0x224a721c31f1085 0x2bd431d837714ae 0x2c6c4988edf0c0a 0x1b6436b88ad11fa))) (q (q (w 0x78457346d98df2 0xea45f588929dc7 0x3b7c3028af50c76 0x1bac498890d0b6e) (w 0x249a36cc6d90dd2 0x1b6676f86d90c5a 0x2bd608e8b1d0719 0xf32772c1b1057d)) (q (w 0xdc0e84ee780a6 0x3bae18482c09dd3 0x3bb62aa866b0e59 0x171a777c74f0fe9) (w 0x2bfa778c1b30702 0x27b20f1c1e30762 0x77c3a549ed8dba 0x3bd61708ef38f26))))) (q (q (q (q (w 0x3b0a77bc6db0e41 0xc2438f4ec38a5e 0x3be625d82c10a1a 0x169a77dc37507ad) (w 0xbdc09e4efd8a2a 0x7a43c78786827b 0x146028818e9dff 0x82c089801f0e95)) (q (w 0x9ac1718e3b040e 0x1e543fd867104ca 0x7e46686410fa2 0x368a780c0c706b5) (w 0xc247294f03818e 0x3c1e04581789e0b 0x35c2784c031098d 0x126477c4f0b8a6e))) (q (q (w 0x24ea77cc2ab0c96 0x56445686d916de 0x3c3e35c89a89e1b 0xd6438d834f0d66) (w 0x3be44868f0d0612 0x23f4785884301b6 0x8dc11a86511d86 0x22b439280c70c96)) (q (w 0xcf44304ec382b2 0x3be6082811d05be 0x24fa786c50d0b59 0x2892761c91b1d86) (w 0x2896096813100da 0x22b2788ccf50b59 0x3b0c789c15905d2 0x2182761c6d91276)))) (q (q (q (w 0xba4198834912de 0xd6c78ac6d91276 0x250c0638159115a 0x334c4864f179d86) (w 0x246c76189431e2e 0x334e11e82be9237 0x22fa761c6051dbd 0x1a942f74edf86ee)) (q (w 0x68424a895e9e2f 0x940d881ab124e 0x23343208b6f057e 0x125615586d91276) (w 0x38ea4afc1af0341 0x6ac49881a103c2 0xafc24a80250362 0x24ec466864116de))) (q (q (w 0x2e7224ac2ab0db2 0x23ac0d087930216 0x125401281b10356 0x23343208b6f057e) (w 0x1b6449d891b0aa2 0x125619d83350556 0x125278cc06307b9 0x250c063833114be)) (q (w 0x167224ac159115a 0x11c40d789271876 0x23ac00f87fd0c36 0xe8422685930c4a) (w 0x76c52889310216 0x2f2475782df03b2 0x125452a89550e66 0x1544466864d0556))))))) (q (q (q (q (q (q (w 0x564456891b1286 0x414028401f9126 0x295417084910662 0x28ac31e81d90d3a) (w 0x192c209864d0102 0x1a6a028c2ab018e 0x25544a589310c4e 0x193402888eb1e06)) (q (w 0x16542c580c70c96 0x154426884170826 0x564456891b1286 0xd3c780401f803e) (w 0x7e11b8235003e 0x7c36c8f131275 0xb6c6fa82a4803f 0x193c11b823103b2))) (q (q (w 0x25ac16f81e11262 0x246c2a981111abe 0x1444f4886080a3 0x1b6400f80c71676) (w 0x8c606389e880a3 0x8c443081111a41 0x144449820f11fa 0x7c48d8595115a)) (q (w 0x8c6359871a80a3 0x19344f4858d0e7d 0x165406384170826 0x7c2688f151236) (w 0x79c593401f80a2 0x99c13785ee80a3 0x125607b812e854b 0x162e32686511d91)))) (q (q (q (w 0x1a7652a81f7057d 0x1ff66ec800b0ed5 0xd4a6fac0310735 0x246c06381991c86) (w 0x390c69885a49c87 0x246c063864b0c9a 0x390c10b88229c87 0x390e00f890d042f)) (q (w 0x1ed44308aa11085 0x1e40cb81990136 0x28d4095882300de 0x2a8648d8413046a) (w 0x1de419a833b0f1d 0x5ec2c5819b1286 0x3bd22c5c3310c82 0x2184199833902fa))) (q (q (w 0x190406d80d50b16 0x325a0bec2ab119a 0x4ac2ef83a100ba 0x23f425186e109ce) (w 0x23ac327864b02fa 0x243419880cf1542 0x381c75a417d803e 0x24c419a833b181a)) (q (w 0x5f437786f11286 0x1b6449d88930c82 0x5f600f890d115a 0x12dc2ef86e111f9) (w 0x18c2ce83df06e2 0x2a84475817d08e6 0xcc448d864f0c96 0x1a7a0bec0cf1126))))) (q (q (q (q (w 0x11ac063864b0c9a 0x390c48d817d0b4a 0x137c301417d8662 0x78437787431262) (w 0x2cd477c82e11286 0x8d43268651020a 0x249a11ac8930c9e 0x6bc0d881ab02fa)) (q (w 0x2dbc11a82bf0352 0x24ec72188ad0556 0x7c48683310db2 0x1b644498b3b1126) (w 0x2434198821682fb 0x1dc10c4217803e 0x46417087b503b2 0x2a8c0638105023e))) (q (q (w 0xaac5b782bf0352 0x22b40be801f121a 0xba436c893b042e 0x1b6449d8217115a) (w 0x85e30d892682fb 0x17ec1d083db06ee 0x78449886f10c06 0x2434327864d03b2)) (q (w 0x3ae41ef4235803e 0x208c3da84730bfa 0x17403b807d00da 0x85c2fd458b9236) (w 0x76449881b10de2 0xaac52a8eaf057e 0x7c486864f0c9a 0x5f436c893b05da)))) (q (q (q (w 0x85e0ac88ad1126 0x1f46ec8de91045 0x1d2410c88eb0ece 0x2dc0d480251af2) (w 0xafc06781d90086 0xaac5b78a5505be 0x246c06388cd05d2 0x564456817d003e)) (q (w 0x85e10b86d91276 0x5f410b810512d9 0x1b6449d8159115a 0x24c43788bd082fb) (w 0x193c32681d903c2 0xc24063835c842f 0x3bdc49f417d82fa 0x105c20686510a86))) (q (q (w 0xc2448d85950c96 0x6c42db8e148c83 0x3a8c6bc83cc8c9b 0x1ab42f889308c9f) (w 0x138c16e83a1077e 0x152400f890d042e 0xddc4cf421782fa 0x208e0778eda8e87)) (q (w 0x8d2466c0c706a5 0x85c52a88eb1626 0x1b6449d82ed0662 0x2334193893e842f) (w 0x5644568893042e 0x6c43208926842f 0x210c06d89a50582 0x22b417682ab042e)))))) (q (q (q (q (q (w 0x1b6449d84b102b2 0xf841e641599126 0x104c74484cb0256 0x138c27286f10d66) (w 0x15240ac88fd0946 0x85e0be801f121a 0x55c11ac0530311 0x85c07980e71d46)) (q (w 0x25d44a1855910c2 0x56447e84a309c6 0x243448d8417046e 0x5660be8549003e) (w 0x23ac078858b0251 0x295210bc15911a6 0xd4c10c833103b2 0xb044d283090352))) (q (q (w 0x208c03682e90556 0x1b6449d80c7019e 0x56410b88ad025a 0x85e5128158818f) (w 0x24fc39086b309c9 0xb0452d8309092e 0x192c32882e90556 0x5f42a4801f121a)) (q (w 0x10342a186d91276 0x246c2ca84170962 0x210c10b88ad01b6 0x104c32740c7818e) (w 0x138c27286f11b62 0x56406388fd0946 0x5f42a4801f121a 0x1ed42a48ca8818f)))) (q (q (q (w 0x1034209811f0232 0x5f44308559082e 0x2434063811d1236 0x3743a5401f803e) (w 0x7e761801e818f 0x2a3a0acc1a91349 0x11c105417d85d2 0x3a6a10bc3b50082)) (q (w 0x12644a784d5008a 0x6cc1064237800a 0x26c425c440d803a 0xe142778c5c8827) (w 0x170a20bc7bf080a 0x12e22c5c4b91ade 0x1ac2320c37d188a 0x1f8428e464b89e2))) (q (q (w 0x100428e464f8f9a 0x1b663f385688ca3 0x10143dac37d0971 0x38ec3228e769047) (w 0x822421c1e10c02 0xc845e14861808e 0x22b61a48b4c9127 0x2122466c32106b9)) (q (w 0x271c67c832b0e16 0x1c2638486b091d7 0x78475a8e410411 0x23f63a88bb70f06) (w 0x24361048e410415 0x26bc1ac86890e7d 0x24b449583490dbe 0xcfa48dcc2b10b6))))) (q (q (q (q (w 0xf544d8492784de 0x8ac3d249318042 0x1e9611f822b861e 0x2e3249dc0171105) (w 0x24ea49fcc730646 0xfb249dcdcb0022 0x20224a1c625091e 0x4c4072899f80de)) (q (w 0x2e446788a25825a 0x253c0828aa19126 0x270c5384b138b7e 0x2c4e2df8b13114a) (w 0xc7e078831f1725 0x12f425d850d1625 0x18bc3514b138932 0xb644864b358cae))) (q (q (w 0x10643c184f10d62 0x1ac43e485b89677 0x2d3620084f1076a 0x7844d880290411) (w 0x39da5c9c9310752 0x39ba5e8c3790746 0xb645a68211089a 0x26c4014820905b6)) (q (w 0x1140858b931262 0x1d4459d4b4d8846 0x12641bc8bd10ea6 0x1140858b931262) (w 0x13545a68b3b8846 0x21925a6c94f0932 0x3116466894913d2 0x22cc426857b0b59)))) (q (q (q (w 0x8341448c45114a 0x2cec49889b10052 0x145a68b190216 0x135402284230a1a) (w 0x12ec25e894f0932 0x27ea5a6cb130932 0x233416683570e1e 0x24f44fdc32113ce)) (q (w 0x249435886e30552 0x2d3432486471156 0x126425d850d1626 0xbd43584b13803e) (w 0x82416d8e6e969b 0x26c41088029089a 0x1140858b931262 0x6b4146835e98bb))) (q (q (w 0xcd419d82db0f26 0x11342d28e6f0336 0x1d2c709877b088a 0x1458c810b0ea6) (w 0x253c24c84d5008a 0xc7c4234c738a2e 0x211c4cc8848992f 0x35f45454ca9863e)) (q (w 0x1acc58c884d0692 0x1c2c6b883270e3a 0x32a445888b3105e 0x14342df838118e6) (w 0x1462e4c738a2e 0xa241ae4c5d89aa 0x24c44d88029041a 0x108c0028c2b0216)))))))))) (q (q (q (q (q (w 0x253c24c84d5008a 0x1c2c6bd4d7d8a2e 0x22cc453882f1af7 0x2cec62e8d7d1162) (w 0x13544a7800518e6 0x143c211850d0932 0x24c41044b3b8a2e 0xb4c16c81a9182e)) (q (w 0x3c419582a9017a 0x24f442086b10dbe 0x2cec32486471156 0x108c0228b130a2e) (w 0x253c25d84bd09aa 0xb4e17580050932 0x364289851b1ced 0x2c4e00e8c569263))) (q (q (w 0x2cee00e80250419 0x315e32486470d61 0x253a62ec6251b35 0x35f60678c739aea) (w 0xa2c3c94e0785a6 0x3856558820c8517 0x283a721c0cf05a9 0xdcc4868bd105b6)) (q (w 0x1143a8878306ee 0x39be4a7849909aa 0x101219bc705066d 0x1cc42268e898e06) (w 0xcd45074ea38e66 0x6ac4d885e117a2 0xaac08589a50362 0x108c4a784d5008a)))) (q (q (q (w 0x283e24c84bb097a 0x383a75cc6790c05 0xddc1b98bd11d2a 0xfb2761c0d50932) (w 0x39ba764c48f0c5e 0x39be24c84d507aa 0x283a76dc2490ca9 0x3bd64d28a0f835e)) (q (w 0xaac4d28c57141d 0x39aa507c0050932 0x3be61068ef7814a 0x91e002823f048e) (w 0xc3c19a87050e69 0x2edc226844f048e 0x143a587a31be6 0x6961bb81a49e03))) (q (q (w 0x6c452482bf1e02 0x91c15f4f038556 0xcd43c9808f0356 0x10745db8eaf0676) (w 0x1efc761838507f2 0x3743a587631b86 0xaac62b800501aa 0xcd45914f138932)) (q (w 0xaac0d585e09e2b 0x20844c68c829e37 0x1c0438e86db10b6 0x106478086b100c6) (w 0x8fc106820703c2 0xafc184830f0476 0x12e42868f151e36 0x67462b8f031e26))))) (q (q (q (w 0x1dec3d18b190556 0x3546e1874b0f96 0x1450780db01ba 0x253c24c84d5008a) (w 0x3c6a507c01f1c0e 0x8fc70a4f038362 0x3c6e55182d29c2b 0x24402d4f1d820a)) (q (w 0x5e40a080871012 0x12e4413850d02ea 0x78478083d500c6 0x834103805d03b2) (w 0x211c0ce830f047e 0x3c0c15f830910ca 0x1f2c3bd87a31e2a 0x36c06e8dc30e96))) (q (q (w 0xaac0858ef5019e 0x283c703893d1632 0x41426a83a1008a 0x2bcc0028499129e) (w 0x111420e847680b7 0x12e42ce81991cde 0x1d4c28b8a870fb6 0x11462080051d36)) (w 0x253c05b849909aa 0x8ef 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,680116120023908415),(5,1805979735667294212),(7,1026937826452086931),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,235),(21,990895282651840645),(37,122060220211335),(40,57181517570055),(45,3407759286757302516320073828442153),(58,923348437818286213),(68,923334691171475592),(93,10404368998033204142103),(99,119989023840511190087385094),(116,6678478045741919027240),(118,9002970490152766840979),(125,15101313225),(127,139102516584605),(128,959376134184804486),(145,999917328266420359),(146,7896021713497137275014),(156,36874525164759746403885085),(158,10404369016175280226331),(159,1270082716897075218),(164,9224371956933029240979),(165,1031445275377049801),(168,837756402579759253),(169,129757943038121),(172,90717829898260),(185,579423041885830131666939723924),(187,4949492321115697447288962570092712),(190,66524010561558),(198,67103426624814251014062222),(200,7933032307332180639879),(208,1182075622925584638699550909830532008532656132),(209,1441853),(210,626434233611070915574023757865),(211,127008023060627),(220,3726494533608875917317),(221,10773132750418941878276),(222,10773348923201055662084),(223,10773348927599370608644),(241,4464575992130506661895),(244,10847144907794660253702),(263,123159597981865),(264,2150187984958800258232302042628102),(265,711654512695975969),(266,128104447385748),(267,6612323053149102333850735174090793),(277,3910984495092619116572),(280,1139548161256030396),(282,8191250672474398048391),(283,28412966877247168575610884),(291,9500652770470268365874115103216712745535425003524),(296,76473561155696537263022254),(302,1067474069576982676),(306,1648378493358686257),(308,30789681405967),(316,1148546562739396765),(318,1144045712428351662),(322,1148539962515513494),(323,128655008456849),(325,119687567112827634096349201),(329,127005338443912),(334,128655344148625),(338,468430992672546863),(356,66498779337645890406162580),(357,103366241058964),(361,3407744426338527382975780057587732),(362,16980025492),(363,11274756136),(377,33539064528934),(381,1040449725517078678),(384,1108003719927685270),(386,14429708436),(394,128655545450653),(397,1139539361270186141),(399,1026941673467609245),(404,139102986346669),(411,69825297080351),(421,77078097852481245260644511),(424,14295302277),(431,4464580466589988864036),(435,216060880781411),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(447,414377900129812485),(449,11953868506667541897220),(450,11953940561512800755716),(451,11953940565911115702276),(454,1040453574142902404),(461,954875284611965060),(462,1026932878649892996),(463,1026937276964839556),(473,12027664488512367419398),(474,12027736546106405347334),(475,12027736550504854511622),(483,122060220784775),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(489,3579091739247060246597),(492,110510986133639),(509,609136020754357694537387278470),(514,15053020595190753755202),(516,112709740839044),(517,9371954918370355814558),(518,31435797804511218035236869),(519,113809252466820),(521,16617216139469576827022732693669462020),(522,120406322233476),(523,67792777968065419576748815993490915332),(524,224307217989731),(564,9408911464059450671280),(571,172880724327408433924612508022570666336260),(579,8117490733720443977873),(586,117108055801989),(599,463926292795433001),(611,120960574849172),(615,140203437908145),(622,1031441426750709908),(625,122060220711062),(628,1013428127551529110),(633,52232909922324),(635,16980582646),(643,436899747228540957),(644,1108007568822427798),(655,2150165702038314504837535380291612),(675,76170628670473785577144476),(683,436893149621911583),(709,67792737405722999415309849591187800130),(711,1144037465621446814),(713,1071984270166769830),(721,1004356049392238624),(732,222108194734179),(734,15436906723),(740,83016886403110),(742,1035937876733272169),(744,1139547610291863733),(745,604185166959516967586600624276),(749,1062977070777794724),(752,1416241616446957777359287366143593590917480452),(762,1076488417469587590),(763,51682885648403),(766,125906229469331),(768,60480052568105),(800,3837377684775725842509),(805,441403896880578610),(806,262474724200294772173571432486),(807,262472305979671133941301526556),(808,12839366271998668406812),(810,200118431744044),(819,1135037413527748780),(824,1648378493358686254),(825,1648386740299874350),(834,136905639665701),(842,9003074085041039106244),(843,1148555359906750654),(846,18740564065546316900868137),(852,572008833883766822),(870,1022421581635739802),(876,120897230973367289347948574),(891,1139528917520589001),(894,2040040),(895,274854729019115366590001463342),(900,122106156801986368461291570),(911,139104060407996),(913,134152566751389),(927,140203706269886),(928,1035914782559625239),(929,3837377677628765970468),(930,1751936540138848260),(931,135802303979668),(932,1769950938648330244),(933,1787965337157812228),(934,9187541525778134745284),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,3984965149814021595204),(941,120958427046042),(948,3252503),(950,3350807),(951,3186971),(954,3350811),(959,3219749),(960,3252517),(962,3350821),(964,3252519),(966,3350823),(967,1769972931565568044),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,1842030525603495980),(978,3910984495092820459548),(980,3350845),(983,38085074311364760144543774),(985,3350847),(986,454914145604223053),(988,2150183033198643116711202311913476),(989,3285317),(990,3318085),(992,3187015),(994,3252551),(995,3285319),(996,3318087),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1001,218259904036963),(1002,125359158239381),(1003,139100369068205),(1004,262470492148165807733977137168),(1012,9076870067985376272585),(1014,1801509128435875898),(1015,1837537925454839866),(1016,80273342496875),(1017,756685010740740136),(1022,1744450652739645791215233223671812),(1023,1026900988382969956),(1026,900800198816596040),(1027,954843394345042004),(1028,138548264091780),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1036,114358941221000),(1037,981897982155816976),(1041,8275485592106981585138407568949314),(1048,70126147096801536703266948),(1049,139102919499976),(1057,140213118500505720982149428001946847985668),(1063,1044958822098567304),(1064,711649014467035166),(1072,31434690999862946835791879),(1076,74770951897138),(1077,1121517267924459668),(1078,1008886589873487968),(1079,1139538264174731440),(1080,139103322087612),(1081,16980222109),(1082,15101296845),(1083,1044928033423761544),(1084,140200484135007),(1085,1121518367436087446),(1086,9076798001593970114583),(1089,810728206269186100),(1097,1139536064815734952),(1102,32644834507256671550906388),(1110,1148557008704356511),(1114,125908377215123),(1115,3984965149812410720297),(1117,31435797858561011640344612),(1118,1139538264443338948),(1119,31435797858561011640344617),(1120,140204712960220),(1121,127008694149255),(1123,1026930674324283433),(1124,13490266278),(1125,17613609731753707957505723450309787652),(1126,16980025520),(1127,1031448024021803144),(1128,73752887527039391577047177),(1129,13490266262),(1130,1116972980930379896),(1132,1117012568181407864),(1134,125909182521477),(1141,9335083946570127753244),(1150,90552450311710188447025673156352498508494922596794372),(1158,5922721126019670882801484392628228),(1165,68916962887623398496911388),(1171,11732696745459447185438),(1176,2150165700526935801809428260470790),(1181,4746640986166338136201148935602228),(1183,9408947485158747136157),(1185,1040455222471213252),(1189,463922444504809545),(1190,463924093772251215),(1191,51682885672982),(1192,99517077889064),(1193,140203437580460),(1194,69825297276990),(1195,1148536116574019782),(1196,3800421132488487018504),(1197,3837386676579871277078),(1198,463922444504735766),(1199,9683563503006389360226721960173665888510165688338),(1200,140203706269907),(1201,8523422693281852891271),(1202,67624126316566),(1203,572008833883766806),(1204,8302039248048467902494),(1205,51682885394454),(1206,66524614664214),(1207,391847256200224799),(1208,1148557009039884501),(1209,50583374045204),(1210,1148539965200285846),(1211,1139534415078768836),(1212,1148557009039925461),(1213,69824827531295),(1214,1067469673342738564),(1215,9002970490153102114949),(1216,959382182841196677),(1217,130304208306228),(1218,130306355789908),(1219,16443154552),(1220,1139546511787262172),(1221,7932856639454627004456),(1222,128655679651999),(1223,495453140528439366),(1224,1148557009576755388),(1225,9408893446913168605343),(1226,1121530463473074302),(1227,51682885673030),(1228,140204712886453),(1229,138549069013015),(1230,54407196473381263413510174),(1231,1135017616814973060),(1232,9335151507164830122180),(1233,73753182891143743537709225),(1234,66524010545172),(1235,74357498236005668642955430),(1236,1108009217821393055),(1237,572017632124526614),(1238,9003024534998502449353),(1239,1148557009576886460),(1240,247610980104290664207699984388),(1241,1098999269653364757),(1242,2040009),(1243,81919253839900),(1244,25994340227052891329839108),(1245,128655344148649),(1246,954868135906754644),(1247,990909029768831124),(1248,1540265),(1249,15101296841),(1250,16712114228),(1251,139103590645948),(1252,139104663568468),(1253,138548465008692),(1254,139104663273524),(1255,1143996227424780340),(1256,262470492037476332793191841836),(1257,140203773083820),(1258,140204713042109),(1259,16712106199),(1260,139104663568436),(1261,12752224425),(1262,968384434159108228),(1263,1148547662922252463),(1264,9408979015856314253487),(1265,1139548159443902652),(1266,990909029500035205),(1267,139104999932085),(1268,17114202271),(1269,1108020212937572502),(1270,1139531666433941652),(1271,1148541610709139598),(1272,77078356106875737340190885),(1273,544983387828822047),(1274,16711868629),(1275,1139527817807241364),(1276,1044947826982305928),(1277,9335151508263737401522),(1278,139102986592444),(1279,139101979771037),(1280,959379434061930643),(1281,127554691563656),(1282,9150634525732254580777),(1283,139102985756733),(1284,47834460618772),(1285,6678527591384127406120),(1286,1013428126947205270),(1288,9335052421375286984858),(1289,1139541563179573424),(1290,46733808001044),(1291,17114800372),(1292,1144019321397502110),(1293,8560320698775009566884),(1294,1053966021823094981),(1295,9261373532570748764310),(1296,1556649),(1297,572008835561537558),(1298,1135017619163889796),(1299,118207634505758),(1300,1071967223843987592),(1301,110512261349512),(1302,16979984541),(1303,74357498235995219993215048),(1304,74357940935342691024781490),(1305,959379434061930644),(1306,110510986133649),(1307,1212425),(1308,12617900199),(1309,10067443733),(1310,9126993941),(1311,10537205893),(1312,9335097462319832473764),(1313,373831758179115028),(1314,1148557009711120606),(1315,262468981064678267941168398340),(1316,3800484173536414736420),(1317,1139539361270243502),(1318,32989107363876),(1319,1482925),(1320,572010484829143110),(1321,1139531116677685405),(1322,34088618991654),(1323,3837386693623106936873),(1324,31435797804513967284232230),(1325,436895898602479645),(1326,3726683702386955296809),(1327,12752126013),(1328,8781695134059420057773),(1329,130857454665901),(1330,140204578291884),(1331,128654672912541),(1332,454914145604223049),(1333,136905708339381),(1334,3394583746320766631956),(1335,76171108339870595208839340),(1336,8412616116498780954676),(1337,8634116660276118233255),(1338,4058752127206357925926),(1339,17114677429),(1340,9408830389920510238877),(1341,9187577555123835412648),(1342,8117414155483744444549),(1343,8560320698775009263749),(1344,436895898602676292),(1345,436895898602283028),(1346,9297861628023502684180),(1347,436900846605959197),(1348,122602056810528),(1349,1148557009711120574),(1350,139102516822173),(1351,30789882658838),(1352,117112082825397),(1353,999903581552361495),(1354,9371909852130196578344),(1355,9261364533069014925476),(1356,436896998315434013),(1357,936835043887792261),(1358,139102651064477),(1359,8117553784115361456276),(1360,68916889100670196758782021),(1361,1228821),(1362,1114135),(1363,3136216739298148761629),(1364,999886538451083406),(1365,81919790981202),(1366,572010485164269597),(1367,1108007568553975958),(1368,10067542025),(1369,13490266260),(1370,8191070527389523140750),(1371,995412079304810661),(1372,954849988260298775),(1373,1071984268556165296),(1374,1098996520874180756),(1375,486445941139071012),(1376,572023678968438815),(1377,130857454641328),(1378,631423777755100336306609701014),(1379,4058752127208035762198),(1380,15704998065),(1381,1148557008905740469),(1382,32989107363860),(1383,1013420430366113928),(1384,16712122581),(1385,16712106215),(1386,13429698115552707969092),(1387,16711868597),(1388,9076811512392852299974),(1389,1108009218089869510),(1390,1148546560659202196),(1391,9372062948129113825311),(1392,12685058222),(1393,9003038032051945513128),(1394,314470321470415540720478142508),(1395,3837386689776091471910),(1396,1139514620848177180),(1397,134152566751365),(1398,1556655),(1399,3800484189480675614761),(1400,139103322087625),(1401,466985),(1402,127008492937375),(1403,15101296721),(1404,414379000178581533),(1405,3394583760616297144391),(1406,15705014431),(1407,544992186539229222),(1408,123709488234655),(1409,68915412937760300121620500),(1410,15101313231),(1411,16712122420),(1412,15101255887),(1413,15101173917),(1414,123709756727453),(1415,463918595878494230),(1416,463918596079820822),(1417,3837174991453258162181),(1418,1144013269854789673),(1419,1144052858179797087),(1420,51682885672991),(1421,2040039),(1422,1228933),(1423,16711999717),(1424,12752117927),(1425,69825297104955),(1426,128655478218897),(1427,468430991934144519),(1428,75564874335441879278280861),(1429,4949452701291341344343972727504932),(1430,9003056068993060610221),(1431,8117414171977157157012),(1432,1035937873579024425),(1433,9335115476717939490980),(1434,1139536613766406320),(1435,9408879931166014644392),(1436,139105000005820),(1437,3837174995301750185989),(1438,15100272733),(1439,9076843046387410083975),(1440,463926292795432998),(1441,9408911461310067622054),(1442,124807187701924),(1443,887266306565939208),(1444,81919790997589),(1445,140204511650014),(1446,441397847553171506),(1447,118211795779765),(1448,16980385997),(1449,1013430327111630998),(1450,15839396015),(1451,1040457422433992870),(1452,3837283095438514528273),(1453,81367618961446),(1454,1540159),(1455,1135024760150466582),(1456,468430992873914404),(1457,454914145604149268),(1458,13490110599),(1459,1031423832416747653),(1460,544996034964398118),(1461,8560329696077853819015),(1462,117658348609669),(1463,66524480446484),(1464,1148553160883519665),(1465,959377233696587923),(1466,959359089606967336),(1467,128654673019039),(1468,139102516814029),(1469,15101296735),(1470,139103925936302),(1471,1135011022027219100),(1472,9076870068535266418886),(1473,609136323133309965396133789758),(1474,9002970490149545255045),(1475,1098995421160833157),(1476,16577634437),(1477,136351521906729),(1478,1148553159809417388),(1479,1067410293070250052),(1480,1135032463845400645),(1481,1159778963275878535142117317764360340099973126),(1482,936859236700594312),(1483,1013420430365892744),(1484,8486403092793753395252),(1485,1148547662855143593),(1486,119989355976491107170304004),(1487,9371972920119112179817),(1488,8412616104406569263134),(1489,8412670170691841892436),(1490,123709958095055),(1491,140202833838287),(1492,959382732328190084),(1493,990909028157669508),(1494,8412616116501197168692),(1495,1135032463845695593),(1496,9408879935012627415209),(1497,9003002017000365129797),(1498,860283745827127432),(1499,252563344724350999821138575364),(1500,1139539363887489192),(1501,743151119899574340),(1502,3136252770294392332308),(1503,2150190453584585897409895756611588),(1504,1148557009710989502),(1505,9335079442970970595496),(1506,12617908287),(1507,954849990944653375),(1508,69825498669118),(1509,1130538760830238870),(1510,140203236368585),(1511,463922444504834121),(1512,144294679154210597108698960016868626284550),(1513,34088618737683),(1514,8781695141207319584934),(1515,53332421550148),(1516,572010485097168925),(1517,572010485097603104),(1518,1148557007630352543),(1519,1148557008100319422),(1520,17114833145),(1521,77078171589914098054824056),(1522,1139544860908814523),(1523,140204712845471),(1524,887303695062114436),(1525,468430992672604201),(1526,69826371133471),(1527,13221675141),(1528,1148557009576632508),(1529,1148536116574019785),(1530,77078356169943726322843768),(1531,2039977),(1532,1108007568553951255),(1533,963883583378350217),(1534,252229069675085831),(1535,1144034165945630846),(1536,140200350449823),(1537,140200350310545),(1538,968387732626989206),(1539,9076870067985376362662),(1540,1148557009576493229),(1541,4021795574921199894572),(1542,3910970979345934680080),(1543,3984965149810598518789),(1544,1040453574143418569),(1545,200118431744049),(1546,25390246441303524251942918),(1547,58830852235300),(1548,30789614297110),(1549,252229070212161574),(1550,117111478722729),(1551,468430992672219143),(1552,468430992873758767),(1553,140204645933158),(1554,9335151479123860553876),(1555,486445941273698340),(1556,3837386691975651647561),(1557,12685058076),(1558,1135029716073299998),(1559,105007118958630),(1560,11732696752056516853790),(1561,1148545463832150192),(1562,486445941273698372),(1563,980480551227314684194674253890),(1564,140204713017525),(1565,468429892825489444),(1566,76473192211797418456637585),(1567,4021732513529488326700),(1568,8523702366),(1569,120958426792043),(1570,99517614506014),(1571,140203236507838),(1572,16443154516),(1573,1062977070911848623),(1574,1148544913740849353),(1575,9003002018100078477460),(1576,572024229395554336),(1577,108312969494662),(1578,9335165015761937146024),(1579,7181320242),(1580,1026940575633997924),(1581,1040449725718405270),(1582,1148544912062988454),(1583,105011884277854),(1584,468429892288651341),(1585,1783486482179801134),(1586,139649856028688),(1587,58830852235332),(1588,69826370846779),(1589,1022374296796299300),(1590,623995532539951397781544075412),(1591,1148557008905429173),(1592,70730204196258027646017668),(1593,81370169401429),(1594,33551602663459632861003820),(1595,8412697195593711370340),(1596,981902380337037398),(1597,9335169515514481582200),(1598,1148553160614985900),(1599,1819515279198765102),(1600,9408947493956988100806),(1601,12752224401),(1602,56631627472937),(1603,1148544912331448496),(1604,1148557009711087797),(1605,1040449725382860936),(1606,1117012568382709880),(1607,73752887671172173986431108),(1608,139103590383803),(1609,1144052854421200991),(1610,9335178529859219923118),(1611,9298185954823081623580),(1612,572010485164277791),(1613,8634058124478226407589),(1614,4949487368146208599243965603578004),(1615,140204444541150),(1616,9408947485157740609695),(1617,122408425186410819356295234),(1618,119688342092277903713206338),(1619,8228216247351033626654),(1620,8412706189046654681116),(1621,631425590996300850455075225772),(1622,1540241),(1623,9076870068535266394151),(1624,3984965149814424215629),(1625,73752592523266994566766726),(1626,968391031363379333),(1627,1040453574143320214),(1628,70126110207819738898301060),(1629,74357498236005667501834374),(1630,1044949476249747589),(1631,70126110207823587592184006),(1632,7674750867053080666247),(1633,140204712829133),(1634,140204444647656),(1635,604181540181999570305777287332),(1636,3837359659931050475552),(1637,70126110207819738898407560),(1638,1067478469435760772),(1639,574473697957081921931403395206),(1640,463901551300362247),(1641,2213861519564692922413),(1642,140202431144134),(1643,17114800359),(1644,1076486768202145926),(1645,1121524411594997800),(1646,50780714031842564631756829),(1647,1098995419684708530),(1648,62871669684270893469147278),(1649,123709957988553),(1650,123708951306399),(1651,67102983763327300746215558),(1652,13490094225),(1653,1121513419298078868),(1654,3837377684775725768740),(1655,7416406361532837953576),(1656,13490364549),(1657,756692158707171368),(1658,121501874036756),(1659,810740302977540228),(1660,139105000005852),(1661,139103590645979),(1662,64080447947945132453707920),(1663,64080447947945132453658647),(1664,17114800357),(1665,454910297112125460),(1666,1035941177416278153),(1667,609136020865038158979241525385),(1668,1044961021591658672),(1669,1139548161054679228),(1670,1035953266741813289),(1671,9933299845),(1672,118207433212039),(1673,950370032092782724),(1674,609136020496080754009288392838),(1675,74357719601440902302261449),(1676,13490184327),(1677,10671497351),(1678,1148545462221480112),(1679,14429520007),(1680,436896998315253782),(1681,4464575992129231691817),(1682,14429888659),(1683,1139547611298439336),(1684,9003074085041173471396),(1685,1212551),(1686,16712122597),(1687,1108003720128938134),(1688,130857722839121),(1689,140204712829085),(1690,136905171460325),(1691,130307765813436),(1692,2211040168855196347782115659120706),(1693,139104932896988),(1694,10810269458237556883522),(1695,71637415128354257066598598),(1696,1148538863406612520),(1697,1139540463198052540),(1698,1062977070509400240),(1699,125906632220841),(1700,1098999269653364869),(1701,1121517267790217349),(1702,1053945678710276255),(1703,9408884439714182586569),(1704,14295728309),(1705,1114133),(1706,2040037),(1707,140202632265903),(1708,544991084745760809),(1709,1031427680908943508),(1710,8781695141208057897161),(1711,423386197487042582),(1712,1139548161054572701),(1713,1148548761964372158),(1714,140202833731774),(1715,981901280825409620),(1716,1031427681311695017),(1717,16980025513),(1718,1040449725517054102),(1719,15053034108739421585474),(1720,139104060407965),(1721,16979927197),(1722,1212439),(1723,81369699598406),(1724,110512261218452),(1725,1148557008570122397),(1726,51682885672981),(1727,140201625632927),(1728,1139548161054703789),(1729,140204712960173),(1730,9408911461862038323398),(1731,123709957988497),(1732,544994935452770340),(1733,16980582615),(1734,92918800089233),(1735,1098995421161300116),(1736,8707908164912011411631),(1737,11342610565),(1738,1148544913002610895),(1739,463926291520102436),(1740,1121499673456427156),(1741,1148545463832068262),(1742,9408852908469007302810),(1743,67076786634805),(1744,2039913),(1745,1441855),(1746,9335097462319832539309),(1747,1108007568553951367),(1748,1031442526463713481),(1749,9335151507164830122148),(1750,1108003719927357575),(1751,16980287669),(1752,11342626951),(1753,8560329692229227577479),(1754,138003609215111),(1755,314468809833471633322033012780),(1756,1071986467646464175),(1757,1031445275242733749),(1758,887308094182588581),(1759,114362699776169),(1760,87046238103985947683291152),(1761,15089819494550180372486),(1762,549711270947250233615007760526),(1763,11812593831),(1764,127555094257828),(1765,8634089656273023344775),(1766,423386197889843222),(1767,1031442526463664276),(1768,140201759989950),(1769,1108007568822427783),(1770,544991083806138388),(1771,12147990678),(1772,84023517582451372263194642),(1773,9335178535359395365021),(1774,129757943029936),(1775,1062977070777794597),(1776,76473782561669116780339374),(1777,1062977069301235887),(1778,792726454291046533),(1779,436900846270406673),(1780,436900845800644625),(1781,3431477241615481241653),(1782,139104060465309),(1783,8265145769249180598430),(1784,391858251316477959),(1785,12027736547755672788998),(1786,954875284611965065),(1787,1148557009174192318),(1788,140203706007647),(1789,436900846605951005),(1790,572010484694507549),(1791,1148544913942175945),(1792,70126220951342272520454278),(1793,140204712976574),(1794,9261364524271848161428),(1796,1556541),(1797,9408979023553231306941),(1798,15101296847),(1799,572011034853392434),(1800,4685909891720273322016),(1801,123314344747336099095494722),(1802,371426745878137341447403544612),(1803,3911173669917139836969),(1804,463926290714894377),(1805,1783494729120989230),(1806,15053092659383337893938),(1807,454914145738465353),(1808,76473782561670207231377428),(1809,463901551300517910),(1810,139101979844796),(1811,626472924513729498758143181000),(1812,144296507045528899218114112860379381407750),(1813,3837386668882820194342),(1814,9408852905719624155286),(1815,4058752127208975425609),(1816,1144032512986611838),(1817,9371702663459204046949),(1818,954862087519248519),(1819,2555846082366163931527589801771038),(1820,9408839397120100843670),(1821,47832514215955),(1822,19949194611137382822494212),(1823,3837314627233714348040),(1824,10773348927599706152964),(1825,16980025365),(1826,1040455223679312073),(1827,436899746758762513),(1828,572004985190268959),(1829,1144031963700273247),(1830,8523538463),(1831,69826371084375),(1832,959376683940782227),(1833,81921736933429),(1834,2576128491667288936085707345477676),(1835,8634089656273022886021),(1836,53332622811168),(1837,1116979029250982008),(1838,252559716987521837668862312452),(1839,9371954918371362455710),(1840,262463237744553761983627837444),(1841,1135017066924613713),(1842,2150158272886700134584118252052486),(1843,628944875140655635248625090734),(1844,1071984268623061157),(1845,21763099804354644795244548),(1846,247607956756593339174915981316),(1848,572017632325853246),(1849,136905774579814),(1850,1008926177124515936),(1851,262470492037476332790507159556),(1852,128654673035421),(1853,4058752127205955125270),(1854,9335097462319765594288),(1855,626471413061271037147977580700),(1856,3726494533608876089364),(1857,1044931881915957381),(1858,9408979019155319259326),(1859,589330189420618157237992784041),(1860,123315119627687931564097602),(1861,67103316016415098771914884),(1862,16616688734915021052845882554951286790),(1863,299614134230816775455837233205),(1864,423386199232208969),(1865,572004986935435337),(1866,2028486098790218399601680219283477),(1867,3726512549656854413357),(1868,8560329705974398263431),(1869,19949194611138482535448580),(1870,119687567288493311217205314),(1871,17614096571487847391846150224063021060),(1872,120960574890117),(1873,1010197459362776192571587182654),(1874,86321730224261),(1875,1376313),(1876,609138438938087850119192182918),(1877,14295416979),(1878,4685936896272922566678),(1879,463904850238152745),(1880,13355778183),(1881,604186074354943536044875022504),(1882,4464580496827028414472),(1883,3800484173536414793769),(1884,9076838540037124907174),(1885,56629010014249),(1886,118211795378312),(1887,896324638145159302),(1888,896302647576952966),(1889,1416241614287347687134003805873288013120970758),(1890,1139534415213011140),(1891,3394583752918373408805),(1892,1031448023216472260),(1893,3505273226209220034598),(1894,299612623073587295913683386406),(1895,10773132750418941878293),(1896,468429893160902701),(1897,118208171507848),(1898,1044949476249747601),(1899,212949263467218831024366600196),(1900,31435871794169839217975337),(1901,200118431744061),(1902,122060220711071),(1903,257522056684579654858208354345),(1904,743126927623495700),(1905,3837386689776091471913),(1906,3726512549656854413353),(1907,1035941177416278159),(1908,810742502202318997),(1909,851211119455780884),(1910,572024229798355023),(1911,1643872141999194156),(1912,3837377684775725506565),(1913,2150098843603384418182525842767876),(1914,172883549119441163303707507466295126073364),(1915,108902321805420258307988355889296650059780),(1916,77829347495699244100640016923631533314846679149625348),(1917,3837377674879584247878),(1918,436895898468458528),(1919,262474118076930293647676858374),(1921,172881056005563541387194642255842402942980),(1922,103913849036853),(1923,544755279439118144215819878532),(1924,990909025943101573),(1925,139104060448925),(1926,15101313117),(1927,1108020213608800415),(1928,1013431967788212244),(1929,95042183341602974536952047325270167505209458851749894),(1930,8523595835),(1931,554003234286264358),(1932,3837283095438648746001),(1933,3407816231999109634801671508230185),(1934,3407744426338527382975780057587735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11343e7880104c9 0xb6c0f085150e66 0x2cec10484b917ae 0x11dc00e8027004a) (w 0x13544a7800505a6 0x99602d8c410932 0x11de4a6894b0f71 0x283e38282f10e61)) (q (w 0xc3c703c23f040d 0x11343384e6f85b6 0x3abc52a873303b6 0x3c5478182bf1cde) (w 0x370c3a588030f46 0xaac0858ef501ba 0x3104002826514b6 0x253c24c84d5008a))) (q (q (w 0xbb478d405b80b6 0x16e4a7810500b6 0x186c33a85bb1b09 0x1eec1d1838484cb) (w 0x14743ee87e10f22 0x1f3c2dc47bb8846 0x39be1d183a90fc3 0x82c03384750149)) (q (w 0x39bc3e7870880cf 0xa3414547098746 0x238c29b88348517 0x195c31785da9deb) (w 0x98473582089e03 0x143a587930516 0x19461fc86509e37 0x11d478fc0a1051d)))) (q (q (q (w 0x3bde77b820a9e43 0x12dc52b8651176d 0x370c3f180dd01b6 0x3bde0028ef69e47) (w 0x192a792c2011e3d 0x6c42118bd10b72 0x315c4d284bb097a 0x192e1d484990556)) (q (w 0x3c9e52a81f907bd 0x12ec25e84231361 0xfe432884129e53 0x3cae17a87ee8827) (w 0x6bc4d24f2d89e2 0x192c7944f2f81ba 0x3cbc3a884991baa 0x107c17c8f269e63))) (q (q (w 0x12dc278851d0fde 0x82a278c0db0fc6 0x6840ed8a5504c6 0xf541b984050e0e) (w 0x12640d584f10972 0x832278c3a30556 0xc3c25c823f07aa 0x13c415f82f51e5a)) (q (w 0x1ac406d82ab0932 0x12641558c571d2a 0x30ec76d44f18f46 0xddc5348edf116e) (w 0x1fe424c84f10362 0x3cc4797874b0ea6 0x1c1e175810b0226 0x104e3a987e30825))))) (q (q (q (q (w 0x3bda033c08500cd 0x19e033842b083e 0x1d7c3a987db04d2 0x143a487590e96) (w 0x3b7c04780669dbf 0x1d8c3af87530fb6 0x7843a487590e96 0x3c82033c005176e)) (q (w 0x107c78f4759810a 0x80404787590856 0x1d4c3ed80671c56 0x7843cf87630ebe) (w 0x1d2c3bd819d176e 0x9b40474067800a 0x3bdc7158f248403 0x12e44d8841d084e))) (q (q (w 0xaac0d5819d00ce 0x8040f0879f0ef6 0x36c2098bb71d5e 0x143a587630932) (w 0x8fc1798f1a80cf 0x19c10382bf04db 0x142098bb703c2 0x36c24c82ab18ae)) (q (w 0x3b7e0028ef880cf 0x3bde76f81fd1e3d 0x214187822905e6 0x6741be844f048e) (w 0xafc25c8bb71be6 0x19c0d88f231492 0x1d4c3e584990556 0x1e8c3cf877b0ebe)))) (q (q (q (w 0x1c1c06d80050e96 0x42c0028f2f1e62 0x19e17581130222 0x248c42d857b1325) (w 0x247a383c01f125a 0x1e7e49088a51332 0x200c5db86730c01 0xbe43584ef98ea6)) (q (w 0x3be278fc2dd1e37 0x22aa610cbb71842 0x19c78e4c439886 0x253c24c84d500b6) (w 0xc4618882fc80cf 0x21044928d7b1279 0xf4c25c4d7b9282 0x1c245a682c09df3))) (q (q (w 0x12647378bd1055e 0x3c761558c56969b 0x384c6e18b4d0979 0xe8c24c850f0a2a) (w 0x1478e8ef91e43 0xbb44a784d5008a 0x11dc2dc4ef98932 0xc3c17a8c570d62)) (q (w 0x1efc3de81ab0f52 0xabc1c282c10586 0x3cbc4d844778006 0x296c00284b708ee) (w 0x253c24c84d5008a 0x14542878ef905da 0x7e40518dc088ef 0x89c15f8a55010a)))))) (q (q (q (q (q (w 0x1ac43f78f2d05f2 0x113c2dc82ab0222 0x1d44176894d088a 0x2dc3a5877b0ebe) (w 0x1d7e00284d5008a 0x1fbc79682f90d39 0x1d7c2dc82ab0d62 0x1d446bd8e13129a)) (q (w 0x12f405b80dd1b86 0x1434287851508ee 0x13540228a5b000a 0x11de176894f0932) (w 0x3c0459c83271069 0x14ac2c48c768d3b 0xc1c0ba818b0572 0xc9c1ac8ac90286))) (q (q (w 0x24b441e885b0e16 0x10742ce4307803e 0x12e405b80dd1362 0x11400284770976) (w 0x3be44a7849909aa 0x22c223bc05b00ce 0x1d7e45988a71182 0xa243af8c2b06b9)) (q (w 0x8dc00e8025041a 0x145c286847705a6 0x2536175805b00ce 0x39aa63bc9e70ebd) (w 0x107447e859f0332 0xf4c00289b107f2 0x13540138045046e 0x12644a780b70972)))) (q (q (q (w 0x253423b82d300ce 0x1e8c18743d385d6 0x92415782ad0e96 0x227416182c70702) (w 0x296c1768005097a 0x3b6c45f42ad8362 0x1fe428a84b7116e 0x11415680051b86)) (q (w 0xbb424c84d5129e 0x26c006808a88ef 0x8e40a1818702e2 0x3004439829f052e) (w 0x317442e883f0692 0xd2470147a3803e 0x2536473885311fb 0xd7e1af82f30515))) (q (q (w 0x2a7a3d1c7a31299 0x219c4398bff0a56 0x24d23d1c7a31092 0x1e8c4a48b9118ba) (w 0x66c04f835f03b2 0x37cc18484430b3e 0x44452482bf176e 0x4142df805b0556)) (q (w 0x1f2c06783a114b6 0x143a5877b1b86 0x11415680dd01aa 0x6c460b84d5129e) (w 0x19c23b84b914d2 0x27e1e9849905da 0x44416d80bb0621 0x1fd43fc876f0f52))))) (q (q (q (q (w 0x9041308c13187e 0x303c10486ad0d4a 0x74012840d1de2 0x143c28a8517046e) (w 0x27c16983d300ce 0x23f442640bb929e 0x308475a42619152 0x6642228df31cd6)) (q (w 0x1d4c3e585a10b3a 0x29a425c8381046e 0x19c02d80050176 0x27c16980b707a6) (w 0x253c24c84d5008a 0xeac5a6405b85d6 0xc247708b3280cf 0x2f4204fc657138e))) (q (q (w 0x370a05dc3730756 0x2ec20284d9021e 0x157406a849906e6 0x14dc4e142378ac6) (w 0xb4e0208860855b 0x1364021803f0411 0x440e842d385a6 0x16bc196870d08fa)) (q (w 0x195c4e38b3319f2 0x3ec4728ef5106a 0xc9c4e34311803e 0x177c0198cf6865b) (w 0xf4e02e820a86bf 0x10360d5830d058d 0x1f7426c810b0e89 0x11de211851d0f76)))) (q (q (q (w 0x16e23b7c10b017d 0x76c35884510be6 0x6843f6864b080a 0x1d4479487531e06) (w 0xc2c0b0876f0016 0x13cc6f88c571e5e 0x12f421182ab0582 0x26940d584990976)) (q (w 0x42c26c416185da 0x3a743dc874b00ce 0x58423b854f0aa2 0x12ec25e84f30846) (w 0xaac6f88c571e5e 0x2eda033c2ed0932 0x11de170816183c2 0x4442b1823709b2))) (q (q (w 0x192e06a82ab0932 0x3abc2f9826f0ce5 0x3a542dc87a383c2 0xff427a84170d62) (w 0x12641558c570802 0xbe43f744019006 0x29542f984190d62 0x3cac35842f98556)) (q (w 0x7840fc8419057e 0x114420983dd05f2 0xaac2b4844b088e 0x36c20082f98fd6) (w 0x192c06a87511b86 0x100624c82ab18ae 0x178419a870505f9 0x104e15581ab057a))))))) (q (q (q (q (q (q (w 0x784757872b0be5 0x894047824689eb 0x106435882f5061e 0x104c15f87bb89ea) (w 0x4ec2028373083a 0x1004789855b0ac2 0xaac62b864b033a 0x1ddc6e180db0932)) (q (w 0x2c3b987450f42 0x1406a87490ec2 0xb8427881608803 0x126417c811109b2) (w 0x1d2c6e180db0556 0x1ca470e416181aa 0xbe617082df03c2 0xbe426983d70f75))) (q (q (w 0x67409d8413057e 0x194420f81610aca 0x100425c84ef0a3a 0x370c3f180db18ae) (w 0x1dcc3a287a10eee 0x3543a487610016 0x37c4797805b00ce 0x1417684990556)) (q (w 0x1006269847682c3 0x216c4968349060d 0x1a5a183c1050d3a 0x266c49a83490cea) (w 0xafc0d483071292 0x1ac438087ef05ea 0x13643d182ab0832 0x12e41b883730802)))) (q (q (q (w 0x152c74e8e130836 0x5842a9854f0aa2 0x3546e1874b1006 0x1403380cf01b6) (w 0x37c462b8f2f00b6 0x19e17684990556 0x21476f81fd0eb1 0x1e6c3ae8475048e)) (q (w 0x245a0b0c0050e8a 0x1bb438e883f0a6e 0x7f6385873d0d66 0x6c40ed808f02c1) (w 0xddc1be87490ec2 0x143a28777033a 0x6c41368a58811f 0x5843ed808e82c3))) (q (q (w 0x12641558c5706ee 0x91c0428ef6811f 0x76c047844708a6 0xdf4325819d02c2) (w 0x12641558c5706ee 0x1d746e180db0362 0x3543a2879b0eee 0x13bc28e4085800a)) (q (w 0x21425c408f9876 0x36c0d88499011e 0x2160028dc30fc6 0x153c74e8e130f69) (w 0x3546e1874b010a 0x19c0d889a5057e 0xaac7978c571be2 0xbb402d80050932))))) (q (q (q (q (w 0x16ec33a8c0680cf 0x1841ed40858dda 0x7842f9408f8756 0x4dc08480be82c3) (w 0xe143de8782817f 0xfc02183dd121a 0x4225844709b2 0x243402184d88213)) (q (w 0x1ee43c183ab00c2 0x4de00081090f9e 0x390426c83b1042d 0x24c4169808f021e) (w 0x1e0c3e180d301b2 0x12643e787950c9e 0x4dc73b410f896e 0x175a123c55d0ac6))) (q (q (w 0x34c498426d8d8a 0x91c15980be860f 0x10063348160817f 0x2292209c7290d61) (w 0x14342a484478b5a 0xed2229c4990976 0x1f0c00183791726 0x4dc3278795017e)) (q (w 0x15942b184d91886 0x108c28684f30222 0xbac24c84bb097a 0x96c67c87068007) (w 0x1b7c385871d0e32 0x2fc67c8914817f 0x186c2eb40bf8e16 0x24dc2dd865708eb)))) (q (q (q (w 0x2fe36f80bf125a 0x2fa23bc10b17a5 0x38dc225845102c2 0x11da05fc0051886) (w 0x1362209c2b30826 0x8410483b505b2 0x1ac43a9802906f2 0x158424c85b90826)) (q (w 0xa4010820888a3 0x279a278ce3b0ea6 0x13c40f084510e02 0x1f3c3ca84050f86) (w 0x15840028499026e 0x315c15489fa8a3b 0x114c36f80bf0a3a 0x108c1b8850d09e6))) (q (q (w 0xbac24c84bb097a 0x2fe00f80050006 0x27bc1ab827715c1 0x13640828c450692) (w 0x24f44a48e370896 0x5a213bc91f10ca 0x83411f828d033e 0x395401480210046)) (q (w 0x104c382813f0ea6 0x76c0f085b908a2 0x1de43e1877309e2 0x1f3c3ca87cd080a) (w 0x4dc13b85610c9e 0xc05f893d1162 0x12ec25e84f30846 0xe17580050932)))))) (q (q (q (q (q (w 0x229c45980851151 0x9c05d8bb68047 0x5a600e83de817f 0x227c2d884791275) (w 0x148c41780d30176 0x22ac2d685330a6e 0xc9c417419f803e 0x43c38e851b051b)) (q (w 0x1c2c0cf84b90a1a 0x22ac45388b30db6 0x67e0028499114a 0x2e423b83330e11) (w 0x158c2b282470f72 0x9c08884d90aba 0x7c56e8356848f 0x67a229c32108a3))) (q (q (w 0x126408884d905aa 0x15942b1855d05d6 0x67e2a48003019e 0x91c1b98ec911dd) (w 0x44426c83a106e2 0x24ac49e849905d6 0x146c6158450848f 0x2c5c12384b9021e)) (q (w 0x67c49e88b1123e 0x13440bd85630aba 0x33c17580050932 0x104486410f8006) (w 0x1362123c1df033f 0x1d2408981df033e 0x198c0e8419f8efe 0x1f040f083b488a3)))) (q (q (q (w 0x1e143db824709e2 0xff42018417070a 0x1ab4617873e8807 0x7840b085f10cd2) (w 0x76416a8022882f 0xf543a2877d121a 0x1f942b484030756 0x8e0028499033e)) (q (w 0x7f437683211151 0xb5445941fd9782 0x11dc19881fc8a3b 0x9c2a4802301a6) (w 0x1b62011c0cf0a3a 0x2c3c71d800b0806 0x134c01181e10762 0x8e01380050932))) (q (q (w 0x8c20b845304c1 0x8e067851d0a92 0x2dc4d88ab11c7d 0x112c08484d9020a) (w 0x1424c802307f2 0x11d2011c027019e 0x260c36d81098b76 0x254a0fec8a71152)) (q (w 0x7c11c4261803e 0x100e00f8a1c8473 0x27c2229c01f1319 0x7c5334475803e) (w 0x192e00f8a6e8b73 0xc5218dc01f0635 0x7c5654315803e 0x1b6600f8afc8d3b))))) (q (q (q (q (w 0x2c92383c01f1325 0x7c5bb4759803e 0x1dde00f8b7c8ebb 0xd2a3bcc01f1495) (w 0x7c008434b803e 0x1e6e00f8bb88023 0xa72128c01f04a1 0x7c00a429d803e)) (q (w 0x5e00f8016802b 0x2dc23d0c01f1879 0x7c64a47a3803e 0x1ede00f8c9c8f6b) (w 0x32223dcc01f18f9 0x7c14347bb803e 0x1ef600f8ac8850f 0x31ba3e0c01f14ed))) (q (q (w 0x7c26747db803e 0x1f7600f8c70899f 0x378213cc01f04f1 0x7c4dd47ed803e) (w 0x23f600f8dca90c3 0x5ca498c01f1cad 0x7c6a64173803e 0x253600f8c9a9277)) (q (w 0x39e24a9c01f1955 0x7c743498d803e 0x26c600f8a729327 0x303200fc01f1c15) (w 0x1e0460c828b047a 0xb4c12382170562 0x1f0c05f80bb1be2 0x91e0138499033e)))) (q (q (q (w 0xdc406782d503f9 0x12e42868c7683fb 0x126428e80230e16 0xc067810f05d6) (w 0x8e0fa805b00ce 0x193c71e841f02d1 0x23e002808f060e 0x16c0338e430005)) (q (w 0x1434223816983ea 0x19c2a484990972 0x30924ddc1f500b6 0xaa416c82070352) (w 0x7f44dd49f18dbe 0x7d402d80670006 0xdcc07d889e83fb 0x5a445288ab080a))) (q (q (w 0x19c2a4800509e2 0x16c01185610ab6 0xbac0fe81e1164e 0xb54455416983ea) (w 0x12e45898e3d060e 0x78471d8b2702d2 0x33c011856103fa 0x19c02d84990006)) (q (w 0x8e0fa82eb000a 0x1ac20b4c2b11e3d 0x5a43f7828b13e2 0x1d2c3a9890d1cd6) (w 0x7f600287450efa 0x664735828f0419 0x89c17a81bf02d6 0xb6435887ef027e)))))))) (q (q (q (q (q (q (q (w 0x1dcc3a981fd03b6 0x143a2877d0016 0x101426c8373084e 0x38f43a980bf0832) (w 0x152c2a8854f0aa6 0x12dc067805b0046 0xbac013819f0f3a 0x12640fa800500ce)) (q (w 0x44c12384d8817f 0x140338499017e 0x8c2a5854f05d6 0x250205fc1f500b6) (w 0x154405f89250d3a 0x2fe0fa805b0046 0x213445988ad1151 0x5ae61886b0827f))) (q (q (w 0x1f0c3e583670f66 0x39bc78d8708833f 0x76c0cf83b506e6 0x38ec23b84d918ae) (w 0x2fc003810b0172 0x140338499027e 0x153c2a982eb0a92 0x16c011854b0aa2)) (q (w 0x391c73540bf83ea 0x153c202841d06e6 0x12dc02d80230a96 0x1df448684f11c7a) (w 0x1471d8b270e8a 0xbac01381e100ce 0x2e4c0b0419f83ea 0x2c9c0cf83ff0c8a)))) (q (q (q (w 0x1405f81e11c76 0x23ac48d40bf85d6 0x38ec58980de833f 0x7840cf813e837f) (w 0x1e443b281bf033f 0x143428b85151886 0x19c24c80bf0972 0x154c1758549000a)) (q (w 0x8c2a585510a9e 0x13c205fc1f500b6 0x310c09b8e13033e 0x12f428685170a2a) (w 0x19c24c80bf0976 0x154c1758549000a 0x8c2a585510a9e 0x11da011c1f500b6))) (q (q (w 0x1d4c0ed80b902d6 0x2fe3d9802709e2 0x22c40b5c7c11291 0x16c2a8802300ce) (w 0xfc486419f83ea 0x390410b84d90086 0xed426c41bf85a6 0xd5c3418ae083fb)) (q (w 0x104a123c3490e7e 0x10143e887530fa6 0x25242ad8561026e 0x22c449a8865048e) (w 0x140338499127a 0x8c0fa805b0a92 0x2fa09bc02705d6 0x1dfc1b387c7037e))))) (q (q (q (q (w 0x15a43f287e70fd6 0x45c40440bf804e 0x33c4695812d0517 0x1c9458b88b111de) (w 0xfe41fe8373017e 0x16c24c84d1026e 0x8c0fa800500ce 0x43c175819f019e)) (q (w 0x67c0fa806700b6 0x21941238948817f 0x23c0df4137926a 0x1f1406980d9060e) (w 0x10143e8864f0f0a 0x12e4277800500ce 0x23e0fa805b0932 0x954045829d1275))) (q (q (w 0x5e416581430066 0x211c4588c2b0eb6 0x2194047841b0a36 0x33c01181f500ce) (w 0x2fc25c850d033e 0x22c2047c49905d6 0x23c1fc856104ee 0x67c011800500ce)) (q (w 0x126405f84b909de 0x19c08781f500b6 0x24f40fa805b033e 0xa24103408f8046) (w 0x28dc48640bf8352 0x2c4c59387450efa 0x23c17581e11c76 0x7d40028067019e)))) (q (q (q (w 0x43e0088882811f 0x145c0cfcc2b06ad 0x154c43283490976 0x126445889490006) (w 0x8c0fa806700b6 0x15440014023811e 0x19c02d808f0046 0x3ec538400383ea)) (q (w 0x23e338872e8047 0x36dc4e883331c6d 0x42c42181fc837f 0x98c3cb41fd800e) (w 0xac417181ad042e 0x77c16981e309b2 0x7f43a581131be2 0x152c74e87cf0f8a))) (q (q (w 0x22c20fec2eb0a9e 0x156c0cf813f827e 0xcc422582110aba 0x11dc06984d903c2) (w 0x1264003810b1c76 0x67e1758549000a 0x7840b489271d99 0x91e17585b70c02)) (q (w 0x91c09f879b026d 0x16fc2a481f50932 0x158c2ae87d0826f 0xdf400287ad026e) (w 0x15743d5813684ab 0x85c13181bf0f1e 0xac417181ad0896 0x77c16981e309b2)))))) (q (q (q (q (q (w 0x1f143a581131be2 0x7f40cf82eb04aa 0x12e41be80050702 0xc24c84bb14d2) (w 0x4de0fa805b00ce 0xb8c0d6833b1ca9 0x37c40ef82d30562 0x1f443a581bf8226)) (q (w 0x67c09b855b0ac2 0x29a425c838106fa 0x16c24c82eb0976 0xc0fa800500ce) (w 0x67e6788808826f 0x4fa0fec77706ad 0x384c3d982471952 0x154c2a785510a2e))) (q (q (w 0x152400280670932 0x16c09b850d0b7e 0x12f209fc00303ea 0x2dec02d4217860e) (w 0x4dc286813f0f3e 0x67a123c1f500ce 0x2a845c881170236 0x12f40df8306833f)) (q (w 0xc7c423851b033e 0x1424c84d1162e 0xbac09b850d0b7e 0x91c2b087250006) (w 0x16fc44981f500b6 0x7d409b850d0006 0x14342a48067088e 0x7d402d813f026e)))) (q (q (q (w 0x4de00b880880b7 0x4400b8015101d 0x67e2df879a827f 0x7d403388ab0006) (w 0xd5a001c05b127a 0x9e4416405b95c2 0x19e425887f01b6 0x6fe15582e91be1)) (q (w 0x27a45598a6910a5 0x126403380cf0546 0x25cc3e085490006 0x91e0df8dc280cf) (w 0x9561518a4f0eb9 0x33c5598a6911e1 0x25cc00188990932 0x982033c06704ef))) (q (q (w 0x9e61ad835d063a 0x2b84147c26106ad 0x9e613c82910532 0x98216cc003112d) (w 0xbd61ad835d0646 0x36c41d83078546 0x12e218fc8a512e6 0x20d2011c4990046)) (q (w 0x263401180db14d2 0xd1c15185bf0932 0x2acc18f82a306b6 0x154c2a48973019e) (w 0x9dc03387c105b2 0x20431e884e8047 0x5c00a810e80cf 0xd7414c8260821f))))) (q (q (q (q (w 0x196c2ec427786ae 0x1a2434685d685b3 0x1afc33e83151802 0xd2449f873f0d66) (w 0x222c07d8884863f 0xc7c4258553046e 0x20b41b880050a92 0x1f0411bc87f01b6)) (q (w 0x226444684bb0972 0xc7e01180030932 0x86c5cd806d03e5 0x71432d83678446) (w 0xa8c453863104c2 0x18c41b343fd868e 0x98441e81c50cb6 0x36c1a382a3062a))) (q (q (w 0xa8c1ae835b07fa 0xd9e011831f0f82 0x18c40e2865b0bb5 0x7246e48ae087fb) (w 0xba44b7886687ff 0x22cc06d88490b72 0xd6c1ae833107fe 0x104e49682a30c62)) (q (w 0x104a223c34506b5 0x25cc18f802306ce 0xe6c03b82228047 0x6fc6e18822863f) (w 0x370c16a887e86cf 0x263c1be83b1080a 0x1bb433484b9111e 0x212c1a48bc10e7e)))) (q (q (q (w 0x142a480030932 0x33c2a5854f0aa6 0x11d415a88608827 0x1b7c19082cb059e) (w 0x9dc18b8860856b 0xd9c225c84d13d2 0x12640678413056a 0x153c2a98023000a)) (q (w 0x1f6c4ed42b58a96 0xad615a897286cf 0x104e00880170fe5 0x16c4291847911fa) (w 0x29a444285ad15e2 0x11d600184991116 0xc5c130886106b5 0xd9a13bc277064a))) (q (q (w 0x9dc23a43678642 0xad62a48023056a 0x12e406782d5046d 0xc24c888d0976) (w 0x8de15a802304ee 0xadc08d81c71015 0xad6167812d0596 0x226436f83211692)) (q (w 0x6fc3a544758006 0x126425c837d1d3a 0x157606a80dd000a 0x158e49d81c50445) (w 0xb7c41482010145 0x107408282890542 0x20431b81290ac6 0xdcc213806911e2))))))) (q (q (q (q (q (q (w 0x1d2420287570ec2 0xaac0df8dc30e8a 0x157449684b905d2 0x37406a8849064e) (w 0x1424c80cf01b6 0x153c2a980031132 0x392c23a88b30a96 0x2182034c97309a2)) (q (w 0x28b41ab81750606 0x36c42483270a6e 0x28e49080cf0a3a 0x8dc44c80690976) (w 0x8e01180030932 0x63a034c34d1aad 0x26608d80991b8a 0x4da11bc499048d))) (q (q (w 0x7a209bc011002a 0x2045cb42478bd2 0x44c1d584d8869b 0x14340018d40884f) (w 0x22c223ac2790046 0xc43f851d84ee 0x4f43b7447588ea 0x12f4014874b08ee)) (q (w 0x6fc15582370586 0x4f63ba849905d2 0x384c28a855d8fa2 0x154c28b80050a9e) (w 0x11d623a802309de 0x12f22b1c277108d 0x15a421187eb1b86 0x1f7a2b4c4ef1c6e)))) (q (q (q (w 0x15a432887e3027a 0x15a624c81bf09de 0x19464458277123d 0x8a23ac00308ea) (w 0x11d623a85491e1a 0x23c2123c2470d61 0x3c415a469d91a6 0x4f445986df0656)) (q (w 0x145470988491d3a 0x154c2a78e4b0a2e 0x226401184ef09a2 0x11d44a488db0006) (w 0xc6b58898827b 0xd5a15ac4751292 0x25bc19880a31dd6 0xc2436c44ef8556))) (q (q (w 0x15a406d82c10a9f 0xba415584ef10ce 0x252409e82b51166 0x8c23a889911b6) (w 0xddc79040238006 0xad635d8b28827b 0x126423acaa30975 0x2a2c231858c89df)) (q (w 0x41427745699782 0x1a245454709929e 0x35c41ac89910d66 0x145c44b882d064e) (w 0x212c1a484ef0a1a 0xc4a781050222 0x3cb435844ef8046 0x3ca42e0c7530b82))))) (q (q (q (q (w 0x26945b784bd0052 0xf440408129019e 0x38a23adc2ab000a 0x23bc79083a3027a) (w 0x375c45882e90eb6 0x44c13b84d5108e 0x12644a781050216 0x13bc3848517000a)) (q (w 0x6e42e0413d8046 0x13be25e82c30582 0x4400b80150031 0xd24142805a8b83) (w 0x414088884b0af6 0xc445887f129e 0x5ce0a0817280b7 0x8c09e827900b5))) (q (q (w 0x4f4011805b0a3a 0x123c31e86a080b7 0xe8c05d82168e13 0x3ca210bc5130932) (w 0xc328475b8052 0xb0c277875a8ca3 0x19423adc4bd0976 0x14d400a413d827a)) (q (w 0xa74127809b02f2 0x50c0a283590472 0x62c39f8467062a 0x15ec1a489ef050a) (w 0x158a04dc84b105a 0x414088809b060e 0xc06780db129e 0x26e09e805b0046)))) (q (q (q (w 0xa412184ef1cd9 0x269416084bb097a 0xaac0df894f0216 0xc24c809b05d2) (w 0x16e002805b0046 0x212204dc0150825 0x954433413d8a2e 0x8c459894f0222)) (q (w 0x93e02d80031132 0x1d6c26a84ef1e41 0xaac0df810b0976 0x41409680cf05d2) (w 0x8c24c8921129e 0xa76127805b11b6 0xa412183771cd9 0x42c4d282c1097a))) (q (q (w 0x28c17482ab037e 0x253c082869d1292 0x1264127829d0b2a 0x236c00188990046) (w 0x1594425402380b6 0x4143f9894f022e 0x33c0968cf11a56 0x282a02dc00310fe)) (q (w 0x4a4391807900de 0x20b408286df01e2 0x154428b894f112e 0x28e00184990976) (w 0x15244a7810519dd 0x28c4458cf11e22 0x16e001887f00b6 0x38ec23b826703d1)))))) (q (q (q (q (q (w 0x33c16a88968147 0x2c3c051424f8006 0x1e2c21387530216 0x22042ad87cf080a) (w 0x3c416a429d85ae 0x85c4a8882c860f 0x253c26a80450216 0x12ec2118379053a)) (q (w 0x2214749824f097a 0x1264440887f00b6 0x220a02dc0230006 0xcec123424f8182) (w 0x91e16f82e10e52 0x2c5a14ec8610441 0x1c942688d6b04aa 0x218411144138046))) (q (q (w 0x119e0e48d470c6e 0x5ca209c41300b5 0xa642294173822e 0x1d72277c35706ba) (w 0x13bc192831710c2 0x104c42688b10ac7 0x104e02d80230aca 0x36c4404457b98e6)) (q (w 0x19466b5894f020a 0x7ae0f5806d0431 0x15ec07280f50ca1 0x75a209c41300b6) (w 0x15ee10c82210c62 0x229c4c186310d35 0x158c4bd884c8ca3 0x8c02d84131162)))) (q (q (q (w 0x104e13581e880b7 0xde425e801d07b5 0x1d6e1bc8e9e8d3b 0x19023b0c4191c1d) (w 0x15e4087476f8b6e 0xa8c2dc47738ade 0x195c36d826c8eeb 0x20d2136ccf90c62)) (q (w 0x3a5a3bfc8ef1ae6 0x35bc35884191d1e 0x99c39483350f1e 0xb8416f87870f1a) (w 0x126426983a9048e 0x158400282ab05d2 0x101420f83d68833 0x1a7408587530eb6))) (q (q (w 0x6fc001841909b2 0x156c02d80050932 0xed220cc0230ac2 0x1ca43e486b10bd2) (w 0x91c17082df0f16 0x22a123c56109a6 0x5e451d8d8d00ee 0x20d4785832704ba)) (q (w 0x193c6bc841b11de 0x165428680cf01b6 0x108c0148e768117 0x22c1dac4bd0586) (w 0x91c26c81050216 0xc2ad85610832 0x12640df82ab05d2 0x22e02d8023000a))))) (q (q (q (q (w 0x3a8c727833b0ce1 0x193e40180050c9e 0x104e52a84130e65 0x29434ec23f19a5) (w 0xcec19a82010f26 0x10ac1ef80650826 0x1e1c0ce864f083e 0x1d243b1877b0eae)) (q (w 0x37411b874b0e8a 0x2b041558003097a 0x85c01183a91d26 0x42c24c81bf132e) (w 0x1402d82e9129e 0x1d6c3a9876080cb 0x194052c37906ee 0xaac0118e930752))) (q (q (w 0x265c0028499037e 0x19602d894f0216 0x35e441a877510a5 0x67625e80cf01b6) (w 0x1d2c3c9833b1d45 0x283c01482430ea6 0x108c6f582c30403 0x42c032819d096e)) (q (w 0x22c4cb894f020a 0x12640df82ab05d2 0x16c0118ac1000a 0x28ec1da408b8b2a) (w 0x1364082810b0102 0x158420c88e3048e 0xba400185510ab6 0x1424c81bf0556)))) (q (q (q (w 0x22e045805b0046 0x384c28a850f0ab9 0x6fc749821700ca 0x8c56080050932) (w 0x16c4a7810b132e 0xb04211820080cb 0x1415584bd0586 0x4140858aa3033b)) (q (w 0xba40458997129e 0x16c0118499037e 0x1d6c1238d768117 0xba4001855b0ac2) (w 0x33c25c80230556 0x12ec06a8005037e 0x80602d84990116 0xe1420285b71c1d))) (q (q (w 0x1674222841d1be6 0x12ec1008d7c842f 0x222a045c4990116 0xc0118551167a) (w 0xdf418842018116 0x1d6c20288970836 0xdc406a80db046e 0x222c10084b90976)) (q (w 0x15242a8855b0ac2 0x12640df82bb0006 0x22c02d8023000a 0xf6401587f28403) (w 0x225c19381750282 0x221406780db105a 0x6fc2868065033a 0x42c08289970932))))))))) (q (q (q (q (q (q (q (q (w 0x212c1748201129e 0xc02d80231582 0x97478340658116 0x3c2c29b8af10056) (w 0x222a015c327146a 0x221444b802b042e 0x3b0c41687bf0f96 0x33c06d80dd046e)) (q (w 0x41403284b90976 0x22c1008997129e 0x12640df82ab0006 0x8e02d8023000a) (w 0x217a015c7bd06b1 0x8c4488e4d04aa 0x16e01188ab0006 0x22ac00182791121))) (q (q (w 0xe011805b1282 0x191c24c86491b3d 0x3312001c0230006 0x37f400c40238daa) (w 0x1965fd822080b7 0x17ea045c1c51481 0x1741ed419d8cf2 0x8062838862837f)) (q (w 0x2e9210bc4930b65 0x19fc34f42478af2 0xc6b5894484ab 0x195c31885d884bb) (w 0x2d14520823884f3 0x88c13987791ad2 0x114c1ab421f843e 0x9765fb825c8623)))) (q (q (q (w 0xe1603b806d1011 0x87a1daceb1079d 0xe44be421f8392 0x22ba01cc5dd0bb2) (w 0x97612e800317ee 0x8d21ecc25306b9 0x9ac338405780ae 0xd2e650834a846b)) (q (w 0x19c1a6848f0805 0x1dc036836e80cf 0x17f4318821f04f2 0x2db45f7421f8392) (w 0x19641c585da84f3 0x104e27d8542869b 0xe66ad8b450071 0x1c3c11c89b10339))) (q (q (w 0x14cc08744198d8a 0x198c229442b8a46 0xa2a222c71b06ae 0x11541e7428b8236) (w 0x164a249c3f307ee 0xeac73b455d8cd2 0x1acc35f85dc8ac3 0x193e1848bc48bfb)) (q (w 0x1d5e17082670f5d 0x24723b0c97b10c5 0x25123b1c8ed00ce 0x121435147878006) (w 0xddc0df81308f3b 0x1e7e58881050752 0x39da3c3cbf70f0d 0x39823d5c3b1075e))))) (q (q (q (q (w 0xe842ae47ad83ce 0x3ca401484bc8abb 0x25405847af8586 0x148c29988d88f67) (w 0x1f2622c88d88f8f 0x158c13b8adf10c5 0x1f7e23583d68fa7 0x16b4672852311b1)) (q (w 0x13623f1c8ed15e2 0x2bc447643b18762 0x15bc46c47e5923a 0x1f8c48e47e799ca) (w 0x5e618481788fc7 0x23b43f187e50fcd 0x2c6443147e3923a 0x1e1c3e9c7d30ac6))) (q (q (w 0x90c11547878006 0x21223f3c2f10fcb 0x26d444247eb81b6 0x208e1558e808fdf) (w 0x6bc781484385ce 0x42c08987ae9127 0x210c17382ab0932 0x4a414483d28f5f)) (q (w 0x143d782e087a7 0x1ebe17381e10556 0x2d6a1d8c1130761 0x78417387af019e) (w 0x1ebe1558bf70fde 0x1e7e37e879f19b5 0x13d617384f509a9 0xd741ab827504a1)))) (q (q (q (w 0xb0425d83090a1a 0x13d43cf47ef8da6 0x2fdc24c87af0752 0x1e7e37484f689eb) (w 0x12643f747af911e 0x1ebe3d782e70556 0x1ba441f83271bb5 0x1fbe36984f70d7a)) (q (w 0x1b4c3f78ad3122d 0x13523d7c7af01b6 0x12ec25e850f0176 0x253c24c85510216) (w 0x29425c40bb8aa2 0xaac24c8e911c26 0x44c6e180d50aa2 0x154405d894f000a))) (q (q (w 0x13d40028bf70f5e 0x1ba44da88e68177 0x13d405d86d30df2 0x1c7c32988b68177) (w 0x1ba431486f489eb 0x1bd62398b588c53 0x1ebe2db81b10b89 0x1e8a3f7cd8304c1)) (q (w 0x1a4c37e468d8d1a 0x21241938a2d132a 0x36c36984f70dce 0xa3e6c1828e915b) (w 0x24b471086530f5d 0x226447886fd0c66 0x13dc35e86e71ce6 0x1112469c6d30932)))))) (q (q (q (q (q (w 0x136408888671dd6 0xea476c82ab125a 0x1b9c7398899162a 0x22b446984f70d7a) (w 0xaec5fb86d30932 0x118c5e040bb8176 0x227a222c70b0e76 0x22b619084d9936a)) (q (w 0x1bf2469cc5509b1 0x2ce446948eb8c66 0x2fdc45684f70d7a 0x387c45348ad8176) (w 0x234c2df898291a7 0x1d1c38d871d0a1a 0x1d1e27b86bd0da6 0x23f624c8d75161d))) (q (q (w 0x16fc4c181770e99 0x23f445441778c5a 0x13dc37487470642 0xd5c3eb84528e8f) (w 0x3154469474d919a 0x1b4c38e850d1672 0x2c0a47ec4f70d7a 0x23f4192832102ee)) (q (w 0x1d1c06784f70d7e 0x2ec5fb86d3115a 0x5de291809a8177 0x22723a3c3610eb5) (w 0x319a3adc2c7140e 0x366244ec92506ee 0x143419086c31556 0x191c6cf88ab13ce)))) (q (q (q (w 0x22b635e84990c92 0xc846b585d10f35 0x2ec45684f68ba3 0x22b633b85928177) (w 0x8e247ec65f04c1 0x197c229491b9652 0x2ea493c71b06aa 0x1b4c71340bb9b42)) (q (w 0x25ce12981d092a3 0x25f670188fd135d 0x1ef44cac6770d41 0x1c3438788d9191a) (w 0xd6459487bc932f 0x36f44cb8d809377 0x195c2eb85d90716 0x265e30f85bb0db6))) (q (q (w 0x264421d84fb11b1 0x11143418777135e 0x360c1308bc11bee 0xc9471249ef8db6) (w 0x176401d8dbd0736 0x1b6c32b861b0bae 0x1b6443149f18b76 0x211419389fb92f6)) (q (w 0x282e05d849914b6 0x28b450584cf128d 0x24cc24c8a5b108a 0x22ba50ec0bb0006) (w 0x1e1c50e8a358f36 0x28762df80bb0006 0x211251bc5171089 0xaac16180db055a))))) (q (q (q (q (w 0xc48e8af311da 0xc0c3de42ad8362 0x28b429b835702ea 0x33c06d8845064e) (w 0x1e6c45782ad1a06 0x12642df8a1d123a 0x2ec0018787112a 0xc0e37689ee855b)) (q (w 0xab449482bb132d 0xc3c3893311da 0x114c10049978176 0xc841ab835d0fae) (w 0x211428b8307108a 0xc1e4578201860e 0x265e00180bb132e 0xf444f7c2bb13e1))) (q (q (w 0x1e1c4cb83070962 0xc49982ad1252 0x1f8c3b043078176 0xc0e18189470ec3) (w 0x1e1c49484b113dd 0x9423f1c3d10006 0xd5c067827519ea 0x22bc19088cd05aa)) (q (w 0x1b6c18383030fc6 0xc49982ad1252 0x1e475242ad8176 0x175c22885dc860f) (w 0x282c3b044518db6 0x23f434d47e38176 0x23f626786751c06 0xab430287e3128e)))) (q (q (q (w 0x24a23f1c0bb1266 0xf4444a89f10c2e 0x2ec25882bb0fa6 0x2ec49982ad0fc6) (w 0x1d8c181879a8fa7 0x73c2ee42018402 0x1542ff43038726 0x22bc10089328ec7)) (q (w 0xe6a100c0bb0fa6 0x175c3f1c1cf1c4a 0x24a42dd86570bb2 0x265e1e886050c2e) (w 0x265c4f7c9c11129 0x22bc10083210962 0x2ec49987d313b2 0x19a434d4201855a))) (q (q (w 0x253423d86a28fa7 0x175c38687bd0716 0x27c4463494d8bb2 0x19e45094997910a) (w 0x20b430a8777107a 0x2452505c3270c0a 0x195c50ec88b0c2a 0x1814350869b091e)) (q (w 0x290617682d69477 0x2926188897b10b5 0x1854188897b1095 0xa7c3de8c911492) (w 0x292636d8daa8623 0xab4100831106b9 0x282c52d8a3a8623 0xc5c3bb87bd0cf2))))))) (q (q (q (q (q (q (w 0x126425889970622 0xc4610082bb055a 0x3a0c34d865703ad 0x1ddc4d886790436) (w 0xa8c4e08325062e 0xab430283110576 0x3244362894c8623 0x253632b86db1672)) (q (w 0x20fc6a28a5b122d 0x253418b83270f7a 0x18144478d0d0cae 0x158c4bd885c9417) (w 0x126418888e71416 0x24b2188c201055a 0x265c4a688fd1c66 0x195c49649978c0a))) (q (q (w 0x226433c86150d36 0x18143de88fd0eee 0x1a0c6fb4a0b862e 0x265e50589969477) (w 0x1bb4341c6830bf5 0x75c04085bb11e2 0x26c4741821b0442 0xc9418b877710c2)) (q (w 0x181425889971382 0x1ef44ef49978576 0x195c59c83170eee 0x277e38586051a1a) (w 0x24dc4ef8277111d 0x8041568311132e 0x229c30a887e8623 0x227a4efc79b132f)))) (q (q (q (w 0x25342ec85d70fc6 0x277c36d85bb0cae 0x80415686050962 0x1ef462549df8622) (w 0xc844cb87770cae 0xab430289df062e 0x27044efc3110402 0x227c040829c9417)) (q (w 0xc9418b83211362 0xab430289df1416 0x253468649df8622 0x35ac4474a0b8c0a) (w 0x239c45483211416 0xc4410082ad13be 0x175c19087e28623 0x16ec32b89f10bb2))) (q (q (w 0x18142e6888d0db6 0x186430989c10fc7 0x1924efc4b107a2 0x19e4350899308aa) (w 0xc944d882a30eee 0x282e2688065862e 0x195c34d828306b5 0x248c15187771497)) (q (w 0x184c3f189df1416 0x12c418883d10c32 0x80610082ad0c0a 0x28b41448b8b1d6d) (w 0x296c42242ad8576 0x225424c8761055a 0x24a43c38a350f0e 0x3aba156c8ed129a))))) (q (q (q (q (w 0x1eea188c2e716ba 0x251c18888af18aa 0x2254476894d055a 0xc4444a42ad8f0e) (w 0xab43178a350f0e 0x24a2156c78711da 0x27bc302860b129a 0x2ec4768201055a)) (q (w 0x22144a6888c855b 0x181c00186051382 0x80415680030c1e 0x36c1738acc855b) (w 0x21141848787112a 0xab419088af064e 0x1ef452543118176 0x1d86302860b1252))) (q (q (w 0x21840408dc70539 0x18144768761112a 0x1ddc18b82010622 0x1a6a188c0bb055a) (w 0x195c3b0c29d04fe 0x20f443080810eee 0xc9c18b882d0efe 0x223473e888a8eff)) (q (w 0x195c48a47bb910a 0xa7413f87090d36 0x25ec429427f8102 0x2a643dd856304fe) (w 0x1ddc00186050f7a 0x1814156877f062e 0xc4400186070c1e 0x278444c429d8402)))) (q (q (q (w 0x9dc47847bb911a 0x1ef43dd8a9904fe 0xc303860f0c0a 0xa743bf83170eee) (w 0x181c3078605055a 0x9fe10083110006 0x2043bb88610ec1 0x9fc44f887f1306)) (q (w 0x18141568321062e 0xc4400186070c1e 0x25bc431427f8402 0xab61988453053b) (w 0x2bbc1ab87ef1251 0x8044f789fb128e 0x387a188c0bb04fe 0x7d42df8bc30a1a))) (q (q (w 0x32443de88cc8ec3 0x24a23b0c7611252 0x225412e8609043e 0xc444ec88af0ec2) (w 0x87e05d827f0402 0x7d475382ad15d9 0xa0c509425d915e 0x1814304835b1252)) (q (w 0x97444a878710c2 0xc9418b83210eee 0x2ec13f8201043e 0x2ec30680028177) (w 0x23f205dc20104fe 0x98451d42018c4a 0x24a210fc777064a 0x18bc4a6425d8db6)))))) (q (q (q (q (q (w 0xab62478b3484ff 0x2012188c4530055 0x1d8600b8011002a 0x1dfe496827f11e1) (w 0x1e1e34d86790eed 0xe23ddcc910f79 0xeec45640398392 0x8e44d886828777)) (q (w 0x11ec4ca46838dda 0x2016295871c8fc7 0x22b633a867717fd 0x345a4a6c65f0471) (w 0x182c61349838cee 0x3acc12985d8932b 0x1b6c35e86bf1672 0x15724ecc62d0cae))) (q (q (w 0x2bc40bb455d83b2 0x277e30d8d2882ef 0x27862c085890ec1 0x27be38c86c51d65) (w 0x177a4fdc893057d 0x3bc53e4a0b84a6 0x4ac01b85dc9427 0x82a51ac0790726)) (q (w 0xd45f44a3b80c2 0x299e2be8e389497 0xd323f4c6f10fd1 0x18941dd434d8c5e) (w 0x295e3058a568777 0x260a181c6e30605 0xd9452349838c4a 0x291e1208c3e86cb)))) (q (q (q (w 0x3ad2537c6d714f5 0x147354a738c1e 0x29ee1738eb694ef 0x32ca53ec0051d35) (w 0xb9c70c4a998dca 0x2a862ba8af4953f 0x262108c3630421 0xd8c3d540998026)) (q (w 0x1eae316895086c7 0x38aa01cc6e30071 0xd2449f495183ca 0x28e00380a2927f) (w 0x224a3d7c60b0f5d 0xd84052489385ce 0x352c4da839c814b 0x131421b86fd0b9e))) (q (q (w 0x1af429787190d82 0x38ba1b0c6d315a2 0x104404c45cf8c12 0x5ce07181728133) (w 0x1eae69686bf0f55 0x2532555c4550bf1 0x253638e871f0e1e 0x19fc3504ab38636)) (q (w 0xcc475d4ac988f6 0x268631789a09597 0x42566c06f07e9 0x1de223cc48308f2) (w 0x122471286990cf2 0x277c2eb81cf0736 0x195c36f861b0b76 0x1fe63fc8654839f))))) (q (q (q (q (w 0x7c256ec1450315 0x18941dd87e304e6 0x4cc3ea83ee8fc7 0x1b7c18c8ae295bf) (w 0x2bb613d80848633 0x2bd641a80db113d 0x229c57ec0db1079 0x2c5646388849607)) (q (w 0x34344468607111d 0x222c3078916962f 0x2c54309888c9633 0x183c49b4b15918e) (w 0x15743994b259132 0x29462a88a510d52 0x16ec4ef82531d65 0x2cd61e1836a964f))) (q (q (w 0x1a0e4308a610d05 0x21864968607126d 0x298645386071151 0x1b7c3bc8be50471) (w 0x184c30388e6967b 0x23943068922968b 0x2fec4c94b45968a 0x2d2611986790526)) (q (w 0x5400b801106dd 0x1b1435b871c969b 0x1d6e0d8875a96b7 0x26a5aec70d0e31) (w 0x27da5b8c5270a72 0x35c2075c0eb094e 0xa5c1ac49f78a7a 0x1692559c3271566)))) (q (q (q (w 0x14cc6b34b779c22 0x187c50d4b7b8a46 0x115c0584a1b8b76 0x75a5bec095031e) (w 0x2e4e10d8e8304ae 0x2e5e293853911b1 0x170213ac2750471 0x29fa5d2c5270a72)) (q (w 0x20da53fc5bb0396 0x13e25dbc52f0a6e 0x2ee62ad849f0e06 0x2f0e185830d0f2d) (w 0x29422aec55d1355 0x136a528c55112aa 0x11e08982e1008e 0xe5400a801706d1))) (q (q (w 0xdc445f43958732 0xf741ba856097a3 0x1134631437587be 0x158626d89ab173a) (w 0x26ac26b826f12a9 0x6ac0d045618ac2 0x1415581b10343 0x149c29c810e9357)) (q (w 0x1d143b280e0973b 0x12842fb40e1800a 0x16945ec8c368bef 0x58c7724bd39cb2) (w 0xcec0ed8a5497cb 0x1d2c5f28bd297d3 0xaac2a885610226 0x2b22b0c0d101ae)))))))) (q (q (q (q (q (q (w 0x99c3cc40918122 0x38ec23b85f705f2 0x375444984a10216 0x26945b782430556) (w 0xbe60898bfc815b 0x25da056c2ab015a 0x4400b836d06d2 0x38344198489002a)) (q (w 0x11de29789c30b66 0x194c0d88abf1dc9 0x1e6667c8719122a 0x1d6c45f80cf1765) (w 0x197c18849778dba 0xc4638e871f0e1e 0x2afe06880d70ea1 0x20ec1858bc3015a))) (q (q (w 0x1b7418483110a7a 0xbe456088591232 0x277a056cbe90556 0x3b940d489150cae) (w 0x158c44580ad057e 0x141558ac110b2 0xba4056c91d0dba 0x2ece23b891d1242)) (q (w 0x1e7c5d984771149 0x2f960a28d669767 0x215255fcabf1785 0x2f0e05d85631582) (w 0x91c4398be502e9 0x33c55f8bb7106e 0x277a123c30911f6 0x261447b8be58db6)))) (q (q (q (w 0x26946ea8bef8352 0x3b945f782be97f7 0xbe442a8bfb048e 0x221c1558be91582) (w 0x23d40028bc31482 0x2ecc45088ff1206 0x3b92123c79f0176 0x9ec3bb4bb38556)) (q (w 0x74a5e1c35b06ba 0x1b3c3da8981045a 0xb2c16783190d92 0x1b74107832104fe) (w 0x18bc34a84dc83a7 0xb3e36e8657071e 0x6e218cca6f0df9 0xd8e1b1869581ae))) (q (q (w 0x2e2c19883490539 0x1bb410f8bf5088a 0xabc60a429d8576 0xc2415f82af858e) (w 0x78c3298425135e 0x2ec69181b11b12 0x21e4573498185da 0x7846af4a6f82c2)) (q (w 0x87e10f897c97df 0x3bfa4bec4570d3d 0x32c44e84bfb8672 0x17a424f8891111a) (w 0x7840f2859f075e 0x194c6af84db09ae 0x2ce44d7850d162e 0xc24186830b1322))))) (q (q (q (q (w 0xebe00282e90e16 0x22140da82cf1119 0x1d441d488910f2e 0x136c0f081e50666) (w 0xba46af896f00a2 0x2c5a24fc111000a 0x35c24f85cd059e 0x2dbc15f80cf01a2)) (q (w 0x6540888277075e 0xba415586dd0aa6 0x2ce454f885a875f 0x37e4573449f8612) (w 0xb3c3bb88530cfa 0x2dbc42d80cf1672 0x3aec198849f1dca 0x9dc425860f03c2))) (q (q (w 0xba4155870b075e 0x2ce47408922875f 0x127e4978309157e 0x2dbc15f80d70341) (w 0x76c199849f1dca 0x357c4b782f90bee 0x21742a98277111e 0x1c2c1d7892f0e82)) (q (w 0x68600282e90556 0x44413b8bef1059 0x68441f882b0aa6 0x1cfa0d0cd3305d2) (w 0xebe2c0899113aa 0x330c36e809b16e2 0x316224fc3491afe 0x1b744c88b390a4e)))) (q (q (q (w 0x31622f4ccc30e16 0x33c2c089e1059e 0xc243bb8b6f050a 0x330c36e89810bd2) (w 0xb8408283491afe 0xa1615582e903c2 0x78414283a914dd 0xeba142c3490c1e)) (q (w 0x127c142813f0a4e 0x35fc66186dd0ac6 0x167a0d0c1a10692 0xa1628687171a62) (w 0xb3e32983711869 0x149c38b84690b19 0x6c46c443af8e7e 0x68436e821e88d3))) (q (q (w 0x142c0a884c88e83 0x236436e870d094a 0x264c561871708aa 0x546313869b0d42) (w 0x1c5e19e82e712dd 0x218c0a88923912a 0x251c2ca84d10b1e 0xc5c3de8327064a)) (q (w 0x2c9a0a8c7770cf2 0x264e32b89818c36 0xdec1d1851106e9 0x11cc37a83dd0b3e) (w 0x24a21bac61700c6 0x2e2c15589931dca 0xc240a88563112a 0x27040a8c2bb0dba)))))) (q (q (q (q (w 0xe8e4a388631246 0x248e36e853d0621 0x115c22a80991d51 0x1c6c34f86bd0d8a) (w 0xd6422983450cbe 0x19fc14249d58cee 0xa16293853917fe 0x131c253827906d9)) (q (w 0x6a40f582850992 0xba416082bf019e 0x134472586dd0556 0x1ddc42481950612) (w 0x7ae1518867064e 0x9e6303860d0efd 0x2fba0f5c1eb1381 0x125c4d942858222))) (q (q (w 0x1dfe4b584d70582 0x7ac44c8a410509 0x13447258867126e 0x1a6c32b8b9283d7) (w 0x24b24d9c6271362 0x134c1ac8aff0f76 0x78475d82e10662 0x290444c89370556)) (q (w 0x29be3de835a93c3 0x136c14283a91109 0x44426d4a9f8222 0x2e4e19e896e964f) (w 0x2caa5f7c4711df5 0x29ba595c4970d56 0x2ff6192831708a6 0x301e0d886170419)))) (q (q (q (w 0xb3a609c27710fd 0x1d7c4b884c514c2 0x7c1d786c11182 0x1ef411c82610cfa) (w 0xc8419283171152 0xa12167c6dd043e 0x2134609828585d6 0xebc1b38c54875f)) (q (w 0x1c2c59c82610ad2 0x26bc32f89910a4e 0x1b742688595059e 0x1f6c62a8568875f) (w 0x87c1d788a906ce 0x2644293870b1672 0x1b742688595059e 0x1cfc3348600875f))) (q (w 0x216c1b387db1096 0x15242a9884d10ba 0x2ce436e821f075e 0x1c2c2688595059e) (w 0x2cf435e8eb8859f 0xc844f3832916b6 0xa1410788988653 0x50b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,680116120023908415),(5,1805979735667294212),(7,1026937826452086931),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1148557009710727357),(17,140204444549349),(21,12752224442),(28,70126147101307335890870441),(35,423386197487140871),(37,122060220211335),(40,57181517570055),(43,999908529354784903),(45,386281422993776536463874891807),(50,76473118420324671622193321),(51,15101141161),(52,140202632143007),(58,923348437818286213),(66,140203236565158),(68,923334691171475592),(69,9335097462319832473769),(71,110621398517228526578941998),(72,7674561686727914750087),(76,999912927401312391),(77,981897982156013608),(79,76473007690310728194367508),(81,10847144930335722373139),(82,172881056735797143739716496884345524600838),(86,42041865976275675949477128772205871157),(93,16979255381),(95,6530890553210060480550),(99,119989023840511190087385094),(112,3099179116718851145732),(116,6678478045741919027240),(117,139102516387987),(118,9002970490152766840979),(125,15101313225),(127,139102516584605),(128,959376134184804486),(132,1099008066954502340),(135,981897982156111924),(145,999917328266420359),(146,7896021713497137275014),(155,138553096519884),(156,36874525164759746403885085),(158,9371648620262064889941),(159,1035947774888738918),(164,9224371956933029240979),(165,1031445275377049801),(168,42208120929888885648108715710331150389),(169,129757943038121),(172,90717829898260),(176,495453140528185385),(180,441397847418929190),(181,16912916606),(185,999920074226901139),(187,76472860120867245435191336),(188,990878239617548349),(190,66524010561558),(198,67103426624814251014062222),(200,7933032307332180639879),(206,9076843046387410395302),(207,139100368994405),(208,631425893080096172647840931893),(209,1441853),(210,626434233611070915574023757865),(211,127008023060627),(220,3726494533608875917317),(221,10773132750418941878276),(222,10773348923201055662084),(223,617050328453922884),(231,76473081517835373067698357),(233,9335061424725042831508),(241,4464575992130506661895),(244,10847144907794660253702),(245,42208120885317602038221185647857295413),(254,16980099246),(256,140204712976585),(263,123159597981865),(264,262474119257666047147497807878),(265,711654512695975969),(266,128104447385748),(267,15101296785),(271,140204713083111),(277,3910984495092619116572),(280,1139548161256030396),(282,1648378493358686247),(283,123617129559521572080230421),(284,12483674284),(291,9372085527155850346583),(295,6641507992001781465140),(296,9335151500565008490670),(298,1062963875161702575),(302,1139547061609234532),(304,17114325164),(306,140203236565190),(308,30789681405967),(310,1139536614571671721),(314,105015844151468),(315,17114833065),(316,76776124444776256926195815),(318,1144045712428351662),(319,139103590490300),(322,42207532653339462216904896186247995423),(323,12148007057),(325,138549136646276),(326,1139514621653581852),(327,140204712960188),(329,127005338443912),(334,5172640921552978531727407845908521),(338,468430992672546863),(342,1139536614907257008),(343,13958435597155716033786825627538849798),(346,75566903486297736943493277),(356,66498779337645890406162580),(357,103366241058964),(359,5172640910972183993652023818641460),(361,31435281412775142526058503),(362,16980025492),(363,11274756136),(364,9003056068993060544676),(377,33539064528934),(378,17114202269),(380,391843957262589959),(381,1040449725517078678),(384,1108003719927685270),(385,8560320698774204096645),(386,14429708436),(387,110511455912069),(392,1139544860908814495),(394,12685000861),(396,136903493329064),(397,139100905914525),(399,574468258824028433212132106404),(404,9335092953770523795622),(406,139103590645917),(411,69825297080351),(421,1148553159809269919),(422,125907840344228),(424,14295302277),(431,604186074244249544311061151885),(432,139104932864213),(433,1182079708640623532221770570456079410045100050),(434,32039670540121858879045636),(435,140204712566953),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(442,1182076985717155296459112654789294965095809041),(447,414377900129812485),(449,11953868506667541897220),(450,138549807693961),(451,11953940565911115702276),(454,1040453574142902404),(458,1031444175731146949),(461,954875284611965060),(462,1026932878649892996),(463,1026937276964839556),(465,42208120929888885647969104121882665013),(472,56630687973383),(473,12027664488512367419398),(474,1035945575865442440),(475,12027736550504854511622),(477,127007486189734),(483,122060220784775),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(489,53500502207759377060143142),(492,11812577445),(509,609136020754357694537387278470),(510,125907236135081),(511,1044961020316393641),(512,1076417492458979369),(513,123709018398917),(514,15053020595190753755202),(516,112709740839044),(517,9371954918370355814558),(518,2066274051777483743252),(519,113809252466820),(521,8265145769249046364316),(522,120406322233476),(523,77077211823232327721877545),(524,76473819464163364680597673),(531,47834259333127),(533,9335065932723052249140),(546,1148557009710866622),(547,11812593823),(549,9408978987264984383518),(552,626467786025566774630070681732),(553,12819202207),(563,1031434827734524040),(564,4464598511229094764585),(570,82469546795090),(571,16980386005),(572,1013429776953188485),(579,8117490733720443977873),(585,70126184003803232857030790),(586,117108055801989),(591,9408979005406860009512),(599,463926292795433001),(611,120960574849172),(615,17114652849),(620,136901277843508),(622,1031441426750709908),(625,122060220711062),(628,1013428127551529110),(631,12617851039),(632,8295763045718387087060325745606662),(633,52232909922324),(634,626464157734925425309504675881),(635,16980582646),(643,436899747228540957),(644,1108007568822427798),(654,140199813521460),(655,2150165702038314504837535380291612),(675,76170628670473785577144476),(679,1302589),(683,436893149621911583),(686,574473998380395573308752715798),(688,11601851324661553211067082595085314934123115290645),(689,16979927199),(701,54408155911284314405404804),(709,67792737405722999415309849591187800130),(711,1144037465621446814),(713,1071984270166769830),(721,1004356049392238624),(732,11812462749),(734,15436906723),(736,981897982155915292),(740,83016886403110),(742,1035937876733272169),(743,495452590638293065),(744,16980582581),(745,604185166959516967586600624276),(749,1062977070777794724),(752,1416241616446957777359287366143593590917480452),(756,9408979005409410383972),(762,1076488417469587590),(763,6308945939),(766,1112516666678870180),(768,60480052568105),(788,136905574113481),(800,3837377684775725842509),(805,9298230997419579277484),(806,262474724200294772173571432486),(807,11811676221),(808,8781460923787038720052),(810,200118431744044),(819,1135037413527748780),(824,1648378493358686254),(825,1648386740299874350),(833,5172603778516096750461322916217001),(834,136905639665701),(838,140204243230897),(842,3726494533608875991045),(843,1148555359906750654),(846,252230719546728493),(852,572008833883766822),(870,1022421581635739802),(876,1540255),(890,3837359656632179826705),(891,1139528917520589001),(894,2040040),(895,274854729019115366590001463342),(899,1148544913472061599),(900,1071980419862626473),(907,572004984988966943),(911,139104060407996),(913,134152566751389),(927,140203706269886),(928,77078356012267154514305077),(929,3837377677628765970468),(930,1751936540138848260),(931,262470492295739760873408970758),(932,1769950938648330244),(933,1787965337157812228),(934,139100838863007),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,3984965149814021595204),(939,2555846072391271387972104219770902),(940,12617769105),(941,626464154635858885387399536660),(942,11812569247),(943,990890882524545076),(944,981897982156275784),(945,74357498236005667501695111),(948,3252503),(950,3350807),(951,3837386693624248025165),(953,8302039248048468779060),(954,11342700701),(955,16980091054),(956,139100905971886),(959,4949452701287061424975102565851158),(960,3252517),(962,3350821),(963,9335115478367945072816),(964,3252519),(966,3350823),(967,1769972931565568044),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,344407298648320610569328214448356842709033),(973,139103523217576),(974,1062977069167222960),(975,16980582631),(976,9335097446924119433361),(977,140204243271857),(978,3910984495092820459548),(980,3350845),(981,1139547610292060360),(982,2150190453584585906418744278794244),(983,486445391383273513),(985,7674777876553733906568),(986,1139548157161939118),(987,604183655986723406334272274580),(988,140204243140780),(989,139103590383793),(990,1523889),(992,2089141),(994,3252551),(995,9335169517714511872120),(996,9150661540731674001528),(998,14794766178158820032578),(999,14942340130748496445506),(1000,14610298737421724516418),(1001,129757942775919),(1002,125359158239381),(1003,139100369068205),(1004,262470492148165807733977137168),(1005,140204712648885),(1006,8043748802220925706372),(1007,941309501624598596),(1008,262474119626695511910847709250),(1009,1040445326866317446),(1010,3910984495092619059228),(1011,3910993503941141241884),(1012,1071983720276877513),(1013,9371648620261259255829),(1014,9335178535359059845294),(1015,140204712960191),(1016,80273342496875),(1017,756685010740740136),(1020,224307687555116),(1022,1744450652739645791215233223671812),(1023,1026900988382969956),(1026,9335178535358992711837),(1027,954843394345042004),(1028,138548264091780),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1036,114358941221000),(1037,981897982155816976),(1041,454894352247103508),(1048,70126147096801536703266948),(1049,139102919499976),(1057,55528894308372),(1063,1044958822098567304),(1064,711649014467035166),(1072,9371981942711529709673),(1076,74770951897138),(1077,1121517267924459668),(1078,1008886589873487968),(1079,1139538264174731440),(1080,139103322087612),(1081,16980222109),(1082,15101296845),(1083,1044928033423761544),(1084,140200484135007),(1085,1121518367436087446),(1086,9076798001593970114583),(1089,810728206269186100),(1097,2576128482901506729126833940480006),(1102,1026879545892577353),(1110,1076487319165960318),(1114,125908377215123),(1115,3984965149812410720297),(1117,31435797858561011640344612),(1118,1139538264443338948),(1119,31435797858561011640344617),(1120,140204712960220),(1121,127008694149255),(1123,1026930674324283433),(1124,13490266278),(1125,17613609731753707957505723450309787652),(1126,16980025520),(1127,1031448024021803144),(1128,73752887527039391577047177),(1129,68915412960279398575579188),(1130,1116972980930379896),(1132,1117012568181407864),(1134,125909182521477),(1141,16711983305),(1150,140204712984807),(1158,5922721126019670882801484392628228),(1165,619027450555899340452879655069),(1169,1139527816330862749),(1171,9335178535356912238751),(1176,1013429776952729733),(1181,103365905580191),(1183,1148553159809163421),(1185,1040455222471213252),(1189,463922444504809545),(1190,1139544860908814510),(1191,51682885672982),(1192,468430989853859887),(1193,77078319204407881946759340),(1194,69825297276990),(1195,1148536116574019782),(1196,3800421132488487018504),(1197,3837386676579871277078),(1198,463922444504735766),(1199,9683563503006389360226721960173665888510165688338),(1200,140203706269907),(1201,8523422693281852891271),(1202,67624126316566),(1203,572008833883766806),(1204,8302039248048467902494),(1205,51682885394454),(1206,66524614664214),(1207,391847256200224799),(1209,851279296895164548),(1210,1148539965200285846),(1211,42041298024236697026555595698406334505),(1212,1148557009039925461),(1213,69824827531295),(1214,1071986468653228208),(1215,9002970490153102114949),(1216,73753182900152591254454440),(1217,1108012517094449353),(1218,130306355789908),(1219,16443154552),(1220,1139546511787262172),(1221,7932856639454627004456),(1222,11812585629),(1223,495453140528439366),(1224,1148557009576755388),(1225,76473561142190686250369192),(1226,486445391383175204),(1227,8412526037911579992116),(1228,140204712886453),(1229,138549069013015),(1230,54407196473381263413510174),(1231,1135017616814973060),(1232,9335151505515361149124),(1233,73753182891143743537709225),(1234,66524010545172),(1235,74357498236005668642955430),(1236,1108009217821393055),(1237,17614035657403624485443103594863804420),(1238,9003024534998502449353),(1239,1148557009576886460),(1240,1040433780048076967),(1241,626469599487903020087214702761),(1242,2040009),(1243,81919253839900),(1244,25994340227052891329839108),(1245,9224227824150015893661),(1246,954868135906754644),(1247,990909029768831124),(1248,1540265),(1249,15101296841),(1250,16712114228),(1251,139103590645948),(1252,139104663568468),(1253,138548465008692),(1254,139104663273524),(1255,1143996227424780340),(1256,262470492037476332793191841836),(1257,140203773083820),(1258,5132053814286147764397654186123420),(1259,16712106199),(1260,9335174033409303806120),(1261,12752224425),(1262,968384434159108228),(1263,1099008066954502308),(1264,42208120885310046620783475689572196405),(1265,1139548159443902652),(1266,990909029500035205),(1267,139104999932085),(1268,17114202271),(1269,1108020212937572502),(1270,1139531666433941652),(1271,5132053815798227560791400915501224),(1272,76473081517828225436647592),(1273,544983387828822047),(1274,16711868629),(1275,139104060350621),(1276,1044947826982305928),(1277,172881056005568493751925428099042741731334),(1278,139102986592444),(1279,139101979771037),(1280,959379434061930643),(1281,127554691563656),(1282,9150634525732254580777),(1283,139102985756733),(1284,47834460618772),(1285,73753182891143743202107565),(1286,1013428126947205270),(1287,69825297096763),(1288,9335052421375286984858),(1289,990895282651799685),(1290,46733808001044),(1291,17114800372),(1292,1144019321397502110),(1293,1040457422299799716),(1294,8412724196295184293984),(1295,9261373532570748764310),(1296,1556649),(1297,572008835561537558),(1298,1135017619163889796),(1299,118207634505758),(1300,1071967223843987592),(1301,110512261349512),(1302,16979984541),(1303,74357498235995219993215048),(1304,74357940935342691024781490),(1305,959379434061930644),(1306,73753035317191153860919429),(1307,9150287688079015387221),(1308,12617900199),(1309,31434764786843090300485639),(1310,9126993941),(1311,10537205893),(1312,92367097372725),(1313,373831758179115028),(1314,1148557009711120606),(1315,490934144717955118),(1316,1139538264443338916),(1317,108313439338637),(1318,32989107363876),(1319,1482925),(1320,70126220505421030774784056),(1321,1139531116677685405),(1322,34088618991654),(1323,463926291520200745),(1324,31435797804513967284232230),(1325,436895898602479645),(1326,3726683702386955296809),(1327,12752126013),(1328,8486529193585601749044),(1329,130857454665901),(1330,140204578291884),(1331,1148538315932745878),(1332,454914145604223049),(1333,136905708339381),(1334,3394583746320766631956),(1335,1556666),(1336,8412616116498780954676),(1337,544992182982221832),(1338,4058752127206357925926),(1339,2656412220204165152772),(1340,9408830389920510238877),(1341,463926290513526825),(1342,1918587497101152796676),(1343,8560329707623531487365),(1344,436895898602676292),(1345,436895898602283028),(1346,9297861628023502684180),(1347,436900846605959197),(1348,122602056810528),(1349,1148557009711120574),(1350,139102516822173),(1351,30789882658838),(1352,117112082825397),(1353,999903581552361495),(1354,9371909852130196578344),(1355,9261364533069014925476),(1356,8117526774614909689990),(1357,936835043887792261),(1358,139102651064477),(1359,60452489550662669649248287),(1360,127008694263967),(1361,1228821),(1362,1114135),(1363,3136216739298148761629),(1364,999886538451083406),(1365,74357719601440902302277839),(1366,572010485164269597),(1367,1108007568553975958),(1368,10067542025),(1369,1139544860908830877),(1370,8191070527389523140750),(1371,995412079304810661),(1372,954849988260298775),(1373,1071984268556165296),(1374,1098996520874180756),(1375,262463237855265752723526688774),(1376,572023678968438815),(1377,130857454641328),(1378,631423777755100336306609701014),(1379,4058752127208035762198),(1380,1044948926493753519),(1381,105010273099817),(1382,1044949476249747591),(1383,1013420430366113928),(1384,16712122581),(1385,16712106215),(1386,13429698115552707969092),(1387,16711868597),(1388,9076811512392852299974),(1389,1108009218089869510),(1390,8191340761509711290518),(1391,8412710707491904209032),(1392,12685058222),(1393,9003038032051945513128),(1394,314470321470415540720478142508),(1395,3837386689776091471910),(1396,1139514620848177180),(1397,134152566751365),(1398,1148544913941979311),(1399,3800484189480675614761),(1400,139103322087625),(1401,466985),(1402,7379508363184359145493),(1403,15101296721),(1404,414379000178581533),(1405,3394583760616297144391),(1406,8412417914134711410709),(1407,544992186539229222),(1408,123709488234655),(1409,8412526031313100775445),(1410,15101313231),(1411,16712122420),(1412,15101255887),(1413,15101173917),(1414,123709756727453),(1415,463918595878494230),(1416,463918596079820822),(1417,3837174991453258162181),(1418,1026930677478531177),(1419,1035953269896061033),(1420,8486511172590022500448),(1421,2040039),(1422,1228933),(1423,16711999717),(1424,12752117927),(1425,69825297104955),(1426,9371981909726180876393),(1427,51682885550111),(1428,75564874335441879278280861),(1429,604181237950323944081884602404),(1430,9003056068993060610221),(1431,8117414171977157157012),(1432,1035937873579024425),(1433,9335115476717939490980),(1434,1040442028197036164),(1435,9408879931166014644392),(1436,139105000005820),(1437,3837174995301750185989),(1439,9076843046387410083975),(1440,463926292795432998),(1441,9408911461310067622054),(1442,1035953272043544681),(1443,887266306565939208),(1444,574474001590633507421867573417),(1445,140204511650014),(1446,124809201172684),(1447,118211795779765),(1448,16980385997),(1449,1013430327111630998),(1450,15839396015),(1451,1040457422433992870),(1452,3837283095438514528273),(1453,139103456428220),(1454,1139544861982818523),(1455,1135024760150466582),(1456,468430992873914404),(1457,454914145604149268),(1458,13490110599),(1459,1031423832416747653),(1460,544996034964398118),(1461,8560329696077853819015),(1462,117658348609669),(1463,66524480446484),(1464,9335047913926496157736),(1465,959377233696587923),(1466,959359089606967336),(1467,4685909895568966672416),(1468,139102516814029),(1469,9335065932723455115348),(1470,62568921720526025079791752),(1471,1135011022027219100),(1472,9076870068535266418886),(1473,609136323133309965396133789758),(1474,9002970490149545255045),(1475,1098995421160833157),(1476,16577634437),(1477,136351521906729),(1478,1148553159809417388),(1479,1067410293070250052),(1480,1135032463845400645),(1481,572004985190391839),(1482,936859236700594312),(1483,9335169515514951745656),(1484,8486403092793753395252),(1485,1148547662855143593),(1486,9335047913926496256052),(1487,9371972920119112179817),(1488,8412616104406569263134),(1489,8412670170691841892436),(1490,9335047913926496059420),(1491,140202833838287),(1492,959382732328190084),(1493,990909028157669508),(1494,8412616116501197168692),(1495,1135032463845695593),(1496,9408879935012627415209),(1497,454896551471783977),(1498,860283745827127432),(1499,1139534415614607388),(1500,572007736318550042),(1501,743151119899574340),(1502,3136252770294392332308),(1503,2150190453584585897409895756611588),(1504,1148557009710989502),(1505,16979984551),(1506,12617908287),(1507,954849990944653375),(1508,69825498669118),(1509,1130538760830238870),(1510,140203236368585),(1511,463922444504834121),(1512,59543433993684369912799273),(1513,8032148671856153285989410246230045),(1514,8781695141207319584934),(1515,53332421550148),(1516,572010485097168925),(1517,572010485097603104),(1518,1148557007630352543),(1519,1148557008100319422),(1520,17114833145),(1521,77078171589914098054824056),(1522,1139540463600836772),(1523,140204712845471),(1524,571987942558785577),(1525,468430992672604201),(1526,69826371133471),(1527,3837377684225433083974),(1528,1148557009576632508),(1529,1148536116574019785),(1530,77078356169943726322843768),(1531,2039977),(1532,1108007568553951255),(1533,2150187976797812961937824321626118),(1534,16980091039),(1535,1144034165945630846),(1536,140200350449823),(1537,140200350310545),(1538,968387732626989206),(1539,30528070422134867668312072),(1540,1148557009576493229),(1541,4021795574921199894572),(1542,3910970979345934680080),(1543,3984965149810598518789),(1544,1040453574143418569),(1546,25390246441303524251942918),(1547,58830852235300),(1549,252229070212161574),(1550,117111478722729),(1551,468430992672219143),(1553,140204645933158),(1556,3837386691975651647561),(1557,12685058076),(1558,1135029716073299998),(1561,1148545463832150192),(1562,486445941273698372),(1564,140204713017525),(1565,468429892825489444),(1568,8523702366),(1571,140203236507838),(1572,16443154516),(1574,1148544913740849353),(1575,9003002018100078477460),(1576,572024229395554336),(1577,108312969494662),(1578,9335165015761937146024),(1579,7181320242),(1580,1026940575633997924),(1581,1040449725718405270),(1583,105011884277854),(1584,468429892288651341),(1586,139649856028688),(1588,69826370846779),(1589,1022374296796299300),(1590,623995532539951397781544075412),(1594,33551602663459632861003820),(1596,981902380337037398),(1597,9335169515514481582200),(1599,1819515279198765102),(1600,9408947493956988100806),(1601,12752224401),(1602,56631627472937),(1603,1148544912331448496),(1605,1040449725382860936),(1606,1117012568382709880),(1607,73752887671172173986431108),(1608,139103590383803),(1609,1144052854421200991),(1611,9298185954823081623580),(1612,572010485164277791),(1615,140204444541150),(1617,122408425186410819356295234),(1618,119688342092277903713206338),(1619,8228216247351033626654),(1622,1540241),(1623,9076870068535266394151),(1626,968391031363379333),(1627,1040453574143320214),(1628,70126110207819738898301060),(1629,74357498236005667501834374),(1630,1044949476249747589),(1631,70126110207823587592184006),(1632,7674750867053080666247),(1633,140204712829133),(1635,604181540181999570305777287332),(1636,3837359659931050475552),(1637,70126110207819738898407560),(1638,1067478469435760772),(1639,574473697957081921931403395206),(1640,463901551300362247),(1642,140202431144134),(1643,17114800359),(1644,1076486768202145926),(1646,50780714031842564631756829),(1647,1098995419684708530),(1648,62871669684270893469147278),(1649,123709957988553),(1650,123708951306399),(1651,67102983763327300746215558),(1652,13490094225),(1653,1121513419298078868),(1654,3837377684775725768740),(1656,13490364549),(1657,756692158707171368),(1660,139105000005852),(1661,139103590645979),(1662,64080447947945132453707920),(1663,64080447947945132453658647),(1664,17114800357),(1665,454910297112125460),(1666,1035941177416278153),(1667,609136020865038158979241525385),(1668,1044961021591658672),(1669,1139548161054679228),(1670,1035953266741813289),(1671,9933299845),(1672,118207433212039),(1673,950370032092782724),(1674,609136020496080754009288392838),(1676,13490184327),(1677,10671497351),(1678,1148545462221480112),(1679,14429520007),(1680,436896998315253782),(1682,14429888659),(1683,1139547611298439336),(1685,1212551),(1686,16712122597),(1687,1108003720128938134),(1689,140204712829085),(1690,136905171460325),(1691,130307765813436),(1692,2211040168855196347782115659120706),(1693,139104932896988),(1694,10810269458237556883522),(1695,71637415128354257066598598),(1697,1139540463198052540),(1699,125906632220841),(1700,1098999269653364869),(1701,1121517267790217349),(1703,9408884439714182586569),(1704,14295728309),(1705,1114133),(1706,2040037),(1707,140202632265903),(1708,544991084745760809),(1710,8781695141208057897161),(1711,423386197487042582),(1712,1139548161054572701),(1713,1148548761964372158),(1714,140202833731774),(1715,981901280825409620),(1717,16980025513),(1718,1040449725517054102),(1720,139104060407965),(1722,1212439),(1724,110512261218452),(1727,140201625632927),(1728,1139548161054703789),(1729,140204712960173),(1730,9408911461862038323398),(1731,123709957988497),(1732,544994935452770340),(1733,16980582615),(1735,1098995421161300116),(1736,8707908164912011411631),(1737,11342610565),(1738,1148544913002610895),(1739,463926291520102436),(1741,1148545463832068262),(1742,9408852908469007302810),(1743,67076786634805),(1744,2039913),(1745,1441855),(1746,9335097462319832539309),(1747,1108007568553951367),(1748,1031442526463713481),(1750,1108003719927357575),(1751,16980287669),(1753,8560329692229227577479),(1754,138003609215111),(1755,314468809833471633322033012780),(1756,1071986467646464175),(1757,1031445275242733749),(1759,114362699776169),(1761,15089819494550180372486),(1766,423386197889843222),(1767,1031442526463664276),(1768,140201759989950),(1769,1108007568822427783),(1770,544991083806138388),(1772,84023517582451372263194642),(1774,129757943029936),(1775,1062977070777794597),(1777,1062977069301235887),(1778,792726454291046533),(1779,436900846270406673),(1780,436900845800644625),(1782,139104060465309),(1783,8265145769249180598430),(1786,954875284611965065),(1789,436900846605951005),(1791,1148544913942175945),(1792,70126220951342272520454278),(1793,140204712976574),(1794,9261364524271848161428),(1795,31434322064983672003805220),(1796,1556541),(1798,15101296847),(1801,123314344747336099095494722),(1802,371426745878137341447403544612),(1803,3911173669917139836969),(1804,463926290714894377),(1805,1783494729120989230),(1807,454914145738465353),(1809,463901551300517910),(1810,139101979844796),(1814,9408852905719624155286),(1816,1144032512986611838),(1818,954862087519248519),(1826,1040455223679312073),(1828,572004985190268959),(1829,1144031963700273247),(1830,8523538463),(1832,959376683940782227),(1833,81921736933429),(1836,53332622811168),(1837,1116979029250982008),(1838,252559716987521837668862312452),(1839,9371954918371362455710),(1841,1135017066924613713),(1842,2150158272886700134584118252052486),(1843,628944875140655635248625090734),(1844,1071984268623061157),(1848,572017632325853246),(1849,136905774579814),(1850,1008926177124515936),(1853,4058752127205955125270),(1855,626471413061271037147977580700),(1856,3726494533608876089364),(1858,9408979019155319259326),(1860,123315119627687931564097602),(1861,67103316016415098771914884),(1862,16616688734915021052845882554951286790),(1865,572004986935435337),(1868,8560329705974398263431),(1870,119687567288493311217205314),(1872,120960574890117),(1875,1376313),(1877,14295416979),(1878,4685936896272922566678),(1879,463904850238152745),(1881,604186074354943536044875022504),(1883,3800484173536414793769),(1885,56629010014249),(1886,118211795378312),(1887,896324638145159302),(1888,896302647576952966),(1890,1139534415213011140),(1891,3394583752918373408805),(1892,1031448023216472260),(1893,3505273226209220034598),(1895,10773132750418941878293),(1896,468429893160902701),(1897,118208171507848),(1898,1044949476249747601),(1899,212949263467218831024366600196),(1902,122060220711071),(1905,3837386689776091471913),(1906,3726512549656854413353),(1907,1035941177416278159),(1908,810742502202318997),(1910,572024229798355023),(1911,1643872141999194156),(1912,3837377684775725506565),(1913,2150098843603384418182525842767876),(1918,436895898468458528),(1922,103913849036853),(1924,990909025943101573),(1925,139104060448925),(1927,1108020213608800415),(1930,8523595835),(1931,554003234286264358),(1932,3837283095438648746001),(1943,544982287713116165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c41ba8c6506b1 0x149c29c8bff0776 0xe8416f83290662 0x136c4b585f703b2) (w 0x236c4a082eb1abe 0x22cc07f88490642 0xdd62ca820e8653 0x1a6c6d286790471)) (q (w 0x16ec30d87bb1922 0x2264194892d0cae 0x444142893706ea 0x21240ca83210b2a) (w 0x373207fc8b301fe 0x1604034428585d6 0xc9418b810f0472 0x1a61a48d7f0642))) (q (q (w 0x1efc39f83830b45 0x18045a084f10cd2 0x36240d985c300a2 0x181c00282eb03c2) (w 0x6641b3849f0b6e 0x194c40d813f021e 0x17a42868527174a 0x1a44c889af1806)) (q (w 0x2ec661821f1afe 0x1a61a48d330dba 0x23c445989cf03a5 0x22640f08b4103a7) (w 0xc842ca80bb13b6 0x70416643299166 0x2ec57381d28383 0x22cc19082790b2a)))) (q (q (q (w 0x78457f8ecb03c2 0x1b240e0889905d6 0x114c1a083450f6a 0xc8436e83290662) (w 0x331c2ef41d39166 0x1b241aa8453039a 0x271c59c87bb0d8a 0x1b740e9892d0cae)) (q (w 0x7020e9c8b30642 0x276c49384530d92 0x22b20e0c3210546 0x1eec34d85270a72) (w 0x24b432b861b138e 0xc840e98937033e 0x1b7403488b30382 0x70662a8444833f))) (q (q (w 0x74e116822f069d 0x7e1928261003d 0x212a13cc2e705ad 0xb3613c88991726) (w 0x39cc42e8717111d 0xd0669b871a8653 0xd041a2c31714dd 0x3aec16643418d7a)) (q (w 0x2b4c1a083310652 0xb3627b86fd0dba 0x1af41668bfd1a15 0xb3636e84f70dfa) (w 0xca636e853d1ac1 0x33e4136870d0729 0x2454234891684db 0xd06452891d1116))))) (q (q (q (q (w 0x8e43f78dd116a9 0x25e429383171cea 0x330c6c188c1135e 0x1e621b3c6570dba) (w 0xdd636e89770d8e 0x194c2668371116d 0xc2438e871f0d8e 0x1b743ad80cf06ea)) (q (w 0x269417c8abe86eb 0x21621c1c2ab17d2 0x247436c83af9582 0xea478c43bb914a) (w 0x11ec24088e3103e 0x39d433f869f08d6 0x2a7a222c5270a72 0x1d7442c44698aca))) (q (q (w 0x195c4f7862f08d2 0x1ef419288a51482 0x11144c98917062e 0x1ddc3de89171632) (w 0x222c36e83171326 0x1eec1ae44458cae 0x27a222c91d088a 0x27e36e84cd019e)) (q (w 0x11a62ef8ee90999 0xc5c3bb87bd04a9 0x13c62b68b4a84ab 0x1f6c29381c11ce9) (w 0x70666183211332 0xc8459c86c919bd 0xcf46e644f78dba 0x171a2b2c1110aca)))) (q (q (q (w 0x6ce30b81b306f6 0x24844528563075d 0x1ddc4a6437b84ee 0x83c1bd891c875f) (w 0x15a63bb89c086f7 0x39d22d1c3491afd 0x1dda2f4c5270a72 0x2b1a38bc2a31bc6)) (q (w 0x14bc706475b90f2 0x1ed64b788548f33 0x207e23e85790b61 0x19320e7c1cf13e1) (w 0xa5c3bb464d83c2 0x87c0d0888a90f3 0x68448b48db8dba 0x386a493c6dd043e))) (q (q (w 0x2d044a5826b1852 0x9c60a874b0b9e 0x3b9416386af0172 0x109432989af0612) (w 0x6c40f18a570b8a 0x1c9405d8d590b6e 0x2e40d089148173 0x173452088db124e)) (q (w 0x22920f1c6dd043e 0x1a416741c18382 0x1c940f181c1058f 0x252c16d895483c7) (w 0x2a5416dcae712ba 0x109626888851132 0x173e0d88c170c99 0x181c2e784251115)))))) (q (q (q (q (q (w 0x2b0442545cf9482 0x14f442449279132 0xce426b8abf1656 0x1b7456089f30222) (w 0x25360678c17000a 0x3844fb8653181d 0x219c42985611056 0x37547728c17129a)) (q (w 0x11c49386150362 0x2ec2688e4b0bee 0x249e00282ab1482 0x15841848923107d) (w 0x24bc49b8dd51dca 0xaac52088e7111e 0x10122b0c927000a 0x2ee42ce847108da))) (q (q (w 0x1d2c5e9815d02ca 0x2dbc15f80250ea6 0xaac02385f7000a 0x664153881482bb) (w 0x14345b885a113aa 0x20b40ae83090622 0x25ae4488a410dba 0x25ac4b8c3271245)) (q (w 0x13444428899152a 0x16842388e9c92d7 0x35c0b185a70e96 0xc44424850d01a2) (w 0xc2436e88f11246 0x3843d28b3a9247 0xe0c50785f712ef 0xbe4002855117d2)))) (q (q (q (w 0x305c49189798556 0x6c46ea8ee505f2 0x249c2b0896b0c2a 0x141558a410176) (w 0x158412389168ac3 0x15860f182bb0b9e 0xe0c507830d12bd 0x216c4b8883d02ba)) (q (w 0xaac5608be90bee 0x24b42a888c5124a 0x158448a88e5111a 0x219a0aeca4103c6) (w 0x13440cf8e4b01fe 0x67e6d7887e81ff 0xe0e2578daf113d 0x111a2b0c79b1099))) (q (q (w 0x111e36e83af052e 0x2544ea832519c1 0x11ac2398817054e 0x149c29c859d021e) (w 0x22a44b884470a1a 0x15843cd85510dba 0x67c17585650706 0x67e0ae81e301fe)) (q (w 0x5740cf879b113d 0x78e3cd88a4833f 0x169a0cfc19f02ba 0x229a1c1c4710a32) (w 0x5740cf85cf8f36 0x8040d082ce82bb 0x344a0cfc899093e 0x414264812b094e))))) (q (q (q (q (w 0xc245b7877f019e 0xb3e36e8ea10622 0x127e153807f0f65 0x168423d8199102a) (w 0x20b4167850d16e2 0xb5c726884b12e2 0x1e6c0cf887f0aa2 0x305428684f4833f)) (q (w 0x13d605d8e590b42 0x2534424897110cd 0x17dc27a81630e82 0x37540d8861507a2) (w 0x2643f141638612 0xc44293853917fe 0x1d0449b8e4b12e2 0xbe418481630a92))) (q (q (w 0x1344155864d1dca 0x6c460b8a410dba 0xb1c07f40998c2a 0x5740cf809902c7) (w 0x37544bc8ee48133 0x185462080bb0556 0x13d60d88a410aa2 0x168428684470ac1)) (q (w 0x205a326ce4d0aa2 0x43c2358199093e 0x149c29c859d105e 0x1e6c223850d0a7a) (w 0x39342a8864d0ac2 0x57404c819f09ea 0x24b43a082c68133 0x3934167885a833f)))) (q (q (q (w 0x111e2a885a10a1a 0x14e4058809518b1 0xa9c248807f0a4e 0x20f40cc8821059e) (w 0x1544726885b12e2 0x67e0cf8a41088e 0xb3e19e81111445 0x57404c819f0b9d)) (q (w 0x245c52080b88133 0x57436e82010382 0x2e650e89151116 0x11ec32982550775) (w 0xdd405685e90682 0x222c0ae86f30576 0x2e44908915143a 0xbac04c81e30132))) (q (q (w 0x2da204cc0991116 0xb1a056c99503ee 0x1f7a05cc89911b6 0x22140aec2550752) (w 0xdc41c783950c0a 0x264c23489ef111e 0x1b1c38683250642 0x1b7467c89c70d8a)) (q (w 0x1094447419f8cae 0x1a8c03f89d50c0a 0x25424080b104aa 0x65440a884b054e) (w 0x14345b885a10332 0x2e43928551033e 0x195c36e89f7105a 0x57447840b98132))))))) (q (q (q (q (q (q (w 0x2c941b8838f072a 0xc844c98469126e 0x1b14363870d064a 0x1b744608cf9138e) (w 0x2d2c0d0415d8cae 0x7062a4870b033f 0x1eec351861b13c1 0x195c0e08bff04aa)) (q (w 0x7060ae85390a4e 0x70445980691099 0x16842d3855308d6 0x682034c15d0a1a) (w 0x195c36e89af1326 0xd6456589368383 0x1a7c12a88ad03c7 0x6644148c650902))) (q (q (w 0x195c0e0884917fe 0x57429c85270a7a 0xb1c459406980d2 0xaec163406980d2) (w 0x1a603482bb01fe 0xbe42fb833513f5 0x634109415d8556 0x116c24084570b4a)) (q (w 0xe544fb825508d6 0x1c3c3638657013e 0x1cc419889c70e1a 0x1a42a88cf90e02) (w 0x227c5cc87de813f 0x1ef431783710d3e 0xc944c989ef08d2 0x271c32b86dd0642)))) (q (q (q (w 0x33e438786c70d8a 0x1c043968669013e 0x27e034855119f2 0xafc17c8b231125) (w 0x310415585f702ba 0x6365aa877682bb 0x1cb433487bb0d3d 0x195c0c68b390e02)) (q (w 0x6362ce846b0aa2 0x1a42a8809f0a1a 0xc941908eb2813f 0x195c67c89c70d8a) (w 0x14342a8818c8383 0x1a404f86050382 0x1a604c86dd0172 0xb5c37983211715))) (q (q (w 0x337c5c582d6813f 0x1b7404f8b390d92 0x1a604c80690de6 0x13dc22283671241) (w 0x1a603480990de6 0x38204cc3210519 0xe3c262409f8bee 0x6360f08e7a8173)) (q (w 0x1a20fbc0f90999 0xabc45f42018b2a 0x2502146c1b11dca 0x9bc33842af9882) (w 0x1a9c4aa83418e5a 0x135c022821086cf 0x68449b421189aa 0x1a8433c83ae86eb))))) (q (q (q (q (w 0xc245518b6e8777 0x109610082a306ba 0x444212844b01fd 0xd6c1988dcd020a) (w 0x8041518595041e 0x10962b1885c81ff 0x1684235850d0775 0x368c52843bb8b4a)) (q (w 0xb3c16d84250c4e 0x3fe10082a301fe 0x8042b181a103d5 0xb6e0ca886683d7) (w 0x87c42485630776 0x1b740b181eb0c4e 0xeee10082a3145a 0x214c222cbc31191))) (q (q (w 0x3fc1dd82cf0ac6 0x212207fc2010546 0x5945b742db85b6 0xa043bb416582ce) (w 0x59e058835d06b6 0x202a1ddc02501c1 0x18dc1fb444781ce 0x58a24fc38f0102)) (q (w 0x58e07f82e91c9a 0x58c10785631099 0x3fc100859505d2 0x83c22588b281ff) (w 0xf5c010838682c7 0x15240cf402187ba 0x58a0cfc70b01fe 0x154c0cf85950aa2)))) (q (q (q (w 0x8020b1c20101fe 0x58c2688e4b0ac6 0x68416340ff81fe 0x7ac45941638e4a) (w 0x87c0b1419f8bc6 0xb3c42941638dba 0xe3c59a83f283d7 0xb1e53f8081116a)) (q (w 0xe1e218842d0bad 0x7aa222c2a30889 0x6840cf85630aa2 0x3fc100860d113e) (w 0x15441678424833f 0x68610088a906ea 0x8040d08445033d 0x67e1008595041e))) (q (q (w 0x2e7c72582cf1741 0x80426881630ac6 0x58e100844501fe 0xb1c151806506b9) (w 0x3fc30284d102c6 0x20f2032c19f0402 0x183447840ff8c26 0x183444f4163926e)) (q (w 0x11dc034419f9152 0x229c257889e80d3 0x11a20d0c87f1152 0x3dc41841eb9416) (w 0x83e2528a788403 0x1a403286f306f5 0x1214008406588ee 0x1c5c136406988f6)))))) (q (q (q (q (q (w 0x195c318852f138e 0x38605b80e0858f 0x24ca167c6fd11d9 0x1944948895095e) (w 0xb3e03282cf0dfa 0xdd67408abf1dc9 0xb3c31f8be10599 0x16920d0cdaf0342)) (q (w 0x2094166c4730332 0x21145cb89d5054e 0x5442a889710622 0x1b7414e89470746) (w 0x23b40328895115e 0x24746d780650342 0x11dc0d0879f00ca 0x6862b984e082a3))) (q (q (w 0xa7649281b1182d 0x1fc2167c0790929 0xdee00a8011002e 0x17ba1d1c4a309c1) (w 0x109632386450c1e 0x2e02222c60f0bd9 0x1ae4270444b8cee 0x148c299837a88d3)) (q (w 0x133665e836886f7 0x39a227aca430975 0x8b4203848504fa 0x15860ed8ef289ef) (w 0x80626382010989 0x240449588cf11dd 0x1ad415a45cf923e 0x17e402c81f0856b)))) (q (q (q (w 0x1b0c59445e98bf6 0xc4c3de46478d7a 0x193652786d90eba 0x2c82338c3790979) (w 0x148c2d6467984f6 0x1c3e192871e8d93 0x2ec45147178cbe 0x2ec4e447419142)) (q (w 0x2ec403475d921e 0xee4270477f80ca 0x1ece1bb8c348f3f 0x1e7a3efc45f0d3d) (w 0xc340de479f8ae2 0x73e0e785cc8fc7 0x250a3f8c57119c5 0x4409f83690fba))) (q (q (w 0x241a418c015002e 0x22b6444890f0c2a 0x230663c80bb1acd 0x231608180830265) (w 0x4644628b090021 0x14dc2998cfd023e 0x36c42148c58a46 0x1fcc44180190ffe)) (q (w 0xf3200cc119023e 0xb92467c455002a 0xaac51381e1067a 0x445ff809b027e) (w 0x41429185330856 0x16cc2448d6685cb 0x236e2d6856b1c1a 0x10c42168b331605))))) (q (q (q (q (w 0x6a441685c11dca 0xaac5b782bf01b6 0x3162491c309064e 0x206c32b8b5906ee) (w 0x1c7c43887610136 0x11ac7068ea71246 0x206c0e78b149037 0x73c24488d8839f)) (q (w 0x15ac70685b31b16 0x43a0e7c8db0b5a 0x38342b581cf0912 0x206e46285b30b5a) (w 0x38342d9810f0916 0x73a245c5ad0ad6 0x73e258848b042e 0x138437786f105c9))) (q (q (w 0x5c1b5836d1d16 0x11fc2d48931002a 0x178210bc5230a66 0x2dbc0ef81070616) (w 0x6c40d58a5505be 0x36c19e8a6d035e 0x17045ff88510556 0x5400b80110136)) (q (w 0x15c42b987c706f6 0x362c00285b11602 0x14dc299850d1d4e 0x85c46242e58a46) (w 0x10aa10bc1cf0962 0x85c2d882e50ae2 0x361c40d41cf839e 0x73c2978b7b0ae2)))) (q (q (q (w 0x85c23b88da842f 0xc843dd41cf839e 0x73e0e788cd0f36 0x49c1e68b53002d) (w 0x15ec4d98e350206 0x8cc1168d6b08ee 0xd6c1418a2d0cf2 0x2622081c1cf0522)) (q (w 0x2d4408142178d66 0x23544b688828207 0x4b469581050232 0xcc46b58d8b0206) (w 0x40e0e7829106b6 0x19e40818de51b25 0x1b22081c1cf0522 0x40c2b442e58ad6))) (q (q (w 0x1acc2344103839e 0x40e5848102839f 0x29520d0c6ef0341 0x784428810f067a) (w 0x3a9c04d85750f36 0x19c07d8ec91062 0x1f741b481a117fe 0x4400b801506da)) (q (w 0xb940818af10fe2 0x68635e8bca8207 0x68410b89eb0e31 0x139c280859086f7) (w 0x14a4107446989c6 0x1a041e28d84841f 0x6de0db85c48917 0x1fe40b807f113d)))))))) (q (q (q (q (q (q (q (w 0x212280c32508a5 0x131202cc26500b2 0x1b843b083950a5a 0x106631384188ad3) (w 0x15ee1b5836d09c1 0x399a2d4c61d0bb9 0x23d22e0c407085a 0x25222e2c0bb00ca)) (q (w 0x15f4087461d993e 0x1e6e59b86c98b06 0x69c1f68dad0999 0x1d02266c3bf0de2) (w 0x1e3a40dc8a300ca 0xecc1b287c302d2 0x2654120820682d3 0xac43c741ad835a))) (q (q (w 0x19cc60f87fb05c2 0x3b5a0b4c00302d2 0xb8c16e8041017a 0xbac4a882a514e6) (w 0x2f9205ec16903c2 0xe541ce41698cae 0x35406e87fc8483 0x35406342a58556)) (q (w 0x79c1d685f2818f 0x19ce24e84ba8767 0x78454747fd81aa 0x16740c085a690e3) (w 0x23163778a448303 0x3ea46dc4550799 0xa9c1ad49238ae6 0x2600482de924f)))) (q (q (q (w 0x31a2498c5730b61 0x14c4263494d866a 0x25ae21785ac92bf 0x15ac4bcc5210b59) (w 0x264608e8a0c9313 0x20222bdc5490af5 0x1b940fb499584ee 0x26ce2b88da683ef)) (q (w 0x36124eac56b1b4d 0x1b1438887130d06 0x1a0e5a586750c4e 0xb0a4edc0f70995) (w 0x1d0c25c49e18556 0x363c60e839c93d7 0x1b5c37d86c11522 0xc640e481c7042a))) (q (q (w 0x71e4598903139e 0x132a10ac3c50895 0x71c4a345d38ba6 0x2cc22d80aa838f) (w 0x74412583d888b7 0x23ac36085d301ee 0xaec36b8ad10dfa 0x1bee017813287b3)) (q (w 0xf6615d83d903a9 0xf661ec80f70df5 0x251a37dc57f0a11 0x2fdc4a343d987b2) (w 0x94c22943d987b2 0x1d663ac82a106b6 0x71a4f7c4a319d5 0x273a0e3c90307b2))))) (q (q (q (q (w 0x71c0d480cf134a 0xec718812c87b3 0x1b841ec84a30996 0x11741ca49f19206) (w 0x128c1c684e709f6 0x1d8c65d49f78de2 0x14ec29480108ec7 0x282e36e894893f7)) (q (w 0x38c401d80370996 0xf1456c4a0d8946 0x365c49b4a0f8de2 0x2d3c647837105f6) (w 0x75415d86e5139e 0x226449684a30352 0x75648189f1141a 0x75401b802f0255))) (q (q (w 0x323a017c903141a 0xec2518d791416 0x111a0eac03b1c62 0x128c37884e70792) (w 0x6a45b08936888f 0x21844f8892d06e2 0xbc0ea803b088e 0xbe48181c713e2)) (q (w 0xba0eac42d0d3d 0x3b2017c03b1c62 0x14b443a403b8dca 0x1b741ec84ca81db) (w 0x240c01784a31292 0xee253803a805f 0x1ef21ecc75705bd 0x1944a4444795c6)))) (q (q (q (w 0x71c01789130eaf 0x1724095402f9206 0x16a20e3c05d03f2 0xe520fcc6d50b76) (w 0xa8c10d45a98afe 0x21861df89428b93 0x257a4a1c39113b5 0xffc01c495f81e6)) (q (w 0x976369825c8073 0x25221ffca171205 0xffc50b892106c2 0x2d046aa892a87ff) (w 0x1be4374893503c2 0xe14037889711de 0x4b458e80e71012 0xb7a4e7c3610262))) (q (q (w 0x276e19e82ab1d4e 0x41408d886517ee 0xffc4eb8911139e 0x202425889cb0b2a) (w 0x46e1b080f701ce 0x4cc26480311751 0x14c6298895f1a56 0xb4443289db1161)) (q (w 0x323c2e981170c6a 0x34ac08283eb06d2 0x46c4e784cb0266 0x24445c486c10d86) (w 0xffc4eb86fd0df2 0x45e2ca84b106c2 0x1a8a08dc6610f39 0x139a1f5c6590c62)))))) (q (q (q (q (q (w 0x44c26d43ff8232 0xee400843ab8756 0x10bc08746358fba 0x2b423cec4fb08ae) (w 0x148408747dd8d82 0x1dcc2d885ad08fa 0x3c3c4eb477381da 0x12244b4495f8dd6)) (q (w 0x228a4e5c5ad0b66 0x257c45389cf9c3e 0x14343b988a11aaa 0x123c44f817b1396) (w 0x355446984d892bf 0x257c58088d39146 0x1dcc4e588a10a1a 0x73c451477382f6))) (q (q (w 0x228439c8e1f0bea 0x1b9c50b8ad10d6a 0x1bf40068d55114e 0x273c450495f913e) (w 0x1b9c4af8ad10ae6 0x257e44f8d55114e 0x213458e81051d59 0x2fdc753887f0ee6)) (q (w 0x257c4598b1b1152 0xbfc1a7495f8a1a 0x1bf431c895e869f 0x272e43a810e92bf) (w 0x1f764af87dd1a95 0x188c4548bcf113d 0x15243ee88a10dfa 0x15ac4e547dd936a)))) (q (q (q (w 0x257c3ee88a30ae2 0x227a3eec95f0b5a 0x22824afc6391c3e 0x21d4286852d11a6) (w 0x15b42b98577021e 0x257c45048759166 0x2bcc0f08e4891a7 0x257c5fb887e92bf)) (q (w 0x25a437c86e91152 0x229c46986d70a5a 0x1bf428688751aaa 0x64683813091a7) (w 0x1bac5fb86230c72 0x1bf429688a10fba 0x14d46aa86f90d72 0x1bac27d8571021e))) (q (q (w 0x22a200cc8d31146 0x15ac4518b1b12be 0x16cc7068489021e 0x21345fb887f10ea) (w 0x16b400cc0190ee6 0x1be608c88828c73 0x275c35c84e51b4e 0x6600c87dd0dd6)) (q (w 0x1b5c50b895f1165 0x644518e1f1142 0x2c6c45486390a1a 0x21fc6aa88a709b2) (w 0x663b9884d17ee 0x8e231cc11f0df1 0x27144eb46f98506 0x5444ec8d2c8ee7))))) (q (q (q (q (w 0x1d0426c83d117ee 0x228a26cc8b109a2 0xdea26cc4d90ee6 0x1614087853f0cba) (w 0x22c23a0ca5309c6 0x22bc26887739036 0x96c37c40198032 0x1be617f86a30d42)) (q (w 0x9f23eec06314e5 0x22c243ac699052e 0x6600c88a30206 0x2cc33d80490139) (w 0x96c12c869f015e 0xd741ad8261068e 0x27640b82a713d2 0x158212cc4d9115d))) (q (q (w 0x161c49f48d38562 0x21d643a86a2927f 0xc523e9c6530fa5 0x257e2dc86d9052e) (w 0x1cea4b4c0bb1161 0x1e6a4e2c3470e22 0x11123cdc4cf190e 0x34fc45383a10b6e)) (q (w 0x2b0c35186690cb2 0x1e6c45482590962 0x12140fa89691146 0x272e49888a4888b) (w 0x18042f88c850179 0x229c2db81ad1de2 0x226c20d84450c5e 0xf443798b8b1156)))) (q (q (q (w 0x1e6c454860f03c2 0x7d44b488a31166 0xe8464040bd84b2 0x1bbc3008aff0cd2) (w 0xe840b041ad83c2 0x1a6c087866919aa 0x229c317865b1a3a 0x1e6c454860f035a)) (q (w 0x1b243dc825903ea 0x6b64b488a30dde 0x1b240d6829f0f71 0x6b64b488a30dde) (w 0x6a45b4834d114d 0xa243d182070cd2 0x78430781ad017a 0x1bbc0fa879b1152))) (q (q (w 0x2e2c4b488a31166 0x205a05ec2590de6 0x133c15388a90fba 0x272a0d6c2590512) (w 0x1d7a222c8a50912 0x123440b86f506ee 0x1d7e12c8619085e 0xbdc27c80b709e5)) (q (w 0x1d3c3c887451c26 0x1df43c28951047a 0xf544868a730412 0x1864455889b06f2) (w 0x1d2a17bc3a503c2 0x12f43e88b13016e 0xe9416e82f717ae 0xecc35686a50d56))))))) (q (q (q (q (q (q (w 0x7842f78e7b0be6 0x1a7c33486751152 0x22ac44d88a70cb2 0x27205bc41b0c32) (w 0x1d7c05b83770dea 0x6b44b488a3088a 0x9643798b8b0c32 0x27645980bd113e)) (q (w 0x18fc30087d30f65 0x16fc44f81f51152 0x19d452288b0816f 0x227c30c86f3016e) (w 0x19d430d869a816f 0x233c43e82e285ef 0x258434f83310e22 0xf56377873f0e72))) (q (q (w 0x43c08283a114cd 0x19a433d8e7b0be6 0xbdc45481e107aa 0x1b2444f86190cb6) (w 0xbdc05b88a685ef 0x6b404e86c90f72 0x1bcc5c580bd113e 0x228c45986ef04b2)) (q (w 0x1214684409d92d2 0xa5c3bb87ba816f 0x6b615c80cc817b 0x31427285030da1) (w 0x32c36840c18182 0x132426584fd13ee 0x1bc437084a30182 0x1bc410a40c18b76)))) (q (q (q (w 0x32e32c8108818b 0x3140878215872a 0x3a6453f88830182 0x67c30c85bb10fe) (w 0x3063708605113e 0x30441df879d07d9 0x1c412784e28573 0xfb41f9879d00f6)) (q (w 0x22d407b841480e3 0xf046d48485021e 0xe3c6e7814b00e2 0x22a4307887f093e) (w 0x3041c7814b0572 0x20464540718c0a 0x93e75086388183 0x304417d80c10f3a))) (q (q (w 0x1c45d68a61132e 0x1b244ba40718946 0x33546e983cc8183 0xbde75588828573) (w 0x206a1cec6e10739 0x343c40b43d58206 0x3bc23585a7032e 0x11ac2d38195105e)) (q (w 0x18e41ea88a50a1a 0x1154271811d109a 0x4c2222c81b0f3a 0x205c08e81890152) (w 0x169c0ca8199109a 0x206c3ce850d08d6 0x43c295882f09fe 0x111421588a5085e))))) (q (q (q (q (w 0x1641e540a99162 0x1bc41d1418984ca 0x127e1a88638888b 0x2132279c1970b4d) (w 0x25844ab44f99dba 0x142227ec45908aa 0x962281c6eb023a 0x156427c42598152)) (q (w 0x2eec11144f98a92 0x180645388a90b6e 0x18fe5c581e10d51 0x18fc43f82a30c01) (w 0x43c2bf884d067a 0xe241f483e700e2 0x131445988af06e2 0x115c35986ef0dd6))) (q (q (w 0x138c27388a90a92 0x9640a5824f05f6 0x2045ca814b8946 0xdc469c85c287cf) (w 0x3964224850d098a 0x20bc0ca85a50b42 0x1b7454e84a300e2 0x22c440d88a71136)) (q (w 0x19543378eee87d3 0x170c2e382451816 0x228476288a48c03 0x108c20e837d0b3a) (w 0x22c426c88af1036 0x8d4354442386e2 0x36fc43f8b8b0c7e 0x11ac22487950ff6)))) (q (q (q (w 0x3b0211ac8ab1136 0x12441f786390782 0x26440b807f1426 0x143428b8197105e) (w 0x1ccc11a859d0b4a 0x206c19e87310e06 0x8d626c88af1162 0x18fc43f82a30e11)) (q (w 0x8d445288611152 0x1ccc3348a7106ee 0x22bc458881b067a 0x8d61b885bf09b2) (w 0x1ccc76283e91149 0xcf439887030d4a 0x22c426c88af1036 0x22a431f887e87d3))) (q (q (w 0x8d4450466f8c7a 0x18042df837107d2 0x1ccc78a88ab1136 0xcf439887030d4a) (w 0x22942978718846b 0x194c21084290b3a 0x108c45089cd0b86 0x22c44aa82350c82)) (q (w 0xcf439886a50e02 0xfa660f8cd0846b 0x69c1f98c531405 0x22bc40d83bf0102) (w 0x18144cb896309b2 0x108e31c82fa8843 0x2982300c77704fd 0x108626c88af0842)))))) (q (q (q (q (q (w 0x2b2412c8cfb021d 0x2f430080b70d46 0x108621086570c0a 0x1b462bf8585021d) (w 0x2d72090c1211105 0x1a8c564810f04b2 0x18bc05e8601016e 0x1c3a300c6db0cae)) (q (w 0x47409846638cc6 0x13641ea88ae8e07 0x1c2631a84e287ab 0x302387cc5307e5) (w 0x22bc40d84a30dee 0x1e4689474f89b2 0x47436884e28ebf 0x1e765ce8d488f37))) (q (q (w 0x16aa205c4070815 0x10ae452848f0856 0x131431a8ebf1421 0x22844e684a30dee) (w 0x1364457881b0782 0x1eee0f0887e8b57 0xe8421085f10ac6 0x22a430088a70b6e)) (q (w 0x1364457881b077e 0x14342d589ec8fa7 0x16ae54385a11142 0x180445384210469) (w 0x15243e9884d0fbb 0x25a61ea88a492c7 0x12144bac63d02a5 0x27443f49978cba)))) (q (q (q (w 0x1b243a788a1132e 0x206c26f89631166 0x8d23a7c4d9115e 0x197c3dc88b30ab2) (w 0x14ac38e871f0d66 0x26443986350e1a 0x1804453842102b6 0x1d3c21587d3109a)) (q (w 0x1364457881b0772 0x22cc2ac85aa846b 0x10844c78669118a 0x22a41d08601114e) (w 0x1d3c2158197077e 0x1364457881b0772 0x20bc40b87d3109a 0x25d443f4235846a))) (q (q (w 0x1a8431e87ba8857 0x17c411a8491054e 0x229c4c786690b6e 0x22a421083a10c02) (w 0x1364457881b077e 0x10d43af83ee846b 0x3354270810f0956 0x2a440d86ef046a)) (q (w 0x1fb2054c4d9115e 0xa0c11a80a9039e 0x1c2c40d88c517be 0x2a626c88af1166) (w 0x1bdc450809d0855 0x2a436484850cba 0x1364457881b1166 0x138c09181208153))))) (q (q (q (q (w 0x10ae56a84bc8243 0x21fa090c57f0241 0x2a221ac63f07ce 0x197436845ab8fba) (w 0x22bc40d84e306f6 0x206a1bdc23509b2 0x213426c88af023a 0x66440b45f18b56)) (q (w 0x1b444178075150e 0x206c2f884e30e82 0x13644578969046a 0x1e7203ac5ab109a) (w 0x1d445089cd0946 0x1d626c88af1036 0x4ac1f787d506f5 0x2a1c0cc807f023a))) (q (q (w 0x1bdc43988a1105e 0x1d4090810f090a 0xf4440d85ab109a 0x22bc3008969046a) (w 0x206c05484f909b2 0x25a411a84d9115e 0x1fe33d88c480eb 0x22cc4b4823509f1)) (q (w 0x22bc40d807500fe 0x114c48d40a989b2 0xebc32f86b50d76 0x206a090c31b1ae2) (w 0x8d426c88af0f36 0x32f218dc075080e 0x138431c86f10cde 0x11ec11a833d09c6)))) (q (q (q (w 0x206c03a807f1166 0x213405484d9115e 0xf9c65f407f8636 0x22a431f887f0c7a) (w 0x152423d8407046a 0x160c4598601067a 0x1d403f8585109a 0x1fe26c88af1036)) (q (w 0x1bc431284cd145d 0xf4440d84d100fe 0x1d423d84d9115e 0x2a669c8c3480ff) (w 0xc6e33d85831189 0xfbc1b88bd70151 0x22a42db876f0ebe 0x12ac25189831142))) (q (q (w 0x1fc36084970d96 0x25a403a844308f6 0x108430088a7046a 0x1364457881b1136) (w 0x1fe1b98a8080eb 0x20ba054c61b0189 0x167428685171ae2 0x226c605855508da)) (q (w 0x3163298075113e 0x6ec08a82eb1c45 0x1f2c3c18767076e 0x1043a987510e92) (w 0xf7c1eb80250ab2 0x1abc24e84bf0b3a 0xfe4320851518c2 0x33b42e18245018a))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c40d84d11136 0x22bc03a889f0c26 0xd0439840c589b2 0xedc1eb8597046b) (w 0x1f143fd80df000e 0x1e443e887950eca 0x37e22683d6800f 0xd062aa846d0e5a)) (q (w 0x400e83b707b5 0xd043e880070f8a 0x1fc5348d030a2e 0x31435286ab0b6e) (w 0x22ac44d8a7117ae 0x229c309881b09a2 0x13644578075113e 0x2460358090800f))) (q (q (w 0xf5c1ef8041076d 0x1554236859c818b 0xf9e37787b886f7 0x1bbc1f3801f1811) (w 0x10861e48d6c87f3 0x2abc06685050c69 0x131c1c4824f07fe 0x128c26486bb0d66)) (q (w 0x213419e8434849f 0x15241c488b30da2 0x138c1f786ef0dd6 0x47c0a588a909ce) (w 0x341e0806f0846 0x22920a5c89f0946 0x3dc5c244238032 0x18e40938f08886b)))) (q (q (q (w 0x17c607b8f088b57 0x227c279c47309e5 0x1e4426850d102e 0x18e408e85ab00e6) (w 0x65464c88b28b57 0x2a7429c882f0182 0x30628684a31162 0x10d42c2804b05ed)) (q (w 0x213425186dd173a 0x304300c8b10b56 0x220c073824f0b56 0x30644f814b00f2) (w 0x12c40b85491bd1 0x16920a5c0c100d6 0x11cc0cb84e50a92 0x1cc21a88170d66))) (q (q (w 0x128c060814b05ee 0xe841ed414b8846 0x131c359837109ce 0xb32127c4a30992) (w 0x346c027881709f2 0x93c4db80e71106 0x229406086010be2 0x52c426899d0032)) (q (w 0x17425884d100e2 0x13ec1f082408033 0x39c43589ef1b1e 0x139c180804f1106) (w 0x1b5c375887b086a 0x662518019115e 0x6600c85ab0845 0x640984071893e))))) (q (q (q (q (w 0x1bc4272401980e2 0x30612185ca80e3 0x1cf43f682831489 0x11b42ab414b8e16) (w 0x52e36e814a8483 0x22e2dd86210115 0x93e01a84390735 0xbde0d383bf0e1d)) (q (w 0x9d21edc55116ed 0x3412126c2ff049a 0x9d618084e707ca 0x21da1afc35f0881) (w 0x19445c43e180fa 0x12b451843e591ae 0x11063718b2c8847 0x127e44380bb1111))) (q (q (w 0x12b637083950bad 0x13e647f80bb121d 0x10fc21c843306bd 0xddc3aa435f887a) (w 0x39c07b840e8873 0x1484296809a887f 0xda431283f28aaf 0x12141fb45ab86d6)) (q (w 0x1886190874c8c03 0x195c0848ab702d1 0xb2629d82c88213 0x2dea31cc6d30eb9) (w 0x15fc28146418a5e 0x2e637080b88a07 0x45a225c61b0895 0x12a44ea41178dae)))) (q (q (q (w 0x2de31780b68cdf 0x13f21ffc4ab07fd 0x18ec1f044fd8b06 0x1b263698d2687c3) (w 0x2fa2368c6db1325 0x1af420c46d785ce 0x93612686f88833 0x582371c64518e9)) (q (w 0x10dc2e046f98c1e 0x1c3e1738bb28b83 0x2d223a0c37713d5 0x107c28f474d845a) (w 0x8063708200883f 0x19c20f5c6e103d5 0xb9c4d5451f81ba 0xa9600282a48ce3))) (q (q (w 0x1d3e477860d1269 0x181e49a86071255 0x2eb23aec0671d4d 0x11f43a68ae105d2) (w 0xa8c1ad835d049a 0x3a9c302875d168a 0x71418f83fc8ebb 0x1d34174819e8ecb)) (q (w 0x11f424487650472 0xd6c1ae824d05fe 0x1d7475386050546 0x1d7475386050072) (w 0x12c42688ea700ce 0x26c42e440398006 0x16ec22081c91a8e 0x17261b88ec88883)))))) (q (q (q (q (q (w 0x842065c38b0195 0xdac1324211855e 0x2ffc00b80150022 0x13c638884f08e9b) (w 0x135425c83a10b91 0x3ec4e185490a1a 0x185444b44d58932 0x2ec03385c99256)) (q (w 0x30ca26ac4d50006 0x9cc2fd475d899e 0x9ce37686c514ca 0x1d843a6861318b1) (w 0x13c4531847d0912 0x1d3639286050cea 0x7143518489063d 0x2d1414d865b07fa))) (q (q (w 0xa6e302874d0b9a 0xc7e24482a307d5 0xc7c3b043eb827e 0xfac26a80030c1a) (w 0x135400185cd168a 0x624267864a87d7 0x15dc2b683eb0cea 0xa6c30280bb09a2)) (q (w 0xfae258800309aa 0x1cfc58a8aed14c9 0xff633a86831696 0x192e09f860d0ec1) (w 0xa6c1f582610e7d 0x1a0e00184d50962 0x1d3641a860d107d 0x1354258829b04c1)))) (q (q (q (w 0x13fc2d747658006 0x269406d874c8b5f 0x1a1c2d78d9d0a4a 0x72c0cf839b0bae) (w 0x173430281a90392 0x1a0c33d864b168a 0x1b0435f86b307fa 0x12c414d8765171a)) (q (w 0x67e00184d507d6 0xc4344800d199d 0x67c2fe85d90736 0x1d945c686b30d7e) (w 0xff45a285cd0c0a 0xc258829b07d6 0x67e341867d09aa 0x17340cf831f1689))) (q (q (w 0x12c414d83eb07fa 0x1ac20cfc4d50006 0x28220e5cc570fc2 0x1e3411b80a3014a) (w 0x126474980050556 0x23bc30c88968147 0xc05d8bae814b 0x156c11a423789aa)) (q (w 0xa6e7448803080a 0x282406d8775108d 0x22c4051829b06e6 0x235c49e85e30882) (w 0x3a4c4bd88650c32 0xe4213819f1292 0xc3028237014a 0x135405d88ef0932))))) (q (q (q (q (w 0xc05d84d50e9e 0x28e1518b148073 0x2a4722838b1061 0x221a0cfc5e310c2) (w 0x23da11bc8f90c1e 0x11c477e429b8176 0xfae60d8206863f 0x1bc42dd861f134d)) (q (w 0x195c54b8b3887fb 0x15cc6d344278db6 0x25ac58045258dde 0x19447c455b8aea) (w 0x149c32545af8176 0x1a6c22c826d0a72 0x2d14302865702a6 0x221a0a9c5cd0546))) (q (q (w 0x2b722ecc89700ca 0x14340bc45fd8b02 0x192e2b7897882f3 0x1ce437e83e30be9) (w 0x4dc56d8dd30e22 0x16b42d8842f09fa 0x225a1f1c5730dce 0x45c48045f597ee)) (q (w 0x4141f18b5e8d07 0x16c21f1c9010a92 0x1ad439c86fd0d16 0x12c41f186e7142e) (w 0x2bcc4f043e38d06 0x285c34286e7160e 0xf8c09680cf0bea 0x2c0422a813687c7)))) (q (q (q (w 0x140e4c885030ab6 0x1a0e244847d026d 0x23bc6aa8e1f1255 0x1a2e1558aa68d13) (w 0x1a2448846e78612 0x143432589010a06 0x123c341856f0b5a 0x23ac421892a8d07)) (q (w 0x33fc4a746898bea 0x7d445880db0d12 0x152428189110bea 0x14d4423852d1202) (w 0x16c42b78579026e 0x193632686830b66 0x2be2344c6231269 0x240429a88470a1a))) (q (q (w 0x4dc29685031222 0x16cc2d8856f0af2 0xa1c26c45038d06 0x2442143c64d0a06) (w 0x21941f1894912f6 0x140e08b8901050e 0x275c36a88231255 0x33c07288b10a06)) (q (w 0x14d62fa8af3025a 0x139c1e48b1d1011 0x1bac4eb86b904ea 0x14d628185350dfa) (w 0x24445888b1b1269 0x26d447781171202 0x1a2229ac535020a 0x1a144958b911b2e))))))) (q (q (q (q (q (q (w 0x17d429a89d70daa 0x26d437e81171202 0xcf41558868822f 0x17d457986eb160e) (w 0xa1c43283e31292 0x213a08bc503022e 0x7844ad42878806 0xcf443243e38c1e)) (q (w 0x140e4da88ee8807 0x45e08b80391289 0x25ec42385b910c9 0x22c44d280db0a6b) (w 0x20411184670352 0x181c30788970546 0xc30289350e9e 0xc4c458456f928a))) (q (q (w 0xd6c18487bd02ba 0x288444b88d706ae 0xc3028a510662 0x45c48f89450aa2) (w 0x145c283415d8ade 0x2634277884710ca 0x2ebc040829315c2 0x22c444b84410546)) (q (w 0x15bc0ae82e905d6 0x247c4a280030c0a 0x88a0aec949022e 0x3c41c288b102b2) (w 0x126454280cf01c6 0xc3028117123e 0xa4e15180cf128a 0xc4e07a80e51011)))) (q (q (q (w 0x7cc17a8b7f1471 0x232423382a300aa 0x11063a786070102 0x2e6c5d8865b04c1) (w 0xc0ae84410546 0x28a44a94467928a 0x2ebc15186750102 0xc302844108ce)) (q (w 0xa4c096815d128a 0x7c44e281368527 0x353c33a86ed179a 0x24d42dd8059010a) (w 0x225c2e480a50c1e 0xc302815d0526 0xa4e66b815d928a 0x24d430580231255))) (q (q (w 0x181444b815d0526 0x225c30b85028047 0x2c7c495429382ba 0x140a149c15d0526) (w 0x57414989350c22 0xf2c65d4293912e 0x17821cdc39b001a 0x3aec6808949066a)) (q (w 0x24ac0d582ab127a 0x42c46b81af0362 0x126415583b11c46 0x22c413c889702ba) (w 0x266c2a78a4c8763 0x225c0f082e10797 0xec445882ab04f2 0x15242a8861c8763))))) (q (q (q (q (w 0x11060ae8117123e 0x110424c83cb09ad 0x22c413c83b1126a 0x10dc314839a8797) (w 0x16ec4ef81f90cee 0x1a140d8892b1a6a 0x1ba431183cb0352 0x134445883b1126a)) (q (w 0x7e644b815d0962 0x1bcc0fc898715a5 0x325a1cdc93502ba 0x267a1d8c50d0a2e) (w 0x387c28143cb80f2 0x45c48f892b0762 0x28921d8c1f902ba 0x18cc53586bf0606))) (q (q (w 0x4141d881f902ba 0xc0c57388ee8607 0x225c1cd81e10526 0x15440b54293929e) (w 0x45c48f81f90526 0x1c442c0873c82d7 0xa8c28b85348527 0x167c0b58117123e)) (q (w 0x28841ae824d08d6 0x5740b5863b0546 0x93608b891f0aa2 0x27a4432899b1a41) (w 0x247c12689490546 0x572126c16b022e 0x88a181c16b0c76 0x1f415083030eb2)))) (q (q (q (w 0x6540cc8865104e 0x45c48f816b049a 0x65c1f088268607 0x1dd44c688650cf2) (w 0x5ac08b891f0546 0xc0c423824d02ba 0x5761c28132822f 0x307408b89011ca2)) (q (w 0x7da0b5c1171202 0xf7c2ce83710a1a 0x7dc2358d9083ef 0x25c05741f7852a) (w 0x25e290839508fe 0x154c0fb89591269 0x292c2ea8097123e 0xec14a85d306e2))) (q (q (w 0x20240418bab094e 0x49446882d115d6 0x225c62484d102f6 0x23bc0b580a5025a) (w 0x354418e8ae11a56 0x4cc02e81171202 0x10d43678aea8077 0xec432828b012f)) (q (w 0x45c62489010266 0x34ac404403b825a 0x2512057cb7319e2 0x2404057803b0632) (w 0x269201dc16b022e 0x2be1748a4d157e 0x1ae039806b1011 0x1bc42bf876309d5)))))) (q (q (q (q (q (w 0xdc26e40738952 0xf0c09b8809094a 0xf2c1fb83f308f6 0x32c1c78a1b116a) (w 0x24d408b89010dc2 0x172405288970c1e 0x12141f840cb8c0a 0x219403981370716)) (q (w 0xefc65d804d17da 0x19a437880a907fa 0x16ec62689490fd2 0x24440cf891f0c0a) (w 0x183c49a85c90196 0x2022039c0a5112e 0xea052c11f0232 0xa2c48881250e46))) (q (q (w 0x34ac0998097014a 0xee37280f9025a 0x45c4888d2502b9 0x1d1a04bc03b1202) (w 0x4c2065c49b093a 0x3d407280a5070a 0x240408b8911012e 0x32c25d40978076)) (q (w 0x73422940cb897e 0x324c615818f0596 0x16745c881990a92 0x209c73186f50b4e) (w 0x33c094806b0092 0x225c49e837b0196 0x4c4a4809700e6 0x45c488811f007a)))) (q (q (q (w 0x12601d890111de 0x11bc39a844d07b9 0x12ec065833d0d4e 0x15242ba882710ca) (w 0x174025806b019e 0x12448f8131025a 0x25c039893d11de 0x47c01e80131292)) (q (w 0xec48081171222 0x39608f8b648093 0x3d61d28b571269 0x4961db81e11219) (w 0x384c3e887850f8a 0x2e441bb837901ea 0x145473186f507ba 0x244446b893d0a1e))) (q (q (w 0xbac41388ef022e 0xddc1bc812481eb 0x1e043e28b5907ba 0x57c0c241258fa2) (w 0xf74092844f0142 0x146c289819315ee 0x3c42a4833d108e 0x2644096804b10ca)) (q (w 0x209c17580f5123e 0x174035804f009a 0x23bc024850d0262 0xaec46b893d01ca) (w 0x252404b8073112e 0x244408f803d0026 0x4e01d8901022e 0x1d1c3a9858b1255))))) (q (q (q (q (w 0x1abc15981df16ce 0xb7c17182a90d5a 0x23bc19e85670abe 0x2941e588650036) (w 0x4cc6928105023a 0x244446b893d025a 0x1cc0098313022e 0x25c44b82eb1292)) (q (w 0x259a00dc03b1202 0x4744328049867a 0x244400d812d020a 0x252401d8901022e) (w 0x225c17580130626 0x2512009c7c1012e 0x45c488801315ae 0x24d2009c03b1202))) (q (q (w 0x6e0ec81e1010a 0x376201dc62f15bd 0x12742028db70eda 0x1d72026c6af0936) (w 0x3cc099404f8c4a 0x22bc00c881a80e7 0x2861cb84c6812f 0x1502078c6b50e71)) (q (w 0x277a07ac4070822 0x1c9404e41258dc2 0x57623685a4813b 0x12e41ef84710099) (w 0x8f40d48b3306e2 0x78430c8a730412 0x2ac1af810e82bf 0x18c40b809316fa)))) (q (q (q (w 0x474229815f00ba 0x2e2c44d88ab109a 0x136445788a110fe 0x1b6c03a889f09a2) (w 0x156431f40ab8cc6 0x145c77680ab067a 0x1b14380870d1152 0x33e436883af0132)) (q (w 0x1b6c32b80bd138e 0x228404e88b3000e 0x26e204cc4d910fe 0x39ec5898a7d01a6) (w 0x2fb41d981e10196 0x1a7c08486691152 0x1b6c32b80bd06f6 0x264003850d04b2))) (q (q (w 0x22ac03a889f0c32 0x228404e88b31136 0x1364457887f1716 0x1d645288b109a2) (w 0x1d4451881b03f1 0x1d626c88af1142 0x266357849d1bb1 0x1d445884d9012d)) (q (w 0x194204bca2100eb 0xd742df87770506 0xa8c45288b1000e 0x64450809700ea) (w 0x1e26c88af0ee6 0x1c459851d00e9 0x3b9a003c8b107aa 0x11246db401988c2)))))))) (q (q (q (q (q (q (w 0x2dbc4aa872d061a 0x12fc353849b083a 0x145c2ce80db14b6 0x2c4219808c80eb) (w 0x2361168295176a 0x23346b580bd088d 0x4c04bc6df0642 0x2ae0ed83ea813b)) (q (w 0x1c6a069c5771609 0x2f4156410f84aa 0x5ae3e0800682bf 0x2fe1a680bf016d) (w 0x19d42dd861b0bd1 0x15b42d641858dda 0x67e57080068327 0x20e406d847711e5))) (q (q (w 0xc241938b6f039b 0xcc4757890883ef 0x271c6a183590212 0x1b6c32b80bd02be) (w 0xca20afc1f705d2 0x23820fcc6dd1c0a 0x7e447983771386 0x3c2c32988b706e2)) (q (w 0x3a0406781cd0a6e 0x22240af8907115a 0x270415582e90de6 0x25c003415f83ee) (w 0x7de7018908839b 0xd2438a897d1bdd 0x87c33a84cf1696 0x13a0fcc70b1c06)))) (q (q (q (w 0xc84003404f891e 0x19bc4d98014847b 0xac419a82fc849b 0x145c48042598e0a) (w 0xa6e032829a852b 0x282154c58317c5 0x47c21042b18a5a 0xbf615988d28597)) (q (w 0x9e414481a31765 0xc4e442830394f6 0xc4c00386c911dd 0x239431d8b1b11ce) (w 0xc4e4da86fd0c5a 0xc6648881171201 0xc7635d86b51375 0x9c2190c27b03e5))) (q (q (w 0x9a433681e512a2 0x5244ee41e58676 0x1eb20a4c7110afa 0xba44b682e104ce) (w 0x15f428442678556 0x14b44df42698dde 0x62c232818684e3 0xd7e21d86668653)) (q (w 0xde631283bf1979 0x16ca08dc29f0235 0x240a1c2c5b109f6 0x377a1cbc9130072) (w 0x2f4351439b86e2 0x313a1d8c61b0cae 0xc5459743b78dc2 0x103a1e1c2970f7a))))) (q (q (q (q (w 0x16bc48443cb805a 0xf762e2890487ab 0x33e214dc29b120d 0x22e04584190212) (w 0x20e21f0cb87191d 0x12f21f5c8370176 0xa1a1f8ca5d0d56 0xddc1f84287891e)) (q (w 0x14ac29f8d6687e3 0x19dc1e285928833 0x45e05d8116883b 0x282210c25b0ccd) (w 0xa92050c01113f6 0xaac16f82dd0086 0xb7c17e82e2854b 0x1a046b142fd800a))) (q (q (w 0x2ac17c8374886b 0xdd60d882ab000a 0xdd221bc11d1809 0x2cfc5b5444184f2) (w 0x2ec0a888f6888f 0x22141bb8886889b 0x119623c8cbc889f 0x6ca233c01106d9)) (q (w 0x6ce16f82fd0d5a 0x168217ec01508cd 0xda2233c54b0a22 0x13146a4850b0186) (w 0x11be1c884928187 0x26a23cc53d13c9 0x2dc44f1447f8ad6 0x124e2be809a890b)))) (q (q (q (w 0xf440a889d71111 0xc4c2df88970da6 0x12644eb849e8933 0x1eaa24cc8970da6) (w 0x1a8c34d845916e2 0x18b469d8657017a 0xf4444b8499111a 0x207c04d44998626)) (q (w 0x135e425864b01da 0x1c7a02bc057079d 0xf3e286851715d2 0x160c4ab845f1489) (w 0x7c242445f8dde 0x222437784a308be 0x126444a870b00ca 0x1216198896c88bf))) (q (q (w 0x225a26cc6b50e7a 0x8a277c89908be 0x126444a80030176 0x10ec20983f88047) (w 0x165461c89990dbe 0x125c5fc896c87f3 0x15245e08a5b0662 0x1c0ca86ef150e)) (q (w 0x225c5f3884b07f2 0x13bc44380231112 0x56c24c88951132 0x14ac18d809a8047) (w 0xfe6699849f0a7e 0x197c32e84930f71 0xc9c1fc871f0636 0xfe6699849f0dde)))))) (q (q (q (q (q (w 0x25b2209c0f31465 0x30020bfc18102fe 0x1ef46004181853e 0x20b41fc88968927) (w 0x155a011c8990046 0xfe62d885b30aee 0x11f42ab81930135 0x33521fcc0ed07f2)) (q (w 0x26c2788dd311b6 0x1bbc4988b090912 0x221c01c88890ae6 0x222c24c889509de) (w 0x221a24bc8990046 0x24c41fc88890072 0x123c44c8499112a 0x8e011888b092e))) (q (q (w 0x225444484d50bb1 0x5dc44b43f98932 0xfe4584848f0b66 0x136c1d08cbc82ef) (w 0x22221fcc10519e6 0x126444a84978bb2 0x13be05d889689ab 0x262a26ac88909aa)) (q (w 0xee41e384e3197a 0x140e302847b09aa 0x168428681c1112d 0x69c1ff8b170d66) (w 0xfd40cb806f0fe6 0x222c76a8815197a 0x11ec24c889502ee 0x212c22e85490c0a)))) (q (q (q (w 0x4b21ffc5030b0a 0x221c56683f916ea 0xffc444858f09de 0x1814281854908ba) (w 0x11ec01181770e4a 0x12e40cb87d887f3 0x22321ffc5a10b3a 0x6de3a98653036e)) (q (w 0x384c1e78cf913a2 0x4341ff850d0a2a 0x1c043528965020e 0x1cc45e4895504d6) (w 0x225c19e8bed0d52 0x10dc4258559066e 0x220400188890772 0x222c1e8889105ae))) (q (q (w 0x8c24c889502ee 0x1a1fcc3f90886 0x279c38e89ed1e0a 0x176438086dd1112) (w 0x126444a8731112e 0x143419e88870046 0x8c0bb888b0ab2 0x20540798ce88973)) (q (w 0x16840ca8197105a 0x222c2ac88870972 0xfe425cc02302ee 0x140e1dc843689df) (w 0xfe4277884b092e 0x225a1fcc499112a 0x127e2588497893e 0x18142f28bd5111d))))) (q (q (w 0x2f52277c1d90cd2 0x6dc57245078c4a 0x145470983cf19f2 0x223c33583ff0a1a) (w 0x10c08384ef0a0e 0x1c04352896503b2 0x2f244aa86a90cd2 0x225c19e8bed0e62)) (w 0x156425c8337093e 0xf4444882d71102 0x6de01181771116 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,67),(3,1474612),(4,45641820202892146101338134),(5,1805979735667294212),(7,1026937826452086931),(8,119860593524869),(9,2064565),(10,119860593524871),(11,119860593524883),(12,126457260597391),(13,1148556458812842023),(15,140204713099453),(16,802216581217963559589350285382),(17,11275321384),(21,12752224442),(23,139649050722388),(28,123703179010133),(29,8597178148228999725192),(35,423386197487140871),(36,572008833480908822),(37,122060220211335),(38,172881056411278590383521238513996815237150),(39,140203236532425),(40,57181517570055),(43,69521425946093487897436314),(44,140203236565127),(45,386281422993776536463874891807),(50,139102516093015),(51,15101141161),(52,119860794826885),(53,138548264181897),(56,1040453574143393942),(57,14295474312),(58,2576165633193382517390897930739741),(63,436895898602676297),(66,140203236565158),(68,923334691171475592),(69,76473561142190687794036905),(70,57732664949665607428669572),(71,110621398517228526578941998),(72,936836143399403655),(75,2072757),(76,84023517686049007905210398),(77,981897982156013608),(78,181),(79,28412966872730374338822148),(80,8043739796118229385349),(81,1026930678082510953),(82,138552894742660),(84,127008962699471),(85,3837174996401664630820),(86,36574064813484140019458089),(87,299613528476490747999812820998),(91,125907840344240),(92,1031445275242807497),(93,16979255381),(94,16980418737),(95,69218567243288444632637478),(96,3984965149812410785837),(97,5071206582755589413970745469608070),(98,807168341448901064183173947460),(99,14647097636781151133702),(101,32039928803546089866297350),(105,17114603727),(111,4095645602710534299716),(112,3099179117818564100100),(114,14430052487),(116,6678478045741919027240),(117,139102516387987),(118,15101239501),(120,1148553161353314526),(122,1135030266232471759),(125,15101313225),(127,8412417925680925843484),(128,959376134184804486),(129,16980386007),(132,76473561142190688398115016),(135,9335178535360133726415),(139,712789),(141,127557107785901),(144,1139531663682035869),(145,999917328266420359),(146,1062976521022120100),(155,138553096519884),(156,36874525164759746403885085),(158,9371648620262064889941),(159,1035947774888738918),(164,631415919036265033522105000068),(165,9408979023552426246357),(168,9335079439123485098071),(169,9335088446322739454057),(172,90717829898260),(174,436900846203641888),(175,9335065928869056528437),(176,495453140528185385),(177,9371981927318366920809),(178,544986685759561757),(179,1139525066746372232),(180,139103724937380),(181,2089012),(185,999920074226901139),(187,123708548382760),(188,707146514753626173),(190,66524010561558),(191,299610809463483430437629730847),(192,140200350425247),(194,1148544913941840040),(196,9408879935014238273736),(198,4058752127205955149846),(200,7933032307332180639879),(201,140202833838299),(206,9076843046387410395302),(207,12685000756),(208,138003139313814),(209,1441853),(210,626434233611070915574023757865),(211,127008023060627),(214,7748474768760792842387),(217,262473816398949776393045876758),(219,110512193208351),(220,3726494533608875917317),(221,10773132750418941878276),(222,10773348923201055662084),(223,617050328453922884),(224,9335151507164830073000),(227,5460488474887702487049),(229,2474706541639984282934696663859250),(230,2072628),(231,134705074331846),(233,139650795937950),(234,1071986467445186736),(241,76775275894576354412634153),(242,4685941425712079978543),(244,10847144907794660253702),(245,39216871107069651019518920144669016232),(251,9408979005958091751510),(252,9408979015306223263958),(254,16980099246),(256,70126147137343280272277672),(263,1148538315798208669),(264,5151984607508616071993987365961800),(265,711654512695975969),(266,73752998423698609201070285),(267,139104798736604),(271,140204713083111),(277,3910984495092619116572),(280,1139548161256030396),(282,13503588686185123004494),(283,8486457129394494054484),(284,12483674284),(286,16980090932),(288,436892599463444511),(291,9372085527155850346583),(294,9076811512392852275335),(295,116561655931021),(296,9335151500565008490670),(298,1139540462057152701),(300,69823015378970),(302,139104663568484),(304,17114325164),(306,140203236565190),(307,20106723626700437163608025727269748740),(308,140202431144086),(310,9335083946572275892393),(312,1013427027905683604),(313,77078282337941882249027756),(314,74357535124984168784773257),(315,17114833065),(316,11274756149),(318,1144045712428351662),(319,139103590490300),(322,4464535452035601211414),(323,1044958822098591880),(325,138549136646276),(326,17282012676570774013580267975096999942),(327,140204712960188),(329,1148553159608090783),(330,1135023660840230941),(333,1139536064412590180),(334,1026879545892315177),(338,25995041347461024659521557),(340,9408956492909435781240),(342,1139536614907257008),(343,17046528094),(344,1013427027905249413),(346,9039760383413524357277),(348,631423777459952433327421112520),(355,1139536614907355305),(356,64383048450337848956264596),(357,127008023134343),(358,436900845800628241),(359,117111478468741),(361,31435281412775142526058503),(362,16980025492),(363,11274756136),(364,9003056068993060544676),(365,9371657643955940237345),(370,139103322202327),(377,33539064528934),(378,17114202269),(379,70126220901794977823129734),(380,391843957262589959),(381,1040449725517078678),(382,981900731069595794),(384,1108003719927685270),(385,756661369025503273),(386,14429708436),(387,110511455912069),(392,1139544860908814495),(393,2039880),(394,12685000861),(396,16913187028),(397,140204712845519),(398,1103486374928179357),(399,436895898267099168),(400,126456656355462),(404,932349587141902486),(406,139103590645917),(411,69825297080351),(416,38387896246746154290192452),(418,16980099261),(421,1148553159809269919),(422,125907840344228),(423,1144019321397559454),(424,14295302277),(431,1135037413527888044),(432,139104932864213),(433,1182079708640623532221770570456079410045100050),(434,32039670540121858879045636),(435,13503588675189469765710),(436,108311694327940),(437,109411205955716),(438,116008275722372),(439,124804368744580),(442,262474724126444745483950039069),(444,1040449725382860933),(445,572010485164662857),(447,414377900129812485),(449,436891499951816733),(450,15101288656),(451,9003056068993060839629),(454,1040453574142902404),(458,1031444175731146949),(459,9371959417022582866041),(461,1062977070776754213),(462,9039863975001919627396),(463,1026937276964839556),(465,1108007568553976006),(469,51682885574663),(471,139104597278894),(472,139103724937424),(473,495453140528209927),(474,1035945575865442440),(475,8449599695888791928980),(477,3099219652963989602310),(481,990889235472162964),(483,122060220784775),(485,932327046280978566),(486,1035941177416278150),(487,76473265710486156162539560),(489,53500502207759377060143142),(490,1139537163924217958),(492,311992928684890623010150793238),(493,572010484829118496),(494,1139533865389334624),(496,9003038045797384519828),(497,4464575975085996056598),(498,66526292639811),(499,140202632470700),(500,3837386691973034164231),(501,1139528367697264668),(504,3726625148993387438100),(508,113812943732776),(509,609136020754357694537387278470),(510,1040457422434017446),(512,1076417492458979369),(513,138549069340735),(514,15053020595190753755202),(516,112709740839044),(517,1144037465621373086),(518,2066274051777483743252),(519,113809252466820),(521,117111747322013),(522,120406322233476),(523,77077211823232327721877545),(524,9335047913376740253780),(526,1044962121573064870),(527,262471399174598938578800623644),(528,1135037413527748797),(529,74357940935342691024519315),(530,544994385696464934),(531,1139536612960993444),(533,110016086962608883194429460),(538,1148544913673674942),(539,118211393142943),(540,3984965149814021595209),(543,117111881113734),(544,415979893571485238765499523101),(546,1040453574143418566),(547,74357498236005668173193351),(549,1108012517295775942),(550,9335079431974511476823),(551,7822320299544079278120),(552,626467786025566774630070681732),(553,12819202207),(557,932341889620869256),(559,1148557007495954472),(562,8560302679977648242821),(563,436899197472735261),(564,628947897159989211547749826710),(567,574473699359210129509103747205),(570,82469546795090),(571,16980386005),(572,1139527817203261573),(575,68010305569566948811145256),(578,105011481059350),(579,8117490733720443977873),(581,9408884439714182652111),(585,140200350531743),(586,117108055801989),(587,117661972627496),(588,16711483432),(598,71335183677961896652873934),(599,463926292795433001),(611,120960574849172),(614,70126220901799928511668391),(615,17114652849),(618,14362673192),(619,1013427025421336606),(620,77078097902020837603975190),(622,1031441426750709908),(625,122060220711062),(628,1013428127551529110),(632,140203236532443),(633,436899746289016849),(634,3394583748519991353364),(635,76775349870719781553152165),(636,1139547059529613432),(638,140202162659535),(640,139101040255135),(641,118211393167519),(643,1071983719337238694),(644,1108007568822427798),(655,382851053202612229),(658,1148541614467727495),(664,1099002018432000148),(675,76170628670473785577144476),(679,1302589),(685,123709488210079),(686,574473998380395573308752715798),(688,262463237744544753136515039236),(689,16979927199),(690,69824827293727),(692,567044548113797287115417518152),(701,9076766438458326548575),(721,17114456223),(724,69219231389185426411004063),(725,8523301065852391047300),(734,15436906723),(736,76775349870719781284741294),(742,1035937876733272169),(743,9297771557680960929864),(744,16980582581),(748,756671263690883112),(749,1062977070777794724),(760,120960574365829),(763,6308945939),(766,9408825870374541697174),(768,1044947826982289544),(784,16980025503),(794,981902929958609095),(796,139104664338552),(800,1139534415615606868),(803,9113547359708362563741),(805,123709756711071),(807,11811676221),(810,200118431744044),(824,2150150837085292667578302660231172),(825,50583239294995),(837,382838957433856029),(838,140204243230897),(842,3726494533608875991045),(843,1148555359906750654),(846,252230719546728493),(852,572008833883766822),(870,1022421581635739802),(875,69822545518633),(876,1540255),(881,4095636594410358423596),(883,851227062575734813),(890,3837359656632179826705),(891,1139528917520589001),(892,544996034964144169),(893,1108005919286091926),(894,2040040),(895,274854729019115366590001463342),(897,14429708424),(899,1148544913472061599),(900,8191336271656999526550),(903,55529364168745),(907,16980345005),(927,140203706269886),(928,3837377681477190885412),(929,3837377677628765970468),(930,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(934,8486403079601895841820),(935,1135033563357323369),(936,1823994134176776196),(937,1842008532686258180),(938,3984965149814021595204),(939,1144031411797172311),(941,631406847849362325410199158806),(943,116011966808201),(944,981897982156275784),(948,3252503),(955,16980091054),(956,139100905971886),(959,9334710100518767632471),(962,3350821),(963,9335115478367945072816),(964,3252519),(967,1769972931565568044),(968,14352044320389790793794),(969,1783483730447679532),(970,14499618272979467206722),(971,1819512527466643500),(972,139103322153167),(975,9076811512392852299977),(976,9335097446924119433361),(977,140204243271857),(978,3910984495092820459548),(980,3350845),(981,1139547610292060360),(983,486445391383273513),(985,3984965150914137202761),(986,64078898002561989708546101),(987,604183655986723406334272274580),(988,140204243140780),(990,1523889),(992,2089141),(995,9335169517714511872120),(996,9150661540731674001528),(998,14794766178158820032578),(999,14942340130748496445506),(1003,139100369068205),(1005,140204712648885),(1007,1062963875161890992),(1009,722987208338893936035987955716),(1010,3910984495092619059228),(1011,3910993503941141241884),(1012,1071983720276877513),(1013,9371648620261259255829),(1015,140204712960191),(1016,123709488226505),(1017,756685010740740136),(1020,224307687555116),(1022,50583239565331),(1023,1026900988382969956),(1026,9335178535358992711837),(1027,954843394345042004),(1028,138548264091780),(1029,1143994578694602878),(1030,963850593599782998),(1031,1035908187637710950),(1036,114358941221000),(1049,139102919499976),(1057,55528894308372),(1064,711649014467035166),(1076,74770951897138),(1078,1008886589873487968),(1079,1139538264174731440),(1080,463901551501844502),(1081,16980222109),(1082,9372008966515297222862),(1084,16980091057),(1086,9076798001593970114583),(1097,2576128482901506729126833940480006),(1102,1026879545892577353),(1110,9150611998933997396054),(1114,125908377215123),(1115,3984965149812410720297),(1117,31435797858561011640344612),(1118,1139538264443338948),(1119,31435797858561011640344617),(1120,9335034403677772824780),(1121,127008694149255),(1122,1148557009174118615),(1123,1026930674324283433),(1125,17613609731753707957505723450309787652),(1126,16980025520),(1127,8486484173537817460935),(1130,1116972980930379896),(1132,1117012568181407864),(1134,125909182521477),(1150,140204712984807),(1169,140202833797321),(1171,1556625),(1176,140202833797328),(1181,103365905580191),(1183,1148553159339401373),(1185,1098995421161267333),(1189,463922444504809545),(1190,8523726907),(1194,69825297276990),(1198,463922444504735766),(1199,1302685),(1200,140203706269907),(1202,67624126316566),(1205,123709958004941),(1206,66524614664214),(1207,391847256200224799),(1208,139102516404381),(1209,851279296895164548),(1211,1182081066944893463247604465536724147982450694),(1214,1071986468653228208),(1215,9002970490153102114949),(1216,73753182900152591254454440),(1217,1108012517094449353),(1218,130306355789908),(1220,123709756727509),(1224,123709488152735),(1226,1148510823511015556),(1229,138549069013015),(1232,9335151505515361149124),(1233,73753182891143743537709225),(1234,66524010545172),(1236,1108009217821393055),(1238,9003024534998502449353),(1239,1148557009576886460),(1242,2040009),(1246,954868135906754644),(1248,1540265),(1249,15101296841),(1251,139103590645948),(1252,139104663568468),(1257,140203773083820),(1262,968384434159108228),(1266,990909029500035205),(1268,17114202271),(1270,1139531666433941652),(1273,544983387828822047),(1274,16711868629),(1276,1044947826982305928),(1277,995412629462950021),(1278,139102986592444),(1279,139101979771037),(1280,959379434061930643),(1282,9150634525732254580777),(1283,139102985756733),(1287,1040455223410835663),(1289,990895282651799685),(1290,46733808001044),(1292,1144019321397502110),(1295,9261373532570748764310),(1296,1556649),(1297,572008835561537558),(1299,118207634505758),(1301,110512261349512),(1302,16979984541),(1306,73753035317191153860919429),(1307,9150287688079015387221),(1309,31434764786843090300485639),(1310,9126993941),(1311,10537205893),(1312,92367097372725),(1314,1148557009711120606),(1315,490934144717955118),(1316,1139538264443338916),(1317,108313439338637),(1318,32989107363876),(1320,70126220505421030774784056),(1321,1139531116677685405),(1322,34088618991654),(1323,463926291520200745),(1324,31435797804513967284232230),(1325,436895898602479645),(1327,12752126013),(1329,130857454665901),(1331,1148538315932745878),(1332,454914145604223049),(1334,3394583746320766631956),(1338,4058752127206357925926),(1339,2656412220204165152772),(1341,463926290513526825),(1345,436895898602283028),(1347,436900846605959197),(1348,122602056810528),(1349,1148557009711120574),(1350,139102516822173),(1352,117112082825397),(1353,999903581552361495),(1356,8117526774614909689990),(1357,936835043887792261),(1358,139102651064477),(1360,127008694263967),(1362,1114135),(1364,999886538451083406),(1365,74357719601440902302277839),(1366,572010485164269597),(1367,1108007568553975958),(1368,10067542025),(1369,1139544860908830877),(1370,8191070527389523140750),(1372,954849988260298775),(1373,1071984268556165296),(1374,1098996520874180756),(1375,262463237855265752723526688774),(1376,572023678968438815),(1377,130857454641328),(1378,631423777755100336306609701014),(1380,1044948926493753519),(1381,105010273099817),(1383,1013420430366113928),(1390,8191340761509711290518),(1399,3800484189480675614761),(1402,7379508363184359145493),(1405,3394583760616297144391),(1406,8412417914134711410709),(1408,123709488234655),(1410,15101313231),(1412,15101255887),(1413,15101173917),(1414,123709756727453),(1415,463918595878494230),(1417,3837174991453258162181),(1418,1026930677478531177),(1421,2040039),(1427,51682885550111),(1432,1035937873579024425),(1436,139105000005820),(1441,9408911461310067622054),(1442,1035953272043544681),(1443,887266306565939208),(1445,140204511650014),(1446,124809201172684),(1449,1013430327111630998),(1453,139103456428220),(1456,468430992873914404),(1457,454914145604149268),(1462,117658348609669),(1463,66524480446484),(1464,9335047913926496157736),(1466,959359089606967336),(1468,139102516814029),(1471,1135011022027219100),(1473,609136323133309965396133789758),(1478,1148553159809417388),(1479,1067410293070250052),(1480,1135032463845400645),(1483,9335169515514951745656),(1488,8412616104406569263134),(1489,8412670170691841892436),(1491,140202833838287),(1495,1135032463845695593),(1497,454896551471783977),(1498,860283745827127432),(1499,1139534415614607388),(1502,3136252770294392332308),(1503,2150190453584585897409895756611588),(1505,16979984551),(1506,12617908287),(1507,954849990944653375),(1508,69825498669118),(1510,140203236368585),(1512,59543433993684369912799273),(1515,53332421550148),(1516,572010485097168925),(1517,572010485097603104),(1518,1148557007630352543),(1519,1148557008100319422),(1525,468430992672604201),(1526,69826371133471),(1527,3837377684225433083974),(1528,1148557009576632508),(1529,1148536116574019785),(1530,77078356169943726322843768),(1531,2039977),(1533,2150187976797812961937824321626118),(1536,140200350449823),(1539,30528070422134867668312072),(1540,1148557009576493229),(1541,4021795574921199894572),(1542,3910970979345934680080),(1544,1040453574143418569),(1547,58830852235300),(1553,140204645933158),(1558,1135029716073299998),(1561,1148545463832150192),(1564,140204713017525),(1565,468429892825489444),(1568,8523702366),(1571,140203236507838),(1574,1148544913740849353),(1576,572024229395554336),(1581,1040449725718405270),(1583,105011884277854),(1584,468429892288651341),(1589,1022374296796299300),(1590,623995532539951397781544075412),(1596,981902380337037398),(1597,9335169515514481582200),(1599,1819515279198765102),(1601,12752224401),(1605,1040449725382860936),(1606,1117012568382709880),(1608,139103590383803),(1609,1144052854421200991),(1617,122408425186410819356295234),(1618,119688342092277903713206338),(1619,8228216247351033626654),(1622,1540241),(1623,9076870068535266394151),(1626,968391031363379333),(1627,1040453574143320214),(1628,70126110207819738898301060),(1631,70126110207823587592184006),(1632,7674750867053080666247),(1633,140204712829133),(1636,3837359659931050475552),(1637,70126110207819738898407560),(1638,1067478469435760772),(1642,140202431144134),(1644,1076486768202145926),(1646,50780714031842564631756829),(1650,123708951306399),(1651,67102983763327300746215558),(1656,13490364549),(1660,139105000005852),(1670,1035953266741813289),(1672,118207433212039),(1674,609136020496080754009288392838),(1676,13490184327),(1678,1148545462221480112),(1679,14429520007),(1682,14429888659),(1686,16712122597),(1687,1108003720128938134),(1694,10810269458237556883522),(1700,1098999269653364869),(1703,9408884439714182586569),(1705,1114133),(1706,2040037),(1707,140202632265903),(1710,8781695141208057897161),(1711,423386197487042582),(1714,140202833731774),(1715,981901280825409620),(1720,139104060407965),(1722,1212439),(1728,1139548161054703789),(1733,16980582615),(1735,1098995421161300116),(1738,1148544913002610895),(1741,1148545463832068262),(1743,67076786634805),(1744,2039913),(1747,1108007568553951367),(1750,1108003719927357575),(1753,8560329692229227577479),(1754,138003609215111),(1755,314468809833471633322033012780),(1756,1071986467646464175),(1757,1031445275242733749),(1761,15089819494550180372486),(1770,544991083806138388),(1772,84023517582451372263194642),(1774,129757943029936),(1779,436900846270406673),(1780,436900845800644625),(1782,139104060465309),(1786,954875284611965065),(1789,436900846605951005),(1791,1148544913942175945),(1792,70126220951342272520454278),(1793,140204712976574),(1795,31434322064983672003805220),(1796,1556541),(1801,123314344747336099095494722),(1802,371426745878137341447403544612),(1803,3911173669917139836969),(1804,463926290714894377),(1809,463901551300517910),(1810,139101979844796),(1814,9408852905719624155286),(1816,1144032512986611838),(1818,954862087519248519),(1826,1040455223679312073),(1830,8523538463),(1833,81921736933429),(1836,53332622811168),(1837,1116979029250982008),(1838,252559716987521837668862312452),(1839,9371954918371362455710),(1841,1135017066924613713),(1842,2150158272886700134584118252052486),(1848,572017632325853246),(1850,1008926177124515936),(1855,626471413061271037147977580700),(1856,3726494533608876089364),(1858,9408979019155319259326),(1862,16616688734915021052845882554951286790),(1865,572004986935435337),(1870,119687567288493311217205314),(1872,120960574890117),(1883,3800484173536414793769),(1885,56629010014249),(1886,118211795378312),(1891,3394583752918373408805),(1895,10773132750418941878293),(1896,468429893160902701),(1897,118208171507848),(1905,3837386689776091471913),(1910,572024229798355023),(1922,103913849036853),(1925,139104060448925),(1930,8523595835),(1931,554003234286264358),(1943,544982287713116165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19741ffca530135 0x127e28b83cf105a 0x225c4b2810508ea 0x212c1fc873112aa) (w 0x8c0bb888b036e 0x21e41ab447585ae 0x21cc1ff44b986b6 0xcc425c889687ff)) (q (w 0x3641bf447588ea 0x2643b387950e92 0xb540034099893a 0x12ec6cf80cf01b3) (w 0xffc41681e70132 0x22042f38897093e 0x6dc42583f91122 0x153433584d105ae))) (q (q (w 0x1c9c39581771116 0x1fca04cc02308ea 0x1c6788d191a4a 0x6dc4258a5503cf) (w 0x1cac04c82d585ae 0x225a04cc02308ea 0x6dc425837f87fe 0x11ac26643ff87f2)) (q (w 0x145c16a872b0b3a 0x1b2c0ec83ff105a 0xefc37885f90a0e 0x19a404c888f0c4a) (w 0x26601181771116 0x69c17d875f0e05 0xdf444642d5823a 0x90c18484271b6e)))) (q (q (q (w 0x3bb439783710352 0x126c25f8a6d0582 0x36c44b86af0d4e 0xb5444781e714b6) (w 0x6dc42588911102 0x145c04c82d70046 0xdfc41681771116 0x125c0db884b07f2)) (q (w 0x48c06140998962 0x27b404d870d0afe 0x1b7444484a30dee 0x221c44b85d916e2) (w 0xfe40db884b0132 0x642061c499112a 0x391423241778772 0x6de081888a8323))) (q (q (w 0x79e2e680a91629 0xb5644380031111 0x165c3ca87fb0469 0xc2ec423588da) (w 0x223c58d889486fb 0x8061c7820086ff 0x1cea1fcc4991129 0xd2a232c67d1b72)) (q (w 0x15f415c434b8b0e 0xadc00342b98822 0x8563708214856f 0x11d649e806511f5) (w 0x6ca123c621048d 0x8ec42a88f70222 0xcc413083490fde 0xc03284751c06))))) (q (q (q (q (w 0x3a4c37141b385d6 0x3c54354895503b6 0xbac2f185511ce2 0x12e4229823b0662) (w 0x6cc4818e4d10aa 0x2154123800300ca 0x1940d989031c9a 0x9dc1be41b38006)) (q (w 0x158c1be41db8366 0x240c72688550366 0x6ce001806503b6 0xcc42298ab91445) (w 0xc0328325068a 0x20041b341db8aa2 0x39645ec82110f9e 0xc1f2847507b6))) (q (q (w 0x359a108c5510e4a 0x48427682971592 0x169442a850d083e 0x27fc72683db0b42) (w 0x237c108862507d6 0xf9423a84d10366 0x76c2a8800300ca 0x257c42a41218bc6)) (q (w 0xc0328e4d0423 0x21543d0881c848f 0x20dc31281950332 0x4840d9824711be) (w 0x4860ed800300ca 0x91e0ca86d910a9 0x8440cb8cad1039 0x13440ed824707d6)))) (q (q (q (w 0x2b2c00341db8176 0x9dc3e08c8306fa 0x240c1938197103a 0x942108c0bb03b6) (w 0x168c14b82b50832 0x215460084930692 0x76c48183270422 0xd2449342118176)) (q (w 0x6540cc8855103a 0x76c4818211106e 0x270c46f41db8176 0x270a108c0bb0366) (w 0xdf2123c0bb176e 0x91c46f84af1382 0x3c2c4c2821111f2 0x13441f58bb7064e))) (q (q (w 0x261412a42118176 0x237c30c84410db2 0x19045db8ce508fa 0x221c47d84d107ba) (w 0x1a7a123c0bb000e 0x11ac26980bd0802 0x169c170829b130a 0x76c0f08e190b42)) (q (w 0x1c15580bb09a2 0x7e448141db85d6 0x13440ed83d50242 0x4862ca850d0176) (w 0x261413f86db1301 0x8dc30a88df0536 0x2ec44384d10c32 0x76c090824683b7)))))) (q (q (q (q (q (w 0x388a0fcc0bb110e 0x215447c82378222 0x110414d81f90762 0xf743208bb708fa) (w 0x1c15581db0242 0x221c17588fb09a2 0xf744e180970176 0x13f4498409789a2)) (q (w 0x76e08f8c5a8243 0x1a0fcc2d1000d 0x1b7c00340f981f2 0x9463728006848f) (w 0x1a12ac2bb065d 0xaec0e841c98392 0x75e15d81d683a3 0x1a15ac32b000d))) (q (q (w 0x1f5c00342d19522 0xcbe3bc80068657 0x1a1a2c2bb16fd 0x1f6c003400f801e) (w 0xdf66dd800686cf 0x1a074c0e9000d 0x2a6400343b1996a 0x406080800687b7)) (q (w 0x1a1f2c2bb1c69 0x17440034401919a 0x107e15d84508833 0x7aa228c2bb15e9) (w 0xaec4b941eb8576 0x125e31080068927 0x1a009c013000d 0x30e4003409d813a)))) (q (q (q (w 0x80615d8200800f 0x6e61c08a150371 0xaee47f8b1b11f1 0x23cc42a8e4d1379) (w 0x270c01d83f48703 0x614484403b891e 0x57e0af81cc830b 0xc620e6c33d12d9)) (q (w 0xf4c1ad415f82be 0xccc19c879687a7 0x2c3a8876b022a 0x127e19a889287eb) (w 0x133603280bb10a9 0x134e42a80bb10ad 0x13b615d80bb1211 0x34ba277c4a317e5))) (q (q (w 0xdaa288c3c11982 0x1022289cea101ce 0x1acc2888ea101ce 0x120c1c48271135a) (w 0x2d4c00a42718946 0x2b3a241c3c109d2 0x144c1b48d2f024e 0x3a8413884a3049a)) (q (w 0x47c241412781ce 0x49c35984c506d2 0x9c42518ea101ce 0x131c1c88368824f) (w 0x49c26486b3049a 0x142a126c2710946 0x5c2b585090192 0x1acc35a879f049a))))) (q (q (q (q (w 0x128c13881270992 0x5c08c84e88193 0x49e064852d0a42 0x130c1f7804b0795) (w 0x12c4bf840e8097 0xf1c1dc81cf0946 0x123c09380c90ae2 0x14bc290852d026e)) (q (w 0x123c580404b8192 0x357c2ae84da8193 0x237c257844c824f 0x2fdc44389b51aaa) (w 0x23ca126c8ff039f 0x2faa126c24d0206 0xea4138c2dd0d5a 0xee60f0860f11be))) (q (q (w 0xaec2ca8067012d 0x1b6c04588868797 0xf2c46f8ba30c32 0x237a045c8f90576) (w 0x23cc04581b30796 0x291a045c2bb11f2 0x3aec3d7826305de 0x1c47b8eb70472)) (q (w 0x197459c88f90cfa 0x1c2c701801f1516 0x160c6b3841b1202 0xbac1f389bd0afa) (w 0x1ce2003c9030dde 0x6ce37787110afa 0xfd2177c5630999 0x127417082dd07d2)))) (q (q (q (w 0x78413842dd8d5e 0xf2e30b874084e3 0x4360ef810d05c1 0x120e2b9896b1261) (w 0xe2c32c862f0bad 0x130e0378d10895f 0x133625c85010db1 0x222220cc4191221)) (q (w 0x242420c8bf70606 0x355448789071636 0xcc425c4303921e 0xb7635582dc8833) (w 0xd0e1a187bd06b9 0x1bcc30781851159 0x394c18141859112 0x136c6ba896c89b7))) (q (q (w 0xd1c1a18309033e 0x29520cfc3030662 0xd0e174826b04de 0x136e489819f1441) (w 0x33c0be810507a5 0x6144848b6f03c2 0xd5c14b84cf0612 0x2224175819f06b6)) (q (w 0x5ac26d89130606 0x414004416b9226 0x616392816a8013 0x4ca0cfc0f309b9) (w 0x1d7c1f783bd087e 0x187c1da838f116a 0x128c1c783f707de 0x151214bc8b50ebe))))))) (q (q (q (q (q (q (w 0x18bc10043b5885e 0x13043af81328403 0xbf2100c201116a 0x268c1f9843108aa) (w 0x1b2c1c786e10c6e 0xa5c45a875f094a 0x11ec17e42018402 0xa5c100837d085e)) (q (w 0x36ca100c8b5094a 0x1bc1b542978c3e 0x84a1bec3f707da 0xf042e785a700ae) (w 0xfcc27d84ff0a4e 0x16fc0378015052e 0x14340cf84b107a2 0x124405c842f08d6))) (q (q (w 0x250c317837d08f6 0xe3c10088b50dc2 0x1514040841e80af 0xdac20a836f07e6) (w 0xdf4217848f00ae 0x67c05c89430c5e 0x1b8445a820105a2 0x129417e4057871e)) (q (w 0x12bc73a40b9894e 0x17620cfc6c50e22 0x85404d4201822e 0xa5e2e68b1503ce) (w 0x135a168c103112d 0xb4444480231c9a 0xbf6020875285a3 0xcda1bec7250045)))) (q (q (q (w 0xa5c44443378ab2 0x2a7444442978402 0xa5a1c7c8970402 0x61a14bc8971066) (w 0xc042c8805308a6 0x14e08f8da709ce 0x1af410b8cf91999 0x2dd4073815700a6)) (q (w 0x13242628d490466 0x1b742518717075e 0xb44419845f071e 0x14e44b82011112) (w 0x55e2a4858519b9 0x10dc09583a1037d 0xdc4556884b023a 0x55c1e3843f157a))) (q (q (w 0x8c029850d16e2 0x22141c7882d052e 0x80444482d11116 0xfe406188970dba) (w 0x2c24244847e80a7 0xb540abc5b30b5a 0x221c04c85e30b9a 0x6fe24c889500a6)) (q (w 0x271c41680750479 0x220444886571ae2 0x126444a8053110e 0x6fc100c88b112e) (w 0x55c44441bf8046 0x225402988870072 0x8040df888f1636 0x12a427041578046))))) (q (q (q (q (w 0x6fe1df86f10a92 0xf5a100c7c30189 0x13d2119c37308e2 0xc2411e829781b6) (w 0x35c44e383cf105a 0x195c029888705ae 0x8a0dbc897036e 0x55c01c888b0aa2)) (q (w 0x14c44381b71112 0x40c444415787f2 0x225c02988870072 0x32a0dbc499112a) (w 0x224406780e9007a 0x34f2074c053110e 0xa40de849b06e6 0x2954021896c837b))) (q (q (w 0xb4606380ca8087 0x22044488ca50086 0x14ac29f809b0886 0x55c286859d112e) (w 0x221c44282d7112a 0x22640db888b00a6 0x17ac52a438f86fa 0x1674395838f0466)) (q (w 0x222c44a81e70a1a 0x226416b8885036e 0x26c054888f06fa 0x225c0ab852b0a7e) (w 0x14c44381171112 0x47455a87f2871f 0xb4404a803d1536 0x15242ac8ca51096)))) (q (q (q (w 0x14c44388811122 0x2054238846b0886 0x2f434f43bd88e6 0x195c334838f08d6) (w 0x2bec2f6438f912e 0xef439686a50d4e 0x32921dec053110e 0x1fc25d83ad018e)) (q (w 0x1fe35286a70bda 0xca40b681430055 0x14ac29f809b023a 0x14342ce85591096) (w 0x167403f872f0662 0x22540f3838f077a 0x222c28688811122 0x2a44478885036e))) (q (q (w 0x55c295853f0136 0x221c08b8889112e 0x12641be889900a6 0x12fc1bd81bc80ff) (w 0x29b427a824314b6 0x224403f882d01b6 0x14342df888105ae 0x22140db888b02ae)) (q (w 0xdf444c8053110e 0x212c266889680ff 0x222c0ab850d155a 0x20b41be8899036e) (w 0x1fc07480d882db 0x22640db888b06f6 0x5b4286888506fa 0x1fe061889702ae)))))) (q (q (q (q (q (w 0x6e2074c7950401 0x1043a2415781ba 0x3184119877d07be 0x9424e8c0b0376) (w 0x1d04534824902db 0x6e65eb875506f6 0x302c3c28ecf0b95 0x1c820ddc5151c26)) (q (w 0x6f638086a5171e 0x10aa060c2490181 0xd043c881bb0fea 0x2f5c2868515037a) (w 0x6ee12380c10612 0x6e60dd81b9097d 0xd020ddcec70e81 0x172c2e38c0b0d4a))) (q (q (w 0xd0460585c283cf 0xaf425e86a70d56 0x6e40dd851503ce 0x3120dccbd70182) (w 0x170c3e186a5046a 0x145460587950f66 0x195406387f683cf 0xf5c2e183a70403)) (q (w 0x79c1a0846d0d4a 0x96413342498a2a 0x1d9c09d80c5022a 0x370c3a487710f96) (w 0x16740208559018e 0x302c630823307be 0x6d4124875506f6 0x55c5de80d51176)))) (q (q (q (w 0x2f5c26888811122 0x221c03f888d05ae 0x5b4534404180a6 0x2f5c3aa837b097e) (w 0x79c0de8340818b 0x91c5eb80c50a1a 0xd0411a80e88277 0x10e4352851501d3)) (q (w 0x55e5eb87b30b86 0x3a209dc2450275 0x2d843a08c3b0d4a 0xad40ab813b0b8e) (w 0x2c545eb81b90082 0x13440ad88811122 0x221403f888d089e 0x226444b8053110e))) (q (q (w 0x1061fc83ff06fa 0x223458a860906fd 0x26a074c88500fe 0x222c5868b091616) (w 0x30c58a40418082 0x10424c889505aa 0x1352020c05300fe 0x36c062409b89a2)) (q (w 0x55c3a08b63048a 0x8c442844f01d2 0x6dc44585170132 0x14c44388811122) (w 0x104416807f111a 0x186451d40238136 0x12c405d815e8083 0x2ec23b890280a7))))) (q (q (q (q (w 0xc0a03fc1031226 0x93204cc0bb00a6 0x22c2ca8067012e 0x40c04c847711e6) (w 0x33418b815480cf 0x23b44ae890e812f 0x15e459384d28137 0x15941cb40c38a92)) (q (w 0x40c0af827705de 0xe5c395894a818b 0x1be45f584170d56 0x30c06280230772) (w 0x237c04583a90c1a 0x19c081809902be 0x22a061c2e90f32 0x30c0818099049a))) (q (q (w 0x28c43740c38f32 0x128c17285690ec2 0x28e302806511c2 0x28e051836111d9) (w 0x237c05d810311c1 0x28e06180670146 0x183408180530115 0xb1c14d40538146)) (q (w 0x184c01180530206 0x4fa029c0a30c32 0x702066c8d91636 0x18e427c87c704da) (w 0x14cc29180cc81d3 0x181401181c10c22 0x33416387aa819b 0x33631c860501d2)))) (q (q (q (w 0x368427c883311b1 0x40c30282a310de 0x3a603380c300a6 0x8c30b844d120d) (w 0x14c08180cd01d2 0x14e06180670146 0x28e05d824d0575 0x1b1c386839503d5)) (q (w 0x195c4e38cf90d8a 0x2ec32080a302a2 0x28e06180670606 0x28c5fb847709f1) (w 0x227447440a38206 0x2bc24f8396819b 0x42c08989851d0a 0x1104334826f0662))) (q (q (w 0x8c37c827107c6 0x23ec46f80c50752 0x57c10886410116 0x19c00281030132) (w 0x28c17480530186 0x3e41c0405388ee 0x125c06c83570656 0x8f408180990802)) (q (w 0x1164555405380a6 0x22e2508b0e80cf 0x2af204cc33312dd 0x7417e402d805a) (w 0x211a00ec3df07ae 0x2ec48940a3852a 0x10442a140bb9206 0x88c01140c3880e)))))))) (q (q (q (q (q (q (q (w 0x3661518022818b 0x20d2074c1c90045 0x20d209dc853155a 0x145c41a40ff81fe) (w 0x47c46a415591be 0x154c42a41578232 0x1b4011416d91ea 0x8c13c8e2280db)) (q (w 0xcf475d41b78556 0x8c52b892a8373 0xf445fb8d2d1722 0x1bac6c589350626) (w 0x2c6c04e81170606 0x27d448041bd8de6 0x266a0e0c1bd1b16 0x6dc495870f0a9e))) (q (q (w 0x1bf45fb862d0046 0xc0c58d809d126a 0x5420dbc6f30382 0x7041818bf70c5a) (w 0x26d40db86fd0de6 0x5440e782ba82a3 0x1bcc0e08303036e 0x18447714151837a)) (q (w 0x6f60678e80836f 0x520e0c0f30a61 0x8a0e4c5390a4e 0x6f455e41cf9456) (w 0x5f20f3c2e90556 0x1acc69781eb820a 0x18f401181e103ce 0x203c1b4836b07e6)))) (q (q (q (w 0x3af468f87ff0b56 0x16aa0f3c09d00ae 0x133c55d4211834e 0x186c13286750312) (w 0x1c5c217869e8447 0xc6c1308e750cca 0x6cc26786ef1516 0x1b145a542338cea)) (q (w 0x247a11ac5830916 0x27cc04e42338466 0x21641988b1b123a 0x8f611989050692) (w 0x186c1118d4f033d 0x1cec36286b50466 0x67e33a86ed047a 0xd52122c1111abd))) (q (q (w 0x101c22b869f0842 0x8f462383dd099e 0x24740cf82330cea 0x27a42c6419f9636) (w 0x1c4462384cf033e 0x19d4376823d0e76 0x6ec45f419f8466 0x6941bb83f10966)) (q (w 0x6ee01186151482 0x396a11ec29f04bd 0x3602072c15101ca 0x94070424d8cbe) (w 0x64c32581d281c3 0x10c06541938a42 0x18c445e41d3854a 0x97e3128e0084b3))))) (q (q (q (q (w 0x139c0d083090461 0x5f43298105149a 0x97c09f81e10f5e 0x20341b781bb0ec2) (w 0x103c1b6836b0efe 0x1ffc0d88409082a 0x6f209fca410046 0x201c36e84cb0556)) (q (w 0xda41b68a41027e 0x268209fc0230ffe 0x68c16041a18db6 0xba4404813f0546) (w 0x274155815111aa 0x5642ef41a3819e 0x2af406781a30cae 0x54446a8065101a))) (q (q (w 0x1b741b4836f013a 0x18f401141a39012 0xac2bd8c5e8377 0x230412686bd0e02) (w 0x102440484150346 0xa3c405822f081e 0x195c2ef849303a2 0xda41b782590db6)) (q (w 0x4fc40441bd9012 0x28b402d413f837a 0x201c2b182a310a2 0x16e09f88090346) (w 0x4fc02d89951015 0x16c029886c80b7 0x362c46c405b9012 0x10540d188c100b6)))) (q (q (q (w 0x16e20784091012 0x13b209fc11708e9 0x3f405041a387aa 0x3f620382148143) (w 0x4220dec6ef0571 0x1bbc1a541098db6 0x8be32286fe842b 0x385a046c2810119)) (q (w 0x6bc338423185ce 0x96600283f4849b 0x8a12fc2990045 0xa4401141c38386) (w 0x9b6150802284cf 0x8a137c6310045 0x18ac01142778c4e 0x1f603e802284f3))) (q (q (w 0x8a040c0810045 0x7b4011407780ee 0x7be0f7802283db 0x8a0e2c1c50045) (w 0x86c011407b80f6 0x86610c80228437 0x8a110c2210045 0x7d40f84023843a)) (q (w 0x7460fa81d083e3 0x272041c1f50105 0x114c18e41f580b6 0x175c12b81d0843b) (w 0xbb404e42578bba 0xa4604083f28503 0xbd214ac3091499 0xbfc12a429981b2)))))) (q (q (q (q (q (w 0x7c2150c35d06b6 0xfc12c427b84f6 0x74434985de807f 0x95e06c829f04ae) (w 0xafc14686af05a5 0xa8e02983dc851b 0x17e430181f104ed 0xad65a586750d8a)) (q (w 0xae638683271009 0xaee12f82670471 0xddc1e58179117d 0x23b20bcc6170362) (w 0xaf620884070e12 0xd42163c00d08dd 0x1b409842d380ee 0xb5e03288de85ab))) (q (q (w 0x3972172c06d1a3d 0x39c0fa42ef81ba 0x73608281cc85fb 0x522181c9fb13c9) (w 0x13bc1818cd50a52 0x51e0a381ac8293 0x3120d6c0770929 0x36b40f9431384da)) (q (w 0xc5e68a8d2e83e7 0x2af2195c3b507dd 0x20409843418732 0x131c2f8839c8697) (w 0xd5e2058e5f0992 0x63a0e6c1cd10b1 0x85a0c7c4e30032 0x128c6d383c70392)))) (q (q (q (w 0xd86231897c8393 0x195c05e81c90b22 0xda627b81d08393 0xdae1c5862f0c01) (w 0xb218bc4a3062d 0x3a40fc402d8062 0x3e128800f056e 0x247a018c1050695)) (q (w 0x54448e84d107ba 0xa401389a481d3 0x24841198916804f 0x7e607489048053) (w 0x1f7a0d0c5bb0341 0x364516423388aa 0x82402f8c0c8697 0x2bc068856114b2))) (q (q (w 0x3a04055830d0616 0xaac34a870f0362 0xdbe377801e80bf 0x26921bec6ef127d) (w 0x6be12c81af1626 0x1c64197842f08c9 0x91c385865d17e2 0xdfe17684f4848f)) (q (w 0x29b21c0c36f051d 0x6c417680db0a2e 0x3640e180228717 0x8e03d81bb07ce) (w 0x1140d5810704b1 0xa240b0818d040e 0x78434c86a30cd2 0x177a022c2e91d76))))) (q (q (q (q (w 0x75a03dc65903aa 0x266c142418d84a6 0xbac6af41c38662 0x11745a1899b03b2) (w 0x1a5c62387110b1a 0x19d40c285530386 0x128c6d6417b82f6 0x10bc21684c48387)) (q (w 0x160c5a686610d3e 0x1b1435b82611696 0x6cc0e186031686 0x19d40bd84a30792) (w 0x1c3a0bdc4cf0dda 0x219404e8c010612 0x164267892b02f6 0x15240db417b9202))) (q (q (w 0x154c59341b7882e 0x7560c283a90387 0x3cc1da82570d3d 0x363c26285b50cd2) (w 0xe845f581610cb2 0xc042738015072a 0x128c04e811f037a 0x15c47781d50dde)) (q (w 0x2404006892b0dc2 0x5860bd89350c1e 0x24f40eac2310139 0x6de1d481b684a7) (w 0x23bc12bc0571255 0x2f340d9813684b3 0x75449a42858cea 0x15c277892b050a)))) (q (q (q (w 0x756480893d11de 0xc5c142c10510e1 0x24d41e8809d05da 0xd2462342898dde) (w 0x24aa1c7c865185a 0x28407e884700be 0x2740528d950022 0x1864251893d11ae)) (q (w 0x33c16440a185d6 0x1c3c74088470612 0x4dc07e892b00be 0x235c04e82ab0602) (w 0x28417584a3127a 0x186414486750366 0x1bbc48081d507a2 0x139c1d08bea8143))) (q (q (w 0x7840f585b70dde 0x43410041d58946 0xfc42e588bf0182 0x186c4958b910362) (w 0x23bc20d8ac30c32 0x1b142c18c4d026e 0xbb446b8697188e 0x19d40d984cf0556)) (q (w 0x1fe2100c4b10632 0xf2c3a985cb0852 0x295406e80d503be 0x2ebc47781b107e2) (w 0x214283892b1722 0x9841a3823b03e2 0x19d41c782010662 0xc6404e82ed11ae))))))) (q (q (q (q (q (q (w 0x18c41341f18962 0x1a7c0d4848d0412 0x2dc32c807b11de 0x1ad43628583026e) (w 0x1e8c0d9873b0e7e 0x147c02240638dde 0xd64477868d0d1e 0xc5405f865910ca)) (q (w 0x299c423813706fa 0x17cc35583a114b6 0x19a433e867b0bde 0xcc4438810500c6) (w 0x7841188a551256 0xbb40f889350c1e 0x1bbc08b893d013a 0x1a82022c4b10632))) (q (q (w 0x293203dc67b09fa 0xc941ae40b785d2 0x7c61748a54826f 0x88410d807703ad) (w 0x7c60f8828983b2 0xb264e3827f0211 0x13d2192c6570f0e 0x7c419883550612)) (q (w 0x12c43f58517064a 0xba413b834b1092 0x7c606c8137013a 0x3640178bc30435) (w 0x109a0f8c1f104ee 0x12fc184892d06e2 0x26940d484f516c6 0x3121a3c2e911e2)))) (q (q (q (w 0xd1c0dd808102b2 0x36404e87eb0a2e 0x79a0acc34b1092 0xd1e25180811286) (w 0x7d40ec81eb0359 0x2af20f5cebd0432 0x20a40738473168e 0x17403b807d03ea)) (q (w 0xd1c0b188f103d6 0xbc48186dd05ca 0x27406c81f102b2 0xc9c3458848805f) (w 0xb240f141598612 0xbb40ac84b1017a 0x1d0c0d241e3813a 0x186c19241a58362))) (q (q (w 0x389421341eb817a 0x29b418481a91cfe 0x24b432b86db06fe 0x12c41c5851701b6) (w 0x7b40ce41f185da 0x78453a419d84ee 0x5400b81f483db 0x14941fd40118022)) (q (w 0x3c200ac6ef0ae6 0x298c13940178d66 0x42078c6751866 0x2152090c121037a) (w 0x34c00841bd93e6 0x3b417f82550326 0x27417a835d06b6 0x11f400840d381b2))))) (q (q (q (q (w 0x9dc06c8c331586 0x38b20c9c67509e2 0x1bb415a860300aa 0x2d2c362867512c2) (w 0x198434f40558ae6 0x1541e280110912 0x9ce076801080ab 0x219215ac4f1086a)) (q (w 0xb264a489350372 0x16b423e85210021 0x9ca192c5b101da 0x42139cb091312) (w 0x421bfc64b0af2 0xe3e5848b0d1616 0xd7410d8a1906b5 0x3b41bf827701b2))) (q (q (w 0x196c092421b864a 0x7640be4125838a 0x16cc21d8010864b 0x7d21c2c7f1070a) (w 0x72036c06d00ee 0x8aa1ccc0d5096e 0x169a1cec3330672 0x3364270417f82fe)) (q (w 0x1cf439f86c71b6a 0x5fc2ce43ad8dde 0x25604a801082ff 0xed642383811079) (w 0xc241b7868b108d 0xbd404e82e906ba 0xe0442d42f581b2 0xdbc1ae43b990ca)))) (q (q (q (w 0xbd406c8901077b 0xbd408b818485eb 0x21540b68b26878f 0x36446f83a913d2) (w 0xbd41e388f911e6 0x27a419881bc82db 0x57c06c803906b6 0x5b604e82f502da)) (q (w 0xd4a0dec57d0021 0x28f417042f584da 0x8840d481d9134a 0xaac1748081018a) (w 0x5b60b680d90376 0x6ec04082870075 0x5b60b6809c8077 0x20414883930421))) (q (q (w 0xff40f783bf04f2 0x122c2448010850f 0x15cc5a586c501e2 0x8d400840f189e2) (w 0xc6411ac6750366 0x19d413b8ac311fa 0x42170c16d01b2 0xd4e18d82470366)) (q (w 0x19d413b8ac30469 0x17dc72e423581b2 0x154c12283390756 0x287c39e424592de) (w 0x105c19881050742 0xeae3778ebb10e2 0xe6e161839b097d 0xfc21e3c0c71195)))))) (q (q (q (q (q (w 0x420bcc179019e 0xf2e3638711141e 0x1ac21e7c0610411 0x2ba159c2b3093a) (w 0x2ae17582ab0156 0x21c40f08107035d 0xaac175810d1d76 0xf4e0298900835f)) (q (w 0xf7648f8e03122d 0x23ba0fbc1f70631 0xb8430c8b311c06 0x3434701892a87c7) (w 0x24d21f6c2e10c2a 0xf8c1f68dff0702 0x21721fac2e10c1e 0x15821fbc93517ba))) (q (q (w 0x91c0de43f981aa 0x6f63778bdf0636 0xccc08683c70f25 0x91e15580050672) (w 0xcce49e83811249 0x91c1da837d0771 0xb8479782eb0d16 0x91e08b81850666)) (q (w 0x36c28b86730ea1 0xce4086839d0f2e 0xaac79782eb000a 0x60410a437d85e2) (w 0x91c184837d0772 0x45c0c282e10666 0xbc460b83f88303 0x1c3c0d88dd514b2)))) (q (q (q (w 0xfd417580050302 0x3cbc1988117030a 0x6c495421585c2 0x91e17083b513fe) (w 0xddc2d0819714ed 0xcfc12380c1096e 0x77c00887510f62 0x15f406a80db0612)) (q (w 0x81c10685490b06 0x6ac5c689a5016e 0x85411d8227044a 0xb8417580051e5e) (w 0x6141fa86ef0e4a 0x4a103c331022e 0x614103820d837a 0xa3a103c331022e))) (q (q (w 0x8c43778915003e 0x247c1ee8905037a 0x6f648c82e1022e 0x742103c331040e) (w 0x120c00842158496 0x1bbc2b9873d0e22 0x81c6b28039030a 0x41456242078662)) (q (w 0x9c417186690742 0x7b637781e103da 0x2f7c0f68c230e7d 0x21cc6fd883e83db) (w 0x89e49a83f7044b 0x89c70182011859 0x152439282e11d76 0x8342be85830022))))) (q (q (q (q (w 0xb8417581bd03da 0x9ea113c20703db 0x139202cc08500b2 0x7c1f38c090d72) (w 0xb8475d86ef126a 0x11200fc96d020a 0x29144b084eb0792 0x25b4082801f0cea)) (q (w 0x7e39286ef05c2 0x272022c3530025 0x89449a401f803e 0x5e4477422590ba) (w 0x169410987171256 0x11ac2468433085e 0x9843d186610d3e 0x76411280590a0e))) (q (q (w 0xbac3778ebb14aa 0x1cdc008804505c2 0x15242c385830afa 0x81c00fc6ef003e) (w 0x3aec1b34045844e 0x114014891f02f3 0x81c1708725044e 0x7b2014c003030a)) (q (w 0x7e0018185003e 0x11624189230241 0x15cc5a584830795 0xc022c185008a) (w 0x37fc1f640298052 0x9fc49a412187c6 0x29540fd8a4d0612 0x183c5988d0d05d6)))) (q (q (q (w 0xa4103809d03db 0x87c18c41fb85c2 0x17ec46383bf0d6e 0x29540ec80851b36) (w 0xbac0148605040e 0x7ec33a86ed05c2 0x1644834029813a 0xd4c33e832e810b)) (q (w 0x24ba0fdc6ef051e 0x190c3228925015a 0xa434e8180815b 0x4c0c0c2e105d6) (w 0x18c33485ef0d5a 0x16fc1c089350036 0xc0c282e105d6 0xe72031c01f0662))) (q (q (w 0x1c3c1c583f7047e 0xa415581810462 0x2b4106833105c2 0xa400f833100c6) (w 0x18e001818505c2 0x6f448f833102f1 0x18e1708063122e 0x2424147829503f5)) (q (w 0x80c6868117126a 0xb8417580630c1e 0x80400940638052 0xcc4701873f185a) (w 0x19d4392801f030a 0x67c170800300c6 0x2140fb401380c6 0x295404e401f8bc6))))))))) (q (q (q (q (q (q (q (q (w 0x45c00f81210662 0x8140ff861500c6 0x4e17080290026 0x8b433a84f100a9) (w 0x4c01c8044803f 0x15cc00f83e68027 0xa60d8828c803f 0x2740d78ca70755)) (q (w 0x1344307828111f6 0xb8439280070476 0xb6411c40458026 0x1afc055814f0352) (w 0x20dc6ab818b0d66 0x442fe85810526 0x2fc31788550b46 0xcc447b81050222))) (q (q (w 0x27475d823110e2 0x4c14088b911f6 0x237c17081e10c1e 0x11447981b700a2) (w 0xb8414088f90c1e 0x231448040458026 0x207202ac0130cea 0x237c34f8de9091a)) (q (w 0x160c0088bcd0cc2 0x133c3928549194e 0x1c02a86750366 0x11447a82e10e4a) (w 0xd243da40078026 0x380c48040558662 0xb84140809d00aa 0x4c00388f3008a)))) (q (q (q (w 0x15452f870e800f 0x88c47b88f3013a 0x11402784cf003e 0xb840098281000e) (w 0x13940828484800f 0x1c25186ef075a 0x7e29380108027 0x1bbc661831b0296)) (q (w 0x7d40168132808b 0x1bbc07c8da7001e 0x7d2007c2510946 0x280431a402d86a2) (w 0x13bc181814913ba 0x8c08c89dc809f 0x4c55784e103e6 0x128c37787b9045a))) (q (q (w 0x31b2009c235000e 0x13c1ed82b70846 0x13842de89dd0202 0x1bbc02b83b11b4e) (w 0x3c12880450946 0x3e11a80070026 0x9bc1af825b06b9 0x1c4c15d807b0466)) (q (w 0x5433d8ba70e72 0xe8c02580450946 0x9dc07840138dde 0x3e003800f0026) (w 0x1ea009c6e10681 0x1eda00ac3cd140a 0x19d46ca80170366 0x4c3dc829f002a))))) (q (q (q (q (w 0x369c08c81f501ee 0x1bbc37983a309ca 0x3e00780070946 0x4640fa84d91285) (w 0x3c5578da7020a 0x27400384a30dde 0x560798486801f 0xb200bc0f703e9)) (q (w 0x209c011c07d1d7a 0x247c61682e51bd2 0x152400387251986 0x160c2be80110ae6) (w 0xe541db402d801e 0x8e0118212808b 0x94425180f91b1d 0xc245e8892a8097))) (q (q (w 0x3cc00a8045098e 0x94c49a40158022 0x12c4050817b02c2 0x446618c2d0ae6) (w 0x1c00785830afa 0x247a016c02d0e4a 0x160c2be80111986 0x3c2b9802d000e)) (q (w 0x2a7420988ee805b 0x3a8426f832a808b 0xe2404081e7059e 0x1c0228cc311de) (w 0x160c2be80110ae6 0x231a022c02d001e 0x24d2027cb3101fa 0x15c4958bcd03aa)))) (q (q (q (w 0x330c022802d11de 0x3c2c1857d0022 0x2f346864055800e 0x1c02a804f00ae) (w 0x3c2c1857d0022 0x44003804b008a 0x3e00785830afa 0xaca022c13d1205)) (q (w 0xd2c4a4404b8bce 0x12c0f4404f801e 0xbcc4a68dd90086 0xc3c6db82290e0a) (w 0xaac4d28b6f0486 0xe64025c2e9000a 0x10143b487890f4e 0x56c2688ca51946))) (q (q (w 0x155418f8bdb000a 0x24f202ac5a70ab2 0x15602a80638696 0x15540ad84d10095) (w 0x32943c487690ab2 0x1ee0028ca30f4e 0x204c51380871031 0x339a042ced30252)) (q (w 0x289c0b9814101ea 0x1f403b806d1026 0xd2c03d80cf010a 0x165465282d1007a) (w 0x152418f8bdb000a 0x11cc2cb846b0aaa 0x13c031855900aa 0x26943f28b6e80ab)))))) (q (q (q (q (q (w 0x4a40b7835c80ef 0x1f440c8087014a 0x1ee06c834b104e 0x169423985a508d6) (w 0x254058405580aa 0x21e1a58900810b 0x224042405580aa 0x2261938c82810b)) (q (w 0x15404ac34b11dd 0x3c017894880ab 0xe6428b804a8143 0x1e2c20285590b4e) (w 0x1f343b587cf0f4e 0xc7c002854d0aaa 0x29b43f184f48097 0x20aa052c0db16c6))) (q (q (w 0x2b617480a5099a 0x2b442382e90149 0x165c16880010ab2 0x1f3c65287830096) (w 0x155418f800509a2 0x602a80a10a9a 0x1cbc19884b91279 0x28400086490c8a)) (q (w 0x1f413681668003 0x11cc40888470097 0x42d28a8708d6 0x133442a400180aa) (w 0x3c48189010ab2 0x11cc025881c814b 0x240405285a508d6 0x133442940018002)))) (q (q (q (w 0x20d454388ef0ab2 0x15400088df11e2 0xf40fa4001801e 0x33c07180ef0196) (w 0x12e0a0806c807b 0x2dbc4d28243061d 0x1cca02ac7a90732 0x1dc052c33b0686)) (q (w 0x41c1778076815b 0xd0c33586a90086 0xba45f6833d0092 0xd2c43240b19e2a) (w 0x5f43b58114817f 0xe941d38e5d0016 0x35406e84b707ae 0x384c05880a500ee))) (q (q (w 0x16641578f1500aa 0x56c00784d10b36 0x2e000804f000a 0x474769804b0315) (w 0xddc25a81ca8097 0x370c00e83b306e6 0x12c05f401d8556 0x15242ac81d30662)) (q (w 0xdec01e82e909a2 0x2f240218e64807b 0x12e174833d00ee 0x1674235847300f5) (w 0x2c031804f007a 0x12fc01387488017 0x10c6ec82a50ece 0x1ff415582e9000a))))) (q (q (q (q (w 0x2e0058094807b 0x18e2cc8f150159 0xbd2005c00b010d 0xf441483090662) (w 0x1140ca81990d16 0xba400784d11092 0x174769882a80f7 0x12dc70983df0162)) (q (w 0x3c540318055019e 0x5942cd85991082 0x2c03d800502aa 0x12e464940558002) (w 0x2562668846810f 0xc34026c3730099 0x36c52d868b097e 0x3c2688087012a))) (q (q (w 0x15642aa800505d2 0x133442f40878662 0x21e2ac8087127a 0x21c09d84cd11dd) (w 0x1ec02a8559007a 0x21e26880010016 0x11c402580951055 0x2942ce883508da)) (q (w 0x21c15780751e2a 0x1ec02a8005001e 0x240202ac0010016 0x20dc0ca8855099a) (w 0x6000800b00aa 0x71411e824f0bb5 0x1aa2005c93b0cb6 0x2fb419e8669195e)))) (q (q (q (w 0xd2c3a740558ab2 0xc5400580be80f7 0x2ebc2dd819d00aa 0x1bc406c86050696) (w 0xba4000804f00f6 0xe6c32b874e8017 0x2d143a6851701b6 0x4241d7404f8c0a)) (q (w 0x364327407b8db6 0x28c423803d0d16 0x16ec0ce805500f6 0x2ab45d0403d85d2) (w 0x3fc5d784cd0a2e 0xaac0278605007a 0x1bc426880a105d2 0xba4155800b009e))) (q (q (w 0x1ec480400b8002 0x23e437885bb033a 0x2c46f8ba30c1a 0x6c43a040018002) (w 0x92406088be8017 0xf6287837707e2 0x165442481f11291 0x6a41848426809f)) (q (w 0x11b406f405586e2 0xcdc03b804b096e 0x72a03dc51517da 0x314475d804306ca) (w 0x1dc0318705066a 0x14542878f2f0556 0x24b2031c2ed0dae 0x25240d28159138e))))))) (q (q (q (q (q (q (w 0x77c1e7408785da 0x36dc70981ab0ea6 0x1dea04ac5150a1e 0xf7c0cd8061018e) (w 0x1bd404a846d1992 0x18c06a82a5096e 0x1b5c797803d00f6 0xcb449e403d85da)) (q (w 0x1434043803d019a 0x4002800f09a2 0x78c4a4406182b6 0x1ee005800f125a) (w 0xcdc0bf84710095 0x77c179404b86f6 0xbb45b780770196 0x1ca400e8404810f))) (q (q (w 0xdec2ce854d0e56 0xac6488820803b 0x72044c3270112 0x7637a847306e6) (w 0x5140a0806b0109 0x5c4053808480d7 0x62c049857f062a 0xa9c08e806b030e)) (q (w 0x442a48adc80d7 0x11ac240848d0b3a 0x2194413811d00d6 0xa94198801d0112) (w 0x1ff42688087019e 0x1b5c025837b0016 0x1ae176815b00f6 0x1cbc05e83271789)))) (q (q (q (w 0x192432280cd127a 0x14030807b00d6 0x375403140618002 0x195c45b88e480c7) (w 0x18c25b8d710ca6 0x56c002850d11de 0x18e00788f111d2 0x31fa035c6d700ed)) (q (w 0x5fc3a88ebb0892 0xaac0868bed067a 0xca203dc2ed0dae 0x21cc01580110286) (w 0x23bc042c32714a6 0x1ec4298331023a 0x3c47880630ffa 0x2392043c0051e5e))) (q (q (w 0x37540d488ef02d2 0x3aec15288e7134a 0x18c3fe807b010e 0x3c268806111e2) (w 0x479782ed000a 0x145c420803c80c3 0x1400784d1008a 0x12a01ec0610002)) (q (w 0x13425f4045955a 0xbb406d840d14b6 0x3034020404b86f6 0x2dc0f081ab093e) (w 0x320c0f58309107e 0xcd419882ed0dae 0x1ac00e88471022 0x12c005883d066a))))) (q (q (q (q (w 0x74c36b87fd008a 0xbb41bd86d7008a 0x269402a84be803b 0x33449e80db0d16) (w 0xf4027801d1082 0xbb4002800f09a2 0x239200ec0610002 0x1a2c4d284bf00aa)) (q (w 0x55422888ef0716 0xbb4030801d106a 0x1f9c161401d8002 0xe1c008403d8582) (w 0x1a8c34d86c50cfe 0x52c66182a88083 0xb2c0fa40458dde 0x2362025c4a301ce))) (q (q (w 0x16a2026c0a901fa 0x195c020404f8b0a 0x114c559404199f2 0x281c5d940558e2e) (w 0x1c3402040618f5e 0xebc06c8cf904de 0xc9c10e80548083 0xaa41f340558e2e)) (q (w 0xbf2031c71710e6 0x128c2648d4905ca 0x28dc035c8ff1392 0xc0203dc50d0696) (w 0x3524262839502ae 0x1c34422851711fe 0x33e419382170d8e 0x143436d89c70cae)))) (q (q (q (w 0x13240678842810f 0x143447f89c90946 0x139428288d88113 0x65c41240938602) (w 0x4140ab81831426 0x396c0ba81350126 0x24cc37889fd0596 0x218c19e85590f5e)) (q (w 0x18c02a8653128e 0x211419388731ae2 0x21c49480890a2e 0x2474286894500f6) (w 0x18e081894480ab 0x2e5a02ac15100aa 0x10413786571bba 0x42020c6dd01b2))) (q (q (w 0x11203dc53b0a52 0x82a022c31b172e 0x1bec0084087981a 0x8cc1b084e08113) (w 0x2ce463d86bd0d8e 0xc9c32b80bd138e 0x2561df81908127 0x12e3db8d490095)) (q (w 0x4c418280e700d9 0x3dc00940a1823a 0x3af44a181f48027 0x23fc4e484a305ca) (w 0x160c15e40a38102 0x2e5c21f83e0814b 0x128c172806b0082 0x218a035c9c911fe)))))) (q (q (q (q (q (w 0x24cc03584cd0372 0x11cc2cf406b928a 0x232053c559032a 0x4a410c8777006e) (w 0x1f45e184b906ba 0xcc5da403781b2 0xd740ab82190eee 0x1f401b8bc30972)) (q (w 0x29c412403381b2 0x15426688630066 0x2514019c91d108a 0x9f41418354806f) (w 0x39fc061842f0d3e 0x97405e8657138e 0x24a414b8309128a 0x12c401b82e715de))) (q (q (w 0x211402a872500d6 0x24a201bc93311da 0x1144a2406b8e1e 0x29e01b8947011b) (w 0x2b64a280d90779 0xa5c184828f1289 0x2b417388431252 0x251c05388ff01b6)) (q (w 0xde4228055006e 0x251411a8033128d 0x128c5cb804a8067 0x29e19e82de8097) (w 0xc0421b810510c6 0x1344a3804b078a 0x272425180451066 0x11637882ab11fe)))) (q (q (q (w 0x36c0f583f11251 0x23b442280450962 0xdc01982e7128a 0x2e5c38b403391da) (w 0x156c37d8546806f 0x1160818575023a 0xb12019c0630065 0x34190404b8556)) (q (w 0xc2413f835503ae 0x28c09b80db0096 0x3140d48221128a 0x20442281bb01b2) (w 0x140c431404b8066 0x18475d8b97067a 0xb9c01980571252 0x24a4373827e809b))) (q (q (w 0x13447f80db1086 0x24cc4a38033108a 0x1364a2804b05ce 0x24a44a2836f04fd) (w 0x23447f80db1086 0xcc422804b009a 0xd3403c83688097 0xbda026c62f06d6)) (q (w 0x204062822103de 0x2352030c62501b2 0x76c25186dd1286 0x210c4944063834e) (w 0x18c47f81eb01b6 0x12c0308845128a 0x38c03640338066 0x28fa025c131025a))))) (q (q (q (q (w 0x12c08c815700da 0x2a744a240618066 0x24a4049894480c7 0xcc03188ff15de) (w 0x18e03088ed1266 0x8aa046c0e50065 0x2ecc131823f066a 0x24c4948a7b1d76)) (q (w 0xb9c0ad8939128a 0x24cc4a380610066 0x2b0c08d89d28127 0x12ac0a382750f7a) (w 0x234261812b11aa 0x294134830711b2 0xcc04986ef07a2 0x184173828500c6))) (q (q (w 0x185c00540639266 0x2a7447f81eb1252 0x2514019806300aa 0x3572005c8ed00c2) (w 0x14ac6b88b5b0d0e 0x21cc0f58cbf191a 0x18941df8a9d064e 0x112c23d8cbe80ab)) (q (w 0x2512030c625080e 0x2c031803300aa 0x15d4198818e8017 0x2e0a8800a8067) (w 0x3142ed85c11be9 0x8b412f865b038a 0x1a8c5bc87c880ab 0x7f2031c8330d36)))) (q (q (q (w 0x218c4f4834904ce 0x2362a88553128e 0x6b2049c4191446 0x28e09b81d716da) (w 0x24e0058093121d 0x314163803703ad 0x26c04081bb1a3a 0x24c4a3821f1266)) (q (w 0x243c06c8041011a 0x18a01bc00b09f2 0x1ac05e86570c36 0x243c27c895d1266) (w 0x243c2a888ed0016 0x15c03540418016 0x106020800b09f2 0x87c49982e710e1))) (q (q (w 0x272401b8041128e 0x2c4878945022e 0x243c2a9809a8083 0x13344a240638016) (w 0x243c088806b90c6 0xafa020c0410016 0xb9c0858f15049a 0x3934035408d8556)) (q (w 0x1ae005890f128e 0x218c499811100c5 0x27245fa85a3043e 0x243c4a2811709f2) (w 0x1ac02083090016 0x18c018803680c7 0x243c08b89451392 0x44405340318016)))))))) (q (q (q (q (q (q (w 0x10418486d910c6 0xaac005890f128e 0x24ca01bc03105ce 0x26bc10f86530f5e) (w 0x9fc4948031006e 0x243c4a281171392 0x18c02083090016 0x168c03d83c28017)) (q (w 0x39c00b40319802 0x4b201bc133002f 0x2512020c2d5002e 0x2e005891d00a6) (w 0x18e15f8abf0585 0x8da005c1510015 0x42035c2ab05ce 0x3b4325837f160a))) (q (q (w 0xb041dd8a4c80f7 0x393443240938556 0x2c00e88368137 0x2c00e8902814b) (w 0xaac01e8eba814f 0x24d2056c00b05da 0x19441c40b187aa 0x1d6c4ae40bf908e)) (q (w 0x14c49e40c18752 0x31e02989108187 0x32e2688757072d 0x3364a4800f1221) (w 0x356005801d11f1 0x376005801d1201 0x37e42b800f10cd 0x396482800f1241)))) (q (q (q (w 0x1f3a043cbbf010d 0xe0c5ec8ca302ba 0x2dbc12189a481cf 0x149c1d740ed8016) (w 0x16ec32b819d095a 0x1b7437882770152 0x5f422b887c81df 0x19dc1e281d90d42)) (q (w 0x3c6378800b083a 0x7a077c0ef03d5 0x31c482401f8a72 0x3d61e988f4818f) (w 0x31c007807f1241 0x3c483407f819a 0x7446f40f7925a 0x45c46f40f98016))) (q (q (w 0x4fc48540fd91c2 0x40600380ba81ff 0x2382084c05311c5 0x3c5c396410b85ae) (w 0xa208ac66d03ba 0x24ac00883090836 0x23bc02b85a30062 0x2c003820f022e)) (q (w 0x238400788f08053 0x212400788388237 0x4b600389028243 0xa8209ac03b03f1) (w 0x49609280d90382 0xd7209dc15f0dc2 0x2a8406c835b069e 0x3c2dd819d027b))))) (q (q (q (q (w 0x7d20a0c6f10016 0x46408f806d147e 0x63410d404b8096 0x51606c82d306ba) (w 0x7e4484818502be 0xd141ae41478016 0x3c1c780d9027a 0x4f60a381030016)) (q (w 0x51c09e81031269 0xcf41448a54827b 0x247c266813710b2 0x245c13b82e901b2) (w 0x4f6005813d01ca 0x51e005811d0399 0x2424029813b0015 0x15412a4053827a))) (q (q (w 0xd6c1ae827305fe 0xe3c06c81030076 0x14c007813d04de 0x4f402981410016) (w 0x245c077891e80a7 0x14e029813d03f2 0x14c392814501d1 0x14c074803901ea)) (q (w 0xa2c02040558016 0x4b40c981448277 0x3a402a800b0072 0x194092405580a6) (w 0x3a402a86e10016 0x3a401c80f500a6 0x1344058800b00a6 0x84201cc00b00a6)))) (q (q (q (w 0xefc0ed82910722 0xb02029c2790102 0x1c202ac2bf01c2 0x19c22340718946) (w 0x1b0436580b906da 0x104c54680eb08f2 0x19e0058911017e 0x1f4136803508b5)) (q (w 0x13cc18088291c62 0x2af4264850d003e 0xb9401686f1002e 0x133406f816b0946) (w 0x2c2f180390dba 0xb6005811b019a 0xb6016805302d5 0xc9201ac07d0625))) (q (q (w 0x9b40948219020a 0x311a05cc00b00fa 0x2e441382cd0a92 0x33c12288650692) (w 0xafc16081a9004a 0xe415582e9000a 0x386477800b0bc6 0x27a41aa899b0909)) (q (w 0x2c0708309099e 0xa6405f40e19292 0x194268894901c2 0x152070c00b005a) (w 0xaac00582e90226 0x94023809e81d3 0xba415582c1057e 0x2fec0be409f8016)))))) (q (q (q (q (w 0x2c174811112de 0x44606c835c81d7 0xba42a9804701d5 0x3ae00580390556) (w 0xf62088c3090221 0xc3418580eb154a 0x2c09f82ab05d2 0x3ac6a982c081d7)) (q (w 0x3840408073108e 0xba4155802d00ca 0x2942016c5e30016 0xc2413b80d9178a) (w 0xe42588551013e 0x178c016800b05d2 0x6a419d80ae81c3 0x11c002803514a2))) (q (q (w 0x154462082e90556 0x9dc00585e30072 0xe42a882cd104e 0x346401b40358bc6) (w 0xd44778081006f 0x194016809b01c2 0x12c48840358016 0x5c3db40478696)) (q (w 0xb9407780f11066 0x211c05f86dd0946 0xd413b80d9008e 0x9e403340478016) (w 0x11e01a804700a6 0x904033c26b045d 0x65452a8bc90a32 0x215c19e8bed155a)))) (q (q (q (w 0x144708911099a 0x38600582e90072 0x3bc41980f10f6d 0x128c06c82770dba) (w 0x11c07082e5002e 0x3ae2f1802d006a 0xcf45f6806714a9 0x23bc43282410706)) (q (w 0xba40028bd901d6 0xe417280230016 0x11c070815b0142 0xb62f1802d006a) (w 0x36426680a30189 0x14c04082791222 0xb601a802d00ae 0x1c48181171225))) (q (q (w 0x38201ac02d0016 0xd2c26983eb1582 0xb42f18319099a 0x295201ac0350016) (w 0x6a40ec8a4d0c9e 0xba406c80c50442 0x20413c80478016 0x332c0994035806a)) (w 0xa1c0408279077e 0x178c01c80350002 0x16c00b005a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,64987585124560023427915816),(1,66527433515093),(2,67),(3,17114497145),(4,5571511255235857678386),(5,983093),(7,17114521721),(8,14631420108),(9,125908511531141),(10,2810193379723573072309813125990993336100888617),(11,14295408774),(12,126457260597391),(13,1148556458812842023),(14,532378297340395715772730220597),(15,139103053717710),(16,802216581217963559589350285382),(17,532378598022481759718053576737),(19,66525084426245),(20,347129888166516342469682416678098495250473),(21,12752224442),(22,15502581800),(23,76776124566373446865133608),(24,9408798847677265846420),(25,69521536631058228562804799),(27,117111478542472),(28,56081535901736),(29,15101141032),(30,262462330976433603214714306580),(31,262469282558110257122470076420),(32,14295416872),(33,544969643530821639),(34,9076811512392986124444),(35,127552476061736),(36,572008833480908822),(37,14429691944),(38,76775276079239887086592041),(39,8449613206687674048671),(40,57181517570055),(42,207992062553512160146063810566),(43,15369674953),(44,1148544913941979177),(45,80273342496821),(47,2454434036765978471467509180866589),(48,9076838532341147705542),(49,2150098842999179789816589531193350),(50,139102516093015),(52,119860794826885),(53,463918593932075039),(54,9799016488),(56,1040453574143418518),(57,14295474312),(58,2576165633193382517390897930739741),(59,36573917014324077492666388),(61,15101239455),(62,9731907624),(63,69277353508950),(64,13490004008),(65,7379346223155702169641),(66,9335020879681194008726),(67,9683608126274857904413064577424618274087306854404),(68,9076766471448373223574),(69,463918595274096659),(70,2576128491365057409117308382945303),(71,110621398517228526578941998),(72,936836143399403655),(73,25389656073426775885103110),(74,8560329705424642711685),(75,42041257451983505357324370221982711955),(76,391845606932783135),(77,138549069340759),(78,52),(79,3468379745208492269596),(80,118211795476520),(82,532378297340553341759687925788),(83,628938527542097742421432213557),(84,127008962699471),(85,2454434036764687140827306878279686),(86,32040334487782929067114516),(87,299613528476490747999812820998),(88,126458199482470),(91,66524480446500),(92,738671712480436264),(93,1144053407936053374),(94,16980418737),(95,963887428715618332),(96,77076031231611611451564054),(97,1843307),(99,14362083414),(100,123709488177311),(101,1144038008866938967),(102,138546921807958),(105,1148556458545815592),(106,569517405656399477131512127541),(108,1450024),(110,76170259690546412259123253),(111,711638018477965342),(114,1008875593884500054),(115,1002769819127077420071471284253),(116,3210111804183066935319),(118,3557138452),(122,14227865684),(123,1026889992394014806),(124,64987585124550677579235381),(125,15101313225),(126,117661972889672),(127,14362288235),(128,1139528367697019001),(129,16980386007),(132,139101643472968),(133,9335016381576574042184),(134,252229069675159559),(135,9335178535360133726415),(136,499752),(138,4685941425714630090793),(139,712789),(144,702630819223224348),(145,999917328266420359),(147,70126220505419381507293206),(154,117661233840168),(155,16979984557),(156,36874525164759746403885085),(157,1135024214757113896),(163,8265109701963415289909),(169,9335088446322739454057),(177,9371981927318366920809),(180,139103724937380),(181,14362329174),(182,1148544363044741160),(187,968387732828618887),(190,66524010561558),(196,9408879935014238273736),(199,69521425950593788385943702),(208,1139537714687320260),(209,1139537163924963430),(210,626434233721823439259586437161),(211,127008023060627),(215,2454434036766052348514146695061535),(219,77072858387118536748630057),(220,572013781081989151),(223,1040451924875878495),(225,53332152991775),(227,5460488474887702487049),(228,5152358506206670986287173476794503),(231,110512059777064),(232,774709854475821097),(237,1040449725718405255),(242,4685941425712079978543),(245,139103724937428),(246,8486047267189827215401),(250,9798992004),(252,15034138720),(264,8523364146483743998084),(266,797227852612673577),(277,3910984495092619116572),(294,262469584605138265085242023954),(299,138552760934500),(300,138552760107080),(306,140203236565190),(319,139103590490300),(333,1139536064412590180),(334,1026879545892315177),(337,139102583201888),(338,25995041347461024659521557),(342,1139536614907257008),(343,17046528094),(344,1013427027905249413),(346,1148544913673724094),(348,139104597270685),(356,9372081023004990414889),(357,127008023134343),(358,436900845800628241),(361,14295277608),(365,9371657643955940237345),(366,144297005627724252970433845712173331169284),(370,14429511720),(380,391843957262589959),(381,1040449725517078678),(384,1108003719927685270),(386,14429708436),(387,110511455912069),(392,1139544860908814495),(395,74357424376964631934189702),(396,16913187028),(398,1103486374928179357),(411,69825498406943),(419,9002979499001624076328),(421,16979828776),(427,42207532678107937508605282399768707209),(433,1182079708640623532221770570456079410045100050),(442,262474724126444745483950039069),(444,1040449725382860933),(445,572010485164662857),(449,436891499951816733),(450,1067476821175042249),(453,36573732722541318520512541),(454,1040453574142902404),(455,15101255837),(463,1026937276964839556),(498,954848892909838389),(500,3837386691973034164231),(501,1139528367697264668),(513,138549069340735),(517,1144037465621373086),(518,2066274051777483743252),(530,544994385696464934),(539,118211393142943),(546,1040453574143418566),(553,12819202207),(563,436899197472735261),(564,628947897159989211547749826710),(591,2576128482901691196567571035996166),(598,71335183677961896652873934),(609,118210990080135),(614,2072735),(617,1139528367697281054),(625,122060220711062),(641,118211393167519),(688,262463237744544753136515039236),(763,6308945939),(803,9113547359708362563741),(837,382838957433856029),(870,1022421581635739802),(875,69822545518633),(893,1108005919286091926),(897,14429708424),(899,1148544913472061599),(903,55529364168745),(933,1787965337157812228),(935,1135033563357323369),(937,1842008532686258180),(943,116011966808201),(967,1769972931565568044),(969,1783483730447679532),(971,1819512527466643500),(978,3910984495092820459548),(1012,1071983720276877513),(1022,50583239565331),(1049,139102919499976),(1057,55528894308372),(1076,74770951897138),(1080,463901551501844502),(1081,16980222109),(1082,9372008966515297222862),(1097,2576128482901506729126833940480006),(1121,127008694149255),(1123,1026930674324283433),(1127,8486484173537817460935),(1134,125909182521477),(1206,66524614664214),(1207,391847256200224799),(1208,139102516404381),(1211,1182081066944893463247604465536724147982450694),(1217,1108012517094449353),(1224,123709488152735),(1234,66524010545172),(1236,1108009217821393055),(1276,1044947826982305928),(1306,73753035317191153860919429),(1316,1139538264443338916),(1317,108313439338637),(1318,32989107363876),(1320,70126220505421030774784056),(1321,1139531116677685405),(1322,34088618991654),(1323,463926291520200745),(1325,436895898602479645),(1327,12752126013),(1345,436895898602283028),(1348,122602056810528),(1350,139102516822173),(1353,999903581552361495),(1358,139102651064477),(1364,999886538451083406),(1368,10067542025),(1374,1098996520874180756),(1376,572023678968438815),(1406,8412417914134711410709),(1432,1035937873579024425),(1436,139105000005820),(1463,66524480446484),(1473,609136323133309965396133789758),(1507,954849990944653375),(1527,3837377684225433083974),(1539,30528070422134867668312072),(1544,1040453574143418569),(1581,1040449725718405270),(1589,1022374296796299300),(1596,981902380337037398),(1605,1040449725382860936),(1627,1040453574143320214),(1628,70126110207819738898301060),(1687,1108003720128938134),(1720,139104060407965),(1735,1098995421161300116),(1779,436900846270406673),(1782,139104060465309),(1795,31434322064983672003805220),(1796,1556541),(1802,371426745878137341447403544612),(1804,463926290714894377),(1830,8523538463),(1836,53332622811168),(1839,9371954918371362455710),(1841,1135017066924613713),(1862,16616688734915021052845882554951286790),(1870,119687567288493311217205314),(1872,120960574890117),(1885,56629010014249),(1896,468429893160902701),(1922,103913849036853),(1930,8523595835),(1943,544982287713116165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xd608e85030111 0x24a029c02d1269 0x14417480e90116 0xb32033c00b0c1a) (w 0x3a344138bef1d3a 0x9406880b90e96 0x293403380cf0352 0xba40028e090582)) (q (w 0xd2400580510556 0x25241d481c310ca 0x6641c180208113 0x1d4c73188270f7e) (w 0x940da80d10172 0x382452680670352 0xd2404480ed019e 0x1441d481c310ca))) (q (q (w 0x1d3c07f894911de 0x12c4016800500a6 0x86005806505d2 0xb400580d302c5) (w 0x25b419880c0804b 0x414012894911de 0x8401c81f90082 0x860b5800b00ca)) (q (w 0x96005806500a5 0xd8a01cc1350041 0x6542fb84671cb2 0x219442385530386) (w 0x9401c80ff04ae 0xba4032803700e6 0x8404082ab0016 0xb4c09d402182d6)))) (q (q (q (w 0x2c03280210136 0xb4c0048040804b 0x2c17480250042 0x66407340098556) (w 0x5b408b89028043 0x96005802d0012 0x393401bc4cd09a5 0x9600480250632)) (q (w 0xde00480370631 0x156403a834b07d5 0x5b44898005006e 0xc64016890b11e6) (w 0x2c0048025018e 0x29540ec81ce8013 0x20400582e9067a 0x1c0c025882a804b))) (q (q (w 0xd1a01bc0090102 0xe6004800b0dba 0x1e4c1f480270e95 0xc2c3fe86ab097e) (w 0x145c52d80db01da 0xdc01c88550d16 0x794012886510be 0x2c17482ab000a)) (q (w 0x9e00480810e06 0x9c42e833d10d1 0xba415580810e06 0x9e005802d0012) (w 0xcf416f81050081 0x2400082ab05d2 0x1f405940378016 0x11ac2398a4b1026))))) (q (q (q (q (w 0x143406c85a7026e 0x2a742648abd0046 0xdc43288530dba 0x128c17280a1002e) (w 0x2c00480270002 0x20430280468047 0xde0258008804f 0x9c00081530e9d)) (q (w 0x24016800b0046 0x2c007802e8003 0x2426880cd0012 0x2162000c0010016) (w 0x20401287030076 0x40c42340238012 0x44434540259076 0xb7c082804101ea))) (q (q (w 0x2c17482ab067a 0x9e0048037004a 0x4c400c8aa900d9 0x2644182811d0aea) (w 0x24016891f10ca 0x40c26688588033 0x8c00480270032 0x24268800100fe)) (q (w 0x115c72f40018016 0x30441c88ea107de 0xc2c09c4009877e 0x2ac08388930e0a) (w 0xaac19e810d05be 0x2c00082ed000a 0x1e40d381f48033 0x8c04a82108047)))) (q (q (q (w 0xb24193827e804f 0xb6005800f0002 0x20a2017c3e5025d 0x3c26880df1bce) (w 0x15c016802e806f 0x2162016c11f00de 0x2c07289170372 0x35c416440398002)) (q (w 0xfbc0bb86911cbe 0x130c0798cb9073e 0x138c205806f001a 0x3c00083c1023e) (w 0x20f201dc02d0016 0xdc452b885b0032 0x2b2020c001157a 0x386442d80010032))) (q (q (w 0x34bc3598041019e 0xbb408a802d055e 0x138c2a4800f0002 0xbc00583c1023e) (w 0xbe08f806f0076 0x13440178e1901ed 0xb4005800105da 0x6401d883e805b)) (q (w 0xabc016885d126e 0xf0408f84e30a92 0x20fa016c00b001e 0x2924164402f8032) (w 0x6a424f83e90b6a 0x78475d84250412 0xbb400780050556 0x2ac201dc00b0002)))))) (q (q (q (q (q (w 0x7d405a803b01c6 0xbb44388105060e 0xee317800b0002 0x296c06d840d05b9) (w 0xcf442a882b1e5e 0x140f08ebb084a 0xec005800105da 0x216a01dc4d100ae)) (q (w 0xbb475d8e19067a 0xec020c00b0002 0x6ac7038a4c8077 0x250406f81af03c2) (w 0xbb400784d10076 0x8aa01dc00b0002 0x7d452680e31c2a 0x41408383071126))) (q (q (w 0x1b5c024883f0086 0x156419b8019067a 0xec42e8937125e 0x13440028039005a) (w 0x2c00082ed001e 0x5dc3f4839e805b 0xe34234840b08c6 0x1bc4006811f03b6)) (q (w 0x6c4635400d877e 0xcf40ec885b0bfe 0xe4c082896d02fa 0x1841f9846906e2) (w 0xefc37880010c4a 0x8c0d381f50012 0xb4005800f001a 0x1a40df80368013)))) (q (q (q (w 0x2484645846b0922 0x3401181f50012 0x2c007802d034e 0x400782c88013) (w 0xb600481030016 0x69c461837900b5 0x1b2c5c14037891e 0x41465b82fb0a92)) (q (w 0xbb452a896d03b2 0xefc378800b0002 0x2401b802c8077 0x24dc19e81ec8013) (w 0x24307800f10ba 0x1692016c00b0002 0x245442d81970ab2 0x12441c9882101ee))) (q (q (w 0x8c1bc83f308d6 0x69c1df800d03ea 0x181400784d1005a 0x2c00080090c2a) (w 0x21d44618026801b 0x3ec2478571070a 0x3c0048605001a 0x386449540098016)) (q (w 0x2c00082ed126a 0x62c0a681f4801b 0x1afc2bf8a350246 0xcc401a80110d66) (w 0x3475d804d0c5e 0x2c0078001126a 0x8e0048503023a 0xb72013c4cd0011))))) (q (q (q (q (w 0x2bf45418f2f01da 0x78470c88f7107a 0x2c176829d000a 0x9c011402d8002) (w 0x1b5c01e803a8047 0x245407b88f700ea 0xbb400282ab1086 0xabc62d84d10002)) (q (w 0x2c0078cb70a92 0x27e430f812b019e 0x69c08e82fb0ebe 0x243788035077e) (w 0x2600480c90046 0x1af436180971671 0x4c00b831703ea 0x21c402081050392))) (q (q (w 0x2c007800105da 0x20cc2518a8d0206 0x24bc01740238012 0x128c546802310ba) (w 0x745e38eba8047 0x24000800b01aa 0xb2408180390046 0x2c000800f09a2)) (q (w 0x16740488e628047 0x143421e842f002e 0x247c00884c5157a 0x15d42c2857f009e) (w 0x1b84198818f0a92 0x449a800d1d76 0x9e251811d0012 0x2c2648f050621)))) (q (q (q (w 0x197c087402f8dba 0x233c0c786bd08a6 0x7c21b85850602 0x1b74419802f0a72) (w 0x47400484a3004e 0x247c0198eba804f 0x2400080dd126a 0x71c043402f823a)) (q (w 0x33c06880d70356 0xd641848b6f149a 0xb405280bd059a 0x24268800501f2) (w 0xcc40f084250556 0x400582ed1d76 0x2f452f868a805b 0xb448a88f5004a))) (q (q (w 0xcd40c780850a92 0x2475d8e190662 0xbc081811d0dae 0x2c00082ed004e) (w 0xb406a8916805b 0x24013802f0206 0x6ac05740238046 0x37c08681af0672)) (q (w 0x3aec54e8121004e 0x1fc49b80cd014e 0x134400280231282 0x4176800f0012) (w 0x4aa011c2ab0016 0x1bc4180807106ae 0x9e25182cb002e 0x216c54e805f1055))))))) (q (q (q (q (q (q (w 0xcf4009885f10ca 0x41408c896d03ea 0x2c00082ed000a 0xb600c88468027) (w 0x2c0078009004d 0xb2c00980278046 0x4e2ca80230946 0x1c3c02f87a5180d)) (q (w 0x1b7437088ef1256 0x1746c782af1e2a 0x1c409580110a92 0x4c08e86fb0602) (w 0x3c00480050dae 0x1bc4005800105da 0x8c25182cb002e 0x111416d8a888027))) (q (q (w 0x143400f83c5086e 0x33454e86dd0992 0x2c00784d10026 0x8c25182cb002e) (w 0x20c00a80248027 0x2194158852d0032 0x40c06180110256 0xc0403880270ad6)) (q (w 0x1bc400082ed0012 0x8c25182cb002e 0x4c268800b00fe 0x25b40818402802b) (w 0x1fc00a8105028e 0x56009800b09a2 0x446c786dd123d 0x47437d89a90602)))) (q (q (q (w 0xb2c00b8013002a 0x4e01186f10946 0x25b4083897700a9 0xcf4086833700ee) (w 0xbb436b82ab0032 0x23da00ac00b0002 0x21cc0f580a500be 0x8c00082ed000a)) (q (w 0x2c004801d11f6 0x37b430140178026 0x19dc52a865f03b2 0x441988453078a) (w 0x17c41b8a53010a 0x1400b81eb11ee 0x8c378800105da 0x23ec00a8855023a))) (q (q (w 0x2400e800f014e 0x7448080130016 0x3e00580090026 0x2452008c38f123d) (w 0xb200bc10303d6 0x2c03f88650022 0x69400b401989a2 0x2c00080090212)) (q (w 0x5e00780130046 0x3d400b893d0031 0x11200cc013001e 0x1bc400b891f0022) (w 0x4c00780f50046 0x20cc256400f8032 0x2a42dd865703d6 0x181459888c711de))))) (q (q (q (q (w 0x400786190012 0x19443240098016 0x3e004800b10ae 0x340588e190535) (w 0x24005800105da 0x1184549817c801b 0x99400d80590b12 0x2c00480010312)) (q (w 0x3fc25880148023 0x25da009c00b0012 0x93405b89a500c6 0x154c19c80178bee) (w 0xbb4002896f0132 0x2c00480ff0002 0x434009816b0556 0x2c00082ed0012))) (q (q (w 0x5a009c2ab0962 0x1417c85511e2a 0x2c00480ff05da 0x5e00086d70556) (w 0x1fec1bd8ebb011d 0x1e3c28683310e02 0xc2c18883591672 0x436b8309061a)) (q (w 0x840434019817a 0x3aec01f83350f2e 0x6ac0b480b110e2 0x293406880d70352) (w 0x15c470801916de 0x25c441c805f0536 0x4c00780ff000a 0x5c48886dd0dae)))) (q (q (q (w 0x2c00082ed0962 0x152438340198012 0xc2419180b1013e 0xbb40148031036e) (w 0x4c00784b10002 0x3cc48880191292 0x6e0058009017e 0xbb40db80110161)) (q (w 0x24488800b0002 0x95c49582591292 0xbb4488801b06ea 0x4c00780ff0002) (w 0x46004800b0032 0x64008806502d5 0x3a008c00b0012 0x7e4560800f80f6))) (q (q (w 0x4e0058009018e 0x1ac19882b50161 0x2400082ed12de 0x4c065800f0016) (w 0x2400881f9018e 0x3b4405b400f8016 0x7ac44985610536 0x1cc40d181070d4a)) (q (w 0x3cbc75d8a5512da 0x5419e83370ab2 0x41768005021a 0x2ec07f81f90556) (w 0x3c00380090632 0x1a2c41c40118016 0xcc41ac8309064e 0x2f40f580b11d76)))))) (q (q (q (q (w 0xc64005800105da 0x260a009c00911e6 0x191c4708c790d9a 0xac0d282b90286) (w 0xfac1988873063a 0x210c1c58309054a 0x4c006829b0e1e 0x2c00082ed11e6)) (q (w 0x3c004831909a6 0x340018016801b 0x1c18c80bb0022 0x2c004800f03f2) (w 0x165415183188007 0x24005800f0006 0x42c02b829a8007 0xc30a86190012))) (q (q (w 0x96425880010016 0x400186190c2a 0x3600980078016 0x234031823b0455) (w 0x49c24f839303a2 0x6840b485f71e2a 0x342a88a5105f2 0x181417680050dae)) (q (w 0xc30780b101fe 0x1c18c81010002 0x16155800b0012 0x23740b482150559) (w 0xc64058800503f2 0x2c001860f0012 0x3f2002c0070002 0x1c00080030c32)))) (q (w 0xc62006c0090016 0xc30a80050536 0x2400580070002 0x9d001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h27 h44 h58 h59 h62 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R u37 Z1879 37),Z2645⟩,⟨⟨(R u76 Z187 76),Z4020,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1169 85),(R u120 Z2047 120),Z2849⟩,⟨⟨Z505,(R Z4122 u62 62),Z505,Z505⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3105⟩,⟨Z734,Z1732,Z2424,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u37 Z1908 37),Z2677⟩,⟨⟨(R Z375 u136 136),Z4039,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1225 96),(R u57 Z2080 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,(R u96 Z1539 96),Z2356,Z3209⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z1957,Z2700⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1311 u58 58) u154 154),Z2150,(R u121 Z2937 121)⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,(R u96 Z1582 96),Z2376,(R Z3262 u128 128)⟩,⟨Z920,Z1800,Z2551,Z3642⟩⟩,⟨⟨⟨Z151,Z3976,Z151,Z151⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u120 Z2795 120)⟩,⟨⟨(R Z481 u12 12),Z4104,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R u27 Z1365 27) u59 59) u155 155),(R Z2217 u108 108),(R u121 Z2980 121)⟩,⟨Z681,(R u37 (R u1 Z1666 1) 37),Z2399,Z3384⟩,⟨(R u27 Z945 27),Z1848,Z2593,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1013 u148 148),(R u101 Z1890 101),Z2650⟩,⟨⟨Z288,Z4024,Z288,Z288⟩,Z1182,(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,Z1500,(R u101 Z2322 101),(R Z3129 u62 62)⟩,⟨(R Z772 u80 80),Z1749,Z2428,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2681⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,Z1235,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4145,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1544,Z2362,Z3227⟩,⟨Z883,Z1773,Z2463,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1331,(R Z2166 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z651,(R Z4167 u62 62),Z651,Z651⟩,(R u96 Z1589 96),Z2382,Z3319⟩,⟨Z924,Z1811,(R (R Z2566 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3981,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1141 21),Z2009,Z2806⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R u27 Z1398 27),(R Z2221 u108 108),(R u121 Z3027 121)⟩,⟨(R Z692 u142 142),(R u101 (R u65 Z1692 65) 101),Z2406,Z3425⟩,⟨Z959,Z1857,Z2610,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u101 Z1895 101),Z2657⟩,⟨⟨Z331,Z4028,Z331,Z331⟩,(R u96 Z1213 96),(R u120 Z2056 120),(R u120 Z2897 120)⟩,⟨⟨(R u27 Z531 27),(R Z4131 u62 62),(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1526 u32 32) u62 62),Z2333,(R u121 Z3143 121)⟩,⟨Z776,Z1753,Z2432,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u120 Z2686 120)⟩,⟨⟨(R Z404 u80 80),(R Z4048 u62 62),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 (R u27 Z1248 27) 57),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4149,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1553,Z2368,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z898,Z1785,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3611⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3968,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z465,Z4094,Z465,Z465⟩,(R Z1338 u92 92),Z2170,(R u121 Z2945 121)⟩,⟨(R Z665 u69 69),(R u96 Z1634 96),Z2388,Z3325⟩,⟨(R Z930 u81 81),Z1818,Z2580,Z3665⟩⟩,⟨⟨⟨Z177,Z3995,Z177,Z177⟩,(R Z1154 u151 151),Z2022,(R Z2829 u56 56)⟩,⟨⟨(R u76 Z497 76),Z4113,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u21 Z1449 21),(R u37 Z2284 37),(R u121 Z3039 121)⟩,⟨(R Z718 u80 80),Z1712,Z2413,Z3445⟩,⟨(R (R Z983 u81 81) u91 91),Z1867,(R (R Z2618 u59 59) u179 179),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3904,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2667⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,(R u96 Z1219 96),(R u57 Z2067 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u76 Z542 76),Z4135,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1533,Z2344,(R Z3205 u128 128)⟩,⟨Z792,Z1758,Z2439,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),(R u120 Z2690 120)⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z621,Z4156,Z621,Z621⟩,(R u27 Z1570 27),Z2372,(R Z3258 u128 128)⟩,⟨Z903,Z1796,Z2511,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 Z1987 101),(R u120 Z2791 120)⟩,⟨⟨Z477,(R Z4100 u62 62),Z477,Z477⟩,(R u27 Z1355 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨(R Z670 u69 69),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2392,Z3352⟩,⟨Z936,(R (R Z1840 u44 44) u164 164),Z2589,Z3689⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4006,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1159 85),Z2042,(R u120 Z2839 120)⟩,⟨⟨(R u76 Z501 76),Z4117,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1462 21),(R Z2299 u173 173),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨(R Z723 u80 80),Z1727,Z2417,Z3470⟩,⟨Z992,(R u37 Z1873 37),Z2641,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1002,(R u37 Z1885 37),Z2646⟩,⟨⟨Z190,Z4021,Z190,Z190⟩,(R u85 Z1170 85),Z2048,Z2850⟩,⟨⟨Z510,Z4123,Z510,Z510⟩,(R u85 Z1487 85),(R u101 Z2316 101),(R u57 Z3117 57)⟩,⟨(R Z747 u143 143),Z1734,Z2425,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3913,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u120 Z2678 120)⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 (R u96 Z1226 96) 120),(R u121 Z2093 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z556,Z4141,Z556,Z556⟩,(R u96 Z1540 96),Z2358,(R Z3210 u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R (R Z2459 u64 64) u176 176),Z3601⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),Z1958,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4086,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u58 58) u154 154),Z2161,(R u121 Z2938 121)⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,(R u96 Z1583 96),Z2377,Z3263⟩,⟨Z921,Z1801,(R (R Z2562 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨Z160,Z3978,Z160,Z160⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z2797⟩,⟨⟨(R u76 Z486 76),Z4105,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R u27 Z1366 27) u59 59) u155 155),(R Z2218 u108 108),(R u121 Z2981 121)⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),Z2400,Z3385⟩,⟨Z946,Z1850,Z2594,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3870,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u148 148),(R u101 Z1891 101),Z2651⟩,⟨⟨(R Z296 u69 69),Z4025,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,Z2052,(R u120 Z2891 120)⟩,⟨⟨(R u27 Z528 27),Z4127,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1506,Z2325,(R u121 Z3132 121)⟩,⟨(R Z773 u80 80),Z1750,Z2429,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),Z2683⟩,⟨⟨(R Z400 u80 80),Z4044,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z4146 u62 62),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1545,Z2365,Z3231⟩,⟨Z894,Z1774,(R (R Z2482 u108 108) u128 128),Z3608⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4090,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1335 u92 92),(R Z2167 u108 108),(R u121 Z2942 121)⟩,⟨Z654,Z1595,Z2383,Z3321⟩,⟨Z925,Z1813,(R (R Z2567 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3983,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1142 21),Z2011,Z2823⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,(R u27 Z1403 27),Z2222,(R u121 Z3028 121)⟩,⟨(R Z695 u142 142),(R u101 (R u65 Z1698 65) 101),Z2409,Z3427⟩,⟨Z968,Z1860,Z2613,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u101 Z1896 101),Z2661⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u120 Z1215 120),(R u120 Z2057 120),(R u120 Z2898 120)⟩,⟨⟨(R u27 Z532 27),Z4132,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u96 Z1527 96),Z2336,(R u121 Z3144 121)⟩,⟨Z779,Z1754,Z2433,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2687⟩,⟨⟨(R Z405 u80 80),Z4049,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 (R u27 Z1251 27) 57),Z2124,(R u121 Z2930 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4151,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u27 Z1565 27),Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z899,Z1787,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3612⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2753⟩,⟨⟨Z466,Z4097,Z466,Z466⟩,Z1339,Z2188,(R u121 Z2973 121)⟩,⟨(R Z666 u69 69),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2389,Z3327⟩,⟨(R Z932 u81 81),Z1819,Z2583,Z3666⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3997,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1156 85),Z2029,(R Z2830 u56 56)⟩,⟨⟨(R u76 Z498 76),Z4114,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1452 21),(R u37 Z2287 37),Z3052⟩,⟨(R Z719 u80 80),Z1723,Z2414,Z3446⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1868 u108 108),(R (R Z2619 u59 59) u179 179),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R Z1037 u92 92),Z1905,(R u120 Z2674 120)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1221 120),(R u57 Z2070 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u76 Z543 76),Z4136,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1536,Z2347,(R Z3206 u128 128)⟩,⟨(R (R Z798 u12 12) u32 32),Z1760,Z2450,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1939 101),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z417 1),Z4082,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨(R Z640 u5 5),Z4157,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u27 Z1571 27),Z2373,(R Z3259 u128 128)⟩,⟨Z904,Z1797,(R u121 Z2516 121),Z3637⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,(R u85 Z1111 85),(R u101 Z1988 101),(R u120 Z2792 120)⟩,⟨⟨Z478,Z4101,Z478,Z478⟩,(R u27 Z1358 27),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨Z671,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2394,Z3359⟩,⟨(R u27 Z941 27),(R (R Z1842 u44 44) u164 164),Z2590,Z3696⟩⟩,⟨⟨⟨Z183,Z4011,Z183,Z183⟩,(R u85 Z1166 85),(R u120 Z2043 120),(R u120 Z2840 120)⟩,⟨⟨Z502,Z4118,Z502,Z502⟩,(R u21 Z1467 21),(R u101 Z2304 101),(R (R Z3102 u92 92) u108 108)⟩,⟨Z724,Z1728,Z2418,Z3471⟩,⟨Z993,(R u37 Z1874 37),Z2642,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1007,(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨(R Z272 u5 5),Z4022,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),(R u120 Z2049 120),Z2858⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u85 Z1488 85),(R u101 Z2317 101),(R u57 Z3118 57)⟩,⟨(R Z748 u143 143),Z1735,Z2426,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u120 Z2679 120)⟩,⟨⟨(R Z377 u136 136),Z4041,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1227 120),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R Z564 u91 91),Z4142,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1541 96),Z2359,Z3211⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4087,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1313 u58 58) u154 154),(R Z2164 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z648,(R Z4165 u62 62),Z648,Z648⟩,(R u96 Z1587 96),Z2379,Z3317⟩,⟨Z922,Z1808,(R (R Z2563 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3979 u62 62),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z2799⟩,⟨⟨(R u76 Z488 76),Z4106,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R Z2219 u108 108),(R u121 Z2982 121)⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),Z2401,Z3412⟩,⟨(R u27 Z954 27),Z1854,Z2601,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3871,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u148 148),(R u101 Z1892 101),Z2655⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,(R u120 Z2053 120),(R u120 Z2892 120)⟩,⟨⟨(R u27 Z529 27),Z4128,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1517,Z2329,(R u121 Z3137 121)⟩,⟨(R Z774 u80 80),Z1751,Z2430,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u120 Z2684 120)⟩,⟨⟨(R Z401 u80 80),Z4045,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4147,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1546,Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z896,Z1775,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3609⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R Z1336 u92 92),Z2168,(R u121 Z2943 121)⟩,⟨Z657,Z1599,Z2385,Z3322⟩,⟨Z927,Z1814,Z2577,Z3661⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3990,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1143 21),Z2016,Z2824⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,Z1409,Z2276,(R u121 Z3036 121)⟩,⟨Z707,(R u101 (R u65 Z1703 65) 101),Z2411,Z3430⟩,⟨Z969,(R Z1865 u108 108),(R (R Z2615 u59 59) u179 179),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u101 Z1898 101),Z2662⟩,⟨⟨Z335,Z4031,Z335,Z335⟩,(R u96 Z1216 96),Z2059,(R u120 Z2901 120)⟩,⟨⟨(R Z534 u12 12),Z4133,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 Z1529 96),Z2340,Z3201⟩,⟨Z781,Z1755,Z2435,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1936 101),Z2688⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u121 Z1268 121),Z2126,(R u121 Z2931 121)⟩,⟨⟨Z618,(R Z4152 u62 62),Z618,Z618⟩,(R u27 Z1566 27),Z2370,(R (R Z3237 u59 59) u191 191)⟩,⟨Z901,Z1788,Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z469,Z4098,Z469,Z469⟩,(R Z1340 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨(R Z668 u69 69),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2390,Z3328⟩,⟨(R Z933 u81 81),Z1822,Z2586,Z3668⟩⟩,⟨⟨⟨Z180,Z4001,Z180,Z180⟩,(R u85 Z1157 85),(R Z2032 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z499 76),Z4115,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1456 21),(R u37 Z2290 37),(R (R Z3099 u108 108) u128 128)⟩,⟨(R Z720 u80 80),Z1724,Z2415,Z3449⟩,⟨Z989,(R Z1869 u108 108),Z2626,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1906 37),Z2675⟩,⟨⟨(R Z352 u69 69),Z4037,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1222 96),(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z545 76),Z4138,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1537 96),(R Z2353 u62 62),(R Z3207 u128 128)⟩,⟨(R (R Z800 u12 12) u32 32),Z1761,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R Z642 u5 5),(R Z4158 u62 62),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u27 Z1572 27),Z2374,(R Z3260 u128 128)⟩,⟨Z906,Z1798,(R Z2537 u81 81),Z3639⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u120 Z2793 120)⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,(R (R (R u27 Z1363 27) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z672,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2395,Z3372⟩,⟨Z943,(R (R Z1843 u44 44) u164 164),Z2591,Z3742⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4013 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R u120 Z2841 120)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R Z1470 u157 157),(R u101 Z2310 101),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨Z730,Z1729,Z2420,Z3488⟩,⟨Z995,(R u37 Z1875 37),Z2643,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1011 u148 148),(R u101 Z1889 101),Z2649⟩,⟨⟨Z284,Z4023,Z284,Z284⟩,Z1180,Z2050,(R u120 Z2888 120)⟩,⟨⟨(R u27 Z524 27),Z4125,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1496,(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨(R Z771 u80 80),Z1737,Z2427,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3916 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u37 Z1912 37),(R u120 Z2680 120)⟩,⟨⟨Z380,Z4042,Z380,Z380⟩,(R u120 (R u96 Z1228 96) 120),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z593 76),Z4143,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1542 96),Z2361,Z3225⟩,⟨(R u21 (R u1 Z849 1) 21),Z1772,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3603⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3959 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1314 u58 58) u154 154),(R Z2165 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z650,Z4166,Z650,Z650⟩,(R u96 Z1588 96),Z2380,Z3318⟩,⟨Z923,Z1809,(R (R Z2565 u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3980,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z2804⟩,⟨⟨(R u76 Z489 76),Z4107,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u27 Z1396 27),(R Z2220 u108 108),(R u121 Z3026 121)⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),Z2402,Z3424⟩,⟨(R u27 Z956 27),Z1856,Z2607,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3872,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R u101 Z1894 101),Z2656⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1206 u32 32) u56 56),(R u120 Z2054 120),(R u120 Z2895 120)⟩,⟨⟨Z530,Z4130,Z530,Z530⟩,(R (R Z1524 u32 32) u62 62),Z2330,(R u121 Z3138 121)⟩,⟨(R Z775 u80 80),Z1752,Z2431,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u120 Z2685 120)⟩,⟨⟨(R Z403 u80 80),Z4047,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1245 57),Z2112,(R u57 Z2928 57)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4148,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1551,Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1782,(R (R Z2485 u80 80) u128 128),Z3610⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R Z1337 u92 92),(R Z2169 u108 108),(R u121 Z2944 121)⟩,⟨Z660,(R Z1605 u91 91),Z2387,Z3323⟩,⟨Z929,Z1817,Z2579,Z3663⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3993,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1144 21),Z2018,Z2826⟩,⟨⟨(R u76 Z496 76),(R Z4112 u62 62),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1447,(R u37 Z2278 37),(R u121 Z3037 121)⟩,⟨Z714,(R u101 (R u65 Z1704 65) 101),Z2412,Z3441⟩,⟨Z972,(R Z1866 u108 108),(R (R Z2616 u59 59) u179 179),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u101 Z1901 101),Z2663⟩,⟨⟨Z336,(R Z4032 u62 62),Z336,Z336⟩,(R u120 (R u96 Z1217 96) 120),Z2064,(R u120 Z2904 120)⟩,⟨⟨(R u76 Z539 76),Z4134,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1530 96),Z2342,Z3204⟩,⟨Z786,Z1756,Z2437,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2689⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),Z2135,(R u121 Z2932 121)⟩,⟨⟨Z619,Z4153,Z619,Z619⟩,Z1569,Z2371,Z3257⟩,⟨Z902,Z1791,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u120 Z2790 120)⟩,⟨⟨Z476,(R Z4099 u62 62),Z476,Z476⟩,(R u27 Z1349 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨(R Z669 u69 69),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2391,Z3351⟩,⟨(R Z934 u81 81),(R (R Z1839 u44 44) u164 164),Z2588,Z3670⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4003,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1158 85),(R Z2034 u56 56),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z500 76),Z4116,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1461 21),(R u37 Z2296 37),(R (R Z3100 u92 92) u128 128)⟩,⟨(R Z721 u80 80),Z1726,Z2416,Z3469⟩,⟨Z990,(R Z1870 u108 108),Z2630,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u37 Z1907 37),Z2676⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,(R u120 (R u96 Z1223 96) 120),(R u57 Z2076 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z547 76),(R Z4139 u62 62),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1538 96),(R Z2354 u62 62),(R Z3208 u128 128)⟩,⟨(R (R Z802 u12 12) u32 32),Z1763,(R (R Z2457 u44 44) u176 176),Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3954,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u101 Z1941 101),Z2697⟩,⟨⟨(R Z429 u137 137),Z4084,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R Z1310 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R Z644 u5 5),(R Z4159 u62 62),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1577 u32 32),Z2375,(R Z3261 u128 128)⟩,⟨Z908,Z1799,Z2541,Z3641⟩⟩,⟨⟨⟨Z147,Z3975,Z147,Z147⟩,Z1128,(R u101 Z1996 101),(R u120 Z2794 120)⟩,⟨⟨(R Z480 u12 12),Z4103,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R u27 Z1364 27) u59 59) u155 155),Z2214,(R u121 Z2979 121)⟩,⟨Z680,Z1659,Z2398,Z3375⟩,⟨(R u27 Z944 27),(R (R Z1844 u44 44) u164 164),Z2592,Z3745⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4017,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1168 85),Z2046,(R u120 Z2842 120)⟩,⟨⟨Z504,Z4121,Z504,Z504⟩,(R u85 Z1475 85),(R u101 Z2311 101),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨Z731,Z1730,Z2421,Z3489⟩,⟨Z996,(R u37 Z1876 37),Z2644,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422649416) (lf 57349) (lf 57349)) (lf 385059) (lf 4058707078566841466894) (lf 679987)) (node (lf 13490069641) (lf 11879653521) (lf 1108003719927611542) (lf 3187075)) (node (lf 117108525670533) (lf 1564735) (lf 140202699514015) (lf 3342685)) (node (lf 811043) (lf 113812943986823) (lf 66527500509225) (lf 11274616867))) (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 4094009357) (lf 12396644407632502292496) (lf 1728691)) (node (lf 113810124955783) (lf 270246767524872212) (lf 794715) (lf 3162395)) (node (lf 118208171532423) (lf 12752224432) (lf 15504023779) (lf 3252619)) (node (lf 99517145063557) (lf 468418346611146760) (lf 9150634525732254580904) (lf 13087604776))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 6107619411) (lf 136905708437736)) (node (lf 3025491222364862709779) (lf 30789681332246) (lf 53332690034775) (lf 3195179)) (node (lf 981871590655615122) (lf 55530505183301) (lf 8707908163813707907236) (lf 139647641436176)) (node (lf 6912598055) (lf 12175328519692063703106) (lf 15906480301) (lf 123157382692916))) (node (node (lf 22541129293831) (lf 16040452239) (lf 1098995421161226388) (lf 8188166204)) (node (lf 46732801187861) (lf 1548349) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 52231030431767) (lf 125908377182341) (lf 9076870068535266394310) (lf 139648446742556)) (node (lf 3837174995301750308872) (lf 14027432133) (lf 16040960177) (lf 15302418532)))) (node (node (node (node (lf 548871) (lf 117661971955796) (lf 548871) (lf 548871)) (lf 1532077) (lf 14966972615) (lf 2007267)) (node (lf 9887797121271134789636) (lf 3959857203) (lf 778331) (lf 3260675)) (node (lf 2080563219) (lf 8523341871) (lf 1843297) (lf 3162467)) (node (lf 55528357437477) (lf 127008023044231) (lf 16712016103) (lf 13422362659))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 123709085556937) (lf 16712114357)) (node (lf 1187857) (lf 846776247694688404) (lf 6510256205) (lf 3211553)) (node (lf 10067542152) (lf 1540272) (lf 59930162520133) (lf 86871082516496)) (node (lf 125906229502117) (lf 114912455598217) (lf 876643) (lf 123156577386536))) (node (node (node (lf 4765048839) (lf 17047576702) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 14698586323) (lf 16712106216)) (node (lf 14161191059) (lf 8120639541) (lf 53332690001951) (lf 3326251)) (node (lf 1286173) (lf 55531042086981) (lf 1892455) (lf 98966515908636)) (node (lf 127004935774343) (lf 1925325) (lf 69826438291503) (lf 15772057652))) (node (node (lf 40134926016521) (lf 1369121227842879504) (lf 52232641470535) (lf 69827176546398)) (node (lf 10537312403) (lf 4094074925) (lf 123710025162959) (lf 3162443)) (node (lf 855771350710796430) (lf 1630279) (lf 9076870068535266164902) (lf 10603749406)) (node (lf 128104984289447) (lf 15906480269) (lf 15638077617) (lf 1925187)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 14966972559) (lf 2023651)) (node (lf 95118293049477) (lf 12550840499) (lf 6376087579) (lf 3178761)) (node (lf 5838725143) (lf 17114325179) (lf 53332622835744) (lf 3178861)) (node (lf 29140078338053) (lf 1646665) (lf 16712016101) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 15101206729) (lf 17114800375)) (node (lf 936845489248256140) (lf 1098981675319459988) (lf 6510190621) (lf 3195173)) (node (lf 1212552) (lf 680003) (lf 59930162274341) (lf 13087408144)) (node (lf 1026919682362613892) (lf 1044945627757707400) (lf 1925347) (lf 15771959336))) (node (node (lf 10134610055) (lf 12819243183) (lf 8043744303020015894674) (lf 1007675)) (node (lf 14161240211) (lf 4228358203) (lf 69825364451415) (lf 3244349)) (node (lf 846763051944411276) (lf 117111747322053) (lf 56631493189671) (lf 116558702215196)) (node (lf 26940786663461) (lf 1794243) (lf 16040911055) (lf 13423370312))) (node (node (lf 11342520455) (lf 1450159) (lf 51682885648406) (lf 140204310257855)) (node (lf 117110136283283) (lf 12685107381) (lf 123710025097375) (lf 3342667)) (node (lf 53328528793629) (lf 47833655336967) (lf 57731273498697) (lf 117658348077086)) (node (lf 128104984289417) (lf 6376005711) (lf 130857723101360) (lf 16644595832)))) (node (node (node (node (lf 106662426886276) (lf 123159664394326) (lf 106662426886276) (lf 106662426886276)) (lf 4094042157) (lf 53331750412305) (lf 2056403)) (node (lf 918828892453707908) (lf 33538661720085) (lf 14698569883) (lf 3227925)) (node (lf 14429642899) (lf 140200551866527) (lf 1843408) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 360328107062231048) (lf 128108474212521) (lf 16643981347))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 1728595) (lf 17114783959)) (node (lf 1543675923) (lf 3422871575) (lf 696349) (lf 3227943)) (node (lf 102815008792731) (lf 1728707) (lf 486445941139210276) (lf 123154966773776)) (node (lf 56628003282983) (lf 647235) (lf 7315693613) (lf 13087703092))) (node (node (lf 13355901063) (lf 11745419407) (lf 46734747664404) (lf 17114816699)) (node (lf 46731190509587) (lf 12685107355) (lf 52232641437727) (lf 3178821)) (node (lf 103364630315148) (lf 117111478853765) (lf 468430992672604198) (lf 126454307012636)) (node (lf 31338833174537) (lf 5436448837) (lf 140203773452495) (lf 14362894422))) (node (node (lf 11342520453) (lf 11879686289) (lf 122609976533143) (lf 1148555359906676926)) (node (lf 12147925125) (lf 12685058205) (lf 140202699612319) (lf 3227987)) (node (lf 1297089471455674396) (lf 98530627489893313900199942) (lf 57731273269289) (lf 10604077086)) (node (lf 1044928033423917192) (lf 5302181903) (lf 1007699) (lf 117661166649416))))) (node (node (node (node (node (lf 155653) (lf 15772221512) (lf 155653) (lf 155653)) (lf 483375) (lf 14027448519) (lf 67076786634802)) (node (lf 13490266249) (lf 1450129) (lf 1108007568553853078) (lf 3195139)) (node (lf 117110136283269) (lf 4228341791) (lf 9371954918371161194702) (lf 3211615)) (node (lf 1351717) (lf 127008023060679) (lf 15638257893) (lf 12080021539))) (node (node (node (lf 1409392645) (lf 136353804124246) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 123709085573321) (lf 9224480056518695862450)) (node (lf 113811198828687) (lf 103915996995733) (lf 745557) (lf 3277083)) (node (lf 963857191810515078) (lf 1556668) (lf 1053968771944571074) (lf 3187075)) (node (lf 125906229469349) (lf 110514274869385) (lf 1925227) (lf 109962437656616))) (node (node (node (lf 4764852231) (lf 139653412798566) (lf 4764852231) (lf 4764852231)) (lf 4228243495) (lf 5839151123) (lf 16712122612)) (node (lf 10134659219) (lf 34088618868758) (lf 69825498701915) (lf 3244331)) (node (lf 981886983952629915) (lf 55531042054213) (lf 9003056068993060733092) (lf 86871887822876)) (node (lf 6912532487) (lf 1695949) (lf 1067481769849749676) (lf 125356405981236))) (node (node (lf 40134925950983) (lf 1450033) (lf 1098995421161226388) (lf 2089087)) (node (lf 46732801122309) (lf 33539064504349) (lf 123710025195735) (lf 3227975)) (node (lf 122606218076311) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 10603487262)) (node (lf 97318121824421) (lf 15906513101) (lf 16040927409) (lf 15435874371)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 16040714439) (lf 2007251)) (node (lf 86321394720901) (lf 3557187603) (lf 745555) (lf 3293443)) (node (lf 47830836371475) (lf 8523341855) (lf 6510338129) (lf 3228003)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 15638257865) (lf 14227767331))) (node (node (node (lf 10000343173) (lf 15033262176) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 14027432137) (lf 16443547861)) (node (lf 2951623176328392572936) (lf 1098981675319574692) (lf 794709) (lf 3244321)) (node (lf 1228948) (lf 1597507) (lf 59930162520101) (lf 92368640737296)) (node (lf 125906229436549) (lf 1044949476249747652) (lf 1007723) (lf 125355600674856))) (node (node (node (lf 10134560903) (lf 139654620758136) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14295916691) (lf 2056315)) (node (lf 10403111059) (lf 8120639529) (lf 69825498701903) (lf 3178801)) (node (lf 1946378261) (lf 55531042021381) (lf 61029942616135) (lf 10469531676)) (node (lf 95668787273862) (lf 1695939) (lf 13503516619794991923246) (lf 136351522422836))) (node (node (lf 9740205138888510980100) (lf 11879702697) (lf 52232641470487) (lf 69827176546366)) (node (lf 12147925139) (lf 4094074909) (lf 140202833862871) (lf 3195211)) (node (lf 999886538786652302) (lf 47834058006599) (lf 9076870067985174806694) (lf 13087522846)) (node (lf 97318121808009) (lf 1062963875027648652) (lf 130857723298000) (lf 1597547)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 16040714383) (lf 2023635)) (node (lf 112710479093893) (lf 12148170899) (lf 14967070931) (lf 3178765)) (node (lf 5838659591) (lf 12819226783) (lf 1843422) (lf 3309933)) (node (lf 55528894341157) (lf 57729259987013) (lf 15638241481) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 123709085524113) (lf 16712130791)) (node (lf 936845489248256136) (lf 3825524759) (lf 794653) (lf 3227941)) (node (lf 32437673631771) (lf 811075) (lf 486445941139456068) (lf 109960827043856)) (node (lf 1026919682631049348) (lf 1044949476249747592) (lf 2056427) (lf 136350717116456))) (node (node (lf 11208351879) (lf 11879702671) (lf 1744981) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 52232909938719) (lf 3211583)) (node (lf 86321998758028) (lf 125907840344261) (lf 61029808136231) (lf 117658213859356)) (node (lf 22542605918217) (lf 1925339) (lf 16040911023) (lf 14227767363))) (node (node (lf 13490004103) (lf 11879702673) (lf 47834259308566) (lf 1148555360443678942)) (node (lf 10537312389) (lf 12685107357) (lf 140202833862815) (lf 3178833)) (node (lf 53328528793617) (lf 56629748359175) (lf 57731273498665) (lf 123155906297886)) (node (lf 792726454291169416) (lf 7449747535) (lf 130857454665904) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 44535388905489) (lf 2056371)) (node (lf 87420906365063) (lf 270246767524986916) (lf 16846119067) (lf 3326229)) (node (lf 10671546503) (lf 1144019321196232862) (lf 1859683) (lf 3285391)) (node (lf 99517413531813) (lf 3837283095438648967176) (lf 16712016073) (lf 17046683683))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 5839167571) (lf 16577781975)) (node (lf 5570207763) (lf 4228177943) (lf 630813) (lf 3309863)) (node (lf 120407194837147) (lf 1859779) (lf 128108474179749) (lf 125353990062096)) (node (lf 2751782919) (lf 745551) (lf 13429720636300764741676) (lf 109963242962996))) (node (node (lf 13356032135) (lf 16040452263) (lf 134154714497220) (lf 1007725)) (node (lf 46732801122323) (lf 12819325083) (lf 69825364418591) (lf 3227973)) (node (lf 1302559) (lf 125907571875973) (lf 495453140528185382) (lf 10469859356)) (node (lf 3837174995301750325284) (lf 663629) (lf 140203773452463) (lf 15033172035))) (node (node (lf 13490004101) (lf 1450157) (lf 1108007568553951430) (lf 1148553160883421374)) (node (lf 14295408773) (lf 12684992669) (lf 140202699579599) (lf 3277139)) (node (lf 303139) (lf 98531217785703672605851654) (lf 66527500738633) (lf 15771877406)) (node (lf 1044931881915957384) (lf 7449862223) (lf 1007667) (lf 123158724870216))))) (node (node (node (node (node (lf 155655) (lf 136352864600136) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 14966989007) (lf 2023669)) (node (lf 7379454313395251101828) (lf 1466419) (lf 9076798001593970114710) (lf 3227907)) (node (lf 7822230220957683957892) (lf 8523341883) (lf 8265145767599913156766) (lf 3318163)) (node (lf 29140078370853) (lf 118210990497927) (lf 128108608659657) (lf 548899))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 14027448521) (lf 16712114405)) (node (lf 927837190414786694) (lf 134702859460773) (lf 6107602973) (lf 3326235)) (node (lf 10134659209) (lf 12752224432) (lf 1876069) (lf 3219847)) (node (lf 125905424130181) (lf 128106595147913) (lf 893035) (lf 116559507521576))) (node (node (node (lf 2617434119) (lf 16644923512) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 102157552558725185994768402) (lf 136905708437736)) (node (lf 10403094675) (lf 34088216215574) (lf 53332690001999) (lf 3260715)) (node (lf 981886983818403986) (lf 46734143692805) (lf 9003074083391570215076) (lf 10469269532)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 1957999) (lf 126455917625396))) (node (node (lf 40133315338245) (lf 26941189333009) (lf 134154714382484) (lf 69827243532351)) (node (lf 10182836931262867980292) (lf 4094124085) (lf 140202833862875) (lf 3293511)) (node (lf 122606218043535) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 92369580261406)) (node (lf 92919941079177) (lf 15906480325) (lf 15906709713) (lf 15436636262)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 13893165199) (lf 2007219)) (node (lf 95118293082253) (lf 483379) (lf 1007707) (lf 3326211)) (node (lf 5838659603) (lf 11732696719070832476190) (lf 6510338081) (lf 3309923)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 15638257833) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 15101206733) (lf 16443547829)) (node (lf 2951695242168969052172) (lf 1098981675319574676) (lf 6510256157) (lf 3293473)) (node (lf 10067542152) (lf 565315) (lf 55531981545509) (lf 98965710602256)) (node (lf 810742502202318980) (lf 936859236700815496) (lf 1941739) (lf 126455112319016))) (node (node (lf 11208302727) (lf 4058562945784431820814) (lf 14698602707) (lf 1040507)) (node (lf 12013723795) (lf 66524279119913) (lf 53332689936415) (lf 3244337)) (node (lf 103914386186381) (lf 97926681079912863791333380) (lf 61029808365639) (lf 13087506460)) (node (lf 126455515504774) (lf 1794255) (lf 13503584176538449985582) (lf 139650057355316))) (node (node (lf 9731907719) (lf 11879702697) (lf 52232641372183) (lf 69827176415294)) (node (lf 14295408787) (lf 4094009373) (lf 123710025162911) (lf 3244363)) (node (lf 999903581552459926) (lf 56630151028807) (lf 1908841) (lf 109961766567966)) (node (lf 128104984289445) (lf 1695823) (lf 130857723297968) (lf 1925315)))) (node (node (node (node (lf 1597575) (lf 136353669906516) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 1712209) (lf 2023603)) (node (lf 112711552966797) (lf 12550824083) (lf 16846151899) (lf 3244301)) (node (lf 10256777031044682629126) (lf 17114325167) (lf 15101313232) (lf 3342701)) (node (lf 55528894275589) (lf 40136939708425) (lf 15638241449) (lf 876579))) (node (node (node (lf 11074183301) (lf 15301697636) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 14027399313) (lf 16712130775)) (node (lf 936845489248239752) (lf 4228276263) (lf 696397) (lf 3309861)) (node (lf 10404368998033204142098) (lf 1614019) (lf 486445941139456036) (lf 116557896908816)) (node (lf 1368103) (lf 1044949476249731208) (lf 1941613) (lf 139649252048936))) (node (node (lf 13355835527) (lf 16040468655) (lf 5704933397) (lf 8523833403)) (node (lf 1220629) (lf 4501284810151336230938) (lf 69825364451359) (lf 3277119)) (node (lf 103364630364308) (lf 112713432342661) (lf 495453140528414790) (lf 123155772080156)) (node (lf 57727112241189) (lf 1053962173398220994) (lf 17114718415) (lf 14228676692))) (node (node (lf 110512261111943) (lf 11879686313) (lf 51682885550102) (lf 1148555360443678910)) (node (lf 12147990677) (lf 103916399665309) (lf 140202699612375) (lf 3211601)) (node (lf 53328528777233) (lf 56630687948871) (lf 66527500755017) (lf 125354929586206)) (node (lf 1044931881915957412) (lf 6375989319) (lf 129757943038128) (lf 17047249022)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 53331750363153) (lf 1859795)) (node (lf 96217938927759) (lf 270246767524986900) (lf 1126021967331868826) (lf 3211543)) (node (lf 14429708439) (lf 12819341489) (lf 6913040483) (lf 3309935)) (node (lf 95119098552453) (lf 468414498119122952) (lf 16712016041) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 15435915366) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 6107603027) (lf 2039929)) (node (lf 1812127763) (lf 34088618967078) (lf 12839366270349736509468) (lf 3326247)) (node (lf 102814874558611) (lf 1613893) (lf 9003074085041039229124) (lf 15771762704)) (node (lf 6912548903) (lf 876623) (lf 15906676941) (lf 116560312827956))) (node (node (lf 7305658333200028598407) (lf 12819226767) (lf 117112082825364) (lf 1007677)) (node (lf 29139004465157) (lf 12550824091) (lf 69825364353055) (lf 3293509)) (node (lf 34636831121431) (lf 125908377247941) (lf 131407277777095) (lf 15771861020)) (node (lf 3837174991453258285064) (lf 630853) (lf 9372022478413690945710) (lf 15033983072))) (node (node (lf 110512261111941) (lf 11879653521) (lf 999917328870719638) (lf 9408965512754617893054)) (node (lf 14295670933) (lf 103915996946589) (lf 122609976598687) (lf 3293523)) (node (lf 319523) (lf 118211393167559) (lf 66527500738601) (lf 136350046027806)) (node (lf 1044931881915941000) (lf 6375989263) (lf 811091) (lf 125357748158536))))) (node (node (node (node (node (lf 286727) (lf 139651399532616) (lf 286727) (lf 286727)) (lf 1433773) (lf 16040730831) (lf 2056437)) (node (lf 1155085) (lf 434227) (lf 1794139) (lf 3252619)) (node (lf 1237015) (lf 4228243487) (lf 9371954918371161129118) (lf 3342687)) (node (lf 24741763391493) (lf 127008023109831) (lf 128108608659625) (lf 1597475))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 15101206735) (lf 16712114389)) (node (lf 927837191354310790) (lf 134702859460757) (lf 745501) (lf 3178785)) (node (lf 10067542152) (lf 1556656) (lf 57731139264581) (lf 85771570872336)) (node (lf 99517413499013) (lf 128107132035269) (lf 909419) (lf 117659019165736))) (node (node (node (lf 4764917767) (lf 17046683755) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 14430150867) (lf 16712122600)) (node (lf 12013707411) (lf 3825639465) (lf 69825498701911) (lf 3309867)) (node (lf 981886983952621714) (lf 55530236715013) (lf 9003074085041038983332) (lf 92369446043676)) (node (lf 127005338443943) (lf 1794253) (lf 69826438291535) (lf 12080472116))) (node (node (lf 40134925950981) (lf 26941055115281) (lf 1761367) (lf 69826438225983)) (node (lf 10182981046450943836164) (lf 33538661785629) (lf 123710025195679) (lf 3342663)) (node (lf 122608365592727) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 98966650126366)) (node (lf 97318121824393) (lf 13758931085) (lf 15906513073) (lf 876611)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 16040845519) (lf 2056439)) (node (lf 112710479126669) (lf 417811) (lf 6376087635) (lf 3350935)) (node (lf 2080563207) (lf 12819325087) (lf 6510223393) (lf 3342691)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 128108608430249) (lf 15033172003))) (node (node (node (lf 13221568645) (lf 136354475212896) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 14027432081) (lf 16443416757)) (node (lf 936828446616682632) (lf 1098977826827436180) (lf 794701) (lf 3178789)) (node (lf 1228936) (lf 581699) (lf 59930430971973) (lf 9664225296)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 1958123) (lf 11275165736))) (node (node (lf 13355786375) (lf 11879702695) (lf 14430134419) (lf 1007707)) (node (lf 14161207443) (lf 1531963) (lf 69825498701855) (lf 3260721)) (node (lf 103914386137229) (lf 97926681115943859833552900) (lf 61029808365607) (lf 109961632350236)) (node (lf 1384489) (lf 1925327) (lf 17114718439) (lf 13422362691))) (node (node (lf 110510650499207) (lf 11879702673) (lf 51682885648454) (lf 69826371108926)) (node (lf 117108525670547) (lf 11658617006051033448476) (lf 140202833862863) (lf 3293515)) (node (lf 999903581552427150) (lf 56630687899719) (lf 66527500755045) (lf 116558836432926)) (node (lf 128104447385737) (lf 5436465223) (lf 1071986469257216176) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 53331750412361) (lf 2056419)) (node (lf 918828891648401540) (lf 1482805) (lf 14967070875) (lf 3178773)) (node (lf 10671546515) (lf 17114325151) (lf 15101313232) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 468418346611163204) (lf 136904835899561) (lf 1925155))) (node (node (node (lf 13221666949) (lf 15772450916) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 15101206673) (lf 17114783975)) (node (lf 1204243) (lf 4228276247) (lf 5704884253) (lf 3211559)) (node (lf 87421711769747) (lf 1630403) (lf 468429893160960036) (lf 117657408552976)) (node (lf 3154452519) (lf 647245) (lf 7315693645) (lf 12080144436))) (node (node (lf 11208417415) (lf 12819226791) (lf 5704818709) (lf 17114816731)) (node (lf 29139004465171) (lf 12819341499) (lf 69825364418639) (lf 3350935)) (node (lf 103364630364300) (lf 125908377215173) (lf 495453140528414758) (lf 125354795368476)) (node (lf 26940786663433) (lf 1679437) (lf 17114718383) (lf 14362001475))) (node (node (lf 9731907717) (lf 11879686313) (lf 423386199232135190) (lf 1148555360443547838)) (node (lf 14295474325) (lf 12685058221) (lf 122610245099679) (lf 3162451)) (node (lf 1297054836638056464) (lf 56630687883271) (lf 66527500754985) (lf 126454441230366)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1007715) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 14362173526) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 12396644407632502292552) (lf 1859763)) (node (lf 96217938911367) (lf 252230719546621972) (lf 6510305365) (lf 3277079)) (node (lf 14429642887) (lf 12752224432) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 125905692598437) (lf 468418346611163144) (lf 15638012073) (lf 11274838056))) (node (node (node (lf 2617319431) (lf 15772467302) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 5704933395) (lf 136905708437736)) (node (lf 3422740499) (lf 34088618967062) (lf 1826911) (lf 3162411)) (node (lf 120409073901723) (lf 46734412161093) (lf 9003074085041039229092) (lf 136349106503696)) (node (lf 56627600613383) (lf 876635) (lf 15906676909) (lf 117659824472116))) (node (node (lf 1122313) (lf 16040583343) (lf 134154714497172) (lf 892989)) (node (lf 46731190509573) (lf 16845856923) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 52231030431771) (lf 117111747289221) (lf 128108608413863) (lf 136349911810076)) (node (lf 3837174995301750325256) (lf 893005) (lf 16040960209) (lf 15301640259))) (node (node (lf 11342585993) (lf 1450153) (lf 1108007568553951382) (lf 3162371)) (node (lf 99516339626117) (lf 851282596235411612) (lf 140202699579551) (lf 3178845)) (node (lf 417827) (lf 127007486189767) (lf 57731139051561) (lf 139648580960286)) (node (lf 483373) (lf 7449731087) (lf 811059) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2426c36f08dd 0x19b2154c2a90c1a 0x2146185884f8c9a 0x542429c43b08e1) (w 0x84a42ac22d045e 0x19b242bc311062a 0xf9c04b48598bf2 0x217617c82ac90b7)) (q (w 0x217e31c84fb08f5 0x21862ac85ff0581 0x2142431c36f08e9 0x18242a34865899e) (w 0x6dc15e45418a82 0x1b0c0cb82050612 0x1a1434086870d5e 0x2922a3c00b0cfe))) (q (q (w 0x187c2b1486784c2 0x186433948698c2a 0x17ec15f486b8c26 0x13c427383d490db) (w 0x21c6300847090df 0x1176232860b08b9 0x444232c287057d 0x21d631c847e90e7)) (q (w 0x46c00c4877823a 0x4442394879822e 0x11c243ec43b10f7 0x21fe21d811109b6) (w 0x11f623e86130905 0x84a241c4e906fa 0x117a187c30f0626 0x10ec237488181fa)))) (q (q (q (w 0x192430286469107 0x192639286ea8c8f 0x1f3422384ff10e9 0x22163df87670f7a) (w 0x14f2443c5fd0a6d 0xb2414f48898b32 0x22361c185669117 0x11fa447c3830901)) (q (w 0x17e4334489189da 0x116a44ac46f1127 0x18bc440489786a2 0x22662b788269103) (w 0x1d4244dc59b0c8d 0x84a44ec74901fa 0x215c40b489f84ea 0x91415e48a19026))) (q (q (w 0xd4422e42458492 0x228e13f83288493 0x222a452c4310a31 0x18d4412488b850e) (w 0x3f43ce48a78c62 0x3f43dd48a98f4a 0x3f440a48ab8fee 0x3f440b48ad8f96)) (q (w 0x1c1437748af8f9a 0x22c610283c10d8e 0x1fe4459c6350c85 0x18a43dd48b5900a) (w 0xffc44a48b7900a 0xe1400c43ff87f2 0x22e618b8326912b 0x1b26102868f0d91))))) (q (q (q (q (w 0x5ba45dc44708bd 0x17fc29b48bd862e 0x21de27f8876917f 0x227407a80f70f79) (w 0xec41f083b2913b 0x230e11282129183 0x1202462c7f10031 0xcdc44a48c7870a)) (q (w 0x232621d8458912b 0x19b2465c4ed08f9 0x1b1c10248cd8ca6 0x233e31886428d8f) (w 0xc6a468c4f30a2d 0x7ea469c2d704ae 0x7f246ac58f0392 0xc9a46bc2750336))) (q (q (w 0x13cc45e48d984fe 0x236e07a8130917b 0x4643b5c76b0031 0x1dc246ec11d023e) (w 0x237e46e87d910f2 0x167c470c27f03f5 0x2396040812891c7 0x1912473c05f0261)) (q (w 0x93c18f48e98c4e 0x35409648eb84ae 0x4c2477c10711db 0xd5c2a148f181e6) (w 0x23d6175829a91e7 0x23de1e086490e2d 0x1c8434248f98b96 0xa6a47dc00b0d86)))) (q (q (q (w 0x1c8437648fd850e 0x2406263846e91ff 0xaf2481c2910425 0x63429b4905850e) (w 0x1a36347868c920f 0x14da347c18d03b5 0xc92484c18d0afe 0x17041ea490b85c2)) (q (w 0xcdc2f985ed0806 0x17cc11585ea921b 0x243e32c82128457 0xca419382fb061d) (w 0x1a1c342800a9223 0x1a1e312853c8d0b 0x17b42f983e30b85 0x245609c816c9227))) (q (q (w 0x245e3dd83430f85 0x6248cc6c90e3d 0x71c109491b8526 0xd2c1a287fc923b) (w 0x23ee47d8204923f 0xaf2361c6c30409 0x1bb41e049218bfe 0x248e17882128ddb)) (q (w 0xbd617e82f50425 0x195c27c813b0939 0x249611682ac85fb 0x19b2493c08b02b1) (w 0x19fc00549298bf6 0x16cc487467f8d02 0x243e43287708d03 0xb02495c43b1201)))))) (q (q (q (q (q (w 0x1804160492d850e 0xd842a1492f88e6 0x24ce09b81549263 0x562350c7230d41) (w 0x131c3da49358122 0x4dc06949378f4e 0x157e2af86469273 0x55249dc107024d)) (q (w 0x4dc0b4493d8276 0x250606a812a927f 0xa724a1c107025d 0x5aa4a2c2eb01c2) (w 0x111c23f4947818a 0xb7c16e86229293 0x252e02f812685bf 0x1924381494d820e))) (q (q (w 0x96405246498782 0x25460418130929f 0x248a4a9c10708e5 0x100c2f9492385ee) (w 0x255e19e845c92ab 0x14d24acc44708c1 0xb124adc29f0bfe 0x17b2162c30b0222)) (q (w 0x6ba4aec5f307c6 0xca407f895f844a 0x3fe17c82ad0556 0xd40d782250651) (w 0x245c1ce4961855a 0x155248bc7bb0af2 0x248a4b1c4730bfa 0x2596193832304de)))) (q (q (q (w 0xc8c194827910ad 0x25840d4830e92cf 0xeb24b4c2ab0646 0x189c321496b8862) (w 0x25be2ed821292db 0x11ea4b8c6291165 0x138c23d497389d2 0x221c22c4975889a)) (q (w 0x89415448878686 0xbec10949778652 0xcf42a242f385e6 0x25864b082aa92f3) (w 0x25ee2e385c91161 0x4ba4bec5fd0ab1 0xb4157497f809a 0x21424c0c0f90262))) (q (q (w 0x260443c498389b6 0x2616138832690f3 0xbdc4918987861e 0xd0c484498992d2) (w 0xbdc4b449098a3a 0x139c0a2498b861e 0x3ac129816f02d2 0x10a428c4253864e)) (q (w 0xabc25c88aa931b 0x25843a782f7035e 0x26040e7859101fe 0x263e2cd86050c2a) (w 0x1eea4c8c59b1005 0x263e1b7898f0b36 0x2022099c13305a9 0xabc07e89938972))))) (q (q (q (q (w 0x3fc17b8753035e 0x18d40e7859112c2 0x1efc30286151302 0x191c1638635131e) (w 0x1f244378766931f 0x9ec187486f8f72 0x15624cac3230652 0x16443e189978a3a)) (q (w 0x15642ff82c49333 0x206a162c1bd0ada 0x18d42b682c5132e 0x22ba162c591037a) (w 0xabc16287610972 0x258407f82f7035e 0x260431881cf0b22 0x248a162c6050c2a))) (q (q (w 0x4ac17c82f104a6 0x94e43c89691316 0x21e63a184b90edd 0x25a628984bf1105) (w 0x21e44c488211026 0xbdc0d782af01fa 0xb142c8896101fe 0x18544c08635039e)) (q (w 0x109c28b42c58c0a 0xb1c162899890f3 0x191c2b6898f037a 0x25862768516858b) (w 0xe442ac81d9122d 0x14620ecc7c30a3a 0x13a41ea8917885a 0xdbc3df847b09c6)))) (q (q (q (w 0x1ee43e481d906d2 0x190c31486250c16 0x109c274851683b3 0x262e27185129313) (w 0x7624c7c36f08e5 0x1ef20ecc56d058e 0x189c32381d9058e 0x76616286430c52)) (q (w 0x18f42cd82c7116d 0x191c16281d90c86 0x94c4c1877683b3 0x210c40e82c70f8a) (w 0x181430a86310c6a 0x94e3f2883f039e 0x190c31482c70f89 0x22de0888852858b))) (q (q (w 0x7660ec82530589 0x191a129c4150a31 0xac09542c58b12 0xb140ec4999825e) (w 0x266e13882f283b3 0xaa24cec97d08e5 0x5524cfc02b005a 0x15dc3ff49a18272)) (q (w 0x9ec19449a38b02 0x269e02b81ca934b 0xb2c42249a984ae 0x230e12888c29357) (w 0xbdc19482250561 0xc9c13889228563 0x3f423049ad8646 0xab44cf891a935f))))))) (q (q (q (q (q (q (w 0x3d446d804b1237 0xc6c18f49b185f2 0x15ac30b86749367 0x187c15549b58c6e) (w 0x12e43af49b78c12 0xa5c4ddc8ad1373 0xaa24dec8db0262 0x173c33949bf92be)) (q (w 0x26f60ec89bc9383 0x11e428b84150735 0xaba1cdc34306d2 0x15aa30fc6090c3e) (w 0x244c2d0839b0c76 0x9c419389a904be 0x26ba1cdc8051072 0x20524d4c62f088e))) (q (q (w 0xbdc02f89a90736 0x261c091439b9246 0x20142bf861f0736 0x3c016802f00f6) (w 0x20e40258125039e 0x2121cdc92305ee 0x261e28c84370862 0x270e19382550ce9)) (q (w 0x12c0e7839b130d 0xca44cf89be8737 0xe6e09281cf0736 0x15142a185e50a31) (w 0x18b4016802f0c3e 0x164c21885f28bcb 0x17c41f48098930f 0x261c04284370162)))) (q (q (q (w 0x9c4193825d04be 0xfa6346800a8133 0xac449185e50131 0xe6c31689b11236) (w 0x26ac0e781250096 0x2664de81d90fe2 0x26ea158c4e308f9 0xa5c04c812b01ea)) (q (w 0x1a41d0409983b2 0x179642b89848737 0x1a3617083010645 0x14da04cc2cb0131) (w 0x26c05947f18a3a 0x18b40d582ae9237 0x261e28e8556930b 0x48a492c925055d))) (q (q (w 0x562007c00f001a 0xdbc4cb49b18062 0x26f634086749377 0x1a024dfc30f064d) (w 0x12fc28949c584aa 0xbfa4e4c84f138f 0x214a4e5c207041a 0x14842b049cd820e)) (q (w 0x274625c8814939f 0x4c44e9c02f08c1 0x2756309860501f6 0x275e16382cb0f95) (w 0x19aa04cc09903b2 0x175c34041d98c9a 0x1b6a4ecc67b0cee 0x23fe1a683c111fe))))) (q (q (q (q (w 0x19ea4d2c2f71349 0x48a33cc6790c1e 0x8bc0d7467b8526 0x104c43349db8062) (w 0x216e019885a8827 0x1772029c053129d 0xcdc1c745dd8b5e 0xe3619b838c871f)) (q (w 0xe2a291c33b0a45 0xce4228438b866e 0xd9e19a836688a3 0xd921b1c33506c5) (w 0x16b42e14365866a 0x219e31a88e88b87 0x16ea42ec0f510b9 0x5f40e245bb8b4a))) (q (q (w 0x11161988444838b 0xd321a7c32d069d 0xcbc1bc434d865a 0xdee197837a86f3) (w 0x172a2e6c5a70b99 0x16a428f45cb8b4e 0x65e0bd81968a3f 0x23520ccc17b0331)) (q (w 0x18ac479407580ea 0x23ce315893091ab 0x26ea498c62f135d 0x82c486494f8ae2) (w 0xffe26b83fe921b 0x151a4bdc5a712f5 0x1a2c005454782f6 0x1a0e341800a8d17)))) (q (q (q (w 0x812005c6890015 0x1b0410246898d7e 0x81636282048d7f 0xf02360c6e90781) (w 0x1bbc1e046c58dd6 0xf0637883c08dd3 0x1112375c6fd0889 0x1bec22246ef8df2)) (q (w 0x111637b84448de3 0x147a37bc70b0a3d 0x1c3428f46f98e1e 0x147e384851e8df7) (w 0x1b02344c7230d11 0x1c8c22246c18e46 0x147e391851e888b 0x1a0a358c7250d61))) (q (q (w 0x1c9435f46838e4a 0x1b1639286c48d7f 0x1aca34cc7210d31 0x1c8435c46b38e42) (w 0x1b6e39086da8d73 0x1bba371c7210dc5 0x1c8437b46ef8e42 0x1b3e38d86ce8def)) (q (w 0x812005c71b0015 0x1c1435642058e36 0x1b7638286dc8d5b 0x1a2a372c7050dc9) (w 0x1c14374468b8e0a 0x1bae38286ea8dd3 0x1af2352c6d70d49 0x1b5c34d46bd8dae)))))) (q (q (q (q (q (w 0x1b5e3f680188d37 0x621e5c3cb0031 0xcd400c43398672 0x1bf63c38018866b) (w 0x62382c7eb0031 0xcdc00c432b8656 0xcee19d8018866f 0x621e2c3c50031)) (q (w 0x1e8400c43d187a2 0x1c2e3f080188e13 0x62386c7d10031 0x1fd400c470f8faa) (w 0x1c863ec80188e37 0x62391c7e50031 0x1ee400c47258fba 0x1cc639880188f0f))) (q (q (w 0xf5200cc74d0031 0x441ea4017802e 0x5600a83d48023 0x1bea1eac1810df1) (w 0x60428f46f98302 0x1bde0c086f68a3f 0x14e237dc18d12b5 0x22fc14d474d831a)) (q (w 0x15f43fe47a1831a 0xa2447d47b98b02 0xa740c587d18516 0xb40d747d58542) (w 0x23123ecc2af124a 0x21140088015002e 0x1f8608882be8fbb 0x1f9627284ef0029)))) (q (q (q (w 0xc2c3f5c2c910e5 0x1fd6143829c8fdb 0xa4c15748bf8592 0x3ec384495b8346) (w 0x167c1d949af81da 0x1eec1b787c49377 0x16342e785ec93bb 0x110c1b8868493bf)) (q (w 0x1ba24f0c47108ea 0x201a269c4d909a6 0x20ea4f1c83b0686 0x1db24f2c8070af6) (w 0x1fda4f3c7750af6 0x21e24f4c80d0af6 0x112c19a49eb89de 0x27be22e888113db))) (q (q (w 0x27c63dd857b0f85 0xc9a4e2c2271389 0xd415549f3862a 0xaa44ed815893eb) (w 0x27e60c1853693ef 0x23ea4fdc63512d9 0x84a4fec1b9037e 0xc7a137c27904de)) (q (w 0xc2c3b742798602 0x233626188cc93ff 0x261a05ec0bd0269 0x5ec0ed4987837a) (w 0xa3c15f4a0182fa 0x281606a84589407 0x180a503c601057d 0x6f42ac4a098a52))))) (q (q (q (q (w 0xc2c267866e9417 0x283e2fd82bc941b 0x1c6a508c1bb0581 0x284e4248011002a) (w 0x1e4250ac3170649 0x285e0bd81810a6a 0x28663a783830eb1 0x286e2d285ab0cc1)) (q (w 0xb4418682050da9 0xf9c01983648dab 0x287e27e847c943b 0x288611f82410cd5) (w 0x283e11f823d141e 0x1b2e13486890d95 0x14d2511c0270a71 0x8fc15e4a258b52))) (q (q (w 0x5f40bd81dc944f 0x28ae02385589453 0x28aa516c51d0a69 0x9c29b4a2b808a) (w 0x28c618082bc945f 0x288a519c5cf0be5 0xf7c29c4a23831e 0x2ec2224a3587ba)) (q (w 0x19a2222c4550916 0x14ca245c5ab0b4e 0x173c33c453387be 0x28e61c18560946f) (w 0x14e251dc5cf0b16 0xfcc3344a3d8b72 0x289251fc4cb0a22 0x14ac3014a258b4a)))) (q (q (q (w 0xe7a520c65b0a57 0x197c29c4a43882e 0x291e28e8602948b 0x1c2a524c02503b9) (w 0x292e0088017002a 0x19b2526c447111d 0x19543354a4f8602 0x294e28d853694a3)) (q (w 0xc9252ac017066d 0x295e18b89d904f6 0x296637487130b75 0x158a52dc71f0b95) (w 0x1c8252ec58b0b9e 0x208400b8011002a 0x298642b89d894bf 0x9ec13888571379))) (q (q (w 0x298e1a3839c937b 0xc92532c1bd03b9 0xfdc2ac4a678506 0x6f428e8573130e) (w 0x162c2e7895c94d3 0x29b62e789bd14d7 0x29be2c583830765 0xe72078c0f108bd)) (q (w 0x185c2b14a71867a 0x29ce2c485cf0ce6 0x157c33986170ac1 0x29ce2c48a730b9e) (w 0x29d626584c30dd1 0x284e42480171425 0x29de40b84ff0edd 0x29e613d82710425)))))))) (q (q (q (q (q (q (q (w 0x16bc2d986731091 0x186e30d82ae94f7 0x295253ec2830e79 0x54252ac37d070a) (w 0xd9c1d84a7f8276 0x96c0e54a819182 0xeca12dc5670ac2 0x148a037c06f086a)) (q (w 0xbc1d545238b62 0xd9c1d54a838766 0x27d64fa82ac950b 0xce2543c04b0759) (w 0x19343344a89889e 0x2a3604781589517 0x9ce139809d0161 0x1732547c6310c7d))) (q (q (w 0x14ca48cc1c11232 0x7340fb4a918682 0x2a560e182c09527 0x2a5e1f983ef0aa9) (w 0x1582266c4cd0a21 0x28ea54cc5cf0b16 0x157c2b14a3b8c72 0x102c1c6455f8ac2)) (q (w 0xe2a2aec55d1537 0x2a7602c840908f2 0x45c08d89810e11 0x2a862c887aa953f) (w 0x5b40b5825d0149 0x104402880a69547 0x29e313846080a3 0x4c4097800f0209)))) (q (q (q (w 0x2a9e164879c954b 0x4bc07580730e11 0x3e40984aa98256 0x2aa4556c07b1557) (w 0x2ac625c8746955f 0x2ace3ce88a901ea 0x25de42b82f712ed 0x1e9c4bb89830f69)) (q (w 0x4c403987090232 0x1e745568aaf1566 0x226c3d987b10592 0x26b43ce4ab38eca) (w 0x226c3d987b10592 0x46c38449ad9566 0x2ab45578ab3822e 0x1ecc4d682c90f3a))) (q (q (w 0x22a409549ad9136 0x1e7446d8ab0955f 0x260c3d34ab58592 0x18dc2e789bc956f) (w 0x2aee16487b29573 0x26f42f18abd8c8e 0xc4419189230f3a 0x2afe3d8827114f2)) (q (w 0x1e7455f86311575 0x29e418883231246 0x19ca55fc7b104e2 0x34275847b0aba) (w 0x182c0618105154a 0x25b4098812f0c0e 0x1ecc32388cf0c62 0x248c179879d0592))))) (q (q (q (q (w 0x22e41938329062a 0x2a964d687b1157e 0x2b063d882f31561 0x3cc384811f156d) (w 0x2b0418989cb0eca 0xca41938aa50f6a 0x2ade098812f0186 0x3dc08d89cb0635)) (q (w 0x2b0616b80fd135e 0x2adc25c82f90e8d 0x4c40978ac10f4a 0x2a9655283270652) (w 0x191c55bc5e90a31 0x2b0455a87b29583 0x2b043d94ab5954a 0x4c455a88a90592))) (q (q (w 0x3d45534aa5954a 0x2ad609584b90e8e 0x10ec550834308b1 0x2ad43d986470f46) (w 0x2a864d6812b01aa 0x41c55ac9c710a5 0x13c1c64aa19542 0x224608e88909583)) (q (w 0x16420182c50719 0x18d423d851708fe 0x1d1a561c8b30c16 0xc8c19384b91336) (w 0x271c42783010f62 0x5400880849337 0x17d2562c437085a 0x248c5534ac78b7a)))) (q (q (q (w 0x1ec41938329062a 0x2b0c3d98aa7957e 0x1ed455087a709d6 0x24c24cdc9ad1336) (w 0x45c3108709005e 0x12c4c18765153e 0xb243ce8aaf0c5e 0x1ed44cd87a5154a)) (q (w 0x2a7e3d987a7154e 0x12c08c802f0e11 0xb243ce8aaf1352 0x1e9455287b3153e) (w 0x16441b24a9f9336 0x25b44ea851907c2 0x25b4313861308b6 0x266c3d28a9f0c8e))) (q (q (w 0xacc2ac499b935a 0xdbc23784750bfa 0x18cc3d6859b0f46 0x27ec32187a7126e) (w 0x1ea416487b3119e 0x2aea159c56d1336 0xace55e82b30c4e 0x4c24d6c04d0259)) (q (w 0x2740b44a9f80ee 0x2a864328764813b 0xce2552c4ab0f49 0xacc5524aa780e6) (w 0x6ba159c99b0f52 0x32c42e88550c5a 0x267c15487090526 0x236c17c812b0096)))))) (q (q (q (q (q (w 0x2abe159879d01ea 0x2aee23f84090719 0x1b455ec11b025d 0x269442b8322957f) (w 0x2b2608f812e9587 0x1eb2565c4c910a5 0x4aa566c7a30aea 0x13c0974acf81d6)) (q (w 0x12b43d24ad188fa 0x266c3d48aaf0e8e 0xe429d81ae9337 0x2abe027812c8a77) (w 0x1c22569c11f0259 0x4ac4c081310096 0x18bc07e86210896 0x4ac025813095ab))) (q (q (w 0x266c56a888095af 0x2202159c2b30f3a 0x474095499b8c26 0x187e30f854295ab) (w 0x2b6633f86d90699 0x2b6e1578925035d 0xab256ec6550cd9 0x25f44264adf8c5e)) (q (w 0x16fc0d4853e92fb 0x2b8e290853e95c3 0x1202572c5910c81 0x10542f84ae7888e) (w 0xffe1ff840095d3 0xbca200c44708b5 0xc5c191867904aa 0x249429d4aeb9222)))) (q (q (q (w 0x24961a185368a77 0x145a576c26f063d 0x5fc15e4aef8862 0xb6c4614af182fa) (w 0x180a579c3290646 0x125c2894af58c9a 0x19cc2cd855c95ef 0x1fca2aec6350c8e)) (q (w 0x2bdc3ed855d10ca 0x11fc23d811d0ed2 0x18d424b84990936 0x2bde28987da8abb) (w 0x1e7a57cc0c50655 0x16242ce87e31416 0x2bee199832f0ada 0x12ac3e94afd8c82))) (q (q (w 0x2bdc57e862715ff 0x24043ed4afd892e 0x2bf431887f30a26 0xcc4197855d0fae) (w 0x175c33c455d892e 0x19e4130816e95fb 0x3ec57c4b01862a 0x2bfe3178afe95f3)) (q (w 0x173c3f1856f0aa9 0x19343f986730b8a 0xccc198832f0c06 0x1f4c3158b038fbe) (w 0x2bfc3db82870956 0x2be422f4aff8c0a 0x125c57f84ab0fa6 0x4aa24cc49b0932))))) (q (q (q (q (w 0x126457b449b8196 0x126624b855d0fde 0x1576080835908b9 0x2bde23f860508bd) (w 0x21ee198832f10f5 0x18dc2ec837f0ac1 0x2c162be853695ff 0x2702583c1a30551)) (q (w 0x111c43b49c18c6e 0xe742c0879e90ef 0xcb4197805f00f2 0x78e0f185629613) (w 0xcaa585c4ef0cf1 0x2c3621380170022 0x2c3e3eb887b0ed1 0x2c4616c82f90289))) (q (q (w 0x6843ef8b050f3d 0x2c4415481830356 0x2be4199832d0656 0x1f3a24dcaf90936) (w 0xcbc4a94b099612 0x254e57c812b0662 0xe72588c41d0741 0x2c4e196832f0b02)) (q (w 0x2c1258ac63b0901 0x2c16199832d031a 0x18ec1c1852104b5 0x2c6611881ac962f) (w 0xe7258dc1070255 0x18ac3ef857b11ce 0x254c3eb844708be 0x254e57c832d065e)))) (q (q (q (w 0x1e7c58ec0830259 0x1f7c1958b050196 0x254c3e7835706b2 0x2be422e849b0f6e) (w 0xcac03d81308937 0x4c4065832b1612 0x18ec44749538256 0xccc1978a0a911f)) (q (w 0x1f4c5028952960b 0x126419683310936 0x254e2168b0c8937 0x1182502caf30551) (w 0x140433c4af386ae 0x2a0c54245018baa 0x11fc2048480950b 0xcc419784728813))) (q (q (w 0x2a3e2cd8a8e9613 0x2c3606580c50255 0x1cba58fc0790261 0x1ec03b87cf1622) (w 0x23a42b6813100be 0x184c0688339065a 0x189c3ed8af908be 0x2c12068c49b0fde)) (q (w 0x12ac3ed48e98af2 0x34606887d315f3 0x2b92582c6290559 0x1fa44a94ae58c4a) (w 0x13cc2758b0e92a7 0xa1c3014b0f8a26 0xb6458287b71623 0xcac0a380f305ba))))))) (q (q (q (q (q (q (w 0x19341998331161a 0xb64586814085b3 0x3144cc832a8283 0x144c0a081630256) (w 0xc9a062cb0f0fe6 0x58e13181418602 0x126c3f784990189 0x16423f40c581a2)) (q (w 0x47c56840d188f6 0x1cc562851885b3 0x1fa4274812f00e2 0x1f4c57c8497023e) (w 0x164429142d985b2 0x117c07b814505be 0x34424084970712 0x47c16c8627088e))) (q (q (w 0xb6631a80c50026 0x4bc305804f0901 0x31431a811f0c8a 0x48424242d985b2) (w 0xb7631a863e8243 0x29ca16fc0570901 0x220c3e944998c66 0x2bec31f832f0c4e)) (q (w 0xb643eb8499097e 0x25a43ed44998c66 0x18fc31387d31256 0xcbc24c87f30b12) (w 0x126631982d90fae 0x5224dc5910c8d 0x146424b8405085a 0x3143ed87e90a26)))) (q (q (q (w 0x18fe1ab853c8a47 0x314495c0731579 0xcc4264847692d3 0x25a43b48111065e) (w 0x11de29182d90fae 0x107439782811235 0x1f7a140c071082a 0x15b42b886410c4a)) (q (w 0x1fcc3188281072e 0xcbc43d89010ed2 0x23a43cf832d0662 0x1f5c06284770f9e) (w 0x148c24c87e305b2 0xb6606a845c8503 0x1c40fd4477853a 0x148e3158af28933))) (q (q (w 0x2c4248dc073025d 0xc7a4b4c3330662 0xbac14e4a73861e 0x2bce13f849895a3) (w 0x34257cc0fd024d 0x1f5a307c60f0c32 0x2bee083811f1612 0x17c0388b130f3d)) (q (w 0xa1c1648ad0961b 0x2bee57d812e961f 0x2c3c3a54b0d961a 0x1f3c0398afa9627) (w 0x31414087ef161a 0xa0600a8952818b 0x1f5c3f989830ed1 0xa0427184e509ce))))) (q (q (q (q (w 0x1464289842d084e 0xd5c22e42818fd2 0x113c069495381fa 0x2bee08c80eb0526) (w 0x9b40fa8257064d 0x2c8612885f0961b 0xe72291c44b0a45 0x2bd2591c32d065e)) (q (w 0x191a57ac3330662 0x18a43214b258b3a 0x1f3c474879e964f 0x1f8c323889b0b3a) (w 0x113c44748e9858a 0x2cae07a812a9653 0x2d2596c0830fb1 0x10942f94b2f811e))) (q (q (w 0x16860e785a09663 0xeb2599c30b11bd 0x47c23e8073080a 0x47c08c832a966b) (w 0x34c1c2832a966f 0x2ce60628b370902 0x265c2aa81931231 0x2bd430185370ca2)) (q (w 0xcc41dc832f0ade 0xccc19687e70f0a 0xee614388e90fde 0x192c14384bf1605) (w 0xee43f186370a4a 0x1fbc4b4864d0fe6 0xc5c0b647e791d2 0x2c0e07a81549233)))) (q (q (q (w 0x2c0c3a5c4b30e95 0x2cee14087db018a 0x1f6c59d82f90e95 0x1884440474b8502) (w 0x183459c4b3b855e 0x111c22e845f06b2 0x35407b8b129673 0x1d2c3db84ab0fa6)) (q (w 0x23a43f782810fb6 0x1f5c3f3846e9627 0xee43f186371672 0xcc419783570fbe) (w 0x11741438af50fe6 0x1edc25587d31626 0x1f9e14087db0e96 0x2cdc01982830169))) (q (q (w 0x4a40838b090fae 0x17c20a841d0e5e 0x1f9c3e78b23072e 0x1f4c196832f08ba) (w 0x2c4c14087db0956 0x41c25f89188e5f 0x21ec584846f0ed2 0x241418086748ed3)) (q (w 0x18dc2e78563036a 0x192c32685210fe6 0x15ec4b487e30fbe 0x1d2c3db82c90aea) (w 0x1cbc2b688e90fde 0x2cdc463832a8e5f 0x1f3c59c80fb01da 0x12ac3e984470e5e)))))) (q (q (q (q (q (w 0x1f7a3f3c2810fb6 0x116c3f183570772 0x111c3f386050c76 0x1d2c3db84ab0fa6) (w 0x1cbc3e782810fb6 0x19343b487f28503 0x1edc14087d712d2 0x314198832f0e96)) (q (w 0xa0608382c0818b 0x10021dcc0fd1175 0x6d40ef440186ae 0x1d2e226847e8e5f) (w 0x18742a18b190a79 0x3b429147698c16 0x1f9e04188e28a47 0xaba3f7c083025d))) (q (q (w 0x141a43dc0fd0c5e 0x3ac15748c7878e 0x4b2474c62d0346 0x13ac3394919965a) (w 0x2bd611781ac92d3 0xb02584c5750aa9 0x5c3874b1390e2 0x2c6640980150022)) (q (w 0x2c8e07580f90e1d 0x11f423f83891511 0x3cc3874a898c76 0xa441554b2d81d2) (w 0x9ac44f4b378346 0x71c13681fa913f 0x2ce621d847284db 0xf0259ec6370ac1)))) (q (q (q (w 0x293259fc3df0912 0x18dc2b44a4d8c76 0xc244584b418b9e 0xe40d64b43860a) (w 0x36c07183e8968b 0x251e0618946968f 0x5216dc2db0289 0xafa211c4230852)) (q (w 0xb5c1094b4990e2 0x941f48b3e9697 0x2d3614d829d0cc2 0x10023e8c7d10539) (w 0x46c09444018c56 0xb6e16d816a969f 0x184c30280ed08c1 0x2d4e0b9851096a3))) (q (q (w 0x115c3fa4b55883a 0x44c508819696af 0x1b1c361868b0d66 0xb0402484728d67) (w 0xfbc1bd4b598226 0x1e44ad86fc87df 0x1c5c2e5495b80e2 0x2d761b4847496b7)) (q (w 0x6040be836f0ab1 0x2d86498878a96bf 0x2d8e0c0817b1249 0x2d9607580f90df9) (w 0x1c625b3c4bf0cf1 0x224c2384b698dc6 0x2dae2908a3a9127 0x1e243c98b170f21))))) (q (q (q (q (w 0x1e042c085770afa 0x58c5004b178ada 0xdbc441416395e2 0xab40cd89029403) (w 0x28e2481c7970552 0x17145b34a398a42 0x2d9e1f2836295e3 0x180a5b6c6190909)) (q (w 0x2dbe0c0817f0876 0x1e342c48b5f0f25 0x166c3c4856d12e2 0x2dc617b885696bf) (w 0x2dce32684c70cd1 0x1bf25afcb5f0c8d 0x2d94098811900f2 0x2d9409546fd8712))) (q (q (w 0x28a237ec3890dfa 0x5fc0be82c1129a 0x2c5c5af87990596 0xe245b286fd0f02) (w 0x1e2a37ecb5f0f32 0x18bc1dc4a298956 0x1e6a514ca290773 0x1d8c25f84eb10a2)) (q (w 0x1e3a58bc89108f6 0x1bf431d8b171452 0x1e3e5b2895a8dfb 0x1d163c584b90e89) (w 0x182c310844710ba 0x2cdc10946fd8dfa 0x71c2df895b9246 0x14840d181f50a7e)))) (q (q (q (w 0x1e443c0827f0c5a 0x1e5c2b6857b0b02 0x256a514cb5f0f32 0x9fc2df81f5038e) (w 0x18b40d1853f0f2e 0x1d124adc5870a42 0x4ac3a2c0fd01ea 0x5fc0be82c1020e)) (q (w 0x1e5c4918902962f 0x2d7c3cc82cb0f02 0x240c2e985ec9207 0x2d8c2da878b0c5e) (w 0x163413f8a29142e 0xb2c3c0895b0f22 0x1d145af8799162e 0x240e2e789128e8b))) (q (q (w 0x1e6c4c18a730ec5 0x256c13689231206 0x1bf43c6879704fe 0x1e242c7808311ae) (w 0x2c5c16587810e8a 0x2cda37ecb5f0f32 0x1e3a3a2c62d05e2 0x16540fe862d00e2)) (q (w 0x1e5c0d18745113e 0x15dc16581628ec7 0x1bf43c987630f02 0x248a0b1cb5f0f32) (w 0x179656189a50bca 0x1b14327843d0c05 0x1e2c1a183790dc2 0x1c0bf84671352))))))))) (q (q (q (q (q (q (q (q (w 0x285c2db87950f0a 0xfdc0bd8537067a 0x15bc0c085590aae 0x1bf43c981630f22) (w 0x1e0be8b5f0f32 0x193432788f70b99 0x16dc3ca87850402 0x15642ab83f7142e)) (q (w 0x58c3c8856f0302 0x2d7c3cc86fd0f26 0x10e45b0420182fa 0x1e34100860316de) (w 0x15bc29b833d000e 0x1bf43c981630f22 0x5ec0bf8b5f0f32 0x16340fd40078302))) (q (q (w 0xa04095416384fe 0x8062ea8b308303 0xa7c06a817d0301 0x1c3c1817f02f6) (w 0x1e4a0bfc2c902f7 0x16243c48791129e 0x191c0be859b0b22 0x60606a895682fb)) (q (w 0xc8a1bcc05f11d9 0x101428c443d85c2 0x1bf632986028dc3 0x1e0c0be817f0f31) (w 0x15fc5b1417d800e 0x16442cd87910f12 0x5fe59287810c8e 0x1e340bf89fb0f15)))) (q (q (q (w 0x464594417d82fa 0x166e01c836282ff 0x1e0a3b1c4370a2d 0x5f43cc80070592) (w 0x11743158a1c800f 0x5ea0bec45f02b2 0xb841944007800e 0x1be619986f882f7)) (q (w 0xf5237bc3330ded 0xccc28f43d58666 0x1460b280508667 0x2c8a0b2c6271175) (w 0x15bc4cb451f81fa 0x157e319855e8f03 0x9b23c1c6310ced 0xbe4581426d8b1a))) (q (q (w 0x1e262d28b3e8f0b 0x27ba078c62f01e1 0x18dc536478b81fa 0x1e3e2138ac48f1b) (w 0x15a23c8c5730fe1 0x23a22b2c5650c22 0x15cc4c345698526 0x3c622580f08f27)) (q (w 0x1e3a3c6c3c90f19 0xdc540478f8862 0x15f441947958762 0x63444547978aee) (w 0x127c25483c08f33 0x12a628e8906893f 0x23ea3cdc9a31599 0x8fc16880b91456))))) (q (q (q (q (w 0xb040ed829f0536 0x1c0de8287120a 0x76c10c829a9177 0x22ee0de82871176) (w 0xa1c45d801d053d 0x6f42b981dd018a 0x169c45dc18d0a3a 0xf5430148d78f26)) (q (w 0x43415b83e911d3 0x11c4427837106de 0x23de00380c508de 0x2b6247dc195053d) (w 0x6f41604903800e 0x24c429d887a920f 0x3f432186130c2a 0xb4416982bc8a77))) (q (q (w 0x8fc490855685a7 0x1c419c49218482 0x1f66310802d0fb2 0x14744adc36f0aa9) (w 0x265e41b8a4a930f 0x26a608f81190e35 0x27be362870309c1 0x285e086828f0581)) (q (w 0x1c33f869701c9 0x66610b8198943b 0x2a7a10bc2670841 0x464567442181f2) (w 0x292e07e8b1e9453 0x7ca536c33508c5 0x13244124a9f84fe 0x131c3bf4ac3899e)))) (q (q (q (w 0x29b2561cac30ee2 0x1f6607e862f0fb2 0xc7a536c4b30e4d 0x45c3924a4f949e) (w 0x188422f4ac58236 0x2b3607e862f055a 0x3f4567c1ef0261 0x7ec24c87d895b3)) (q (w 0x4c224cc1a31496 0x3c424c47d983d6 0x4c224cc0fd0fb2 0x3f456c849903ca) (w 0x79607e862f1676 0x126639481750e85 0x12640b881730e4d 0x15ac2d7896e8933))) (q (q (w 0x5c39847278c6e 0x1ca639e80150022 0x2872370c6e10a25 0x12123ecc10d0226) (w 0x1bc24b7c63909d6 0x8cc5a5448f891e 0x5ac0a9815504ba 0x11408a423382da)) (q (w 0x11f2378c2bf057a 0xb0a525c04b009e 0x19a256cc30b0222 0xdea581c65309a2) (w 0x135c4584b178dce 0x1442591c00709a2 0x1c4bd4b2987b6 0x1f5600387d492f7)))))) (q (q (q (q (q (w 0x19fa4fec00713f9 0x1c005467f800e 0x1a0e00386828017 0x1a121f4c00707d1) (w 0x1c3454685800e 0x1b1e00386c68d17 0x1b0a364c0070d91 0x1c34446c3800e)) (q (w 0x1afe00386be8d13 0x2782102c0070409 0x1c45849e1800e 0x1b2e00386ca9163) (w 0x2d0a36ac0070da9 0x1c3e84b31800e 0x2cde0038b4c8fa3 0x1aca59dc007168d))) (q (q (w 0x105c4584007800e 0x1a2c35d81c48d67 0x28e62c28a38967f 0x1c625a1c68b0d8d) (w 0xdc42e587198d0a 0x2d1e426890107ee 0x2d2e40d818d0f4d 0x2d3611882250bdd)) (q (w 0x1c92348c67f0d21 0x20b400b8011002a 0x2d861f483c096bf 0x24125b1c2f30651) (w 0xa7a5b2c1c10612 0x24742b24b6f831a 0x47c525812896eb 0x1b0437f84bc96ef)))) (q (q (q (w 0x2a241c6847c8dff 0x764123890496f3 0x12d42518b311162 0x14e25bdc2e905ca) (w 0xd0c2bd84590532 0x135c1b5846e96fb 0x2e060c9829a96ff 0x18ec0e483890acd)) (q (w 0x131426086ec9707 0x2e1e12085ca970b 0x44509863914f5 0x2e2e19f8b609713) (w 0x2e361ac80fb08b9 0x98c0f0806914f9 0x2e3e0c682cd0af6 0x2e3c5c8c27f0f61))) (q (q (w 0x2e425c7c2c5108a 0x22944014b938afa 0x10c42f54b8f971e 0x16145cac5ad0b5e) (w 0x158a5cbcb8f106e 0x1cbe2d885af0e5e 0x181429e859b0a7d 0xb342c080690e5e)) (q (w 0x1ca42c1827f0f62 0xf4c1e783c904c6 0x211422985b10b5a 0x20dc5cb8803058a) (w 0x6d42b5459b971e 0x166e141859a8e5f 0x2e425c7c1b50ac5 0x12ac5af4b978b02))))) (q (q (q (q (w 0xf3c1e4859b1733 0x161431f459b87a6 0x18fe2d885ad0c56 0x29f25cdc4c7109d) (w 0x12fc4274a7d883a 0x2e7e175875c973b 0x22fa5d0c04f0715 0x4ac06a80f7173e)) (q (w 0xb2414382bf020e 0x204c16288450602 0x160c2b1459b8b36 0x2e8e0c681e0973f) (w 0x16c42d781ed03c5 0x158c02d856083c7 0x2b325d2c5b10b5e 0x2e9e2cd87c9063a))) (q (q (w 0x19825d4c059025d 0x62425c853105de 0x354368899708b2 0xaac15486850c5a) (w 0xa341478183003e 0x76c0ef85fb0c02 0x7a43d889ab057a 0xf3c1e48263036a)) (q (w 0x15b43e487e907a6 0x2eae25c875c8557 0x1640938bad81ea 0x2e94155856b009e) (w 0xc042d885af0076 0xe5a155c8130f92 0xd0c255882d04a6 0xf241e9862d132e)))) (q (q (q (w 0x94e1b48803079e 0xe0c41089431671 0xda42b68253074a 0x188c06486d684a7) (w 0x16c42d989f5055a 0x15ac0f481ca8193 0x16c410785af04a6 0x12e446d875c84a7)) (q (w 0x94c2b181cb03ce 0x204c2d8820f0b5e 0x3242cd87c9174e 0x1f2418e8ba70556) (w 0xdea064c2c50b36 0xab20f3c6ed0dc6 0xc740648605175a 0x2e9c409859b0f92))) (q (q (w 0x82c0f181ae8193 0x78c5d682a883c7 0x12d437686f70a4a 0x168c21d84d10c06) (w 0xfec00685490fd2 0x78e427864d0cd6 0x297c090c3890241 0x213c18d84bf03c6)) (q (w 0xf24108820f0cc6 0x78e18083d3079e 0x7243d889ab0579 0x16bc1c4856b036a) (w 0x22dc41042538b62 0xc5c25f877b04a6 0xc040f1884914f6 0xa145d38813058a))))))) (q (q (q (q (q (q (w 0xc742cd87c90c42 0x2aaa0f1c0c90c2a 0x1b5c18e8253933e 0x1f24064829303c6) (w 0xb2c0ed40c98b36 0xaae0de894e83c7 0x166e07e8bad1025 0x6ba4fac1bd0579)) (q (w 0x166c154813103d6 0x29ee18e82530416 0x4ac15680cd0dad 0x29ec316859b15ae) (w 0x6ba066c31d04a6 0x6f40ef41af8b22 0x27d614389f484a7 0x119253dc301059a))) (q (q (w 0x29ec5c844658592 0x3343e480c9107e 0x4bc061813094f7 0x2e9e16389f49557) (w 0x55a5d6c1f10f62 0xf24105827d012e 0xb1c15f431d863a 0x41418e8baf8f62)) (q (w 0xc6c0a3863112da 0x2aac08386d70236 0xa1c5d6812f0262 0xc041e98211041e) (w 0x3343e480c9107e 0x32653d88450c8e 0x41c143827f175d 0x1f2418080c91332)))) (q (q (q (w 0x15dc5c840c9819a 0xd5c315853c819b 0x25ea0a3c5b10b5a 0xc76335884f09aa) (w 0xa0c394839b1005 0xcf41e483d3079e 0x17ac20a85b10a7a 0x1d7253dc5af0b5a)) (q (w 0xf241e78b5f095a 0x236c5c8c81307a6 0x29ec5ca81470752 0x14f429f85eb168a) (w 0x16c42d685af0416 0x60c4bc41478f62 0x16c42d681e10742 0x2d7c034841d1356))) (q (q (w 0x17ae1e983cf0792 0x26446dc06904a5 0x51c2c988030bd6 0xa0c39487b104c6) (w 0x3341e483d3079e 0x2e620a3c49b108a 0xf3c1e48593172a 0x236c40145eb87a6)) (q (w 0x1f2440982cd0bd6 0x3340a3862d0c56 0xa0c394849b108a 0xf4c1e783c904c6) (w 0x47c36b40cd8f62 0x20da0a3caab025e 0x18c433a40cd819a 0x1f242cd82ae8bd7))))) (q (q (q (q (w 0x98c0f18183031a 0x236e07686d683c7 0x181430a81bd03c5 0x21143d885730cea) (w 0x16cc2d780c90bd6 0xc2c16145eb819a 0x1dec4d581bd12f3 0x94a53dc107023a)) (q (w 0x1ec402f82538596 0x15cc53d8263025e 0x17ac424863d019a 0xf3c1e98a5f0f62) (w 0x6f40ed4a7b8792 0x15cc1318b95831a 0x297a5d6c7b1019a 0xf241e783d312e2))) (q (q (w 0x2ebc5d687c8975f 0x1ec25d6ca7b108a 0x2c9c3e44baf858e 0x211431a8bad175e) (w 0xf3c1e48a5f14f6 0x2adc5c84a7b87a6 0x1854323853b10ba 0x1b5a55bc6290c86)) (q (w 0x4bc5558aad0236 0x2b64129877b00be 0x253c40181bd0ae6 0x17ac42480cd04c6) (w 0x2adc4d5884514f6 0x4c22f5c7b1037a 0xb1c0ed494f81f6 0x17ac3e4818d037a)))) (q (q (q (w 0x1ec4066857304c6 0x18dc33a40cd84fe 0x29ee1f48b168bd7 0x296a53eca7d1005) (w 0x3540984a5b8d92 0x334162883e9557 0x265c0348ba2956f 0x15b42c585831006)) (q (w 0x2c5e1e983cf0792 0x158c41b86050a7d 0x7840da8183031a 0x16c42d685af03be) (w 0x14fc5a2853c9723 0x2d162d885ad0416 0x1ec40e98aab1115 0x16c42af884504fe))) (q (q (w 0x17c066883f0b5e 0x18145a2899703c6 0x2e4414b856310d2 0x16c42af8845059a) (w 0x16bc1e483cf07a6 0x33441f827f0f62 0x2e940e541e384c6 0x20dc29f860510d3)) (q (w 0x6d40ed8183031a 0x16b4107826303c6 0x211413f87b1059a 0x16c4066883f0abe) (w 0x21a42b141e38b5e 0x2e4c41b8b450c0a 0xa5c107827f03c6 0x33441f855f108a)))))) (q (q (q (q (q (w 0x204a0f1c5af0b62 0x110c301486981b6 0xa0c58b87289557 0xf4c1e783c904c6) (w 0x22fa394c0cd107e 0x3cc0934b1781aa 0x21141668728968b 0x3342c4883e8e53)) (q (w 0x78e0f187b10e52 0x78a394c10d08e1 0x17ac42441e384fe 0x2e462d785b31306) (w 0x2e4e07580f90dad 0x2e8e02c805502dd 0x3ac5d2c1170255 0x2ebe04c82b2975b))) (q (q (w 0x2eb65568bad066d 0x4744cc8a29066d 0x2ec45d6838a9763 0x3b40954bad879e) (w 0x2eb40f187c89763 0x3245c88820975b 0x2eb43bd80cd107e 0x266454e85129723)) (q (w 0x2e441c18a29066e 0x78c3e480cd107e 0x4640758126953b 0x18b42a281ab066e) (w 0x17c19e8343106e 0x20b453e839f072e 0xda42d885ad153a 0x21145cb81e30f92)))) (q (q (q (w 0x2e441c18803156e 0x204a53ec0cd107e 0x78c3e48a7d0772 0x2e8c3bd4a7d9722) (w 0x324441887d097e 0x29f41c4882106d2 0x1f22064c0cd107e 0x16402781e315f2)) (q (w 0x166064881314fa 0x7a40e580571359 0x83c2d7856b0ac2 0x164066883f0b62) (w 0x266c0f187c901fa 0x2eaa064c1e30f92 0x21f6302861510ba 0x1d7406484b91025))) (q (q (w 0x49c0f187c901ea 0x7a40e58057009a 0x1f2443e856b0ac2 0x16c410785af03c6) (w 0x204c02c80cd107e 0x15c4bf40598192 0x464076812c8193 0x78e49482bc819b)) (q (w 0x19f20f4c0fb11b5 0x88c29a487d89fe 0x18e44b44223843a 0x2e5246dc5af0b66) (w 0xdbc4be49298ae6 0x1ae348806a92d3 0x1a461bb81131339 0x4a24bec11d08f9))))) (q (q (q (q (w 0xb7a4bfc4811582 0x1b2438f42df80b6 0x267632686609337 0x16b42d780590bd9) (w 0x29f6250897a935b 0x108436b806d028d 0xbe43ae41479452 0xd0c25487b0953b)) (q (w 0x26b42b689910b3a 0x1f2440982c5107e 0x2ade32186290c4e 0x1ec257cc1bd12d1) (w 0x26442ce836f1416 0x208428e89ad0ada 0x2adc3198635107e 0x26442c888369323))) (q (q (w 0x29d43364991935a 0xb9418f86c70602 0x12cc3ae4ab785c2 0x2e5607b812a9723) (w 0x2e5e08e89991511 0xe325d1c18d0535 0xbe45c84bab80aa 0x2eb6144829a9723)) (q (w 0x2ece26585c70cd1 0x7725dac9fd0ab1 0xddc3c045538aa6 0x6ec34241bf837e) (w 0x2ede16083778d86 0x2ee632882e50cc1 0x1ada5ddc3710d09 0x5ba5dec1c50d7e)))) (q (q (q (w 0x7c342405380a6 0x285c0ed81df0226 0x172c5c382470586 0x168c37686c50e2e) (w 0x1641934bbf8fd2 0x50602c81409783 0x22c25e1c59b0255 0x200c3308a910b72)) (q (w 0x17c4194843105c2 0xa341238985106e 0xb0c36b82850bfe 0x41c08b811b057e) (w 0xfec268859b1786 0x1dec0a0884f0cd6 0x16b42d185af1306 0x2f1632680590fd2))) (q (q (w 0x12fc27688510ef5 0x266452586d6978f 0xc6c1934bc9825e 0x28a45e38bc9023a) (w 0x8441078bc51042 0x11725e2c66300b2 0xc144fa4bc9805e 0x2d6434585470df2)) (q (w 0x168c21d80db0c06 0x63401282870fd2 0x1bb44fa86f69797 0x23dc5bf84891662) (w 0xd5c21c88030c06 0x204c315845d08be 0x168c0c688371796 0x354143864d0fd2)))))))) (q (q (q (q (q (q (q (w 0x1e436b4bcb804a 0x2f3656b8131022e 0xf7c5e587b10256 0x198414d80d5043e) (w 0x1dec143864d117e 0x1f244c888451306 0x1b45a74bcb978a 0x4dc019885b0dae)) (q (w 0x3dc22e815502b2 0x91c5914bcf8416 0xc0442789050cd6 0x2f3c40984b5063e) (w 0xba417282eb0eba 0x260c3bd8bcb05c2 0x193402c87e90b46 0x1dea5e2cbc50f92))) (q (q (w 0x41c08e82bf0616 0x20845e385129797 0x2e4a5e2c82d178a 0x2f1e095812f00e2) (w 0x2f0a5e7cb1f0dad 0x166c4c1877b179a 0x47c5c98bce8b37 0x20845e3cbc71452)) (q (w 0x1f222cdcbaf0b36 0x21145e2859b0592 0x144a2cdc82d1322 0xa8c22886230ce2) (w 0x16cc07580fd054e 0x204a151c5b107a6 0x4ac0078ab50f16 0x1dec08882a315ae)))) (q (q (q (w 0x16445c83270652 0x119c2cd8849105a 0xc5c439877a8547 0x264442282c90602) (w 0xa8c3e48327054f 0xa8e2cd884900b2 0x212415188db1041 0x26b2151c82d0b36)) (q (w 0xa8e15184518ada 0x1644278b9104f1 0x2124263859b8546 0x17dc2ab46718546) (w 0x1c31f8868905b 0x940c68185106e 0x1fa42d188bf0536 0x18fe1438991108a))) (q (q (w 0x20fc00381bd142d 0x18fc012818d030a 0x1fa42d188bf0536 0x18fe1438991108a) (w 0x1c361810d13c1 0x940c681851006 0x168c45f829b0c7e 0x211415184c70fd2)) (q (w 0xc2418282871322 0x212402c83011216 0x20da31fc6710f92 0x2d1c2c1818b146a) (w 0x15942c58803177e 0x20fc086836907ee 0xafc0da81b71202 0x216433788cd13ea))))) (q (q (q (q (w 0x16bc143863f120a 0xa8c42484c70fd2 0x18fe3d886710f92 0x10d4180810700a5) (w 0x6d42f789050582 0x16bc04188e30b3e 0xa1c02c85ad079e 0x20fc2c685ec80a7)) (q (w 0x200c0a08859109a 0x1642d685af00a6 0xf4c1e785090a06 0xa8c42484c708ce) (w 0x14e31f86710f92 0x83c029831b1781 0x166c3e440538422 0x131c4c888450592))) (q (q (w 0x14e02982a31092 0x6d415d8b5d0e4d 0x20fc2d882110416 0x2c4c43882bf037a) (w 0x50615184c90222 0x26ac0a088b90ef5 0x5064c8805300b2 0x2b2a105c0591171)) (q (w 0x204c105877b0222 0x1f240a087b103ca 0x1a120a0c0530546 0x141433c420b8226) (w 0xf4c1e785af1172 0xa9c151850900b2 0x14e0a0805308ce 0x155a0a0c1c30d21)))) (q (q (q (w 0x4b2153c2430496 0x16cc43e412d81f6 0x2a7418f45038b5e 0x166e151805902ea) (w 0x16bc2cd8ae90a21 0x166e15180590b5a 0x51e2cd81470e79 0x1d722cdc0531042)) (q (w 0x29436b877b127e 0x1cc03d817302ea 0x83c47281290e7a 0x1afa2f6c2a3079e) (w 0x212435483050612 0x168c0ad850302ee 0x5745db45038602 0x140c3bd8303060e))) (q (q (w 0x1fa42d180e101b6 0x17c5384503850e 0x1204094854506d2 0x140c40984470c56) (w 0x17b440185b10b5a 0x14c410830101aa 0x1b2c1bc82528a07 0x212441f83050612)) (q (w 0x168c28186390c76 0x1f244c888450f62 0x204a1bcc0531042 0xcf422b85450c56) (w 0xde420e80690742 0x16c42d685ed1006 0x3543d883010546 0x16b42d785f086f3)))))) (q (q (q (q (q (w 0xde4288841500b2 0xde6180859b0546 0x19f441f84790ad5 0xb0442481bd0c72) (w 0x16cc08389a71796 0x1ec42d8820f0b5e 0x6141bc8836841f 0xa6c0c1818b031a)) (q (w 0x1f2414388bf041e 0xc044c888450b36 0x26ac3d880531042 0x51a107c9910f62) (w 0x51e02988210602 0x1b5c0da807903e5 0x41c08f81190582 0xa6c0c1894100b2))) (q (q (w 0x14c4108287117e 0x21140a387c9041e 0xda43c0420f9322 0x1f24164820e86f3) (w 0x51e4c88845028e 0x1b1a107c583106d 0x1a2c33088370b72 0x6dc0dd801b130a)) (q (w 0x1b5c142828d051e 0xafc43682c31726 0x2f0c083811f0232 0x14c41087e90b46) (w 0x1ec44c889ab028e 0x11e60298821178e 0x63431d820f0ac5 0x27d414d81b5107e)))) (q (q (q (w 0x16c42d78287120a 0x211416680531042 0x1f243d881471322 0x2d5439e420f88f2) (w 0x200c34e807f0de2 0x9458e868303e6 0x6d402280b90306 0x241415f829b01aa)) (q (w 0x1fa41648287117e 0x51c02982a300b2 0x264442284790f92 0x41c232420f841e) (w 0x11e43e48147041e 0xca20a3c991108a 0x1660a382e100b2 0xa8a0a3c279057d))) (q (q (w 0xe8c1c6420f8956 0xf3c5bb84610252 0x11f423f863b0c0a 0x12fc1078813088e) (w 0x11e602c80531042 0x7a40a2805502d5 0x1dec23c80f701da 0x11f443a8849099e)) (q (w 0x8441078813088e 0x14c41082a307a6 0x241202ac059097e 0x2e220a2c301036a) (w 0x47c08c86d7097e 0x133c1e983c9079e 0x47415180590ef6 0x14e029882100aa))))) (q (q (q (q (w 0x14a02ac0e30d09 0x60c445405388a2 0x5ae164892c80b3 0x7a600e818f03c1) (w 0x180a107c3490a65 0xfdc5454211891a 0xd2626b846f0547 0x2e1c10785f70cd5)) (q (w 0x1b121e4c71f0782 0xb5438b85ff041e 0x4d452886550b96 0x27bc1e486a50d92) (w 0x83e2dc8660826b 0x1e4c50b85a716c1 0x108c20943c9837a 0x145433c813b0866))) (q (q (w 0x14c27988bd02da 0xf4e1fa86c0879f 0xc32211c04903b9 0x28140a8430d8da6) (w 0x149417c82a913b6 0x88c107443380a6 0x77a107c4d11662 0x240a0ccc1dd0332)) (q (w 0x27621cac021072a 0xf02228ca5705f6 0x11e626884d7096a 0x1b8c05f8a4706f5) (w 0xfdc1e086ed07d2 0x140e0238a8b0c9a 0x1d82299c4310755 0xc5c1e7459b9656)))) (q (q (q (w 0x3d417c89f6879f 0x144c27987428b47 0x16b62d18761116e 0x16b62d685a30ea9) (w 0x144c27981110ecd 0x140c2d687c10f9a 0x214c06284b90946 0xd2c29283dd08de)) (q (w 0x140e21d84590686 0x180c05f83c914f5 0x16ac1de83bf0b52 0x3141a583430a06) (w 0x11bc023845907ba 0x23fa1dec8530876 0x6621dfc64d11ee 0x1ad424686030572))) (q (q (w 0xa40ee43c987aa 0xe541b781bd1206 0xd141b58b60891b 0xfa434583c88a07) (w 0xe5421d83450a06 0xf74023810d091a 0xa42a9837a8793 0x1bb41df86e3068a)) (q (w 0x11bc0238a8b07ee 0xc9a1dfc8530876 0x14c2cd832916e2 0x1d9c1e787ba8aa7) (w 0x154c3e087cd0e92 0x240c01481e104c6 0xefc45b810d0792 0x11c1ee8107018a))))))) (q (q (q (q (q (q (w 0x128c429843b08de 0xefc0868394877f 0x11641ee80c50972 0x214c21d846f008e) (w 0x12e43ad4395877a 0x18b4142885d077f 0x16a43e388350c06 0xef41ca83c98b56)) (q (w 0xe5616584ab0876 0x37c25284b716c1 0xf3e00e8a48877b 0x129600e802503c1) (w 0x12de2d585a90c05 0x214a2cdc58b1681 0x99436145ad9636 0x16c632983c08b5f))) (q (q (w 0x16ce337866d07ee 0xeae21885930755 0x784056c0ad00d5 0x31410c82210bdb) (w 0x17be1828adc8443 0x63414381850a8d 0x41c4a083948a8f 0x1954168866c872b)) (q (w 0x173c2908b3c85a3 0x54052463f8b06 0x5bc2138437085a 0x1be2052c0530a2a) (w 0xdac1b786538dd2 0x1b641ba83328cdf 0x180c337834d11fe 0x1bb2199c3dd0cba)))) (q (q (q (w 0x16ba338c4b50946 0x1ac0ee45af84ce 0x1a1436185af047a 0xb945d6406b818a) (w 0x19f605582688b5f 0x76a056c0ad03bd 0x1a0e06289fd00d6 0x115c3a6865f0f41)) (q (w 0x2b606280ac8da7 0xf7428186f90421 0x12dc4458459031a 0x8461b7843b050e) (w 0x240a36bc1b70d85 0x222a393c45907ba 0x1c9a39ec0e30316 0x1a2c21d87990422))) (q (q (w 0x12dc33842118e7a 0x1a141b5843b050e 0x1c9e08681130e7a 0x19f22f6c0c50bd9) (w 0x80c16985ed03ae 0x194436b80ac83af 0xedc1fc86030112 0x12dc53d83ef0df2)) (q (w 0x1a541f486e70d16 0x19c2101c0c50d0a 0x8fc36142d38d0a 0x180c0e88651120a) (w 0xb4c1ba86f90406 0x10ec14384b7030a 0x384062868b0d0a 0x1ac341820287df))))) (q (q (q (q (w 0xfbc14d82e505d2 0x10ec14384b702f2 0x38406286850d56 0x1cf410887270da6) (w 0x44c088810d018a 0x93436142038596 0x84614682b70572 0x10ec23782030729)) (q (w 0x140a101c4ab10a6 0x108a19fc33f06e2 0x2540ac43958082 0x11401e81dc87df) (w 0x2bd21cac39508e6 0x17c0ef40318062 0x61417382a087f3 0x30608680c08847))) (q (q (w 0xafc0de866511d1 0x25ec2ad45038582 0x1c0c08581b909c2 0x1b1445883e90dee) (w 0xe7a085c3c10dda 0xf541a6855b03a6 0x173c5cf45ed8dbe 0x17b233ec6370a42)) (q (w 0x4341f883fb07d2 0xccc30184730216 0x12d40c282e50cba 0x222c244829d0956) (w 0x2d6425b873d08b2 0x42e166843b050e 0x2b22f6c1bd0ab5 0x1c0db8905047e)))) (q (q (q (w 0x1a4c14381850112 0xa6a341c0c50cfe 0x180c32886830cba 0xe5c0bc85ed07aa) (w 0xfc41fe83fb09b2 0x115c25a867107ea 0x2cec25b84b90956 0x36c33f86a70d0a)) (q (w 0x10ec1438b590216 0x80c166873d018a 0x1a3c11f89048217 0xba434586c7036e) (w 0x222c14d80db05ca 0x12dc5ac810b031a 0x10ec16682870e7a 0x87c0f0410b818a))) (q (q (w 0xd3436e86b48d07 0xf4022839f0332 0x41fa83f108e6 0x6640228472869b) (w 0x23fc35a837100c6 0xd36000834d0dd2 0x180a06cc0d90779 0x144c3e043bd8cca)) (q (w 0x1ad62c1853c8d27 0xef4369c10d1405 0xae423943bd851e 0xd1401081dd06f6) (w 0xef430183e90052 0x1b5e26b843b0df2 0xfa4014802103b9 0x19f43e246df942e)))))) (q (q (q (q (q (w 0xc8a373c7c30f9a 0x19e237cc05312ee 0x15642e285ff1462 0x1ad22acc1bd0bda) (w 0x14c42b46b58a42 0x84e02982128e07 0x2442187c053061d 0x14c489472780a6)) (q (w 0xbd602982f48ebb 0xbca3bdc0531245 0x14c4ca42f380a6 0x1f2602988c28f63) (w 0x25923f4c053137d 0x14c008480380a6 0x204e02989668023 0x52137c05304dd))) (q (q (w 0x14c00b401580a6 0x1f9602987e4802f 0x2982410c0531379 0x14c4bb483780a6) (w 0x1e3e029878e907f 0x1792422c05314f1 0x14c55c45e580a6 0x215e0298a549093)) (q (w 0x2812434c05315d9 0x14c575486d80a6 0x21f6029889e90eb 0x29ca119c0530465) (w 0x14c5b1489f80a6 0x23360298b749187 0x180a029c0531239 0xf3c07248db851a)))) (q (q (q (w 0x9543bd48e9942e 0x95633c86f9064e 0x9543b082f90645 0x27ba47bc6d30602) (w 0x240624480c5096a 0xad42528b870cd5 0x1c741de8603143a 0x23a437486f70376)) (q (w 0x12e425a86710d36 0x42c21d84790c9a 0x80c24482cb018a 0x73c1018901039e) (w 0x154c37342b58956 0x12941e78263036a 0x31408584b90fb2 0xfd4239810709ae))) (q (q (w 0xb2c0e78203056a 0x35447b42b58876 0x154e32888da877b 0x7425282170741) (w 0x3941de86e6842f 0x79c2a986c7042e 0x23a40da81bb036e 0x1b0434c86f70de6)) (q (w 0x12e425a867109a6 0x44426d84d908e6 0x12fc062810b056a 0xb2c22b84890956) (w 0xf240e782030876 0x85e0e7810b0876 0xad60c1826303b5 0x66212ac83f04a9))))) (q (q (q (w 0x1a4433f86af11ce 0xb2c0de8a17079e 0x31408580d5042e 0x6f436b4199839e) (w 0x1d8210bc6df0dc6 0x41c09580f50bca 0x3144f783f508e6 0x12ac25a82030912)) (q (w 0xef625c81cf0876 0x211c3ad88750ef1 0x73c10184bf077a 0x57c36943bd8972) (w 0x79a060c28f0182 0x10ec1a6833f091a 0x73c062810b0406 0x3d412a415f8596))) (q (q (w 0x3040af88470eb6 0xef408884d908e6 0x80c2448459097e 0xb2c25a84b9039e) (w 0x1e1a060c1990876 0x304349415f8022 0x80c25f810b0956 0xd3410b40c1839e)) (q (w 0x10ec23c86710dd2 0x135c26880c50216 0x12d432681cf0406 0x18b442e42178596) (w 0x1d6c14287c704ab 0x116410b84b7106a 0x664085843b0972 0x60c1cf0182)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699550909830532008532656132),(5,1805979735667294212),(7,117658348609669),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(24,98967322140813),(40,122607224676495),(41,1040433780048076967),(42,119989023840511190087385094),(44,90717829898260),(53,1182081064950990617387543850056923118162722820),(55,1044945627757289607),(58,1040442026653720711),(76,15099961385),(78,7010550965365929853073),(82,68010268689580802167791766),(83,1121513419298078868),(86,9500652770469437436107568274426499716190048403460),(94,10404368998033204142103),(96,4464580495180378578985),(98,67),(100,1368199),(102,118211795378312),(104,1108007568553951367),(108,32039670517597260518432774),(120,14295670931),(127,9003038028203050729629),(133,50779349004302458756177961),(144,74357461301979076927676551),(150,117108055801989),(153,36874525164759746403885085),(154,2926690972311310702631997023846178085645053279140053717419155304824930322),(160,57181517570055),(162,105014568091701),(163,846773490727403542),(175,65894058146388948185825332),(177,127004935766152),(178,136903627808916),(181,66524010561558),(189,1441853),(190,7859258841285797322900),(191,127008023060627),(192,14294753301),(203,10773348923201055662084),(215,9187527981989809660036),(223,4464575992130506661895),(226,10847144907794660253702),(235,15266548998475092330108534041625031915540771593946245611175940),(236,8523726910),(241,572008833883766822),(242,14295670953),(243,2150187984958800258232302042628102),(244,31435797804511218035236869),(256,1148545462221480112),(257,50779349004306307181355049),(258,1806001728584532012),(261,14647106643978392584196),(263,1416263395516132552300113450321735724218990655),(264,980481760485000033621063688206),(265,12483674284),(272,9500652770470268365874115103216712745535425003524),(273,468429893160902701),(277,130857454665901),(281,8191070527389791600788),(290,30789681405967),(292,117111747322004),(297,4464580496827028414472),(298,125906229543069),(301,74357498236005667501834374),(310,127005338443912),(311,12483698833),(313,936844940431990924),(316,12617908287),(320,83016886403110),(337,69825297244231),(339,468430992672546863),(340,103366241058964),(341,463926292795433001),(344,1013430327111630998),(345,11274756136),(346,6530890553210060480550),(354,2040039),(360,69825297096763),(361,32039670517597259780112388),(364,14295793685),(365,549711270947250233615007760526),(366,136905574121687),(367,1108003719927357575),(377,12685000861),(378,103915996954781),(382,1148538315596882077),(390,14462814841979846115358),(391,12819202207),(398,2576168108165991834075945559752735),(405,80273342496835),(409,144296340750057510637967176005435393458180),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,124804368744580),(415,2150158273491421285300415744196626),(420,69824827506767),(423,11953940565911115702276),(433,954875284611965060),(434,1026932878649892996),(435,1026937276964839556),(443,2150098843603384418182525842767876),(444,896282853213249574),(445,12027736546106405347334),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(458,31435281412775142526058503),(461,3837283095438514528273),(469,1031448023216472260),(476,14430150837),(479,10469859413),(480,15053020595190753755202),(482,112709740839044),(485,113809252466820),(487,3837174991453258162181),(488,120406322233476),(489,117571947095157761389420610),(490,224307217989731),(500,1842008532686258180),(503,923341289315082388),(508,5054876281347210813478),(511,38387453479846891496267846),(512,125908511531209),(516,1108003719927685270),(521,131401304367238),(528,12147892357),(529,2066274051777483743252),(537,815243902068097125),(542,1556541),(546,213860783644693),(552,9408947485158747136157),(558,14295793812),(562,66524614664214),(571,7859195713916340969522),(572,123315119551120691188899906),(574,122060220711062),(577,1013428127551529110),(581,8523702366),(583,14757823148216879308818),(588,711654512695975969),(589,2040037),(591,15053020599039514230850),(594,3837174995301750185989),(596,3837386693623106936873),(603,7181320242),(614,436893149621911583),(640,140201625632927),(641,8275537585286510760625996210446358),(655,99515802632276),(657,125908377215123),(661,4501496501875354517541),(665,1044958822098583748),(669,9187577555123835412648),(672,1062977070777794724),(675,172881056005563541387194642255842402942980),(681,6577340475),(684,77077211823232327721877545),(686,117111478526085),(687,1121527164670107874),(690,1071984270166769830),(692,125906229469331),(717,1148544912062988454),(720,9150634525732254580777),(721,125356473647261),(726,81370169401429),(727,32439351549988),(728,123315119627687931564097602),(729,1010197459362776192571587182654),(733,1639370194458083372),(737,130307430383788),(741,1648378493358686254),(742,1648386740299874350),(750,1144045712428351662),(754,2089141),(757,1148555359906750654),(758,495453140528185385),(759,8523595835),(775,138003609215111),(781,1130537659036631188),(783,73753035317174659844440212),(799,140203236565190),(803,2040040),(804,12950091770787864870978),(809,262474119626695511910847709250),(823,2150183035919168982243682177048642),(824,1783483732259881026),(828,140203706269886),(829,7896021713497137275014),(830,140203236565158),(831,1751936540138848260),(832,140204578291884),(833,32947065759493947029528584),(834,1787965337157812228),(835,9187541525778134745284),(836,1751958533056086060),(837,1823994134176776196),(838,516157),(839,31435797804513967284232230),(844,3252501),(845,3350805),(848,3186971),(850,3350811),(854,3318049),(856,3219749),(857,17614238560735380151456110419145769004),(858,1099008066954502340),(860,3252519),(862,3350823),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(869,3910970979345934680080),(871,3285297),(873,47832917016595),(874,38085074311364760144543774),(877,3252549),(878,3318085),(880,1843407),(882,3318087),(883,6641575533349660557364),(884,14942340130748496445506),(885,14942268070955837972498),(886,14610298737421724516418),(887,14647120165776485146642),(888,84023517582451372263194642),(891,218259904036963),(892,140200350490772),(893,32644834507256671550906388),(894,572011034853392434),(895,262472305868963647901279993884),(897,17114325164),(898,80273342496875),(900,756685010740740136),(901,1026900988382969956),(902,900800198816596040),(903,954843394345042004),(908,1652857348336697348),(909,1143994578694602878),(912,963850593599782998),(913,1035908187637710950),(914,1008886589873487968),(915,11812462749),(916,51682885648403),(919,9076870067985174806567),(920,657604719426961424),(926,544982287713116165),(930,125906632220841),(933,1108007568822427798),(934,3984965149812410720297),(942,1071984269965263020),(945,15101313169),(948,70126147096801536703266948),(949,711649014467035166),(957,12685058222),(960,544992186539229222),(961,1148555360644874430),(962,12147990682),(963,810728206269186100),(964,1837528577726857282),(965,117110136160388),(966,140203236368585),(967,1013429776952918153),(968,463926291520102436),(969,60480052568105),(970,70126110207819738898407560),(971,1035953266741813289),(972,544991083806138388),(973,1035937876733272169),(976,31435797858561011640344617),(984,1540255),(988,1026930674324283433),(996,105015844151461),(1000,17613609731753707957505723450309787652),(1002,17613609731753707957505723451719188486),(1004,26296571781038489540403204),(1006,1117012568181407864),(1008,391847256200200223),(1010,1148541615004549255),(1011,13490266278),(1012,11812569247),(1013,544983387828822047),(1014,572023678968438815),(1015,13490266262),(1016,468430992873914404),(1018,32989107363860),(1025,12752167057),(1033,17114300561),(1040,140204243271857),(1046,554003234286264358),(1051,140204243140780),(1055,140200551817364),(1058,1523889),(1060,17114652849),(1062,463922444504809545),(1063,8523595838),(1064,8523595807),(1065,51682885672982),(1066,779213455781740692),(1067,8043748802220925706372),(1068,69825297276990),(1069,108313439240333),(1070,134152566751389),(1071,1148536116574019782),(1072,3837386676579871277078),(1073,463922444504735766),(1074,8523620383),(1075,136904768676053),(1076,104466222629009),(1077,140203706269907),(1078,103366240985236),(1079,8302039248048467902494),(1080,51682885394454),(1081,391847256200224799),(1083,140202162692255),(1084,15101313231),(1085,117110136520868),(1086,12483698857),(1087,69824827531295),(1088,14295908533),(1089,51682885673030),(1090,54407196473381263413510174),(1091,3837377677628094578708),(1092,73753182891143743537709225),(1093,66524010545172),(1094,74357498236005668642955430),(1095,1040449725517078678),(1096,1108009217821393055),(1097,572017632124526614),(1098,968384434159108228),(1099,1098995421161300169),(1100,8412724170455587283040),(1101,2040009),(1102,81919253839900),(1103,103365905580191),(1104,954868135906754644),(1105,1540265),(1106,1843401),(1107,136905774579798),(1108,756686656652083240),(1109,900801844728102964),(1110,1116974629257904180),(1111,1143996227424780340),(1112,262470492037476332793191841836),(1113,16712106199),(1114,1098988268294946888),(1115,51682885672991),(1116,17114202271),(1117,3911173669917139836969),(1118,1148541610709139598),(1119,66524480446484),(1120,1044947826982305928),(1121,11812585629),(1122,1116972980930379896),(1123,9371954918370355814558),(1124,47834460618772),(1125,1013428126947205270),(1126,71939646596761015184359593),(1127,17114800372),(1128,140202833739935),(1129,1144019321397502110),(1130,8560320698775009566884),(1131,463926290714894377),(1132,1556649),(1134,118207634505758),(1135,83021986971678),(1136,127554691580040),(1137,110512261349512),(1138,110510986133649),(1141,12617900199),(1142,10067443733),(1143,9126993941),(1144,10537205893),(1145,8560320698775009263749),(1146,252230719546621981),(1148,274854729019115366590001463342),(1149,3726494533608875917317),(1150,32989107363876),(1151,2150183033198643116711202311913476),(1154,34088618991654),(1155,463901551300517910),(1156,3800484189480675614761),(1157,12752126013),(1158,8781695134059420057773),(1159,963857190199500886),(1162,8191210155471250104470),(1163,1843405),(1164,73752887617113034063003796),(1165,13490110599),(1167,1026930671908069381),(1168,3837386668882820194342),(1170,3837377684775725768740),(1171,846763051541733509),(1172,3800484173536414793769),(1173,13490184327),(1174,30789882658838),(1175,391851654246613014),(1176,117112082825397),(1177,846764151657365651),(1178,846771848238760069),(1179,9371909852130196578344),(1180,63475173286816934754680979),(1181,9933226007),(1182,986391683158745236),(1185,1114135),(1186,382836758209249309),(1187,999886538451083406),(1188,1108007568553975958),(1189,10067542025),(1190,9932300297),(1191,14295302277),(1192,13490266260),(1193,125908377215157),(1194,1071984268556165296),(1195,14295400517),(1196,1098996520874180756),(1197,4058752127208774099017),(1198,130857454641328),(1199,1026918033095172228),(1200,123709488234655),(1201,4058752127208035762198),(1204,3837386689776091471910),(1205,1013420430366113928),(1206,16712122581),(1207,9408852905719624155286),(1208,16711868597),(1209,9076811512392852299974),(1210,1108009218089869510),(1212,571987941552021526),(1213,314470321470415540720478142508),(1214,122060220711071),(1215,609136020496080757307890385044),(1216,134152566751365),(1217,8523538463),(1218,1031423832416747653),(1219,4058752127208975425609),(1220,15101255887),(1221,15101288663),(1222,15101173961),(1223,463918595878494230),(1225,117661971955741),(1227,1026940575633997924),(1228,1228933),(1229,1652879341253935148),(1230,8523710524),(1231,103366240837765),(1232,846779544954445972),(1233,1035937873579024425),(1234,1482925),(1235,95668787273879),(1236,1144032512986611838),(1239,959359089606967336),(1240,846767450192248965),(1241,9371792768440791842974),(1242,9408911461310067622054),(1243,124807187701924),(1244,136349911810133),(1245,936859236700594312),(1248,140204511650014),(1249,1148555360443285679),(1250,1148555909729329329),(1251,1843295),(1252,15100534846),(1253,103915929854108),(1254,83019436843093),(1255,9076870068535266418886),(1256,136353669906461),(1257,9002970490149545255045),(1258,16577634437),(1259,136351521906729),(1260,1148553159809417388),(1262,8486403092793753395252),(1263,1148547662855143593),(1264,119989355976491107170304004),(1265,9371972920119111884869),(1266,9371972920119112179817),(1267,8412616104406569263134),(1268,8412670170691841892436),(1269,17114603727),(1270,959382732328190084),(1271,2555846082366163931527589801771038),(1272,8412616116501197168692),(1273,17114202287),(1276,743151119899574340),(1277,16711868629),(1279,954849990944653375),(1280,463922444504834121),(1283,45633893761046),(1284,4501496501875354673202),(1285,468430992672604201),(1286,69826371133471),(1287,69822746861615),(1288,252229069675085831),(1289,1144034165945630846),(1290,140200350449823),(1291,47832514215955),(1292,7932996253789706584092),(1293,876604),(1294,19949194611137382822494212),(1295,968387732626989206),(1296,69827176046639),(1297,3984965149810598518789),(1298,58830852235300),(1299,252229070212161574),(1300,14429888659),(1301,468430992672219143),(1302,486445941273698340),(1303,3837377684772437008389),(1305,1148545463832150192),(1306,57181383270436),(1307,140203236507838),(1308,9076870067985376272585),(1309,1148544913740849353),(1310,468429891147505700),(1311,572024229395554336),(1312,490947890223923237),(1313,3837359659931050491912),(1314,468429891147636772),(1317,122060220211335),(1318,1040449725718405270),(1319,846773495492722782),(1321,1022374296796299300),(1324,269902968788186869195566759980),(1325,33551602663459632861003820),(1326,9408947490108965724326),(1327,981902380337037398),(1329,3837377671030823256069),(1330,3837386668882283233288),(1331,12752224401),(1332,56631627472937),(1333,1148544912331448496),(1334,85771571437584),(1335,1040449725382860936),(1338,122408425186410819356295234),(1339,8228216247351033626654),(1342,314470321470447065917869735980),(1343,8080520668436440973452),(1344,70126110207819738898301060),(1345,1044949476249747589),(1346,70126110207823587592184006),(1347,7674750867053080666247),(1348,1040453574142902404),(1349,8523726942),(1350,923341288241266833),(1351,140204444647625),(1352,468429893161033801),(1353,574473697957081921931403395206),(1354,463901551300362247),(1355,468430992672694351),(1356,9408947490108965724358),(1357,1076486768202145926),(1359,92919873962120),(1360,756691607340458024),(1361,67102983763327300746215558),(1362,116559507628072),(1363,950370032092782724),(1364,7416406361532837953576),(1365,549493036447842323),(1366,13490364549),(1367,109411474505863),(1368,92369446412328),(1369,756692158707171368),(1371,239579890281490208070785691933965449281580),(1373,609136020496080754009288392838),(1374,10671423623),(1375,10671497351),(1376,1035941177416278153),(1377,1144031963700273247),(1378,1008893737839919200),(1379,1044961021591658672),(1380,14429520007),(1382,14295728309),(1383,128104447385748),(1384,252230719546564628),(1385,118207433212039),(1386,14429708436),(1387,1212551),(1388,572004985190268959),(1389,73752887527039391577047172),(1391,959370086871089300),(1392,9003056068993060610221),(1393,9003074085041173471396),(1394,16712122597),(1395,1108003720128938134),(1399,15101313225),(1400,140200484135007),(1401,127554691580039),(1403,8191322759759008022676),(1404,3837386689776091471913),(1405,118209647952019),(1406,140202632265903),(1407,9408884439714182586569),(1408,1148539962515513494),(1409,69826371084375),(1410,1121499673456427156),(1411,1031427680908943508),(1412,4464607518428148342854),(1413,1148548761964372158),(1414,127555094257828),(1415,66524010487828),(1416,67076786634805),(1417,423386197487042582),(1418,1040449725517054102),(1419,81921736933429),(1420,981901280825409620),(1421,1212439),(1422,110512261218452),(1423,11342610565),(1424,1071986467646464175),(1425,2576128491667288936085707345477676),(1426,2039977),(1427,16712122549),(1428,53332622811168),(1430,954849442665644116),(1431,7674768869354344947848),(1432,314468809833471633322033012780),(1433,680116120023908415),(1434,7933032307332180639879),(1435,166075409255384171247969878629070812626950),(1436,47834460635158),(1437,15089819494550180372486),(1438,9408911461862038323398),(1439,252559716987521837668862312452),(1441,262463237744553761983627837444),(1442,86321730224261),(1444,423386197889843222),(1445,8412679160296561352741),(1446,1071984268623061157),(1447,87421107634311),(1448,135803981824147),(1449,436900846270406673),(1450,436900845800644625),(1451,382843905504641077),(1452,391858251316477959),(1453,1765472083670319150),(1455,1008926177124515936),(1456,262470492037476332790507159556),(1458,572013781283414063),(1459,1067469673342738564),(1460,3006791),(1461,1148544913942175945),(1462,9261373532570748764310),(1463,3726494533608876089364),(1465,69826371133527),(1468,67103316016415098771914884),(1469,314468809649004187087043756085),(1470,299614134230816775455837233205),(1471,572004986935435337),(1472,3726512549656854413357),(1473,8560329705974398263431),(1474,119687567288493311217205314),(1477,17614096571487847391846150224063021060),(1478,14295834757),(1479,9076870068535266394151),(1482,14295474326),(1483,127008492937375),(1484,1008926177124515925),(1485,69825498636350),(1486,14966317118),(1488,963883583378350217),(1489,3726512549656854413353),(1490,10671521939),(1491,56629010014249),(1492,13355778183),(1493,1035941177416278159),(1495,15100870713),(1496,14295416979),(1497,572024229798355023),(1498,144297005627753958997277645950011090026500),(1500,7248240693),(1501,119989097659022580941733892),(1502,262474118076930293647676858374),(1508,117107921592453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba0ccc5cf1679 0x196c50442178446 0xaa40c18a24869b 0x27ba1dec0f505f2) (w 0xf2659888b10606 0xd0c1e481891479 0x6dc0de83f503ce 0x43450b86d308e6)) (q (w 0xb2c062843b000a 0x122425580c1096a 0x842246c1cf0406 0x16e41a6855300d6) (w 0x1ae06286850a52 0x884177808903ad 0x1b4436686950cc2 0x14d42fb80c50d0a))) (q (q (w 0x1364239817900d6 0xfd41f883fd07f6 0xe5434286ab0ce2 0xb2c10180c50876) (w 0x73c08584ab096a 0x3041a1834b091a 0xaf42fd866080d7 0x6dc0bc80ad047e)) (q (w 0x85c1f883fd09b2 0x1b4433886c30112 0x31434286950d56 0x12ac25a82cb0406) (w 0xd2c24681cf0216 0x154c29881890686 0x10ec060806b0a5a 0xf2418389ee8113)))) (q (q (q (w 0x17ec16183f5041e 0x44c5ac81bb08e6 0x1ac0c4852d0112 0x12d416580c50876) (w 0x80c24484ab0182 0x1f8409a406b839e 0x73c06282030792 0x22606084b50596)) (q (w 0x1ab4055c1790155 0x9a2056c6c70d96 0x1a8436786a70156 0x2b416a80bd0d46) (w 0xff426c84730576 0x6dc04483f507e2 0x7401181e9079e 0x197c2ff851d143a))) (q (q (w 0x14dc1ca865b0b72 0xb2c062810b0a72 0x73c10184890956 0x10ec0358459091a) (w 0xf4c34b40238182 0x943ec80e508e6 0x123403584590046 0x42c101843b0912)) (q (w 0x12e425a81cf018a 0x1f1c1de83be8047 0x3040e7810b0046 0x5c00a87228047) (w 0x1dec191406b8022 0x2b617c88a28113 0x30614382c916b1 0x42e1fa83f1072d))))) (q (q (q (q (w 0x1fa209ac0c11675 0x1c0a0bcc27f134a 0xc9c19481d785ee 0x1dec381832283d3) (w 0x7a60f4826b04ea 0xc9c19482fb0e05 0x1d54107c27f0407 0x1654316861e8423)) (q (w 0x175c17942178346 0x5c00a815e8443 0xbbe2df853e84d3 0x15021a5c595033e) (w 0xd362ca819f0b7e 0xe560d18b0d0ef5 0x7f21dec03d073d 0xc7a1dfc36300f2))) (q (q (w 0x1c221e9c30f10fa 0x5ba1fec011002e 0xb6e08d80a105b6 0xf5209ac43b0269) (w 0x15440e2448d8d92 0x14a6142860289a7 0x14c6089837108e5 0x84601182110f51)) (q (w 0xf222fdc0cb02a9 0x21cc45f830705d2 0xf261e082c9026a 0x187e07480f30e49) (w 0x84625584b90421 0xf743838b3b08b1 0x138624489ef09c2 0x138232dc6af032d)))) (q (q (q (w 0x42c1d083970082 0x8464e382108217 0x222c33f82e90cb5 0x115c1a1834516ae) (w 0x27bc1f882c90216 0x42e25a8489018a 0xf22270c20f0e9d 0x12d4062848909b2)) (q (w 0x134e26986028793 0x21b226cc2f310d1 0x196e07a878505f2 0x42c348c7ef100d) (w 0xfd42398107021a 0x1f3406083c913de 0x1ed4244843b0cb6 0x1d8425584b50046))) (q (q (w 0x42e10887f30972 0x62108c40b0ce5 0xf260088017002a 0x13cc18b8b010111) (w 0x214c08381110eca 0x22601187a90f3a 0x222205c1370465 0x196e08584ab03d2)) (q (w 0x196c10784b90e91 0x226255810b0112 0x1e403881370f0d 0xcca119c1270466) (w 0x197425186030a5a 0xa7422c846f0052 0x4ac06a83339116 0x10ec4e682c9050e)))))) (q (q (q (q (q (w 0x224255810b0fb6 0x84c11481588a5b 0x5b41798139064a 0x1d1c27983171602) (w 0xdac33842298eca 0x11bc1148b1d09c2 0x214c34281070222 0x42c011843b0182)) (q (w 0x38c06d80d5018a 0x8a6296808901c2 0x10ec16482870665 0x8a406280890216) (w 0x8a600a83fc8113 0x214c08881790efd 0x8c3da810b0f9a 0x38c16943338112))) (q (q (w 0x43406087f305a7 0x1a4421d846f06d6 0x42c1998853020e 0xcce04480230f6a) (w 0x11641fec4a3067d 0x10ec086846f0666 0x214c08386910fe6 0x22401187b50216)) (q (w 0x42e26385ac8113 0x12fc42981071551 0x12ac3d48aad0a26 0x712199c0230f3a) (w 0x285c36984e18486 0x95433785288a5b 0x37c3a385a30866 0x11cc4c7852d07d2)))) (q (q (q (w 0x10ec29884d101aa 0x11e435e864d096a 0x8c159879f0112 0x17c1a2839c8a53) (w 0x11b405c812707d2 0x1e7c23c8529020e 0x8c044853101aa 0x10cc33744798876)) (q (w 0x36425186030e8e 0x214c2378047056e 0x193423c84b50cda 0x1e8c5bf879f01aa) (w 0x36604480230876 0xfa4086898f0a59 0x1ba41e086bb0a62 0x10ce159879f09a2))) (q (q (w 0x214c237810d07f9 0x11641ee83450866 0xccc3d18b7f01b2 0x8c21d879f0f3a) (w 0x4e41e940d98112 0xc24269433382aa 0xf4e15f82c10cca 0xcfc301854d03cd)) (q (w 0x11c1fb810d056e 0x11642378669065a 0x213c42984b50946 0xcfe044843b0c9a) (w 0x5e425c80ad0e85 0x2af21fec08909b6 0xff406c443380e2 0x11e60388b4e87fb))))) (q (q (q (q (w 0xcca205c1170815 0x1e1c25c8749126a 0x1d22199c479022e 0xd1422c80df0466) (w 0x1e43c380b70d0a 0x10ec2988333024e 0x1fa206fc479018a 0x1d2417982fb04d6)) (q (w 0x12d437680df0972 0x135c26884bf018a 0x25443dd84db0ece 0x37e1fe808901b2) (w 0x1e1a119c87d0fd1 0x1d2407980e90866 0xff43b380df0972 0x36606c808909b6))) (q (q (w 0x35419f40df8b5a 0xe7206cc0d901be 0x37e1a28459003a 0x1bf2199c3451715) (w 0x13c4134433f87aa 0x87c14d43fd89ce 0x134e13f87268867 0xb4e22c80db05a5)) (q (w 0x2e02294c6b90dd9 0x1e2430183d516fa 0x90c33283050d7e 0xb0415f86b70d7a) (w 0x10ec236836f07a6 0x135c06282870592 0xf6e1ed83968a9b 0x4341f483330782)))) (q (q (q (w 0x8c2a6847301be 0x364062843b0182 0x37e04484d709a2 0x1b94301855106f5) (w 0xb0415f86bb0cca 0xf4e26b846d07a6 0xb243268b7b166d 0x11cc08680c5050e)) (q (w 0x8c26b80df07a6 0x10ec06082870592 0xcfa06fc0d90112 0xd141a1833307d2) (w 0x1b0c18485b2867f 0xa410e83e90d0a 0xfdc16943d385a2 0xf741e942d39516))) (q (q (w 0xa1c22c829f053a 0x115c169429f818a 0x220c21d80c1053e 0x31406f8853021a) (w 0x22606c80890592 0x1ebc4c181790ef1 0x2243e380230112 0x8c0f487ae81b3)) (q (w 0x22406c88470f8e 0x10ec2d58b108047 0x8e04480230b52 0x22608b811b1189) (w 0x8c4c181790ef9 0x37e2e9856281b3 0x8c06c85e51095 0x5e627887dc81b3))))))) (q (q (q (q (q (q (w 0x1c3214fc30f0645 0x2c9406c42d3822e 0xf4e25f884c81b3 0xaa2236c0710e35) (w 0x191a17ac0f505ea 0x2ea41c7454d8b2e 0x14fc01b8b668aa3 0x45c3c340378a86)) (q (w 0x16b659287ca8b2f 0xca206cc0d90046 0x196e3f485b3845a 0x11ba332c2470cd5) (w 0x1502337c37509ae 0x1f72348c5bd06a6 0xda349c4e509de 0xe3a01bcb07136e))) (q (q (w 0xe3e1d883b50806 0x150a34ac5c50ac9 0x1c6a350c6050c22 0x732351c11b022e) (w 0x7f40fc824f849e 0x12d425188b08d57 0x9e617082788d5f 0x1aee16082430da9)) (q (w 0x1df218cc3191229 0x10ac2fa46cd90fe 0x1b4609d81528d9f 0x2d0a36bc6b91709) (w 0xda434a46df8386 0x1b8e1c5856a8d2b 0xb1c372c28716dd 0x151e0c585468de7)))) (q (q (q (w 0xfe6093826307f1 0x20ca37ec41d0735 0x14d2383c5890b22 0x208238ec51d031a) (w 0x226c3dd45e38bc6 0xcce19683328f13 0x2d122b2c5d10ac9 0xb3415947d980f6)) (q (w 0x176e2ed85628fc3 0x1fbe3e1857d0f39 0x22da3f9c25f064d 0x2086233877f1586) (w 0x77a02cc0e100b1 0x54386486980d2 0x1f1a43ac0170022 0x68c01b48b79622))) (q (q (w 0xdfe1bf8564806f 0x18dc10980530bb5 0x176e2b98a2c8acb 0x2ed246dc1b50d29) (w 0x239e2ff828b0512 0x542474c58315c5 0x10642884151846e 0x10660c2829a846f)) (q (w 0x150a47bc0f3124d 0x1ec1ad8129006a 0x27c13086e29203 0x3dc59640a38146) (w 0x1b8e31d8a3884c3 0xdfa348c5930d21 0x15cc254437f8b16 0x14ee313853a8953))))) (q (q (q (q (w 0x24a2129c57704a5 0xb1c46b4903858e 0x23fe19688fe9223 0x79a489c4ed172d) (w 0x4c16d41e7865e 0xde31680368027 0x2482051c2590145 0xc5c22842598382)) (q (w 0x1146002852c85b7 0x151a296c5730e39 0xcb419f4547858e 0x15c62b88986867f) (w 0x102a009c3cd0025 0xb245bd440b81d2 0x24561b185408e3b 0x172a0bcc4e702f1))) (q (q (w 0x4ec0b6491d96d2 0x248e12b867c9243 0x13943f2801702bd 0x216c0ac415f89de) (w 0x24a63dc87a2924f 0x1ee4494857b0f55 0x21f448685649253 0x20ec2b788428acb)) (q (w 0x1f0c2b787c490fb 0x226644c8828921b 0x1ffa2a5c54b08dd 0x20ca49ac57b0ade) (w 0x24d649a87fd0aea 0x174c1368ba11199 0x46c2cb420d841a 0x165e01a845c84db)))) (q (q (q (w 0x1bea2e9c2710649 0x161446a48cd8afa 0x944109493f8a42 0x14840d288f284a3) (w 0xb8c17386c69283 0x2596144829c92a3 0x24ca449c8db1125 0x12423a48db81de)) (q (w 0xcd2024c1130582 0xd841ae8015002e 0xcbc198846e86bb 0xcc636c834e865f) (w 0xa1c0c68185000d 0x11042384933818a 0x25de34b80e692cf 0x1ca24c3c0c50cfe))) (q (q (w 0x6dc48247298886 0x3ec39249918612 0x26c057499581da 0x140c12186c8815f) (w 0x43450b86d30e52 0xa1c3cc85470886 0x140e44588bf043a 0x140c4d5c1131421)) (q (w 0x6041504503850e 0x37434541818f42 0x2e8a3d0c95101ae 0x14ec3234951850e) (w 0x26b606e88fa8a77 0x2ef24dbc1bd1625 0x4444db49bd860e 0x26fe4228326936f)))))) (q (q (q (q (q (w 0x11d44db836f0f45 0x44423a49cd8222 0x27be185887293b7 0x2d224dfc30f137d) (w 0x82418d49f58596 0x4444c749f7840e 0x280e16382b293fb 0x1d32502c9ef0ee9)) (q (w 0x13944e04a09867a 0x63c1a385369423 0xc5c2804a1d8afe 0x28b630984628a03) (w 0x145a518c8730edd 0x1b1a51cc42709e2 0x112c5534a3d860a 0x291e5c6845f0252))) (q (q (w 0x261a1bdc91d06f5 0xd5c22d491d8e52 0x122e24588469493 0x2946334824b0b95) (w 0x79a42cc5f910b2 0x11e2378471008e 0x117252ac0f70eb1 0x19fc36c4a5781ee)) (q (w 0x29c605f860294c3 0x1c6a539c025130d 0x4341054a7981da 0xe5c010834e8417) (w 0x8429c4a7b873e 0x15d4403401f803e 0x15d43dd40219086 0xe8c2304a9d8f8a)))) (q (q (q (w 0x2ad607d87689553 0x263a17ec44905f9 0x3b42364a07940e 0x1094215801088db) (w 0x258c15d855a9573 0x2e605c898692c7 0x5d620e81750a21 0x289641a818d1449)) (q (w 0x2612096c07b0259 0x111c23d41038206 0x169c2bb8556930b 0x15dc2aa4abd8b52) (w 0x17462e889ce8aab 0x2c224e7c60b08f5 0x2d32565c5a90b4e 0x81c1e1842b0bba))) (q (q (w 0xdde0db83768bbb 0x1bb433884a7130d 0x116a56ec0c50d0a 0xe3255ac45d156a) (w 0x2b8e23f848109fa 0x158c2b0805b0395 0x2ba617888448ac7 0x26964d287b10fd2)) (q (w 0xe321a2c34508b1 0xdf423d445981a2 0x15f440d4aeb89d2 0x11ea576c7a71046) (w 0x18144e74af58c3a 0x12042498506939f 0xe1c59e449388fa 0xb4c0954b078bb2))))) (q (q (q (q (w 0x1db406a8479163e 0x2a2c34a846e85a7 0x1efc06c889c8d2b 0x1cb404087ba81b3) (w 0x18fc02d867c8103 0x2c261ae845a80b7 0xf0220cc2e90831 0xce423d4b2b8942)) (q (w 0xbcc0ac4b2d866e 0x2d0e17983229683 0x2d1622084d11099 0x6242ed821b03b5) (w 0xf6e1ee83da8313 0x218a26fc64909bd 0xdb41cb45db8576 0x36c02a4649952e))) (q (q (w 0x2a5e2ba839e80ab 0xafa496c1bd1259 0x1f844664b479666 0x13b4428876a8fc3) (w 0x47446548cd897e 0x2cce2338b329197 0x2d2619187c90651 0xc8a5a6c4bf1659)) (q (w 0x271633c8327138a 0x7161b585290389 0x14a6220848908dd 0x129c1e4826108b9) (w 0x4e27880128793 0x3425a7c4e901a1 0x159459e4b5789c6 0x163430b86570cb2)))) (q (q (q (w 0x11ca2b2c9c10b9e 0x1a0c33046598bf2 0x1182133c2ed04ce 0x3e439042ed81f6) (w 0x3f456f468381d6 0x2cf607a812695bf 0x2d6603880790e41 0x1b5e22886d70e51)) (q (w 0x189c322861308bd 0x205c457853b159e 0x12cc3b046458f9a 0x2d8e1c385d096bb) (w 0x165a322c6451095 0x8942d945978072 0x184c22f80fb035a 0x16ce14b862712da))) (q (q (w 0x1d2a5b3c02d0261 0x16cc4254b6989ee 0x4bc236812a8b67 0x26ca236c5970d46) (w 0x26ce1038209045a 0x19142d98b251095 0x222c45745b3902e 0x16cc0c1864581aa)) (q (w 0x2dd64d4812a96e3 0x2dc422384610072 0x26a25bbc8170c56 0xe1c4b94b7b8b2e) (w 0x22bc22f49738c76 0x111c0d882970c5e 0x4a25bec81716ee 0x2dec5be8035005a)))))))) (q (q (q (q (q (q (q (w 0x138c57b4b7b902e 0x5640a14af7888e 0x8bc557871b01a6 0x6cc2768209045a) (w 0x1834317848108fe 0x2bdc22380390c0a 0x2d720a1c44708be 0xf9c0d9822d02b2)) (q (w 0x2c7422f83650c5e 0xe422381431062 0x29e20a1c0391352 0x111c31d84810712) (w 0x60c3f88842845f 0x21f45bb883b067a 0x2dec0a18039045e 0x50e40b85b316ee))) (q (q (w 0x50a117c3e10be1 0x117201cc0391352 0xe640b803916e2 0x17320a1c2e506ed) (w 0xa8445745cd8e32 0x2c7a38cc18301aa 0x18ac22f47f1806a 0x112c07889b30366)) (q (w 0x4c456b81eb0246 0x191409587f108da 0x16cc01c88170306 0x191635d82be88db) (w 0x6b43b0822d02b1 0xc614b84b30062 0x1aee40b80f716b9 0x2d9c35d846d0061)))) (q (q (q (w 0xa4442240318d76 0x2d7417c885d063e 0x2b0c43882bf0602 0x1f343178b670d46) (w 0xe441288170062 0x20c435d812b020e 0x16cc23687b50596 0x2b5c016878a8063)) (q (w 0x205c3e688af0262 0xc7c351831a8073 0x824112822d0256 0x165c14b81ad040e) (w 0x1d8417587188413 0x2ebc01c820901ee 0xc640b846d0062 0x17c0e982810251))) (q (q (w 0x8261ec834e8073 0x1aaa112c4e30e95 0x9fc0fa4281805e 0xbb61ac82ec8637) (w 0xda1ecc0f70ec1 0xbc4f64395872a 0x295c56b813108be 0x16ce2e086ce88db)) (q (w 0x1a8e2de85950be9 0x1202355c0730f0d 0x44c23a46bb8232 0x12fc5bc46cf86e2) (w 0x215c1be80108e33 0x215e10381b28f17 0x114c259889d08bd 0x22be309896c90fb))))) (q (q (q (q (w 0xff648b83fd0a25 0x138c4d9c91704d1 0x13bc4d944e989d2 0x2b624d9c7cd09ca) (w 0xb143e28099037a 0x10b413484e30f7e 0x1e744d985190dc2 0x144c1fe8767164a)) (q (w 0x47c08c878687fb 0x27b612f82129367 0x2a5a274c4e90a25 0x1eec4ee872d00d2) (w 0x1f1420a8431086e 0xff43e5879d0a32 0x17cc11a89ec94f3 0x27224f6c2d70bea))) (q (q (w 0x9fc1938a978602 0x1a41294a7994f2 0x29e427487be955f 0x29e625587bc89d3) (w 0x18c41fe87c112da 0x1efc4fd8a789587 0x2b0c3e685c516e6 0x2b8a57bc3fd0f82)) (q (w 0x4740978481009e 0x2d9e432876695c7 0x1f34459860b15c6 0xff43e086351586) (w 0x18242af43fd8722 0xff42afc5890c82 0x157a1fecaf70c6a 0xaac3e1455f8c66)))) (q (q (q (w 0x157c3e286470b22 0xff43df8af70f3a 0x1f2c3c487cb0b5a 0x157e146837687fb) (w 0x80a16dc4ff05b5 0xbca2c4c6470bc6 0x16b639387b104e2 0x1f02320c2e114cd)) (q (w 0x1e2625f84c715de 0x44c1fb830906f5 0x214c2378a8b109e 0xdee3dd843b0f12) (w 0x9a418a86570ce9 0x2bfc53585cf0396 0x1b9c31b884900b6 0x1f14290837b0f9a))) (q (q (w 0x1fbc2c085770f76 0xff4011856d0afa 0x2abc396437b839e 0x98c42482830f8a) (w 0x10ac56346e787fa 0x295c07b89268f13 0x364093492785e6 0xa5614a80d294cf)) (q (w 0x188a535c62b1611 0x30c063847f092a 0x18ec315844708be 0x18ec5b140c38a42) (w 0xd742de86b4818f 0x30c0638269092b 0x1e745c189410f0e 0x1eec54e85810a42)))))) (q (q (q (q (q (w 0x188e200862b0ada 0x223c557cb8d1365 0x111c31189f1121a 0x6b401a84628c47) (w 0x18ac35a85430b7e 0x1e1a01ac5830a42 0x18ac1b2490d9762 0x117c1f083a91587)) (q (w 0x16c1c54ac788ba 0x253c4d94ae38c7e 0x25f64be876695ef 0x101c201886b10bd) (w 0x1ad62df86b4880f 0x217e25f84cf12f9 0x1f1428e89f903f9 0x6f40f1497d8f86))) (q (q (w 0x9fc4be49f993ae 0x1d9c18589f90f3a 0xe9c311826909ee 0x1f2c19e83510752) (w 0x18e431a845b0f9a 0x1f1425f84050c0a 0x2abc447847d0902 0x26ec1d3c4470802)) (q (w 0x28ac54a43a98106 0x25f64d9888e8803 0x26ee27b84fd04d1 0x2a9a515c11d025d) (w 0x3b43c34a9580f6 0x231e1e188c6954f 0x24e1aa809307d5 0xd564fc83a90f39)))) (q (q (q (w 0x19b2063c583018d 0xfdc1cb43a994a2 0xfde26584170cd2 0x4bc09889b301b1) (w 0x3642b688e081b3 0x12cc0648071001a 0x144c48b87e48193 0x9b43b389830f9a)) (q (w 0x1efc06487c1025e 0x326038800d1592 0x2c5206cc639106d 0x125c3c5466d8712) (w 0x2abc35d894901a6 0x1834302845d06a2 0xd5224bc44708be 0x1f344dd87670616))) (q (q (w 0x18e431a84bf06a2 0x1f14240847d075a 0x1cc4be811f074e 0x1eec223800d070a) (w 0xe9e07d89d286ab 0x1aee4d981251791 0x24343f2c0fb1791 0x19b427448e18d76)) (q (w 0x13a622388e1023e 0x1f34470c4eb0a25 0x3b424b44e989d2 0x1eec1aa807b0f0e) (w 0x1cb425f8b5486ab 0x1b61aa806d1496 0x5cc23f84bf0a21 0xe9c3968605083a))))) (q (q (q (q (w 0xd54036890d00ee 0x13a43e0406d888e 0xda41ce406d80da 0x1174302833d0902) (w 0x5d203bc44708be 0x2afc027872d10be 0x1dc44e80ed0f0e 0x13a43e083550fca)) (q (w 0x188c0368767110a 0x1b602f845308ce 0x13c3c380ed02c9 0x189c31a83a70902) (w 0x1aec223806d0f96 0x4ba036caf7009f 0x4a2027c06d009e 0x18ec23f406d913a))) (q (q (w 0x59620b84cc80ef 0xce01983e706c5 0x5d63dd80f50e9d 0x89e16b822704a1) (w 0x102424083a51581 0x18243028a5c84a3 0xb44125899a86ab 0x1344581884f0752)) (q (w 0x160440342d18c9a 0x18b457043a58f6a 0x125e1ae853c87cf 0x20243df89450ea5) (w 0x125e3158496899b 0x13a607680fb0795 0x182631583570d69 0xcdc19a858b0761)))) (q (q (q (w 0x1ad621583b48c47 0xfc49746bb86a2 0x7c1d0403f8082 0x88c330401f868e) (w 0x17e42dc85fd0af6 0x144425086b28e5b 0x138416046b39652 0xf6c4bd44e1857e)) (q (w 0x154c2a782bc90bf 0x134442f846b051a 0xdbc062884f140e 0x2134220885e910b) (w 0xdbc44283050cce 0xd1c1cb4667818a 0x169c37483f30b76 0x22141db8a5a910b))) (q (q (w 0x169c36487150d8e 0xfcc00f8a7a876f 0x1a2c1db83db0dd2 0x213c18486c70dba) (w 0x169c089846b10be 0x7e2218023018a 0x22141f983bd0d09 0x11bc22084431162)) (q (w 0x2c8c38a8a8b08ea 0xede36386c90d86 0xef6427824b1515 0x2922235c5871281) (w 0x160c2e846e98c56 0x1c562268b568ba3 0x101a3c4c5930f11 0xb1c4c8440789f6))))))) (q (q (q (q (q (q (w 0x221611389ec90bf 0x17b2486c5a714b5 0x15cc0c445ed8aee 0x15ce16389508313) (w 0x832197c32f13c1 0x18ac55a420d840e 0x2506204897e925f 0xf221a2c0e30689)) (q (w 0xb1c49943c98946 0x1dec16489f09267 0xca44428427041a 0x229449a827f064e) (w 0xd324a2cbaf0ada 0x2a724bec19f077e 0x25f4109820d0592 0x221416b8427085a))) (q (q (w 0x15b413f83270652 0x15b41ca8945175e 0x119c4528945175e 0x22da1cac02308a6) (w 0xc6a2d5c5ab0b52 0xf9c0d1874500a6 0x122c02340538a42 0x4419b863e8637)) (q (w 0xf9e5098017002a 0x2a2a3a2c6571421 0x2124519454b8a96 0xf9c2bd8996910b) (w 0x8ac213842d10ea 0x198c2b685cf0e8a 0x17d421683be8457 0x9dc2df834d033e)))) (q (q (q (w 0x15b4115879b126a 0x10b413f86a28457 0x21d21a6c06b04ef 0x2294011857504ee) (w 0x8c3cd8935069a 0x21243ae434d914a 0x13941a685cf15c6 0x8ac2b6846709de)) (q (w 0xd362298023114a 0x19e449489230d01 0xefe2e785651382 0x8ac1a687030cf1) (w 0xf9e01188a508a6 0x15963a785750eb1 0x2294229822b0e05 0x177c28a46818046))) (q (q (w 0x15b40d283630a7a 0xefc1f389350f36 0x1a044ec86110c0a 0x22941a684530456) (w 0x3454946a38046 0x14fc1b1802f0bc2 0x181430886a30d42 0x1e6c2b6868113b2)) (q (w 0x8ac1a683bf126a 0x175c452802308a6 0x9dc49a436387ce 0xd341df879b06c6) (w 0x229401184530456 0x12dc32986028457 0x114419f88c884ef 0x31414386bd026a))))) (q (q (q (q (w 0x2bca19fc43b16fe 0xd36011856d0392 0x16041bd89a50ed9 0x1e721b1c8a50046) (w 0xd8c3b2837b934a 0x1a542688277050e 0x12d429285490ada 0x260c21d83490c9a)) (q (w 0xefe011834d018a 0xefc026805711d9 0x1e8c3d78332809b 0x9dc143828f06c6) (w 0x31402688c90946 0x149401d85491306 0xd341a4864d096a 0xd341d2843b114a))) (q (q (w 0x13611588a50046 0x23241a6c0d508f1 0x1f7c13b828f0666 0xec2a4857b106a) (w 0x13441a4864d096a 0x10ec34a84db13ce 0x279449481c90ada 0x13445280230456)) (q (w 0xd361a6892886c7 0x247c2938a710d09 0x1bb459c834d1192 0x20043e787fd03ce) (w 0x136c26889e706c6 0x193425a86950692 0x13449489e50392 0x8c2b6843b0076)))) (q (q (q (w 0x1362a4822b114a 0x79c34280bf1671 0x21c05541e78dda 0x3cc47b81590e66) (w 0x10c020840b0e1a 0xb840f381131672 0x14bc293899d0c06 0x1ff42a488c9123e)) (q (w 0x279c25c874f0d52 0x200436286f5083e 0x193425a87cf0946 0x10621d80230692) (w 0x136c02082d31251 0x12d42a4831b097e 0x279421d83490946 0x2294115804d0046))) (q (q (w 0x36c56e40418a12 0x2b43ab404381c6 0x24a402189f10972 0x8ac4f28349096a) (w 0x15ec41a843b114a 0xcca043c0230082 0x128c59c8277017e 0x12d421d88c90726)) (q (w 0xea2055c0230af6 0x2b638f83c109a2 0x20d43ef80870155 0x10ec1a480410af6) (w 0x152401189e50c9a 0x10429888a50456 0x10ec29840418876 0x17fc58880e4810f)))))) (q (q (q (q (q (w 0x9dc34d84b91192 0xd2425a80ad11fe 0x200440384a30c9a 0x2294115843b010e) (w 0x2402085250a92 0x2aa002c001000a 0xd2432688c9065a 0x134c3bf40098876)) (q (w 0xc0425c88730ec2 0x14c13f83270f9a 0x8ac020856d0f6a 0x21e0118581072a) (w 0x10c3a484d30ecd 0x14c2d580090972 0x10ec1a485490ada 0x140118983096a))) (q (q (w 0xdea029c0870082 0x1ebc3b280090086 0xd2425a898300a6 0x152421d8581010e) (w 0x1c32021c023000a 0x1d3c3b6801b0816 0x12e425f84db03ce 0xd2425a804704ee)) (q (w 0x200440384a30c9a 0x10ec00280c50086 0x1342a488a50456 0x2b2002c0410a4a) (w 0x11e439140418b62 0x35454e801b0ad2 0x1ddc004833f07d2 0x1e6c4c1853108a2)))) (q (q (q (w 0x10435e89351346 0xd2441e84b50fc6 0x15d400280210876 0xe54452822b0046) (w 0x4d438e829c8013 0x10e21d8349050e 0x85c23c82810669 0x10c54e81750346)) (q (w 0x136c2b2876d0816 0x152c1e084b9097e 0x20043e787ff0946 0x8425a83490012) (w 0x8ac002879b126a 0x10ec2b68395114a 0x8644ce40058046 0x260c381db0436))) (q (q (w 0xba44ce821f11f9 0x203c2bb87a4809b 0x2542e083ea80a7 0x25651381da810f) (w 0x2ae08c811f0e49 0x18ec29085851119 0x2fe07c82a8815b 0x126c17089510ff9)) (q (w 0x3963d18baf0f62 0x39607289a50f75 0x6f40728ad90ed9 0x2c945d787a3116a) (w 0x18a446788070c7a 0x18a432186330ffe 0x13ac06840e58f76 0x164416e41358c72))))) (q (q (q (q (w 0x61e276851282eb 0x2a2a0edc3f50545 0x1320f3c3f307e2 0x92c2ad404d8592) (w 0x8241ce42178486 0x13e44904209873e 0xafc346829c8433 0x139c289421f850e)) (q (w 0x9de22c89ce8457 0xa062bb81bd10c1 0x19da12dc38b04b5 0x2602151c65709f2) (w 0xfa169c3a70c42 0x1e84445403d807a 0xb4a01fc2c911fa 0x181c30d42d38c5e))) (q (q (w 0xcb608f891a8637 0x1eec3e58627151d 0x10c446843338f7a 0xd365c6826c867f) (w 0x164c1b487810f85 0x22121b1c3b5075a 0x12cc036437b8b16 0x1ef41a6833f0f82)) (q (w 0xd54554859a867f 0x94c0ef87c5036a 0x1732129c2cb00be 0x6fc3c98a69031e) (w 0x6fe16581bd03ba 0x6fc3e2858b1465 0x1efc3db826304ca 0x2b1c1298663009e)))) (q (q (q (w 0x3b429187c30fde 0x1e743c380b70896 0x20c03d80730102 0x1ef419987bb00be) (w 0x6fe07b81308103 0x88e2dc82231339 0x144a129c4c70779 0xff20afc91702be)) (q (w 0x15c43e242658c7a 0x290a199c5c50b9e 0x1cbc0ee435586d6 0x15fc50e818f0a36) (w 0xd7e1af845c831f 0x5d21c5c6070ce5 0x182c13b41758c4a 0x1da401688d484ef))) (q (q (w 0x128c1e043938c3a 0xe9631588e8872b 0x63a1dec06714c5 0x63e1de806706d2) (w 0x1aaa1dec4170a21 0x1b63a4806d0fb2 0x4b658e812d154d 0x1bc21dfca790f81)) (q (w 0x29821f3c601087e 0x29ec01e80670e52 0xfae1b58355098a 0x1f144ee85c50bd9) (w 0x140418b8ae30cf2 0x1f2c25f84c90ece 0x27721f8c7bf04ca 0x2b8a1f9c3690c7e))))))))) (q (q (q (q (q (q (q (q (w 0x282c3b387c50a02 0x11bc23a85fd0222 0x1e741c883f107e6 0x1f0c02787bf0f9a) (w 0x24fc2cb81ac87e3 0x20419f43f38c12 0x1f2c14081110ece 0xa063dd826513ae)) (q (w 0x18ac1d8839308b5 0x1f14140836906ae 0x114c3ce859307e6 0x1f343e183f10f76) (w 0x166a140c04f0f7e 0x2c4c1b487c5036a 0x4442648475136e 0x9a219fc26513ae))) (q (q (w 0x140431b878d0546 0x2041b14393862e 0x13e4134842b06a2 0x6f43c985c50cf2) (w 0x140418b83930f8a 0x1f2c1c8833f0ece 0x13c3df845304ca 0x16d411784628103)) (q (w 0xb842598661113a 0x18643258453142a 0xa8c2f582690c0e 0x1b9c1df8501062e) (w 0x18dc3ce87c10f76 0xc0c3968376845f 0x27d458984710e52 0x8bc3b381110992)))) (q (q (q (w 0xaac3e28637031e 0xa0404087bb0666 0x1edc3e3804f0f7e 0x275c3e087cb077e) (w 0x2063e682650f3a 0x2cc447c81bd0311 0x1b430689388313 0x12cc43e8749113a)) (q (w 0x6241a4834d0872 0x1d9c22987b70f8e 0x213c5b9825310ca 0x13c3df84c7095e) (w 0x1f12036c26513ae 0xd245d98439006a 0xd602787bf0c9a 0x6f40a0800907d1))) (q (q (w 0xd459888f90782 0x1ca45b982530f6e 0xd5c26384af109e 0x1efc250806d0f86) (w 0x1f1c13289d7009e 0x88c1f540098f3a 0x105c2fe8475003e 0x2be447c8b7f06d6)) (q (w 0x17bc25780090f76 0x131c1298b730942 0x1f1c040804f0f7e 0x275c3e587c10f6e) (w 0xefc22982650f3a 0x15dc1f987c48013 0x1fbc3ce85810f76 0xefc13287cb0012))))) (q (q (q (q (w 0x2d9c3f8826c8013 0x1d4041812d03fa 0x242cf87c104fe 0xd641ab8856803f) (w 0x1f9c0fe838f039a 0x20c2cf827f0192 0x29e40278009003e 0x13c1df401f8f82)) (q (w 0x1b62ed8968806b 0xd5402f84b314cd 0xdac23a81070012 0x12bc250806d11f2) (w 0x1edc427830916e6 0x131c00f87bb0f8e 0x1d63e080350f7e 0x1efa040c94d08e9))) (q (q (w 0x3263e080351736 0x9fc44f820d05e5 0x12cc47c874907da 0x1d9c2578b730942) (w 0xd2c064830b0612 0x2a742ba862b0a42 0x1ef403a856d13e2 0x1eec01a87bf0956)) (q (w 0x1f043db87c7003e 0x7e00482650f96 0xfa4221898f0dad 0x15ec1a740358416) (w 0xdc401e839e80eb 0x83c3a440c9806a 0x1f3400487c10966 0x16345194009803e)))) (q (q (q (w 0x57c004401f84fe 0x1efc4c1886e825b 0x1f34289804f122e 0x1d9a027c009025a) (w 0x143df84ed10a2 0x144c25f804f0f7a 0x4b43e682650f96 0xf8422e40098012)) (q (w 0x4b62068baa809f 0x57e40c84ad0ea5 0x6261918ae9064d 0x202407a84b90ea5) (w 0x1fcc3ae420d81fa 0x4c40788b58845f 0x1d4c25c880901fa 0x252132c8a305f2))) (q (q (w 0x17940044095836e 0x9b60708b0e84d3 0xa0634882b50f11 0x173c29085830ac5) (w 0x139428942b58c6e 0xcfe3bd80088667 0x297a1a5c43106f5 0x521a6c4e509de)) (q (w 0xb521b1c715169e 0xa3632a828d060a 0x2760a6809d05e5 0x19b20a6c31305e5) (w 0xa3c2af4313823e 0x131c1a48046851f 0x98c0bd8950808f 0x26446b80e482f7)))))) (q (q (q (q (q (w 0x240c501817a81cb 0x1fea1bdc7a302f7 0x14ec3fb838f8956 0x1ffc072837b0012) (w 0x1ff42ce87a3058a 0x2ada072c6470b22 0x2d94131821b0b6e 0x1934481852d12a2)) (q (w 0x226c072421b858e 0x20240ba880c81cb 0x213c2578b3082eb 0x964126437b809a) (w 0xc2412285c90382 0x704507824c8727 0xefe18482450b92 0x11721f5c0251239))) (q (q (w 0x1b7a1f8c65f1412 0xb2423282c10486 0x2ecc45843f3850e 0x13d43a543bf877e) (w 0x46458e43f58c72 0x10440b443fd81d6 0xa2c555440d82da 0x162c1c18a828517)) (q (w 0x107e175899c8823 0x205a21fc27b0b65 0x1d4222cc825000a 0x2c6223cc753000a) (w 0x203a25bca5f000a 0x2432268c81d000a 0xbcc4d044d383b6 0x2fa273c271108a)))) (q (q (q (w 0x12cc3a840bf834e 0x29f2293c4ab034f 0x8d40a8452d895e 0xfc20a8c8550a7e) (w 0x221f8c6fb01aa 0x6340c0452f92e2 0xbac07082a08303 0x8d42e14531831a)) (q (w 0x13062608966846b 0x39a29fc35f0021 0x2c9c004455b88a2 0xafc14782c28abf) (w 0x1764585428f818a 0x23e424882d48587 0x50a16ac3fb121a 0x287a0a1c0c505d2))) (q (q (w 0x75c4014491823a 0x38c0a141d79026 0x2c14004456381b6 0x15c600883388ad3) (w 0x165e22f862115b5 0x26d220dc41b0781 0x542b8459d86d2 0x34235825a8ae3)) (q (w 0x1b04198425b8a42 0xba421986608663 0x273c10882768867 0x25d2108c4eb0c0e) (w 0x18c42c4446b8c6a 0x27bc2d687648b13 0x16ae15985890f6a 0x2c9c30a825501fd))))) (q (q (q (q (w 0x2ac42d580090c52 0x16ae271822881ff 0x1ea22d8c2f90011 0xb1410885b38956) (w 0x189c3d286310722 0x3fc3d245c381ca 0x3fe31887a712da 0x3fe07f85c31165)) (q (w 0x170e3a384b30f51 0x3fc3da85ad1541 0x8a22e1c7a90b86 0x1d9411589171472) (w 0x14ec43980088b9b 0x3fc3da830b0566 0x170c2e689fb0f4e 0x1eb426d8a008a77))) (q (q (w 0x245c11445d9858a 0x22cc4c4827709c6 0xe442ec87a70c6a 0x170c16280ff0f6a) (w 0x3fe072853b0f4a 0x1ec417082b30fe9 0x242d6874701c2 0x1e9407f8765134a)) (q (w 0x262413b40ff8a76 0xb1431a88b309da 0x170e56680088a77 0x19dc2ecc30108c9) (w 0x9ec10145db8c0e 0xe722f0c74701b2 0xd7402f87a31252 0x4a41248369067a)))) (q (q (q (w 0x1e9407b8ae708ba 0x8a407f87b30956 0x3dc12445ed820e 0x5f411086748c03) (w 0x3dc22f82490c0e 0xc045528639088e 0x179400485ed08ca 0x8a431c80ff0f66)) (q (w 0x17b61418b2e8443 0x178427d84f50441 0x8863da84b30e8e 0x1e7c3d189cd0389) (w 0x22c20e2c7af0566 0x1eb400483750866 0x12bc0e2859b0bca 0xda40da8303060e))) (q (q (w 0x11d458982bf0bf2 0x21c402484710982 0x1ebc3cf84c90222 0x180411441c58566) (w 0x1032238c2fd0a02 0x1cc1148709026e 0x3dc09482490fb2 0x7142388764881b)) (q (w 0x1d1c3da84ab0f4a 0x11c611087a70966 0xa1c45f83eb0535 0xbe617082f90012) (w 0xbe450a80f709cd 0x1b3c3d281c50eca 0x3fc3d982b30e8e 0x11c43d182210f4e))))))) (q (q (q (q (q (q (w 0xbe63da84b30956 0xdc406480750731 0x636d8001007a 0xbcc10983ef0451) (w 0x5bc18c809f0142 0xd400d87091566 0xf0407b840b0002 0x12fc262850b170a)) (q (w 0x12bc3d282fd05f2 0x11c43d184a10956 0x1e9c0e28765062e 0x1e7c25987470442) (w 0x3fc3d987af0566 0x2041aa40018f6a 0x75c004403586d6 0x109c1998228807b))) (q (q (w 0x43d489170a32 0x260c2e640018f6a 0x145a03ac0010f4e 0x25843b2830b173a) (w 0x20600080750862 0x213c000409f8b66 0x2043d484cf0616 0xdf424840a18002)) (q (w 0x1d1c559840c8193 0x213c18084b3171a 0x2843b280c9126e 0x1ea4331809f0f4a) (w 0x7161e680010102 0x1cc09d80d30e11 0x4a4114860b0c1a 0x3dc5598351148e)))) (q (q (q (w 0x25a0ebcb8d14ae 0xf1c49e86d105f6 0x12cc0eb8746812f 0x1d940e280810f52) (w 0x20604f87a50142 0x1e9a050c37d1669 0x24ba0e2c7a50046 0x2e7423f41d786ae)) (q (w 0x2414382bf020e 0x22443b288810616 0x88622382b30c76 0x12fc27588510f69) (w 0x232c22f8765139e 0x111c4d78989071a 0x18145ce827685f3 0x4d43da845f0616))) (q (q (w 0x4d622382f91312 0x1d9213bc0ff0f65 0x2b443a34135826a 0x35445480f7050e) (w 0x4d622982b3026a 0xbe62eb8b210ce9 0x221aac4c50779 0xa4c00440f581ea)) (q (w 0xdc60478b408527 0x4e40ab822702d1 0x2bc058804b04de 0x40407787090136) (w 0x12e047827306e2 0xd7a047c62b0929 0x161c01b409b81f6 0x237419b847c806f))))) (q (q (q (q (w 0x2be00a8011002e 0x22058c11f1499 0x217400441578336 0x89e15780088337) (w 0x22137c2ad0011 0xbdc004427385e2 0x3f607e8008855b 0x412154c2a90011)) (q (w 0x3ac0044105852e 0x3e607c800881d7 0x22157c6290011 0x18b400442f18c5e) (w 0x6860d0800885ef 0x2217fc29705fd 0x68c00442918522 0x6a60d480088347))) (q (q (w 0x6b20d5c1ab0011 0xa5c0d841ad852e 0x6ce14b81b28363 0x22152c2a50011) (w 0x24c4004435f933e 0xdf6401800886e3 0x221ccc2971395 0x3c400443bd8cf6)) (q (w 0xf1e41f800881e3 0x221f5caad0011 0x21b400443ef92a6 0x103644080088817) (w 0x22238cafb0011 0x21ec00444918a3e 0x142e48c8008892b 0x2228bc7850011)))) (q (q (q (w 0x79400443b98772 0x147e514800883cb 0x22210c4210011 0x168c004459b8df2) (w 0x95612a80088b47 0x220f4c1e90011 0x2b7c00442f585ea 0x175e4d280088b9b)) (q (w 0x13322f0cb3d0011 0x40c00444cd852e 0xc6e18d80088207 0x22169c2d30011) (w 0x624004420d841a 0x179634180088313 0x22132c2650011 0xff400440bf817e))) (q (q (w 0x165e2cb800887fb 0x220ebc29703ad 0x2ec4bb4009806e 0xb144074037888a) (w 0x60c47a4297902a 0x208c366884a888b 0x4240c581428c13 0x119448288bf1116)) (q (w 0xad615a881c8c37 0x18a65d782c904c9 0x2cda316c30b08c9 0xb84084810f07f6) (w 0x1dc4232866b109e 0x9fc2d683010652 0x83c22c864d11b2 0x207c1328287099a)))))) (q (q (q (q (q (w 0x137a317c6290fae 0x1934335884f07f6 0xc2c2eb87708c63 0x1f4432087368c67) (w 0x19c031806908ae 0x1fe42c0839f072e 0x18a43eb881f114a 0x76c404862f0f4e)) (q (w 0x18cc02686af03ce 0x207c1808309060a 0x145a031c8090fae 0x186c2d8820d0816) (w 0x1cdc2c0839b08ae 0x2bbc20a84370ff2 0x213c31884bf0a2a 0x128c25a847900c6))) (q (q (w 0x1f5c40f85090972 0x18bc3d386291012 0x79c0ed839e80c7 0xe6e07a859a872f) (w 0xf5434e83e70c05 0x1f8436486bf0c36 0xe6c21982e50ac6 0x1164314881f0572)) (q (w 0x197c32e82e100c6 0x6f440484b908f2 0xae631787a7036e 0x116415c84650735) (w 0x12e423c82e100c6 0x24141cd42b99012 0xb8425c84790572 0x18c22c86291012)))) (q (q (q (w 0xe6e13484588573 0x11542a943e780c6 0x6ec1f4837707aa 0x38c06d841912a2) (w 0xa1c4828ba7117e 0x1f5c40f82b907ce 0x18bc3d386291012 0xf5422a86028573)) (q (w 0x6ec0de86511676 0x10644a882c106ee 0xa1c45f80e301b6 0x20243eb881f07ce) (w 0x10f431787a70c52 0xc9a071c2b90602 0xc1c36343f987f2 0x1a2c34f81150606))) (q (q (w 0x1364209400b8016 0x22f433c8b010632 0xec087877109e6 0x8ec0524115820e) (w 0x1dc436a84f31242 0x207c06d8109117e 0x13343d38419020e 0xc041f380e3056e)) (q (w 0x18bc03184590572 0x2a052c8090c52 0x106408a80a50e7a 0x38c15b83e7099a) (w 0x18c22c82b90602 0x1f5c40f862f0f4e 0x137a052c6291012 0x61415040db8912))))) (q (q (q (q (w 0x456182854681c7 0x16f42fa83e10a81 0xe145438ae6856f 0x2e3407683368573) (w 0x2e3407683c48633 0x92444b86050572 0x926223842906a2 0xe1424182b10029)) (q (w 0x2b9c092896a8563 0x111c1b18319066a 0x4960768b8d0492 0x116c19a811f0561) (w 0x2e3407681250c0a 0xcd2092c249088e 0x18141b1845d06b2 0x924223812508be))) (q (q (w 0x1d2c065849c8563 0x2bac158801709c6 0x49422f86050c0e 0xc72065c4470492) (w 0x10c44b041258c9a 0x2c4c44984748493 0xaf42ff8a0a8563 0x1c3c1c28a808573)) (q (w 0x9fc2cf81fd0342 0x12020d0c08307fa 0x113c285860506f2 0xc6640681190526) (w 0x124418c83eb0e1d 0x6843d281bd065a 0x7620d0c89b102a 0xa0c10143199662)))) (q (q (q (w 0x1fdc2938b550e6a 0x203446b81a0863b 0x203c02981bd0502 0xb2c0e7831d0f1a) (w 0x13d427d880b1632 0x36425f84eb14ee 0x13d43394053902e 0x20520d0c6390cae)) (q (w 0x5ec297431d964a 0x5d4162880f039e 0x5d62338b250f4a 0x5ee3028615044d) (w 0xb02113c1bd0571 0x29120ddc1bb021e 0x164c29e42b98686 0x2b4a1a8c3530b7a))) (q (q (w 0xf7c2dd435980e6 0xde653a86b286c7 0x114c25580a51031 0xf8656b872087bf) (w 0x1034310844b0206 0x22bc053410381fa 0xf9e0bd855e814f 0x20742a689070f4d)) (q (w 0x1e9a1fec287058a 0xff440d86e5164a 0xff45928a0287fb 0x4c408380d50bca) (w 0x1e421fec00d1332 0xf9c4048b4b0686 0xac162881d014e 0x1e43d3802f005a)))))))) (q (q (q (q (q (q (q (w 0x126c40d807b0ff2 0x3f42cb40a787fa 0x1d4c1328993055e 0xabc2af86150336) (w 0x2ebc46b40a7814e 0x20740538b250f4e 0x126c411881b058a 0x60c49240a79046)) (q (w 0xd0e592882284cb 0x1ec41fec90f1049 0x1036053881904d2 0x62418a830f07f9) (w 0xab419f80a71032 0x86c40d4189881a 0x1f5c40f86470b22 0x29c40c82c5103a))) (q (q (w 0x20940c483430f4e 0x208c4048627119e 0x6260538819095a 0xa441fec8450651) (w 0x1036157819b0b62 0x98c14188690e6d 0x2092209c1bd0af2 0x280c209820310ca)) (q (w 0x3942d68771081a 0x29c40c82c5103a 0x1d4c41183430f4e 0xc441fe40a78312) (w 0x15dc15a8aec8313 0x29a15ac7a70c7a 0x2c6c2324311962e 0x624170833f0622)))) (q (q (q (w 0x6260538301062a 0xb24123824b1209 0x20940c488d8848f 0x3dc58787528497) (w 0xfe2188c0a701aa 0x6f406a816b020e 0xb8415a881d117e 0xc9c19182711092)) (q (w 0x29c3d382cb0312 0x2094134824b104a 0x92e149826e8313 0xf8215ac107168d) (w 0x16c414982a90356 0x57c17b80f50336 0x29c08180a51012 0x2ee40c683628207))) (q (q (w 0x6220afc1ff0b5e 0x13a4098419b8cc6 0x148c54a83ad0702 0xeb42c2855106ae) (w 0x2a542238357076a 0x164c0eb41ab8a46 0xf8c201857083af 0x18ac2cc88890762)) (q (w 0x2a54224861d06ae 0xfbc0eb81ab0a46 0xd445af41ab8dd2 0xefa0ebc6170cae) (w 0x314143804d1772 0xd0e25084af0c9a 0x4d21a8c7030ce9 0x56c06580010442))))) (q (q (q (q (w 0x32c0c387648197 0x10bc025407580ea 0x32e33180008097 0x1b647c857500d9) (w 0x118c1ae8361012d 0x10e401a89290c56 0x128403683ed16fe 0x1ebc05480810f46)) (q (w 0x94c5b980f70f3e 0x24dc3da84af109e 0xd603a87a908ce 0x24f436881070139) (w 0xfb41b5822908ea 0x2a604087a301ee 0x12c05484a100d9 0x94c5b9879f0f5e))) (q (q (w 0x1ea44278301095e 0x1ed404087a300ea 0x1d43d48467126e 0x1d1c06580350e56) (w 0x1d944328000806b 0x12cc03a87a9006a 0x290201ac0750f52 0xa1c14d8195006e)) (q (w 0x18ac3d584530566 0x1d1c07b844708be 0x26743fa80350f4e 0x1ea400084b30566) (w 0x2040be400180ea 0x1e9c223800105c2 0x12cc3a380f7006a 0x1ea2000c0750f52)))) (q (q (q (w 0x1e9c223807510fa 0x9dc00082f1006a 0x262421685aa8003 0x71401ac5190a26) (w 0x1e9404f85490f36 0x16cc07f87b30002 0x1e9a01bc0010f4a 0x43d28005006a)) (q (w 0xdc3d682c50f66 0x600087a50b66 0x18ec25f844d08f5 0x23e40ec40358706) (w 0xe3201bc4dd0616 0x12e31a846b0e2a 0x1b6510823d1059 0x12e16283cd0095))) (q (q (w 0x116482804508c9 0x1d640288631045 0x1ae3ee82c500d5 0x21ca040c443131d) (w 0x1994482409f8606 0x135c1ff40a98612 0x2562065c1e70b8e 0xa3400340ff8056)) (q (w 0x1fd447e80dd0296 0xa1c326804d0152 0x13451e400785d6 0x15fc0c041358612) (w 0x4c416988de838b 0x1d4a0f3c0fd0256 0x79408184b30b46 0x48a081c4ab1012)))))) (q (q (q (q (q (w 0x4ac56b815b01e2 0x2064106806303ce 0x18e05381890206 0x7f400041038772) (w 0x79e07c813083cb 0x16c40fec4b90ea9 0x202c0f3835f041b 0xf1c33b41e78206)) (q (w 0x6f401b422189d6 0x1d0c3b0897910a2 0x12d425184b90eb6 0x8ec2d88001175e) (w 0x5ec110835f067e 0xa3a01bc02d0636 0x1934185858104ce 0x1dbc40a87f70ea2))) (q (q (w 0xdc40b88110e6a 0xc6c0bd85b10442 0x41c02f802d06be 0x4095813115aa) (w 0x2c7c1f58baf0842 0x6c07c81e70a5e 0x6e0818063018a 0xde2d884b90031)) (q (w 0x1c3c01b8a970645 0x147c134871b0a3e 0x3ac2058470806f 0x40c00d80370e4a) (w 0xdc405820d00c6 0x6e08180630036 0xde2ba82cb044d 0x20a40008009104d)))) (q (q (q (w 0x262ba85810af6 0x3e6405820d0645 0x209a0bdc27f0001 0x1d5412a82f504ca) (w 0xaf414285ff0972 0x228c00082cb037a 0x20bc180832d0ff6 0x98c46141e78a5e)) (q (w 0x49c0c1805f03c2 0x7f408f80f505ea 0xcb43fd80090596 0x786405852f105e) (w 0x403881c902c5 0x3e40f3882903c2 0x20bc19687fb0012 0x12020b1c80b0a5e))) (q (q (w 0x18ec1c4856b0c3a 0xb2c53241e1823e 0x79e02f80710002 0x209c110c1a30001) (w 0x3541b48887006e 0x60c0f3812700ba 0xaa407a81fc806f 0x9740f08829006e)) (q (w 0x47c0b188eb04be 0x1fec00480f90602 0x202c297882f065a 0x83403181030036) (w 0x1462004c1031016 0x1c452584e30f1e 0x6c004811f025e 0x3f4293400980c6))))) (q (q (q (q (w 0x219440b401b81ea 0x2b541dc84ab0ede 0x12ac387401b8036 0x18c134801a806f) (w 0xab405f40098012 0xc8c14887c88037 0x3ac125405d8652 0x2fe259875e80c7)) (q (w 0x2312075c4ab1029 0x212a07cc119023e 0x211452741038216 0x2426385cd0522) (w 0x4aa085c84b0c9a 0x15f401141638112 0x78656b870b0e1e 0x2414981630b86))) (q (q (w 0x55c00081a90036 0x7842e682a9113e 0xaa4004800112be 0x55c13f889e82c7) (w 0xa4442241578552 0xbdc0d4826f113e 0x2e940ab82a902c6 0x55c00d829e82af)) (q (w 0x205408180088037 0x6e00d882f0216 0x40e40584c90edd 0x1dba085c9830ee5) (w 0x58e22c81579306 0x20520d4c467000a 0x119c0d481e18c12 0x9a42b485cd0012)))) (q (q (q (w 0x79e01b87248353 0x8c4f2898313cd 0x8340ab8030841b 0x79c03182f703c2) (w 0x2423385c315ae 0xaa401687b104d2 0x17602e856880c7 0xaa402e80630261)) (q (w 0x24085883080bb 0x12ac2e1815680c7 0x17444d801b00c6 0xc20f0c00904d2) (w 0xaa403181e11042 0x17444d801b0012 0xa440d4401b84d2 0xaa400d85d71692))) (q (q (w 0xf9c01681ae8037 0x6c15686470262 0xc424a88a0805b 0x1254152845e80bb) (w 0x240ab805c8353 0x1430441af855a 0xdf40d481af03c3 0x48c1de80cf007a)) (q (w 0xb400d800908ce 0xc9a01ec12b15ae 0xf43b1828302ce 0x9a440b403d8256) (w 0x212067c00902ae 0x48e09882d315ae 0x33c00282690c11 0x48c0048467005a))))))) (q (q (q (q (q (w 0xb62eb88a5007a 0x8cc01ec46703c1 0x33e0048273055a 0x48e3238acf07cd) (w 0x7bc0f5822f067d 0xcfa0abc2ad0346 0x272402e4167961a 0xab40048467077a)) (q (w 0x7c4193830f0602 0x4c4095815702ce 0x48c06782ad15ae 0xb40f4801b005a) (w 0x9cc15689be805b 0x2e6c5ae405d8036 0x9a400485b100c6 0xb600d802d00ba))) (q (q (w 0xb202ec1ab0ff5 0x9cc42283270602 0x2294455401b8036 0x1dbc08884db10c6) (w 0x3f400480050bae 0x3f4233839b0036 0x233a016c0090036 0x3f44568817055e)) (q (w 0x3d425c876080c7 0x9a400d802d00c6 0x12e44fe874280c7 0xaac40640cf8876) (w 0x2c9424d8001019e 0x3d400480e50bae 0xf2067c01b01fa 0x2406788ad0bae)))) (q (q (q (w 0x18c331802d0036 0x202c259889c805b 0x18e016801b01fa 0x3f407a852703f9) (w 0xb403180cf8036 0x212c0108022805b 0x2400280ce8043 0x1c6038800080c7)) (q (w 0x6c07a80631371 0x175c134816280c7 0x18c14b800908ce 0x33e016801b01fa) (w 0x227406784b31015 0x18e031801b01fa 0xb1440784b90eb1 0x3d407e802d00c6))) (q (q (w 0x16243ac401b8036 0x1e0a016c2c50972 0x280c4834063938a 0x83c067c2870002) (w 0x6c3b987550222 0xf4c03183170a26 0x10ec01684ab0972 0x2c94067402d81ca)) (q (w 0x1d842d6877f0222 0xb1400d88430972 0x19bc338402d805a 0x1d6c031c0cf0416) (w 0xb416280c50eb2 0x10ec59283450972 0x1de403140cf8036 0xd1406785ad0eee))))) (q (w 0x21fc21d82c5018a 0x394016801b164a 0x280c2988754805b 0x8442f188270406) (w 0x3941c886350036 0x2c9400086250c8e 0x29c25588b3058a 0x31c63d005a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1376296),(2,123703179010133),(3,21103948867121096018490955898089086994),(4,704564),(5,2150148363623434661911389267869700),(7,117658348609669),(8,119860593524869),(9,1013423726283423879),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,52),(15,140203236393129),(16,76775940166527386445865045),(17,66527433515093),(22,16710819925),(24,139649050722388),(25,116561655931021),(26,1040451924875878495),(27,954843394345042017),(28,5460488474887702487049),(30,9372063005857702142037),(31,299613528476490747999812820998),(32,1010197459362812227416389943362),(33,8295820001237428834930310368395317),(34,544969643530821639),(35,2576128493783278118354723858382920),(36,423386197487140871),(37,1121520016971981000),(38,69827108970541),(39,117112015790228),(40,122607224676495),(41,64987584998461984251478057),(42,14647097636781151133702),(44,743160464674299933),(45,140203236565127),(46,1031447474265129032),(49,17114800213),(53,981897982155620454),(54,4685968447862754123823),(55,1044945627757289607),(56,9195020328),(58,74961296923356459604623382),(59,1040453574143393942),(64,463918595274096659),(67,936861435589664925),(68,1116980128896811128),(71,8523427206229543993549),(73,8707800064226833440901),(74,3837174996401664630820),(75,8080390062947131588740),(76,15099961385),(77,14295867525),(78,57430950017113410491261069),(79,391845606932783135),(80,968387732828618887),(81,609136323133382041685091147919),(82,1013427578130604118),(83,14362280022),(84,572024226643877935),(85,1008924524165496928),(86,1040457422434017446),(87,8191336271657133768734),(88,1040449725718405255),(92,3099179117818564100100),(94,10404368998033204142103),(95,136349911810145),(96,544983389170999303),(97,8523427206779434082451),(98,67),(99,127008962699471),(100,118211393167519),(101,572013783364001862),(102,118211795378312),(104,1108007568553951367),(108,140202632470700),(109,262472306053440095837630251038),(111,9076843046387410395302),(113,2213861519564357312532),(114,2039880),(117,136353669906529),(120,14295392308),(124,1117010915222388856),(126,14295408692),(127,9002979499001288663173),(129,8265096195010676318292),(130,7822122130718134927413),(133,1008893186473197655),(138,2576128482901691196567571035996166),(144,74357461301979076927676551),(146,314467902622544037393637670943),(150,126457260597391),(153,36874525164759746403885085),(154,14905541235237561294901),(160,57181517570055),(161,32038784961277988551409668),(162,105014568091701),(163,846773490727403542),(166,105016045330589),(168,604184865318429917035959107732),(175,1639342703714410537),(178,436892599463444511),(181,66524010561558),(186,136903627800660),(188,9150598493085333971064),(189,1450024),(190,7859258841285797322900),(191,127008023060627),(192,64379137272142886611623977),(195,15101255839),(196,14362329174),(199,4990062091776314225717740522774533),(203,10773348923201055662084),(204,1148545463832297670),(205,17114513494),(208,140203706245335),(211,116558702321748),(213,15369674953),(214,774711505958502453),(216,1026913085091250229),(217,1026915284114505781),(221,252229069675159559),(223,14295474312),(226,64379026465577654787940393),(235,631425289133767313623323582560),(236,8523726910),(237,8523472967),(241,572008833883766822),(242,1044931881580167208),(254,123155772080213),(256,1148545462221480112),(257,17114202269),(258,1806001728584532012),(260,802216581217963555740656402436),(261,1787976885251268612),(265,12483674284),(267,468430990793498671),(268,9408825870374541697174),(269,314468810313190573574782885929),(271,30789882527764),(272,125905154768936),(273,572014334059495469),(274,1108009218089869462),(277,15101288607),(282,130307430383805),(283,436900846203306001),(290,30789681405967),(291,66527902998575),(292,123709488177311),(295,126455716831366),(296,74357535124984168784773257),(297,69825498636335),(300,468430989853859887),(301,4990047236500454996156602895630469),(304,86321663098964),(310,66526158168093),(316,11811676221),(320,69218567243288444632637478),(325,549493036447866899),(326,69823015378970),(330,7748474768760792842387),(331,116556286443604),(335,12617875615),(337,1148553159608090783),(339,468430992672546863),(341,463926292795433001),(344,70126220505419381507293206),(346,5571511255235857678386),(347,1044961021390094500),(348,3837377677628094783524),(353,1148544913673674942),(354,2040039),(360,314468810276252043934337310764),(362,1360496560095620893472743829360340005711888428),(364,14295793685),(365,1148553159339401373),(366,136905574121687),(367,1108003719927357575),(374,1098995421161267333),(375,9003056068993060544676),(376,16443416628),(377,12685000861),(379,16443547700),(380,9408965512754483560623),(382,1148538315798208669),(383,851282595698409525),(390,14462814841979846115358),(391,12819202207),(392,963887428245569589),(393,127008023134343),(396,314470019349641102605624557612),(398,116559574925396),(405,80273342496835),(407,14647138180724011745284),(408,2150183033198864486649485104529412),(409,17114603739),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,124804368744580),(417,314473343969504090470035685429),(420,69824827506767),(421,140203236532425),(422,9408852910117939150934),(423,11953940565911115702276),(424,1148555360443678892),(426,436896997912944672),(428,118210990080135),(430,1031444175731146949),(434,1026932878649892996),(435,1026937276964839556),(440,117112082825268),(443,262463237744544753136515039236),(444,551278538056528997677131735270465764425760),(445,2576165633193382517393647515222069),(447,127007486189734),(453,1148553161353314526),(454,1035941177416278150),(455,123158724780104),(457,4685941425712079978543),(458,15053020592441974685762),(459,572014332582895624),(460,103915594154037),(466,1062976521022120100),(467,1098995421160743045),(468,13503588686185123004494),(469,1031448023216472260),(475,1416245700833052628831042351110314079472173100),(476,14430150708),(480,15053020595190753755202),(482,112709740839044),(484,65894316409826376869265499),(485,113809252466820),(487,3837174991453258162181),(488,120406322233476),(490,224307217989731),(492,1144031413340717084),(493,57179772624966),(495,117655865049173),(500,1842008532686258180),(504,527395101570079256527558320169),(505,20106723626700437163608025727269748740),(506,140202431144086),(507,38387896246746154290192452),(512,3837386691973034164231),(515,140202162659535),(516,1108003719927685270),(520,1040449725382860933),(524,252230719546695721),(525,1010191111911868859714204352529),(527,69826236555293),(529,2066274051777483743252),(537,549469944421957677),(542,1556541),(543,127557107785901),(546,743124728398888989),(552,10847144930335722373139),(556,9371959417022582866041),(558,14295793812),(562,66524614664214),(566,134154714062996),(571,7859195713916340969522),(574,122060220711062),(581,17046528094),(582,32040297805993102333558828),(583,14757823148216879308818),(585,628947897159989211547749826710),(587,71335183677961896652873934),(588,711654512695975969),(589,2040037),(591,15053020599039514230850),(594,3837174995301750185989),(596,463926291520200745),(603,68010121097625910757654649),(608,53332421566486),(614,64685353471478738324987954),(616,8486515701484524347494),(617,38387490409355038364647468),(624,88859811129695350697410566),(627,97317450653844),(640,17114456223),(641,21103948867117166234777928460451258388),(659,14228357217),(660,6107619398),(661,4501496501875354517541),(662,38387490413872932180148268),(665,1044958822098583748),(669,1121520016703422623),(671,981901830580764805),(672,1062977070777794724),(675,2576128482901506729126833940480006),(677,4685945929314257789010),(681,6577340475),(682,4464607518428148318249),(684,77077211823232327721877545),(685,48854727042712331440351341125077999620),(686,117111478526085),(689,32039670441028920833007637),(690,8486403079601895841820),(697,55529364168745),(718,9408911461309530554439),(720,9150634525732254580777),(726,1302685),(727,32439351549988),(741,1648378493358686254),(744,1108012517295775942),(745,12752224431),(748,105011481059350),(749,77078097902020837603975190),(750,76775349870719781553152165),(752,86321730224180),(757,1148555359906750654),(758,936861432972189832),(759,8523595835),(765,846763051743084691),(768,117111747322013),(775,138003609215111),(783,1008892638194090080),(785,8523301065852391047300),(790,572023676686557206),(799,140203236565190),(802,311992928684890623010150793238),(803,2040040),(804,3837386691974577856580),(812,67625804152854),(813,11812511903),(819,314470321507367581710836760620),(822,1040449725516660871),(824,1783483732259881026),(828,140203706269886),(830,140203236565158),(831,1751936540138848260),(834,1787965337157812228),(835,9187541525778134745284),(836,1751958533056086060),(837,1823994134176776196),(839,31435797804513967284232230),(840,125907840344228),(841,9408956494009484279928),(844,3252501),(848,1112516666678870180),(850,3350811),(854,3318049),(855,32039670517597262464794668),(856,3219749),(857,2150175606767148711559750597574688),(858,1044947826982289544),(860,3252519),(861,1044952225297277064),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(869,3910970979345934680080),(873,47832917016595),(874,38085074311364760144543774),(877,3252549),(878,3318085),(880,1843407),(881,1071983720276877513),(885,14942268070955837972498),(886,14610298737421724516418),(887,14647120165776485146642),(889,55528894308372),(891,218259904036963),(894,3837359656632179826705),(895,262472305868963647901279993884),(897,17114325164),(898,80273342496875),(899,136904834859108),(901,1026900988382969956),(902,900800198816596040),(903,954843394345042004),(908,64987363763647084315574367),(909,1143994578694602878),(912,963850593599782998),(913,1035908187637710950),(914,1008886589873487968),(915,11812462749),(916,6308945939),(920,657604719426961424),(926,544982287713116165),(930,140203236532443),(934,3984965149812410720297),(949,711649014467035166),(965,981902929958609095),(966,140203236368585),(970,70126110207819738898407560),(971,1035953266741813289),(972,544991083806138388),(988,1026930674324283433),(1002,17613609731753707957505723451719188486),(1004,110511455912069),(1010,14295310469),(1012,11812569247),(1013,544983387828822047),(1014,572023678968438815),(1018,32989107363860),(1051,140204243140780),(1060,17114652849),(1062,463922444504809545),(1063,8523595838),(1064,8523595807),(1065,51682885672982),(1068,13503588675189469765710),(1069,108313439240333),(1071,69822545518633),(1072,3837386676579871277078),(1074,8523620383),(1075,136904768676053),(1077,140203706269907),(1081,391847256200224799),(1083,140202162692255),(1084,15101313231),(1087,69824827531295),(1089,51682885673030),(1093,66524010545172),(1095,1040449725517078678),(1096,1108009217821393055),(1098,968384434159108228),(1100,8486529217774857560160),(1103,103365905580191),(1106,1843401),(1107,136905774579798),(1112,262470492037476332793191841836),(1113,16712106199),(1116,17114202271),(1117,3911173669917139836969),(1119,66524480446484),(1120,1044947826982305928),(1122,1116972980930379896),(1123,1144037465621373086),(1125,123709488152735),(1126,68010305569533958764396671),(1127,17114800372),(1129,1144019321397502110),(1131,463926290714894377),(1133,959370085394522259),(1134,118207634505758),(1135,83021986971678),(1136,17114603735),(1137,110512261349512),(1138,110510986133649),(1139,17614380569785721819540063253036343300),(1140,1099008066954502308),(1143,9126993941),(1144,10537205893),(1145,8560320698775009263749),(1146,252230719546621981),(1149,3726494533608875917317),(1150,32989107363876),(1152,73753035317191153860919429),(1153,463926290513526825),(1154,34088618991654),(1155,463901551300517910),(1156,3800484189480675614761),(1157,12752126013),(1158,4095636594410358423596),(1160,56631627259945),(1161,127008694263967),(1162,584377824689800799288105926788),(1163,1843405),(1166,28412966872730374338822148),(1168,8191340761509711290518),(1171,959362389685543056),(1173,13490184327),(1174,463901551501844502),(1177,2150150837085292667578302660231172),(1181,9933226007),(1182,986391683158745236),(1184,74357424376962982666748052),(1185,1114135),(1187,999886538451083406),(1188,1108007568553975958),(1189,10067542025),(1191,14295302277),(1192,454896551471783977),(1194,1071984268556165296),(1195,14295400517),(1196,1098996520874180756),(1197,4058752127208774099017),(1198,130857454641328),(1201,4058752127208035762239),(1202,270248416993779732),(1206,16712122581),(1207,9408852905719624155286),(1209,1040455223410835663),(1212,571987941552021526),(1213,314470321470415540720478142508),(1217,8523538463),(1218,1108007568553976006),(1219,3099179116718851145732),(1220,15101255887),(1221,15101288663),(1222,15101173961),(1226,1008923424519667808),(1230,8523710524),(1233,1035937873579024425),(1235,95668787273879),(1236,1144032512986611838),(1237,391843957262589959),(1238,3726494533608875991045),(1240,846767450192248965),(1243,3800452665381654700063),(1246,2150187976797812961937824321626118),(1248,140204511650014),(1249,1148555360443285679),(1251,1843295),(1256,136353669906461),(1258,16577634437),(1261,51682885550111),(1263,1148547662855143593),(1265,9371972920119111884869),(1268,8412670170691841892436),(1269,17114603727),(1271,572004985190391839),(1273,17114202287),(1275,139650795937950),(1277,16711868629),(1279,954849990944653375),(1282,68914601461173289272934453),(1285,468430992672604201),(1286,69826371133471),(1290,140200350449823),(1291,47832514215955),(1292,7932996253789706584092),(1293,876604),(1297,3984965149810598518789),(1298,1026879545892315177),(1301,14429708424),(1302,1112523262674894996),(1303,3837377684772437008389),(1304,64078898002561989708546101),(1305,1148545463832150192),(1306,57181383270436),(1307,140203236507838),(1309,1148544913740849353),(1311,572024229395554336),(1318,1040449725718405270),(1321,1022374296796299300),(1322,1035945022283628572),(1323,14295793821),(1324,269902968788186869195566759980),(1326,9408947490108965724326),(1327,981902380337037398),(1333,1031444175731179726),(1334,85771571437584),(1335,1040449725382860936),(1337,3099219652963989602310),(1338,122408425186410819356295234),(1339,8228216247351033626654),(1343,8080520668436440973452),(1344,70126110207819738898301060),(1346,70126110207823587592184006),(1348,1040453574142902404),(1349,8523726942),(1350,923341288241266833),(1352,468429893161033801),(1354,116011966808201),(1356,9408947490108965724358),(1357,1076486768202145926),(1359,92919873962120),(1361,67102983763327300746215558),(1372,119860794826885),(1373,609136020496080754009288392838),(1374,544994385696464934),(1377,9039863975001919627396),(1378,1008893737839919200),(1379,7859258846230915129476),(1380,14429520007),(1381,544994385696727110),(1386,14429708436),(1390,32039412254148289580023812),(1393,9408879935014238273736),(1394,16712122597),(1395,1108003720128938134),(1399,15101313225),(1400,140200484135007),(1402,1108010317802823878),(1404,3837386689776091471913),(1406,140202632265903),(1407,9408884439714182586569),(1411,9408884439714182652111),(1415,66524010487828),(1416,67076786634805),(1417,423386197487042582),(1425,2576128491667288936085707345477676),(1426,2039977),(1429,15053020599039044452418),(1430,9076798001589674623108),(1432,314468809833471633322033012780),(1433,968356941871964223),(1435,166075409255384171247969878629070812626950),(1439,252559716987521837668862312452),(1441,12752109725),(1442,572013783632502857),(1446,9076766438458326548575),(1448,135803981824147),(1449,436900846270406673),(1450,436900845800644625),(1453,1765472083670319150),(1454,139648446742625),(1455,1008926177124515936),(1456,262470492037476332790507159556),(1460,1108005919286091926),(1461,1148544913942175945),(1462,9261373532570748764310),(1463,3726494533608876089364),(1465,69826371133527),(1466,1144032512785285246),(1474,119687567288493311217205314),(1478,14295834757),(1479,9076870068535266394151),(1482,14295474326),(1484,1008926177124515925),(1485,69825498636350),(1489,3726512549656854413353),(1491,56629010014249),(1495,15100870713),(1497,572024229798355023),(1500,7248240693),(1501,119989097659022580941733892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c41d89e30951 0x1894592800100c6 0x29c00d82c51166 0x3941c8863d005a) (w 0x262448b806a80c7 0xb1448488290096 0x2c9400083910036 0x39431e802d014e)) (q (w 0x1ae1858ba68097 0x1c1c413853b0eea 0x3941c8801b0096 0x191c31a8ae500c6) (w 0xb40538b250002 0x2016c4ab0c7a 0xb418e404b8556 0x5d405340638c7a))) (q (q (w 0x12a067c02d0c7a 0x39431e829700c6 0x2be2025c02d019e 0x126c40640638af2) (w 0x1dda016c02d0096 0x23d43ac89830b5a 0x29c3838287031a 0x44fd8647058e)) (q (w 0xb1431e801b164a 0x3dc22f404b805a 0xb44b686130c4e 0x12cc10d8756819f) (w 0x2c94000801b018a 0x29c5b985a70b22 0xb4323863d13f6 0x1c2a07ac0cf0096)))) (q (q (q (w 0x4c00a41238ae6 0x209a009c9170456 0x63415041578ae6 0x3540918013140a) (w 0x27541b2845f16a2 0x6c0ab8917175e 0xe44067862701ea 0x25b43098b250002)) (q (w 0x27ec05386470b22 0x4e072863d005a 0x4c17582ab0ead 0x191c00080a70b22) (w 0x6c59280cf13f6 0x12c072802d0c7a 0x12e07b846c8027 0x42c882ab1075))) (q (q (w 0x210c0728b250c8e 0x189c46782c50026 0xe9c4d440cf805a 0x4ba072c44704a2) (w 0x3944a740f59352 0x33c05388a710ce 0x189c46780130c7a 0x39407a82c5005a)) (q (w 0x33c05388a710ce 0xb431388cf0026 0x2009c2c50c7a 0x7e4000402d953e) (w 0x33e4718000814f 0x140a072c17f0c45 0x16d44ce8bb90532 0x20a431f88e91062))))) (q (q (q (q (w 0x20ac062836906de 0x63441381830592 0x28dc2ac882881eb 0x241418081151062) (w 0x19fc36c820903a6 0x11bc23984bf021a 0x634413862b01ea 0x202c41580c50316)) (q (w 0xb2414389ab0b02 0x241c1e7820a8247 0x25520abc0c5037a 0x18fc2e78ae31092) (w 0x14a425e41638b06 0x1b24380802307b6 0x1fac3b941679056 0x21241928a150602))) (q (q (w 0x68e2db874c82eb 0x11a41ee860307aa 0x19341b583a90082 0x20a40ba883102ce) (w 0xb84361871f02ae 0x23f42d7803f0d92 0x20ac062888b012a 0xa1c20c89ab0b02)) (q (w 0x58c41840418592 0x20a40e98905022a 0x3d436c8a0b0412 0x17f4221862b0cfe) (w 0x62c0c68123104e 0x8c40589ab0082 0xa1c41580c508ce 0x1062c083910592)))) (q (q (q (w 0x31c2c1895d16bd 0x1dcc084814681eb 0x1a2434b8a1501ce 0x20ac2d782b905d6) (w 0xb841438b6f031a 0x63c04a841912a2 0x20bc2c082c9050e 0x2702073c18d058a)) (q (w 0x48e27d8b070c2e 0x7c2c683e316be 0x173c0d0884913be 0x12144d3856a803f) (w 0x270443583150c2e 0x173c27d8387146e 0x39c00441478c6e 0x209c23380010c6e))) (q (q (w 0x1e343fd884901ea 0x68400f814716be 0x1fac00d40098b9e 0x1dcc18082c5105e) (w 0x7e0048819062e 0x160c0b18aff03ad 0x19d430b86070012 0x39e2e78637003e)) (q (w 0xc8207ac1111625 0xf0c20285f1046a 0x173c00f8a371092 0x22e428240e781ce) (w 0x195c51b884901ce 0x173c31b801f0cea 0xe0c57a40098012 0x2d7a00fc6371476)))))) (q (q (q (q (q (w 0x8e2073c4fd09ee 0x9405c414784f6 0xccc11589f68173 0x59e2cf800082af) (w 0x39a0bac4eb0699 0x40429f40e789da 0x23e1e1808e8203 0x174a0c7c42f0bd9)) (q (w 0xc544e141a9862a 0x74e2d28a58835f 0x1b204ec14d0139 0xb1c45d406d8482) (w 0x78624383c883af 0x24ca065c3750195 0x15d433341e78316 0x2e062800a83d3))) (q (q (w 0x10a0f5c3bb05a1 0xfc40c040438592 0x7c613a800083df 0x20cec19d0001) (w 0x9f400041f984d6 0x8362ca80008413 0x2107c5870001 0x163c00042118b1a)) (q (w 0x7b60f680008437 0x203fc07f0001 0x1e400040838106 0x71e0e3800080f3) (w 0x20e4c1c90001 0x694000419f833e 0x1f603e8000834b 0x20fac1f50001)))) (q (q (q (w 0x7ec00041f383e6 0x60fb800083f7 0x6b20e5c1cf0395 0x73c0d841ad839e) (w 0x2160e780848363 0x1c6a0e7c5a705a9 0x2cb4083817512f2 0xf1419c83370902)) (q (w 0x41c38c41f788ce 0x6a113c97910a2 0x18e4240810702d6 0xcdc3b582270e36) (w 0x39a114c3cb0672 0x8a40ad80af0956 0xf441e282cb037a 0x1aca057c7230796))) (q (q (w 0x5741818161060e 0xa1c5d3816b0832 0x1c3a0aec1bd0596 0x164446280af815e) (w 0x5862c9820d0b06 0xf1419b88cb1731 0x832114c3cb07a2 0x8be2c888c50596)) (q (w 0x12cc00c80f708c1 0x1c6a119c339066a 0x1dac0fb82270c72 0xcdc11987251196) (w 0x58431585930796 0x160c39181bd045e 0x18ac1194161841a 0x232c5af82290e1e))))) (q (q (q (q (w 0xf2c1e883c5066e 0x8842a141f78ed6 0x189416e422185ee 0x11ea114c8c5044f) (w 0x8be233863902ea 0x150c118c2310359 0x2ba119c6250d0e 0x23142a483910c56)) (q (w 0xcd40b0801b0466 0x8c429e40af8676 0x6c05782318a86 0x2be19d833502c2) (w 0x1c6c2e28b4d1515 0x2bc391863f0ac2 0xcec00d82310c0a 0x2be0b08337066a))) (q (q (w 0x11f2119c30b03ed 0x213c25f8465020e 0x58411083370466 0x8ce057833b066a) (w 0x7ea11ac17b03f5 0x1204083816b036a 0x2d54398820900fe 0x88431c8b2d097e)) (q (w 0x8bc5af833b066a 0xce40b081f7015e 0xcdc1e283cb07a2 0xf2c1e88b2d0a0e) (w 0x231428481f702b6 0x1c8a0fbc161044e 0x18e431d871b0686 0x1c1429e85b503ee)))) (q (q (q (w 0x231419d83350442 0xda0fbc161044e 0x1c6a0fbc1f70c56 0xce419b8233045e) (w 0x5841144227878a 0xcec16482208453 0x8861148161066a 0x884117c2cd0035)) (q (w 0x14cc5cc42218452 0xf441e28337066a 0x18ac38781610796 0x8cc057870c8467) (w 0xcd419d801b0462 0x89c392423382c2 0x8cc110822903ee 0x88604183b083ef))) (q (q (w 0x58411981f70e1a 0x8820b0c337066a 0xcd438681f782ce 0xa9c3354227866e) (w 0x18ac2a142298b92 0x12ac392420d841a 0x15d4385870d0756 0x1c3c19b83350ade)) (q (w 0x8e631b8a988467 0x6ac1b881b103ed 0x6c60d882268477 0x58439082330045) (w 0x8ec38783910362 0x6c19a8339066e 0xcec19b82390e46 0x16fc2ef83508363))))))) (q (q (q (q (q (q (w 0x150435083af0c0e 0x15dc38580830a86 0x1c8c19a856d0ade 0x6c419d83370472) (w 0x89c0eb870a8363 0x6c4011872102c2 0x1c8c1c887050036 0x58619d83370472)) (q (w 0x1c2c1b8891103ed 0x1c8c0b0870f0356 0xce419d83350472 0x5ec1014161866e) (w 0x89e17580190363 0x193c45889570c91 0x1c1419586030aa6 0x8ce2ba851d1522))) (q (q (w 0x8e605d84b3130d 0x8e406a81930465 0x100445f88fd032a 0x15d428e82c9050e) (w 0x7042ab423388a6 0x24441138233048e 0x1c940b0870d0aea 0xe7a0b0c01b0a3a)) (q (w 0xb5c17f4227883a 0x295c11cc329064e 0x8340cf817b0477 0x2e52106c33b066a) (w 0x664391423d91be 0x66619b833b02c2 0x90619a860508c5 0x2dcc3348b4d0e41)))) (q (q (q (w 0xcec12085610b8a 0x90632683370672 0xcac17281e11161 0xf2c1e283350e0a) (w 0x15ec54882290446 0x1c6c3268bb30a3a 0x1424106870b02c2 0x1c6c32682290466)) (q (w 0x1424391851d02c2 0x586106870b0af6 0x12cc00c80f70481 0x58410881990e36) (w 0x586284820d0e16 0x73a0ccc3010fd5 0x76405484bb03d2 0xa1c164864d109e))) (q (q (w 0x6643b583170e36 0x66618082eb0656 0x27dc0ba86391309 0x8540cc87211196) (w 0x640bd823b064e 0x1c340b0872514ae 0xcd419b83c503ee 0x5d653a83a882c3)) (q (w 0x7140ccc65f03dd 0x1c2a0e2c161059a 0x1c840b081c5015e 0x1c2c16c8b6e815f) (w 0xcd4057870d0356 0x2be1438161059a 0x160438581ab0e19 0x58405781c58afa))))) (q (q (q (q (w 0x108c0c588e6815f 0xbac06a82a1053a 0xdbc52b801908c2 0x8c42c187230672) (w 0xcac0d5862b0e1a 0xb3419d83350e0a 0x2be0578161038a 0x5840e282cd0301)) (q (w 0x6417580af0e16 0x72a00cc33514ae 0x6400d40af84ae 0x1c6a01bc0370033) (w 0x1c6a0b0c8cd09d6 0x11f431c81070c5a 0x232c3b58161165a 0xf2c01b8725096e))) (q (q (w 0x6c19b83c507a2 0x4c46240198032 0x18ac2a240198032 0x15ac0e58210806f) (w 0x27042e786170ac2 0x7160fc821282c3 0x253a0e5c2c90035 0x1c409741cf80f2)) (q (w 0xa74012819683c3 0x1afc17282890b5e 0x1c456441978d62 0x836076801883ef) (w 0x552111c1070c59 0x45c00c422985c2 0x20c09842338236 0x2444414423b81ee)))) (q (q (q (w 0x6ac413823b0012 0x4f609e82948477 0x1e2c5af84fb08f9 0x2654098424187ea) (w 0x10fc08f82408497 0x243818315039a 0x23041c281cc8483 0xe6406c84f516be)) (q (w 0x7941208321045a 0x20c0b3820103f6 0x8060bd80090036 0x2b9a0e6c2df0399) (w 0x69447942419576 0x2562128c20f0a42 0x20c097425586c2 0x11743f28ac284af))) (q (q (w 0x1dca12ec8c708be 0x4b40b742238446 0x17740d6416f88fa 0x92e495824a84bf) (w 0x9961a985930d69 0x3fa120c4470481 0x1c430f402f805e 0x29a07fc12b025e)) (q (w 0x2b140d281e5049e 0x20c12540a78236 0x20bc011880b0ff6 0x258c0ec411b8026) (w 0x13408d836f03d2 0x4c417810b0592 0x19c3fd410b8036 0x4540d5868b03ba)))))) (q (q (q (q (q (w 0x2e9c50b8827026a 0xb340de88d70282 0x8c405801b0216 0x4c417882b0fb6) (w 0x12e42f087548217 0x12d406583c10086 0x20c41587db0946 0x1fec0d5880b0aee)) (q (w 0x20bc08588990aea 0x1dcc05385490026 0x15dc041856d10fe 0x15d43fd81ab1016) (w 0x4c417810b1132 0x1b4c59b40438a92 0x19342f7830505ca 0x10441740a7850e))) (q (q (w 0x28c0b4410b8026 0x54430a830f0426 0x112c09b813d01a6 0x3dc09380710e4a) (w 0x1adc22880070eaa 0x83c1288197158a 0x1f6c02680a90216 0x260c3b9864d1056)) (q (w 0x4c41784670396 0x10c41485210a4a 0x202c0d587fb0c56 0x29c24640078036) (w 0x13405480c11622 0x1c21d83490036 0x193441587db0a4a 0x4c41781cb0086)))) (q (q (q (w 0x1fec0838256800f 0x72c2be857b09c2 0x6541a385388147 0x1dcc08d84510d16) (w 0x1f6c00388271306 0x1b0c35c86c70086 0x20ac32681cb0152 0x29e009882f009a)) (q (w 0x288c51a8b231239 0xbac0538799031a 0x1b0c35c80a3133a 0x134415864d0152) (w 0x1c41382870fb6 0x4c41780430396 0x16dc59183a8814f 0x306364871f0c9a))) (q (q (w 0x4e404881c5063d 0x8a40ac87250602 0x1144d580f711b6 0x202c05387550076) (w 0x267435782e105d6 0x209c3b9882b0182 0x2a4143804d000e 0x260c02187db0c9a)) (q (w 0x246009882f0396 0x28c47d8195145d 0x17f423a81130416 0x2441a484d703b6) (w 0x209c41586c30d72 0x2a4143804d000e 0x20bc3ed81cb0c9a 0x2cda003c0430026))))) (q (q (q (q (w 0xb9426b86d3008a 0xa1c00385ef060a 0x72c326882b0fb6 0x1e00d8013105e) (w 0x10e00380091061 0x9e01480271115 0x79a014c6bf0619 0x24644587f505ca)) (q (w 0x1fea051c2e512c9 0x244441381ab0082 0x6c2bb80231016 0x4c41780431052) (w 0x258c57884748083 0x1c41882bf0602 0x4c41782870396 0x10c414836f0036))) (q (q (w 0x3060bd88b8814f 0x5ec405820303f9 0x4c41788990356 0x10402180071062) (w 0x72c14384448217 0x5ec0b3875503ca 0x42c011880b0476 0x4c41787fb0106)) (q (w 0x10400d80071062 0x1dcc08880a68217 0x10400388310182 0x10c414810b0aea) (w 0x14d2003c013105e 0x172020c5b90326 0x10e41488990aea 0x1b2a02ec0071031)))) (q (q (q (w 0xddc34781dd00c2 0xb9c171803f01ae 0x15cc0c68b6f012a 0xb2030c287135a) (w 0xb044968079036a 0x6c14381070156 0x8040fb8240805b 0x209c1798573014f)) (q (w 0x117c303862b035e 0xb8431c8009088e 0x9c44f940c18036 0x202c070875505e6) (w 0x3540c1802d0182 0x72c14388bf0536 0x6c17080091052 0x30631c82da805b))) (q (q (w 0x2c0c583cf1115 0x6f45d384190017 0x42408782c9050e 0x3043b981b101c3) (w 0x119c00488291056 0x1dcc07080a68183 0x1d54136880b10ee 0x20a441581070182)) (q (w 0x29e31c84670012 0x24b4180817b0641 0x20a416480a708ca 0xb6016801b0012) (w 0x3640bd819d0001 0x6ca000c07d02ce 0x12fc031407d845a 0x13244ed40638ab2)))))))) (q (q (q (q (q (q (q (w 0x18e1b78062814f 0x17ca060c317146d 0x6a2070c5d5080e 0xb2447e410b8732) (w 0x8440e380de8237 0x5400b801881bf 0x18141c540118022 0x5e3f5876e802b)) (q (w 0xbfc0ab89eb0021 0xca4193891705ae 0x4e60bd801b0406 0x4f648b83330021) (w 0x28cc4ae84270021 0x173c3a2821102f6 0x15ac02b896e82a3 0x173c435863702c2))) (q (q (w 0x15e27589c10c2e 0x4421685c10be1 0x4202bc057070e 0x26244c58157922e) (w 0x8ac278801082b3 0x7d4469832682c3 0x584108817b0652 0xe920b4c513122e)) (q (w 0x5aa0cac19f0b7e 0x13bc09e419d836a 0x13bc2728010834b 0x620d4c98d15de) (w 0x11ea038c07100f2 0x19e430c860f1536 0x420d7c6390cee 0x70c43041b38546)))) (q (q (q (w 0xb20e1c373021e 0x12ac41487fb0aea 0x72e2df8914838b 0x2d820e2c8e10389) (w 0x2c3c25080dd01ae 0x5c40e181650962 0x80c45c87510ede 0x5ec2ba87d31022)) (q (w 0x202c3fb880f0592 0x596470801b038a 0x1c10184b30ac9 0x5940cd802302f6) (w 0x1dbc08189da8387 0x5ec3fb836f1172 0x5940e1880f1012 0x22e418080168207))) (q (q (w 0x2940bd8005064e 0x5e00d81650206 0x2d0a081c209063d 0xb020b2c32703f2) (w 0x60c0da888b11de 0xb2404181e503f6 0x5c0bd8167050e 0xd6c07240178036)) (q (w 0xe0c10d80830442 0x1c2056c0ad0392 0x42072c131022e 0x48e2e781a10246) (w 0x54400b84ab0011 0x71c0fd4009802e 0x48a0e1c21103f2 0x5ec2e7821112ba))))) (q (q (q (q (w 0x5ac130893a8247 0x69a0e2c1b50392 0x24405817b0406 0x19da004c01702a2) (w 0xc04083836916da 0x18e45d3892d0ab2 0xa1c04a803e838f 0x424005403f8596)) (q (w 0x6ec5d3892d037a 0x242005c2870596 0xb3414389ab130e 0x806252809083fb) (w 0xc940e882e10235 0x1fac088830102d6 0xb440c41d184c6 0x2dac02e42218046))) (q (q (w 0x15f441487fb104e 0x88400485770b02 0x23840cd42218956 0x2ba110c221000a) (w 0x106202dc67d00b6 0x158c44540af850e 0xb2c48281d511fa 0x6ca0eac577107a)) (q (w 0x15a0d9c3170a02 0x36410385cf0e8a 0x24c0d6405789d6 0x2c53b81c68127) (w 0x15dc11788110036 0x198c029821508ce 0x84a06cc2210012 0xfc09f818305de)))) (q (q (q (w 0x2bf40b686050c22 0x86427c82a30ea2 0x164c3b785010022 0x203408381110502) (w 0x2e9c0eb892d0602 0x8bc3e988110036 0x240de85770442 0x202403181410fee)) (q (w 0x8bc407857701b2 0xe72031c2210012 0x50c00e8369004e 0x4242b987990ad6) (w 0x1194406876f036a 0x16c18b87f7120a 0x19e400f86170602 0x2411788111382))) (q (q (w 0x88400d85cf0c6e 0x2d542178734803b 0x1e342e087f70be2 0x12fc53b84fb0022) (w 0x173c0d088490cc6 0x7402d87b881b3 0x14c06c8679003e 0x173c40580090cc6)) (q (w 0x28c200ec22100c6 0x22c200fc301062e 0x1414260824307da 0x4443f5809f01ea) (w 0x2032029c4bf02b6 0xb843c6857302c6 0x21242808a150022 0x14c3b740d98036)))))) (q (q (q (q (q (w 0x195c05784af01b2 0x6c00f8a370bd6 0x2411787d31022 0x202403185cf1016) (w 0x15ca00ec221003a 0x202400d801f1216 0x212402b8163101a 0x8bc00e80630696)) (q (w 0x1762004c0090442 0x18e40d7847f020e 0x4c200ec009088e 0x3440788019005e) (w 0xbc4223863901fa 0xbe4a78018803f 0x73400081191129 0x81c00e894908f6))) (q (q (w 0x242238639106e 0x6004801f0246 0x760ff81d31771 0x38200fc62b04a9) (w 0x117a029c38d0b42 0x9ec02985cf002a 0x6407d801f106e 0x261423f80d10232)) (q (w 0x2422386390c7a 0x176c17640018002 0x34408381190032 0x111c31c80011292) (w 0x10c01640018012 0x6000801a802b 0xba029c0fb0031 0xbe24c807f019a)))) (q (q (q (w 0x90408580510165 0x105453681f700fe 0x5ec25f86390a22 0x7dc01740518246) (w 0x6c41c88b5500a2 0x1d0a017c4bf09fe 0x6c401780518966 0xbe00084ff0012)) (q (w 0x427580150011 0x2200ac123005e 0xbca00ac0150772 0x5f41f2860705f2) (w 0xbe07b845d08be 0x6dc48283070e85 0x1c440af80af0d66 0x18e4017875b0d82))) (q (q (w 0xf5c27f8009088e 0xe4427d84f50022 0x144420b84150966 0x12fc00a82cd0942) (w 0xba02bc0c50002 0x7ba017c0f7009e 0x23c2f887570b6a 0x1d6c0ae87590b9e)) (q (w 0x1604166800902e2 0x1264217828300a2 0x242238639005e 0x13ec27a801109fe) (w 0x15c00a83910002 0x13e00483b9018a 0x13c00a85810059 0x1aea00ac00109d6))))) (q (q (q (q (w 0x1d3a027c1670106 0x80c02780518966 0x13ec27a80110012 0x15e0bd80150002) (w 0x18e4d1808f0f71 0x111c31c802f00a1 0x427d84f50022 0x2a017c009002a)) (q (w 0x1dd44198051815e 0x2ce16681811436 0xbac3ab89110eb1 0x6ac300878d0166) (w 0x15c27f8467005e 0x427d84f50022 0x1e343cb402f8012 0x2401780630356))) (q (q (w 0x427d84f50022 0xbe00483b900ae 0x54017804f0ff5 0x13ec27a801109d6) (w 0xb200ac0090002 0xb600084eb005e 0x15f4021808f104d 0x442758009005a)) (q (w 0xbc00084fb09ea 0x12ac40b4001802a 0xa32016c001002b 0x22c423280bd05ca) (w 0xf040548b310d4a 0x12bc32682c9009a 0x52426584c3099e 0x49a017c811018a)))) (q (q (q (w 0xc045998103029e 0x82405a808b109e 0x105420e873500fe 0xb4255802f0a22) (w 0xbe25587f6805b 0x8d2016c527005a 0x203c02f8211038a 0x134545897b073e)) (q (w 0x12bc250837b03b6 0x2044287850d0bde 0xb400088170fa6 0xb629384ab0fee) (w 0x67c0a380330a81 0x78a019c89f0b7e 0x283418585c5171e 0x5ec13c404f899e))) (q (q (w 0xce179803280af 0x18ec29080df02f6 0x13c3b781a7101e 0x203c31d85210592) (w 0x205c3fb89e90aea 0x4016856d0956 0xdb42fb8554805b 0xfda027cbb30b8e)) (q (w 0x62c0e986dd069e 0x57c2d78ba30e26 0x7fc1448bb905ca 0x18e25084af0c9a) (w 0xd4c34880870125 0x22e08e80fe810f 0x38a047c4ab101d 0x2740a9409385d2))))))) (q (q (q (q (q (q (w 0x276077813711b6 0x4c4095811900e1 0x2e3407c8a4c8167 0x15fc1708180816b) (w 0x210405a880502fa 0x20e405982c70952 0x117c22e862b067a 0x20543af844701ee)) (q (w 0x2d641784ab0966 0x2f60fb81cf0419 0x2d600981590169 0x33617282e90d85) (w 0x1c2068cb690021 0x4740978ad501da 0x7e07d801e81b3 0x97a070c2eb0ae5))) (q (q (w 0x164c132869100f6 0x7c4179829e81c7 0x1c2077c72703f2 0x3c6097812b01d2) (w 0x3e608781090d09 0xf0c2e884251509 0x1b40ef40fd8b16 0x3ec044406d8372)) (q (w 0x1d207dc12f0262 0x40e05a8823098e 0x70c0f282f31361 0x212c08188410422) (w 0x1d7c07b81270112 0x40e0bd88b90966 0x118c0a982fb10b5 0x183409b844b11b6)))) (q (q (q (w 0x112c08b813701a6 0x3dc081807100fe 0x34e07584b30ebe 0xbcc0e485fb1189) (w 0x8440e181fb001e 0x13240bd80751082 0x208c07b81270efa 0x40e2648b54801f)) (q (w 0x1cfc03f800f01d5 0x1df4259875f0206 0x2d4411880501a6 0x214c07d8814801f) (w 0x34e45c884b098e 0x2fc0df88531029 0x20c069877d0992 0x2d4411817b001e))) (q (q (w 0x20545ca875e801f 0x6ac40a40d38966 0x30442540eb9072 0x2fa060c4bf098e) (w 0x260c42540fb8b5a 0x208c07d877d0207 0x132403a410b816a 0x2fa03ac0b51046)) (q (w 0x210405fc8490406 0x3ec3be810b00ea 0x2d4081882280eb 0x12e448180ea8207) (w 0x16b445c875f04c6 0x1df4060884100ea 0x208c263884b0992 0x26dc4114075816a))))) (q (q (q (q (w 0x2fc42082c7016a 0x1d407d877d0206 0x28b412d400f801e 0xd7203ac62b06c2) (w 0x18ac03a8231012e 0x12ac06940758a42 0x17bc0f3829a817f 0x30614382c7021a)) (q (w 0x3e0078107017d 0x14a05fc4e71429 0x34e098805381da 0x3ae0f080530255) (w 0x125a044c1cf0112 0x116c30e803703da 0x2b1c28c40378c56 0x3dc02581310c16))) (q (q (w 0xf2076c82f039e 0xd7401b403d8362 0x146419986e10bce 0x27dc04489d0806f) (w 0xc9c16b82ff0ebe 0x20bc09c817b0652 0xf440a4089801e 0x208c04480ed01de)) (q (w 0xf6007882f016a 0x1df2044c2b70395 0x245c289817913de 0xf404c80b51046) (w 0x144a01ec00f105e 0x3c41789170d26 0x3e009803d1096 0x3c2009c1ab1065)))) (q (q (q (w 0x21e4008403d81ca 0x26648b822b02c2 0x2d640381ab1075 0xa1c14e8a7311f9) (w 0x1bb45dd839c81cb 0x12ac41840ed8662 0x3be0078009102e 0xea42e584c30631)) (q (w 0x3ee32684af147e 0x1bbc24783bb10b1 0x169c5b9882a8207 0x1dc4000877e8217) (w 0x20640008830821f 0x76c1a08174822f 0x107432682270742 0x22fc10e888a8247))) (q (q (w 0x2ec081412b801e 0x1b0c10286f70c06 0x114c0ca8213059e 0xafc02280b88177) (w 0xb2414383050b5e 0x171c1ca4137801e 0x50e026800e827f 0x32c16481e90631)) (q (w 0x15d45a2836f07b6 0xfec42640cb801e 0x17dc2fc8add12b6 0x434219819107b6) (w 0xb240a0812b0236 0x3c2ba836f050e 0x1964219411b85d2 0x46e1b782870236)))))) (q (q (q (q (q (w 0x3ec0bb80690245 0x1afc36386a90e2e 0x12cc062885f10ca 0x1604166818d0b5e) (w 0xb340314123801e 0xb0a031c00f0b02 0x2cfa02dcae300b6 0x4ae0078905008a)) (q (w 0x206a0a3c52b0535 0x202a0a4c83b0002 0x43a940438086 0x2440b414f8ec2) (w 0x5762578b2a82a7 0x8e20afc8a500b9 0x18ac0ca817b0096 0x2d6a0b0c0a50097))) (q (q (w 0x59e0ec819709ba 0x2ac5878b950ea9 0x148406f82510176 0x65c38b82870c76) (w 0x134292864d0152 0x3c164882b022e 0x1c447880188157 0x2ee0788119023e)) (q (w 0x73c194807d02d1 0x66c052807d82f6 0x5a6007805d103a 0x1bac09a416d82b2) (w 0x35c0a3812b094e 0xbac25c89ad083e 0xa1c41580c5161e 0x45c164864d0152)))) (q (q (q (w 0x22c111412b801e 0x4ac3aa800f01fe 0x5b4413800f022e 0x73c5ba408b82d2) (w 0x47411140bd817a 0x58400740ff801e 0x2142095c08b103a 0x50c32680a902ce)) (q (w 0x56409541358616 0x12e401987548257 0x2ac09a880b0ee6 0x45c29280df02f6) (w 0x2b4290820f1056 0x174414863b0592 0xce095800f0116 0xcc331807d000d))) (q (q (w 0xc9c0a281f48117 0x260c0bd876f0cb6 0x14164808b0422 0x22e0078033000e) (w 0x140a9815100f9 0xcc003808b001e 0x792025c04b00fb 0x196c3f4808900f2)) (q (w 0x260c3b788a502f6 0x83c0258009102e 0xcc003800500fa 0x4e4421404b801e) (w 0x3ac11987771306 0x1c02584d1039e 0x1e007803308ce 0x12e14d80b90539))))) (q (q (q (q (w 0x1a03bc44700ed 0x62203ec5490966 0x1f40a740898176 0x67203ec00f0112) (w 0x82409381f3020e 0x156a03fc00f00fe 0x12a045c6990d72 0xa1c00782c90226)) (q (w 0x94024891c8157 0xb24143829d0536 0x12bc5c240b9801e 0x286c012808b0172) (w 0xb24062829b053a 0x1c00784b3050e 0x107403283a08117 0x21cc4de816a80cb))) (q (q (w 0x37e00782c90222 0x37a089c17b0651 0xa1c16484c90092 0x44a024c00f000e) (w 0x114c03e808b05c2 0x250c322407d8a92 0x3c14382c90092 0x1240df875a8093)) (q (w 0x12cc04582e905ca 0x1260418453000e 0x12cc42780570171 0x24ac0694057898e) (w 0x1f422980568117 0x8f2069c549000e 0x7ea03cc0d300f2 0x114c0078079038a)))) (q (q (q (w 0x1d0a03cc17b0422 0x219403c875301b2 0x34c03e8549000e 0x1e62a480070966) (w 0x1c00780090029 0x220a03ec0790a92 0x2dcc02b85ef09a6 0x2a40268007098e)) (q (w 0x2a600782c90c9a 0x3c401e80f311bd 0x219405484cd0ee2 0x1c00782870592) (w 0xf603e80790a92 0x86c1c187950261 0xf401680ad0106 0x3c03c8549000e))) (q (q (w 0x47406480d0807b 0x91c10b824c80f3 0xb240e0824504b2 0x1d6203ec00f050e) (w 0xf442184b30362 0x2ac04080e4815b 0x3c2ba81410592 0xc5c0d887428103)) (q (w 0x1d02068c4b3087a 0xf64013807f00ca 0x1914068820b0062 0x46c04080cd014e) (w 0x15d41b78acb00fa 0x2b414382c9018a 0xc600784b308a6 0xc440381b10e9d))))))))) (q (q (q (q (q (q (q (w 0xdc3fe40318966 0xfcc08d8193100e 0x23f416780b7004a 0xb8417f80711436) (w 0xc9c191813103e2 0x87c18080d502ca 0x3c16480c508ca 0x1c02e80eb020e)) (q (w 0x22c2012c1890062 0xc0c1ba8041095e 0x1fac05383070982 0x1d6c2b7851d0222) (w 0x31425987570e86 0x57c0124031801e 0x22c0df80490062 0x62401280830356))) (q (q (w 0x1db408d80ca804b 0x3c16489830ef2 0x73c0758233018a 0x942298057000e) (w 0x114c02b815e8063 0x3aa018c031004a 0xc401281cf056a 0x96143800f0592)) (q (w 0x2a2010c021102d 0x15c21d80230a96 0x1fda018c00f098e 0x1402688110196) (w 0x84018800700ba 0x9400b80c50c7a 0x172003c00f007a 0x205c22c80218956)))) (q (q (q (w 0x3c01e8025002e 0x8a018c0a9002f 0x3c02b843b0a96 0x57c00b8031098e) (w 0xf7c4044007800e 0x1e0078025000e 0xc2c48281b5019d 0x5e041800f0592)) (q (w 0x20c51580bb0e85 0x2ec0034025800e 0xb406c87430063 0x3c2598865004a) (w 0x2245ae4025800e 0x3c003800108ce 0x12e40a74025804a 0x1dca016c8170062))) (q (q (w 0x20c00b8a2b114a 0x12d43774017800e 0x2cdc17280cd024a 0x169c2a781090c06) (w 0xafc02284dd09aa 0xc2c42881d9120a 0xa1c1c98467018a 0x1c0a1864d0592)) (q (w 0x251c0824037801e 0x13b4097812d0056 0x232c56a80d9023a 0x1c01e87430eaa) (w 0x354059402b8062 0x1c007802b161e 0x119c0198017006e 0x1640214017800e))))) (q (q (q (q (w 0xf404188a503ca 0x1d54007817b0ada 0x1fea015c031114a 0xcc00b857502b2) (w 0xac0038467001e 0x2f40164017802e 0x42338025002e 0x4ca003c00f000e)) (q (w 0x4242a3865505c6 0xc2c0dd82bf007e 0x1c16680c5050e 0x4c4d14017801e) (w 0x15dc2be84470cda 0x9608f8007001e 0xae03d817f0031 0x2a2c05180930a59))) (q (q (w 0x3c00382cd018a 0x11f425f835901aa 0x1d02016c385023e 0x4233810f16a6) (w 0xb443287768063 0x105403784bf0062 0x3c03985930766 0xb61c2811f08fa)) (q (w 0x45c414806b0ee5 0xb4019c007001e 0x242c3ea402d88ce 0x17a442780930602) (w 0x3dc5408367075a 0x34062835901aa 0x122c46380730076 0xe1408f847d097e)))) (q (q (q (w 0x3c0008007059a 0x21943ba4037805a 0xb4233803311ae 0xee0078007059a) (w 0x119c01d88d70291 0xb40078007059a 0x217c01b8758805b 0xb43bb8843002e)) (q (w 0x47c23e84bf0916 0x3c0008007070a 0x17dc5d9849e802f 0x454364876f0802) (w 0x774182830b030a 0xa1c0de8ba7157a 0x1c166806d018a 0x3a44a5402d801e))) (q (q (w 0x1f6400c80b7005a 0x1c166892d020e 0x1d0a016c1ab001e 0x2e9c185876f095a) (w 0xb60d5802d000e 0x2e9c46b830b0ee9 0xb40078007059a 0x211c028810e805b)) (q (w 0xb340008467005a 0x210a016c00f000e 0x5c016877710ca 0x3c00084670066) (w 0x2843718366802f 0x2a2424988c7081e 0x18ec006811f0162 0x634529400d8706)))))) (q (q (q (q (q (w 0xc2c0da87750ace 0xd6c083846502d6 0x3f41d88493067a 0xe0c31d80070b16) (w 0xac0bf8019171a 0x5c0078001001a 0x2ae401a8030805b 0x20c45378415086a)) (q (w 0x340158019005a 0x3c000801702fe 0x7544074017914a 0x1ddc42180130616) (w 0x5c2bb857d0002 0x1442009c00f000e 0x209c3ba8173099e 0x10d41ad873b0292))) (q (q (w 0xac20883b1082a 0x5fc1c1800d0032 0x15b400084670026 0x3c00380170afa) (w 0x239404b400d914a 0x18042ae80f70022 0x1d6446b87568027 0xb340d580130966)) (q (w 0x32408e800f000e 0xe8c5154017801a 0x13dc480847d0462 0x1e400886050c22) (w 0x400380e30b26 0x34064811d001e 0x12ac5b7880c8057 0xa1c0078007059a)))) (q (q (q (w 0x35456a800c805b 0x5e0158017005a 0x5c41488d7104d 0x3c00382cd0056) (w 0x209c255880c802f 0x35452680070de6 0x2a5446085850252 0xe0c0bf811d111e)) (q (w 0x5c006863b00f2 0x2e9a006c00d0492 0x1c04784ab13fe 0xae364815c802f) (w 0x1db43bb804f00c6 0x3406288650ef2 0x1c166885f015e 0xca016c453001e))) (q (q (w 0x119c016803182b2 0x119c00b8030805b 0xc140154017805a 0x6f45d38bb3157a) (w 0x3c16680af018a 0xae326800710be 0x3ec19e86fd02ed 0x1814356871712b2)) (q (w 0x18c4a086c70d7e 0xac3ff883d14aa 0x2bc00680c50966 0x1c42f800f059a) (w 0x111c229811d02b6 0x13dc5358826805b 0xc040b784ed09fa 0xb340068ba711ae))))) (q (q (q (q (w 0x111c08e8007001e 0x61c4144031805a 0x23a016c02d0062 0xf5c09f402b8056) (w 0x13b40738a8b1016 0xc140b786c9097e 0x6f45d38abd0602 0xb34057800d018a)) (q (w 0x474003885f001e 0xc40ac88288063 0x5e00b802d0056 0x11dc4ac82eb07b1) (w 0x13dc077835d0c56 0xb340b784ed09fa 0x340078001000e 0x43c08383010292))) (q (q (w 0x2c4968ba711ae 0x2bc00b88471086 0x1c166800108ce 0x4a2005c287001e) (w 0xc4c029807704ba 0x48c3ba4017888e 0x1db400b88dd003e 0x400388650ef2)) (q (w 0x14242a4800d001e 0x5240cc85728057 0xac00b89a9003e 0x1424005800d08ce) (w 0x1c1668001015e 0x2740424017801e 0x2862015c1010032 0x1c25987570246)))) (q (q (q (w 0x53c0708148805b 0x122c315802b005a 0x2b9c09484bf08be 0x4745b4840900ee) (w 0x3423380af002e 0x3c00382cd0002 0xc4c029863b0a92 0x55a00bc00b088e)) (q (w 0x21443b9802d844a 0x18ec2048077097e 0xc600b84470016 0xce04d898b0021) (w 0x46407f801912e6 0x2c22383130062 0x18ec0164031802e 0x26a2016c44712e6))) (q (q (w 0x45c4b9802d0066 0x3c00084670062 0xb600b84470016 0x1d5431580e1104d) (w 0x1024094802b08be 0xb408e8b691122 0x111c1898053002e 0x2c31d8007001a)) (q (w 0x1bf41ee834e802f 0x3ec08181770006 0x1bdc35687170c06 0x1b1c35f82050db6) (w 0x31403181230d86 0xa1c005854908ce 0x2044432885f005e 0x12cc32680af0956))))))) (q (q (q (q (q (q (w 0x40068017002a 0xe0078007059a 0x119426e80f90ce1 0x1dcc39e830b10a2) (w 0x314418880b1056 0xc0ac800f000e 0xae0078001002e 0x36a016c1871015)) (q (w 0x31442781d907f6 0x1a40c78738805f 0xe5c1ca403180be 0xbc18286c90062) (w 0x2bc23380c507ae 0x1d5400687fb1056 0x4418885f0972 0x60078007059a))) (q (q (w 0x187c551808d14fd 0x2484090830f029a 0x18ec008844d0276 0x15ca017c0e7023a) (w 0x31c413818d0572 0x1fec3aa8001005e 0xb425c815b001a 0x2c00b80030056)) (q (w 0xac0058913000e 0x8c4061835c8003 0x9400f862b0032 0x1ee406385210ada) (w 0x1c00780011346 0x5641c74003801a 0x160400680030fee 0x600780070002)))) (q (q (q (w 0xe00088650311 0x2e062839702b9 0x1a40bb84af06f1 0x1b1c36486ad0016) (w 0x12cc00380c500c6 0xb3409b80a28017 0xea2006c00f000e 0x24f453a8a5f07da)) (q (w 0x15cc0f782e10b6e 0x6ac300881b11ae 0x1d4c3268311018a 0x3435f87170d8e) (w 0x207c42f84530966 0x1c16680af0002 0x2bc0054017801e 0x1c42f800f059a))) (q (q (w 0x207c22980170ff2 0xe00080030ee2 0xb3423280450095 0x2e143800f000e) (w 0xe00080030311 0x130423a81db06f5 0x24434283cf0576 0x42c00687290d86)) (q (w 0x217c2598b9b098e 0x26ac28480af018a 0x3c00382cd050e 0x22c40b98236802f) (w 0x24425284af0d96 0x5ac260872906ee 0x44404f84c9060e 0xb3405780c510e6))))) (q (q (q (q (w 0x2aa00cc00f000e 0x3dc05f892d05c2 0x58c3b6874f0ffe 0x3c00382cd0356) (w 0x4200fc4530002 0x1ff428082fd0c02 0x2d400f87750eae 0x1ddc31b8a5c803f)) (q (w 0x4a012c77f0eda 0x201c3b0884306fe 0x98c28d8025142a 0x9c25281b50a6e) (w 0x1b54083820b120a 0x25417080cd0c8a 0x63446b85730de6 0x2bc14380c5003e))) (q (q (w 0x5c0078007059a 0x12cc22980030032 0x129403286ca803f 0x4341058091004e) (w 0x31417280cd0c8a 0x1c16680af050e 0x12bc00e4025801e 0x2e42608029098a)) (q (w 0x31401280ab0016 0x3c00382cd015e 0x2caa005c019002e 0x1a40bb84af06aa) (w 0x19fc11f86a703be 0x285c482818b07d2 0x31400581b7012a 0x1c16682871356)))) (q (q (q (w 0x92005c019001e 0xb340c68573012a 0x76143800f000e 0x7c00e84b30015) (w 0x114c0018019002e 0x1db40d587748017 0x256c0b1883c8033 0x211c51281ab1002)) (q (w 0x5c00585a70b52 0x114c00380010006 0x12fc42887708007 0x17400085130132) (w 0x40c480010006 0x264452876c8017 0xe8420d86ca803b 0x9c03384a5072e))) (q (q (w 0x180c04881fd0882 0x1b0c36486f70516 0x193442f8287001a 0x1c16680af0196) (w 0x3b200fc0c5001e 0xe425384bb072e 0xfc06a80d701ba 0x26ac062801f161e)) (q (w 0x3c00382cd050e 0x1bfc1b583b6804b 0x7bc2d781eb0b6e 0x940c6857300c2) (w 0x114c062801d0196 0x4001805d015e 0x1c16687ed10be 0x1de200ec00f0016)))))) (q (q (q (q (q (w 0xc02e801d0132 0x3c00587ed0002 0x144c0d280b4803b 0x1ca4100832e804b) (w 0xc1c04f86c30222 0x1c16680af10e6 0x1740e889c7001e 0x3c003800b0006)) (q (w 0x6a43b040278002 0x9ec13889270e9e 0x18417083250506 0xc0401380250ae6) (w 0x1c16680c510e6 0x74005800300ba 0x4f2005c001001e 0x2643bf802593d6))) (q (q (w 0x2c0128846804f 0x74001805d004e 0x12ac40440038002 0x4001805d0017) (w 0x8c00b8816803b 0xc004805d003a 0x29400bc00f0002 0x76000800f0006)) (q (w 0xa32012c8a50fed 0xfc06b85470296 0x9400f8b0f05d6 0x204414389ab018a) (w 0x1c166801d0046 0x400b800908b2 0xe5a00fc00f0006 0x1c48e83a900ce)))) (q (q (q (w 0x9e00780230c9a 0x9c59183410345 0x16bc35f8717004a 0x63446b86f300c2) (w 0x8c4d58811003e 0x116442f80af003a 0x1c16680c5002e 0x400182870012)) (q (w 0x2a340084003801e 0x6ac40d4017927a 0x15f42c080010ff2 0x76003800f0006) (w 0xb841f6801700e9 0x2bc00680b9121a 0x114c2bb856d0002 0x131c1298b731346))) (q (q (w 0x1d3c432801901ee 0x15f4166801d0966 0x1c00185810356 0x58c05a4017801e) (w 0x40d589a3002e 0x3c001857d0b02 0xfb40094017800e 0x340838019121a)) (q (w 0x15b415880af1306 0x1ee43cb84530aee 0x1d5c1298b73098e 0x1604166801d0966) (w 0x3c001857d002e 0x6d42ce400d800e 0x132407a84750602 0xb3400e811110e6))))) (q (q (q (q (w 0x15f400680b50b9e 0xc00b87970b02 0x6ca009c00f000e 0x1ee400980190f1a) (w 0x15f400680b50c6e 0x3c00b87970b02 0x62006c003000e 0x16c05a89830132)) (q (w 0x15f42c081ab1346 0x74003800f0006 0x4e000800d00ba 0xc00988a50f71) (w 0x3402e8007001e 0x15dc047400d8002 0x3c00680070006 0x4006800a8027))) (q (q (w 0x16f421580868017 0x1d440aa813b0022 0x35402a82e10ede 0x24436180c107da) (w 0x1ca42f782b1121a 0x131c5b982871356 0x260c026885f0966 0x15dc2b680c50216)) (q (w 0x1c16685090006 0x2c009800f001a 0x3c0068009002a 0x29400280248017) (w 0x1604000800b00ba 0x3c00680070006 0x12d4023805c8017 0x201c21d80050946)))) (q (q (w 0x16043fc87f71002 0x2400380030aee 0x26000800f001a 0x203440d80050041) (w 0x1c001857d0016 0x24000800f001a 0x36 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h44 h46 h58 h59 h62 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4108,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1049 21),(R Z1983 u167 167),(R u57 Z2928 57)⟩,⟨(R u76 Z185 76),(R u120 Z1227 120),(R Z2220 u108 108),Z3318⟩,⟨Z503,Z1553,Z2428,Z3749⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,Z2667,Z3981⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1084 21),(R Z2035 u56 56),(R u121 Z2944 121)⟩,⟨Z344,(R (R Z1314 u58 58) u154 154),(R u62 (R u46 Z2332 46) 62),Z3441⟩,⟨Z556,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u121 Z2516 121),Z3854⟩,⟨Z923,(R (R Z1844 u44 44) u164 164),Z2697,Z4021⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R (R Z3100 u92 92) u128 128)⟩,⟨(R Z429 u137 137),(R (R (R u27 Z1365 27) u59 59) u155 155),Z2383,Z3519⟩,⟨(R Z666 u69 69),Z1724,Z2590,Z3917⟩,⟨(R u27 Z954 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120),Z4041⟩⟩,⟨⟨Z147,(R u85 Z1171 85),(R Z2167 u108 108),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z478,Z1500,Z2406,Z3644⟩,⟨Z743,Z1758,Z2641,Z3960⟩,⟨(R Z1015 u148 148),(R u101 Z1932 101),(R u120 Z2889 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4114,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z2932 121)⟩,⟨(R Z272 u5 5),(R u57 Z1242 57),(R u46 (R u37 Z2278 37) 46),Z3323⟩,⟨(R u27 Z524 27),(R u27 Z1571 27),Z2435,Z3765⟩,⟨Z896,Z1811,(R u120 Z2678 120),Z3993⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2048,(R u121 Z2976 121)⟩,⟨Z353,(R Z1335 u92 92),(R u46 Z2340 46),Z3470⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2547,Z3897⟩,⟨Z927,Z1857,(R u37 (R u21 Z2719 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u121 Z2096 121),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨(R u65 Z441 65),(R u27 Z1398 27),Z2389,Z3525⟩,⟨Z671,Z1729,Z2594,Z3944⟩,⟨Z972,(R u101 Z1892 101),Z2824,Z4045⟩⟩,⟨⟨Z160,(R (R Z1206 u32 32) u56 56),Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z486 76),(R u62 Z1518 62),Z2413,Z3661⟩,⟨(R Z771 u80 80),Z1765,Z2645,Z3967⟩,⟨Z1022,(R u101 Z1941 101),(R u120 Z2904 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨Z290,(R u121 Z1268 121),(R u37 Z2291 37),Z3351⟩,⟨(R u27 Z531 27),(R u96 Z1583 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨Z900,Z1818,(R u120 Z2684 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u120 Z2054 120),(R u121 Z3026 121)⟩,⟨(R Z403 u80 80),(R Z1340 u92 92),(R u46 Z2344 46),Z3489⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),Z2560,Z3905⟩,⟨(R Z933 u81 81),(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1157 85),Z2112,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2394,Z3601⟩,⟨(R Z718 u80 80),Z1749,Z2610,Z3950⟩,⟨Z990,(R u101 Z1898 101),(R u120 Z2838 120),Z4080⟩⟩,⟨⟨(R u76 Z175 76),(R u120 (R u96 Z1217 96) 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3256⟩,⟨Z495,(R u96 Z1527 96),Z2417,Z3670⟩,⟨Z781,Z1774,Z2650,Z3971⟩,⟨Z1034,(R u37 Z1960 37),(R (R u120 Z2909 120) u128 128),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4124,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1078 21),Z2020,(R u121 Z2940 121)⟩,⟨(R Z298 u69 69),Z1305,(R u101 Z2320 101),Z3415⟩,⟨(R u76 Z542 76),Z1595,(R (R (R (R Z2487 u80 80) u108 108) u110 110) u128 128),Z3821⟩,⟨Z908,(R (R Z1840 u44 44) u164 164),Z2689,Z4011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2064,(R u121 Z3037 121)⟩,⟨(R u1 Z408 1),(R u27 Z1355 27),(R u62 (R u46 Z2348 46) 62),Z3501⟩,⟨Z647,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3909⟩,⟨Z943,(R u37 Z1878 37),(R u62 Z2771 62),Z4037⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z466,(R u85 Z1481 85),Z2400,Z3632⟩,⟨(R (R Z723 u80 80) u110 110),Z1753,(R (R Z2618 u59 59) u179 179),Z3954⟩,⟨Z997,(R u37 Z1906 37),Z2849,Z4084⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1222 96),Z2214,(R Z3261 u128 128)⟩,⟨(R u76 Z499 76),(R u96 Z1538 96),Z2424,Z3701⟩,⟨(R (R Z800 u12 12) u32 32),Z1787,Z2657,Z3975⟩,⟨(R Z1039 u92 92),(R u37 Z1971 37),(R u57 Z2924 57),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4109,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z187 76),(R u120 (R u96 Z1228 96) 120),(R Z2221 u108 108),Z3319⟩,⟨Z505,(R u27 Z1565 27),Z2429,Z3752⟩,⟨Z883,Z1799,(R u120 Z2674 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),Z2042,(R u121 Z2945 121)⟩,⟨Z346,Z1320,(R u62 (R u46 Z2335 46) 62),Z3446⟩,⟨(R Z564 u91 91),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z2537 u81 81),Z3866⟩,⟨Z924,Z1848,Z2700,Z4022⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨(R u65 Z434 65),(R (R (R u27 Z1366 27) u59 59) u155 155),Z2385,Z3521⟩,⟨(R Z668 u69 69),Z1726,Z2591,Z3940⟩,⟨(R u27 Z956 27),(R u101 Z1889 101),(R Z2804 u126 126),Z4042⟩⟩,⟨⟨Z151,Z1182,(R Z2168 u110 110),Z3211⟩,⟨Z479,Z1506,Z2409,Z3645⟩,⟨Z763,Z1760,Z2642,Z3961⟩,⟨Z1016,(R u101 Z1934 101),(R u120 Z2892 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u121 Z2933 121)⟩,⟨Z284,(R u57 Z1245 57),(R u46 (R u37 Z2281 37) 46),Z3325⟩,⟨Z525,(R u27 Z1572 27),(R u46 Z2437 46),Z3769⟩,⟨Z897,Z1813,(R u120 Z2679 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u120 Z2049 120),(R u121 Z2980 121)⟩,⟨(R Z375 u136 136),(R Z1336 u92 92),(R u62 (R u46 Z2341 46) 62),Z3471⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1659,Z2548,Z3900⟩,⟨Z929,(R Z1865 u108 108),(R u37 (R u21 Z2720 21) 37),Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u121 Z2100 121),Z3105⟩,⟨(R u65 Z443 65),(R u27 Z1403 27),Z2390,Z3545⟩,⟨(R u46 Z678 46),Z1732,Z2600,Z3947⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1894 101),(R Z2829 u56 56),Z4047⟩⟩,⟨⟨(R Z163 u12 12),(R u96 Z1213 96),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z488 76),(R u62 Z1519 62),Z2414,Z3663⟩,⟨(R Z772 u80 80),Z1770,Z2646,Z3968⟩,⟨Z1027,(R Z1957 u110 110),(R (R u120 Z2906 120) u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨Z291,(R u121 Z1271 121),(R u101 Z2313 101),Z3372⟩,⟨(R u27 Z532 27),(R u96 Z1587 96),(R (R (R (R Z2484 u80 80) u108 108) u110 110) u128 128),Z3816⟩,⟨Z901,Z1821,(R u120 Z2685 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2055,(R u121 Z3027 121)⟩,⟨(R Z404 u80 80),(R u27 Z1349 27),(R u62 (R u46 Z2345 46) 62),Z3491⟩,⟨Z621,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨(R Z934 u81 81),(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101),Z4031⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1158 85),Z2117,(R u57 Z3117 57)⟩,⟨Z455,(R u21 Z1452 21),Z2395,Z3608⟩,⟨(R (R Z719 u80 80) u110 110),Z1750,Z2613,Z3951⟩,⟨Z992,(R u101 Z1901 101),(R u120 Z2839 120),Z4081⟩⟩,⟨⟨(R u76 Z176 76),(R u120 Z1218 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R u76 Z496 76),(R u96 Z1529 96),Z2418,Z3689⟩,⟨Z786,Z1775,Z2651,Z3972⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R (R u120 Z2910 120) u128 128),Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4125,Z35,Z35⟩,(R u21 Z1080 21),Z2024,(R u121 Z2941 121)⟩,⟨Z331,(R (R Z1310 u58 58) u154 154),(R u101 Z2322 101),Z3420⟩,⟨(R u76 Z543 76),(R Z1605 u91 91),Z2488,Z3823⟩,⟨Z920,(R Z1841 u164 164),(R u120 Z2690 120),Z4015⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,Z1129,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨(R u1 Z415 1),(R u27 Z1358 27),(R u62 (R u46 Z2349 46) 62),Z3505⟩,⟨Z648,(R u101 (R u65 Z1704 65) 101),Z2583,Z3910⟩,⟨(R u27 Z944 27),(R u37 Z1879 37),(R Z2776 u56 56),Z4038⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),(R (R Z2164 u108 108) u110 110),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z469,(R u85 Z1487 85),Z2401,Z3635⟩,⟨Z724,Z1754,(R (R Z2619 u59 59) u179 179),Z3955⟩,⟨(R Z1011 u148 148),(R u46 (R u37 Z1907 37) 46),Z2850,Z4085⟩⟩,⟨⟨(R u76 Z182 76),(R u120 (R u96 Z1223 96) 120),(R Z2217 u108 108),(R Z3262 u128 128)⟩,⟨(R u76 Z500 76),(R u96 Z1540 96),Z2425,Z3703⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2661,Z3976⟩,⟨(R Z1040 u92 92),(R u37 Z1972 37),(R u57 Z2925 57),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4111,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u121 Z2930 121)⟩,⟨Z190,Z1235,Z2222,Z3321⟩,⟨Z510,(R u27 Z1566 27),Z2430,Z3756⟩,⟨Z894,Z1800,Z2676,Z3989⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R u121 Z2974 121)⟩,⟨(R Z349 u69 69),Z1332,(R u46 Z2336 46),Z3449⟩,⟨(R u76 Z593 76),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2541,Z3868⟩,⟨Z925,Z1854,(R u37 (R u21 Z2710 21) 37),Z4023⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),Z2086,(R (R Z3102 u92 92) u108 108)⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2387,Z3522⟩,⟨(R Z669 u69 69),Z1727,Z2592,Z3941⟩,⟨Z959,(R u101 Z1890 101),Z2806,Z4043⟩⟩,⟨⟨Z154,Z1188,(R (R Z2169 u108 108) u110 110),Z3227⟩,⟨(R Z480 u12 12),(R u62 Z1507 62),Z2411,Z3649⟩,⟨Z768,Z1761,Z2643,Z3963⟩,⟨Z1018,(R u101 Z1937 101),(R u120 Z2897 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u121 Z2934 121)⟩,⟨Z287,(R u57 (R u27 Z1248 27) 57),(R u46 (R u37 Z2284 37) 46),Z3327⟩,⟨(R u27 Z528 27),(R Z1577 u32 32),(R u46 Z2439 46),Z3773⟩,⟨Z898,Z1814,(R u120 Z2680 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u120 Z2051 120),(R u121 Z2981 121)⟩,⟨(R Z377 u136 136),(R Z1337 u92 92),(R u46 Z2342 46),Z3473⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u37 (R u1 Z1666 1) 37),Z2551,Z3901⟩,⟨(R Z930 u81 81),(R Z1866 u108 108),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨(R u65 Z117 65),(R Z1154 u151 151),(R u121 Z2102 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z446 65),Z1409,Z2391,Z3547⟩,⟨Z705,Z1735,Z2606,Z3948⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1895 101),(R Z2830 u56 56),Z4049⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1215 120),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z489 76),(R u62 Z1520 62),Z2415,Z3665⟩,⟨(R Z773 u80 80),Z1771,Z2647,Z3969⟩,⟨Z1028,Z1958,(R (R u120 Z2907 120) u128 128),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2011,(R u121 Z2938 121)⟩,⟨Z293,(R u121 Z1280 121),(R u101 Z2316 101),Z3375⟩,⟨(R Z534 u12 12),(R u96 Z1588 96),(R (R (R Z2485 u80 80) u110 110) u128 128),Z3817⟩,⟨Z903,Z1822,(R u120 Z2686 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u120 Z2056 120),(R u121 Z3028 121)⟩,⟨(R Z405 u80 80),(R u27 Z1352 27),(R u62 (R u46 Z2346 46) 62),Z3495⟩,⟨(R Z640 u5 5),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨Z936,(R Z1870 u108 108),Z2753,Z4033⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1159 85),(R u46 Z2124 46),(R u57 Z3118 57)⟩,⟨Z459,(R Z1470 u157 157),Z2398,Z3610⟩,⟨(R (R Z720 u80 80) u110 110),Z1751,(R (R Z2615 u59 59) u179 179),Z3952⟩,⟨Z993,(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120),Z4082⟩⟩,⟨⟨Z177,(R u96 Z1219 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨(R u76 Z497 76),Z1532,Z2420,Z3690⟩,⟨Z792,Z1782,Z2655,Z3973⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),(R (R u120 Z2911 120) u128 128),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),Z2029,(R u121 Z2942 121)⟩,⟨Z334,(R (R Z1311 u58 58) u154 154),(R Z2325 u110 110),Z3424⟩,⟨(R u76 Z545 76),(R u96 Z1634 96),(R u57 Z2490 57),Z3824⟩,⟨Z921,(R (R Z1842 u44 44) u164 164),(R u120 Z2691 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u57 Z2070 57),Z3052⟩,⟨(R u1 Z417 1),(R (R (R u27 Z1363 27) u59 59) u155 155),(R u46 Z2351 46),Z3506⟩,⟨Z650,Z1712,Z2588,Z3913⟩,⟨(R u27 Z945 27),(R u37 Z1880 37),(R u120 Z2791 120),Z4039⟩⟩,⟨⟨Z139,(R u85 Z1169 85),(R (R Z2165 u108 108) u110 110),(R u62 (R u46 Z3168 46) 62)⟩,⟨Z476,(R u85 Z1490 85),Z2402,Z3639⟩,⟨Z730,Z1755,Z2626,Z3956⟩,⟨(R Z1013 u148 148),(R u46 (R u37 Z1910 37) 46),Z2858,Z4086⟩⟩,⟨⟨Z183,(R u96 Z1225 96),(R Z2218 u108 108),Z3263⟩,⟨(R u76 Z501 76),Z1543,Z2426,Z3704⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z2662,Z3978⟩,⟨(R Z1041 u92 92),(R u37 Z1973 37),(R u57 Z2926 57),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4113,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2931 121)⟩,⟨Z247,(R u57 (R u27 Z1239 27) 57),Z2276,Z3322⟩,⟨Z512,(R u27 Z1570 27),Z2432,Z3757⟩,⟨Z895,Z1808,Z2677,Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u120 Z2045 120),(R u121 Z2975 121)⟩,⟨(R Z352 u69 69),Z1333,(R u62 (R u46 Z2339 46) 62),Z3469⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2544,Z3896⟩,⟨Z926,Z1856,(R u37 (R u21 Z2716 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u121 Z2093 121),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨(R u65 Z440 65),(R u27 Z1396 27),Z2388,Z3524⟩,⟨(R Z670 u69 69),Z1728,Z2593,Z3943⟩,⟨Z969,(R u101 Z1891 101),Z2823,Z4044⟩⟩,⟨⟨Z157,Z1194,Z2170,Z3231⟩,⟨(R Z481 u12 12),Z1517,Z2412,Z3651⟩,⟨Z769,Z1763,Z2644,Z3964⟩,⟨Z1021,(R u101 Z1938 101),(R u120 Z2901 120),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨Z288,(R u57 (R u27 Z1251 27) 57),(R u37 Z2287 37),Z3328⟩,⟨(R u27 Z529 27),(R u96 Z1582 96),(R u46 Z2450 46),Z3774⟩,⟨Z899,Z1817,Z2683,Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u120 Z2053 120),(R u121 Z2982 121)⟩,⟨(R Z401 u80 80),(R Z1338 u92 92),(R u62 (R u46 Z2343 46) 62),Z3488⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u37 (R u1 Z1672 1) 37),Z2553,Z3904⟩,⟨(R Z932 u81 81),Z1867,(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),(R u121 Z2106 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z447 65),Z1447,Z2392,Z3548⟩,⟨Z714,Z1737,Z2607,Z3949⟩,⟨Z989,(R u101 Z1896 101),(R u120 Z2837 120),Z4079⟩⟩,⟨⟨Z174,(R u96 Z1216 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z492,(R Z1521 u32 32),Z2416,Z3668⟩,⟨(R Z775 u80 80),Z1773,Z2649,Z3970⟩,⟨Z1031,(R u37 Z1959 37),(R u120 Z2908 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2016,(R u121 Z2939 121)⟩,⟨(R Z296 u69 69),Z1288,(R u101 Z2317 101),Z3412⟩,⟨(R u76 Z539 76),(R u96 Z1589 96),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3820⟩,⟨Z906,(R (R Z1839 u44 44) u164 164),Z2688,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u120 Z2057 120),(R u121 Z3036 121)⟩,⟨Z406,(R u27 Z1353 27),(R u46 Z2347 46),Z3500⟩,⟨Z645,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨(R u27 Z941 27),(R u37 Z1873 37),(R u62 Z2770 62),Z4036⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1166 85),(R u46 Z2135 46),(R u121 Z3143 121)⟩,⟨Z465,(R u85 Z1475 85),Z2399,Z3613⟩,⟨(R (R Z721 u80 80) u110 110),Z1752,(R (R Z2616 u59 59) u179 179),Z3953⟩,⟨Z995,Z1905,(R u120 Z2841 120),Z4083⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1221 120),(R (R Z2196 u59 59) u171 171),(R Z3260 u128 128)⟩,⟨(R u76 Z498 76),(R u96 Z1537 96),Z2421,Z3697⟩,⟨(R (R Z798 u12 12) u32 32),Z1785,Z2656,Z3974⟩,⟨Z1038,(R u37 Z1970 37),(R u57 Z2923 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4127,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R Z2032 u56 56),(R u121 Z2943 121)⟩,⟨Z343,(R (R Z1312 u58 58) u154 154),(R u46 Z2330 46),Z3427⟩,⟨(R u76 Z547 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2511,Z3825⟩,⟨Z922,(R (R Z1843 u44 44) u164 164),(R u120 Z2692 120),Z4020⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u57 Z2074 57),(R (R Z3099 u108 108) u128 128)⟩,⟨(R u1 Z420 1),(R (R (R u27 Z1364 27) u59 59) u155 155),Z2382,Z3517⟩,⟨Z660,Z1723,Z2589,Z3915⟩,⟨Z946,(R u37 Z1885 37),(R u120 Z2792 120),Z4040⟩⟩,⟨⟨Z141,(R u85 Z1170 85),(R (R Z2166 u108 108) u110 110),(R u62 (R u46 Z3178 46) 62)⟩,⟨Z477,(R u85 Z1493 85),Z2404,Z3641⟩,⟨Z740,Z1756,Z2630,Z3958⟩,⟨(R Z1014 u148 148),(R u46 (R u37 Z1913 37) 46),(R u120 Z2888 120),Z4087⟩⟩,⟨⟨(R u76 Z184 76),(R u120 (R u96 Z1226 96) 120),(R Z2219 u108 108),Z3317⟩,⟨Z502,(R Z1551 u126 126),Z2427,Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,Z2663,Z3980⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u57 Z2927 57),Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

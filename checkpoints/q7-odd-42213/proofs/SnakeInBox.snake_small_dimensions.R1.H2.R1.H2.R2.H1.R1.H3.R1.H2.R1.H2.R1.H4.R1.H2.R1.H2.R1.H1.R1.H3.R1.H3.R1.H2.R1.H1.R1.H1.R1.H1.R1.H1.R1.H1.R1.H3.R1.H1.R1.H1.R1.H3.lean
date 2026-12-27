import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2603198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (lf 15906250925) (lf 181425459019852) (lf 1639378441399271468)) (node (node (lf 110512261111941) (lf 2064508) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 132506252353743) (lf 2040024)) (node (node (lf 10256777027746147745798) (lf 138555109113976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 68723839311925) (lf 136903762043093) (lf 141304358969537)) (node (lf 99517145063557) (lf 1153027620231151776) (lf 16980353237) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 4058562945784431820814) (lf 14832771277) (lf 1648386740299874350)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187621) (lf 1728595) (lf 1144052860663316666)) (node (lf 119307817394327) (lf 139101174472885) (lf 136904298930329) (lf 9482770506747171569856)) (node (lf 96218610196615) (lf 13758931077) (lf 123710025162959) (lf 3309873))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 7449862223) (lf 62129722695761)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239925518358) (lf 5704933445) (lf 1153060609606910172)) (node (lf 990895282853200012) (lf 69823216672815) (lf 16846135515) (lf 3211529)) (node (lf 468400752277372964) (lf 13893165191) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 62128917192783) (lf 9445818464107209818288)) (node (node (lf 3556974597) (lf 123159530176596) (lf 3556974597) (lf 3556974597)) (lf 4501284810151336230938) (lf 51682885648454) (lf 141304358887615)) (node (lf 15100813457) (lf 1144019871287656622) (lf 12839492374438441861196) (lf 3244315)) (node (lf 1433773) (lf 114912455614661) (lf 1949862) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 14631420108) (lf 139104396091597)) (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 3959873587) (lf 132505178579145) (lf 8389615707)) (node (lf 118207768879239) (lf 11658900736126696767540) (lf 123709622509721) (lf 141304224751857)) (node (lf 12148121765) (lf 1613893) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 13758931085) (lf 140203907735759)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (lf 103366241173668) (lf 6107619411) (lf 68727731888189)) (node (lf 118757994471574) (lf 12685058221) (lf 9150562459341049888920) (lf 3162371)) (node (lf 11342766215) (lf 47834058006599) (lf 140202699579599) (lf 3195197))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 14027448519) (lf 4169459615997977296944)) (node (node (lf 679955) (lf 131954281152576) (lf 679955) (lf 679955)) (lf 105015642742935) (lf 119311307530437) (lf 1153060608667254972)) (node (lf 35736342700049) (lf 11732696719620923899950) (lf 14698569883) (lf 3211535)) (node (lf 97318121824421) (lf 44535120453701) (lf 9445746397716005126304) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 138548666662936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390276241) (lf 44535388905489) (lf 1007699)) (node (node (lf 1243022086067339268) (lf 123159664394326) (lf 1243022086067339268) (lf 1243022086067339268)) (lf 16845873339) (lf 119311441748167) (lf 140203773386943)) (node (lf 123708011454617) (lf 35738356162593) (lf 15101305051) (lf 3178785)) (node (lf 1417261) (lf 119310502125705) (lf 15973531814) (lf 3162451)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 7315529805) (lf 16980484269)) (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 132505178579089) (lf 8255135803)) (node (lf 819738705199775878) (lf 106115557187765) (lf 123709622493385) (lf 141304224686273)) (node (lf 1368103) (lf 1459208065542299652) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3195259) (lf 2617368583) (lf 2617368583)) (lf 12819226767) (lf 8707854109071898083468) (lf 17114718383)) (node (node (lf 2951695233922430500872) (lf 109963377180726) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12617949348) (lf 14698586323) (lf 68727664771132)) (node (lf 1269787) (lf 9298023808194401697964) (lf 6376104027) (lf 3227907)) (node (lf 819750800968704134) (lf 1468220762757849094) (lf 53332690051153) (lf 3326269))) (node (node (node (lf 40133315338247) (lf 139647641436176) (lf 40133315338247) (lf 40133315338247)) (lf 62125695639569) (lf 14966972615) (lf 132507192107185)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (lf 104465886920854) (lf 118761551708356) (lf 69826438225983)) (node (lf 1297071879269580816) (lf 106115691372719) (lf 53332555817045) (lf 3227925)) (node (lf 792726454291169416) (lf 44535120453641) (lf 15906414757) (lf 3260743))) (node (node (node (lf 110510650499207) (lf 1490998) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 53331750363153) (lf 2056403)) (node (node (lf 30238247673875) (lf 139652339056726) (lf 30238247673875) (lf 30238247673875)) (lf 12550824091) (lf 118211661586583) (lf 1153061708313116862)) (node (lf 29140078370853) (lf 35738289045536) (lf 123709890928845) (lf 3293473)) (node (lf 4094009381) (lf 7969930299079227113608) (lf 66527500509225) (lf 3277149)))) (node (node (node (node (lf 565253) (lf 3244397) (lf 565253) (lf 565253)) (lf 3154436111) (lf 7315628109) (lf 69826572574799)) (node (node (lf 11611021453) (lf 139649252048936) (lf 11611021453) (lf 11611021453)) (lf 12550824083) (lf 8855446076609906966728) (lf 16980598971)) (node (lf 2214797335) (lf 139100906021045) (lf 119311307448473) (lf 141303956119745)) (node (lf 30239724199943) (lf 14295834821) (lf 12913288357932669026382) (lf 3178801))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 7449747535) (lf 62129856946281)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 30239992635415) (lf 14698569875) (lf 141304224768189)) (node (lf 119859250946194) (lf 35738356211759) (lf 6376087635) (lf 3318163)) (node (lf 26940786663433) (lf 14430052551) (lf 53332622934096) (lf 3277119))) (node (node (node (lf 40133315338245) (lf 100065759117336) (lf 40133315338245) (lf 40133315338245)) (lf 91882494582086001678942224) (lf 16040714383) (lf 141303419347121)) (node (node (lf 945853788618670227) (lf 136352864600136) (lf 945853788618670227) (lf 945853788618670227)) (lf 4094124083) (lf 52232641470535) (lf 69826371108926)) (node (lf 10805780625) (lf 140200551833775) (lf 68725987057749) (lf 3211543)) (node (lf 385069) (lf 3837283095438648967176) (lf 15839297700) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 1753174) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607889) (lf 101553901350691461298487312) (lf 2039929)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026805) (lf 999917878962077846) (lf 141304359002337)) (node (lf 1315079681447600132) (lf 141300197744801) (lf 15101305037) (lf 3227941)) (node (lf 7315365933) (lf 972891882211803272) (lf 68727060930637) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (lf 12684992677) (lf 1695949) (lf 16980517101)) (node (node (lf 92919001391241) (lf 2080894) (lf 92919001391241) (lf 92919001391241)) (lf 3691421747) (lf 123709085573265) (lf 17181909208)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311917) (lf 119311441764505) (lf 141304358904033)) (node (lf 12148088997) (lf 9445602264933595480224) (lf 16980353229) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 15906513101) (lf 17114734831)) (node (node (lf 1216014783430647814) (lf 117659824472116) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4094074917) (lf 5839167571) (lf 2072701)) (node (lf 119307280507017) (lf 12953559213) (lf 136903761928345) (lf 9482770506746634698944)) (node (lf 11745435815) (lf 14295801989) (lf 140202833862871) (lf 3277107))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 6375989263) (lf 62129722499121)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 34088551759894) (lf 6241820741) (lf 1153060609606910140)) (node (lf 120958896783500) (lf 11732417495893935570990) (lf 14832853147) (lf 3178765)) (node (lf 468396903785332744) (lf 14430036103) (lf 9445746397716005191888) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 53331750412305) (lf 1153054011731607728)) (node (node (lf 5704458245) (lf 131955623329876) (lf 5704458245) (lf 5704458245)) (lf 12819341499) (lf 51682885648406) (lf 141304358756543)) (node (lf 15101075617) (lf 1144019321196298414) (lf 12839492372788973043788) (lf 3277083)) (node (lf 1532077) (lf 119310502125765) (lf 15973531814) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 1679437) (lf 139104396091565)) (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3691405331) (lf 114912724066449) (lf 8389615675)) (node (lf 118209782161559) (lf 11658900736126696767532) (lf 136903762043081) (lf 141304224751841)) (node (lf 11611185285) (lf 46734412161093) (lf 69825498701915) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 15906611405) (lf 140203907735727)) (node (node (lf 26940249612297) (lf 138550545711156) (lf 26940249612297) (lf 26940249612297)) (lf 12617949362) (lf 5839151123) (lf 68726792364093)) (node (lf 118757524684936) (lf 139100905971885) (lf 9150593986187843141784) (lf 3187075)) (node (lf 12282355879) (lf 43435608825863) (lf 1008928926708973774) (lf 3244349))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 14966989007) (lf 508967238012370992)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 104465887019174) (lf 121510599237829) (lf 2089087)) (node (lf 53328528744465) (lf 11732696719070832541742) (lf 16846119067) (lf 3244303)) (node (lf 97318121808009) (lf 57729259987013) (lf 9445746397715736690848) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 139648178307096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030833321) (lf 62128917192781) (lf 1007667)) (node (node (lf 1243039678253383684) (lf 131955757547606) (lf 1243039678253383684) (lf 1243039678253383684)) (lf 12819325107) (lf 119311441748119) (lf 1153061709118554334)) (node (lf 123708011454609) (lf 35738221944865) (lf 139103053766869) (lf 3211553)) (node (lf 3288703013) (lf 119311039013061) (lf 66528037642313) (lf 3227987)))) (node (node (node (node (lf 73733) (lf 3342697) (lf 73733) (lf 73733)) (lf 4228259887) (lf 6241755205) (lf 15906480301)) (node (node (lf 1207006484530044932) (lf 131952670539816) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12148170899) (lf 132506252353737) (lf 13946306041455445753914)) (node (lf 963853893275631750) (lf 12953559227) (lf 136904298930389) (lf 141304224555201)) (node (lf 30239724216359) (lf 1459212463857246212) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 1695823) (lf 16040714415)) (node (node (lf 2951695242168969052172) (lf 116560447045686) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1499191) (lf 14295916691) (lf 563017030879117372)) (node (lf 155037179535378) (lf 1564735) (lf 6241869907) (lf 3252619)) (node (lf 1384489) (lf 118211393167559) (lf 53332690051105) (lf 3162431))) (node (node (node (lf 22541666164743) (lf 1245208) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446929) (lf 16040714439) (lf 141303419363537)) (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (lf 855784546461073558) (lf 120960574963908) (lf 69827176546398)) (node (lf 1297089471455625232) (lf 140200686117047) (lf 68725987057755) (lf 3277077)) (node (lf 92919873962120) (lf 44535120437257) (lf 1933508) (lf 3293511))) (node (node (node (lf 92919001325703) (lf 1572928) (lf 92919001325703) (lf 92919001325703)) (lf 106114751733905) (lf 62127843385361) (lf 2056371)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 16845856923) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 24741763391493) (lf 35738154827808) (lf 139103322218709) (lf 3326241)) (node (lf 3020201997) (lf 936859236700815496) (lf 1621361844068098088) (lf 3293533)))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 6241755149) (lf 69826572574767)) (node (node (lf 13758505101) (lf 100067638165556) (lf 13758505101) (lf 13758505101)) (lf 837769598330101906) (lf 8855378520966094717072) (lf 17114816731)) (node (lf 1677910025) (lf 16980091067) (lf 136903762026649) (lf 141303419248833)) (node (lf 1324083581899038726) (lf 117111478853765) (lf 12913288357382577635406) (lf 3211569))) (node (node (node (lf 10134560903) (lf 1179664) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 6375989319) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307581975) (lf 981902380739747986) (lf 139105067180221)) (node (lf 103364831690892) (lf 69823350956087) (lf 8255168603) (lf 3326211)) (node (lf 57727649128487) (lf 118210990497927) (lf 53332622934048) (lf 3309887))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 91882494649641645491191824) (lf 1712209) (lf 1153054011731837136)) (node (node (lf 3556974611) (lf 138551887888456) (lf 3556974611) (lf 3556974611)) (lf 8254890043) (lf 52232641470487) (lf 141304358985967)) (node (lf 12953329817) (lf 864796144299327662) (lf 68725987057741) (lf 3277079)) (node (lf 483373) (lf 468414498119122952) (lf 15839297700) (lf 3244363))) (node (node (node (lf 110510650499205) (lf 1835104) (lf 110510650499205) (lf 110510650499205)) (lf 7084346957107568115856) (lf 123709085573321) (lf 17181909208)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 999917328870719638) (lf 141304359002305)) (node (lf 99517413531813) (lf 141300197728433) (lf 16980386013) (lf 3260709)) (node (lf 3984766962290204639244) (lf 647245) (lf 68727060930605) (lf 3277151))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (lf 11611185293) (lf 1794253) (lf 16175177933)) (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 3959857203) (lf 132505178595473) (lf 2056315)) (node (node (lf 118207768879251) (lf 139654889193596) (lf 118207768879251) (lf 118207768879251)) (lf 68723570810925) (lf 123709622509769) (lf 141304358904001)) (node (lf 11342749829) (lf 1153027620231053472) (lf 9298167940976811344076) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 14832738501) (lf 16175194319)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 32988906012708) (lf 6107603027) (lf 68727732019293)) (node (lf 87971199107208) (lf 139101174472877) (lf 9150593986187843240136) (lf 9482770504547611443392)) (node (lf 100616656707719) (lf 954875284611965060) (lf 140202833862863) (lf 3309875))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 7449731087) (lf 508967238281003088)) (node (node (lf 188435) (lf 117660629778496) (lf 188435) (lf 188435)) (lf 105015642841255) (lf 50583239802948) (lf 1153060609606779068)) (node (lf 120958896832652) (lf 11732696719620923932726) (lf 14967070931) (lf 3244301)) (node (lf 468400752277372936) (lf 963883583378350214) (lf 8302034753247350751392) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 131951596797976) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 53331750395977) (lf 1153054011597390000)) (node (node (lf 5704687641) (lf 138552693194836) (lf 5704687641) (lf 5704687641)) (lf 12685107379) (lf 47834259308566) (lf 140204578824415)) (node (lf 106113677861009) (lf 1581121) (lf 123709890978005) (lf 3293467)) (node (lf 1532079) (lf 110514274869385) (lf 1622182) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 5436448837) (lf 132507057627309)) (node (node (lf 7379454313395251101828) (lf 116559507521576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11289668611578937106450) (lf 132506252353741) (lf 8523833435)) (node (lf 118209782145171) (lf 11658900734477227950124) (lf 119311441666201) (lf 141304224751809)) (node (lf 12148056197) (lf 46734143692805) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 14832738445) (lf 132507191861423)) (node (node (lf 44533509398537) (lf 139650057355316) (lf 44533509398537) (lf 44533509398537)) (lf 12148162724) (lf 12470404365078758055954) (lf 68727664902236)) (node (lf 972865490711134344) (lf 16980091061) (lf 9150593986187708924056) (lf 3195139)) (node (lf 11745419399) (lf 47833655336967) (lf 1144037465621479630) (lf 3277117))) (node (node (node (lf 13745036271623) (lf 131951059927056) (lf 13745036271623) (lf 13745036271623)) (lf 35737416572945) (lf 16040730831) (lf 508966138500743216)) (node (node (lf 3422740499) (lf 138551351017536) (lf 3422740499) (lf 3422740499)) (lf 104465887019158) (lf 990910679573217476) (lf 69827243663455)) (node (lf 53330676293657) (lf 106115691405495) (lf 9224371956933029675162) (lf 3178773)) (node (lf 792726454291169416) (lf 40136939708425) (lf 9445746396616225063072) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 1376296) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 106114751766673) (lf 53331750395921) (lf 679987)) (node (node (lf 1243039680132431876) (lf 136353804124246) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 12819325083) (lf 122610110881991) (lf 1153061709118554302)) (node (lf 1008911880453030032) (lf 35738289143856) (lf 14832853205) (lf 3244321)) (node (lf 4094042157) (lf 119310502109321) (lf 66528037642281) (lf 3277139)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 7315497029) (lf 1135039063399170220)) (node (node (lf 9731940485) (lf 136350717116456) (lf 9731940485) (lf 9731940485)) (lf 12550856883) (lf 132505178546321) (lf 17114833147)) (node (lf 963870385950048390) (lf 139101174472891) (lf 123709622493337) (lf 141303956250849)) (node (lf 25841275035655) (lf 117111747322053) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3309947) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 5436465223) (lf 1144046262788145326)) (node (node (lf 97317584773261) (lf 117659958689846) (lf 97317584773261) (lf 97317584773261)) (lf 34638307680295) (lf 14698602707) (lf 68726725247036)) (node (lf 12550627475) (lf 35738356244535) (lf 8255152219) (lf 3260675)) (node (lf 26940786663461) (lf 13893181639) (lf 53332689952801) (lf 3211583))) (node (node (node (lf 40133852209159) (lf 92369177608216) (lf 40133852209159) (lf 40133852209159)) (lf 91880723694654925561987088) (lf 13893165199) (lf 141303419363505)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 120960776315076) (lf 69827176546366)) (node (lf 1297089473536073752) (lf 140200686117039) (lf 68725718605909) (lf 3293461)) (node (lf 96768366002312) (lf 468418346611163204) (lf 1933476) (lf 3342663))) (node (node (node (lf 110511187370119) (lf 1638472) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607913) (lf 62128917192721) (lf 1728691)) (node (node (lf 30238247673863) (lf 136354475212896) (lf 30238247673863) (lf 30238247673863)) (lf 9224227824150620029082) (lf 999917878962176150) (lf 141304359002361)) (node (lf 29139809902597) (lf 106115691421873) (lf 15101305045) (lf 3178789)) (node (lf 7315234853) (lf 972888033719779464) (lf 1621357445551554600) (lf 3342685)))) (node (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 3984911095072614285324) (lf 1648386740367253582)) (node (node (lf 13758472325) (lf 105565196386356) (lf 13758472325) (lf 13758472325)) (lf 1482805) (lf 8855446076609906933904) (lf 17114816699)) (node (lf 2214797321) (lf 106115557138605) (lf 136904298930377) (lf 9482770506747171700960)) (node (lf 1324087980348203014) (lf 13490495621) (lf 123710025195735) (lf 3244337))) (node (node (node (lf 11208302727) (lf 92368640737296) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 7449731143) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858214) (lf 1744981) (lf 141304224653533)) (node (lf 120957017735308) (lf 69823350956079) (lf 4501428942933745877018) (lf 3350935)) (node (lf 26940786647049) (lf 13490512007) (lf 53332622835744) (lf 3326271))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 53331750412361) (lf 1153054011731837104)) (node (node (lf 5704458259) (lf 139651399532616) (lf 5704458259) (lf 5704458259)) (lf 4228341811) (lf 47834326425623) (lf 141304358985919)) (node (lf 15100813465) (lf 1144019871287689398) (lf 68725718556749) (lf 3293463)) (node (lf 483375) (lf 468418346611163144) (lf 16040648871) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 1966192) (lf 92919001325701) (lf 92919001325701)) (lf 8855301943827497320616) (lf 132505178595529) (lf 2097401)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 68723570860085) (lf 123709622509781) (lf 141304358969585)) (node (lf 95119098552453) (lf 869299194305052832) (lf 139103053717709) (lf 3309861)) (node (lf 11879686309) (lf 745549) (lf 62129722466349) (lf 3293535))))) (node (node (node (node (node (lf 141838207991812) (lf 3228003) (lf 141838207991812) (lf 141838207991812)) (lf 15906218149) (lf 1794255) (lf 16175177901)) (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 123709085556937) (lf 8523849851)) (node (lf 100615582834823) (lf 11658630518499585720364) (lf 136904298930391) (lf 141304358772929)) (node (lf 99517413499013) (lf 1153027620096835744) (lf 1826911) (lf 3260711))) (node (node (node (lf 882795696314450053) (lf 3285391) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879702671) (lf 15906480325) (lf 16175194287)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 103915996995749) (lf 5704933395) (lf 68727732019261)) (node (lf 972865490711134344) (lf 16980123837) (lf 8265118743802991411352) (lf 9482761497348356702400)) (node (lf 12282306727) (lf 1630279) (lf 140202699612375) (lf 3178813))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 4058707078566841466894) (lf 508967238281003056)) (node (node (lf 417811) (lf 123158187999296) (lf 417811) (lf 417811)) (lf 100617327796375) (lf 121510599237843) (lf 1139548160517701820)) (node (lf 1318945) (lf 11732696719620923932718) (lf 14967070875) (lf 3260685)) (node (lf 468400752277356552) (lf 1646665) (lf 9445746397716005191840) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 62127843418185) (lf 1007715)) (node (node (lf 5704687621) (lf 139652204838996) (lf 5704687621) (lf 5704687621)) (lf 12685107355) (lf 51682885550102) (lf 140204578824383)) (node (lf 123705863905425) (lf 35738356260897) (lf 139103322218715) (lf 3326235)) (node (lf 12483674284) (lf 119311039013063) (lf 15973531814) (lf 3293521)))) (node (node (node (node (lf 9798992004) (lf 3211625) (lf 9798992004) (lf 9798992004)) (lf 1433647) (lf 6241787981) (lf 16980484301)) (node (node (lf 7379454317793297612932) (lf 117659019165736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12282405043) (lf 123709085556881) (lf 8523833403)) (node (lf 118209782145159) (lf 11658900736126696718380) (lf 136903762043033) (lf 141304224686305)) (node (lf 810742502202318980) (lf 46734412128261) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 15906480269) (lf 17114718415)) (node (node (lf 44533509529617) (lf 105565330604086) (lf 44533509529617) (lf 44533509529617)) (lf 103366241173668) (lf 14430150867) (lf 68727664902204)) (node (lf 118757994471560) (lf 16980091053) (lf 1794139) (lf 3219847)) (node (lf 12282290311) (lf 1468216364308684806) (lf 1843297) (lf 3309885))) (node (node (node (lf 22541129293831) (lf 138548129792016) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446953) (lf 14027448463) (lf 141303419363565)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 120960776315090) (lf 69827243532351)) (node (lf 53330676293649) (lf 140200686117051) (lf 1810525) (lf 3195157)) (node (lf 96768366002340) (lf 57729796874311) (lf 2900067) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 1474612) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607917) (lf 62128917192777) (lf 67076786634802)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 119311441649815) (lf 1153061709118423230)) (node (lf 1351717) (lf 35738289143840) (lf 16980353243) (lf 3277089)) (node (lf 7315267629) (lf 972891882211819716) (lf 62129453998121) (lf 3178845)))) (node (node (node (node (lf 303109) (lf 3195245) (lf 303109) (lf 303109)) (lf 4228243495) (lf 5167947789) (lf 1957999)) (node (node (lf 95117487743109) (lf 138549740404776) (lf 95117487743109) (lf 95117487743109)) (lf 12282388627) (lf 132506252353681) (lf 16980599003)) (node (lf 1253401) (lf 12685107381) (lf 136903762026697) (lf 141303956250817)) (node (lf 30239321546759) (lf 13758963909) (lf 12913153249393756520526) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3342715) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 6376005711) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307680279) (lf 14430134419) (lf 141304224768237)) (node (lf 14698111123) (lf 69823350956091) (lf 6241869851) (lf 3293443)) (node (lf 22542605918217) (lf 113812943986823) (lf 53332555735073) (lf 3244351))) (node (node (node (lf 40134925950983) (lf 98966247473176) (lf 40134925950983) (lf 40134925950983)) (lf 91882494649641645491191848) (lf 16040845519) (lf 141303419347153)) (node (node (lf 14161240211) (lf 131954818023496) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 1761367) (lf 69827176415294)) (node (lf 1297089473536073744) (lf 140200551866551) (lf 53332555767885) (lf 3326229)) (node (lf 96768365985928) (lf 360328107062231048) (lf 1605796) (lf 3162443))) (node (node (node (lf 110512261111943) (lf 1736788) (lf 110512261111943) (lf 110512261111943)) (lf 132503030800529) (lf 101553901283135817486237712) (lf 16778936498)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 972895731106496662) (lf 141304359002353)) (node (lf 1315075283132653572) (lf 141300197744829) (lf 139103322218701) (lf 3195173)) (node (lf 4094009357) (lf 972891882211819656) (lf 1941613) (lf 3211615)))) (node (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 14027432133) (lf 1648379043718479918)) (node (node (lf 13758734477) (lf 109963242962996) (lf 13758734477) (lf 13758734477)) (lf 4094074931) (lf 8855446076609772716176) (lf 16846119099)) (node (lf 17593863946248) (lf 12953559221) (lf 123709622395033) (lf 9482770506747171700928)) (node (lf 100617059377319) (lf 14295867589) (lf 140202833862875) (lf 3260721))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 5302181903) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 139650191573046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34088551858198) (lf 51132995625029) (lf 141304224653501)) (node (lf 120958896832666) (lf 69823216705591) (lf 14967087323) (lf 3178761)) (node (lf 216195324652584968) (lf 14430101703) (lf 53332488618016) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 116558433779736) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 62127843434569) (lf 1085498367919390896)) (node (node (lf 5704687635) (lf 117661971955796) (lf 5704687635) (lf 5704687635)) (lf 8254906427) (lf 52232641372183) (lf 141304358887647)) (node (lf 12953329809) (lf 1144019871287689390) (lf 12839366271999406669900) (lf 3326231)) (node (lf 163831125229612) (lf 468418346611146760) (lf 1949894) (lf 3293515))) (node (node (node (lf 110511187370117) (lf 2031736) (lf 110511187370117) (lf 110511187370117)) (lf 8855234388183685070992) (lf 114912858284177) (lf 17181909208)) (node (node (lf 10256632912558071889926) (lf 139654083887216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 35738221977645) (lf 119311441764553) (lf 141304358969569)) (node (lf 11611218085) (lf 1153027620231151792) (lf 14832804045) (lf 3326245)) (node (lf 12685025453) (lf 745551) (lf 1639371844329504812) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb32483c079001d 0x6041584909851e 0x243634386d69217 0x4ea487c4a309c5) (w 0x1312488c203040a 0x79a489c6ad0cd2 0x1b5a1a7c34f06aa 0x1fc00749158cd2)) (q (w 0xc7c155491780ea 0x246e2d484f29233 0x247621484250285 0x77c1a081930579) (w 0x1ccc3ba879102ee 0x1c39487310e56 0x19d40c182ae923f 0x248e33886ea9243))) (q (q (w 0x1a5c492c6030d81 0x5141738138924f 0x19ac15f4929827a 0x24b633684e29257) (w 0x1b02497c283057d 0xecc27c49318d2a 0x209c3c349338b42 0x229c30188aa8f0f)) (q (w 0x230428b88c2926b 0x148446a49379196 0x1bec36249398a46 0x1bd4466493b8d2a) (w 0x1c34467493d8e02 0x24c249ec93d120a 0x20cc3ec493f8c06 0x250e0b4887a9283)))) (q (q (q (w 0x24ea4a2c6950d89 0x1c1c2e349478642 0x1a5419586c49293 0x1464470494b8df2) (w 0x1454468494d91aa 0x19ea4a6c94d0a3e 0x1464461494f8dea 0xee427b49519182)) (q (w 0x255633486d292a7 0x147c463495789c2 0x147c47c49599182 0x147c43d495b91ba) (w 0x1a54361495d90ea 0x258619d86d692bf 0x21ca4b1c6f91289 0x1d6407f496582b6))) (q (q (w 0x25a60bd81e692cf 0x79a4b5c7590201 0x86415e496d84ce 0xe5426a4219843a) (w 0x25c624985cc92df 0x153c4b9c5f70d8d 0x25de30186c892eb 0x1f7a3aec7390eb9)) (q (w 0x77c20087950ffe 0x25ee31581e692f3 0x255a4bec2930555 0x3a222c43f088a) (w 0xc84362497f8776 0x77c39e87969303 0x260e25784ce8f2f 0x1b124c2c1a505a1))))) (q (q (q (q (w 0x1a640f34987865a 0x262e19983709313 0x10224c6c581099d 0xfda4c7c56d0afe) (w 0x1d7a4c8c3f5083e 0x264e07f875f8e7a 0x1b224cac1fd03cd 0x23b24cbc5830c12)) (q (w 0x234a476c50d0a46 0x23b647688d90a1e 0x26661ca857f09a9 0xaaa4cdc297001d) (w 0xd5c0f3499d865a 0x267e37a867c86af 0x22724d0c55910d1 0x75a4d1c8a502d2))) (q (q (w 0x56c46349a584ea 0x57443d49a782ba 0x26ae2fb86c89353 0x1b5a4d6c15d024d) (w 0x180c32d49af8d1a 0x26ce33a82ce9363 0x10224dac6030cb9 0x1e540ef49b78ade)) (q (w 0x1ce60f487390f2b 0xb3a4dcc57b130d 0x26ee0d383bd1336 0x114429f84250811) (w 0x15324dec5cb0b9a 0x138a4dfc4b9026e 0x41400749c1922a 0x56c09749c38212)))) (q (q (q (w 0x2676147899c938b 0x271e0838103001d 0x27260ad8327070d 0x272e1df83b511a5) (w 0x133a4e6c1e50535 0xe7c20449cf931e 0x12c44cc840893a3 0xe6426849d3939e)) (q (w 0x275e042812693ab 0x276619d824f06e1 0x1bd438488f111d6 0x27762fb85d493b7) (w 0x174a4efc6870d61 0x126420f89e18846 0x116c302865e93c7 0x279e19d837093cb))) (q (q (w 0x27a6204839f0999 0x277a4f5c33b0579 0x109c30a49ed8602 0x27c61cc85d693df) (w 0x19da4f9c4b10811 0x145c34049f58d3e 0x27e60f286a093ef 0x27ee20089411041)) (q (w 0x12bc4e749fd8c3e 0x27fe02483c5139f 0x27ac500c66b12c1 0x1baa502c58f1407) (w 0x19441c4a078d2a 0x282e41687309413 0x174a506c0070f22 0x1f041c94a0f8712)))))) (q (q (q (q (q (w 0x10043eb872b1423 0x175c10386149427 0x81c0eb4a158ba6 0x50a50bc6150402) (w 0xcac0f34135826a 0x286e2a784d29433 0xaac50cc3191431 0x1c50587da943b)) (q (w 0x17dc3574a0b8802 0x1cb43978966943f 0xbbc350472f800e 0x259e14b8677059a) (w 0xa92510c3a31429 0xa3c1564a238506 0x289e2c784e0944b 0x79a514c5f70ba5))) (q (q (w 0x183c2ea4a2b8522 0xa6434c8676945b 0x5fc00781e7145f 0x183c2e985d50742) (w 0x28ce14182bc9463 0x28d618d832f03cd 0x26fa4dbc583136d 0x8b40534a378d2e)) (q (w 0x1cee39e873a9473 0x175c100865913dd 0x19660c185d503ae 0x131239ec2950ced) (w 0x1f041c849ef941e 0x10043eb8a0f8e56 0x28f64be800e9477 0xa540f34a3f9216)))) (q (q (q (w 0x290e25184e09483 0x28ca522c6870d59 0x5bc2eb4a478676 0x292e34b86769493) (w 0xe02526c60f0811 0x5342dd4a4f869a 0x294e52188c494a3 0x16fa52ac3010d61)) (q (w 0x18342044a5788de 0x1836331865d0892 0x296633182010cb5 0xdba52dc5010cf5) (w 0x18340f34a5d8602 0x298634e81e694bf 0x534531c30106e5 0x17bc12781c494cb))) (q (q (w 0xf72534c06714cf 0x19c535c5ef08de 0x29be07c887094db 0xb02538c0f909cd) (w 0x163c5384a738506 0x29d62fd86ae94e3 0x71253bc46f0b79 0x18f43574a798bde)) (q (w 0x29f6077811e94f7 0x16fa53fc4750b79 0x17dc3564a8188b6 0x1ccc39880069507) (w 0x1cce0b785da8e63 0x88c1c14a858bee 0x152c06c4a878456 0x17dc1c489129513))))) (q (q (q (q (w 0x1ac2545c5d50bae 0x5344ec4a8d85ee 0x230445888d7151f 0x163c5294a919116) (w 0x18408f4a53918a 0x2a5607c84e49527 0x163c43c4a978946 0x2a6e20f83a49533)) (q (w 0x63a54ec4b513e9 0x1e5c4154a9f804a 0x2084419872c9543 0x1ab2551c61f000e) (w 0x20542ff4aa5882a 0x10043eb872b154f 0x6ac52082cc9553 0xe9420289669557))) (q (q (w 0x174c2ea8025001e 0x2ab614782a892cf 0x2aac14a82ef0ced 0x3a177c1ab03ce) (w 0x68c0f34aaf8526 0x13bc27489669563 0x39443749678d02 0x283650681de9567)) (q (w 0x2aba55acab310a5 0x2abe15882ab031a 0xe9255bc1891559 0x2aee00f8ab9884e) (w 0x60c32c85d50bae 0x7944b381b0957b 0xa4c20286770d42 0x9400783a5096e)))) (q (q (q (w 0x259e02485d30baa 0x2afe34385591505 0x2afc2ea818312cd 0xee425e86cb156a) (w 0x52c2df4abf8d46 0x2304464884308de 0x213412681be9583 0x6fa561c06714ce)) (q (w 0x235c422824f00c2 0x295c4494ac39586 0x2b040a68ac31116 0x79c11682230176) (w 0x259c34e87010dfa 0xa4c20f84290cee 0x3c1d2808f096e 0x940b781830312))) (q (q (w 0x1240c885d30baa 0x2b0634286ac92cf 0x3c25b82930cee 0x2b162fb8049031a) (w 0x2144563c4710b7d 0x233c46e80bb029a 0x185438b86fd0cae 0x6c40f0822d0446)) (q (w 0xe9400f8023144a 0x2af456285d7084e 0x195e351804912ce 0x229a4b3c0e51159) (w 0x394033889d14ce 0x2b260728884958b 0x1a74565c2990ced 0x1bf452b88a6959b))))))) (q (q (q (q (q (q (w 0x227c44e88ad029a 0x259a567c55901ca 0x2afc32b8acf0e02 0x15641dc84bd10a6) (w 0x11bc1ea46578cfa 0x1e463c881de957f 0x79a3edc7db0801 0xc5c0f34acf8622)) (q (w 0x2b4e51f8ad18652 0x131456ac6690d61 0x1bd437e88fc95af 0x241438488fe95b3) (w 0x184c2ea4ad995b2 0x285e00f8a1695b7 0x17542eb8427074a 0x3c56681e695bb))) (q (q (w 0x13a456e818502fe 0x29a444b81a30d02 0x19f449e8ad90dfa 0x1240c888db120a) (w 0x12dc5174acd8772 0x6140bf800f03ce 0x19dc1788142945f 0x10241d284b50046)) (q (w 0x1adc308860f03ce 0x17542eb86bf0d7a 0x29a444c81a3145e 0x24f456c86f511ba) (w 0xefc1dc80490322 0xe92566c4bd159a 0x2b3433e4add804a 0x2b7e101818e959b)))) (q (q (q (w 0x23044448a6d1191 0x10a404780ba95c3 0x3a047c025083e 0x2a4417782970316) (w 0x6ac1af82cc95c7 0x2b8c33b86991522 0x2a46384870d0d96 0x2b84571ca6910d9)) (q (w 0x1c243868191074e 0x1a0427784e91522 0xee432b8acd0cfa 0xaaa548c04910a6) (w 0x273433b4ae58406 0x63417786b70362 0x2c012818b0ba6 0x88c0478ac2939b))) (q (q (w 0x6c42e98409045a 0x19dc17786b70d2e 0x3c56282930312 0x235c4648893139a) (w 0x214c02481911522 0x1c340b783bf0772 0x13a4277867d0e12 0x124517408f8d02)) (q (w 0x19f2047c08f0346 0x1dd40bb422d8e12 0x1c394872b139b 0x2a46386867c945f) (w 0x2b0e15486b90ced 0xa6a562c14d10e5 0xbc40f340d581aa 0x1adc308854d0cee))))) (q (q (q (q (w 0x28c42ea84090d7a 0x13b427481a30092 0x102214dc3bf0d02 0x2112518c4b5145a) (w 0xa6a573c46f08ea 0x51214dc67d011e 0xa041574ae9812a 0xe9c536886c95d7)) (q (w 0xa6e14d885315db 0x21d2577c6110ba9 0x27aa14dc3b90536 0x2bbc1774af18502) (w 0xefc518868109de 0x229c5788ac295e7 0x232445c833b1466 0x64433e870d0e12))) (q (q (w 0x2b34047829b15e6 0x1b5a14dc8530cae 0x28c414d4ac38cd6 0x1312047c3bf011e) (w 0x2af40d8429b8aae 0x1cac39480069463 0x2202566c0f50e57 0xaaa047c657011e)) (q (w 0x1ca232bc28f15a2 0x290a394c007141e 0x3bc2734a0f8b1e 0x2bce1c484c495e3) (w 0x2bd62ac85f713dd 0x1bcc57bc5870b75 0x1a1451f81b10456 0x2bd435a86ad05ee)))) (q (q (q (w 0x15642ee80491136 0xe9c54b814d0946 0x2be614782aa95eb 0x12ea57dc3571211) (w 0x19dc37980d30a8a 0x80c57d82c914c2 0x12f41478af9144a 0x177457a81ab10de)) (q (w 0x22fc0d5865695eb 0xe9c54b8af5115a 0x2bd638088728caf 0xe9c51386571106) (w 0x19f443c80e50946 0x195e429808f1102 0x27ba569cad30361 0x1ad435885f70cd2))) (q (q (w 0x2bf607a811e95f7 0xd0a57fc70d10e5 0x1bd44414b018f6a 0xe9c2518a271607) (w 0x28144384b0590f2 0x23c5828656960f 0x195e25184e4811f 0x21e2582c6950dd9)) (q (w 0x23c33e4b0981f2 0x2c2e5388878811f 0x87c30f83371541 0x21d2586c6d30dae) (w 0x140443c4b0f876a 0x2c4e04788769623 0x102258ac54f099d 0x133c2128b178ad6)))))) (q (q (q (q (q (w 0x15f458b4b1989a2 0x14042578b18962f 0x234a54cca99077e 0x2314475888f14d2) (w 0x6445718b0e9637 0x2b8e02483c5034e 0x2c3e0f386b70e79 0x145c384870d15c1)) (q (w 0x2b84571887c95c3 0x1c241d385010a2e 0x69c429867d1626 0x280c4384ae18d02) (w 0x1c3443981911532 0x2c0c33e8ae11626 0x286451f4a998cfa 0xa3c50e4a3f8346))) (q (q (w 0x163c2de4a1d8362 0x2b8e259800e95c3 0x1240d381a315a5 0x2c760c6800e95a7) (w 0xb0258fc6770966 0x175a590c4e50cda 0x2c960078b238746 0x2c7a593c2ad0526)) (q (w 0xa9e0248b27054e 0x2c82593c66d09c9 0x1bf458d8b2981f2 0x19f415386a10e02) (w 0x2b4c4298191074e 0xf1420381e51532 0x6ac438804913ee 0x2cae2808680854f)))) (q (q (q (w 0x9400742a7854e 0x1241538aae965b 0x79c1748b1e854f 0xa3c51282ab0406) (w 0x12456982a70362 0x2c4a047c08f10ee 0x214c58582a79656 0x145c4e94ad3874e)) (q (w 0x21c24e9c049078a 0x14044ff4ad395a6 0x29824e9c9d30772 0x10040d187df0e72) (w 0x156c2a98b291636 0xcd437986850d62 0x1bf451983330672 0x214c2ee8191074e))) (q (q (w 0xed41df84330602 0x2ca4478473988a2 0x274c1df873913ff 0x2b4c5898191074e) (w 0x2a64440885310e2 0x6441d38b288e73 0x14044e74b0b90a6 0x1ce458588c5077e)) (q (w 0x27fa39cc8711626 0x6441d389d3077e 0x1ce43808b1310a6 0x16e239ccad310e2) (w 0x2bb443a49cf8b1e 0x1c5c340851710fa 0x1ce40d38b1310a6 0x9c613880bc93a7))))) (q (q (q (q (w 0x13524e9c9d310e5 0x2a6444049ff8746 0x13342a786b095a7 0xe563428671072a) (w 0x1504576c3990999 0xf1428b83950812 0xe5633883010092 0xb340f186dd0d41)) (q (w 0xbbe339867105de 0x81410180cf0285 0x29841d185d5001e 0x134c2fb85af0e46) (w 0x2d409f46dd8ce2 0xbcc174827b0286 0x1bf432f86a103c6 0x1abc2a785f70dba))) (q (q (w 0x2d634283650d62 0x2d213dc06710d9 0x101c22482ef0602 0x2a642ee8049072a) (w 0x1ce40d581a71626 0x2d615389d315a6 0x1a0433b84c91429 0x16bc39186f3058a)) (q (w 0x287c32f42c586ca 0x53418083730472 0xd9439188830d0e 0x214c22485af1532) (w 0xb12177cad30bba 0x177417786fd016a 0x11442018b131532 0x163c44c40b58e72)))) (q (q (q (w 0xa5c33b42c5911e 0x2d443742ef8966 0x274c43740b5811e 0x2222047c08f016a) (w 0x19f205ac8af034e 0xa9c1e2408f811e 0x2c4c4fb8049011e 0xa9e28d8680811f)) (q (w 0x26c24c4395811e 0x1b760ac80b7017e 0x1bd42518a271159 0xe9c45088ab1146) (w 0x23c340850f072a 0x281450788b28e73 0x51c4ed49d39106 0x12c0328849017e))) (q (q (w 0x223c47588b514ce 0x143c33c89d311da 0x24f24e9c6f50e12 0x6ac4e988c314a6) (w 0x1c3451f8a1d0446 0x115422483a70322 0x1a04291850f078a 0x24f24e9c08f0092)) (q (w 0x2fa49ec8e5141e 0x19442789db82b2 0x225c1118a670096 0x24f455e81910362) (w 0x236c0478049074e 0x1c5c50288cc927b 0x22f449e88fd15b2 0x40c25d493d8322)))))))) (q (q (q (q (q (q (q (w 0xb8c17489090cee 0x2894155820303ce 0x23bc49e828f0356 0x112422a873913a6) (w 0x143c29183c5080e 0xe5404780490d02 0x143c34043958cfa 0x70a49ec08f0e73)) (q (w 0x1e405c49d39492 0x2bbc25d8b0e943b 0xe94012800b0baa 0x2c25d8676943f) (w 0x18440f3818f052a 0x28fe2e985d70d6e 0x28fa524c06514cd 0x6ac14e8881143e))) (q (q (w 0x1241e284070806 0x19f41ca81a7127a 0x287e2918680872b 0x23c1538395011e) (w 0x28fe54f85d2872b 0xe5443c8191160d 0x2bfc33e4395927a 0x19f21cac39514a7)) (q (w 0xe561ca8a999606 0x220255ec2090c29 0x143c43c4395872a 0x25844394ad38d02) (w 0x2bfe550861e95b3 0x23c1d38a0f15a5 0x2c2e1538876960f 0x2c1e5838b0f811e)))) (q (q (q (w 0x19da589c4af09e9 0x1aba58dc2f305e2 0x220a58fc5fb060a 0x25043fb4b07960e) (w 0x2ca62cd89418802 0x2bea50ec0951439 0xb9c1984b2f8602 0x51409e81ff05cf)) (q (w 0x18542e94331817a 0x28741d283310132 0x1c0437e829d0d46 0x51c1e38331897a) (w 0x112422a85851076 0xf1c1e28403080e 0x12f435185af0092 0x2240974a1d829e))) (q (q (w 0x20ea599c5231663 0x148c0974b35829e 0x21d459bc08f010a 0x23c5838a1d166a) (w 0x2cda50ec147072a 0xcc259bc08f02b2 0x56422a84490806 0xf1420184070b0a)) (q (w 0x1a8c2d78049166e 0xe540478b07097a 0x2cde12683728663 0x15642df84751075) (w 0x2cee129883a9673 0x28741988b3910f9 0x21cc1ca8b070dfa 0x2c1a198cb070e02))))) (q (q (q (q (w 0xcc45874a1d95ea 0x2bd6237887c8663 0xcc2583c46f0b71 0xcc6437808f0e72) (w 0x290c587c58f1105 0x2b3e18e8ace9673 0x276a59ec18d0559 0x292453388470096)) (q (w 0x281447386fd11c6 0x68c0d5888d1166 0x112456881910446 0x287402483c508aa) (w 0xa9c468893d11be 0x23c19886810a46 0x29262fb86b4940b 0x19cc37987230cbe))) (q (q (w 0x2cfe17b83650d46 0x21e25a0cb1d0559 0xe9450a86fd1672 0x8ac59f8b410016) (w 0x156415383a70446 0x112450e8aaf140a 0x148c1e2840308a2 0xcc4047893d0d02)) (q (w 0x1242ee85af0d46 0x34c25d46fd872a 0xb8c33b8aab140b 0x289410181e705d2) (w 0x2abc37e8a31051e 0x1a0429183c5080e 0x12449e82a70662 0x19f41ca86a3011e)))) (q (q (q (w 0xcc621385d4811f 0x185450a8a9f0ba9 0x1bf61c484d4872b 0x220c37f808f10f5) (w 0x12bc268493d8cfa 0x198c211865c943b 0x29e60338a789463 0xd3a557c0670389)) (q (w 0xc7c1c0838704da 0x2cfe283867e9673 0x1b0c33981fd0551 0x144c33f4b418402) (w 0x2d0e38a867c8cff 0x2d161a6835103cd 0x9fa5a3c63103cd 0xe141c0822903fe))) (q (q (w 0x2cfe38c8b3e9693 0x79a5a5c5a109e5 0xe141c081ff0626 0x12d42ce84f2969b) (w 0x43425b84f6969f 0x2d4e086800e96a3 0x2d561c381fd0561 0x2d5e03380611089)) (q (w 0x2d66189832303cd 0x1f0a5adc3890bb1 0x12416747c39066 0x114c31a4b5d808e) (w 0x2d86132838496bf 0xe141c3835116b1 0x79c5ac8a4e96c7 0x293e5b1826f04ca)))))) (q (q (q (q (q (w 0x172a5b2c6870da5 0x16842e54b678902 0x15a42e34b698902 0x1fc0974b6b8b3a) (w 0x2dbe1d385e896db 0x153c26a4b718c2e 0x1c5638a868296e7 0xf7a5bac5210d01)) (q (w 0x2de60328b7788e6 0xaaa5bdc2230709 0x9bc0f34b7d8ce6 0xe041c3834d06a2) (w 0x2e061d385e496ff 0x79a5c1c1ab0595 0xd4c165434d869a 0x2e1e27e8b12970b))) (q (q (w 0x177a5c4c01d0561 0x17dc2ec4b8b8c2e 0x2e3e30186c2971b 0x17924cac2251329) (w 0xa444ca4b91807e 0x2e4e1c382ab0562 0x1bb25cac38907bd 0x2e5e1a783850452)) (q (w 0x13e239dc73b000d 0x1941ef4b998b46 0x2e761328ace9737 0x2dee1a88b7b0595) (w 0xe1c1c28351159d 0x23fc1288850973f 0xd7e171835e9743 0xb2a1abc35906ad)))) (q (q (q (w 0x8ac1674ba3845e 0x24241af828f1212 0x1b0430188c886bf 0x2e9e1de83f6974b) (w 0x13d2572cae50559 0x185c3794ba98b46 0x93c126884c9757 0x2ebe11182d0975b)) (q (w 0x1b1a5d8c3571211 0x9f25d9c5f70d0a 0xd7c1554bb583fa 0x2984376435f851e) (w 0x2ee624983f6976f 0x79a5ddc573099d 0x2e2a5dec325062a 0x8a45824bbf874e))) (q (q (w 0x2ebc1c24bc1977a 0x185c2f44baf86a2 0x2f1634386d49787 0x29825e3c3bd1771) (w 0x2f2637886ef0c56 0x2f2e2f885ed11ad 0x2e765cf8b9d16fd 0x2e7e18e826f070d)) (q (w 0x2e4e1908b930701 0x2f3614782930229 0x24ca020c0411471 0xbc406a49338a0a) (w 0xbc62818a1c81ab 0x1112195c32b1681 0xdec5e044458b2a 0x1cde39b800686f7))))) (q (q (q (q (w 0x1a396c72d000d 0x1e340ef40078e6a 0x1e363c781de8e6b 0xa320efc79303bd) (w 0x1e94146478f8f46 0x1e4e3eb8400851b 0x10023d1c7d90801 0x1f7c20047a58fba)) (q (w 0x10063f084008faf 0x12b23ecc7eb0959 0x1fa425647dd8fda 0x1f7e40385ce895b) (w 0x173a3f0c80b0b9d 0x20242e747e9900a 0x173e40185ce8fd7 0x1a4a3f6c8370d25))) (q (q (w 0x20d434948039062 0x1ece41787b28d27 0x1f2a3c0c82f0f01 0x20bc40f47cb905e) (w 0x1cd64178734900b 0x12b23c9c82f0f25 0x20bc2e744ad905e 0x1d3e419874e8b9f)) (q (w 0x1ea23bbc8330eed 0x20cc40b47a99066 0x1cb6419872c900f 0x1e8a3c6c8330f19) (w 0x20cc3f447a39066 0x200e41988028fd3 0x1de23a8c82d0ea1 0x20b43c24779905a)))) (q (q (q (w 0x1f1641687c48f0b 0x20423e7c82d0f9d 0x20b43ec4809905a 0x1f7e41687de8fb3) (w 0x20923bdc8270ef5 0x209c3a3480b904e 0x1e7e413879e8e8f 0x1a3e8c8270fa1)) (q (w 0x209c0ef4007904e 0x1e9641387a483bf 0x1d923aac7ff0ea9 0x1ffc3b847658ffe) (w 0x1f1e3ff87c68ee3 0x1f9a3e9c7ff0fa5 0x1ffc3f947e78ffe 0x1ff63ff87fc8fe7))) (q (q (w 0x1f5a39bc7ff0e6d 0x1efc3de47d78ffe 0x1dfe3df877e8f7b 0x1e2a3b3c7bf0ecd) (w 0x1efc3ab478b8f7e 0x1ec63df87b08eaf 0xb423b9c7bf0ee5 0x17bc5bc47bf9556)) (q (w 0xdd61ba837a8fff 0x153c1bdcb8d0d69 0x1d45e3481189aa 0x207e1cd800e902f) (w 0x15cc26784d50966 0x124c1ce83f8904b 0x20b60d385e4904f 0x196e302848d0cb5))))))) (q (q (q (q (q (q (w 0x20be2cf85a50811 0xab2418c2090d89 0xb32419c1830526 0x188c32e483586ae) (w 0x1bbc119835a906f 0x1cc251cc695140e 0x139c2558aab875a 0x94c1b84b4189c6)) (q (w 0x169424085c296f3 0x181c0d18a608b87 0x188c41b86ed0bc2 0x2f1e0d385e09783) (w 0x2ef41ba83550709 0x98c136834c86eb 0xe121a6c3870702 0xe242694bcf86a2))) (q (q (w 0xdd61ba838097a3 0x17a45e9c6170da9 0xa0415f4bd58d0a 0x2f660a68a5697af) (w 0x8c61128231016d 0x2f6e25384a51415 0x26225eec46f07bd 0x262636486c50402)) (q (w 0x79a5efc6950ddd 0x1cc25f0c26d04c6 0xccc1be4be381e2 0x26be2c589ae97cb) (w 0x2f9e230846b0801 0x19325f4c0cb0265 0x7124bac5bf12ea 0x2fb608f8beb8576)))) (q (q (q (w 0x1d6a5f7c24f06e5 0x46415f4bf1800e 0x4645eb82ae97e7 0x1f5c40d860097af) (w 0x2fde14582be97eb 0x15442624bf981e2 0x15442c585ba97f7 0x2ffe0ce81c097fb)) (q (w 0xd161a281dd0691 0xd2643883531105 0xafa600c5a70811 0x8a45da4c038cda) (w 0x301e02581c6980b 0xc34604c1df0f59 0x302e0038752861b 0x246a606c42b0d89))) (q (q (w 0x2ecc3694c0f8766 0x19ac15e4bb38c8a 0x304e0cb82c09823 0x1ee04a807b0181) (w 0x191260ac6fb17bd 0x11ac2df4c178bee 0x2f8e07a8be29833 0x20ea60dc067023d)) (q (w 0x15642df4c1d82be 0x1cd43d38306983f 0x1ee2611c2db1843 0xb5c612c34703be) (w 0x1ad461186ac984f 0x30a627f84ce9847 0x1df2615c68b0d61 0x2d4a616c1790e6e))))) (q (q (q (q (w 0x85436a4b53821e 0x85436c4c2f8426 0x1bec4af4c318426 0x8446088c2e9867) (w 0x1cd43cc4c118426 0x1f8a12dc25b186b 0xee427947e38f26 0x30e637b8a06986f)) (q (w 0x2862575c16f15d5 0xc745e44c3b845e 0x30f6382835306fe 0x30fe10982110585) (w 0x1ad2620c2130579 0xbec6154c4383da 0x302e60580ec988b 0x1792623c32115f1))) (q (q (w 0xb7c1a34c498772 0x313631186629897 0x22f445787111171 0x1fc406e8562989f) (w 0x31463ed87a50e62 0x1b12614c4af1851 0x1b5a629c2af0ce6 0x315e19b8c558d1e)) (q (w 0x316637b86fb1191 0x3164467871111fd 0x2334382890498b3 0x1bc262ccc5911fa) (w 0xee42ef4c5b8c46 0x134a62fc62318bb 0xbdc1b74c61895e 0x319603383dc98c7)))) (q (q (q (w 0x16442de84390da5 0x31a619b836e98cf 0x302a635c45d07b9 0x14c57e4c6d818a) (w 0x31c600b81c298df 0x1c9a621c1ef1885 0x31ce37786f30c46 0x31d625784ff12a5)) (q (w 0x1b5a63bc5871219 0x208c30f4c798666 0x31f62c886d698f7 0x281a63fc68f0da9) (w 0x1bdc4a24c818c52 0x103420889129907 0x321e0fc8aa8990b 0x31a2644c6890d61))) (q (q (w 0x9143ca4c6985f6 0xcf41b84c8b8476 0x323e0d585e0991b 0x9bc5e44c918c4e) (w 0x30f63828353187a 0x13ea649c7b90695 0x315c4bc4c95895e 0x326625284c4992f)) (q (w 0xafa64dc6990d8d 0xd3c5e44a019402 0xd3c5db4c9d8e0a 0x2ede382826f04ca) (w 0x102264fc31f15f1 0x188c5184ca18d2e 0x328e3828623176e 0x30de27f84af186d)))))) (q (q (q (q (q (w 0x1022652c6170da5 0x12242044ca78c4a 0x1a643614ca988fa 0x32b61c483da9957) (w 0x32be2c8858b0fad 0x32c62c8858b0fb5 0x257a5fdc4a517f5 0x18843234cb38dea)) (q (w 0x32de22986f2996b 0x16fa65cc5590b75 0x9940f34cbb88da 0x19cc1564cbd84de) (w 0x3bc1d384fa997f 0x330e2ac88bc9983 0x1022662c31f0561 0xc0c1b94cc78766))) (q (q (w 0x332e1dc84f89993 0x6c2500c33b1401 0x33362f285df045e 0x333e1fb801f07dd) (w 0x13e2606cc0d1965 0x3a668c3bb021e 0x26c0a24cd3896e 0x335e226863499ab)) (q (w 0x16f266cc7d50761 0x336e22e83d50876 0x47a546c6851519 0x1f1c40d4cdd87a2) (w 0x6466fc5ff0722 0x169c2794ce183f2 0x177c49e85e099c7 0xc04357493d8d96)))) (q (q (q (w 0x2a9e39a8aa699cb 0xdba673c6030d8d 0x7941b04ce98676 0x1d4007435d86ba) (w 0x2d461dc8b5086c3 0x1c1c1a7831d16a9 0x33ae38786c096ab 0x1352676c58709c1)) (q (w 0xd4c1ba4cef8ae6 0x2ef465e8bce86eb 0x2d325bfcb7f062a 0x2d363838353175e) (w 0x2e425d7c623176d 0x18143324b91807a 0x2f3e08584f4976f 0x2c121bac6fb06e9))) (q (q (w 0x1c445bf4cf18df6 0x33ce23a864c96ff 0x2e5e1918b9716b1 0xe025c6c3891719) (w 0x33de5cf8cf5869e 0x33e6094803b025d 0xdf267dc68f12f1 0x6242ea4cfd84da)) (q (w 0x17ac4494cff8c0e 0x340e2e884d29a03 0xaac33986750d8e 0x177c04785e09a0b) (w 0x34261c48a289a0f 0x13525d1c2331745 0x6bc2f24d0b8732 0xc9c2c0893a9a1b))))) (q (q (q (q (w 0x344607c84e29a1f 0x1cea689c6190da5 0x2d0468ac0f301ee 0x111a68bc7db0802) (w 0x111e30c83a9088a 0x298268cc50b0d01 0xd5c37886ef1746 0x2bb62888aec9a37)) (q (w 0x260a68ec5111a15 0x18c5bb498389fa 0x347e2b986c896ef 0x16ea55bc329156d) (w 0xdca690c5530b12 0x172a691c3031886 0xbb44ca4d258926 0x4ba693c3870702))) (q (q (w 0xa4c5964d2980fa 0x1b52695c2b10556 0x185c6834a7b94f6 0x34be28a84ce9a5b) (w 0x1722698c39b09a9 0xed42ef4d33892e 0xac269bc62f1a6b 0x188c3754d398306)) (q (w 0x27604e89289a77 0x1bc269ec4810811 0x35063148d3f8b4a 0x1b226a1c207031d) (w 0x351e3018d45864e 0x4aa6a4c2751391 0xc9c3624d4b8112 0xac26a7c6fb1a9b)))) (q (q (q (w 0xee41fa4d279a4e 0x354e2c086c69aa3 0x184434a83250d85 0x355e3bc81769aab) (w 0x1b1a6acc6951371 0x1c2c4dc4d5b8c1e 0x13d422884f69abb 0x35860b481289abf)) (q (w 0x246a6b1c6f517bd 0x9341b84d65877e 0xbcc17686ee9acf 0x35a6343896085e7) (w 0x35ae29087190d05 0x17226b6c2830cdd 0x15c426a4d6f82c6 0x35ce28387149ae3))) (q (q (w 0x35a26bac6030ba9 0x140c4c64d778b1e 0x11f41fc4d79895e 0x35f61dd89909af7) (w 0x17926bfc3211a71 0x171a6c0c3bd0352 0x34726c1c71302d2 0x121c2e24d858aea)) (q (w 0x362618f8d389b0f 0x3626c5c2750cc9 0x36360828293096e 0x32aa6c7c4b3099d) (w 0x8943304cab8c06 0x209e03f88269b23 0x27526c9c20b0c29 0xcec1b64d958966))))))))) (q (q (q (q (q (q (q (q (w 0x167c34d854c9b2f 0x366e03f83f09b33 0xafa53ac30314e9 0x367e1418d9d8676) (w 0x1a1c3374da181f2 0x94c239864a9b47 0x369e127864a9b4b 0xac26d4c4b712a5)) (q (w 0x60c6d5c5d50d7e 0x36be34a8b8e9b5b 0x2e3a6d8c32d12ed 0x198a6d9c695065a) (w 0xe642e94db588fa 0x36e6316865c9b6f 0x342a6ddc15b027d 0x15642624d0b8a32))) (q (q (w 0x36fe25a84f49b7b 0x350e2eb8d430ba5 0x74a6e0c49307f1 0x17dc3264dc3834e) (w 0xccc1b64dc58d8e 0x372638789769b8f 0x1a5430186f70d81 0x37361a982d09b97)) (q (w 0xb3a6e7c08907f1 0x161c2e24dd1834e 0x3756044812c9ba7 0x63a640c5a51901) (w 0x1f9c3c44dd7840a 0x60c5124dd988f2 0x376e49682c0944b 0x13e427a83c319a5)))) (q (q (q (w 0x334e114863489eb 0x37760c182910551 0x19724b6c25d12d9 0x1b2451a862704c2) (w 0x106429884009bbf 0x179e31185e69bc3 0x378e19f834112f1 0x17542e98203153d)) (q (w 0x379e30189771bcb 0x5344294de98e12 0xc9c38886c89bd7 0x79c51a8c9a9bdb) (w 0x37c073873a9bdf 0x37ce2ac8ad69be3 0x121e23d84870811 0xafa6fac3571609))) (q (q (w 0x79a6fbc0f9125a 0x1b14360820905c6 0x3942c088e29bf3 0x5c39d8de09bf7) (w 0x37f615286b10d5e 0x1ac2671c4b519c5 0x2142924dff860a 0x13e2700c1250252)) (q (w 0x1762701c10b0a12 0x304c0bb4e058c26 0x1e4439b877901fa 0x7d435a4e078f2a) (w 0x2dea704c305054a 0x2d645cb8b7b8ce6 0x2e5e1a987070702 0x3f4160803709c9))))) (q (q (q (q (w 0x383621a83ae9c17 0x270619d858f1381 0x277a707c41f0cbd 0x33c0894e118a9e) (w 0x1f3c4114113834a 0x25564aa84e29c27 0x275270ac18915dd 0x2c1270bc4af09fe)) (q (w 0xbdc3634e198c46 0x19341b9854f0bee 0x94c23a814f0b7e 0x387620a83d49c37) (w 0x19f270fc1690709 0xc741a74e218dfe 0x1a1c2c786d29c47 0x389e380867c9c4b))) (q (q (w 0x3772714c5ff0d5d 0xf242dc43118622 0x2bde0a38af69c57 0x2e7c567834f16c1) (w 0x14644ea4b6199ee 0x33de22983c4973f 0x1cc0924e2d8bc2 0x1912718c1071c5f)) (q (w 0xe642694e338c2e 0x36d63148db49c6b 0x24f271bc0f91bb5 0x14843414e398c46) (w 0x25c628f89709c77 0x2cc271ec3270701 0x2242924b318a3e 0x339a71fc129024a)))) (q (q (q (w 0x16f2720c4c50a9e 0x155c60c4e4382a2 0x391e37b8b8e9c8b 0x1b12724c4cb0ba5) (w 0x112c2e64e4b8b02 0x393e346866e9c9b 0x2942728c40f0ac5 0x19a45134a518b1e)) (q (w 0x2552729cc67086a 0x3bc72ac4e716e2 0x36a272bc58f05a2 0x12343324da9820a) (w 0x14344a94e598c12 0x396e1938b8e92a7 0x35526c9c42f1b25 0x1bdc70c4d558df6))) (q (q (w 0x365628c8d949c33 0x205a6d4c50d1b51 0x1c0c2e148178a3e 0x209e28f88268b87) (w 0x36ea6d9c6f71b65 0x15ac4934dbb863e 0x209628888248ad7 0x2d82493c6951819)) (q (w 0x56c5cb4b618e0a 0x30361258cc8972f 0x111a5a6c1631699 0x100c24e44478b2a) (w 0x1bd4493449d893e 0x249e2ae8c84893f 0x3a223c45f088d 0x155c2004c8580ee)))))) (q (q (q (q (q (w 0x15ec6d84e5d8aa2 0x314c3388d029cbf 0x1604629c6c50d92 0x282442e4d03865a) (w 0x1f843374a0996ae 0x3ec15b873b16af 0x1384271890d075a 0x1f8215bc4a3071a)) (q (w 0xadc2624e618f2e 0x1be450342b78946 0x34ce3818d329cc7 0x261a732c0f9121d) (w 0x1b22733c6970ade 0x109456e4e69884e 0x1392736c5d51cd7 0xaf2737c4ab01e6))) (q (q (w 0x2f42738c2d705b2 0x13841ea8bd18942 0x39d63eb87ea9ce7 0x3cc2714e77888e) (w 0x1cc0d281d29cf3 0x1e8c3fb85989cf7 0x39fe25a84fa9cfb 0x3a0620085550989)) (q (w 0xb02741c73b0e52 0x1312742c0fb0516 0x1882743c55d154a 0x1d340744e898436) (w 0x10dc1ee4e8b8e56 0x5e2746c3a91486 0x3746164e8f83d6 0x70c0f580e301ca)))) (q (q (q (w 0x4a2616c067038a 0x5a40974e91820a 0x2c3c43c4e938a2a 0x1b6e36d86769d2b) (w 0x17a274bc833001d 0x11c446b4e99968e 0x39342e34e9b88ea 0x3ec07e8e8a9c9b)) (q (w 0x168c27d4e9d81f2 0x12342bc85c89d3f 0x14cc29c85b89d43 0x84410d864a9d47) (w 0x344e3348d129d4b 0x191432581ef17e9 0x1f7629c87dc9d4f 0x402754c3030d61))) (q (q (w 0x40615f82bd0066 0x3aae01d803f09f1 0x1b4a5a7c3b9169d 0x1b52756c68d0b26) (w 0x1f541d74eaf9256 0x164c2ca89789d63 0x3ad624184089d67 0x103c2dd4eb7891e)) (q (w 0x11744bc4eb98b7a 0x3af607784e29d77 0x3afe39b87890335 0x3944760c7a50fe1) (w 0x3b1629f85ac9d87 0x2a8a763c9f111a5 0x2a8e513843d075a 0x192a764c72b0e7d))))) (q (q (q (q (w 0xcd46454ecb88de 0xf52766c36f06e6 0x28ea767c45d0752 0x57c1c14ed188de) (w 0x3b566aa834e9da7 0x73a734c4251cd1 0x1b0276bc1d5003a 0x14242e64ed98ce6)) (q (w 0x8240a24edb82d2 0x3aac093420b8416 0x42c1664edd8212 0x42c5894edf8cea) (w 0x1e4c3f7855e9dc3 0x28ba29bc5371dc7 0x2da517c2a5002e 0x3b9603c8be1012e))) (q (q (w 0x28ca773c18b0bb5 0x378c4bc8bc50436 0xc1417e855d0aaa 0x1b4c21b86449dd3) (w 0xea42704eeb8c32 0x37c43f04eed8b2a 0x77c6494eef875a 0x3bc61e185e49927)) (q (w 0x3a2a779c50d13ad 0x16243ed4ef5818a 0x85430f4ef78b1a 0x67e0cf8a409df3) (w 0x20d2520c2d1059a 0x1bca0cfc2d1033e 0xe2c505483586ae 0xe6c28c84d49df7)))) (q (q (q (w 0x3bfe0c88b6e9dfb 0x3c0614180f9057d 0x2432781c1910bd1 0xfc1e24f059d2a) (w 0x178402485de9e0f 0x1f6c3e783ae9e13 0x3c3608582ce9e17 0xade343858f056d)) (q (w 0x25e25adc16f16b5 0x19c5ca4f0f8bf6 0x3c4e39d8eb09e23 0x17a416983a715e1) (w 0xb043368a9495e3 0x28fe51f85d49e2b 0x19ba78bc4ab0cdd 0x3ec2714f198fbe))) (q (q (w 0x163c07c8a009e37 0x3c7656182bc9403 0x300e07c8c031529 0x1e5a78fc33912f1) (w 0x32c2790c2f905fe 0x5341b84f238e62 0x3c9e39d87d49e4b 0x1aa4b5c72d12d5)) (q (w 0x15543564ec99d92 0x19c0e34f298d12 0x3cb606f872e9e57 0x1aba797c2a306e5) (w 0x11bc4e74f318d0e 0x3cd6233864c9e67 0xa9279bcbe30f21 0x1f3c1d84f39850a))))))) (q (q (q (q (q (q (w 0x3cf614482bc9e77 0x326279fc5931415 0x1f8c23c4f418aaa 0xf7c20985be8fc7) (w 0xcdc63f4f4388ca 0x3d1e30c864a9e8b 0x7127a4c06707bd 0x65c3984f4b842e)) (q (w 0x93c1b64f4d8f22 0x1a2429886ac9e9f 0x3d4e08c890e9ea3 0x16ec2de855317cd) (w 0x1a2c17e86ae9eab 0x3d6630d87909eaf 0xdb27adc0470789 0x3d7e1818f5d8496))) (q (q (w 0x192c7b0c1ef0c89 0x29760a68a5c9ec7 0x16fa7b2c13305c1 0x9044bc4f678aae) (w 0xb478a4f6985f2 0x1e0a7b5c0f9005e 0x103c3264f6d8f1a 0x3dc6199836e9edf)) (q (w 0x17e4356840f0c89 0x10dc21d83d49ee7 0x66a7bbc3891eeb 0xcdc3ca4f6d9eda) (w 0x128c7434f79867a 0x71c0b88f789ef7 0x3df6126806506da 0x35127bfc01f09a9)))) (q (q (q (w 0x176a7c0c7130af6 0x64416143e587ca 0x3e160f582a49f07 0x32ea7c3c54f1e65) (w 0x87c3254cbb8ab6 0x3e2e07e87309f13 0x28ca7c6c3350f21 0x355c3c84f8f836a)) (q (w 0x28cc0da82a49f23 0x4027cac36d1f27 0x14346a54bf197e2 0x3e5e0fc864c9a97) (w 0x13ea7ccc15b0251 0x53c6b34f9b8cea 0x3e7607387309acf 0xbc7cfc0370389))) (q (q (w 0x10dc3254fa1875e 0xd477a4fa38882 0x128c48784e11f4b 0x3ea600d81c69f4f) (w 0x1cea7d5c43b09c9 0x1ca42624fad81fa 0x249c2fc864c9f5f 0xe442988c989f63)) (q (w 0xdb27d9c7c90802 0x3ed614682dd05b2 0x3a063e483911d01 0x2d927dbc5350cdd) (w 0x16542708fb9887a 0x1e943f885609f77 0x3efe1ff85609f7b 0x13827e0c2170381))))) (q (q (q (q (w 0x14c7cf4fc39c1a 0x3f1668a873b09ca 0x208c3c88ef918fd 0x32262aa8c889f8f) (w 0x16ec21a85510fb5 0x128c2de84e11d72 0x1b1c60b88c89f93 0x3f2e46786951906)) (q (w 0x6727e6c2dd0519 0x3f3e0e181c70422 0x3f462b485790811 0x70a030c061038d) (w 0x14c2728fd3806e 0x1fbc2b04fd581ee 0x1b1c34286d29faf 0x397e3878e5e9fb3))) (q (q (w 0x21ea7edc8f911fe 0x22fa7edcfdb12c6 0x3f6a6d9c8b91b66 0x1a2c7144fdb865a) (w 0x1e4c4bc88151c53 0x1a2c3574fdd8aaa 0x7140ec819c9fbf 0x3f867e78e8f02f2)) (q (w 0x1cb439b87830efa 0xa74071811b1fc7 0x3f9607b80f301f2 0x1c4c43d4fe7921e) (w 0x10043c58fce9fd3 0x1c1c45b4feb887a 0x1e4c7ee8fd69fdb 0x3fbe5f482e09faf)))) (q (q (q (w 0x21ea714c2fb1c51 0x10542624ff182c6 0x1cec7478fd49fe7 0x3c4a7e2c77f1f8a) (w 0x1de47e34ff58876 0x8ec7478369049e 0x3fd47ea8fa103d6 0x1f54272843b023e)) (q (w 0x14c7894ff59f8a 0x16644398ff59fea 0x10042078f491002 0xa7407180dd1f8a) (w 0x128c7f284e50876 0x39742618fe70a62 0x3f147f384e50876 0xa7407180dd1fca))) (q (q (w 0xcec36a4ff78946 0x3fee349866e9ff3 0x3ecc03383ad1fc5 0x3fd27fec59907fa) (w 0x10ec2c984010716 0x38c06e8fc509ca 0x139421d8ffd0946 0x38c06e8fc51002)) (q (w 0xe2c7894ff58946 0xcec16181970802 0x128c272843b0b26 0x71c0b782ac9ffb) (w 0x19bc14082891916 0x19c1d687e10e6e 0x16641fe853b1f66 0x10ec4398ff51ffa)))))) (q (q (q (q (q (w 0x3f144008fe709ca 0xa7407180dd1fca 0x3fd62518ff7098a 0x71a7ffce330de5) (w 0x1a2c18381f103da 0x3f547478fa0a003 0x1e9c3d6872b0ef6 0xe423d6cfc50faa)) (q (w 0x16fc0339003881a 0x3fd4439814d023e 0x3747f28fc50f92 0x3fdc262829d01c6) (w 0x2be44384ff58946 0x2bac7ea4ff7863e 0xc7c575cf131c16 0x128c272843b1fee))) (q (q (w 0x3d2420784009fab 0x10ec26185311faa 0x38c06e8fc509ca 0x10027fbc4a3053a) (w 0x7cc05850058b26 0xa243ca8247038e 0x40142cc853b0cde 0x55c7f081930146)) (q (w 0x1d243b587830efa 0x1f843968737185a 0xe2c1e483ad023e 0x3fdc2628fd500ce) (w 0x3f1440084e50876 0x128c14e80e301ba 0x3a3c0e24c2d86ca 0x38cc3784fd58386)))) (q (q (q (w 0x22fc45e86fb1b66 0x2bac18f834915f2 0x71a575c4e5063e 0x4748004db383e2) (w 0x2bac2df86ad0d6a 0xe443d6840d082a 0xa747e287c909ca 0xe2c20047ad86ca)) (q (w 0x397426287ad15d7 0x3fd4616858f0b12 0x3f94272843b1f8a 0x3f9c2c380e301ba) (w 0x1eb6436829d0946 0x1ebc18381d9068d 0x30b639687370f6a 0x7b4604cc090615))) (q (q (w 0xa3639b828c9c67 0x16543438f7b0801 0x1eb45594fc58b26 0x14a423d84088f5b) (w 0x17242e3860f0d2e 0x15ec7c083270d8a 0x1ca223dc1630e26 0x1be46ac4f81881a)) (q (w 0x215c431886b10d2 0x3f9624983ee9ab3 0x3f827f3c59f0811 0x173c3f087750f16) (w 0xb3a7fac3cd0cde 0x40060c88ff7851e 0x401e3c687830339 0x23ca804c75d01fd))))) (q (q (q (q (w 0xbec7eb45e78bce 0x3f7a7ebc55512f2 0x38a43c6500b85f6 0xea45054e29900e) (w 0x1804322500d871a 0x1c4c1c3500f8492 0x3fb445f50118642 0x36ec18f8d2715f2)) (q (w 0x226a7f6c365134e 0x3fb445288ad169a 0x3fb64ad8128969b 0x388e1c38e230709) (w 0x404e0b48fed0e0e 0x40562518b8109c1 0x3f2a80bc99d117d 0x19ba7e5c8cd065a))) (q (q (w 0x547d4501985b6 0x406e1a982cc9f53 0x353a80ec15b06f9 0x10f47ec4d4f8d2a) (w 0x1a1463c82cca03f 0x10f4807864aa043 0x31c60098c70a01f 0x408e0098017038d)) (q (w 0x93c1228aa11df1 0x10f410d8fa72046 0x138419d86d91e3a 0x322a812cc570946) (w 0xd406290232012 0x21cc62b90250e5e 0x138401a80c50f5a 0x26e2804c90f0946)))) (q (q (q (w 0x1a5445b89b98df2 0x198280bd0171fee 0xb4c37483570416 0x125c0b08d330e06) (w 0x216441c8865051e 0x22f224bc86310d6 0x1f8c1ef4d339fee 0x25c44588ff78752)) (q (w 0x22dc45c815d0e06 0x15742aa9001117e 0x64480b84971a66 0x70c11c824d049e) (w 0x3e9c00980172046 0x243c07784c30a9e 0x21d224bc4a309c2 0x57443e870312e2))) (q (q (w 0x15742aa8ff70bce 0x3f6c42988831102 0x70c126824f0322 0x3e9c00980172046) (w 0x13841d384c30a9e 0x59c41d45e78946 0x40242f3887292e3 0x1c4c4e445e78f5a)) (q (w 0x1b62699c8b710b2 0x311c69982bb1786 0x64425184e1074e 0xc7c57c88bc9787) (w 0x15547f58b649a67 0x5c01a8d330aba 0x138414e8fa70026 0x34ce3d6890f0946)))))))) (q (q (q (q (q (q (q (w 0x34cc15d890d1101 0x408c0e182391786 0x1eb47d38013002e 0x179e14e85e7121e) (w 0x1e425e1c0350e5d 0x1eb44294d33847a 0x3fde0b490109fd7 0x131427080191f49)) (q (w 0xa743d684a3121e 0x39c79645e78bce 0x322c17f8d96a003 0x402639887370f22) (w 0x10022f3c5e710dd 0x1b5c21e90118d1a 0x7bc0e350178db2 0x138401a8f2ca04b))) (q (q (w 0x3cb6073890f0946 0xe2c8068eef1c9d 0x19ba813c0df0946 0x103c2b085351dde) (w 0x12c81384c507be 0x269c094812512b2 0x25666f887f50946 0x315c52381932011)) (q (w 0xd4077828312b2 0x39c48784a309c2 0x179c80085e701be 0x138401a87ad1fd6) (w 0x2566351890f0946 0x3f3a7f1c0191fc5 0x2cc7645009879a 0x7b40fb81c72053)))) (q (q (q (w 0xe441fd8f12a057 0x39c6f887c9204e 0x3152816c28301be 0x5c448f502f867e) (w 0x1a1436250318506 0xbdc3f0866f2067 0x153c8179031054a 0x3cb4141902d098a)) (q (w 0x1c4c07380df1be2 0x128c27080350f5a 0x21ec2f38959121e 0xc141a0879092b3) (w 0xa94440902d921a 0x39c398902f2062 0x179c796828301f6 0x243c270803512b2))) (q (q (w 0x3f3a2f3c7ad0946 0x5c07f875b0f0e 0x138401a8fa70026 0x256648780c50946) (w 0x1f5c12488291df1 0x405c21e868f0f2e 0xaec2ab86d90dae 0x70c2628bfb1862)) (q (w 0x4c00c80172046 0x243c3d689591f4e 0x25662f384a309c2 0x40d634782d70dad) (w 0xaec18581ed0381 0x3ccc78950378676 0x64c21e861f0aae 0x40dc51986d9202e))))) (q (q (q (q (w 0x40bc81882a5205a 0x37c4398882b0f56 0x3cb414180fb01ce 0x138401a87ad12b2) (w 0x179e2f3890f0946 0x8fc0e2821b0c91 0x40b631185de92b3 0x39d281bce610cdd)) (q (w 0x1f5c7fd50398752 0x19ba7fdc3a92072 0x256c6b0503b8fd6 0x256e43588cf11f2) (w 0x3586124823f0f21 0x1f6a81ec4190c01 0x34ca81fc55d0aaa 0x15ec46a4247848e))) (q (q (w 0x410630185da9a67 0x91c1088ec90385 0x3ce2108c7310f22 0xf347f14f3985fa) (w 0x2d365a688529fc7 0x7127dfc3fb1f7d 0x1eb47965029a052 0x93c2078dd8a087)) (q (w 0x408c1ef8fcf049a 0x13147d38013002e 0x376625183a91fc6 0xd4822c0c50e5d) (w 0x411e48784a309c2 0x20fc28f816713ad 0x125c4528857113e 0x6481184c5049a)))) (q (q (q (w 0x179c3d68dd9208e 0x138401a80c501de 0x59e821890f0946 0xea4200878b0339) (w 0x153c5a68872892f 0x1eb48238019098a 0x243c25180ef0bce 0xf7a0b3c1672086)) (q (w 0x103c4ebca33036e 0x14d43f68561066a 0xa0c2518eef0cde 0x1e425a6c4c30fea) (w 0x410e0e08dd98326 0xce40c982190441 0x40343488e071916 0x3bbc262866f0716))) (q (q (w 0x128c1d4861d169a 0xa0c39d882b0e6e 0x3efc7d7461d82e2 0xb6c3f64faf87f6) (w 0x2202824c535208f 0x64c0e0504b8af6 0xdb41e68beaa09b 0xa8c5a6824f098a)) (q (w 0x39c39d84a30c3a 0x410a30ec0fb01fa 0xa9417f82f91916 0x3fcc2004b4d8506) (w 0x1874644903f0d6a 0x1cec2518b4d0546 0x3f407387370e62 0x28ca30ec3a901f6)))))) (q (q (q (q (q (w 0xb7c4eb4beb836e 0x14d42b087ed081e 0x7124ebc7f50986 0x381c0c98a330426) (w 0xf341c584010d22 0x128c0b889d7098a 0x71a348c3a90506 0xc2c26281ed079a)) (q (w 0x1a4415282db2092 0x1312348c2830946 0x1a4481f868915d6 0x128c1418eef0cde) (w 0x1cec30e83a90f56 0x3ec07e80e70e62 0x1cec3fa8fae8c3b 0x87610e80a28d23))) (q (q (w 0x275e25186911e25 0xdb416f83390f21 0x54c3f5824d0cde 0x2d3418081711d9a) (w 0x40a2575c76d0506 0x19bc049868b1bb2 0x38343f583fb087e 0x1cec3ea87371e26)) (q (w 0x1ad26ecc7310e8a 0x84c3c84faf882a 0x19bc0da868b1466 0xa0c0b887eb1bb2) (w 0x3fce39b87310946 0xbf418282111bb1 0x2bac0aa8ff3054a 0x1db439b84a30506)))) (q (q (q (w 0x39c30e89d70e62 0x84607e80fb0f5a 0x1876440893f10f9 0x3e9a49fc2df0cdd) (w 0x179c25184e10422 0x59e0b3890f0f5a 0x4052108c66b0d59 0x5c00981c30322)) (q (w 0x38ac262416782ce 0xea46f88e5c93af 0x243c270803513ae 0xaec1b649d78946) (w 0x3b245a681c50546 0x1cc47e4814f0e5e 0xd406280e70e6e 0x376648784a309c2))) (q (q (w 0xda41528f8f0e5d 0x322c7e4828505f2 0x31407387370e62 0x376425184e1006a) (w 0x390a6ecc9d7121e 0x28cc04981b70162 0x412416f81db054a 0x4114141866f0fda)) (q (w 0x1cdc21a843f0fd6 0x314398876d0e8a 0x3e4a3a2c4e1006a 0x19bc3f6904905be) (w 0x1d143f590450506 0x37c439b8dd91cba 0x15442ab80c501ce 0x243c25184e1006a))))) (q (q (q (q (w 0x376682088c88e8b 0x39c394840d0b71 0xd43a284c5018a 0x275c48784a309c2) (w 0x179e3d685e702ce 0x37c421a840d1d01 0x156426285b901ce 0x138401a89d70bce)) (q (w 0x59e0b384a3121e 0x13842f3c1911701 0x3e9c00980170386 0x59e0b387ad0946) (w 0x22fc47f815b149d 0xc3c170474590d6 0x18441ab8bde861f 0x1a5449286c11172))) (q (q (w 0x1be437b88f293af 0x390e37b887c9c57 0xf741c849d793ae 0x161c2a789d69d03) (w 0xe2c1d6900c9d93 0x3e4e30185d29f1f 0x3e9e262887d0712 0x3492764c4a31d92)) (q (w 0x3b244404d258a3e 0x32827f9c1671d93 0x17246758ca18902 0x15ec387815d1d42) (w 0x33ac74a88f899d7 0x21ac48288ff0c06 0x161c3d684d71fe6 0xbc7e94ceb82ce)))) (q (q (q (w 0xcc01581c29fa7 0x11e27e9cfd309ca 0x3f4c1ee82a31efa 0x37c43f28f8f00ae) (w 0x10043eb87a31476 0x11e606f80e70946 0xdb41b7824d02a5 0x1f960b882a31ef2)) (q (w 0x32864928ca10b91 0x5743878d251a66 0xe2c699c85310f6 0x11e623c8f7d8816) (w 0x328638789711941 0x1eb46508b9b1a65 0x13142a781670b0e 0x103c429887b0946))) (q (q (w 0x11e42628fbd0816 0x163c2c985950b0e 0x128c3d68ceb02ce 0x22e223cc88110fa) (w 0x23fc47988c9172e 0x1d144674ceb90ca 0x231a3a2cc591d92 0x21ca699c70f0e22)) (q (w 0x180c6f64ec99a8e 0x37c43998fd29bdb 0xe2425186030802 0x3b242a784c51efa) (w 0x220443e84a31a66 0x1d142c785930b2a 0x59c3d684790b0e 0x1d1620a864c88f3))))))) (q (q (q (q (q (q (w 0x3b267de84191edd 0x258c37782f71b8d 0x412c12788830d2a 0x846eb4dc790f6) (w 0x21ec37c88829baf 0x3b226e3c5871b8e 0x2202764cfa30a62 0x1d142004dc79b8e)) (q (w 0x10545fa474597ce 0xdcc2da864d1edf 0x37c47e981710546 0x128c1278fa30e8a) (w 0xa8c7e94f7d8b12 0x39742d98df106e6 0x93c7d18f7d098a 0xbfc1b64f7d8946))) (q (q (w 0x1934368841517ea 0x3fce1278fa31b4e 0x1dcc6f887e51fa5 0x3fcc20684010fae) (w 0x3b246e384c50b26 0x128c1278fa31efa 0x371e23c81670f5a 0x23e27bec3531829)) (q (w 0x3fce43986fb0e26 0x305443581691c79 0x38f6439887b0692 0x23da806c57b0b8d) (w 0x233443488bd172e 0x3fcc71e4b97920a 0x21ca5cbc587172e 0x305271ece950df6)))) (q (q (q (w 0x161c74a88730692 0x1eb426b8b971102 0x3aca5cbcdc702ce 0x714337823f0d1e) (w 0x15c01981710542 0x3e3c6f884e51fa6 0x128c51d8e770802 0x37c07385950b26)) (q (w 0x410e7f489c8a02b 0x410a824c47b10c5 0x105432690438472 0x40562c79015081a) (w 0x405426290431d91 0x12f433c88732092 0x161c3d684a309ae 0x2e5c0b3858f1b8e))) (q (q (w 0xf7223cc88108f2 0x10dc348833517d6 0x20042cc87ed0876 0x1f8433787e50a76) (w 0x1cc439b8df1169a 0x382c06f872b0ed2 0x1f9607384a30506 0xa0c5cbc53b2075)) (q (w 0xb7c3f64beb8946 0xa0c51987e10cde 0xa94823866e9b8f 0xf746e381b70fc2) (w 0x166421d84370d22 0x2fac348c8010506 0x128c06f87371be2 0xcfc34782e0a02b))))) (q (q (q (q (w 0xa0c0b882a3123e 0x764051902a923f 0x1f8433782db0616 0x103448f82a50147) (w 0x165409984010716 0xa0c0aa90150b26 0x1e9c3b48df10946 0x1d2400387630e56)) (q (w 0x1a4280ac0df0e5a 0x1a4606f8df10946 0xafc815c6cf16ad 0x137c1ea80a2a087) (w 0x4cc48f82a52086 0x3efc207869102aa 0x405426285310ac2 0x1da46f887f50fca))) (q (q (w 0x1c3b1872b0f4e 0x59c06f872d0e92 0x128c1418e0b01ce 0xdb2051c7ad08f2) (w 0x13946e382bb036a 0x1cdc5a682a3075e 0xe2c2c4858f0faa 0x37c42c68e5d098a)) (q (w 0x39c06f87311dee 0x158625182831c16 0x1a466ec8e5b10f9 0x22023a4c6230dd9) (w 0x6d43248c590d22 0x18841528a3302de 0x1fb40ee82db05be 0xa0c3f0866f0d0a)))) (q (q (q (w 0x103420a85611056 0x3bdc72e84c50712 0x28c2c6858f0b12 0x59c06f8df10e62) (w 0x128c1418e0b01ce 0x3e8c2ff40a388f2 0x139216fc40103bb 0x1054394872f2012)) (q (w 0xa7c33584c30d66 0xa847e9872d0f06 0x11e606f80e70946 0x1cc481f872f1f55) (w 0x37c07384a31fa6 0xa8423c84c50ac3 0x105416f44798946 0x322c6448e090d6a))) (q (q (w 0xb7e40e8301188a 0x3bbc348c53b0cdd 0x39c39784e51f1e 0x3492359c4a301be) (w 0x216c46388c1134e 0x1f9631185e08ec7 0x139248fc3530ddd 0xe441fd872f1e26)) (q (w 0x39c6f887c90d66 0x1ace251847901be 0x1d8e3b183490ddd 0x1a2c6b085ff0d69) (w 0x1f142e7881b0cde 0x7141c887c10f8e 0x1394015803307ba 0x39c73e843b086e)))))) (q (q (q (q (q (w 0x3f4c15181710986 0x277c6448faf0946 0x130c3598fd30546 0x59c05184a308f2) (w 0x29ac2ff4b4d8f5a 0x1f5c1d680571036 0x162435a84151476 0x5c41518b4d0b1a)) (q (w 0x39c26186b31fa6 0x128c3d681670146 0x10ec07f84e48d67 0x1c200875b169b) (w 0x37c07384a31be2 0xeb402b83da800f 0x8ec1278fdc8eb7 0x3de42cc4d258aba))) (q (q (w 0x1e8c3fb8d2506da 0x157429885590fae 0x54c1a5836e9a4b 0x1e540ef87710f72) (w 0x17fc3ef88189bb3 0x1a2c7ef866f1cb7 0x714126823b1bb2 0x13946d3802b0066)) (q (w 0x10ec21b84410b2a 0x15742ac84a31a4a 0x16643438f189a4b 0x128c81f87a30fee) (w 0x37662ae85310ab2 0x396e3378e5b0d5d 0x22dc4638705123d 0x247c3818762923f)))) (q (q (q (w 0x1d8e6758e5b0d0a 0x1d843c883451ec9 0x1a9433787df0f6e 0x7143b18645047e) (w 0x3bc015803312b6 0x10dc220859509ca 0x1d6c6928dd90876 0x15840b882a3000e)) (q (w 0x13142ac85310aba 0x1eb406f84790d66 0x128c05181670b0e 0x28cc109902888f3) (w 0x5c40498e070326 0x158639587430506 0x1a2c2b086a90549 0x2bac0aa87e10cde))) (q (q (w 0x10ec21b844307aa 0x1564261855d207e 0x1da439887371be2 0xa0c70580df0e56) (w 0x2faa221c0e70946 0x382c07380df0e6e 0x1e522b0c4a30506 0xa8c17e8247209a)) (q (w 0x16fc70486b502a2 0x10042cc840d082a 0x1ad2359c8010506 0xa940b881bd03ba) (w 0x7020dec3fb0506 0x1e540c98a330426 0x1a2c0de82a3060a 0xe441ee87e10cde))))) (q (q (q (q (w 0x1acc1fd843b086e 0x110c26282df0ac2 0x1f2440e8fc50ed2 0x37c439587370e62) (w 0x28c0b387ad01be 0x128c1418e0b01ce 0xf347f040a388f2 0x1c3c43e41bd89ca)) (q (w 0xb7e366903a83bb 0x1df2221c1f5038d 0xf747ea83910f8e 0x10dc272802b0066) (w 0x139223cc0010876 0xeb402b8fd50066 0x11e43eb8a3b0efa 0x271c5d845618002))) (q (q (w 0x6f2359cb3d15ca 0x6f6062877d0f12 0x128c3978fe309c9 0x26e443d47438032) (w 0x6f43a147638d2a 0x641c585610fae 0x6451d81bd8946 0x21bc4ce8870923f)) (q (w 0x19ba4adc0a31102 0x18c473149b98d9e 0x1b145d8ca1915d7 0x24944794beb8d2a) (w 0x2fae34a8e2b17d6 0x2fac675cf9311fd 0x2fac1278fa297d7 0x12342e44d258b0e)))) (q (q (q (w 0x2fda650c9711942 0x2ec44b14bf781f6 0xa2c4dc8bf69763 0x26064c08ba49373) (w 0x1cec00d80150385 0x3fdc4644ba59d0a 0x2604699886511e6 0x93c8118e8a9303)) (q (w 0x22b43f288a69a67 0x647c78f129bb3 0x3d9600983de9ddf 0x23e446781691725) (w 0xe027d7cff310d6 0x30527eec16916aa 0x231c60acd55069e 0x3f863f288fc9fbf))) (q (q (w 0x65c7f1c02f1fa9 0x65c7f184e49fef 0x3f8e3bb872d01fa 0x21ba804c611031d) (w 0x93c32650158146 0x3fdc3e583aea053 0x3ecc1c8877f0f82 0x2a140e34fb387fa)) (q (w 0x1d8c675824f0c9a 0xe247d983c9079a 0x28c74e47638032 0x1d8c00c84a309ca) (w 0xeba3b1c0a302ce 0x139473e8ceb8716 0x3f8c3e8800501f6 0x1d8c2cc87f70ff6)))))))))) (q (q (q (q (q (w 0x6405181670946 0x15dc2b384088ec7 0x10cc692887b208f 0x59c4ad83890ec6) (w 0x93c7644763a02a 0x128c262854f1fb6 0x1d8e80a81670ec6 0x3ff416181970e75)) (q (w 0x6474e833b17ee 0x408c122878c9a4b 0x34cc30f8e8b1042 0x3abc14481970326) (w 0x3f6e19d82bf0586 0xc343b7815306dd 0x1f7c337868f03be 0x91412682b91f8e))) (q (q (w 0x5c81181c30476 0x3f46998e9d0026 0x165419d8bf71fb6 0x6443f2476f8946) (w 0x1dbc3b188809a67 0x1eb40b380a312b6 0x398c31784088ec7 0x2fac7d78fdf0aee)) (q (w 0x110c32445779bb2 0x3a243c885771ac2 0x3f5414481910326 0x1cac3f087750cde) (w 0xf241e6873b0e62 0x14bc29d8fb3075a 0x3f8c3fb88210b32 0x110e1c485870946)))) (q (q (q (w 0x2f7a2bbcfaf1159 0x161c2218bf70666 0x110e2bb8ff30032 0x110c324ce9d09c9) (w 0x2ec2221c0190946 0x10cc43d886f208e 0x110e2c385770886 0x30fc12381eb04b5)) (q (w 0x3fdc7d082890ef2 0x3bbc7c78e0b1fa6 0x642518fe30f9a 0x1f4c67587d6848f) (w 0x91c00289b90fd6 0x137c2ca85930946 0xa243bc8d608edf 0x1f347058ff71f42))) (q (q (w 0x3f8c7778f8f1763 0x191a5f5c0190946 0x1e446b087d70bfa 0x1b4419f87eb0fbe) (w 0x3a145fb89b90326 0x164c251876f17d6 0x21ba3b7c4430b2a 0x15dc4398ceb928e)) (q (w 0x59c22184c50a9e 0x1d8c251895b0f5a 0x110e0d980a30d46 0x227c2bbc40f1ec9) (w 0x360c28f8fbd1d3a 0x1a8c4528857113a 0xc3c3cb4e638a9e 0x1d943f08be90f62))))) (q (q (w 0x92436682df0cde 0x2df44c0430f8c8a 0x64c15d82b9061e 0x5c81181c30472) (w 0xcb420c840f0026 0x13947318fbd1d3a 0x1eb405187630b0e 0x59c22185950b26)) (w 0x1a8c4ad84c50a9e 0x187c4a30366 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939239942),(32,13825794191),(48,3837138962656105013265),(61,7674750854956036792453),(71,136902553690209),(78,8117549289861649940613),(81,50779349004302458756177961),(90,864782941971464232),(106,100067639189659),(128,84023517582450822507331602),(137,64684283618913795192324247),(154,990895284665081996),(179,6198574434810541547561),(207,9408695262137929769110),(222,1159768072578602092665178123555796537192030232),(238,141304224555120),(239,220455974060076),(261,130306893258912),(264,68726725247027),(268,30239925592079),(270,1216014784571498502),(278,16980582641),(280,7047444454062500708488),(291,83817850655397914132636613925245656190677376812892178),(301,33852284393686771224117264),(312,72845455256526777146785932),(317,92363875885065),(326,17531416866987303042596868),(333,436895898602676292),(339,16711852185),(347,314474552489432276285918879799),(354,9371909852130196578344),(367,14905541229739265114162),(371,9298023808193998979227),(375,137453249159315),(376,118211795779737),(377,1153061707239088283),(390,4575067281746565644332),(391,5131749242648993155987592463286313),(392,106115422920873),(405,1153060604975915181),(408,13758931108),(418,1432213955031851062),(420,106115690905654),(422,9445602263833748177041),(423,140200686117036),(427,140200551833772),(430,139650863194294),(431,1144019870750777494),(432,905307647540011140),(442,1148557006153900192),(445,882795695307456572),(458,9298239989222449971368),(498,1062960026334036105),(512,224306412503116),(545,626435745506300772899315425321),(546,69824827482127),(547,572019280922140745),(572,17281890989542605986325909657476210695),(573,626472621581253276056335949976),(579,123709689569481),(587,1825632288867770111421064421892102),(590,1080987069898621072),(591,1148557009912176828),(598,14351972260597132320786),(634,999917878961684612),(667,3542193743102302847003),(688,17281890996971757489993174035596648455),(693,1153060609002791125),(699,3837341644433029365765),(737,9408924968811891458255),(743,3186787),(755,581671),(774,77380144857956366622785709),(782,1153061707104354416),(804,3210102802481504747524),(811,47834460635158),(812,1157563654847406216),(813,1153054011731747021),(831,140754200305877),(840,441404996392206386),(841,14905536733288342437946),(857,1148518522441580697),(877,1157565308007497906),(878,4868332964281059952611038222991496),(894,120960776314949),(906,136905372737752),(916,2804229396311381688324),(917,213856219611140),(918,216055242866692),(919,1992356458997280194564),(920,218254266122244),(921,15839297573),(922,213858904293420),(923,222652312633348),(924,16711868569),(925,224851335888900),(926,137453047865527),(929,141571921717750138172972188071083873812486),(930,1010193228048634083570570797104),(931,3285261),(932,1153061709118578878),(935,3219733),(936,3252501),(938,3318037),(939,3350805),(941,3837314620635906121735),(942,3318039),(943,3350807),(945,3407751859117066804034576008618025),(947,3350811),(951,23111154409729441231369548905956063558347260239896),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,3285285),(959,3350821),(960,3186983),(962,3252519),(963,3285287),(965,3350823),(966,216057927548972),(967,14757656497436332810258),(968,217707194990636),(969,213861052039244),(970,222105241501740),(971,224854020571180),(975,3285297),(977,216060075294796),(978,220458121805900),(980,3219773),(982,756661917842055193),(984,3350845),(985,3187007),(990,3350847),(991,104465886970006),(993,3219781),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,217709342736460),(1006,14757823148216879308818),(1007,3252323),(1008,3342435),(1009,33853465129440271045066768),(1010,17114734758),(1011,3318097),(1012,3219555),(1013,3309667),(1014,15053110685878018850874),(1017,3318109),(1022,3318111),(1023,508946894631018513),(1025,14499708363666732302394),(1026,3187055),(1027,3219821),(1028,3252585),(1029,3285359),(1032,7969952814326302613564),(1035,1085491218744549511),(1039,959377234770149510),(1042,1139534415078695046),(1043,1085491218744549509),(1046,13289054377),(1047,140202833862860),(1048,9445872513899875238061),(1049,12148088979),(1050,9408965508355497320620),(1051,1153061708514558128),(1142,977365239832690760),(1155,689131017068421254),(1156,104465887043734),(1157,103366241099909),(1158,69827377741886),(1159,51682885672982),(1160,95118830076058),(1161,563009333223923780),(1162,69825297276990),(1163,110511187443849),(1164,12953493682),(1165,9408812373322977894598),(1166,112713163833498),(1167,1159768072578602092665178234236260979449339928),(1168,116011094679721),(1169,1153061708313116883),(1170,1153060609606951132),(1171,68725181653069),(1172,990911775527551116),(1173,67624126308374),(1174,51682885394454),(1175,34088551882774),(1176,1153061709319864540),(1177,1013428127551529110),(1178,1067452076055724084),(1179,8006751685094735937600),(1180,1121515614495309896),(1181,1148557007965921468),(1182,17114800366),(1183,441397847687389234),(1184,192970331111500),(1185,106113677860960),(1186,1153061709319733436),(1187,1148557007965921461),(1188,77077323035185857238147232),(1189,9408979012007419617453),(1190,977365238222061640),(1191,140204713124056),(1192,8006751703236677795904),(1193,968389382095708310),(1194,572017632124526614),(1195,572017632124526662),(1196,34156139369251540314693640),(1197,415985334364876313903940157481),(1198,119307280056392),(1199,1153061709319864508),(1200,572024229194113079),(1201,1148557008301686972),(1202,10805780544),(1203,1144013269855019033),(1204,837769048171552933),(1205,3172948079714691497988),(1206,106115355779241),(1207,990910679573176521),(1208,123705863905296),(1209,1139548159443697773),(1210,5132068656567198261872026636910624),(1211,1153060609002799292),(1212,3320765255823988736044),(1213,1148550412171165868),(1214,12617949331),(1215,968384434159108228),(1216,5132068666241113900250505115336728),(1217,123709823836373),(1218,855784545856962695),(1219,1153060609606779061),(1220,9445872497403912134830),(1221,105007722922016),(1222,139102718173394),(1223,14832804046),(1224,972890232944377992),(1225,15089679859869974413318),(1226,105015844151461),(1227,1153060609002676412),(1228,118761551667401),(1229,100617327526020),(1230,16980041909),(1231,17114833145),(1232,9297843613625530097688),(1233,6641553030194527731764),(1234,1085473624411111560),(1235,88520954478656),(1236,10805780576),(1237,1153060607593250925),(1238,1013428673683046536),(1239,69825498669118),(1240,1153060609002946768),(1241,116010759012502),(1242,1153060609002946736),(1243,16980353230),(1244,38387010762492722228420627),(1245,7416487434573743046788),(1246,77379554463061318557016224),(1247,1126021967399051411),(1248,4685909891719199383574),(1249,118207768879236),(1250,118760209064072),(1251,100615582834820),(1252,1153060605781213337),(1253,113812808843336),(1254,1747420847360221188),(1255,572010485164728400),(1256,119861063303365),(1257,882762704321036296),(1258,118761551708361),(1259,9408979010358151610422),(1260,4685981937217938202656),(1261,7674638252319962153096),(1262,1343597),(1263,69827377725500),(1264,14027432132),(1265,1080987069898670280),(1266,1085498365838753873),(1267,571992890495336480),(1268,8117549295912521187534),(1269,571992890495352870),(1270,572025878327337013),(1271,129748546789458),(1272,14295834788),(1273,117112150016204),(1274,120410617634994),(1275,16711852233),(1276,1144052860663316655),(1277,201766424133708),(1278,4132570621552836050990),(1279,120960776315013),(1280,4685909891719199383577),(1281,572008834085085222),(1282,981902380739747991),(1283,1153061709319880926),(1284,900803498021822473),(1285,3320765255821304053764),(1286,2140029502323630850052),(1287,572010484829167686),(1288,1747442840008957956),(1289,3320792278522472734724),(1290,138554572898500),(1291,76171182140342293685936261),(1292,139100905971886),(1293,117112082825309),(1294,118761685950660),(1295,16711753881),(1296,1135039061788557445),(1297,32989040255012),(1298,12282405033),(1299,572010484829143110),(1300,1605741),(1301,99517816225964),(1302,16980222116),(1303,18135842874295424141901830),(1304,1153054011731583152),(1305,34088551882790),(1306,16980091054),(1307,1139532766281162899),(1308,77380661434346623454363830),(1309,3320765255824928448516),(1310,103366240813188),(1311,129754453082280),(1312,855784546058444950),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1316,130300517253180),(1317,139102919475378),(1318,139104127500494),(1319,1153054008711504032),(1320,4685909894469454929945),(1321,16980582464),(1322,563017029805154357),(1323,508960090381426720),(1324,1153054011731607725),(1325,140754200223957),(1326,4612122903329531928601),(1327,633898146676378555374531641518),(1328,140204578291884),(1329,562985691106377760),(1330,4612122903328927907865),(1331,4169292959168036388872),(1332,4169292959168036388889),(1333,4169401049959085973512),(1334,4169401049959085973529),(1335,100061396803607),(1336,4685909891719534927897),(1337,30240126844950),(1338,563017031214440493),(1339,508960090515644448),(1340,4169292949822187552793),(1341,38388007008284184792236081),(1342,83015275585544),(1343,508960090515308561),(1344,114905475416096),(1345,130300517498972),(1346,13154230309),(1347,9445602263833211363488),(1348,9261251928781256573075),(1349,90168342839381),(1350,138001393885276),(1351,38387564173810036329750553),(1352,16980582593),(1353,184665178586136593),(1354,391858252256043033),(1355,391859901523484697),(1356,16980582526),(1357,954878033391034500),(1358,120410953179314),(1359,887308094182588581),(1360,201764276387884),(1361,21103766337813156852018299089354637316),(1362,563017029805252677),(1363,4132561606655657492524),(1364,4132561614353581309996),(1365,14647106647829904506884),(1366,103366375415972),(1367,3837251556495415623705),(1368,102266125492391),(1369,12080291865),(1370,12080840789),(1371,12282405037),(1372,1067469673342738564),(1373,1067469673342738569),(1374,1135039063399170237),(1375,4169432588350818664516),(1376,137997098778716),(1377,69825297104947),(1378,105559626096665),(1379,436899746289025041),(1380,810740297608003609),(1381,137453047865491),(1382,14351814601070975533060),(1383,106115557138606),(1384,12685058222),(1385,16711360598),(1386,68725651431484),(1387,563000536661000252),(1388,864760955631550519),(1389,13758734500),(1390,954875284611965093),(1391,851279296895164548),(1392,572010484829126688),(1393,117112149426308),(1394,12148162733),(1395,900799097895395409),(1396,990895282853126277),(1397,1148557008301703343),(1398,1013430876733325513),(1399,16979959972),(1400,71938096854075045009145943),(1401,108308070047826),(1402,131947905556553),(1403,122606351818844),(1404,12617965749),(1405,68725651447868),(1406,247715573369208839),(1407,4132570614954423861292),(1408,14462535618802949210158),(1409,141304224751742),(1410,1153061709319880894),(1411,508960090515800137),(1412,117651435364375),(1413,16711360596),(1414,38387896282773301974540332),(1415,139644487065687),(1416,136903762026582),(1417,999917878962200726),(1418,118761551708253),(1419,139103053717710),(1420,1139529467276443854),(1421,14094393499),(1422,99516876472454),(1423,563017031214342189),(1424,391851654179504150),(1425,14295531653),(1426,117108995408006),(1427,47833453846550),(1428,4649007398023202455628),(1429,16711868629),(1430,108312969494662),(1431,563000536660975669),(1432,1013420428419661977),(1433,1121506819476553881),(1434,79171347292193),(1435,292766963879641105),(1436,9445881489759289999505),(1437,79172421034033),(1438,12148162693),(1439,136904298913985),(1440,14647138180724011745284),(1441,16712081633),(1442,106115691372716),(1443,140203773083820),(1444,633897844481704544924962390160),(1445,8302007728900404797638),(1446,5638745104719790798569898594418694),(1447,1013430327178879177),(1448,972895730502394003),(1449,118209782145156),(1450,9408852893623721042080),(1451,224308560019506),(1452,12953559214),(1453,15838257189),(1454,109413689344135),(1455,1144046262788087982),(1456,1148550409084117152),(1457,1153027619761291424),(1458,69827377872990),(1459,77380144799411771631329440),(1460,77380144799408473029337248),(1461,9445746396066469306528),(1462,972888031169290373),(1463,15973269575),(1464,11140980807),(1465,118761551593565),(1466,16711950489),(1467,4169432575156343218193),(1468,508942496181780497),(1469,9445863475360914858144),(1470,16845865141),(1471,1139543209829392544),(1472,1359943),(1473,104465887019183),(1474,1148524020133937318),(1475,1013431976379195542),(1476,103366240837765),(1477,1622127),(1478,11006746693),(1479,1153060609606951100),(1480,1122439),(1481,1153060605781254304),(1482,887266306565939208),(1483,1819506482367578162),(1484,9408852906269715513494),(1485,3837283095438514528273),(1486,9445818439364641202336),(1487,117112082866329),(1488,9372026932528314458153),(1489,131403921899695),(1490,1012666387416795292665098059782),(1491,972891882211311751),(1492,9408852906269715611798),(1493,1148555358832672879),(1494,1080943079768596521),(1495,140203907358897),(1496,35808050248282760133113064839362936742311889002500),(1497,5131994380165357688429141639807056),(1498,8855301943827497287845),(1499,1153054009718317232),(1500,8892344072204908544136),(1501,1139534415280120018),(1502,139101174472878),(1503,909383),(1504,9445881516148173177001),(1505,2619680866042317520900),(1506,69827377872958),(1507,15973408937),(1508,9445881516150320775340),(1509,1080973869852729385),(1510,963869838073323654),(1511,8191327264458147291289),(1512,120960573923397),(1513,131400163344446),(1514,1130512369262256190),(1515,56826191981866681509355545),(1516,4169401060404647960601),(1517,3136320334185749331972),(1518,4169432588350818648072),(1519,1153061709319749822),(1520,106115355779217),(1521,1787959290313760772),(1522,869298093987987519),(1523,1837530776884428881),(1525,1260133676137199050586773463481605962542161938),(1526,257510570782376071020819980296),(1527,508942496047636512),(1528,212944427136656475319624056836),(1529,279253416822448153),(1530,4575283472122610548780),(1531,47832917008403),(1532,34088551653395),(1533,53332421550148),(1534,572010485097603104),(1535,727940177163578140033491959814),(1536,1148540514956067020),(1537,391851654649405465),(1538,8855513621256522236069),(1539,617050326775963684),(1540,4575080794195117850668),(1541,378330957209452548),(1542,563012080190726176),(1543,9408812373322977894601),(1544,69822679752751),(1545,247725470047715335),(1546,140204712902849),(1547,1067415241476603984),(1548,508960090381459488),(1549,328785314934104086),(1550,12953329680),(1551,563003285440167968),(1552,2361457992901419450412),(1553,37782916774043436552929324),(1554,4648867771589467684908),(1555,4648867771589669011500),(1556,120960709206217),(1557,68725651243067),(1558,2555742085427971425037309714677764),(1559,69827176046639),(1560,69825296998447),(1561,1148557009039663292),(1562,167679415926828),(1563,122060220833993),(1564,1148557009375576286),(1565,1139542110049312935),(1566,9408924967160811806901),(1567,30239858483222),(1568,247725470584791078),(1569,68725651152941),(1570,68725651284027),(1571,139101174423733),(1572,14430052518),(1573,11732696752056584101934),(1574,1153061708514328752),(1575,9482446177196128600118),(1576,307037240588845604125068541956),(1577,9445872497405589946549),(1578,69825297104955),(1579,69825297129531),(1580,1157494381789184064),(1581,1153061708514443454),(1582,15973671113),(1583,140203907539145),(1584,120960709206212),(1585,103908211408928),(1586,3837283095438648746009),(1587,572024229395554336),(1588,572025876515348512),(1589,3837359659931050491912),(1590,378330957544996868),(1591,247720521641435143),(1592,57177356419077),(1593,631425591586668714559125586110),(1594,118211795820694),(1595,122604070346814),(1596,105011884277854),(1597,1783487032539594798),(1598,572024229395554366),(1599,69826370846779),(1600,9445881522748665897167),(1601,1148557009375428796),(1602,905316443633033348),(1603,4132561614353581310013),(1604,68725584339004),(1605,1819489987478298665),(1606,571992890025566240),(1607,15973408943),(1608,16174735535),(1609,4648863265240792809516),(1610,999917329072046230),(1611,314465183056012789434441646124),(1612,50583642480708),(1613,1139540462862303419),(1614,1148550411030372524),(1615,12953510069),(1616,633901773564549401548369895440),(1617,140203907457217),(1618,131400163344478),(1619,132507191951564),(1620,132505782591689),(1621,1153060609002537147),(1622,887266306096152584),(1623,1824027674583752780),(1624,1783495277937418316),(1625,1148557009912430780),(1626,906210194089666828643116384302),(1627,9408965499558397796542),(1628,563003286044188704),(1629,563003284902903825),(1630,132504104681649),(1631,16845807780),(1632,999917328869679127),(1633,9297978721614351212598),(1634,12953493668),(1635,981902929958609095),(1636,562985690770808864),(1637,999917878962102422),(1638,108863866339462),(1639,972891882211819653),(1640,8191327264457543311495),(1641,1144046262788145329),(1642,990904630581133457),(1643,1144046262788169902),(1644,1837515932202229766),(1645,3837359659931050475552),(1646,2988701341748555882518),(1647,33853944681730844303654916),(1648,4132561606656597205053),(1649,1148538315999994054),(1650,563017030878896181),(1651,1139548160853246140),(1652,571992890830938144),(1653,1148557007965921332),(1654,122601385640006),(1655,1139534415280120004),(1656,1148557009173881022),(1657,4169450606599229276177),(1658,9445881489759759859872),(1659,1076477972109123718),(1660,118757994471559),(1661,38387933077173461364097068),(1662,7121298999746791473297),(1663,16174719149),(1664,8855193826645483528232),(1665,140754468642997),(1666,9335043410325660934309),(1667,16712056929),(1668,892997),(1669,120960574890137),(1670,13289054343),(1671,140204712829121),(1672,423386199232012313),(1673,572019281391935567),(1674,1842020078028251140),(1675,232759931426677612220204130308),(1676,16711868617),(1677,9445881505702342967468),(1678,123709823819977),(1679,9445872506202488479932),(1680,563003285842878496),(1681,563000535318634528),(1682,2576101254568499199988359028441129),(1683,9445602263833613959323),(1684,972870438983245957),(1685,108314513285254),(1686,16711016545),(1687,1013430876733325465),(1688,990910679573143685),(1689,17114734631),(1690,15973605577),(1691,17114456265),(1692,12617949353),(1693,1153061709118578910),(1694,1085491219885859020),(1695,9445881514501254799550),(1696,9445881516150522241214),(1697,107764220493956),(1698,1153060608667254977),(1699,1153060609002799297),(1700,9445872508949119705241),(1701,968384432145899670),(1702,1153060609606779073),(1703,140204712886465),(1704,972895730502500488),(1705,1139548160517644476),(1706,140204712665261),(1707,1787953244006555652),(1708,5608377720136916172824),(1709,1139548159443837116),(1710,1139548161390158005),(1711,972895731106570390),(1712,1783487578738401321),(1713,1148557009912316094),(1714,1148536666665402575),(1715,436884902143926289),(1716,572025878461554743),(1717,136904298733721),(1718,549493036112338997),(1719,9445746397716005126337),(1720,1013428677710028996),(1721,136905372737751),(1722,16980517028),(1723,4686035998007800373303),(1724,139102651064473),(1725,8892303534860459868296),(1726,7969961826475842797703),(1727,139101174407337),(1728,13490266247),(1729,76472860125378542650794137),(1730,15101239497),(1731,68010268698602297154412704),(1732,12953493673),(1733,9445818463005819019433),(1734,968373436022988947),(1735,120960776315027),(1736,77380144857966262831538351),(1737,138554573168781),(1738,117111478493331),(1739,571992890830938160),(1740,9408852908469007302810),(1741,65289669010057028514816133),(1742,571992890495352854),(1743,571992890495377430),(1744,4685864843627626668057),(1745,572025878730129458),(1746,4169459613796873543697),(1747,4169459613797343305769),(1748,118210990121107),(1749,141304224194724),(1750,141304224194729),(1751,1153061709319905468),(1752,1153060609002799285),(1753,3837197513300155637768),(1754,9445881516149314232496),(1755,15839437001),(1756,9445818463005751771311),(1757,990898033041555609),(1758,563003285440184388),(1759,999919528296767638),(1760,8892344072204908527752),(1761,100616656683144),(1762,626473225859542464713911304240),(1763,1010197157795386064466788917286),(1764,1139543211977179324),(1765,140204713058524),(1766,1148524020133838998),(1767,7969930299079092674713),(1768,100617260703894),(1769,8302025743848535490655),(1770,7969898756287098986646),(1771,98967322140813),(1772,810739200848429108),(1773,423386197419933718),(1774,103366643851433),(1775,9445872508952005804201),(1776,1837528577726980174),(1777,38386715538020300621275180),(1778,129755057127592),(1779,9445872508950931734696),(1780,9335174030110164943016),(1781,83569393803297),(1782,139104395952321),(1783,1139540462862188716),(1784,224855832567814),(1785,563003285440069692),(1786,9445881522748464226476),(1787,423386197889835033),(1788,9445872513898734149806),(1789,9335133486711153532953),(1790,2535603286540910613948541442342918),(1791,563017029805056045),(1792,614085967227608350223638904977),(1793,8302034750497363517593),(1794,112713096601764),(1795,1764713253186827332293595865694212),(1796,563000534513369133),(1797,391858251249369095),(1798,1468218013576126470),(1799,8892402629995449065648),(1800,121504558719036),(1801,3006791),(1802,16980025517),(1803,14430150857),(1804,140204713058494),(1805,76473781971626089083576337),(1806,4021858626415561875526),(1807,9445746381771072995481),(1808,17114800353),(1809,9445881489759290130592),(1810,572025879535558743),(1811,17114800321),(1812,118781573967600687872589868),(1813,1157565308946219104),(1814,963880284776087686),(1815,761196308224721031),(1816,824251651280019591),(1817,4575080794195117875246),(1818,120960574963913),(1819,423386197419933721),(1820,17114800369),(1821,140754200305817),(1822,9482765982246688776256),(1823,614085967227608355171911016598),(1824,76473782548133020070199364),(1825,141304359002224),(1826,508960089911697440),(1827,1148557009979580604),(1828,129757204914389),(1829,1153060609606721724),(1830,9445746396616225054880),(1831,572011034853392434),(1832,12839492372788973043793),(1833,4685909891720273322016),(1834,747667363440812054),(1835,7010586998009427140695),(1836,9445872508951267483824),(1837,309521886191283324380462333996),(1838,1837521980522930254),(1839,139104395993269),(1840,54429718265900),(1842,423386199433338905),(1843,140754468692149),(1844,1153060606586691772),(1845,995412079304810661),(1846,1062971022323024069),(1847,47833453633555),(1848,33539064520742),(1849,544757996422807953489852440646),(1850,54431866011724),(1851,38387564182830981627609161),(1852,423386199231766547),(1853,824251651548455047),(1854,4649011904371877331020),(1855,999919528229519510),(1856,802216580480057762345920823300),(1857,2535511675048994654128691340165124),(1858,47832447107091),(1859,563017029335531597),(1860,1648386740299874343),(1861,234200375970807812),(1862,3837314627233714348040),(1863,1315079681783144452),(1864,972895727750684819),(1865,1013427027099984008),(1866,139652338819167),(1867,99517144809604),(1868,1148526769114284198),(1869,1080973868241920017),(1870,391843407640846340),(1871,9408852905719624155286),(1872,9445818456959444689056),(1873,53332421533776),(1874,508963937866604583),(1875,307043285955930541509908742220),(1876,563017029805154349),(1877,999917878961578119),(1878,69826371084375),(1879,572017629976780822),(1880,1837511533753065478),(1881,38386900045993434027507756),(1882,1013429776953213073),(1883,123709689569425),(1884,53332622811168),(1885,240187571441019956135555612716),(1886,83019436843090),(1887,1697280620208058318852),(1888,191870819483724),(1889,37480131907821365780660300),(1890,1144037465621504206),(1891,963887429252202568),(1892,37480869840641306955325488),(1893,4169459613798484222000),(1894,14905261978522136944672),(1895,3837359664329499680836),(1896,279803768650400364608279322628),(1897,9445602264933595480209),(1898,140204712665279),(1899,96768366002309),(1900,1153060608667254963),(1901,77379554481079565961142425),(1902,8191327264454791602311),(1903,968389931113570457),(1904,8191327264458348617881),(1905,3542193746401240399948),(1906,477901076598062975933941399685),(1907,129755526832261),(1908,314474552341826793549437788213),(1909,4686022496006420889679),(1910,572004986935435337),(1911,222855504344242880005244338182),(1912,14429765767),(1913,7933005263191407771793),(1914,234200376306352132),(1915,1783478785128718412),(1916,1648379043718479921),(1917,222854899623056136557652131844),(1918,990909029500002437),(1919,15972491303),(1920,391847256133115929),(1921,15973531687),(1922,9371909829592087273534),(1923,963883583378350217),(1924,1949831),(1925,3320765255824928464902),(1926,968374537145335961),(1927,309519165997544756920166334510),(1928,7268485583388174262297),(1929,2878016373705731522564),(1930,3210048751038498021398),(1931,549493036447842323),(1932,218261246066738),(1933,423386199232012307),(1934,572008833883758630),(1935,222852783929048802568889098284),(1936,1842007985816510510),(1937,38386973868998523199995908),(1938,436884902143983641),(1939,179771359150084),(1940,68726725238869),(1941,3837251556495415607321),(1942,3468379745757845430296),(1943,292763116058746912),(1944,69827377856572),(1945,4685981954812607651913),(1946,4169450606597887303728),(1947,17531453733450004876681220),(1948,68723436593188),(1949,1787976336301154310),(1950,34088820334630),(1951,314465485176787228646323568644),(1952,68725584339012),(1953,3837359658831538552840),(1954,69826370871355),(1955,4685981958660092977200),(1956,3837283095438514528281),(1957,3837206520499544596488),(1958,143617668984422448746939432964),(1959,508942496182009897),(1960,68726725271643),(1961,423386199433158681),(1962,15053106176229332729888),(1963,68726724976693),(1964,14610393325660497461292),(1965,963883583378350231),(1966,508942496182009901),(1967,563012080190865453),(1968,4169459613797343174701),(1969,508967238012370989),(1970,468418346611146757),(1971,436895898468458528),(1972,2292135137996567806707508437196844),(1973,391843405828792327),(1974,2140029502325107515398),(1975,4575283472122610491436),(1976,105007723020320),(1977,4612235519711716900941),(1978,468426593351049284),(1979,887266307572621385),(1980,1819524072808636460),(1981,563017029469773901),(1982,1148557008100139191),(1983,990910679572619397),(1984,2988696837048477204484),(1985,91813382119446),(1986,270245118056210477),(1987,8154032899861215109193),(1988,4169432579004298559535),(1989,14647106637931078631428),(1990,14610114074992051601452),(1991,27204041057644087159070738),(1992,2140029502325107499012),(1993,16980517060),(1994,19647332235249081842548777),(1995,4169432579004164341805),(1996,118760209064086),(1997,999917328065257622),(1998,1787975784867184646),(1999,3837242549296160636935),(2000,98531291572679967443910697),(2001,508963938873499696),(2002,319784162456428548),(2003,1139472284550602834),(2004,468412297619251205),(2005,427889798859579414),(2006,15089828495700107870212),(2008,4612194982365590298672),(2009,1159768072744715009986111291816202987792310276),(2010,122103906101030099490308114),(2011,441403896880578610),(2012,572025878461669447),(2013,572025877991931983),(2014,4575224926977527496780),(2015,1567320846489067599),(2016,3837206520499544596516),(2017,98530922678336388128636934),(2018,15053115190025522962517),(2020,14610258207224705490976),(2021,4462605536486995554869335422533696),(2022,14905252968024146075666),(2023,88859884907659498210000902),(2024,15101305038),(2025,3837314625581896466439),(2026,88255421988844984502124548),(2027,20771459301727517705606335405331169324),(2028,76473265944723366846775390),(2030,77380661308229890700910745),(2032,1148556454585663600),(2033,7971244492060439926081291248877572),(2034,8892344072204908544196),(2035,1148541615004565708),(2036,141304224292960),(2037,756688307261988949),(2038,76772693192765754466631752),(2039,698235057715145910666859528215),(2040,12953329760),(2041,1157564200911634496),(2042,1360487028201074870539275389068138205394550788),(2043,722988417633657445935946457092),(2044,572024230267854903),(2045,20937856175258782038920940121953353778),(2047,631424986090479969307869380688),(2048,3136189716049170718726),(2049,1459210814321369092),(2050,15053115173532311601228),(2051,2140065532221906542598),(2052,9335119953376042066052),(2053,68726725025851),(2054,9445872500154973225120),(2055,7383104139014942495836986222895145),(2056,1837538475210555468),(2057,4564020060387177282783373335199816),(2059,15053115172981817532478),(2060,441397847553171506),(2061,1148524020133937302),(2062,869299194305052825),(2063,626468994619173821207710130247),(2064,9261089781600605954142),(2065,57177826205701),(2066,4021858607171692167176),(2067,2576081446922965011248275169624070),(2068,4169450606598088564777),(2069,15053115173531975934002),(2070,17114734790),(2071,69825297080375),(2072,2576009637333004807194080471728132),(2073,1153060607593250939),(2074,69825297096763),(2075,4501374881043768000556),(2076,3652860698394811244615),(2077,222109536763954),(2078,1639378441399410732),(2079,1783494178157273166),(2080,139104395755684),(2081,123315119501573946314473494),(2082,243207575561093124),(2083,139103322218702),(2085,15101304956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2603198,get4 s2603198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2603198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c3b2c2890cdd 0x1f343e987950fd2 0x408c1d78c3f0492 0x2ec47894be98002) (w 0x3a2a5d8cbe91fc6 0x15de3ad8fbd0aee 0x187c33782b51d5d 0x26043f488290d0a)) (q (w 0x8e461f87cd0fa6 0x5c81183af0386 0x1e424c0c0010026 0xa243bc8c3f03d6) (w 0x382c7e98ff71f42 0x26047f18f130f9a 0x16542c985771762 0x128c262854f0886))) (q (q (w 0x256c3b1830f09be 0x1eb40b380a30d46 0x6dc0fd49818366 0xc241d783df0372) (w 0x103c3d887970fa6 0xcfc3f5841b0832 0x26e47de90430326 0x140638e8517ee)) (q (w 0x164c05187631302 0x256c26284430b2a 0xc3c26f84a30d46 0x229a0fdc1b302ce) (w 0x3a140dc8ca11d92 0x227c2bb83df1736 0x360c2e4851f08b6 0x215c44e89a30e26)))) (q (q (q (w 0x13142a781fb114a 0x28c4ad85870946 0x164c35187630f5a 0x6cc0b384430b2a) (w 0x643b7864883f7 0x28c4ad84a303f6 0x59c35187630f5a 0x85431041fb8366)) (q (w 0xc3e322864d0613 0x28c221c0191d15 0x91a2bbc1b30f5a 0x15dc07e84e517d6) (w 0x1a8c4ad80a30946 0x59c0fd85890b1a 0x312c33742478366 0x1f543f487bd0aef))) (q (q (w 0x24fc7fd476f8f9a 0x1dbc1d7838b2072 0x3a145fb84e50326 0x91c00280fb018e) (w 0x1634351895b0946 0x59c0fd85890b1e 0x36c447f42478366 0x3f2c753894718b2)) (q (w 0x31c4074476f8d46 0x1dbc43747b19d0a 0x20a43a687b11d12 0x16c42ab87d70f26) (w 0x128c12384c50a9e 0x1a8c4ad87ad0146 0x7ec2c4858f0b1a 0x3e82123c1b302ce))))) (q (q (q (q (w 0x10341c585bf06d2 0x65c2b084e50586 0x3f8c3e6844301fa 0x256c3d680a30946) (w 0x59c2c4858d0d46 0x130c0fd82470366 0x200c337476f8032 0xe2c7fd48038fd2)) (q (w 0xcd440187cd075e 0x3ec0638bf709ca 0x256c251876f000a 0x16242c7858d0d46) (w 0x91c0d9816703f6 0x200e14490188edf 0x1a4c1b882b50cdd 0x3b343d888031916))) (q (q (w 0x39743eb87570fd6 0x1dbc26285b30aae 0x16343d680a30946 0x7ec2c782470b12) (w 0x6cc0b386a312b6 0x31c2bb8bf683f7 0x645d2873b0326 0x1f7c2b082478f7a)) (q (w 0x163c2c684011dee 0x3ac427245778b12 0x199c7058e9d048e 0xe2c4408f7b0cd6) (w 0x16340fd80a30946 0x640d981670b1e 0x28c0b384a30aee 0x7c45ff45778366)))) (q (q (q (w 0x1e2c18381d91886 0xebc3e687d50f52 0x5e2333cef509ca 0x7c43b7c7530ef6) (w 0x199c0028fd301d2 0x10547bd86b50d16 0x15dc4ad81bd123e 0x163405187ad0946)) (q (w 0x130c0d981670b12 0x7d40bc45778032 0x15dc6de88808ccf 0x1e3a2bbc1fb0946) (w 0x1dec2e7866f05b2 0x3d4464486670eea 0x256c3d6891f0a76 0x11e47e980050032))) (q (q (w 0x128c0d981670146 0x31c7fa84e488f3 0x1eb42518743018a 0x1d0e00c81b30146) (w 0x31c3e085cf0cdd 0x14ec3a18e830722 0x28c0b384a3123e 0x640d9895b0f5a)) (q (w 0x41147d5474388f2 0x640b384790e86 0x11e625181b30f5a 0x1394019802b1fa9) (w 0x3f4c7478fa10e87 0x41141d784e48f53 0x1fec3bb87d10f52 0x105452285990fee)))))) (q (q (q (q (q (w 0x11e41fd83fd0716 0x28c0b387ad0946 0x6426181b312b6 0x1d0a401c57708f3) (w 0x1d4c3c9877b0876 0x1400080e90e9a 0x40e46d18e7c8e87 0x1394063843b1e16)) (q (w 0x2d323a9d0451d16 0x1e0c3c487a30eba 0xc00980171f9e 0x19323a9c7430ea6) (w 0x1d763228621047e 0x1314298855d0ea5 0x28c251895b1006 0x15dc0d981670f5a))) (q (q (w 0x13941d68fb28ef7 0x59c25180fd0ac2 0x1ac2401c1b30146 0x1f843de834705ae) (w 0x24fe73e853b0cde 0x277c52281f91bc5 0x2fdc0c9893f0b26 0x200c74580c71d0a)) (q (w 0x128c74e84e50876 0x6cc3d680a302ce 0x64261877b0aee 0x91a401c1fb1102) (w 0x1ddc3f487d10f52 0x16643fb87fb1002 0x291444042478032 0xff41c58415048e)))) (q (q (q (w 0x59c251880307f6 0x15dc0fd81b30146 0x23ca123c4c30ef6 0x8a456747a98fca) (w 0x1c1c0b48fdd070a 0x39f42ae88809007 0x92477c493f8a62 0xad48118eb30daa)) (q (w 0x26e43378e8b0512 0x1f7c0cb81931052 0x40fc3ab87b10fae 0x128c7e286870aba) (w 0x59c29887ad0146 0x24fc44089818366 0x15dc0fd81b302ce 0x128c3bd8247098a))) (q (q (w 0x3fb480987a8927f 0x1f9443247a99286 0x1e5a3d4c7a910d6 0x19bc3f087671fde) (w 0x92432286a50d56 0x1a943d48dd88d4b 0x64c15c82bb10e6 0x408c63882390322)) (q (w 0x15dc3d680a31d3a 0x165422084c50a62 0x3bc21b824707aa 0x59c49f843b09ca) (w 0x2204251877b0366 0x1a2c3b2424783f6 0x2d5440186f08aef 0x1d9611c837c8d4b))))) (q (q (q (q (w 0x4a402583dd12b9 0x3e3c7854767824a 0x28c0b384a30ac2 0x1f2c7d045618366) (w 0x411403584e50e7e 0x1392035cfd3038e 0x1d5407480c51f42 0x5e43ba877d0f96)) (q (w 0x53c181836b00d6 0x103420a85bf0d6a 0x28c3d6891f037a 0x15640b385890b1a) (w 0x36f400c82470366 0x65c221406b8946 0x1ad20decbf70586 0xf3418181c70cce))) (q (q (w 0x28ec4bc87791916 0x16242c68ef70fae 0xd9c35a4443988a 0x110c20684150b7e) (w 0x3a7427281bd0672 0x15646de801900d6 0x1eb405181670946 0x3a2035c2470366)) (q (w 0x110e0028fd30ede 0x128c262806b08f1 0x139421d8e7c88f3 0x28c2518ef50ccf) (w 0x59c298806b0f5a 0x1d623b7c55d0366 0x10ec27280ff1c52 0x8ec122824f1fae)))) (q (q (q (w 0x1d0c3b780032046 0x128c23c85310aba 0x6cc3d680a302ce 0x702001c06b048e) (w 0x1a442cc40ff8576 0x77c3c887fb0fbe 0x3a2c0638e850326 0x3a74272843b0886)) (q (w 0x1ad420a8e7c8887 0x1ac22183031912 0x3a74272843b188a 0x1eb405184c50032) (w 0x59c25182470006 0x3a7433344438366 0xc03580a30946 0x15740d981670a62))) (q (q (w 0x1aa481b44798886 0x1dc4645466785f6 0x396c1b7868b02a6 0x139415c82bb0cce) (w 0x9341278fd70876 0x408c638823b048a 0x128c221855d08f2 0x91c0d987ad02ce)) (q (w 0x1d4a001c00300d6 0x164c03586871ef6 0x1eb400184a30146 0x1312035c1b302ce) (w 0x16540358d251302 0x28c0b384a30006 0xdca001c2470366 0x39d4337406b82a6))))))) (q (q (q (q (q (q (w 0x11e619c87948887 0x322c76683710606 0x15840638ffa8ccf 0xcd4272858f1476) (w 0x131400c8e9d037a 0x59c2c4858d0946 0x256c3d680a30ec6 0x6f612381b30006)) (q (w 0x1054814902d11f9 0x13941d381bd081a 0x128c26280191d3a 0x163c482895b0146) (w 0x6cc0b382470ec6 0x3f820dec00303f6 0x24140c88e891d4e 0x1d5c3d887d71052))) (q (q (w 0x6f42d885571cba 0x1d8c2c6858f0b12 0x7ec123800312b6 0x6cc3d680a302ce) (w 0x28e01581c48007 0x85c5e241678066 0x2e8c41a41bd8436 0x91e6f18e7c83f7)) (q (w 0xa3c37c894b1a35 0x1a4628f900c8ac3 0x382a354c0e510b5 0x1d4e6f887438506) (w 0x9741338acf19e9 0x2246e047599c46 0x16fc7228ed08ec7 0x60c17b837a8edf)))) (q (q (q (w 0x13141c4837b9a72 0x34e418e8c9c8ef7 0x1eb66c48fea8f53 0xd3a3d8c607069d) (w 0x200e1c0838704ce 0x17523d6c7ad1569 0x24fe0bf891f8c0e 0xf724a5c00310d9)) (q (w 0x3e3c0a8805180a2 0x1d1451d87731be2 0x256e06f80191f62 0xddc33985f71ffd) (w 0x60c69c82ad0bb2 0x1dbc0a385b50eb2 0x162426283890032 0xdde2c384a30b1a))) (q (q (w 0x1a9638381690d49 0x128c1bb877b11ed 0x21f21bbc5870d4a 0xdde2c383770f52) (w 0x1d0c352ce09145d 0xe1417b83490506 0x220406f815b070e 0x9d400184a310de)) (q (w 0x252c1bb887d0e0a 0xbf43c847598f5a 0x28cc3988a2f1d4a 0xccc1a482830e86) (w 0x256c11c8c4306fa 0x51c08b80031102 0x128c26280190ede 0x90c0a8477b81be))))) (q (q (q (q (w 0x10044bc87730487 0x1ad4621868b082a 0x643b7895b0d62 0x1d123d4c4a3098a) (w 0xa946f88a2f03d6 0xc25182830e86 0x1ea4440495b81be 0x21bc08b877b05ee)) (q (w 0x131400c876f0b6a 0xddc251858d0b12 0xdde3ac87ad1296 0x1d66401870710f5) (w 0x10dc27280ef0ecd 0x14ec20a8e7d0876 0xbdc26286b10d6a 0x56c44084a30eb2))) (q (q (w 0x220c3d6894b06ee 0x1db4121879086ef 0xdde1bb88728487 0x16623acc3571791) (w 0x21ba3b3c3fb07fa 0x214c072877b9afe 0x22923d4c3771fd6 0x1eb607284bd08f6)) (q (w 0x25761a7896d0709 0x1bec4018325062a 0x1ea44a5815b1303 0xbb44b649a386ee) (w 0x15ec4e48381027e 0x23e40b48ff3064e 0x1ea44d18899161e 0xdde43983770006)))) (q (q (q (w 0x1bca3d4c2911471 0x25ee339829112f6 0x226c4d1c0e510b1 0xbd408982ca9373) (w 0x44e0cf81e7052a 0x30fa3a9c4a30ea5 0x2fdc1b8873101fa 0x348c3ca4acf8672)) (q (w 0x37c14186a4969b 0x2d325aac3010e86 0x9a567cacf188a 0x38246ab4027812a) (w 0x10543358ef7054a 0x2d3618086b50d62 0x22f45d2c3010d69 0xd9c4954bb19136))) (q (q (w 0x13925e4cf7b0d6a 0x345408f873b005e 0x2fa6251814d01ba 0x2f221bdc37b1179) (w 0x2f2625184c5082a 0xe245f5c1830bad 0x252c5ffc4a3098a 0x328633582a49897)) (q (w 0x220267aceef09c9 0xc625886f169a 0xddc25184c50032 0x37c2518cf4969b) (w 0x1d141b5895a9897 0x295442b495b8ea6 0xe241bd4a5590d2 0x3a747f584a3098a)))))) (q (q (q (q (q (w 0x6473e843b09ca 0x128c5a6829d098a 0x1ac417b8d3899eb 0x220467a853b1fd6) (w 0xc1bd888699eb 0xdee25184c50712 0x6414e843b0c91 0xb0a324c4a3098a)) (q (w 0x1d3401b87350672 0x3982692c0e91d16 0x31c5fb866f0672 0x3aa474e84e51a4a) (w 0xdec3248e7d0a76 0xa745a68377188a 0x45c25184c50032 0x2b3a1bdccf51102))) (q (q (w 0x16645e487f90ffa 0xff41fd80191d3a 0x225c44384a3098a 0xc1bd829d17fe) (w 0xa921bdcb4d06ee 0x1ac433586498e66 0x226c5d883010bee 0xddc1bd84c50712)) (q (w 0x128c5aa47338946 0xc399886f0ff3 0x3752399c37706f6 0x7ac1b64acf8a3e) (w 0x40ea5aac2a5145e 0xaec5aa82f90d26 0x39f421d84e51b8e 0x1d9c39b80030946)))) (q (q (q (w 0x66a349c8010506 0x137c15f82c10672 0xbe417f87949763 0x1cdc5cb86929793) (w 0x37c3a987430506 0x2d3439988bd1156 0xddc1bd84c50032 0x28947f5437b8946)) (q (w 0x1acc44c469386f6 0x28941bd828f0006 0x2292349c69306f6 0x1922399c86301ca) (w 0x19ac5d283010bee 0x13141c48a5510ae 0x192634984a306ee 0x46c07b83dd0e51))) (q (q (w 0x39f421d843709ca 0x645a6864901ba 0x1d9a324c4a3098a 0xe9c4164bff9002) (w 0x139468a8bfe99eb 0x10545d2885719ea 0x641bd8b4d0c92 0x1a4c1bb84a3098a)) (q (w 0xa3481d46499fd6 0x33d427280f70e6e 0x14ec52a80dd01ca 0xdec1598feb0c92) (w 0x128c2628019188a 0x1ac2146c69306ee 0x1a4c43746499942 0xac3e38e808d27))))) (q (q (q (q (w 0x10dc0bb84e50efa 0x39f470482a50876 0x1ac464480070cd6 0x1a4c5d28301082a) (w 0x131400c828d022e 0x2d341bb80030946 0x2ee2003c37b0566 0x2202146c51f0112)) (q (w 0x2ec42724007800e 0x3a474e8005018e 0x1a4e1d684e486f7 0x1d8a52ac32d1a71) (w 0x1ea415647638a3e 0x1afc2ec47a98306 0xd940c18d390f52 0xe242c3894b1106))) (q (q (w 0x1c1bb84a3098a 0x3a5434a81fa8f53 0x135c1558ae51432 0x346a0fdc28f0b0e) (w 0x226444886f915ca 0x7ec512828f0006 0x7ee00385870f52 0x1ea643280e5114d)) (q (w 0xdea5a6c1fb1569 0x10043a887850ea6 0x16242c684a31dee 0x1d0c0778c4a9763) (w 0x12f4442883d1c02 0x16bc33c84a309ae 0x3a2a5dcc14f028e 0xda45fb82c3006e)))) (q (q (q (w 0xfcc24a88a70c9a 0x20fc04484e5074e 0x20fe08b889f1d3a 0x20fc4ad8f9310f9) (w 0x10542df814f1772 0xc5d8840d0716 0x128c26280190712 0x21c42c4858d022e)) (q (w 0xddc00381fb169a 0x1be40ae8690907f 0x21ba348c8911116 0x94c034495b83f6) (w 0x2ec60018fa31d1a 0x39f2349c0fd0d25 0x20043b38bb1172e 0x1cac39f82830ea6))) (q (q (w 0x37c25187430e6e 0x1a8c2bd861c972f 0x1ca45cb8e2b10f6 0x1d0c06f88010ece) (w 0x20fc438895b0ea6 0xddc2628019000e 0x220c5a681170946 0x1d9e2518fa68c3b)) (q (w 0x11d441fc1591075 0x4ba4adc1470b7e 0xf1c59a85250106 0x3bdc3e283910ede) (w 0x16bc33c84d7097a 0x131400c85890b1a 0xc436895b0946 0x1bcc16481d48edf)))))))) (q (q (q (q (q (q (q (w 0x22430b82391c02 0x21d4322864d166a 0x10341c584151c8a 0x1d9c4ad886d0ede) (w 0x12f42d784c5156a 0xc33c84a309ae 0x2512164c6950b0e 0x1a8c8258767946a)) (q (w 0x1dbe37c8bdf06b2 0xddc2c382c910f6 0x220c30e81fb000e 0x7ee0718be8800f) (w 0x251c1968d391111 0x20ec70d887c8593 0x1a5419681591906 0xcb469c886c86ef))) (q (q (w 0x1c2ac80031102 0xcb40c18aac8c3b 0x214c54b8870928b 0x15742988e7d0876) (w 0xc224adc881000e 0x1fec3228ec91016 0x10ec7de8599081e 0x1b1c7158a970bee)) (q (w 0x153c19689871ab2 0x1a8c30e80070a62 0x18744ad88710d2a 0xb2616488808613) (w 0x225c47b8b3111b5 0x256c52a869092b7 0xb241bd801307be 0x1fdc3fd874f0f0e)))) (q (q (q (w 0x16642ae840f0826 0x161c00184a31cfa 0x45c00385310a9e 0xc2430e89a910e2) (w 0xdee71f88908593 0x4940258e8d10e9 0x12f41bd894b1662 0x26a4001867909ae)) (q (w 0xb2421d865701de 0xdba164c3090c3a 0x187443d430985f6 0xa3c3598fea86f7) (w 0x195c0778dd08d23 0x15742988e7d0876 0x1a461478691000e 0x1a42359c0ef0cad))) (q (q (w 0x220230ec2c90c3a 0xb241bd861d0ac2 0x21bc003854f0b0e 0xc4c191895c8593) (w 0x1d9a1bdc7071006 0x13408f45618df2 0x1c2ac887a809b 0x1a4608389848c3b)) (q (w 0x1d3e130826b03cd 0xb243b3c29d1569 0x22041ba88728f0f 0x28d44b9437592ca) (w 0x1bcc30b86310c8a 0x7a47b447f78d2a 0xccc1ab837106de 0xdd444089d70fee))))) (q (q (q (q (w 0x1d4c43885b30b62 0x14c42c68e5d0aae 0x153c164861d0f0e 0xdd643d8587000e) (w 0x14c42cc8df11001 0x3efc3a987f48c3b 0x187625187430c3a 0x21ca3fbc16310e5)) (q (w 0x3dd445848019efa 0x139407784c3159e 0x14c42518e7d0876 0xdd43c3815d0b5e) (w 0x1c2ae8003110e 0x256e57585609007 0x153c2c38803117a 0x21d2401c00706ea))) (q (q (w 0x25762618acf1eea 0x21b24b9c2811ba1 0x10ec27280ef12ba 0x14c400184a31cfa) (w 0xdd43c3815d0b5e 0x22023c3c0070aba 0x161c40187870ede 0x7ac058476f86ea)) (q (w 0x1e1c30e480383e6 0x1dbc1ba85af000e 0x1cba003c8830592 0x16ec00c80351ea6) (w 0x243c06284c509c2 0x251445742c98946 0x153c7f58881128e 0x353c45543758ab2)))) (q (q (q (w 0x15642a78375113a 0x251442c43758592 0x18767f5885710d2 0x7ec2de84351cb9) (w 0xdd4270861d029a 0x1c25182c90ab2 0x974133811283f7 0x4002089c35306fe)) (q (w 0x128c270803501ca 0x3cb40fd42c9921e 0x7ee0fd80e5000e 0x7ec1bace6510a5) (w 0x115c2d541fb800e 0x67a30ecbdf160a 0x11d4421419f86ae 0x1cbe0a381590b7a))) (q (q (w 0x243c077815b1c7d 0x16bc33c84d7097a 0x21cc00381fb1296 0x10341e487288edf) (w 0x16e426280c50032 0x243c25184e1006a 0x221c4ce88848793 0x19e41bb8e3e8f0f)) (q (w 0x21b426b886f0b5e 0x153c2ac84bd1102 0x1c48780ef0792 0xdde00181fb0ede) (w 0x9041b4819b1465 0x156444049458c96 0x257600383c9128f 0x21f24c2c14f14fd)))))) (q (q (q (q (q (w 0x1c1e4854f1b96 0x3cb41bb495d92ba 0x7ee00381fb022e 0x3f243c1843d1289) (w 0x1cc43968e5d17ce 0x7ec07d80e71be2 0xd42a8800312ba 0xddc25184e1121e)) (q (w 0x7ee003876f0792 0xfca1bbc2030d91 0x2adc0cf43c98846 0x243c0778feb10e2) (w 0x14f23b7c86f000e 0xdd43b7453d8d12 0x1f474b476f800e 0x252c077812500e6))) (q (q (w 0x7ec437890f1352 0x21ea3b7c76f000e 0x45c800494583f6 0x7ac058806a92bb) (w 0xea4517806d03e6 0xa9481f8435087e 0x1dac4ae82830ff2 0x39c39687310e82)) (q (w 0x45c0018301018a 0xbe43ca406b806a 0x20b47f541f3945e 0x21c425184e1074e) (w 0x10fe0038375000e 0x21ca3a0c2971ba1 0xc436815d06f6 0x13123fcc43f128a)))) (q (q (q (w 0x2c40a9495da07e 0x17940d18a3493af 0xe9c440857b12c6 0x1384001806b10da) (w 0x1fe448789450946 0x10fc0fd876f000e 0xa3c6e840079106 0xce4120837080d7)) (q (w 0x10fe10b819a83f7 0x19ba3b7ce8517ee 0x10023fcc5552072 0x2ff475c8d15086a) (w 0x163c08c80e30b7a 0x2ab6067800e928b 0x21bc4398d891295 0x2d3625e847a95d7))) (q (q (w 0xafc16083410335 0x2ec63a781d4972f 0x60c188896d03ad 0x2fa610d819a9773) (w 0x187c262824b1d91 0x1e344158fc5071e 0x1e0c3c587a30e5a 0x86c14480370336)) (q (w 0x139475782bf0586 0x4c1ed4bff8946 0xe3477d4c4b871a 0x187c2338f649907) (w 0x1f4c415838f075e 0x1e243c587a30e5a 0x10f410d819b0f06 0x3ec36c8f1d0d1a))))) (q (q (q (q (w 0xd4001833b12c2 0x1c48784a309c2 0x374071873a871f 0x252c51288709a37) (w 0x163c0018bfe944b 0xcec5fb85950b26 0x3e44294bff800e 0x34965128aeb17fe)) (q (w 0xf6a6acc61b0da9 0x360e1d684e50056 0x38fc6d1cb3110e9 0x135c25e8db19352) (w 0x312c74e4dbd8cf2 0x163c0778dbc9b83 0x2ffc26f8dc11296 0x1c6928a2515d6))) (q (q (w 0x2ffe20783de9297 0x1fe625186870ff1 0x2892692c7e11c9d 0x21bc575894b071e) (w 0x20b45af8bc69297 0x2bae67a84e4944b 0x252c2518d832002 0x1d9c4a54dbd822e)) (q (w 0x37046de88709b83 0x163c4d48da29b7b 0x4926d1c0071b7a 0x368c43d4dbd9352) (w 0x2ec26d1c0070b1e 0x20b46e883e9052a 0x7d41524bb1834e 0x1b5431e836c9b8f)))) (q (q (q (w 0xc043578b1f1ef2 0x3be41b64dd58d0e 0x368c6e04dd98daa 0x370624085c89b47) (w 0x368e0018da310d9 0x19ba700c71b149d 0x2bac07787eb12e6 0x1f5c00386870946)) (q (w 0x1c2ca85930826 0x2bae0778aea92e7 0x3ef2711cc2f06d9 0x164c2c7841312e6) (w 0x25ce6d180070b2a 0x380443a8e7710f9 0x19bc4398f7b1662 0x277c14f83011352))) (q (q (w 0x252c00384a30d0e 0x11cc0ee85c89c53 0x20c1ee883b08b6 0x36f47c7904b0096) (w 0x2bac440894b01be 0x38a44d48b3110ea 0x163c2c384a312e6 0x21ec6d180070b26)) (q (w 0x1fe20eec0070b1e 0x21c23fccf8f050e 0x186c32341dd83ba 0x252c0ee876692e7) (w 0x40fa0eec00310da 0x131406f80e70e62 0x38a66928fbc9b47 0x7760ee82c91295))))))) (q (q (q (q (q (q (w 0x20b2164c78d1601 0x1cc00749bb9376 0x35263888d489603 0x38ae46088db11ae) (w 0x3dec6d185550ff1 0x1fe62518eed0d0e 0x2e5c15f878b2055 0x393e14184a309be)) (q (w 0x100472dc40f07a9 0x312c07d873b1906 0x1d0c0018e4f09ca 0x164c4a581dd0946) (w 0xeba625c0070b2a 0x2e5c3c48e4f8fa6 0xdc25cbc59509be 0xcec608821913ae))) (q (q (w 0x2d5417f81f293af 0x1cfc03681f393ae 0x1cdc207841b0eda 0x39c7de87310e56) (w 0x130c141833b1b46 0x139407d85950b26 0xa0c3a18c4b172e 0x128c4a58003000e)) (q (w 0x3ba46fe49d783ba 0x21d26d1c2830d0e 0x37f62d789a9159e 0x312c5cb84e501de) (w 0x128c3a182830006 0x39860ee894b000e 0x1b62714c2831c51 0x3e125f4ca3317d2)))) (q (q (q (w 0x8743c880b303da 0x1a45f48341067e 0x38a4207841b07be 0x1db439f878302aa) (w 0x1cc4395872d0e96 0xa0c00180e70ea6 0x1c3fc8eed071e 0x3ec25187431486)) (q (w 0x1a60ee894b121e 0xe34641873b1a49 0xa0c0038eed00d2 0x243c07d84a30e86) (w 0x37f4034c1dd1296 0x45c730890f01de 0x2d3443440b38b5e 0x3ec42d8da302ab))) (q (q (w 0x2e5c54b84e513ae 0x135c2c385951896 0xa0c00380030cf2 0x252c0ee84a30e86) (w 0x77405983750b5e 0x3bc0448dbc8167 0x2e5c54b84e510c6 0xc2c78c4b11aa)) (q (w 0x1c25187430506 0x87605981dd1296 0x3bb403487531cb9 0x252c73280070946) (w 0x26a471f406983ba 0x7dc0f680b086eb 0x7dc40182a483ef 0xcfc2de879102a2))))) (q (q (q (q (w 0x405c21a84450682 0x290c14185571cba 0xdd439941f78eda 0x1cac39f806d03ee) (w 0x1a407387530e62 0xe3c48780ef01f6 0x12f4059821d1cca 0xa74001867909ae)) (q (w 0x252c00384a30e86 0xcec0f9406983ba 0xb7c32240b38506 0xdd45678e2a83e7) (w 0x55442d41f79352 0x2cc0f981f710c6 0x103420a84e501de 0x10045cb806d082e))) (q (q (w 0x164c2ca8fc51906 0x135c25e85870b1e 0x1c14180030cf2 0x1cdc3a984c501ca) (w 0x1cac39f87310eda 0x1a406f874301ce 0x2ce4a581dd0946 0x55625e8db110a5)) (q (w 0x3bc0aa90030b71 0x2cc521890f204e 0x131407387530f92 0x19e426b806901ca) (w 0x1c25187430506 0xc43681dd1296 0x1e71685e48007 0x4a2034cb5f0bc1)))) (q (q (q (w 0x2f72059c15d0a42 0x13820aac0130032 0x776251890f128a 0x87c0f9c1f91841) (w 0x876001887e83ef 0x7521bac5871755 0x9ac5d8838f9e0e 0x8cc5af845303ce)) (q (w 0xb442f0882d0d02 0x2bba20dc2cf052a 0x163c487444582fe 0x1fe631385e08e97) (w 0x53454a8cdd0b7d 0x53c563480381f2 0x252e19682b0928b 0x79a4ebc61103cd))) (q (q (w 0x88c50c8ddd15de 0xada54bc1d303ae 0x1f458042b78ab2 0x2ae655c85d4958f) (w 0x88c5a6cad10561 0x20cc56381d703a6 0xc8451c4ac78306 0x178251cc2b10632)) (q (w 0x2ec636a8b978c2e 0x3c4a54bc183152d 0x1c243414c4b806e 0x35741968b7c99bb) (w 0x196455d85d496fb 0x12f40c18beb0cfa 0x1a0433e85270e16 0x2b1c10e84d7097a)))))) (q (q (q (q (q (w 0x2b1e10781e69577 0xaac158829112d1 0x163c486496995a2 0x35761f686589a4b) (w 0x368e33e868117d6 0x1a246d8c5f91e1d 0x242c4be8c849b7b 0x1d2a485c31f1772)) (q (w 0x368c55d4c8581f2 0xcb451e4da3843a 0x1dc0408e96947b 0x21bc55d8da3152e) (w 0x368e3858e3a9577 0x227260bc617182d 0x86c36a4ddd864e 0x38a67528ebe9bfb))) (q (q (w 0x38ae32684390c8d 0x346c20083a907b5 0x2852716c4a30d26 0x148438a4e3b874a) (w 0x18141cb85da9cc3 0x1a0e29186829cc7 0x1fe273bce95121d 0xe3a740c1e71562)) (q (w 0xa542f084530e9e 0x3a2e0d38dd1105a 0x25ca711c33d1c45 0x69c20d49738482) (w 0x3a3e31783c49d1b 0x2baa003c1a7000d 0x367c4384aeb8946 0x3bc55d8aeb1d2f)))) (q (q (q (w 0x3b260b785d49d63 0x3b464168047000d 0x3ac40728b7510d5 0x135c7464eb19576) (w 0x26e2777c6ff1dd3 0x2d5277dc29d1b3e 0x26e4141833b01fa 0x3bec180829d01be)) (q (w 0x2d5655d81b30166 0x2d5405980e510d5 0x1bfc55d8eb11dde 0x312a059c881043a) (w 0x139448782c10876 0x15644f64b558946 0x312e37085e093db 0x3a758c1a705a2))) (q (q (w 0xcd478f4eef96ba 0x2ce059887a9df7 0x287c787c107000d 0x2bac75888829e3f) (w 0x2bae55d80b313da 0xb02796cd771105 0x1a4c3524f538322 0x37c43a82830602)) (q (w 0x6cc2518a1f10e2 0x39442985591576 0x87455d8aeb0166 0x1c6443940b39102) (w 0x1a96059821d10f6 0x309a575c2f717c9 0x3d961608be5842e 0x2cc4394f699e02))))) (q (q (q (q (w 0x135c0778e769eeb 0x56c59988749cef 0x135c73b8e8c9f0b 0x1a9410e8f750e02) (w 0x3e142ac8f329cef 0x8747ba87011106 0x54465c4f858d4a 0x1dac2dc858f08ea)) (q (w 0x39c3a580fd0e5a 0x2164435858f01be 0x156473b887d1f0a 0x1c0435280b31576) (w 0x220410e8f750e2e 0x52c23a85be8167 0x2aec07280b28d4b 0xa344de87628167))) (q (q (w 0x3f0c2dc49bd8926 0x3dd624685cc9cef 0x2ce10e80b30cf9 0x7521bdc16306f5) (w 0x3e160d3882d07d2 0xe027c7ce391105 0x11d43254fa79fe2 0xa545a385e09f57)) (q (w 0x53c5bc4faf8596 0x1e0c19d8be89f63 0x11342044be98e5a 0x11e619a84789f67) (w 0x5122b0c57b0ac1 0x9744c44fbd85ee 0x10227dfc9c9064e 0x3f162408fc3891a)))) (q (q (q (w 0x3f1e30783970ba5 0x21ea089c6950225 0x3f2610e80b30e16 0x8747e486f5161d) (w 0x135c78f4fc98166 0x1bd443888531dd2 0x243a774c0b3043a 0x3ec5f44f1f9f92)) (q (w 0x3ba47e48f1f01fa 0x21cc55d80e70366 0x220c059821d0e1a 0x39410e80b30dea) (w 0x19f410e40b39576 0x28d43624abb8166 0x35ae6b5887a97d3 0x2622774c1752061))) (q (q (w 0x8961c38381044a 0x1bba78fc4711735 0x115c5ef4fc99daa 0x21ba7e5c6950dda) (w 0x33dc6664fd38642 0x2a4e0a58a9299ef 0x10227ebc22f05a1 0x35541a7856f1f96)) (q (w 0x3f6e31285e29aab 0x51210eca530439 0x175c2e980210d7a 0xe941928e689fbf) (w 0x174c2ea8025153e 0x294c43f4a9f8c06 0x3f7e1ce8fde9fc3 0x79c1de81ad0bc9))))))))) (q (q (q (q (q (q (q (q (w 0x3fae1488fe3801e 0x3fb62e990090bad 0xfb609483ed0249 0x175a7dfc57b1f7d) (w 0xe927f7c39d031a 0x3fd60c68ff39cd2 0x1f527fbc25d06fd 0x39de2518e771be2)) (q (w 0x3c2c21e90330da5 0x39dc2a785570aa2 0x163c513890f006a 0x11f43324e778946) (w 0x1a5c65e83970812 0x180c5c78cab0ba6 0xa747feca9f1ff7 0x189c4da4fff897a))) (q (q (w 0x32f2801cbbd136b 0x32f44da50099956 0xc54806cbbd136b 0x222a7ffcfff2027) (w 0x17b443650159796 0x3f847ff901990fa 0x3efc43d4fff843a 0x39de4298fff1cee)) (q (w 0x21d2813c96d03a9 0xc5455890270112 0x214c7ff8e77064a 0x22642f688fe9cef) (w 0x257c2158d549fff 0x3ff47ff8d559276 0x2ef43188cf09ffb 0x404c7ff902b9daa)))) (q (q (q (w 0x14fc30e4ffd9ffa 0x187676a893b17be 0x24ee26b85af1106 0x18725efcfbf11f1) (w 0x24ec5ef898102d2 0x18c42f0461d89ae 0x75404488dd1277 0xc545de896d1562)) (q (w 0x12f47fe861d064a 0x8744298e77053a 0x3fd444f461d9fc2 0x180c7fd85d50ba6) (w 0x21925efc61d097a 0x221273bc8550bda 0x4062442c8a70bda 0x2f7e7f0821d17be))) (q (q (w 0xc54190900d1109 0x18747f0821d17be 0x3efe0c18d7497bf 0x18765ef861d0ef5) (w 0x17542e983211fe9 0x1dee4498603153e 0x180c0c28ff30ba5 0x21f425e8a9f9aea)) (q (w 0xf1c2f885eb0ef6 0x9d48014bdf897a 0x1dec5ef887d1fe7 0x18741e385f10bd6) (w 0x18767f0821d097a 0x56c7ef83ed1fd9 0xfb62c7890f01de 0xa74389871111e6))))) (q (q (q (q (w 0x17b41f6889097bf 0x4054389829d17be 0xfb637d87111ffe 0x385448c897d1fd5) (w 0x221438890151fde 0x28fa1f6c71107da 0xfb419283210d7e 0x1c447f0821d1cee)) (q (w 0x6142eb43258c3a 0x3bc71f43ed873a 0x163c26b84bd121e 0x294c389815b10f6) (w 0x2f7e37d8882910b 0xc9430e8853110a 0x2216388887c864b 0x3f8430e83250bd6))) (q (q (w 0x3fec449421d843a 0x153c4f743259116 0x323a30ec60312ee 0x1a42f249ef8452) (w 0x257e307895e9c7f 0x3f7e4798ffb11a9 0xc2f68ffb10f9 0x26d443e4feb90ea)) (q (w 0x17b47f58bbd062a 0xc9619283158006 0x25dc33285671a79 0x9d47ef8e590c06) (w 0xc960ee887d064a 0x26e451283511fed 0x18dc7328567822e 0x221a4dacac90d96)))) (q (q (q (w 0x26d4623cd7f188e 0xc9618a83251cca 0x26d66d78ffb11b9 0x23fc0898e651171) (w 0x45c26b89b51126 0x35566aa88be936b 0x39946aa81130acd 0x45c26b84bd1ffa)) (q (w 0x44e00189b50c6e 0xc940898e65188d 0x45c3d64113862a 0x44c2c7858709ae) (w 0x12f423d8890864b 0xc9469c811709ae 0x44c2c78587062a 0x11ee559821c864b))) (q (q (w 0x35fc44c86951f91 0x44c192847b0b0e 0x294c10e8fe1062a 0x17b43d44113864e) (w 0xc565648003022e 0x45c732858f0e65 0x3c14b82ca864b 0x20b40d38351077a)) (q (w 0x26e444f83ed144a 0xc9418a811701ca 0x1c4c3888fe1043a 0x21f218ac1130df6) (w 0x22422b3c0030bda 0x311c732858f1b12 0x3f8410e83150ace 0xc5608987130e22)))))) (q (q (q (q (q (w 0x8747ff8d7f12cd 0x1bec3888fe10006 0x2ef2089c3150226 0x2a7c18ac65d0c4e) (w 0x1a8c453893504ea 0x17c42f5877b01ca 0x87425e8fe10006 0xe3a2b3c113078e)) (q (w 0x2f1c0d389ef0c66 0x224c627882d144a 0xc2f885eb064a 0x159c38887131fc2) (w 0xf1c10e86a309ae 0x1dea10ec6cb0226 0xc841e384bd1a72 0xc9600185eb0be2))) (q (q (w 0xc943888d391125 0x3f8400185f10bd6 0x876089821d0642 0x31643bd8d7f08f5) (w 0x3f8400185f10bd6 0x12f408983c7043a 0x3f6a089c8730d46 0x2ac449d421d876a)) (q (w 0x3f1c204432583ce 0x11ee1408b54871f 0x79a2b3c62703cd 0x7fc32e477b8c16) (w 0x32446f747a98c16 0x24d63128d348f5b 0x37d24b3c2230cb9 0x26d651a832f0c56)))) (q (q (q (w 0x19924b3c22f12cd 0x28fc2ea83eb03fa 0x19ec73683eb8ba6 0x7f42ea4a538ba6) (w 0x8b443f4a9f947e 0x1a5c2b786c69593 0x311e0c88b708adf 0x34d634c8c9103cd)) (q (w 0x174c2ea8e6915b9 0x28d26aac6030e12 0x37d26c4cdf50c62 0x89c13e4daf8c62) (w 0x16f26fac0c10172 0x1cdc5e44e6588c6 0x275e34c89d69cdb 0x3f2630785830d81))) (q (q (w 0x171a7edca1f10a5 0x289a7efce4d1fce 0x40042714fe1806a 0x3fae2c780e50946) (w 0x3f867f58fe109c5 0x3f6a7f5cd2d0db1 0x3ba41524ff581ca 0x21bc7fa88749fef)) (q (w 0x3ff6029811e9feb 0x369a0eec58f03b9 0x11bc2f78d070c2e 0x320a800c1131fff) (w 0x275c364500380ae 0x3fb24ebca350d8a 0xddc577500d874a 0x17bc76543778c22))))) (q (q (q (q (w 0x21ea818c24f2027 0x19f443e870b2002 0x40ce1208bc8a003 0x2b247fa900110d9) (w 0x40062bd89d69593 0xdca81bc631191d 0x5c4152503b829e 0x41262a38138a087)) (q (w 0x152606b85490975 0x3a826c0570389 0x14145a7504f80de 0x39fe2d38e7e969f) (w 0x2cf2770c5031dc1 0x1be46405051851e 0x39663878e589903 0x26f2700c1631c01))) (q (q (w 0x1bdc4da49bd8a3e 0x3f763838fdc936b 0x1dba810c6732041 0xeb424b4005800a) (w 0x1cbe39789a6892f 0x3a0a3b7c2d71859 0xcb44be49a797b6 0xac42c08d04985b)) (q (w 0x1c2c33f4d05865a 0x3b960b28ee49d07 0x3432397c15b0e5d 0x153c4c3505396ba) (w 0x41561cb8408930f 0x282a82bc70b0cf9 0x3faa505c46700be 0x416643d8feb8b1e)))) (q (q (q (w 0x5bc81483d3038d 0xe242e985d70bee 0x416282dc24f0bde 0x93c43e50598676) (w 0x1b2434c877aa0bb 0xfca3bdca350d8a 0x3c3c746505f876e 0x3c3e33982d29d1b)) (q (w 0x20b474584531eb5 0x18647894e8b978e 0x41860fc86469eb7 0x418e6d384671d65) (w 0xf6a709ce130c3d 0x282e2f783d51416 0x271a832caa10c41 0x271c0965051a0a2))) (q (q (w 0x7760ee88bea0cf 0xa440c4818d1fc5 0xcb44be82ab0562 0x35527f1c3c71fea) (w 0x306c46e4d55897a 0x77407c874b1132 0x3faa7fac113029a 0x3fd443588590676)) (q (w 0x3d227f5c99d0226 0x164c82d8e2d08ce 0x3554479890f0bde 0x22dc033832d01f2) (w 0x218c46a889111f2 0x3f8c564899d1fd6 0x41441af4d558226 0x35540898ac906ca))))))) (q (q (q (q (q (q (w 0x44c82c887086bf 0xd7e43f835f1106 0x355608f804b07e5 0xd7e43f899f06bd) (w 0x49a716c22b0fc9 0x18bc49e4fe380f2 0x2b245be835e9fd7 0x2c0c341435f90fe)) (q (w 0x1d2c4d44683956a 0x4ac0778b330d06 0x2ad4291835f0112 0x135c74688708d07) (w 0x1b2c341835f156a 0x20c41d46839532 0x3ec4077883f024a 0x21f443d833b0e96))) (q (q (w 0x1a0c1af81130e12 0x368c55a8a990cfa 0x21fc1af8a55156a 0x1a0e7e4882e86bf) (w 0x1d2e5e58d012029 0xd5c30587a90d85 0x1a5437b8e190c46 0x128c2c78fe08f53)) (q (w 0x3c7462386d8905f 0x102254cc58f144e 0x2b2649a8fc70ade 0x80c44c85f111ba) (w 0x17541af8003147e 0x10f45864b038c06 0x128c2c78a271fb2 0x2cce36386850226)))) (q (q (q (w 0x10221c7c935071d 0x340634b8b7d926a 0xa1f0c3e11535 0xcec54c4a9ba032) (w 0x2a7c41b8b029b47 0x34d47204e8d8c06 0x174c1c48e151432 0x3a3269acc910c06)) (q (w 0x1fe2581cb030dee 0x180c30e8a1912ce 0x3a362f888d492cf 0x23747208fc71a01) (w 0x1bdc44c85f1065a 0x174c1c48b0312ce 0x180c1af80030946 0x22441c78e8c9607))) (q (q (w 0x80c7208b330d2e 0x153c2ea863703d2 0x180c2e98389098a 0xd7c58184a30006) (w 0x3c2c196901e871f 0x2fec2ab84e3006a 0x13142a7858f144e 0xcb45644b338946)) (q (w 0x2b26301838f147e 0x368c59985f1110d 0x34d430185d30712 0x128c1af80030226) (w 0x2ccc74688909667 0xc1c78a3f1592 0xe3e581860306be 0x259c564c6031bc9))))) (q (q (q (q (w 0x128c1c7870f0c3a 0x20ba1c7c35f1536 0x1efa30ec4a31b46 0x179411983a70d66) (w 0x3a4b3c1ab191e 0x18341924b03877a 0x2e04513460d8e9e 0x226c6d188a49667)) (q (w 0x289c5e184e2914b 0x220a5e1c58f1b46 0x13142a78d019b96 0x72441b4d358946) (w 0x180c2ea86f70fca 0x174c1c48d349c83 0x2f0c43d4d358c06 0x128c06f80e701ca))) (q (q (w 0x271c4dd8e8a9d1b 0x34d4746886e9377 0x15ec6ef4d358226 0x34d46efc70f0c06) (w 0x2a043324d35871e 0x3e02540c3730472 0x200c08f85bf005e 0x3740a680f9152a)) (q (w 0x200e25184c50032 0x34d669a8fbf071d 0xd5c16582950649 0x3bc5674e8d834e) (w 0x16bc1e38b551352 0x3e061198a24959f 0x28927e4cd3510f9 0x34d422289671d1a)))) (q (q (q (w 0x12e45654967871e 0x28966c08409001e 0x22fc34a8d37064a 0x22c430e83ed1f8e) (w 0x34d408988b90bd6 0xd7c001838f088a 0x76c17c8a2e8c3b 0x15441c88c989597)) (q (w 0x17ac56587ed07fa 0x1f243f08d6d10fa 0x368c14187430ea6 0x1a8c06f80e70c3a) (w 0xe3c0d980030946 0xd7c0898d3512ce 0x3f1c69b8a248c3b 0x227c34a832507da))) (q (q (w 0x229c45285eb115a 0x44c69a89670946 0xd7c001838f088a 0x44c30e887a8227) (w 0xa0c56788748227 0xe3c089876710e2 0x17ac07380df12ce 0x21bc1af80031f92)) (q (w 0x36ac35d89868227 0x175425184c51a72 0xe3c5f583890306 0x14cc27041138226) (w 0xd7e3e987d71c1a 0x14cc1c7c0f709c5 0xd7e23087d706be 0x149a30ec11310ed)))))) (q (q (q (q (q (w 0x33743018de91c92 0x1aec33f8a528d77 0x1aee38486031bd2 0x1c261cc851119dd) (w 0x1fb63018de51b91 0x26322bec57d0811 0x16046a248a58966 0xe0c131898892cf)) (q (w 0x26262c79020930f 0x20c634a88311261 0x289c254873b17cd 0x163c2de84611e26) (w 0x294e2548a26944b 0xb4a565ce530b79 0x10f47894acf8502 0x139c7ad89549a6b))) (q (q (w 0x1bdc47c4d458b1e 0x40cc1b84d818e1e 0x37a67bc8dab86de 0x1932724c1751f9d) (w 0x106a7e4c1f503d6 0x392a20dc1a71d62 0x92c7bc4e4b8d2a 0x3fd60c28b229fc3)) (q (w 0x2ccc3348b970da5 0x3e045e34b338b1e 0x1b041048d889f03 0x15cc4b186950df2) (w 0xdbc7f0837292c7 0x36240ec8bc89b13 0x37a639b8d899bd2 0x3f861ab829505a5)))) (q (q (q (w 0x371280ac1a71665 0x13826e2c2f706d6 0x245480fc61716de 0x2dbc60150218db2) (w 0x3e0c07c8eaf0c2e 0x12ac75f4b6f81f2 0x376c62389549d5f 0xd047574c4794e2)) (q (w 0x3e46fb8ddb09c6 0x163c07c8c469d5f 0x163c48a8a98988f 0x3e0e01b84e69533) (w 0x1cc2819c0fd0582 0x16045f4505180be 0x2ec63428bb097d3 0x179482cc4490811))) (q (q (w 0x1a5c2698ab1073e 0x191282dc6710d32 0x21f45cb90698bd6 0x17dc18d8ab110fe) (w 0x116c82d86c50d82 0x2e5e2b983770b92 0x17942f084530811 0x1a5c2698ab1073e)) (q (w 0x21f282dc6710d32 0xbdc0b083731676 0x51c3fb905b0d8a 0x377c2b98377172e) (w 0x347443a43778b0e 0x21ec1bb87f78ae6 0x1a146528af086ef 0x2bc63428c790ce6))))) (q (q (q (q (w 0x2f1c1d3861712ad 0xddc4388957905a 0x2cee5d6886c86ef 0x17240a28eb50141) (w 0x21d43ff883a972f 0x31e60b0886d10fa 0x15cc68f8611172d 0x21b47a48874972f)) (q (w 0xe2463c85c908b6 0x31e62b9867109a6 0x93c1b686d10c8d 0x17dc436887d10e6) (w 0x31e436286c105ee 0x1c242c385730e96 0x9340e34c7990fe 0x15cc3f68c78994b))) (q (q (w 0x395408c837298f3 0x40040e381ab0546 0x21c4439824f00ce 0x1d2c436887d10ea) (w 0x1fb268fc87f0e12 0x6ac3bd4eb58ae6 0x31e475a8d1ea003 0x4740298de898f3)) (q (w 0x21ea68fc0db01c2 0x44c43b837718f2 0x362453b835e86ef 0x6ac4eb435f9d72) (w 0x16f41af887c98f3 0x21cc2c7814d14a2 0x21cc0a6836e86bf 0x395c362833305ee)))) (q (q (q (w 0x3ad62c7900115e2 0x16f4313845b1361 0x3ad4457877b029a 0xddc1af858f0b02) (w 0xf721afc11310ee 0xa4003437799ea 0xddc23384010e76 0x4646f4437789ae)) (q (w 0x1dee06d80e101ee 0x31ea4d8cbd107b5 0x139c4aa8b41087a 0x47402a8de897a3) (w 0x38443a85eb06ee 0xef4416437781b6 0x11c1684825904a 0x21cc412837698f7))) (q (q (w 0x255c2c9859510fa 0xd7c365872510e2 0x1b44831437790fe 0x5c41b6833d066e) (w 0x93c68f81c70546 0x21cc436887d10ea 0x255e0c88e54904b 0x21d4127877b155e)) (q (w 0x21cc3a5886d10fa 0x1c94384874b104a 0xddc43f835f0d96 0x1c3c43d43778c3a) (w 0x3c4a1bbc35f06ee 0x255421e8825805e 0x36c070811b09ce 0x294c7284d1f8b1e)))))))) (q (q (q (q (q (q (w 0x34543ea87f51c1a 0xf1c68f811f01ee 0x37a680a887094a7 0x3ab44d7833d1545) (w 0x117468b84a91547 0x3ae419990169c1b 0x3bc08c8d15059a 0x19d42508a2709c6)) (q (w 0x38426b852b131a 0x339a75ac58f0b5e 0x53408f80ef1312 0x16044398a351a3e) (w 0x3ad41e38b330356 0x262636585af0e4a 0x12846c18aa318a1 0x133c2f8845d0712))) (q (q (w 0x135c29588b109aa 0x16f42d780db01c2 0x163c75c88bb14a2 0x16f45288a53029a) (w 0x22bc4438581029a 0x38408986a31312 0x16bc39286370b1e 0x383245dcde90d96)) (q (w 0x22ec43b49898b1e 0xd7e089835f06ee 0x1f6c26984671e21 0x138c5a084a10952) (w 0x114422b85de86ef 0x58c4e883a3172e 0x134c4c68e690a56 0x160436286710d2e)))) (q (q (q (w 0x38d245dc4d7064e 0xc9c2c086c50ce2 0x294e0b1822494a3 0x22ee1af8a511175) (w 0x3ccc08c854f06ed 0xdde2c78a77088e 0x138c528c4a11c69 0x3dc08c8a249547)) (q (w 0x21da512c0db01c2 0x3fa445dc1131176 0xde41054b9786be 0x2bc472b8d53168a) (w 0x1604193858f034e 0x128451284e299cf 0x135c295898d06ee 0xdde2f6858f01c2))) (q (q (w 0xddc1e38a251545 0x21b443e85810b1e 0x21c4388871319ce 0x1cac2098a1086ef) (w 0x11bc79983ad1e92 0x17b406d80e114da 0x2e5c1bb88769423 0xd7e1af88bb0226)) (q (w 0x17bc5ee852b0df9 0x21fa1bbc3c700ce 0x14c69a435f86be 0x47c273895500ce) (w 0x22ee07b8ffc8dfb 0x24521afc35f10dd 0x2f444aa84e3043e 0x23042f583da944b))))) (q (q (q (q (w 0x263446383890a22 0xdc2508a7109a6 0x3afc2c08f6b1c16 0xb041a088c31192) (w 0x3e40898f011b3e 0x1b4437e4aa38506 0x7e40e38647023a 0x1cc415287951ac2)) (q (w 0x65c2f68ee90e6e 0xb041a0833f1192 0x3e45518f011b3e 0x1bf606d80e10506) (w 0x3e437e8d9f1195 0x311c6ef88c68dfb 0x16043f688c69547 0x367c4618aa3188e))) (q (q (w 0x1bf637e80f90226 0x2a623f6c33b16dd 0x65c6054aa38676 0x339e3f6889c972f) (w 0x381a37ec35f0dfa 0x1c4c7d34d1f82e2 0x289269ac87b0b5e 0x10f47578f131422)) (q (w 0x163c53889552066 0x3c0419983271a6a 0x38414180f90226 0x1c4c5294a1181b6) (w 0x284443f4a53864e 0x3aba1afc35f0dfa 0x1bf607c8ddb1f06 0x21ea1afc35f10dd)))) (q (q (q (w 0x34b44aa4a119d06 0x34d65088d2d8b1e 0x21c420dc41b0cf9 0x34d626b8d3501de) (w 0x207e452881f09a9 0x238269acd3506bd 0x22cc82b81a71666 0x34d61af81131a6a)) (q (w 0x13926efcf2f038d 0xd7a5c0c4a11702 0x145c35d4e079422 0x1dec43e46bb99ba) (w 0x232453b88c099bb 0x34b408c858f19ba 0x6bc2c0881e99bb 0x207e66e85171666))) (q (q (w 0x34b266ecb91001d 0x207c45788b90ef6 0x135c35d8e0706be 0xd7c5488d3506be) (w 0x311c703435f8c3a 0x3d221afc61d06be 0x3434007461d8bde 0xd7e1af886e8d77)) (q (w 0xdcc1b783371915 0x21ec4b188828ef7 0x347a40fc87106be 0xeb44d849638506) (w 0xa944b18ebf0e86 0x36c070811d06ce 0xcd414180f90582 0x3afa4d8cf010672)))))) (q (q (q (q (q (w 0x26c408f806700aa 0x17ac78082c10672 0x36c0708903119e 0x1582481c28301f2) (w 0x3c041998b050c62 0x15862c089030df2 0x47c19c80671d7d 0x12843498f010582)) (q (w 0x231c2f5898d1362 0x16042b088f50a56 0x36c070835f09ae 0x158614180f9078e) (w 0x343c2c08a5311f1 0x23d42b0887c91eb 0x44c43b835f103e 0x20c46d78be88ac3))) (q (q (w 0x102240fc6950b02 0x1fdc43d4831937e 0x158608988770ac2 0x372c3fbc35f1105) (w 0x265a47ac5610b02 0x10244598903936a 0xccc2c3859f1bee 0x1a5470c8d3b1902)) (q (w 0x360447a88e711c2 0x15861af81130ac2 0x295c4108de1061d 0x474396873b09c6) (w 0x2f747678d830236 0x263426a84a10712 0xf1c2f5846f0a56 0x16bc06d80e109ae)))) (q (q (q (w 0xd7c2b0887d0b02 0x3f045e4430f90fe 0x3c941b987370546 0x209247ac24f00a6) (w 0x209627184e50b1a 0x2e044cbc5811c69 0x312c16949b190ea 0x3bc43a89970cea)) (q (w 0x69c4d8881f034e 0x21b480c88f49703 0x36c070814d023e 0x93c6ef48f590e6) (w 0x464439886d2032 0x2e0443e88f50236 0x1fdc2b08d0f061e 0x2094250899691eb))) (q (q (w 0x3d4a412c14d023e 0x209445789b10506 0x23d443a8a6f1a1e 0x1fdc2b080db01c2) (w 0x44c43b887f061e 0x220c37b881e861f 0x21c22b0c30f06be 0x220c70c83331e02)) (q (w 0x21dc187835f0ac2 0x10142d5430f8226 0x18c45f4435f8806 0x21ec34a86f51a0e) (w 0x21dc1878e830fee 0x1586437830f8226 0x16ae15281710f21 0x138a028c47300a1))))) (q (q (q (q (w 0x207e2c987f78952 0x2096395874d01d5 0x193432585fd1eb1 0x17f63ed8d6108ce) (w 0x23d641280170549 0x35122b0c56110a5 0x12ac78d4997a08a 0x139c0198a669363)) (q (w 0x138a533c3ad00ae 0x2e0641290450956 0x2e025f4c5ef2045 0x93c5f4858f14ce) (w 0x6445b88a2694cf 0x163c4f589150db2 0x64c5194be98676 0x38c40074c4b8682))) (q (q (w 0x1712640c15d1a52 0x17a422d89d108ae 0x49c025803f07be 0x13541c48107035e) (w 0x8c4944d0f8a2a 0x1d2c687800e9a3f 0x347c64083c71a53 0x133c25984b102ba)) (q (w 0x34b62b9851509aa 0x3c44a85ef1a1d 0x57468f8c811a5a 0x135426784b30962) (w 0x23ea687c5730a2a 0x320468f8d0f1a52 0x12cc26a83c702ba 0x14542b984cf0962)))) (q (q (w 0x343e03e800e9903 0x20f612782531079 0x21ea3a0c1030e81 0x49a640c5611902) (w 0x2eec259815d19ba 0x34a400f89ac9a53 0x3bf443a4d2999de 0x15cc6948107001e)) (q (w 0x32044a68bbb0966 0x253643d85610226 0x320612880650389 0x158428a815d0251) (w 0x12cc26b81149a53 0x4562b085151776 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1324106122894049299),(3,963880283702370438),(19,882795696649994373),(32,13825794191),(38,144128933447737351),(40,4169432575156477370375),(48,3837138962656105013265),(52,1144046260103528614),(53,100617462030486),(61,7674750854956036792453),(71,136902553690209),(78,8117549289861649940613),(81,3837138962656239214599),(89,1157518019946799189),(90,864782941971464232),(106,100067639189659),(127,31434395847458016482066455),(128,84023517582450822507331602),(137,16979255381),(138,626465669814888471488665534551),(154,990895284665081996),(170,508963939007668229),(179,468400752277250055),(207,1148518521837527190),(222,69827377356839),(238,76773504597268781186072601),(239,220455974060076),(249,4021678471983831351342),(251,33551713172779043142451252),(253,508942495712141344),(261,130306893258912),(264,68726725247027),(268,30239925592079),(270,132505044328614),(274,9445872497404247769248),(278,16980582641),(280,7047444454062500708488),(289,980482665629869768148489871384),(291,237713202851774116047855476780),(301,33852284393686771224117264),(312,72845455256526777146785932),(317,92363875885065),(326,8892344063958369771673),(333,436895898602676292),(339,16711852185),(347,38388006895679902000422967),(354,9371909852130196578344),(356,2361467000100808409132),(367,14905541229739265114162),(371,9298023808193998979227),(375,137453249159315),(376,118211795779737),(377,1153061707239088283),(388,562985691710447648),(390,4575067281746565644332),(391,9334863232798682423321),(392,106115422920873),(394,77380587593334829736239280),(402,140200216199337),(405,1153060604975915181),(408,13758931108),(418,1432213955031851062),(420,106115690905654),(422,9445602263833748177041),(423,140200686117036),(427,140200551833772),(430,139650863194294),(431,123160269340877),(432,905307647540011140),(442,1148555356684542047),(443,337597330832112948921198766833554386395161),(445,140202833617065),(455,423386199231766535),(458,9298239989222449971368),(484,8744680039376146169992),(496,954878033323925636),(498,1062960026334036105),(501,77380144848948617746481320),(502,13490266245),(512,224306412503116),(525,1121513967241732246),(543,1324092927747874822),(545,4501410923036805791794),(546,16979959977),(547,572019280922140745),(572,1819489987813892140),(573,443208831337013538540277088260),(579,123709689569481),(587,222855504012178968679329153063),(590,1080987069898621072),(591,1148557009912176828),(598,14351972260597132320786),(634,999917878961684612),(667,3542193743102302847003),(670,4612109407376003186714),(676,117661972979867),(688,139100301754455),(691,132507191689388),(693,1153060609002791125),(695,139104060399804),(699,563003834994483255),(702,1139532216391082190),(725,119685870012375052243550249),(737,9408924968811891458255),(743,3186787),(755,581671),(766,8032148673972031706720393975250985),(774,633902378027517753457680793769),(782,4169324488765286457369),(804,563000534983155748),(811,47834460635158),(812,1157563654847406216),(813,1153054011731747021),(819,122106119759861839340838944),(831,140754200305877),(833,9445881522749269876959),(840,855784545856987271),(841,391858252457369607),(850,508960090381033489),(852,864774697043623989),(857,83018967064646),(861,108863933268100),(877,1157565308007497906),(878,4868332964281059952611038222991496),(894,38386863152493740528181252),(900,139103322153161),(906,136905372737752),(916,2804229396311381688324),(917,213856219611140),(918,216055242866692),(919,725163660230246464),(920,218254266122244),(921,1008905282778824789),(922,213858904293420),(923,222652312633348),(924,16711868569),(925,224851335888900),(926,137453047865527),(928,100616656593043),(929,391858251249393671),(930,1010193228048634083570570797104),(931,3285261),(932,1153061709118578878),(933,1080973873006977129),(935,132503634845865),(936,3252501),(937,1842020082055045173),(938,3318037),(939,3350805),(940,9445881516150320717996),(941,3837314620635906121735),(942,906210194089666828643250847785),(943,3350807),(945,8892344063958235553945),(946,869299194304921649),(947,10201243701),(951,311980235037594164794558038020),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,14905541204448148529184),(959,3350821),(960,3186983),(962,3252519),(963,1139503068325773352),(965,3350823),(966,216057927548972),(967,14757656497436332810258),(968,217707194990636),(969,213861052039244),(970,222105241501740),(971,224854020571180),(975,3285297),(977,216060075294796),(978,220458121805900),(980,140204713058487),(982,9335137998564366934188),(984,1148550412037005503),(985,3187007),(990,3350847),(991,104465886970006),(993,3219781),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,217709342736460),(1006,14757823148216879308818),(1007,3252323),(1008,3342435),(1009,33853465129440271045066768),(1010,17114734758),(1011,3318097),(1012,3219555),(1013,3309667),(1014,572004985794387993),(1017,3318109),(1019,51683154124822),(1020,16174669990),(1022,3318111),(1023,508946894631018513),(1024,1148557008100057152),(1025,29319845718424221232062489),(1026,3187055),(1027,3219821),(1028,3252585),(1029,3285359),(1032,7969952814326302613564),(1035,1085491218744549511),(1039,69825095983126),(1042,378315564046663684),(1043,1085491218744549509),(1046,13289054377),(1047,4685909891720541552693),(1048,9224371956932157210771),(1049,12148088979),(1050,9408965508355497320620),(1051,1153061708514558128),(1054,756683909819277361),(1055,10805780496),(1090,141304224292976),(1106,139102718173331),(1117,391835709717291015),(1142,977365239832690760),(1146,25389656059914327467114502),(1153,9445881522748665733303),(1155,689131017068421254),(1156,104465887043734),(1157,110513872085161),(1158,69827377741886),(1159,51682885672982),(1160,95118830076058),(1161,563009333223923780),(1162,69825297276990),(1163,110511187443849),(1164,12953493682),(1165,9408812373322977894598),(1166,112713163833498),(1167,16174653604),(1168,116011094679721),(1169,1153061708313116883),(1170,1153060609606951132),(1171,68725181653069),(1172,990911775527551116),(1173,67624126308374),(1174,51682885394454),(1175,34088551882774),(1176,1153061709319864540),(1177,1013428127551529110),(1178,16174932169),(1179,8006751685094735937600),(1180,1121515614495309896),(1181,17114194086),(1182,17114800366),(1183,16174653609),(1184,192970331111500),(1185,106113677860960),(1186,436899746289295377),(1187,138544975421525),(1188,77077323035185857238147232),(1189,16980025508),(1190,626472622134615048826397655127),(1191,140204713124056),(1192,8006751703236677795904),(1193,968389382095708310),(1194,572017632124526614),(1195,572008835561349142),(1196,34156139369251540314693640),(1197,1148557008301703388),(1198,14610384303066133938244),(1199,1153061709319610556),(1200,572024229194113079),(1201,1764713253186938012756388855562244),(1202,10805780544),(1203,1153060608667197633),(1204,12148129961),(1205,3172948079714691497988),(1206,106115355779241),(1207,990910679573176521),(1208,123705863905296),(1209,4685981960860726730799),(1210,5132068656567198261872026636910624),(1211,1153060609002799292),(1212,3320765255823988736044),(1213,77077913330979720920457388),(1214,12617949331),(1215,968384434159108228),(1216,1148557006153785504),(1217,123709823836373),(1218,508960090515578897),(1219,633901772789642017670159401105),(1220,172882053555386885866214722258851242065924),(1221,105007722922016),(1222,139102718173394),(1223,14832804046),(1224,972890232944377992),(1225,15089679859869974413318),(1226,105015844151461),(1227,21103786585557416535620588825726730244),(1228,118761551667401),(1229,100617327526020),(1230,16980041909),(1231,17114833145),(1232,9297843613625530097688),(1233,819738700769837109),(1234,1085473624411111560),(1235,309510702373046268248740380676),(1236,10805780576),(1237,1153060607593250925),(1238,1013428673683046536),(1239,69825498669118),(1240,51682885427219),(1241,116010759012502),(1242,1148557009375174839),(1243,16980353230),(1244,819754098429173814),(1245,8892294514464917758084),(1246,77380144799400223604736153),(1247,1126021967399051411),(1248,4685909891719199383574),(1249,118207768879236),(1250,118760209064072),(1251,100615582834820),(1252,1153060605781213337),(1253,113812808843336),(1254,1747420847360221188),(1255,572010485164728400),(1256,119861063303365),(1257,882762704321036296),(1258,118761551708361),(1259,140754468700334),(1260,4685981937217938202656),(1261,7674638252319962153096),(1262,1343597),(1263,69827377725500),(1264,14027432132),(1265,1080987069898670280),(1266,1085498365838753873),(1267,571992890495336480),(1268,8117549295912521187534),(1269,571992890495352870),(1270,4686035998007666155573),(1271,12282372271),(1272,14295834788),(1273,117112150016204),(1274,120410617634994),(1275,16711852233),(1276,1144052860663316655),(1277,201766424133708),(1278,4132570621552836050990),(1279,120960776315013),(1280,4685909891719199383577),(1281,572008834085085222),(1282,981902380739747991),(1283,1153061709319880926),(1284,900803498021822473),(1285,2292135137996457148764911801876486),(1286,2140029502323630850052),(1287,572010484829167686),(1288,139104932765792),(1289,3320792278522472734724),(1290,138554572898500),(1291,76171182140342293685936261),(1292,139100905971886),(1293,117112082825309),(1294,118761685950660),(1295,16711753881),(1296,1135039061788557445),(1297,32989040255012),(1298,38387527266823185864245252),(1299,572010484829143110),(1300,1605741),(1301,99517816225964),(1302,16980222116),(1303,18135842874295424141901830),(1304,1153054011731583152),(1305,34088551882790),(1306,16980091054),(1307,1139532766281162899),(1308,77380661434346622783234212),(1309,3320765255824928448516),(1310,139100368715908),(1311,129754453082280),(1312,855784546058444950),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1316,130300517253180),(1317,139102919475378),(1318,139104127500494),(1319,1153054008711504032),(1320,120960574890067),(1321,139103322210497),(1322,16980025513),(1323,508960090381426720),(1324,1153054011731607725),(1325,140754200223957),(1326,4612122903329531928601),(1327,633898146676378555374531641518),(1328,140204578291884),(1329,562985691106377760),(1330,4612122903328927907865),(1331,21103786585557416978428037530080583704),(1332,4169292959168036388889),(1333,4169401049959085973512),(1334,4169401049959085973529),(1335,100061396803607),(1336,4685909891719534927897),(1337,30240126844950),(1338,563017031214440493),(1339,508960090515644448),(1340,4169292949822187552793),(1341,38388007008284184792236081),(1342,83015275585544),(1343,508960090515308561),(1344,633898146602046584692788396064),(1345,130300517498972),(1346,13154230309),(1347,9445602263833211363488),(1348,9261251928781256573075),(1349,90168342839381),(1350,138001393885276),(1351,38387564173810036329750553),(1352,16980582593),(1353,436871705521209361),(1354,391858252256043033),(1355,139100369002632),(1356,572010484828979255),(1357,1080956277666537557),(1358,120410953179314),(1359,129754453123240),(1360,201764276387884),(1361,572010484829003831),(1362,563017029805252677),(1363,4132561606655657492524),(1364,4132561614353581309996),(1365,14647106647829904506884),(1366,85222285688964),(1367,3837251556495415623705),(1368,102266125492391),(1369,12080291865),(1370,12080840789),(1371,12282405037),(1372,954873085387112580),(1373,92915712581717),(1374,1135039063399170237),(1375,4169432588350818664516),(1376,137997098778716),(1377,69825297104947),(1378,105559626096665),(1379,12483657775),(1380,1139543209560932520),(1381,4685909895568966672416),(1382,14351814601070975533060),(1383,855784545655636019),(1384,12685058222),(1385,16711360598),(1386,68725651431484),(1387,563000536661000252),(1388,864760955631550519),(1389,13758734500),(1390,954875284611965093),(1391,851279296895164548),(1392,572010484829126688),(1393,117112149426308),(1394,12148162733),(1395,900799097895395409),(1396,990895282853126277),(1397,869291495843684413),(1398,1013430876733325513),(1399,16979959972),(1400,9261089775001992413271),(1401,108308070047826),(1402,131947905556553),(1403,122606351818844),(1404,12617965749),(1405,68725651447868),(1406,247715573369208839),(1407,4132570614954423861292),(1408,761192459464155268),(1409,110514274451588),(1410,1153061709319880894),(1411,508960090515800137),(1412,117651435364375),(1413,16711360596),(1414,38387896282773301974540332),(1415,139644487065687),(1416,136903762026582),(1417,999917878962200726),(1418,118761551708253),(1419,139103053717710),(1420,1139529467276443854),(1421,14094393499),(1422,99516876472454),(1423,563017031214342189),(1424,391851654179504150),(1425,14295531653),(1426,117108995408006),(1427,47833453846550),(1428,4649007398023202455628),(1429,16711868629),(1430,108312969494662),(1431,563000536660975669),(1432,1013420428419661977),(1433,91267988725847),(1434,79171347292193),(1435,292766963879641105),(1436,9445881489759289999505),(1437,1080956279209861169),(1438,12148162693),(1439,136904298913985),(1440,14647138180724011745284),(1441,16712081633),(1442,106115691372716),(1443,140203773083820),(1444,633897844481704544924962390160),(1445,8302007728900404797638),(1446,12148129956),(1447,123709756727497),(1448,972895730502394003),(1449,118209782145156),(1450,215427259165901850785358168068),(1451,224308560019506),(1452,12953559214),(1453,15838257189),(1454,109413689344135),(1455,1144046262788087982),(1456,1148550409084117152),(1457,1153027619761291424),(1458,69827377872990),(1459,77380144799411771631329440),(1460,77380144799408473029337248),(1461,9445746396066469306528),(1462,972888031169290373),(1463,572004985593061401),(1464,11140980807),(1465,118761551593565),(1466,16711950489),(1467,4169432575156343218193),(1468,508942496181780497),(1469,9445863475360914858144),(1470,132505782550729),(1471,1139543209829392544),(1472,28412966872744668191309828),(1473,104465887019183),(1474,1148524020133937318),(1475,1013431976379195542),(1476,103366240837765),(1477,1622127),(1478,11006746693),(1479,1153060609606951100),(1480,1122439),(1481,1153060605781254304),(1482,887266306565939208),(1483,25389471587965043948535812),(1484,9408852906269715513494),(1485,3837283095438514528273),(1486,9445818439364641202336),(1487,117112082866329),(1488,9372026932528314458153),(1489,131403921899695),(1490,563009333223759925),(1491,972891882211311751),(1492,9408852906269715611798),(1493,1148555358832672879),(1494,1080943079768596521),(1495,140203907358897),(1496,137999850397758),(1497,5131994380165357688429141639807056),(1498,8855301943827497287845),(1499,1153054009718317232),(1500,106115020169352),(1501,1139534415280120018),(1502,139101174472878),(1503,909383),(1504,9445881516148173177001),(1505,314466089639715044312509202436),(1506,69827377872958),(1507,15973408937),(1508,1819489987679658030),(1509,1080973869852729385),(1510,963869838073323654),(1511,8191327264458147291289),(1512,314470623369815538601507864580),(1513,131400163344446),(1514,1130512369262256190),(1515,56826191981866681509355545),(1516,4169401060404647960601),(1517,3136320334185749331972),(1518,4169432588350818648072),(1519,141304224292990),(1520,106115355779217),(1521,1787959290313760772),(1522,4648867771589668995111),(1523,1837530776884428881),(1524,4685909891719199383602),(1525,13154820265),(1526,257510570782376071020819980296),(1527,508942496047636512),(1528,212944427136656475319624056836),(1529,279253416822448153),(1530,4575283472122610548780),(1531,47832917008403),(1532,34088551653395),(1533,53332421550148),(1534,572010485097603104),(1535,3837341644433029365768),(1536,1148540514956067020),(1537,391851654649405465),(1538,8855513621256522236069),(1539,617050326775963684),(1540,4575080794195117850668),(1541,378330957209452548),(1542,563012080190726176),(1543,9408812373322977894601),(1544,69822679752751),(1545,247725470047715335),(1546,140204712902849),(1547,1076490610653593680),(1548,508960090381459488),(1549,328785314934104086),(1550,12953329680),(1551,563003285440167968),(1552,2361457992901419450412),(1553,37782916774043436552929324),(1554,4648867771589467684908),(1555,4648867771589669011500),(1556,120960709206217),(1557,68725651243067),(1558,16980025491),(1559,69827176046639),(1560,69825296998447),(1561,1148557009039663292),(1562,167679415926828),(1563,122060220833993),(1564,1148557009375576286),(1565,1139542110049312935),(1566,9408924967160811806901),(1567,30239858483222),(1568,247725470584791078),(1569,68725651152941),(1570,68725651284027),(1571,572010484828921881),(1572,14430052518),(1573,571987392802971689),(1574,1153061708514328752),(1575,9482446177196128600118),(1576,307037240588845604125068541956),(1577,9445872497405589946549),(1578,69825297104955),(1579,69825297129531),(1580,1157494381789184064),(1581,1153061708514443454),(1582,15973671113),(1583,140203907539145),(1584,120960709206212),(1585,103908211408928),(1586,3837283095438648746009),(1587,572024229395554336),(1588,572025876515348512),(1589,3837359659931050491912),(1590,378330957544996868),(1591,247720521641435143),(1592,57177356419077),(1593,631425591586668714559125586110),(1594,118211795820694),(1595,122604070346814),(1596,1153060607593210023),(1597,896320791733649543),(1598,572024229395554366),(1599,69826370846779),(1600,4169432575154531385361),(1601,27203967239142594794635270),(1602,4685909891720541560857),(1603,4132561614353581310013),(1604,68725584339004),(1605,1819489987478298665),(1606,571992890025566240),(1607,15973408943),(1608,16174735535),(1609,4648863265240792809516),(1610,999917329072046230),(1611,314465183056012789434441646124),(1612,50583642480708),(1613,1139540462862303419),(1614,1148550411030372524),(1615,12953510069),(1616,67623992074276),(1617,140203907457217),(1618,3837215523849770246152),(1619,132507191951564),(1620,132505782591689),(1621,1153060609002537147),(1622,887266306096152584),(1623,1824027674583752780),(1624,1783495277937418316),(1625,1148557009912430780),(1626,906210194089666828643116384302),(1627,9408965499558397796542),(1628,563003286044188704),(1629,563003284902903825),(1630,132504104681649),(1631,16845807780),(1632,999917328869679127),(1633,9297978721614351212598),(1634,12953493668),(1635,981902929958609095),(1636,562985690770808864),(1637,999917878962102422),(1638,108863866339462),(1639,972891882211819653),(1640,8191327264457543311495),(1641,1144046262788145329),(1642,990904630581133457),(1643,1144046262788169902),(1644,1837515932202229766),(1645,3837359659931050475552),(1646,9799016580),(1647,33853944681730844303654916),(1648,4132561606656597205053),(1649,1148538315999994054),(1650,563017030878896181),(1651,58035080741373720947752985),(1652,571992890830938144),(1653,1148557007965921332),(1654,122601385640006),(1655,1139534415280120004),(1656,1148557009173881022),(1657,4169450606599229276177),(1658,12282306631),(1659,8818507547516800925830),(1660,118757994471559),(1661,38387933077173461364097068),(1662,7121298999746791473297),(1663,16174719149),(1664,139104395952254),(1665,140754468642997),(1666,16980287669),(1667,16712056929),(1668,892997),(1669,120960574890137),(1670,13289054343),(1671,761192459464155270),(1672,423386199232012313),(1673,572019281391935567),(1674,1842020078028251140),(1675,232759931426677612220204130308),(1676,16711868617),(1677,224855832338438),(1678,123709823819977),(1679,8117549285463603429509),(1680,563003285842878496),(1681,563000535318634528),(1682,572025878663061566),(1683,9445602263833613959323),(1684,9335065928323260661847),(1685,108314513285254),(1687,1013430876733325465),(1688,990910679573143685),(1689,17114734631),(1691,17114456265),(1692,12617949353),(1693,1153061709118578910),(1694,1085491219885859020),(1695,9445881514501254799550),(1696,9445881516150522241214),(1697,107764220493956),(1699,1153060609002799297),(1700,1139543209829277849),(1701,968384432145899670),(1702,1153060609606779073),(1703,140204712886465),(1704,972895730502500488),(1705,1139548160517644476),(1706,62871559102898828831039510),(1707,1787953244006555652),(1708,572024230469156911),(1709,1139548159443837116),(1710,77682782046644707368804521),(1711,972895731106570390),(1713,1148557009912316094),(1714,1148536666665402575),(1715,436884902143926289),(1716,572025878461554743),(1717,136902150922336),(1718,549493036112338997),(1719,9445746397716005126337),(1720,1013428677710028996),(1721,136905372737751),(1722,16980517028),(1723,4686035998007800373303),(1724,139102651064473),(1725,8892303534860459868296),(1726,7969961826475842797703),(1727,139101174407337),(1730,15101239497),(1731,68010268698602297154412704),(1732,14905541230836763238432),(1733,9445818463005819019433),(1734,968373436022988947),(1735,120960776315027),(1736,77380144857966262831538351),(1737,138554573168781),(1738,117111478493331),(1739,571992890830938160),(1740,9408852908469007302810),(1741,65289669010057028514816133),(1742,571992890495352854),(1743,571992890495377430),(1744,4685864843627626668057),(1745,4685909891720340316215),(1746,4169459613796873543697),(1747,4169459613797343305769),(1748,118210990121107),(1749,14905478154053499658272),(1750,141304224194729),(1752,37783101318059662709833774),(1753,3837197513300155637768),(1754,9445881516149314232496),(1755,15839437001),(1756,9445818463005751771311),(1757,990898033041555609),(1758,37783470270965980770811950),(1759,999919528296767638),(1760,77380144799411771899764896),(1761,100616656683144),(1762,5132068666238604818779713179197473),(1763,490925348289396781),(1764,1139543211977179324),(1765,140204713058524),(1766,1148524020133838998),(1767,7969930299079092674713),(1768,100617260703894),(1769,8302025743848535490655),(1770,14905541237437054328885),(1771,98967322140813),(1772,906210496653181125731168010300),(1773,423386197419933718),(1774,1139514621653680180),(1775,31434469625427112065499144),(1777,38386715538020300621275180),(1778,129755057127592),(1779,9445872508950931734696),(1780,761178162524250166),(1781,83569393803297),(1782,139104395952321),(1783,1139540462862188716),(1784,224855832567814),(1785,563003285440069692),(1786,4868293345967529398097962876371080),(1787,423386197889835033),(1788,9445872513898734149806),(1789,9335133486711153532953),(1790,572024227046481959),(1791,563017029805056045),(1792,132506252222647),(1793,8302034750497363517593),(1794,112713096601764),(1796,563000534513369133),(1797,391858251249369095),(1799,8892402629995449065648),(1800,121504558719036),(1801,1472738658251030574),(1802,16980025517),(1803,14430150857),(1804,140204713058494),(1805,76473781971626089083576337),(1806,4021858626415561875526),(1807,9445746381771072995481),(1808,17114800353),(1809,572024227247915055),(1810,572025879535558743),(1811,17114800321),(1812,279805883901465139706052263940),(1813,508966138500735024),(1814,140203907342511),(1815,761196308224721031),(1816,824251651280019591),(1817,4575080794195117875246),(1818,120960574963913),(1819,423386197419933721),(1820,17114800369),(1821,9298239993622107324548),(1822,9482765982246688776256),(1823,139654084280486),(1824,140204713058473),(1825,141304359002224),(1826,508960089911697440),(1827,1148557009979580604),(1828,727940177163600655280634904581),(1829,1153061709319676092),(1830,9445746396616225054880),(1831,1824000734870953990),(1832,12839492372788973043793),(1833,4685909891720273322016),(1834,747667363440812054),(1836,1139543211977056432),(1837,3837341644433029382212),(1838,1837521980522930254),(1839,139104395993269),(1840,136905372737689),(1841,132504910110884),(1842,436900846203306001),(1843,140754468692149),(1845,995412079304810661),(1846,19647295310230786880356356),(1847,47833453633555),(1848,33539064520742),(1849,544757996422807953489852440646),(1850,54431866011724),(1851,8855193843688987762712),(1852,423386199231766547),(1853,824251651548455047),(1854,4649011904371877331020),(1855,1148538315932745878),(1856,132503634804905),(1858,47832447107091),(1859,563017029335531597),(1860,1648386740299874343),(1861,1085485171363733673),(1862,140200014872745),(1863,9408915955563980447878),(1864,972895727750684819),(1865,1013427027099984008),(1866,139652338819167),(1867,819724955532304406),(1868,1148526769114284198),(1869,1080973868241920017),(1870,391843407640846340),(1871,9408852905719624155286),(1872,9445818456959444689056),(1873,53332421533776),(1874,508963937866604583),(1875,307043285955930541509908742220),(1876,563017029805154349),(1877,999917878961578119),(1878,69826371084375),(1880,1157565304249065622),(1881,38386900045993434027507756),(1883,123709689569425),(1884,53332622811168),(1885,240187571441019956135555612716),(1886,83019436843090),(1887,1697280620208058318852),(1888,191870819483724),(1889,37480131907821365780660300),(1890,1144037465621504206),(1891,963887429252202568),(1892,1933349),(1893,4169459613798484222000),(1894,14905261978522136944672),(1895,3837359664329499680836),(1896,963880283702370455),(1897,9445602264933595480209),(1898,140204712665279),(1899,96768366002309),(1900,1153060608667254963),(1901,77379554481079565961142425),(1902,8191327264454791602311),(1903,968389931113570457),(1904,999917329071923353),(1905,3542193746401240399948),(1906,58337533764408135539343493),(1907,129755526832261),(1908,314454301432251563378183651334),(1909,4686022496006420889679),(1910,572004986935435337),(1911,896316943107244164),(1912,14429765767),(1913,7933005263191407771793),(1914,234200376306352132),(1915,1783478785128718412),(1916,1648379043718479921),(1917,27203708975713965157310508),(1918,990909029500002437),(1919,15972491303),(1920,391847256133115929),(1921,15973531687),(1922,9371909829592087273534),(1923,963883583378350217),(1924,1949831),(1925,3320765255824928464902),(1926,968374537145335961),(1927,1130507972356915350),(1928,7268485583388174262297),(1929,2878016373705731522564),(1930,3210048751038498021398),(1931,549493036447842323),(1932,218261246066738),(1934,572008833883758630),(1935,3837359656632179826705),(1936,1842007985816510510),(1937,38386973868998523199995908),(1938,436884902143983641),(1939,179771359150084),(1940,68726725238869),(1941,3837251556495415607321),(1942,9371508992730026483767),(1944,69827377856572),(1945,4685981954812607651913),(1946,4169450606597887303728),(1947,17531453733450004876681220),(1948,68723436593188),(1949,1787976336301154310),(1950,34088820334630),(1951,314465485176787228646323568644),(1952,68725584339012),(1953,3837359658831538552840),(1954,69826370871355),(1955,4685981958660092977200),(1956,3837283095438514528281),(1957,3837206520499544596488),(1958,143617668984422448746939432964),(1959,508942496182009897),(1960,68726725271643),(1962,15053106176229332729888),(1963,68726724976693),(1965,314470926228392185669124931588),(1966,508942496182009901),(1967,563012080190865453),(1968,4169459613797343174701),(1969,508967238012370989),(1970,311980235037594166445973274646),(1971,436895898468458528),(1972,20937105661722705870220209271324483606),(1973,391843405828792327),(1974,2140029502325107515398),(1975,4575283472122610491436),(1976,105007723020320),(1977,4612235519711716900941),(1978,77380144799410672119685280),(1979,887266307572621385),(1980,1819524072808636460),(1981,563017029469773901),(1982,1148557008100139191),(1983,990910679572619397),(1984,1144046259566731433),(1986,977391632340353193),(1987,8154032899861215109193),(1988,4169432579004298559535),(1989,14647106637931078631428),(1990,14610114074992051601452),(1991,16712081534),(1992,2140029502325107499012),(1993,16980517060),(1994,19647332235249081842548777),(1995,4169432579004164341805),(1996,118760209064086),(1997,999917328065257622),(1998,1787975784867184646),(1999,3837242549296160636935),(2000,98531291572679967443910697),(2001,508963938873499696),(2002,319784162456428548),(2004,468412297619251205),(2005,4169459613798484017169),(2006,15089828495700107870212),(2007,1148522370866446502),(2008,508960088569397265),(2009,131406270963916),(2010,122103906101030099490308114),(2011,441403896880578610),(2012,572025878461669447),(2013,572025877991931983),(2014,120957017620541),(2015,139104395632809),(2016,3837206520499544596516),(2017,1085491219885859022),(2018,132506252427473),(2019,16980222153),(2020,508963937866588197),(2021,1153061709319626942),(2022,14905252968024146075666),(2023,88859884907659498210000902),(2024,15101305038),(2025,139101174472756),(2026,88255421988844984502124548),(2027,1076464776828543126),(2028,76473265944723366846775390),(2029,16711753752),(2030,9408852893623519715481),(2031,77380661308244735987122336),(2032,9408681751339047633046),(2033,7969714099905612619909),(2034,8892344072204908544196),(2035,1148541615004565708),(2037,17114800335),(2038,1139518469945229444),(2039,13490364549),(2040,12953329760),(2041,9445872508949119869097),(2042,14295572613),(2043,2576014589999930154452790685089798),(2044,572024230267854903),(2045,9445872508949656772796),(2047,9186987508796462997545),(2049,222854899623056136559195734025),(2050,15053115173532311601228),(2051,2140065532221906542598),(2052,9445872508949119860913),(2053,68726725025851),(2054,76472380428956835377381508),(2055,7383104139014942495836986222895145),(2056,1837538475210555468),(2057,4169459609948582707241),(2059,15053115172981817532478),(2060,131952670613609),(2061,1148524020133937302),(2062,869299194305052825),(2063,747658567347789906),(2064,747667363440812094),(2065,57177826205701),(2066,4021858607171692167176),(2067,869296994006646920),(2068,4169450606598088564777),(2069,140204712665277),(2070,17114734790),(2071,69825297080375),(2072,4169459609948582846505),(2073,423386197420032007),(2074,69825297096763),(2075,17114259631),(2076,3652860698394811244615),(2077,436884902009765905),(2078,1639378441399410732),(2079,1783494178157273166),(2080,139104395755684),(2081,270245118056177705),(2082,243207575561093124),(2083,139103322218702),(2084,122608030015634),(2085,15101304956),(2086,3837251556495415623687),(2087,689131017068421252),(2088,14647043579839378432006),(2089,12282380423),(2090,119860593500357),(2092,119860794851527),(2093,9335183025764077764777),(2094,131945757810729),(2095,7674777890300112208007),(2096,4169459613796068098093),(2098,4649079449018291306540),(2099,7969817686545534091396),(2100,4464621033075992297545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2603198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1712696c41f1f65 0x138c2c38d359352 0x11c02285e91a5a 0x33bc25084b1022a) (w 0x14542b9894d1776 0x45669480ef0ac2 0xb7a4a6c0fd1825 0x31fc15f86d709b6)) (q (w 0x3ba439b833f0d1e 0x21ea16fc283129a 0x15ac7e14115822a 0x14542b985cd1c9a) (w 0x158408a815d0e1e 0x136e5a287be822b 0x21ea47ac28311e9 0x2bc208aca11022a))) (q (q (w 0x163c2c086c518f2 0x2bc655188b89423 0x299c811802d132d 0xa940e381c1050e) (w 0x36da4cbc24f0bda 0x3b547e54bbb8c06 0x31e633a82ca9827 0x34a641d847110e9)) (q (w 0x2a4a090c1210f7d 0x16046a64d4581f2 0x3e4c34b89d09a9b 0x167c69d4d61924a) (w 0x1d3c6dc81e69b03 0x1a663018699088a 0x18cc0d683c10bd1 0x9de13b81d48e9f)))) (q (q (q (w 0x26f26c1ca5906ad 0xcfc3ca49bd82d2 0x209471990229b5f 0x163c62590351362) (w 0xdc26dcc283129a 0x1a345864de18476 0x32960328ca49c0f 0x133c09384b306c1)) (q (w 0xeba706c5191dfa 0x289c10d843d1c26 0x245436c8ac3057a 0x163c4e0833b01fa) (w 0x2b0e19e8de09383 0x25344d8833f1fed 0x31547744de18506 0x26c46f082a5129a))) (q (q (w 0x340c6f34c558506 0x5944c34de18b02 0x25e410f8646930f 0x340c4534de797ea) (w 0x38ce6f0887c9c27 0x21ca726c32110e5 0xcb46ee4e57864e 0x39a64d888249bbb)) (q (w 0x392a741c1ff04f9 0x33cc4284e4b9cae 0x220a679c8ff1742 0x128475e4e4b9c96) (w 0xe6428c84cc9d5f 0x261c4268e9b1d6b 0x19c434286d70666 0x16ec2de854f0d8a))))) (q (q (q (q (w 0x219414e830e9d7b 0x395c2c78ebd1c26 0x3152187cde11c96 0x31562c785ed1b72) (w 0x19c475a89871089 0x340c2b049878d8a 0x1a1436b8333130e 0x16ec53f854f0d8a)) (q (w 0x392c2c7830f14ee 0x1604112430f9cae 0x21cc1878e57028e 0x394c70387d6844b) (w 0xdbc2de8eb91ef2 0xc3e2c78373048a 0xbdc1128bef10d9 0x185c58249879c66))) (q (q (w 0x220c49885f70c8e 0xdb41998581049e 0x29fe17b824f0bda 0x5bc53389f110e9) (w 0x29fc6cb8113132e 0x261c0a6886d049e 0x21bc11282f71c66 0x87c64949879a06)) (q (w 0x1b1434a8882932f 0x21c2533c9870b02 0x1b1434289611422 0x261c53385810b1e) (w 0x11e2112c87b044a 0x261e1b9836f0496 0x284634682ff1619 0x3832533cec10ac5)))) (q (q (q (w 0x29fe28c84cf1d5e 0x40ca582c9b11f59 0x26c439d8b05125a 0x36e62c78aca9a07) (w 0x262481182451619 0x3cc0a685bd1b72 0xc3a4c4c58f09c6 0x163c0a68db91422)) (q (w 0x3f6430b865e861f 0x28463018ac9153e 0x894564c71110e5 0x87c30f4de18b5e) (w 0x19a448a8e078da6 0x138c01a8f0a9c1b 0x7645fa4e1389c2 0x1e8c410875d0c42))) (q (q (w 0x21ca719c46f1d4e 0x2bd42de4bdf97be 0x1efc4584af59bc2 0x264682889f18aa) (w 0x2114193872f028a 0x342c08b81130d46 0x3e464f88b08e5f 0xfca422c85d0ac2)) (q (w 0xe644f8816f180e 0x18fc3978845180f 0x3bc57a887d08ea 0x13842718333074e) (w 0x3b0c25489af1d5a 0x2f7c3658acb0e4a 0x16ec2de854f08b6 0x378433c81130d46)))))) (q (q (q (q (q (w 0x18fe2d7822510da 0x18fc397c4d71c79 0x3ae231fc5af044a 0x16bc112863f0e5e) (w 0x174c35e8d0a8c7f 0x2302397c74b0732 0x2bd638886031b6e 0xc8457c8c471171)) (q (w 0x232439785611cee 0x17b42f88c5915ea 0x894351886d0c7e 0x2d04411463f8b5e) (w 0x10645ee875d00be 0x13742698e330712 0x39cc1d484a10952 0x1cbe23785b90a9e))) (q (q (w 0x54433787e90ed5 0x136c45f4bdf8506 0x45c054809917be 0x2d6c0e34bdf81de) (w 0x1945cd8b5b8bee 0x2e865d0885119e6 0x20ac02f8d032089 0x17dc209875d17ba)) (q (w 0x1a1429a86c71c66 0x1cbc2718ba117be 0x39cc45683a9075a 0x1a8c1938d05028a) (w 0x16e42a78117028e 0x1db40a8472f88de 0x2f743ff805f0e62 0x12ac53384130eb6)))) (q (q (q (w 0x9240e24ba18952 0x2f7e396878d00be 0x2f7c3b58c8102a1 0x2f7e4d882bb067e) (w 0x1ecc1a182dd0cdd 0x5443b587690fd2 0x2d6c32642dd822e 0x2d6e12880651736)) (q (w 0x17c8228bdf1e39 0x19345ee861b0372 0x299c20c84130c8a 0x2e8427184e1075a) (w 0x45c23785b9088e 0xb720dcc6a30226 0x26bc756821f17be 0xeb45ad81b90d1a))) (q (q (w 0x111c5d084e109c6 0x221423785b90e5e 0x45c31f81130d46 0x89438886fb10da) (w 0x135c37d8e950b5e 0x38320dcc5af044a 0x2f4216ec7d71052 0xf7c739805f09ba)) (q (w 0x245433486d3043e 0x1cbe25084d30712 0x22163c9876902a1 0x21ca48ac7310ed9) (w 0x128468841b98372 0x327c4c688b91737 0x3164432858f0ac2 0x19e40dc852b0d46))))) (q (q (q (q (w 0x89438883c709ae 0x2e6c4434bd18b5e 0xb142b08c9f131a 0x21aa162c4d710aa) (w 0x153c2d784d706ee 0x1332443c46f0b72 0x11bc2508ba11e22 0x2e2c5d94b9b8a9e)) (q (w 0x2e6c27083a7064e 0x16e42a78887088e 0xb1423781130d46 0x19e429582250df6) (w 0x221e1e385af09ae 0x163c435858106ed 0x1bec5e882c5110e 0x6e4295863f044a))) (q (q (w 0xf1c2d784d70cf2 0x38543d68c4e858b 0x23243018561188e 0x160442d86a318b2) (w 0x222442d858106ee 0x19e426b81b9058a 0x10220dcc5af044a 0x1352162c48b08fe)) (q (w 0xdde1cc85190b02 0xddc43a447f91ba 0x26323d6c1b90c7f 0x163c42284e30942) (w 0x19e426b88dd0a56 0x21162d782250df6 0x134c2508a6f09c5 0xe644298561193e)))) (q (q (q (w 0x16043d681b9108a 0x89426b86fb1d2a 0x40620dcc8730b5e 0x1eb62d782250e22) (w 0x17b42f88af51191 0x8940dc87ad1112 0xd841f841b98b5e 0x16bc721822486c3)) (q (w 0x284414e87868f5b 0xdca3c3c89912c2 0x220c58682451b66 0x14d427083d10f0e) (w 0x1a8c22e8ec30952 0x19e41b287250226 0x153c75c85af044a 0x16f422d81b90b76))) (q (q (w 0x22c44ce8a108f0f 0x116c3c3847f1382 0x1c942dd85bd0a9e 0x19e40dc83650f5a) (w 0x1eb474a85af044a 0x29dc43a447f89ae 0x40a4436478788fe 0x11bc2df8a670832)) (q (w 0x162443a81130d46 0x6e423f87870b1a 0x137c6aa437786ee 0x6bc2f1447f874e) (w 0x5bc02d8fce8f0f 0x410407b80f91a2a 0x21ac46e84e70732 0x2b2c22e84350f02))))))) (q (q (q (q (q (q (w 0x394453387ef0fea 0x3ae42de81130d46 0x21643c3800e80b7 0x258445289ff0c2e) (w 0x220a21ac86b1d5a 0x354a3c0ceb91312 0x1e1e196898d0ce2 0x1e0446e830f113e)) (q (w 0x19e426b852b086a 0x14d4301854f0b5e 0x16c25484e1074e 0x1bdc3018db70b76) (w 0x16bc112886d10fa 0x217202dc1b906ee 0x1cb2187c3a7180e 0x3e41a587b52046))) (q (q (w 0x191c10f830f01e6 0x138c27085f7006a 0xbdc16b84a90d8e 0x93c5f783711d86) (w 0x1c94365869510da 0x16c31b8a7708c2 0x16f475c854f08b6 0x19e408986a30b76)) (q (w 0x6e41b285af044a 0x32b426a405b86ee 0x2374033811f09be 0x16bc33c84d70a56) (w 0x16046db858f10d6 0x3ce43e86f70c06 0x20a40e08e890c8d 0x379c3eb81f103f2)))) (q (q (q (w 0x1a544ba846b05ae 0x2fbc392837105ee 0x21b40798637049e 0x16c2c7858d0b12) (w 0x89433c86a306ee 0x16e0dc83650b5e 0x5425580570e55 0x3b3c3f784e107ba)) (q (w 0x3ce53385630752 0xc3e37b872f1105 0x21c459681af1665 0x2f0c6d185d30186) (w 0x17c18788830baa 0x16e4079841307be 0x16c0a681130d46 0x1bdc301886d0372))) (q (q (w 0x71a187c5af044a 0x220c62b8c8b1d92 0xf6a1bbc60307a2 0x134c1c4875b20a2) (w 0xddc27084a10956 0x117423287d70fb6 0x1bdc43681b9061e 0x702187c5af044a)) (q (w 0x20ac3c5819d1d92 0x258419e83690c3e 0xffc30186d70da6 0x12a427084e3006a) (w 0x16c18788830d1a 0x89437b886d0372 0x2eec43a85810b5e 0x3fc1a5419d90fa))))) (q (q (q (q (w 0x1ef481e81db03ea 0x1884410882b100e 0xffc254821f09c6 0x10646e280f306da) (w 0x3b2c2dc90290a9e 0x93c08986a308de 0x3cc685887481e7 0x18dc39286cb0d2a)) (q (w 0x16bc112867906ca 0x6e402d886d033a 0x6e402d8deb0b02 0x135c37b8e9481e7) (w 0xcbc1968a3e81ff 0x21f481485f71aa6 0x3fc392869510da 0xd9402d80f30b6a))) (q (q (w 0x16bc11286790372 0x3ce2f8887480b7 0x16c2c08d0b10da 0x14ac3c3856081ff) (w 0x180c6db867909ae 0x38d207fc0ff0b5e 0x34dc35e819d93e6 0x1c941cc8fc70ba6)) (q (w 0x89433c80ff0e96 0x16c0dc83650b5e 0x2b6207fcd4900b7 0x44c3518a670d1a) (w 0x89625482dc8373 0x209216eca7f10e9 0x1c446c5430f82aa 0x3fe07f8872865f)))) (q (q (q (w 0x2a8c1a5c5811a01 0xc3c43e40ff81fe 0x3fc4d881170226 0x21ba07fc2832066) (w 0x16c07f830f94aa 0x16c6f4834a81ff 0x20b4457434b81fe 0xe9c416887086ef)) (q (w 0x11bc2dc854f1ce6 0x16c07f834b10fa 0xd2e28c83f881ff 0x21d41cc85191b9d) (w 0x10d602d85bd08b6 0x10d40a3858105b9 0x153c2df40ff81fe 0x197422d844d1ac2))) (q (q (w 0x180c3888275065e 0x10d607d8f8a85bb 0x2a0229acd0510dd 0x1bdc5c7854f05ee) (w 0x158e30186951b96 0x135c16e88731d2a 0xe4a16ec0ff00b6 0x561ee83d5002a)) (q (w 0x5426f8e890581 0x1e8c3e288211d4e 0x16242c6858f1dee 0x6442f2465d88de) (w 0xe9c26f82c10e5f 0x11bc2df841307aa 0x44c351887d0cba 0x14d407f828305ba)))))) (q (q (q (q (q (w 0x1e06400887085bb 0x104c00a87c51ded 0x11bc2df8cf507aa 0x21c43c0856310fa) (w 0x3fc2c3805b0226 0xb7607f8b0f05ba 0x5123c3c98110e5 0xc9420e831b0122)) (q (w 0x175422283890bee 0x3714152816f0bae 0x16046e5887d0cba 0x16c08986a30f0e) (w 0xb742d985b5028e 0x14d4141869501fe 0x1e02048c0ff161e 0xc6e04880ff0b0e))) (q (q (w 0x3c1d18185004d 0x38c404181250206 0xc6c0a38871166a 0x3a5404882dd00b6) (w 0x24631f80ff09ae 0x1cea07fc01702ed 0xfca16ec0e101b6 0xc9c3b2431b8732)) (q (w 0x2460488560883b 0x24231fc4a109c5 0x1a642be40919a0a 0x3fcc5c789770ad6) (w 0x15ae43e805b0e22 0x36541cc8b0307e9 0x15f67fa85190112 0x2442f5805b10ea)))) (q (q (q (w 0x23722b5c5610ad6 0x390402d465d8bd6 0x17ac2be88c08d33 0x16ec56581b88ecb) (w 0x1a64467858f1d72 0x15ac45787651192 0x6e6048805b0ac2 0x17ac45845638ac6)) (q (w 0x17ac43a456b9172 0x15f443e80910d33 0x17ac44f476580b6 0x1d923c3c8a70afa) (w 0x354a2b1c5610ac6 0xa9417b858120b6 0x1d9602d84450506 0x3ae41e7822509c1))) (q (q (w 0x22c42c78db90b7a 0x17540b78765117e 0x24402d86030afa 0x89631b85610ac6) (w 0x226c1e7caa31159 0x8962b181b9044a 0x23723d6caf111fd 0x16c1418be90afa)) (q (w 0x20042be88b09003 0x24402d87ad0bd6 0x158411285630372 0x16c2b082250f0e) (w 0x3efc02d41b98122 0x35fc46442258372 0x17ac6bf88c08ac7 0x158e0c189f10ac6))))) (q (q (q (q (w 0x1e1e4198b01152d 0x1e1c42e47ad90ca 0x19da3c3c7ad0bd6 0xc9418c82911242) (w 0x200647f87ad8d2a 0x20042f587ad11b9 0x27c470a8787188e 0x24402d81831fea)) (q (w 0x17ac1cc88b08f5b 0x8943d688b917d6 0x6e6048805b0372 0x180c439871112cd) (w 0x5bc3b283ce844b 0x16c72086030baa 0x16c7df822510e2 0xf3e32e88fe844b))) (q (q (w 0x15f432ec69910f9 0x16c2b185610d33 0x1a622b1c2250122 0x1a6602d8091044a) (w 0x60c7fa89f10f0d 0x158c0a686990ac2 0x24402d81b9044a 0x3efc4dd85608123)) (q (w 0x24402d84d71fea 0x8961ab8f808373 0x27c42be81830ac1 0x158411286908ac7) (w 0x158c1e2804700d6 0x2f1c4168453088a 0x135c02d80910372 0x21ca035c87b00b7)))) (q (q (q (w 0xf416940918e26 0x89600c83da8373 0x21ba2b1c4ab1cf1 0x944030457d8306) (w 0x1a46062882480c3 0x1a6636385d1055d 0x314a02dc05b0229 0x1ac02d85731c9a)) (q (w 0x2862048c06b0122 0x274434c800f0e9e 0x19d425984b10746 0x14546978cef0ce2) (w 0xcb402d41158ae6 0x19c82e81c68e27 0x1d2c0b7886d10a6 0x15cc3898dc90562))) (q (q (w 0x1ac048805b022a 0x8a40e8409190ea 0x2ac40f38b910bc2 0x4561498291001e) (w 0x15cc82d832d0d31 0x60c5f5811500d6 0x2447fa844500b6 0x16c384806a80b7)) (q (w 0x1ae61a825880b7 0x19c478785dd09f5 0x1612048c6ef0de2 0x4ec21085c10a86) (w 0x254a0e8c0c1028a 0x141427944458216 0x297c2ef45738b46 0x1bb434d869d1922)))))))) (q (q (q (q (q (q (q (w 0xd4c3828623175e 0x1a66758867c8b83 0x178416886e10cf9 0x12bc27e84f28e13) (w 0x1d3e31285de8e27 0x3a3b2c71b1add 0x181c0c74787999e 0x20060c98f4c8f5b)) (q (w 0x201e398903f1049 0x17fa422c9df1105 0x53c2de4887882a 0x13bc5ae83c4913f) (w 0x17842f282cf0c4a 0x20045f182c0914b 0x229e14180db01c2 0x17842ef80490361))) (q (q (w 0x254e08988789243 0x258608f8cc107b9 0x44c4b3c05b10ed 0xece1d984f292eb) (w 0x260622484230811 0x26262ea8205147d 0xece2d085050765 0x16b24cec57b14a5)) (q (w 0x151627c84f70a8a 0x26ee2c886190db1 0x270631783bf0bbd 0x47a508d01f16c9) (w 0x9146644a538026 0x348c622879094ab 0x1b1c34a872494bf 0x1243f24a7f8d92)))) (q (q (q (w 0xc148214049a05a 0x2ac67348b809503 0x362565c5530801 0x36625b8297021a) (w 0x283256ccc3f06e1 0x294c08f8289005a 0x2fe456c82bf0586 0x22d408988b295e3)) (q (w 0x2c0600188c495eb 0x1802581c47316b5 0x1782300c797103a 0x7840d587bf0466) (w 0x2e063458dbc961f 0x2cda5c5c30106d9 0x39ec6874b9b8292 0x2e863a081a703a6))) (q (q (w 0x30025d9c3010549 0x14242e54bc38b52 0x2f7e2098e5a97a3 0x165a5f4c4191dc5) (w 0x1a5472345979282 0x301e2bc8d869283 0x2fc2627c5831ab5 0x2fc614180df01ce)) (q (w 0x19f2629c0df1f39 0x168c5e84c558e2e 0x2e546304bd18e0e 0x30d412a4b95823a) (w 0x320619f8c7e986b 0x327e1c585f91225 0x2e1a656c57509a9 0x15942e34b878b46))))) (q (q (q (q (w 0x17dc52245c78b3a 0x94c0a483729983 0x33be2ba89829993 0x365a679c7f30abd) (w 0x29ee343833b14f6 0x1cdc2548593071d 0x38407280db0abe 0x3ef4357438f8fe6)) (q (w 0x296a67ac5f71b26 0x157464f4d018dea 0x3740718736993f 0x177c11786349a07) (w 0x26541c34d0b8bca 0x15642dc4d0f8702 0x352614786769a23 0x354e23785890b71))) (q (q (w 0x2522656c5151959 0x18342ef494982d2 0x34ec311869b0d3a 0x19a4272460d8e06) (w 0x356e2f788fa9aab 0x28526b0c4a30989 0x741f949e193c2 0x174c1038423031e)) (q (w 0x18645b24d6f942a 0x36c3964d7f9f46 0x2cde0a78b369b0f 0x44c6c5c5591209) (w 0x19cc35c82aa9b47 0x36ce32785d28d73 0x16fa6dec3a90fad 0x373e2328dc98ab6)))) (q (q (q (w 0x2da6f0c3bf0e9d 0x2de0af80c1089e 0x2d626f3c6050ba5 0x93c5c54de984c6) (w 0x38ce2c684e69c63 0x13dc29f845113a1 0x13ca71ec4af09ea 0x16e2720c5df08ae)) (q (w 0xcc08f459b8b36 0x19c4b04e4380aa 0x1022725c5871c8f 0x2de2bf856d016e) (w 0x3dd25a5c3bf1695 0x171c2044e4d8ae2 0xdca2e3cb691c9a 0x2bf2728c1f903de))) (q (q (w 0x33c09d4afd80aa 0x150e2a181389ca7 0x200272bc4b309a1 0x1c41f94e5b85fa) (w 0xa0c5d94e69877a 0x3dc02682589cef 0x1e543c687370f36 0x1361b9836f0426)) (q (w 0x11da3cdc5f11e55 0x11de2df85bb086e 0x4f609e82e70289 0xe4a173cf65057d) (w 0x16746df4e79881a 0x3abe1dc8fe49d13 0x2af2758c56d099d 0x7c57143218642)))))) (q (q (q (q (q (w 0x32b467c812f099e 0x313275ac15d0aea 0x8ec7924ebd8e06 0x156449385be9d83) (w 0x35c61cf8d709d87 0x27620285790139 0xd8a77ec235014d 0x2d24376436385c6)) (q (w 0x13bc58780689693 0x384670885c880d3 0x285a2e3c4fd0b8d 0x6142ea85d7084e) (w 0x3c3e5ac8382942f 0x3082788c2891001 0x193278dc33f0682 0xd3278ec5ef0492))) (q (q (w 0x1a821a6cb631bd2 0x152e58d86770a96 0x2d8e5b28bbf09c1 0x40225dbc489176d) (w 0x19da132c265177a 0x13442a08e3d01a2 0x34600584af099e 0x3bf22a0c9d109a1)) (q (w 0x154398445988b2 0x140c2794bbd80ba 0x6144f84bbf895e 0x40b402483c49bd3) (w 0xafc3c1843e9c7b 0x20041604efd8582 0x34ea797c66d094e 0x248c48d4f4d8e0a)))) (q (q (q (w 0x3c6e19d8f1a9237 0x246e22684491235 0x9927a9c6070ba5 0x6451d42658e22) (w 0x1bec6094f59898a 0x3d961f6800e9827 0x3dd633a82c709f5 0x18d41dc822f0bc9)) (q (w 0x3e2e4958ff89f07 0x3b4a67eccfd0f7d 0x16a461c4ed384f2 0x5c0bc4c398c52) (w 0xa6e1c5829a9f27 0xf52703ce070dad 0x164422e86d3087a 0xf7c01783b09f3b))) (q (q (w 0x11742dc4fa787aa 0x7dc5b24fad8b22 0x24344ef82d70d5a 0x2f6c26241f78d0e) (w 0xf0c27b4fb381c6 0x33a60a68ce889ef 0x3ef614b810d059d 0xc6a7dfc4b31c69)) (q (w 0x30218dc077076e 0x10227e1c16504f2 0x5340fb4fcb8ae2 0x7b41b841f78b76) (w 0x53419d8af119d2 0xf7473c83da9f9f 0x3f965ac813e9fb3 0x3c7f4c3a318c1))))) (q (q (q (q (w 0x3fd63828c5a9fe7 0x2bc2218c49d0861 0x8cc503449d83da 0x2bc634a86ef1bf2) (w 0x2bc26fcc1610b89 0x1940a84ff78dee 0x400619d8d669ffb 0xe6e1cd8b5318e9)) (q (w 0x2760ae800b0139 0x402601184290749 0x282a6c3c0e11b0d 0x2a0280ac4a90956) (w 0x9da80fca750cd6 0x114465b42778106 0xef46864cb7878a 0x27d625c89f4a06b))) (q (q (w 0x6ac647823305a5 0xb8e1718af8991f 0xb8e17180d31211 0xb8c33b82e915f1) (w 0x2adc0f342e3851e 0x79a55bc2e30356 0x2adc2f08ae51746 0x1aea171c28f05c6)) (q (w 0xb8c1478b3d1dde 0x2ade6f3840885c7 0xf6a57ccb1d1649 0x343258ec0670be2) (w 0x12d45254b258786 0x40f67de800e9497 0x18d2820c00310f1 0x3812821c6a1080e)))) (q (q (q (w 0x44c4304e058312 0x44c447504590be 0x254c43b5051911a 0x17a437482d2a0af) (w 0x232c5d98900a0b7 0xd4c1be505d9152 0x19dc37382d2a0c7 0x23bc71888c48dcf)) (q (w 0x221a835c8eb111e 0x27442e9506d903a 0x3f867f081e6a0df 0x41c62eb903702fe) (w 0x27442b889b309a5 0xf0c1de80470a52 0x1aec71081af0812 0x27446a144d3801e))) (q (q (w 0x14ac293841b0a53 0xef41e182e309a6 0x134e00786bb008e 0x184c2bf86dd0861) (w 0xb8c6eb818f03fa 0x10c01f83bd0812 0x14544e8800f0d76 0xd5c3df443189a6)) (q (w 0x274421885d90c26 0x3c35d80470812 0x11c0d787088863 0x10940ae85c88e13) (w 0x1b8430985d307c2 0x11c16883570dd2 0xf0c1de87090a4a 0x2362292c1af0bc2))))))) (q (q (q (q (q (q (w 0x1ba63a588951ab6 0x41ac3a5c00310ed 0x10c4292840891b3 0x10c600786bb09a6) (w 0x23ec4808e311195 0x39ea292c8d9112a 0x10c40cfc19f02fe 0x3c35d804709a6)) (q (w 0x22a400188a28863 0x5740a044d39142 0x375c56f85d3084a 0x11c0cf813905c6) (w 0x236482e4141801e 0xa0433986ef0666 0x149235dc6e909a6 0xd7c35d82d30666))) (q (q (w 0x1ba4269800f008e 0x1c241de81af0e4e 0x67c171816f0786 0x184c8378141008e) (w 0x506007840903c6 0x1a547f684250d8d 0x67c1718adf0282 0x184c0d780471b9a)) (q (w 0x184c2ea800f0812 0x6bc81b8fe10812 0x174a0a0c00f008e 0x6bc16883570c26) (w 0x5b4494419f808e 0x134c37c852482db 0x3b6429246bb8dd2 0x1ba4269816d0d76)))) (q (q (q (w 0x2ec741891c82db 0xccc1ac813902da 0x2d741688681052a 0x107c21384250852) (w 0x10c420481af033e 0x11c01f83bd0786 0x504171800f0086 0x5b607288768283)) (q (w 0x11c0d78dcd0281 0x15fc2664141801e 0x5044e88eef0cea 0x41c20a0c4310812) (w 0x5fc192419f93a2 0x1b9c21382950baa 0x67c25d8bc720e2 0x6bc1e180470282))) (q (q (w 0x174a0a0c00f0812 0x29aa0cfc42f0852 0xc9642e88651412 0x21541928c050175) (w 0x10a64fc8b5e864b 0x1004728877302a5 0x155429e415392f2 0x69c508442f894a)) (q (w 0x7bc1b644318946 0x2f1422086d689a7 0x134c2ff88150f26 0x15742aa83010d0e) (w 0x27f2269c3011e62 0x85431e84410a62 0x10641b686d70daa 0xc044ef868719ca))))) (q (q (q (q (w 0x14f614a89948a4b 0x25e235dc3991ea5 0xdbc35a82130822 0x1ba66918c4506e6) (w 0x7ce35882d703e5 0x1c26017802d1641 0x180c2e98e6b1ae9 0x17840d18ad090ab)) (q (w 0x10644fd48959a72 0x1a1c4ef86af1bb2 0x110434386b10a62 0x1a4a450cbc5121a) (w 0x4641b748a38cda 0x2366677887a9153 0x16ec2de85531d75 0x10fc16048fb9d72))) (q (q (w 0x15ec4ad491d857e 0x3e8c23385968af7 0x3be46088aa092b7 0xdb40f786ae9367) (w 0x111c2ff49f98606 0x104470e49fb8fae 0x27ea504cbdf148a 0x3acc40e84e10952)) (q (w 0x2d924fdc7950f2e 0x2b7e4868aa1843e 0x2ba2590c1e31dc9 0x1c6c4de4ae982b2) (w 0x2d760b48bd0937b 0x246a5e8c5051d5d 0x14544d6491b8b52 0x30163888ffa935b)))) (q (q (q (w 0x313a6adc3bf1c81 0xea47194c4f8d2a 0x2b6619c8ad89c3b 0x2d6a2fec5ef0bf9) (w 0x89c0534b5b8bde 0x3af205cc0c10172 0x5a459842278926 0x2ee2719c0032032)) (q (w 0x3944554bb98112 0x38cc55a48ab90d2 0x4f2485ca9b1216 0x3f9a105cd930416) (w 0x2cc454d4e339a6e 0x11ec5724b3182ba 0x3906089888088f7 0x21c2735cb310ecd))) (q (q (w 0x1e943fd85990fda 0x16bc262855d0aaa 0x195c487843b0946 0x47c1b386b08ff7) (w 0xdc017866b0586 0x3742618f1316aa 0xe245f5889b01c6 0x20b4487843b0ff6)) (q (w 0x18523fdc657074e 0xe5c07180dd08f6 0xddc0c18beb0baa 0x39041e387fb113a) (w 0x195c1d38e6b1536 0x29ba1bbc1131216 0xa5c7b2447b85c6 0xddc23d886e8ff7)))))) (q (q (q (q (q (w 0x2cc442943779cd6 0x454156437786ee 0x60c7f7837719fe 0x21643a98856822b) (w 0x165481f888088f7 0xe9c1c484c509c2 0x128c089828d0ec6 0x1a1c6b6476386ee)) (q (w 0x1d8c434885910ae 0x1e8a42bc4a30226 0x3dec297889b8b2a 0xed434384090862) (w 0x215c5d0882d10d2 0x203c3f488090226 0x45431b81b30bea 0xddc7318003078e))) (q (q (w 0x21ac719860c9217 0x18362cf860c921f 0x18344568753117d 0xa345d083b50812) (w 0x204c731890b121e 0xddc31b81b30bea 0xa3600183c7022a 0x241445f8e77119d)) (q (w 0x26f43a08763115a 0x226a306c3770226 0x1a1c42b84311ef6 0x1d06089886910d6) (w 0x215a3b1c817001d 0x1d8c435800f206a 0x164c218476386ee 0x21a4435874110ae)))) (q (q (q (w 0x10c608987630c1a 0x10c475e81c90fc9 0x124c146816f030a 0x17d440787e91012) (w 0xc1bb86370366 0x2aca0e4c115078e 0x19ba08ac1c9022a 0x195c19980ef159e)) (q (w 0x7262518687178a 0x1a1c0e48f7b1ce9 0x128c27085951d5a 0xe9c0e4c1131102) (w 0xa362f086170bca 0x10c62d789a91569 0xcf40df804f02a5 0x216c2698f311916))) (q (q (w 0xa146f8829f0542 0x1f5c20085af01ca 0x3ed477c8f44809f 0x31c027889d0f1e) (w 0x1f7c41085f50cde 0x1f6c3d187d7101a 0x171428f87930f4a 0x3d642a787650862)) (q (w 0x2d8c2c385930b2a 0x64472086871ef6 0x128c15982e3051a 0x124c31b83c70006) (w 0xa0c673404f86ee 0x171428f89b908f6 0x161c3ef84310cde 0xf1c7098401207e))))) (q (q (q (q (w 0x1a1c7bd83770926 0x13142aa854f009e 0x28a479441538946 0xa362518fbb1c26) (w 0x442eb87ad0ba5 0xe2414685931476 0x4541bb83c702a6 0x128c7dd86871ef6)) (q (w 0x3d642a7876482a7 0xa7e25185870b26 0x384c146855515e5 0x3dec7dd8153053e) (w 0x124c1e384a30d0e 0x54e089888106ee 0x3332146c3971bcd 0x2a541d38f0b0052))) (q (q (w 0xf1c429852f0946 0x128c7dd86871ef6 0x3f3416c8dd88863 0x208433780c70f1e) (w 0x1e943d187d70fbe 0x18dc21888af0fb6 0x3dec7dd852f06ee 0x34d2063c4a30d0e)) (q (w 0x161c14f80c70a3e 0x14bc7ac854f1c26 0xddc24983c70b5e 0x128c7dd86871ef6) (w 0xa7e5be8376818f 0xa741468e41018e 0x4541bb804f02a6 0x3ca46708c98809f)))) (q (q (q (w 0x31e1fe85551912 0x197c2f082231241 0xddc146829e822b 0x1c0c34d8d8082a7) (w 0xddc0a98883053f 0x3eec7ac404f809e 0x1cc44ae41539ef6 0x21ac6da840886ef)) (q (w 0x11ee7bd8f588863 0x134e53082230bc1 0x188c14f8fc514b1 0x169471e451f8e06) (w 0x2982306c04f09ae 0x188c69d86f11c5a 0x147e28f860d0e06 0x183646d85eb11f9))) (q (q (w 0x21f23a0c04f10e9 0xc3a085eb0a3e 0x1d062f5887c8a3f 0x1d8e5f581831571) (w 0x10023b2c65d0005 0x3dec7dd85931be2 0x390433584a31422 0x22fa3c7c1a90052)) (q (w 0x7223d2c4d71d16 0x20b45e383a70c2e 0x1eb62c987d68393 0x19bc3f58eed1422) (w 0x22c445e86871ef6 0x44c3d2878f0392 0x7260d487650946 0x1fac5088fbb0f59))))))))) (q (q (q (q (q (q (q (q (w 0x128c3438f7b0cde 0x72414181a91c82 0x147c441804f0a3e 0x13c25e876310de) (w 0x3cc00141c98012 0x7260e4886d009e 0x1e3e41590051c0d 0x20745228dff0bfd)) (q (w 0x39c06f8df1100e 0x1c43847a58d0e 0x21b40e4804f09ae 0x128c34980030be2) (w 0x1002349c04f10ea 0x1a1c7dd8f7b1a36 0x18dc25188dd018e 0x13c349851f0eca))) (q (q (w 0x3eec68d878e8f5b 0x18dc3438f7b0946 0x201e02786930eca 0xf2c07180dd06ed) (w 0x1c45f8a950752 0x1eb42f888071132 0x13c00184a309ae 0x1e34981c90a3e)) (q (w 0x175400f865103ad 0x2fac0c18763112a 0xdde28f88828393 0x12f40e487a510dd) (w 0x3dec2518fbb0c6e 0xc2f8886d0d0e 0x13c3b28693000e 0x1e027887506ee)))) (q (q (q (w 0x2202027d0110f1d 0x288a003c113000e 0xdde1828f3103ea 0x1fbc6d8855f1489) (w 0x156435843cb8f26 0x37845a790548a3f 0x14c4358469397a2 0x3d468d478f8d12)) (q (w 0x10045de87a5823e 0x3d9a3d6c5911962 0x15462847ef88ca 0x53420087a500ba) (w 0x201e2ab85510ab2 0x20263d280551a35 0x232c46180071189 0x215e62081c0901b))) (q (q (w 0x218a44ac39d0bad 0x57c0ac88c714d2 0x3a0e8c89103a2 0xb5c15f48998212) (w 0xf043a742d985b2 0x4521e0cde70812 0x177c0c6818307c2 0x199a08ac5d30baa)) (q (w 0x17121f0c8bb1a06 0x1022241c4830b42 0x10ec7dc46678b3a 0x10e421b8b649137) (w 0xa5449f81e6913b 0x242e21585d2915b 0x342a487c63114c1 0x1594576493f878a))))) (q (q (q (q (w 0x32dc74c495d8962 0x26f62868cca9373 0x22960d38f851149 0x114c7c280691e0d) (w 0x1a04416896d204e 0x69c71382950bc2 0x20dc3d88bc09423 0x38ea3d8c2750e0a)) (q (w 0x342c66684030012 0x18cc2c28fe4906f 0x3332514c403080e 0x2dec13f4a69878a) (w 0xe141c081ff1692 0x188c68341ff86a6 0xe160ba873a84ff 0x4f254dc2e310dd))) (q (q (w 0x174c2ea900902fe 0x10c11b4ab98416 0x3a11bc1ad0bc6 0xac3844acf99f2) (w 0x2bb63828c4c8e13 0xf261cb83c90ba5 0x2cc625885651a5d 0x142408284b71751)) (q (w 0x2d560708e6c9693 0x1a5c5ea89cb0811 0x16fc2a78bdf0d8a 0x3be431b8be70e4a) (w 0x1f4c415840b0762 0x1e0c3c4878b0f46 0x3d1463e81910336 0x220418682db1ce2)))) (q (q (q (w 0x1b2c1b286790b5e 0x7b44d78a0105ee 0x30447e780f516aa 0x33a419d8bf913ce) (w 0x156c35646c5829a 0x31f44d989791b62 0x1b143438bc505f6 0x7b419d89af1822)) (q (w 0x1b16674814d13ce 0x1e262aa855d0fc5 0x37223c5cd1b19b1 0x16342c4840117ce) (w 0x163c56f47e39eaa 0x16e41ba864a9367 0x272e1c48b1c86eb 0x31aa5aac14d183d))) (q (q (w 0x9047924b638752 0x2c9e59382be96f7 0x27c2216c42d0275 0x295a5becd43003a) (w 0x2f060a68ba98ab2 0x2f467838b911999 0x41b25eac5591ac1 0x13bc4164c1f8f2e)) (q (w 0x11742de44ef8d32 0x10042ff8f288d33 0x39447984c41903a 0x1a1c0f98a44989b) (w 0x31462f88c6483e7 0x380a138c09904e1 0x3a4a632c3bf0b42 0x5fc5d04c6b9efe)))))) (q (q (q (q (q (w 0x22c00f8ee69743 0x370c134820107ca 0x3a340bf8ba1039e 0x22e0d3882d008e) (w 0x19c42508ced0de5 0x1c0c32d840887cb 0x1cf232dc623053e 0x1bca39ec1e714c2)) (q (w 0x1c9a5d0c4fb0bba 0x1ba42df4c898d2a 0x3fdc61c8b168dd3 0x16e420886ac9933) (w 0xe2c7a44ccb8ab6 0xdec1a681fe99b3 0x119466c41ff8e0e 0x336619c873486f7))) (q (q (w 0x36c2670c5fb1e39 0x1741ef4ce78b16 0x33b62ba8df899d3 0x191432581ef1869) (w 0x1a7e34f82f4986b 0x26062e9898107e9 0x2d9a42bc19310ad 0x2d844374b678b4a)) (q (w 0x34be2d28dc096c3 0x252269ac6231241 0x21ba2b2c5650b3e 0x104c55243118622) (w 0x2a9602d88808b3f 0x1bba6b0c7310bf9 0xcfc1704d818d36 0x25326e0c68f0512)))) (q (q (q (w 0xce47c648a39146 0x1de43aa80eb17ee 0x2fde00b81770efa 0xdca6e1d0331561) (w 0x2dc43254dc9829a 0x22c7c04b7187aa 0x22e0d382cb1ba2 0x13da165c39b07e9)) (q (w 0xa2c788439b8212 0x163c7dd8e1289ef 0x37664a988809ba3 0x2a7a6fcca81154d) (w 0x1a6c20446518ca2 0x147628e887a9c07 0x2202709cc5510f9 0x332c6f14e2d9522))) (q (q (w 0x38ce3438377121a 0x25fa110cc110441 0x25fe34d85a7137e 0x337a4dfc2fd1855) (w 0x382435a8e63882a 0x147c33480e7098a 0xd82735c2830ab2 0xd862868da90772)) (q (w 0x25ba6dfc5a71b7d 0xedc1f745718ae2 0x25be6d4800e876f 0x39b6085850d0251) (w 0x243273ac2871e2d 0xee46674e7b9d66 0x3a2e07288e69d07 0x239a746c00710ed))))) (q (q (q (q (w 0x21e274cc8f1000e 0x380443e4eaf9d1a 0x2e765ce886e9d77 0x15c276cce890811) (w 0x30f443745718a22 0x3b9644d8afe987b 0x3b9e09d85430289 0x61c1584eef8646)) (q (w 0x246648c886e830f 0x2bae4868aeb13bd 0x18d2785c54f1c69 0x185238bc7170e02) (w 0x63c2eb85d5073e 0xc045248a3e9e23 0x63451f4a4990de 0x285430a83a50baa))) (q (q (w 0x7840d683c50806 0x3c5e49085e10bbe 0x1d8a7a2c3891be5 0x1dea6aecbeb1aba) (w 0x2d423bdcac31792 0x22b44524b518a16 0x1956648867d0caa 0x22960d78c7b1a19)) (q (w 0xb8c43782811765 0x132c0a148ad82de 0x2972067c0cf10ee 0x3c06782cd0666) (w 0x262401288ad20a6 0x193c2e985d51bca 0x21bc0728d070caa 0x2a2417748ad85c6)))) (q (q (q (w 0x33c1d284090992 0x26240128b2d083e 0x17541f586651bca 0xb8c32a86510c4a) (w 0x27d420440cf9a0e 0x102454e852687d7 0xfac00783a3073a 0x33c303860503ce)) (q (w 0x341c3128c910b5e 0xb8c43780e5022e 0x11c7b882d2819f 0xc0406781af1a1a) (w 0x22b4171886f029a 0x220c3438ce4819f 0x38e406785d30bee 0x21e2067c2e310de))) (q (q (w 0x220c592841f9c4a 0x181c2e985d5165a 0x33c14b829503ce 0x341c6488e390c2e) (w 0x21dc28d8852819f 0x193c7a285d28993 0x21bc1808d070cfa 0x220406784c905c6)) (q (w 0x3ffc44740cf8d02 0x19467ff88748993 0x21b2332c0db145d 0x14a2328c87d0ca2) (w 0x106a294c69b1fd6 0x14a4821441b9da2 0x3c440f181e105de 0x106c328452985c6))))))) (q (q (q (q (q (q (w 0x12e433b4651819e 0x34c52044b98d36 0x184c1ab873d031e 0x10241cb85d30bae) (w 0xb8c7f590370972 0x8240a14397852e 0x33c391867c8973 0x3c1cb83650b5e)) (q (w 0x13ea1cbc651206a 0x18d437386e5011e 0x323c33b8e3b0806 0x2d4c0078297096e) (w 0xe5c2858501164a 0x23e34080cf1a0e 0xd5c33a84eb0599 0x238a1cbd0370e7a))) (q (q (w 0x3ffc46d465181ca 0x20f4372ca65112e 0xe9c05d83250ca2 0x18d46858cd3046a) (w 0x341c2878501072e 0x278c0cf868106ca 0x184c06785af0806 0x175c0c2801d0ba6)) (q (w 0xb8c437808f0742 0x20e4180903a864b 0x61441e86e51102 0x146c171886f0bae) (w 0x184c685873d0976 0x17940d583a10ba6 0x33c0048403078a 0x23c0058325080a)))) (q (q (q (w 0xc0459b46e58d02 0x1b9447e8893109a 0xb8c43785d7030a 0x1b9604780cf0742) (w 0x2ed437280410175 0xc941e285e50356 0x278c2eb8185003a 0x16bc201819f0742)) (q (w 0x23c00480cf06ca 0x2422c8d06864b 0x1b9e22684988dcb 0x341c37386e50175) (w 0x194443246e58b5e 0x21dc1808df28ca3 0x285451083891102 0x33c171886f064a))) (q (q (w 0x15645244325811e 0x22b61278a649073 0x62c41c885f111a 0xfb444a86511102) (w 0x23c19285230a2e 0xb8c43780cf0d02 0x21e42858d50811f 0x15841ce8895003a)) (q (w 0x21e2067c2e3011e 0x3c5a882e30ac2 0x33e81a808f019e 0x20b420d84ef00d1) (w 0x1a20c5c1a70d02 0x37ac4c543258bba 0x1b94275883d0f7e 0x1adc13e83ed8cee))))) (q (q (q (q (w 0x7c01185d515de 0x2c9433e8365165a 0x2c2d786810a4e 0x23c0c582e3201a) (w 0x745da83ec8047 0x175c30886b71bae 0x40347ba80230ba6 0x342c0d5840308ae)) (q (w 0x19f429383250bca 0xd9468385af0d02 0x8e171818b011e 0x9f68288fff11a5) (w 0x2bbc30882031965 0x9f4011894f072e 0x23c2b080cf0316 0xb8c559402385c6))) (q (q (w 0x21c4011886511c6 0x1a0428790568047 0x8e438808f0046 0x33e0c584c911a5) (w 0x1af417789ff001d 0x18d40f08a3f0d6e 0x296c59284af1ab6 0xb8c4fb818b0a02)) (q (w 0x158406788ea8407 0x80a067c2e3011e 0xa9c4fb80cf1a02 0x21c40478d070046) (w 0x8e438808f045a 0x2cb414b84b70ced 0x1954340408f964a 0x8e0118872819f)))) (q (q (q (w 0x14a4007420398aa 0x2d7c2018d0d1442 0x19f4380870d0e2e 0x179445283c484fb) (w 0x9f40d586330466 0x9f6340850113ee 0x3944468a93108d 0x1a41e283e90176)) (q (w 0x229407784231b26 0x2c3c51f83950bca 0x6ac3198233046a 0x1c3434081e113de) (w 0xb8c437867d0e02 0x28a2034cd0704fa 0x35c05dc2cd06f2 0x3c14b867701a6))) (q (q (w 0x1a042d78527073a 0x341c08b867d0e1a 0x2c09c84b881a7 0x23c71d90090baa) (w 0x78c82180d31a32 0x34341ca8a150b0a 0x1c5c5af8403080e 0x16bc171827d00d2)) (q (w 0x1c0438682031a0e 0x1a601188710cfa 0x214a047ca110115 0x152405d40d38e72) (w 0x410c33b80d3140a 0x100c203839503c6 0x16bc1718ba30e2e 0x341c047827d0e02)))))) (q (q (q (q (q (w 0x35ba05dc67d0e1a 0x283c1ce8895074e 0x40d44358861001e 0x24fa06bc2e3143e) (w 0x81c0c784030012 0x8ce2e985d7142a 0x4940a38e951971 0x7845af85e5058e)) (q (w 0xb8c1d0801f072a 0x19f4380870d1a0e 0x2c3c31a4235811e 0x8d471d89c70806) (w 0xb8c06b85270466 0x9f438086810b5e 0x1c344408d07011e 0x35e05d82970cfa))) (q (q (w 0x179468584571ee9 0x2ec43b80d7064a 0x1c04047827d00d2 0x80c01186810cfa) (w 0x21ea011c8711a0e 0x21ea034c67d0e32 0x8c047c6810a0e 0x144c0b688528177)) (q (w 0x1a0443d82e310de 0x82a06bc8710046 0x2854309842b0242 0x24f437082e30ba6) (w 0x48633e85210e46 0x271c00782970599 0x7443ff884a8407 0xe542ea82010412)))) (q (q (q (w 0x80c1d08025003e 0x64409083892012 0x1b8445283c50bca 0x23cc3918feb127a) (w 0xa9c50f867d1122 0xb8c06b89390a42 0x8c05d868100d2 0x44c474402590e2)) (q (w 0x35e29082a710ee 0x23a428980e511bd 0x9406b856110c2 0xb8c43780bb0d02) (w 0x21ea012c8710046 0x2d0c43d40bb8a26 0x1fea011c023004a 0x33c0c5808b206a))) (q (q (w 0x8e4388023178e 0x1732012ccaf1b11 0xc0c3cb408b891e 0x35e0b181fe819f) (w 0x241a090c3591705 0x4a40978cf90206 0x7462a1813a8317 0x335a0ffc0ef1239)) (q (w 0x8bc01e83f70ca6 0x8c15985e5199a 0x36b400f86588407 0x82633e876317d6) (w 0x413a119c293055d 0x1fda11ac1271fc6 0x193c2ea427d8b12 0xb1e662886e855f))))) (q (q (q (q (w 0xe7c166cabd0561 0x60c171c5d50bae 0x1e5c19c8b7a864b 0x21f21bcc14d0fc6) (w 0x92c1b943959c72 0xe5e0a68303072a 0xde4184c3350611 0x8c1cb83a1829a)) (q (w 0x21cc4cf8881072a 0xe5e4418e271106 0x139a1f6ca171ab9 0x3aa20dc0fd075a) (w 0x154c2dc44b9800a 0x178c69683f68993 0x64452344eb87ea 0x144e585885289df))) (q (q (w 0x19f40598641139d 0x389c44186870d5a 0x220443c85130ab2 0x19f2059ce131522) (w 0x2cc6b588630e32 0x14a6730887c8167 0x17cc40787e91ad9 0x14a629488528a93)) (q (w 0x6cc33c85491575 0x220c34384a30046 0x7222a4c8f31c72 0x23a42a4886f143e) (w 0x12f4294886311e6 0x148455a45298a26 0x152643d85130d02 0x161634083ed0cf9)))) (q (q (q (w 0x1a8c28984bd0a92 0x23a2294c5290c6e 0x2204089904516ea 0x14a628984bd0a52) (w 0x144c2a4c559165d 0x220c71c83ec8b9b 0x1a8c25e8023056e 0x21bc43a867d0a26)) (q (w 0x14a434085230b9a 0x285a2eec0b310e6 0x220a2f9c6a30c6e 0x8c71c827709de) (w 0x2ae47a2890a84ef 0x1a8c25e85f31c76 0x23ac462886f0602 0x2514424827702b2))) (q (q (w 0x9de462855910de 0x19f435184bd07d9 0x177447682770392 0x2cc28984bd0cf2) (w 0x72634085230a52 0x291c13bc03317e1 0x3762277c33b1b3e 0x16120e4c5130392)) (q (w 0x35dc44183950c6e 0x21a401180b310b6 0x14a428984bd208a 0x21ba1cac1c910c2) (w 0x2cc42d83950b9a 0x12f40e4904510d2 0xaf2059c5290a26 0x72614182bf04ee)))))))) (q (q (q (q (q (q (q (w 0x169c52582eb1ac5 0xbae3978a4684ef 0x4192059c0d30165 0xb0a1cac33b0672) (w 0x34fa294c2bf09ee 0xa0c7ca45858c5e 0xf661d883d88b9b 0x13d22eec3010b99)) (q (w 0x2dd443d45f39132 0xc1472d463590a6 0x13d2327c2a50c83 0x2a7a2f9c5f3020a) (w 0x184e6fa80c10c26 0x2b3a328c18915b5 0x271418f8e911712 0x38b4439465382b6))) (q (q (w 0x1c0471288828cab 0x2b4c683867d0c2e 0x214c32a88730c6a 0x19662588eb08cab) (w 0xa9c1d28db31c75 0x18d468386a30cfa 0x18c451586da8d7b 0xcc619885d68db7)) (q (w 0x21ba372cb91174d 0x2cec1b942ab8556 0x5643094701966a 0x2cc43783010e02) (w 0x278c0cf865506ca 0x67e31a85af0806 0x1c8c25d86510db5 0x10140cf867d054e)))) (q (q (q (w 0x340048b910d7a 0x8c1598fdb19ee 0x19541b285af0166 0x18d468388530d46) (w 0x195471c8f2c833f 0x21e40cf80230c6a 0x22020cfc8530e72 0x2eb2153c19f133e)) (q (w 0x23aa201c23913b6 0x44c469822d2062 0x67c059888120a2 0x18d468386170caa) (w 0x34e0698513097a 0x10247e3828d0e45 0x341c33d820308a6 0xd9431a85af0166))) (q (q (w 0xa9c06985230caa 0x2cd41b840d390a6 0x1b9c02189db0806 0x174c3018d0b19a6) (w 0x146c4409051074a 0x29a45e880090d02 0x2cc2d782b31fb6 0xa9c441833b033e)) (q (w 0x101c42986550046 0x18d468380d3080a 0x24a2021c8530e72 0x14c453340b38b06) (w 0xc0c5f740d38b7a 0x67e0a6830906f2 0x13aa101c487199d 0x225a01dc03b008a))))) (q (q (q (q (w 0xa9e44788930742 0xde631289d10781 0x2312045c1610115 0x24821d0c8eb1ffe) (w 0x19dc21486a103ca 0x3c71d8293080a 0xf0601182b3106e 0x222c46b8a8f11a9)) (q (w 0x100e01180431182 0x3c44d787ad0db1 0x10a60a6833b1836 0x12ee30b88e30fde) (w 0x10a443b44eb9ffe 0x8a214c87310da 0x2d0c29345139ff2 0x184e3408043022e))) (q (q (w 0x18d646181131189 0x3c5c30b851310e5 0x220c44083ed0d0e 0x184c33e8e210e16) (w 0x45c01182b30a4e 0x144e340886f0086 0x23c289851d0d01 0x31bc0718a0c811f)) (q (w 0xcec6348ac317f2 0x147623484008a27 0x184e31785a9140d 0x23e34080bb011d) (w 0x60c74082e50559 0xc9205dccff1a72 0x1752172c86f18aa 0xf040c68331059a)))) (q (q (q (w 0xb3641b84e90786 0x149a047c069011d 0x45c01182b3059a 0x23c2d786810086) (w 0x19f43868e2718aa 0x6cc58882cd90de 0xb32192c3c70d02 0xf1c340888f0a02)) (q (w 0xfb43404325864a 0x21bc33e8a9118aa 0xb961928a9105ca 0xb947138c471105) (w 0xb960118043011e 0x47a192ce9b1099 0x10c01180f904f6 0xcc62c484c884f7))) (q (q (w 0x10c0478ac504f5 0x2ec391427b85ca 0xb9433e83970d96 0x45c26b85271a0a) (w 0xf1c04785af0086 0x2ee13d886f0d02 0x12c41488b1b0d3d 0x189c1bc8ad103ce)) (q (w 0x140467f8d0719ee 0x1a0443780230566 0x102c214427b811e 0x378401182e50812) (w 0x149c1488a9d0c2e 0x1a04021811704f6 0x33fc0f383c70b5e 0x23c683862710de)))))) (q (q (q (q (q (w 0x5344038a5684f7 0x2234449833b1376 0xde42758d0686f3 0x23c0118043029a) (w 0x341c30b901286f3 0xde443943c1811e 0xde6172886f1a0a 0x19143ca85f9195d)) (q (w 0x8fc1248b651902 0x17bc68383c10c2e 0x222446688c908de 0xf0604782e50046) (w 0x341c7ff85010975 0xb9401186810742 0x10c04783c1029a 0x14045d4888c8743))) (q (q (w 0xe8444788971126 0x9ec1bc83c1029a 0x10c05d808f0d02 0x399c24f840884f7) (w 0x225c37a8613065a 0x224c280888d1782 0x23c340886f111e 0x3ffc43e43798086)) (q (w 0x220c05d808f06f2 0x9fc172887304f6 0x2ee047827b1106 0x23c0c182af1a0d) (w 0x9ee05d886f0cfa 0x3c1c39183c31479 0x18c476b85e503aa 0x25a40d182290c66)))) (q (q (q (w 0xf1c04785af1a0e 0x2ec437867d05ca 0x1b841ae40bb84f6 0x8c159867d1a0e) (w 0x2ee05d82e5011e 0x47a13dc40b0811 0x1a1c7fc427f977a 0xb8c1f642af9106)) (q (w 0x21bc33e86810306 0x235c28b88e28307 0x236c6bb88d285c7 0x1a0401185170a02) (w 0x237a172c0bb011e 0x23444728d191aee 0x38e4116888305ca 0xb8c05d808f0046))) (q (q (w 0x19e405d8e13126e 0x142c47542e38d02 0x44c11682e591ae 0x8b617180bb0d02) (w 0x341c71c8617055d 0x23c11688810046 0x8b634080bb05ca 0x10c0118c85072d)) (q (w 0x8b6116808f05c6 0x142c4628c471f1d 0x384c11688c91182 0x23c34080430046) (w 0x17ec108422d8176 0x21ca157c2bf0a52 0xa9a171c8831c4e 0x5341848c0d07c2))))) (q (q (q (q (w 0x8b4351863705c6 0x8c02184d7011e 0x24dc0cf888c854f 0x2ec3408679054e) (w 0x8c021808f045a 0x222a153c8831c4e 0x12f428b8937033e 0x1a0433c8e27054e)) (q (w 0x10c047822d0176 0x23c62388830046 0x36c20cfc0230086 0x60c0cf42a78c32) (w 0x67e11686a30c6e 0xb8e28b850111a5 0x8b435186370305 0x1f5c23c8f248307))) (q (q (w 0x5341278c0d1c8a 0x8b444582cd1182 0x60c011804305c6 0x1a0405d819f011e) (w 0xd766378d1a85cb 0x67c172850b10f1 0x142c44742e58d02 0xf8c43a43799116)) (q (w 0xc1c19c8ec08743 0x3ca21e0c7af0f2a 0xb945fd83e19a12 0xe8466642e5811e) (w 0x17921f1c2b30052 0xb540f3822f0742 0x6241f18d030782 0x17dc2fd85d30baa)))) (q (q (q (w 0x341c011804310de 0x60c57d80bb06f2 0x1a04047822d033e 0x10ac09a800e8307) (w 0x79c014818d1b26 0x175c2e98a151c0a 0x38c1c486310e52 0x1a1c262888301ba)) (q (w 0xbdc0c186ad0cd2 0x2ec437804315f6 0x341c11686a30c6e 0x4d617283fb011e) (w 0xb8c468850b11bd 0x60c2ac81348307 0x2ec0478681033e 0x127c13b8408826b))) (q (q (w 0x3fac3188a1903ce 0xb3470a84031106 0x23c2d7886f1a0e 0x12f4440822d0c6e) (w 0x1a0428580bb026a 0x142c25e886f0412 0x27641bc41838d02 0x60c54888c5029a)) (q (w 0x2ec09a88810226 0x10c340808f045a 0x21c54b419f8046 0xcec7d88849033e) (w 0x8b446986f51106 0x21bc54888c50046 0x2ec09a88810226 0x21e33e808f0306))))))) (q (q (q (q (w 0x1a04043851710ed 0x38fa043c0bb10ea 0x23e0c88f6d041e 0xb0205dc29907d5) (w 0x24ba09ac2830c9e 0x2cac43b418397c6 0x21c0728042833f 0xe5a0cfc879033e)) (q (w 0x67c0218023188e 0x8b645387908413 0xa0c07c82c10326 0x9de1d68fd8845f) (w 0x21ec37f867f10ed 0x21cc6d080e51106 0x21c011820900d2 0x1722011c043033e))) (q (q (w 0x22c7ef4043891e 0xc146e386ae80d3 0xa0c540822e810f 0xa0c540822c8117) (w 0x8262ba8d8e833f 0x21ba117c33519b1 0x8e47654299863e 0xb561d18a1c859b)) (q (w 0xb8e230858d0b71 0x1bac33086851505 0xc7e251847a85cb 0x17121bccc3f1f11) (w 0xe5e4ae8511090e 0x3dcc2ca83410795 0x3ab45b28bc51902 0x2d3c10143a18d0e)))) (q (w 0x186c618864a8783 0x147c6438a4487c7 0x162c34385591412 0x31347bc43eb8b22) (w 0x100e3c7859887db 0x214c68b1ce9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1324106122894049299),(3,123703179010133),(10,97926828689898649003040838),(17,249),(18,314470925711986937148620578848),(19,882795696649994373),(29,8043753304171083915399),(32,13825794191),(33,77379554490089513793355921),(36,17114734727),(38,152460957053539787164830354272960368492548),(39,15053115182878160437324),(40,4169432575156477370375),(45,139102516093015),(48,4169432557562009690129),(52,77380661308244735986761873),(53,33852062992223840661471248),(61,7674750854956036792453),(67,563017027187785773),(69,37782141857665005685907481),(71,76775644243917303506591750),(72,77380661294731186580938902),(78,123708816695429),(81,3837138962656239214599),(89,9335034398726480347276),(90,864782941971464232),(91,66801010715975157009186952),(92,62871743399174749788635270),(93,113263389401235),(99,563011532180070472),(103,15089999637986056552494),(104,986407080080089235),(105,307038449625372706996845379616),(106,100067639189659),(107,1148549861475885239),(108,118209782169747),(121,109959283810345),(127,160531650773029),(128,84023517582450822507331602),(137,16979255381),(138,8892402629995918704821),(144,140200014921903),(154,309501634506904309066553769988),(158,76170444067904166254870668),(160,631421963628429085023327633540),(169,2576175541549215593437579004493896),(170,508963939007668229),(179,468400752277250055),(182,14227513369),(193,14646994047942407692292),(195,103366241132677),(197,972878135564640401),(206,990909029835964617),(207,37781071932996831668412441),(220,7010587004608040738951),(222,69827377356839),(228,3173222820734921252888),(232,8154307659574887465100),(238,76773504597268781186072601),(239,220455974060076),(249,38388006873149258003284014),(251,38388006895683750760710169),(253,508942495712141344),(255,10847365589124874829830),(257,8302016736648811298949),(260,123709555384467),(261,76171182140351089443504288),(264,68726725247027),(268,30239925592079),(270,132505044328614),(272,38387453335714109019439118),(274,468414498118631429),(275,1148550411231764656),(278,17531453764976303055118361),(279,1751935993403334700),(280,7047444454062500708488),(281,103366241058963),(282,7969714099905612628113),(283,1071961176731410567),(289,980482665629869768148489871384),(291,237713202851774116047855476780),(301,33852284393686771224117264),(306,139104395731121),(312,8892267487368991350926),(315,802216580738348209820047302660),(317,14631419981),(318,53332421566486),(319,14647043574892045975570),(326,16174915785),(332,12953559092),(333,436895898602676297),(335,140203907621083),(339,314474553079813667132507897902),(341,12617924660),(343,309519165370229344977742381060),(347,38388006895679902000422967),(354,119860794826897),(355,12953354292),(356,2361467000100808409132),(357,65289927318518905378889864),(358,6530656369331193782345),(362,118761685950597),(364,33539064520726),(366,224853684854790),(367,314463066144443769439700271108),(369,508960090381541455),(370,5192928280801425454344666702913628),(371,38083524775852071021019158),(373,891782549570248757),(375,137453249159315),(376,118211795779737),(377,1153061707239088283),(388,562985691509088288),(390,4575067281746565644332),(391,16979927092),(392,106115422822452),(394,77380587593334829736239280),(397,7859249837935705792647),(399,309521885453449596278091137096),(400,8855504620655411175605),(402,8855337954478413062225),(405,1153060604975915181),(407,9335137998563561709737),(408,563003285842878544),(418,1432213955031851062),(420,106115690905654),(421,7859249834636835233928),(422,1153027619761160337),(423,140200686117036),(427,140200551833772),(430,15089819488502061203481),(431,123160269340877),(432,7933036810931673440388),(433,1144019321397625006),(442,5172633476378964512527236532404272),(443,572025875844210733),(444,34155991687203214269472790),(445,31435650361178962618818585),(450,15089675365617135403014),(455,1002769818758124531896023425049),(458,33550569479150072576270380),(459,8302034753247149367456),(461,972895731106128007),(464,2576175538829796645146659625009207),(473,1013428127752904905),(475,7969930302377963323527),(480,8302007728899800744069),(484,112713432350856),(485,21104030014089462360109902238228889646),(487,9372026963314640625769),(492,6612323048313472869391211394301958),(496,68725584339013),(497,4685981958661032509487),(498,9408911450314413629510),(501,2576175538527343797788370534998086),(502,122106193817057960648998944),(512,224306412503116),(513,105785658358789363949223996),(525,423386198628032519),(526,1139516821348810801),(527,963840147635159137),(532,4612127419023585878035),(534,995408230208503962),(535,563001636575420442),(536,5192893611527747527722653551935512),(538,1787976884513071108),(543,1324092927747874822),(545,4501410923036805791794),(546,968389382095954073),(547,572019280922140745),(556,16040190086),(571,831929559901807477600748306448),(572,1819489987813892140),(575,515043812096705396166329892889),(577,68010194893611054184792209),(579,123709689569481),(587,222855504012178968679329153063),(590,160950945708053964401347338262),(598,14351972260597132320786),(604,727992162191468812487155187716),(612,563003286044237904),(617,1148555909662122156),(621,106115154411670),(631,38386567995586860485615640),(634,999917878961684612),(635,2029371555881054167044),(649,2576175530365655480172649411510297),(654,15052948532648913477649),(655,563017030140862524),(658,572025876515373109),(660,2287643987311497232388),(666,16980287540),(667,3542193743102302847003),(670,860288146155643045),(672,981903480318476494),(673,121508518387858),(674,76775054659769705311027350),(676,563003285440045109),(677,1144052857911525531),(688,139100301754455),(689,51682885181459),(690,77077323021672859131453593),(691,132507191689388),(693,8855337975369738035254),(695,139104060399804),(696,123709353992393),(697,9408852905719624179910),(699,563003834994483255),(701,140204712927454),(702,11342749748),(706,1153061707440578750),(715,3542202753600629358668),(717,866596112242166784197556568142),(719,68727664648261),(725,119685870012375052243550249),(736,140203907358903),(737,9408924968811891458255),(739,9445818456958974992544),(742,2398355985748178935849),(743,3186787),(750,4611978786491718869033),(755,581671),(761,999917878961709188),(766,980486898678163469707078221865),(768,4575283464424686731308),(774,9298239987019668201577),(777,1153061709319692495),(782,4169324488765286457369),(794,1139528367697559616),(799,116004785676310),(800,309503447969474753250602401796),(804,563000534983155748),(809,972895729965506713),(811,47834460635158),(812,14698610901),(813,140203907621070),(814,131954818097257),(818,18135842874295424141959174),(819,1013432526134952140),(833,9445881522749269876959),(840,378315564382208004),(841,132506252402889),(844,436900846203641888),(850,508960090381033489),(852,864774697043623989),(857,83018967064646),(860,141304224768181),(861,132505446981805),(866,314473343821889584590173306905),(878,4868332964281059952611038222991496),(882,118761216090247),(884,309514329667076999896604573728),(894,38386863152493740528181252),(900,47832446869511),(905,1013431976379195590),(906,136905372737752),(916,2804229396311381688324),(917,213856219611140),(918,216055242866692),(920,218254266122244),(921,1008905282778824789),(922,213858904293420),(923,222652312633348),(925,224851335888900),(926,1148533365982740652),(928,131949516365897),(929,391858251249393671),(930,1010193228048634083570570797104),(931,3285261),(932,1153061709118578878),(933,116556353568855),(935,16174932166),(936,3252501),(937,1842020082055045173),(938,3318037),(939,3350805),(940,9445881516150320717996),(941,3837314620635906121735),(942,906210194089666828643250847785),(943,3350807),(946,1080973869852581973),(947,10201243701),(951,311980235037594164794558038020),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,14905541204447678767136),(959,3350821),(960,1148557008099082294),(962,3252519),(963,7969930299079226704006),(964,309518863286488021993932832784),(965,3173222829532087787526),(966,216057927548972),(967,68725852823612),(968,217707194990636),(969,213861052039244),(970,222105241501740),(971,224854020571180),(973,4464440855001540362265),(975,3285297),(977,216060075294796),(978,15089819488501457166344),(980,140204713058487),(984,140203907358889),(985,3187007),(990,3350847),(991,104465886970006),(993,3219781),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,217709342736460),(1006,14757823148216879308818),(1007,3252323),(1008,3342435),(1009,15053106176229332672544),(1010,17114734758),(1011,3318097),(1012,3219555),(1013,3309667),(1014,572004985794387993),(1015,436895898267099168),(1017,3318109),(1020,16174669990),(1022,3318111),(1024,17531453724441157293981700),(1025,29319845718424221232062489),(1026,3187055),(1028,15089819498398605377561),(1029,3285359),(1030,9150598488138068787264),(1032,7969952814326302613564),(1035,1085491218744549511),(1039,69825095983126),(1042,378315564046663684),(1043,1085491218744549509),(1047,4685909891720541552693),(1048,9224371956932157210771),(1049,12148088979),(1050,9408965508355497320620),(1055,10805780496),(1058,139646366089276),(1066,1139543211708678344),(1067,3837170492802037260324),(1090,27203708975713413387976720),(1091,1639371844329447468),(1100,968358042658816132),(1101,69827377619015),(1102,69827377635407),(1103,436900846270685201),(1104,4686036006252661162044),(1105,391853303446970375),(1107,119988027666791615414214681),(1108,292768064666279959),(1109,1135006072345428053),(1110,37783101264002721608179737),(1117,391835709717291015),(1132,14430150752),(1146,25389656068923175989297158),(1149,309514329740787404001386004512),(1153,9445881522748665733303),(1156,104465887043734),(1158,69827377741886),(1159,140204578824364),(1160,95118830076058),(1161,563009333223923780),(1162,158880638222340),(1163,110511187443849),(1164,12953468980),(1165,9445881502405955821775),(1167,16174653604),(1169,1153061708313116883),(1170,1153060609606951132),(1171,68725181653069),(1172,990911775527551116),(1173,67624126308374),(1174,51682885394454),(1175,34088551882774),(1176,1153061709319864540),(1177,1013428127551529110),(1178,16174932169),(1181,17114194086),(1184,140204713058492),(1185,106113677860960),(1187,138544975421525),(1188,77077323035185857238147225),(1189,16980025508),(1190,391843407506776071),(1192,8006751703236677795904),(1193,16980295765),(1194,572017632124526614),(1195,572008835561349142),(1196,34156139369251540314693640),(1197,2292169805758535074499574320668720),(1198,123709756711113),(1199,1153061709319610556),(1200,4503227309700006360497964179464200),(1201,1764713253186938012756388855562244),(1202,10805780544),(1203,139096341798996),(1205,3172948079714691497988),(1206,106115355779241),(1207,968384431072002180),(1208,123705863905296),(1209,4685981960860726730799),(1210,16979533911),(1211,1153060609002799292),(1212,3320765255823988736044),(1213,77077913330979720920457388),(1214,12617949331),(1215,77077138554231571474866308),(1216,8043753308569332121736),(1217,123709823836373),(1218,508960090515578897),(1219,14905478154053365456928),(1222,139102718173394),(1223,14832804046),(1224,972890232944377992),(1225,15089679859869974413318),(1226,105015844151461),(1227,4649079440771954163756),(1228,118761551667401),(1229,100617327526020),(1230,16980385985),(1232,9297843613625530097688),(1233,819738700769837109),(1234,1085473624411111560),(1235,309510702373046268248740380676),(1236,10805780576),(1237,1153060607593250925),(1238,1013427024415604872),(1239,69825498669118),(1240,51682885427219),(1241,572025878663061551),(1242,1148557009375174839),(1243,16980353230),(1244,5172633483635729551042338633334918),(1245,572019281593229374),(1246,999917328266371222),(1247,68725651234869),(1248,17114521807),(1249,118207768879236),(1250,118760209064072),(1251,100615582834820),(1252,1153060605781213337),(1253,7268562140733347536921),(1254,1747420847360221188),(1255,572010485164728400),(1256,119861063303365),(1257,882762704321036296),(1258,118761551708361),(1259,140754468700334),(1262,1343597),(1263,69827377725500),(1264,138554572939460),(1266,1085498365838753873),(1267,571992890495336480),(1268,8117549295912521187534),(1269,571992890495352870),(1270,4686035998007666155573),(1271,12282372271),(1272,14295834788),(1273,117112150016204),(1276,563017027993190445),(1277,2576135916889267167259876921819180),(1278,4132570621552836050990),(1279,120960776315013),(1280,4685909891719199383577),(1281,572008834085085222),(1284,4686036001855420047430),(1285,2292135137996457148764911801876486),(1287,572010484829167686),(1289,3320792278522472734724),(1290,138554572898500),(1292,139100905971886),(1293,117112082825309),(1294,118761685950660),(1297,32989040255012),(1298,38387527266823185864245252),(1299,572010484829143110),(1302,16980222116),(1303,18135842874295424141901830),(1304,1153054011731583152),(1305,34088551882790),(1306,16980091054),(1307,1139532766281162899),(1308,77380661434346622783234212),(1309,3320765255824928448516),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1317,139102919516338),(1318,139104127500494),(1319,1153054008711504032),(1320,120960574890067),(1321,17593863946245),(1322,562985690569449504),(1323,508960090381426720),(1324,1153054011731607725),(1326,4612122903329531928601),(1327,14610384306913283522592),(1328,140204578291884),(1329,562985691106377760),(1331,4575211414528975290444),(1333,4169401049959085973512),(1334,4169401049959085973529),(1335,100061396803607),(1336,4685909891719534927897),(1337,30240126844950),(1338,563017031214440493),(1339,508960090515644448),(1340,4169292949822187552793),(1341,4686036006802416959543),(1342,83015275585544),(1343,626472622134718654160500687036),(1344,562979093835259945),(1346,13154230309),(1347,9445602263833211363488),(1349,90168342839381),(1350,138001393885276),(1354,391858252256043033),(1356,572010484828979255),(1357,1499188),(1358,120410953179314),(1360,572025878461538351),(1361,572010484829003831),(1362,117106310848599),(1363,4132561606655657492524),(1364,4132561614353581309996),(1365,14647106647829904506884),(1366,85222285688964),(1367,3837251556495415623705),(1368,3468379745206075965444),(1371,132505782567108),(1374,1135039063399170237),(1375,4169432588350818664516),(1376,137997098778716),(1377,571992889958408224),(1378,105559626096665),(1379,12483657775),(1380,141304224686144),(1381,15053106167432971141196),(1382,14351814601070975533060),(1383,972865490711101572),(1384,12685058222),(1386,68725651431484),(1387,563000536661000252),(1388,292764215503224854),(1390,954875284611965093),(1391,69827377741871),(1392,572010484829126688),(1393,117112149426308),(1394,12148162733),(1395,900799097895395409),(1396,990895282383364229),(1397,58337164770965571198763100),(1398,1148550410090848432),(1400,1153061709319749852),(1401,108308070047826),(1402,1139528367697477686),(1403,122606351818844),(1404,117110136258694),(1406,328793011515498503),(1407,4132570614954423861292),(1408,7896071221203576725568),(1409,508963937396793361),(1410,15089860038491833032708),(1411,508960090515800137),(1412,117651435364375),(1414,38387896282773301974540332),(1417,999917878962200726),(1418,118761551708253),(1419,139103053717710),(1420,1139529467276443854),(1422,4464440867097980248089),(1423,563017031214342189),(1424,7121222419309793493125),(1425,14295531653),(1426,14429905031),(1427,391851654649405462),(1428,4649007398023202455628),(1432,123709756711065),(1433,91267988725847),(1434,79171347292193),(1435,436884902009708561),(1436,9445881489759289999505),(1438,12148162693),(1439,136904298913985),(1440,14647138180724011745284),(1442,106115691372716),(1443,140203773083820),(1444,1148541614467260563),(1445,1013428677844287695),(1446,12148129956),(1447,123709756727497),(1449,118209782145156),(1450,4612122914325856264217),(1451,224308560019506),(1452,12953559214),(1453,508950743257260049),(1454,9408852905719489896601),(1456,1148550409083945012),(1457,3837359664329499680776),(1458,69827377872990),(1459,77380661380305078804144288),(1460,77380144799408473029337248),(1461,9445746396066469306528),(1462,972888031169290373),(1463,572004985593061401),(1464,50174590946586115720118320),(1465,118761551593565),(1467,4169432575156343218193),(1468,508942496181780497),(1470,7859218306689590952073),(1471,1139543209829392544),(1472,4612240023311276949550),(1473,104465887019183),(1474,1148524020133937318),(1475,1148541614467752086),(1476,103366240837765),(1477,562985691710398512),(1478,11006746693),(1479,1153060609606951100),(1480,1122439),(1481,1153060605781254304),(1482,544758604907153001020634963993),(1483,25389471587965043948535812),(1484,9408852906269715513494),(1485,292766963879583761),(1486,9445818439364641030196),(1487,117112082866329),(1488,631424986090592612630371033238),(1490,563009333223759925),(1493,1148555358832672879),(1494,1080943079768596521),(1495,140203907358897),(1496,137999850397758),(1497,562985691106394148),(1499,1153054009516957872),(1500,905329640121639065),(1501,139104395894985),(1502,1787969185918369801),(1503,999917329072046233),(1505,140202699579596),(1506,69827377872958),(1507,15973408937),(1508,1819489987679658030),(1509,1080973869852729385),(1510,963869838073323654),(1511,8191327264458147291289),(1513,131400163344446),(1514,563003285574426692),(1515,56826191981866681509355545),(1516,4169401060404647960601),(1517,3136320334185749331972),(1518,4169432588350818648072),(1519,468425493705203782),(1520,106115355779217),(1521,1787959290313760772),(1522,4648867771589668995111),(1523,1837530776884428881),(1524,4021822604766240997454),(1526,257510570782376071020819980296),(1527,508942496047636512),(1529,279253416822448153),(1530,4575283472122610548780),(1531,215426956676192526798804000792),(1532,34088551653395),(1533,53332421550148),(1534,572010485097603104),(1535,3837341644433029365768),(1536,1148540514956067020),(1537,391851654649405465),(1538,1139543210366345404),(1539,8302034751047589240992),(1540,4575080794195117850668),(1541,378330957209452548),(1543,9408812373322977894601),(1544,69822679752751),(1545,140204712779969),(1546,140204712902849),(1547,1076490610653593680),(1548,508960090381459488),(1549,328785314934104086),(1550,12953329680),(1551,4132561602807366795308),(1552,2361457992901419450412),(1553,37782916774043436552929324),(1554,4648867771589467684908),(1555,4648867771589669011500),(1556,120960709206217),(1557,68725651243067),(1558,16980025491),(1559,69827176046639),(1560,69825296998447),(1561,1148557009039663292),(1562,2292184663456304618860934349520912),(1563,122060220833993),(1564,1148557009375387855),(1565,1139542110049312935),(1566,9408924967160811806772),(1568,123315045791160495952724012),(1569,68725651152941),(1570,68725651284027),(1572,14430052518),(1573,571987392802971689),(1575,140204712763580),(1576,4464472393944773500953),(1577,218258762801158),(1579,69825297129531),(1580,1157494381789184064),(1581,1153061708514443454),(1582,15973671113),(1583,140203907539145),(1584,120960709206212),(1585,103908211408928),(1586,1013428127551381657),(1587,572024229395554336),(1588,572025876515348512),(1589,68010194893609953733582981),(1590,378330957544996868),(1591,247720521641435143),(1592,57177356419077),(1593,631425591586668714559125586110),(1594,118211795820694),(1595,122604070346814),(1596,116011228913830),(1598,572024229395554366),(1599,69826370846779),(1600,69826370822199),(1601,27203967239142594794635270),(1602,4685909891720541560857),(1604,77682892880257378365997248),(1605,1819489987478298665),(1606,571992890025566240),(1608,16174735535),(1609,4648863265240792809516),(1610,999917329072046230),(1611,314465183056012789434441646124),(1612,9408979020803647135957),(1613,1139540462862303419),(1614,1148550411030372524),(1615,563012081533165641),(1616,67623992074276),(1617,140203907457217),(1618,3837251565841264443409),(1619,132507191951564),(1620,132505782591689),(1621,1153060609002537147),(1622,123709353918617),(1623,1824027674583752780),(1624,1783495277937418316),(1626,906210194089666828643116384302),(1627,77078245336349749439611014),(1628,563003286044188704),(1629,563003284902903825),(1630,132504104681649),(1631,16845807780),(1632,130300651741276),(1633,9297978721614351212598),(1635,981902929958609095),(1636,508942496047505425),(1637,563017030140936269),(1640,8191327264457543311495),(1641,1144046262788145329),(1642,990904630581133457),(1645,3837359659931050475552),(1646,9799016580),(1647,33853944681730844303654916),(1648,4612194969170645196841),(1649,1148538315999994054),(1650,563017030878896181),(1651,2576175538829759720132764454305838),(1652,3837283095438514397189),(1653,1148557007965921332),(1654,8302034751048126169233),(1655,15101255893),(1656,1148557009173881022),(1657,14942295096402295554124),(1658,76171182140351087295570042),(1660,118757994471559),(1661,38387933077173461364097068),(1662,58337681405931213307429009),(1663,16174719149),(1665,222656809082886),(1668,892997),(1671,9445602263833949544608),(1672,563003286044188752),(1673,572019281391935567),(1674,1842020078028251140),(1675,232759931426677612220204130308),(1677,224855832338438),(1678,123709823819977),(1679,8117549285463603429509),(1680,563003285842878496),(1681,563000535318634528),(1682,572025878663061566),(1683,9445602263833613959323),(1684,109960827248721),(1685,108314513285254),(1687,77380661380305079072579744),(1688,990910679573143685),(1689,17114734631),(1690,1148550408345862312),(1691,17114456265),(1693,1153061709118578910),(1694,1085491219885859020),(1696,9445881516150522241214),(1697,107764220493956),(1698,3579060193706555678737),(1699,1153060609002799297),(1700,137453047832757),(1701,968384432145899670),(1702,1153060609606721729),(1703,140204712886465),(1704,972895730502500488),(1705,4169401060405856100425),(1706,67625804152854),(1707,1787953244006555652),(1708,572024230469156911),(1709,118761685926095),(1711,972895731106570390),(1712,21103786568223535939442643953273323524),(1714,1148536666665402575),(1715,436884902143926289),(1716,572025878461554743),(1718,549493036112338997),(1720,123709555384525),(1721,136905372737751),(1722,16980517028),(1723,4686035998007800373303),(1724,139102651064473),(1725,8892303534860459868296),(1726,7969961826475842797703),(1727,4686036006805034360880),(1728,1153061707239350462),(1729,77380661380312225092722871),(1730,15101239497),(1731,216057591832582),(1732,14905541230836763238432),(1733,9372080965826292457557),(1734,968373436022988947),(1735,120960776315027),(1736,77380144857966262831538351),(1737,138554573168781),(1738,117111478493331),(1739,571992890830938160),(1740,9408852908469007302810),(1741,65289669010057028514816133),(1742,571992890495352854),(1743,571992890495377430),(1744,4685864843627626668057),(1745,9371513496330056687701),(1746,4169459613796873543697),(1747,4169459613797343305769),(1748,118210990121107),(1749,14905478154053499658272),(1751,14905541203348301398060),(1752,37783101318059662709833774),(1754,9445881516149314232496),(1755,15839437001),(1756,572010484829118496),(1757,990898033041555609),(1758,14942268071505056833607),(1759,1148538315999994006),(1760,571990141984759834),(1761,28412966872745219692101636),(1762,5132068666238604818779713179197473),(1764,436884902009765913),(1765,140204713058524),(1766,1148524020133838998),(1767,563003284903239712),(1768,314474552489423269086462836808),(1769,8302025743848535490655),(1770,14905541237437054328885),(1772,14362312789),(1773,423386197419933718),(1774,139100905013300),(1775,31434469625427112065499144),(1776,16174997711),(1777,38386715538020300621275180),(1779,16174915780),(1780,117111478624389),(1781,83569393803297),(1782,139104395952321),(1783,1139540462862188716),(1784,224855832567814),(1785,563003285440069692),(1787,423386197889835033),(1788,2535578531971291479010751478612009),(1789,9335133486711153532953),(1790,572024227046481959),(1791,563017029805056045),(1792,132506252222647),(1793,140204578554060),(1795,13503588686185794093134),(1796,563000534513369133),(1797,391858251249369095),(1798,13503588680687027904590),(1799,8892402629995449065648),(1800,633893310382759229058416877628),(1803,14430150857),(1804,140204713058494),(1805,76473781971626089083576337),(1806,436896997912944662),(1807,9445746381771072995481),(1808,17114800353),(1809,572024227247915055),(1810,572025879535558743),(1812,279805883901465139706052263940),(1813,508966138500735024),(1815,761196308224721031),(1816,4612194960923569856553),(1817,314474552489441285133971152949),(1818,120960574963913),(1819,423386197419933721),(1821,9298239993622107324548),(1822,1148550410493608136),(1823,139654084280486),(1824,8322211925),(1825,328784215422476295),(1826,508960089911697440),(1827,4503227309700006360497964783501337),(1828,727940177163600655280634904581),(1829,4361238031037185552546585131614233),(1830,77380144799408472895103136),(1831,1824000734870953990),(1832,59927746158624),(1833,846764701010518156),(1834,747667363440812054),(1835,118761551593619),(1836,1139543211977056432),(1838,1837521980522930254),(1839,139104395993269),(1841,4132561604457372418052),(1842,436900846203306001),(1844,936859236566179975),(1845,309518863323345474196097916981),(1846,968384433085481113),(1847,47833453633555),(1848,33539064520742),(1849,544757996422807953489852440646),(1850,549493036447866899),(1851,562985691240636452),(1852,1459212464192790532),(1853,314474552120425323471982411820),(1854,4649011904371877331020),(1855,1148538315932745878),(1857,972895730972303493),(1858,47832447107091),(1859,563017029335531597),(1860,1013430327178879126),(1861,1144030862040801305),(1862,123709286195287),(1863,9408915955563980447878),(1864,972895727750684819),(1865,1013427027099984008),(1866,139652338819167),(1867,819724955532304406),(1868,9371959417022582866041),(1870,391843407640846340),(1871,9408852905719624155286),(1872,9445818456959444689056),(1873,53332421533776),(1874,508963937866604583),(1875,307043285955930541509908742220),(1876,563017029805154349),(1877,999917878961578119),(1879,123709421158521),(1881,38386900045993434027507756),(1882,123709555384473),(1883,123709689569425),(1884,53332622811168),(1885,123708011634800),(1886,1148550411231822000),(1887,1697280620208058318852),(1889,563003285440143392),(1890,1144037465621504206),(1891,963887429252202568),(1892,1933349),(1893,4169459613798484222000),(1894,14905261978522136944672),(1895,3837359664329499680836),(1897,9445818439365111021713),(1898,140204712665279),(1900,8302007728900136337558),(1901,77379554481079565961142425),(1902,8191327264454791602311),(1903,968389931113570457),(1904,999917329071923353),(1905,3542193746401240399948),(1906,314474553042920158092220284972),(1907,846778995265650828),(1908,314454301432251563378183651334),(1909,4686022496006420889679),(1910,572004986935435337),(1911,7121280977101072253068),(1912,14429765767),(1913,7933005263191407771793),(1914,234200376306352132),(1915,1783478785128718412),(1916,1648379043718479921),(1917,27203708975713965157310508),(1918,14462495079258269073414),(1919,15972491303),(1920,391847256133115929),(1921,15973531687),(1922,9371909829592087273534),(1923,963883583378350217),(1924,1949831),(1925,117112082866269),(1926,968374537145335961),(1927,9445602264932790157472),(1929,2878016373705731522564),(1930,3210048751038498021398),(1932,218261246066738),(1933,4685756755037546512428),(1934,4169450593403479105577),(1935,3837359656632179826705),(1936,1842007985816510510),(1937,38386973868998523199995908),(1938,436884902143983641),(1939,179771359150084),(1940,68726725238869),(1941,3837251556495415607321),(1943,210474894029341685010047090692),(1944,69827377856572),(1945,4685981954812607651913),(1946,4169450606597887303728),(1947,17531453733450004876681220),(1948,68723436593188),(1949,1787976336301154310),(1950,34088820334630),(1951,314465485176787228646323568644),(1952,68725584339012),(1953,3837359658831538552840),(1955,4685981958660092977200),(1956,3837283095438514528281),(1957,3837206520499544596488),(1958,1148555360108003521),(1959,508942496182009897),(1960,68726725271643),(1963,68726724976693),(1965,314470926228392185669124931588),(1966,508942496182009901),(1967,563012080190865453),(1968,4169459613797343174701),(1969,508967238012370989),(1972,20937105661722705870220209271324483606),(1973,391843405828792327),(1974,2140029502325107515398),(1975,4575283472122610491436),(1977,4612235519711716900941),(1979,887266307572621385),(1980,1819524072808636460),(1981,563017029469773901),(1982,1148557008100139191),(1985,9372026984761090752713),(1987,8154032899861215109193),(1989,4685968426419525967894),(1992,2140029502325107499012),(1993,160532187676709),(1995,4169432579004164341805),(1996,118760209064086),(1997,999917328065257622),(1998,38387896246746154290192452),(1999,3837242549296160636935),(2000,98531291572679967443910697),(2001,508963938873499696),(2002,319784162456428548),(2003,98531291608713162979352644),(2004,468412297619251205),(2005,4169459613798484017169),(2006,572010485164662857),(2007,1148522370866446502),(2009,27808430148951558582378502),(2011,441403896880578610),(2013,572025877991931983),(2014,118209782268051),(2015,120960574890131),(2016,3837206520499544596516),(2017,72845455346594921403482248),(2019,16980222153),(2020,508963937866588197),(2021,1013431426824708302),(2024,15101305038),(2025,139101174472756),(2026,88255421988844984502124548),(2027,1076464776828543126),(2028,97926828689894800309157892),(2030,9408852893623519715481),(2036,120960709206149),(2039,13490364549),(2040,12953329760),(2041,990910129816879238),(2042,1148550411030372542),(2044,572024230267854903),(2046,87045352525140980528250889),(2048,4685909879623900274705),(2049,222854899623056136559195734025),(2051,2140065532221906542598),(2052,116561655931021),(2053,68726725025851),(2055,7383104139014942495836986222895145),(2057,4169459609948582707241),(2058,2292127711867563191954186176897030),(2059,15053115172981817532478),(2061,1148524020133937302),(2062,869299194305052825),(2063,4612194960922965811241),(2064,747667363440812094),(2065,57177826205701),(2066,4021858607171692167176),(2068,4169450606598088564777),(2069,140204712665277),(2070,17114734790),(2071,69825297080375),(2073,423386197420032007),(2074,13490380935),(2075,17114259631),(2076,3652860698394811244615),(2078,968374536339767428),(2080,117655865196629),(2083,139103322218702),(2084,122608030015634),(2085,15101304956),(2086,3837251556495415623687),(2091,16980295892),(2092,119860794851527),(2093,77077249140102827827576982),(2095,7674777890300112208007),(2096,4169459613796068098093),(2097,9408708775686329204896),(2098,4649079449018291306540),(2099,7969817686545534091396),(2100,4464621033075992297545),(2103,129757003555022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2603198 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb223dc33b1f15 0x1a62247c62b1b22 0xe7c26a449f8b1a 0xa4c43744bb8afe) (w 0x13a62a985ba8527 0x1002275c66d010d 0x39bc79f45019ee6 0x192a285ca0909ce)) (q (w 0x1992293c61b185e 0x1a1c58f82fd050a 0x1e4406d87308b33 0x142c1e885270b32) (w 0x111c02a8687163e 0x7ac650450b8bd6 0xbfc728837319ca 0x193e2378ce08bdf))) (q (q (w 0xf7a328c9790796 0x139232ac59f08ce 0x1cc480a8443019a 0x17f47b983d107a6) (w 0x1a1c2f8861b0a4e 0x19ee02f8057088e 0x30843cb87e11ce9 0x1cc42338f1d2052)) (q (w 0x36c479885fd0ca2 0x111c34385f10cf6 0x3c622fec05f00ae 0x1e543c88737019a) (w 0x2b7c27183d119c2 0x17f4254859309c2 0x33602f80570d0e 0x17f65ae87071235)))) (q (q (q (w 0x21ba194c32910dd 0xaa4437417b82f6 0xab6156886e8553 0x21ba18ec31d10dd) (w 0x60443742b18562 0xa3e147886e8303 0x21ba148c29110dd 0xc644374317862e)) (q (w 0x6260c4886e8633 0x63a0c6c18d10dd 0xcb4437418f853a 0x1946568886e865b) (w 0x21ba06ac29d01a9 0xcac437467b9712 0x19f650c886e8657 0x21ba33fcb9310dd))) (q (q (w 0x2f34437469997ae 0x1a86419886e8d3f 0x21ba35ec90910dd 0x34ac43746db9876) (w 0x1b9e693886e8dc3 0x21ba37acd8d10dd 0x36ec43746ff967a 0x1c2e14e8d428e03)) (q (w 0x21ba386ce5f10dd 0xa7439947179fba 0x1c8e4bd886e8e33 0x21ba397cb4d10dd) (w 0x252c43747339472 0x1d8e4be886e8e73 0x21ba3d6cc2d10dd 0xa742b047f79fde))))) (q (q (q (q (w 0x4f614e813c8ac3 0x21ba3fdcd4910dd 0x1ae443743218642 0x1ffe14e88aa8d73) (w 0x21ba403caf910dd 0xa74105480f95ca 0x45608a886e8417 0x2df2416ccbf10dd)) (q (w 0x8cc437429d853a 0x61e0c3886e8467 0x21ba419cbb910dd 0x194c437483799fe) (w 0x20e659c886e8ca7 0x1b5448684410b2d 0xc444b646d58d0e 0x227444d83dc8623))) (q (q (w 0x211e2f58b02907b 0x21260e28eff07b9 0x21365228dff1551 0x1bc2437c33f1dd1) (w 0x19da444c6f31912 0xaa2445c69d0522 0x121a18bc291062e 0x172e2d185cb169e)) (q (w 0x223627e84af13d1 0xfbc1fc803f100d 0x145475a43ef9cae 0x33e17d80ce911f) (w 0xd861dc8d9b06c1 0x2246400904d0e6d 0x224e25784ff181d 0x225628284af13a9)))) (q (q (q (w 0x1b4444bc9571bb5 0xe82452c0f916de 0x378c5e243a19c4a 0x23960b28b609157) (w 0x23b634d85a70dd5 0xc140e081ef1e61 0x19cc154490782e2 0x24267e98711171e)) (q (w 0x21ec485c99d10e5 0x317248dc33d1102 0x78c777491d9f06 0x24de0b890249243) (w 0x168c5ae84211291 0x24f601080a09273 0x339449fc4190bfd 0x25e24a2c3010d62))) (q (q (w 0x337c794494998ce 0x5941be494b87fa 0x32a41fc494f84c6 0x255e2938ce687f3) (w 0x27324b4c2810559 0x724511897b845e 0x126405c497d81ce 0x2544948407080a)) (q (w 0x12660ac800b0012 0x28ca494c32d0555 0x3e4210fc21b043e 0x26263588e090d16) (w 0x17b411f821f0c95 0x76c49f8f569317 0x365448b834a927f 0xe644c0434b8732)))))) (q (q (q (q (q (w 0x365448b84b10a32 0xa721a5cb9f0696 0x102214ec3990102 0x3c14680771af6) (w 0x27fc6c784b10e16 0xc6a266c399099a 0x1024385800f08fa 0xeda18dc3990966)) (q (w 0x27521dbc40908fa 0x13342bf856d0636 0x12cc14e83f88967 0xa761cc84cd0ada) (w 0x19641db87f7001d 0xe6414e8e571332 0x29bc58488b4853b 0x214c0a5883a876f))) (q (q (w 0x38d2259c34b0b7e 0x1254259854f0962 0x11f4244840908b6 0x122678585be88fb) (w 0x12561808f0b0c91 0x21ea259ca451105 0x11f614e851108fa 0x133614e851110f5)) (q (w 0x1de007807720bd 0x146613a8705176d 0x15fe34d828d0811 0x79c00781ad0ff1) (w 0x255444d89fc835b 0xd042ad855314e2 0x3e42c78d25148a 0x180c2fb86371102)))) (q (q (q (w 0x154c5288dd08e17 0x21a4522854f0ab6 0x17dc26683c70e16 0x672385c34b0c06) (w 0xd0431b89fd0866 0x27ca0cecb65121a 0x133424487f7926a 0x6742d885b30c0a)) (q (w 0x29142a7855b0aa6 0xa7427f870b11de 0x180c30285f7099a 0x12262c786fc833b) (w 0x6742e9470b81c2 0x16cc23f419d8732 0xb043368211152a 0x19da23fc0f91c6e))) (q (q (w 0x2ecc342853f0e46 0x844356885b0812 0x8ac2a78aed08fe 0x27cc71a81910446) (w 0x17dc69b8d350fca 0x1aec440816f1106 0xe644f8828d0ba6 0xacc0ce84cd08fa)) (q (w 0x13fc43c805b0696 0x39dc2be4223853a 0x13fc43c447f82de 0x12c418d453f853a) (w 0x220c6998a728637 0x88c4f8857d033a 0x10c249ac53f01f2 0x9d43828e350ada))))) (q (q (q (q (w 0x24d4434847f10b6 0x37a4441857d0636 0x14fc02d89f1051a 0x88e1a5819d0446) (w 0x17dc32f8617083d 0x220c4408275148a 0x133423e829d09fe 0x107e2b684088637)) (q (w 0xc6c38285191b6a 0xcba18dc2750a9e 0xc6e23e831b0c06 0xcbe45e8495115d) (w 0x10c634286ad1101 0x1dc20f447f8a9e 0x5bc197847f05de 0x18140c28223098e))) (q (q (w 0x160418d8db70bee 0x27c41cc829d08fa 0x741da83f280ef 0x1dc23e8399031e) (w 0x1de35d898f13e2 0x1fea177c05b10f1 0xa74263854f0862 0x174c2fb8bbb00ee)) (q (w 0x1de11188710732 0x1dc71a828d0fed 0x1de14e851710fe 0xb72111cb530d79) (w 0xc6e3f1829d9176 0x3502197c3ed06dd 0x3e41a143b58e06 0x13c25487bd09c6)))) (q (q (q (w 0xbc39d404f93fa 0xfce238889e87db 0x154c0f78c691291 0x53471183730ab6) (w 0x1a1c18089df19ca 0x107e2c584e883df 0x1cd46578aa1135d 0x3eb440a881b1552)) (q (w 0x10c60fc86ab0bfe 0x92c15281f50c8d 0x7e41b6447d85fe 0x10c2125c24b0c8e) (w 0x15645228ccb05ae 0x10c6343890d0a3e 0x344223fcde10cb5 0x7ac511449588de))) (q (q (w 0x145e21b8c40899b 0x49228cc46f20d1 0x72229fc06f0212 0x11941ea45ff81ca) (w 0xd453946ab8716 0x10dc7b08fa28d77 0x12dc08684fa8d7b 0xb0c0cc8c20821b)) (q (w 0x24ba0ccc0f505b2 0x25f23deca330066 0x1fde18082831c12 0x3c9a3fdc66b1c11) (w 0x3e9c253802f01ce 0xe2c14d86ab17ba 0x38c51d402f88de 0x3902206c4c5081a))))))) (q (q (q (q (q (q (w 0x17c4826431f863e 0x21e44a98966894f 0x227e011887e8d57 0x24d61498fd30555) (w 0x1e524a4c1810561 0x19c44c648919122 0xce419a889092a7 0xd046fe8a3292ab)) (q (w 0xade15b8e4092cf 0x1dee07087370ef5 0x1ac24becbc710d9 0x130c6224981962a) (w 0xf5400983ec933f 0xcec29243ed87be 0x13c627882d2939b 0x19ac4f580331de9))) (q (q (w 0x2b324eac47b1ff2 0xddc6d740f181e2 0x330c45949d98682 0x239c08988f093b7) (w 0x178474785e493c7 0x239c2a488ce93d3 0x27d61ce8d5093e7 0x22dc45980071169)) (q (w 0x15ce1dc857293ef 0x19824ffc57d10d9 0x30bc6464a0597a6 0x1f5c200832f019e) (w 0x1a1c0a78cbb083e 0xbc414c86e0865f 0x140c0848f98883f 0x75c43646e1883e)))) (q (q (q (w 0x281e0c682b083af 0x4bc506c2990cf5 0x21e443d81690a12 0x285e388867e9423) (w 0xa645088763001d 0xf0c6f085449423 0x33ac2158c329433 0x108c1f84a1f9fa6)) (q (w 0x5bc15443f1884e 0x288614882a88847 0x250c0848b910249 0x2142508c8791422) (w 0x2bac057800f00f2 0x2be11c85bb0b72 0x2bc514c55910ed 0x2be7488cf9083e))) (q (q (w 0x161c7558a0d001d 0x2462057ce91015e 0x2836506800f0526 0x161c27d86750555) (w 0x28a44ef8aeb05ee 0x24642c38f9a9453 0x21442ac84710b72 0xfc51488e711ba)) (q (w 0x140c0918a0d00de 0x1be0ad8239015e 0xdf41588189069d 0x8e4037815b0532) (w 0x2be286865280df 0x1be508887900de 0xab2428c07512dd 0x5bc1634a0d8526))))) (q (q (q (q (w 0x1bc025886d038e 0x7c20f83a480df 0x2e442ea85d70c0a 0x3a20fc5ed10fa) (w 0x107c03f8075141a 0x74428441f90da 0x152c37a4a29883e 0x3c4728293096e)) (q (w 0x745148b91011a 0x1bc2f6887d083e 0x1be351886d10f2 0x2712046c31d030d) (w 0x61e03788790a1a 0x21da20fc1091559 0x2e3435a46e18dc2 0xac417b86f595ae))) (q (q (w 0x4240078559031a 0x23963708125020a 0x16fa192cae70649 0x23940a381651a52) (w 0x22e2370c6e10ab2 0x49408588b108de 0x1b82472c32502ca 0x284443c806f030e)) (q (w 0x51430780a080df 0x161c2dc854f0d8e 0x424092803f09f6 0x6340c48325001e) (w 0x19fc50b86b90cea 0x56c3d689290e72 0x220450888791fa6 0x8c40f3418780de)))) (q (q (q (w 0x19ec046802106fa 0x14fc148800f17c2 0x61c0b289290e72 0x220449a8fd310f2) (w 0x8643c80af00de 0x1a7417a841f0249 0xdf44b681cb0522 0xb1c4a4817b069e)) (q (w 0x16fa037c29902b6 0x1bc43c408d864a 0x2694010406f8042 0x3a057c0210afa) (w 0x2bc03e80730d42 0x1b9c38040af8042 0x16bc38e829902b6 0x42471741878a9e))) (q (q (w 0x24d47e98949001e 0x19e418781868397 0x252444c8d4a830f 0x23217ac9351fa6) (w 0x61c046c14702ca 0xe1a0e5c1cb05ea 0xbdc422408d811a 0x1c740c38311011a)) (q (w 0x72c44086790b5e 0x8403780af1066 0x8643f8a1110f2 0xe1c1c082911329) (w 0x56c163806f9232 0x842878652811b 0x5c0df402190f2 0x61e5ea8e40815f)))))) (q (q (q (q (q (w 0x21d20e5c6730555 0x2f8449e42f58696 0x41241be813b1222 0xc3e68786e306be) (w 0x1bcc1a782051241 0x8426b815b061e 0xa4415887170396 0x2d1a102c2ab0526)) (q (w 0x62410282ab0522 0x10b438042058562 0x146c71d84050272 0x281c0078cf90a46) (w 0x1c7415587630522 0x236046815b040a 0x234089853510ed 0x3a3443f408d8042))) (q (q (w 0x1a7c15541398042 0x8426b8cf90252 0x4e2187c08d02d2 0x23418785150a42) (w 0x21ec26b8f04811b 0xa4465e837d0666 0x220410282ab1106 0x56c010808d142e)) (q (w 0x5a438d806e8043 0x86158808d0042 0x2352037c5ed0005 0x23645b88e1033a) (w 0x39ca010c2990041 0x21b209cc595113a 0x113c053407380e6 0x7841368b210182)))) (q (q (q (w 0x3b6a053c07902ca 0x21b20cec579091a 0x137450541d383a6 0x1f04539845f1cf2) (w 0x258c39586411316 0x12ac141894d02ea 0xf6a102c2fd0952 0x17c00c86551b7a)) (q (w 0x81442b88250f2a 0x12ac25488f505fa 0x2a044a685f10cd2 0x1a243eb42058506) (w 0x1f841d484670cde 0x17c00c83db07be 0x1f5c233875c8557 0x2d5c34386890d4e))) (q (q (w 0x10d44d884e50876 0x1e5c41582ab0e62 0x288c79c87910f2a 0x2a044a685f110ae) (w 0x2e0465a42ab8506 0x20ac0da866f0d0e 0x1e443cb8e850fbe 0xc3e0ba828312c6)) (q (w 0x2ac42fc85312071 0x1a2c7ab85770d62 0xc46141894d05fa 0x64c11f83d10389) (w 0x17c4188830f1316 0x5d410282831502 0x2ebc2248662861f 0x1c1481686231c7a))))) (q (q (q (q (w 0x378451884088623 0x2ebc382862311da 0xd4c3d88d3486bf 0x34dc2bf435586aa) (w 0xd54376835f0622 0x3c521aac7050c46 0x177c2f083a70322 0xb5c63f441f81f2)) (q (w 0x113e4c88408885b 0xdcc19b82450f2d 0x13765618f2106de 0x17f2106c26f0419) (w 0x110457f426f8a12 0x356228dcff90a1f 0x5c34845239236 0x24bc2bcc7bd0a7f))) (q (q (w 0x15542ae86d48afb 0x2647298ee68aff 0x21ea194c1e30652 0x194e08585fd9bd6) (w 0x3d0233dcb3510f5 0xea409c467f8712 0x291431d8bc48273 0x1724708854f06ce)) (q (w 0x21d22e4c14708b6 0x16c57a469180ee 0x174285469f916a 0x2ce20280b280bb) (w 0x214a202c78f09d1 0x1c0c69744e98042 0x9e03c80268a17 0x24e22e5c5050b95)))) (q (q (q (w 0x3dec72046a18a12 0xd360af834c8d4f 0xfe211bc627046d 0x14341b043f9873a) (w 0x29e00480a686c3 0x390235cc02318e5 0x25405b40c7818e 0x1a60b08068816f)) (q (w 0xa9a0b0c0231111 0xd3c6c042a78c36 0x1b860058d1e8d8f 0x388a371c5590f11) (w 0x56411a46e78d0e 0x1bb60ba8962846b 0x21b2380c6a319e9 0x9a4436426784ce))) (q (q (w 0x9ae135886c84d3 0x21b20bec17d10d9 0x974436417b82f6 0x9ce139886c84bb) (w 0x21b213ac27510d9 0x97c436426184c2 0x20e041886c84bf 0x21b2044c08910d9)) (q (w 0x604436407d80fa 0x6860d0886c8303 0x21b20d1c1a310d9 0x69c43641a98352) (w 0x5fe0bf886c834f 0x21b20c2c18510d9 0x69443640818102 0x73e0e7886c834b)))))))) (q (q (q (q (q (q (q (w 0x21b20e6c1cd10d9 0x6cc0d841d583aa 0x63e0d9818e8363 0xdba0d9c0030741) (w 0x3cc21d0c371093a 0x84224ec305126e 0x27fc2eb47178bee 0x174c103818e8f13)) (q (w 0x9d40ea418f8bae 0x1eb60d385e4840f 0xfd6286808907e9 0x1ec6460834b1185) (w 0x1922415c0c91049 0x286c35a48339436 0x20cc0b785d90bee 0x8ae11581b08bb3))) (q (q (w 0x1cc4645893f14bd 0x38440e80db0e6e 0x1aa14ec29d1176 0x1e3c374406b985e) (w 0x13a374c5bf086e 0x29c4665902f087a 0x35dc69289b31c4a 0x71221ec6870b1e)) (q (w 0x2332419d023172e 0x381a422c8fd1b4e 0x10fc0b9879b0492 0x37dc5a086691bc6) (w 0x1e14271841b1bb6 0x207c3d188210fb6 0x38475f443f81f2 0x5fc0e6486d806e)))) (q (q (q (w 0x7600e903c9113 0x74a44cc07d2079 0x19cc5d0489d8112 0x23d676f8dcd2036) (w 0x16442d8852712f1 0x79a2d8c6870ab6 0x2e92135c26b04c2 0x1bdc48149118ab2)) (q (w 0x24663078a7e9207 0x1efa48dc1a71709 0x1eb45a283c5008e 0x30401c80bc9253) (w 0x1bc448786ee8073 0x345c26c8fd8817b 0x1f1403380e10886 0x17e479a44d98fb6))) (q (q (w 0x1fd43cc855f04aa 0x3c62487c7970e6a 0xbf426787910942 0x24d47648a22926b) (w 0x15d41bb89670e02 0x220443b86870a2a 0x3a4a380c283000e 0x40c094493580fa)) (q (w 0x24dc6358ace926f 0x271a49cc1690a2a 0x32b47cc812f003e 0x19ba49ec51502d2) (w 0xe3c77187eb0952 0xa147ab89df0bf2 0x2b7c48682c905fa 0x1724a4c687163e))))) (q (q (q (q (w 0x282432a84df00ce 0x13640bb405d8d0e 0x3acc1428f3901c2 0x1dfc3b28687163e) (w 0x25d4440805d0802 0x111c31b865d10a6 0x38fa02ec59310ea 0x21c410b8a79034e)) (q (w 0x83c4b38c2f1ab2 0x214c31b86cb00ba 0x21d44ba88810d0e 0x13660708d1680bb) (w 0x33940338063121d 0x332c32a86ad1eae 0x2c7c22384d90bf2 0x1cc226fcadf0d0e))) (q (q (w 0x243e58f879101c2 0x3d5c4a4863b0991 0x10fc07b890f18ae 0x158c26f83fd103e) (w 0x111c02e8b6515be 0x214c44088750d0e 0x18dc3b289750cba 0x21a402d885e80bb)) (q (w 0xb441999020887f 0x137e0d38e5501de 0x24dc8338073001d 0x243e28a8943126a) (w 0xc044ef8be919c9 0x21ec343890f10e6 0x3a544ba888110ee 0x135c36584df0b26)))) (q (q (q (w 0xeb4803490f888e 0x17e44fd80cd038a 0x1b9c80f8337049e 0x1a1c180852519ca) (w 0x17ac4ba888110e6 0xb2432a8e7a8dcf 0x33634385eb019a 0x2c0c38e834d1075)) (q (w 0x19e44ef854f1272 0x22042f586370d96 0x24f44d9887a926b 0x2c7c49a82fd019a) (w 0x25d444088770d0e 0xacc48786e706ca 0x3ccc2a98e32819b 0x2594380887b0b1e))) (q (q (w 0x25d44408871139a 0x334223805d0c6e 0x21d431b876500ba 0x33607f8f3880bb) (w 0x73a07fc7770f1a 0x5f40e646e7830a 0x69408782d08e03 0x1dde17f8f5c821f)) (q (w 0x3e0c22686e50f0d 0x2382372c3b918ba 0x263c698478780ee 0x338c2b6897e921f) (w 0x13e22b6c893121e 0x11141dc867520b6 0x338c22744458216 0xbdc158444f9a6e)))))) (q (q (q (q (q (w 0x39470b88e09127 0x24d61d182f0921f 0x69608381a51b99 0xb2a49bc1851645) (w 0xd4c11142cb8772 0xfbe4f083ee8447 0x133a49ccda90dc9 0xa5413549439d8a)) (q (w 0x3db24a4cf0d03aa 0x60415849638436 0x25b62c08c288303 0x75244cc1a71131) (w 0x14f616882cf0a7a 0x2282207c40f1cf9 0x7524bac33b14f6 0x25c053497f834e))) (q (q (w 0x29e14b901a812f 0x3c133807d0e01 0x69c33a82970e7a 0xaaa0d2c91b034a) (w 0x10ec27142ab840a 0xe14200470189ca 0xe166d885f91e72 0x264667090650c89)) (q (w 0x6960d281a71275 0x20d2053c103014d 0x11e479e493b94c2 0x2002122c2451916) (w 0x274a4d2c2fb0606 0x74a4e9c7e50322 0xd7c463453d8a7a 0x27221afc8f311f2)))) (q (q (q (w 0x108424749c984ea 0x18244af86c10cfa 0x26dc6e544218d2a 0xf9c73f448f9872) (w 0xd4c08743e79b7e 0x79c0bd81d6821f 0x21520bdc1a1007a 0x180c18a8977180a)) (q (w 0x1dc46e431584ca 0x1fe60d187f88d83 0x24c2361cfd30d85 0x305458b85a7149a) (w 0x396456e49319826 0xba413585d31aea 0xba63018977124a 0x168c309904715e1))) (q (q (w 0x180c54d81148c27 0x278652c84d2924b 0x20e24fdc6231d7a 0x25c363416b82d6) (w 0x1a842f984090936 0x168c137850916ba 0x126e0b4838684df 0x1a861da8e030ddd)) (q (w 0x3c3a363c9231d3d 0x5ec0e7483982c6 0x39342b2840882f7 0x34f22b2c51502d2) (w 0xa7c13a8aed1462 0x67420449238c46 0x6760b48b6916d6 0x20e248fc17f123d))))) (q (q (q (q (w 0x21f241cc2750ff2 0x5fc2ea4a0780ee 0x1f4007417f8c22 0xa5c505c0731413) (w 0x285e39b8daa9423 0x230a514c5491101 0xc45a4a2b9602 0x130c1f64a319166)) (q (w 0x7b47cb4a3981be 0x1fde2ac87f6947b 0x318a51fc9ff0399 0x17dc3008a7f066a) (w 0x2ca422086bd0c8a 0x7ec2df85310a9e 0xc33c87ef14ee 0xcb453f453188de))) (q (q (w 0xdd42fb854f0c8b 0x19e419983690c9a 0x285a35ec46f0d2a 0x1a1428f4a1797f2) (w 0x290619983670dde 0xc042ac86e90b75 0x5dc3bc88188dd3 0x53454d88589033)) (q (w 0x29362998fb69493 0x9840bd8a0903ad 0x27fc506872f062e 0x1be4341857a84c3) (w 0x1c43c457b8d2a 0x26c05284088d07 0x251201cc039017e 0xbcc1ad40a59032)))) (q (q (q (w 0x15a44768d990c56 0xbce2d18703096a 0x22022b4c15f1095 0x29845d5462b891e) (w 0x8e4133825d1d96 0xfc453f481986fa 0x94e1298faa9097 0x1b242d3860b0eb1)) (q (w 0x1bdc61c89b70812 0x3ce2305c903136a 0x384649868b014a 0x17bc6e4836f0426) (w 0x2202052c301029a 0x1b2617b83011282 0x370c2f785b31c11 0x39dc00b828317ee))) (q (q (w 0x304c4db8d4e8eb3 0x5bc02081cc9207 0x2cd451180830dba 0x11bc4db85311b8a) (w 0x152444088750d2a 0xf0c22c46dd8d96 0x251602085e10bca 0x37ba36ec6dd10e5)) (q (w 0x193459a85f704be 0x5fc23789b70a62 0x8e42a4888110ea 0x270436586dd10e6) (w 0x197443e885310e2 0x28c212fc0e510f6 0x15246ec46dd8ad6 0x282643d825f136b))))))) (q (q (q (q (q (q (w 0x230446485eb1455 0x14f212fc25f1412 0x2c940d3810b1132 0x282612f88531133) (w 0xd5c39e867509e1 0x69c2f2903702fe 0x28260728a0889e3 0x27a45c880470a79)) (q (w 0x2824528c1a70bca 0x1be4309425f84be 0x282c0ae812e8c27 0x28ba37cc5091692) (w 0x1be43b34a098f7a 0x25ec50446f984be 0x176c804813d03d2 0x37c0ae854f0416))) (q (q (w 0x21840b780e70dea 0x22040728e770602 0x203414180070af6 0x1be412f86dd0cf2) (w 0x4f437c8a50827b 0x3bc1608858827b 0x292c73f850d0502 0x82e7e3840919c6)) (q (w 0xee41fa839d12dd 0x21a212fcc490352 0x39443185490416 0x312469b819104be) (w 0x1434227420b8772 0x31221cec3b90112 0x1aa2105c20b034e 0x82e09e820b073a)))) (q (q (q (w 0x82c1fac9b510f5 0x7f41ab8fae889f 0x69c044889d03aa 0x54412180b083fb) (w 0x11ac20b806d0432 0xbf4036c7951c8a 0x1cdc394876d0e7e 0x37c629872b145e)) (q (w 0x1d0c2628e090032 0x216c0fe88af0506 0x3942ac84a3078e 0x231c31a88c5119a) (w 0x4f4105844f1192 0x12dc01d800e83fb 0xee42b98b990406 0x1a0c01dc505169e))) (q (q (w 0x372a09ec13d03fa 0x152443d41fd90aa 0x21cc09e81fd1102 0x25f2101c13d18be) (w 0x80c1fa420b8c46 0x382439d8c4086af 0x195c1c6838b01f6 0x10cc1418743098a)) (q (w 0x1f9471e83a7016a 0x128c31b88c1205a 0x2d43f243f5918a 0x17d205ac13d06ae) (w 0xf1c05a87531026 0x2314466855907ea 0xd5c4638a2b0c6a 0x2d609e86370406))))) (q (q (q (q (w 0x4f405a847f0d05 0x99c0be81ce816b 0x3c2f086310e7a 0x69c0878fbd18f2) (w 0x43e05a887106a6 0x33c41bf86170599 0x38a209ec6fb2056 0x4f20bec15508de)) (q (w 0x2d444085eb1daa 0xdd209ec87510fa 0x1a142ff89890426 0x206417b851f1446) (w 0x161c0aa828309ae 0x11bc2df8147092a 0x17fc19985590bd6 0x43c43e84d7016a))) (q (q (w 0x43e43d8875027a 0x43e087839d0ecd 0x694438413d9bb2 0x11c4f44203816a) (w 0x69c1a982d10f5a 0xb3605a86dd008f 0x1cf4040826703a9 0x17841de8631001e)) (q (w 0x246c3d68c79052e 0xb344d18353034e 0x80e0878203016a 0x492166c76510f1) (w 0x56c06f8f130d66 0x382c0c382e30032 0x22443e88790946 0x21ec2ac82cd078e)))) (q (q (q (w 0x39443042cd8506 0x15dc39f806c85a3 0x1db439587370e52 0x6406f85eb0fc2) (w 0x61c4328df118a6 0xc25180e51c16 0xa0c2ac8e0905a2 0x4f410182cd0e32)) (q (w 0x1b605a8365021e 0x1c1447689c10811 0xd54036410f8c46 0xe74137406d816a) (w 0x39442987071246 0x1b605a806d0d06 0x2d643285eb10b9 0x27fc2ea86bf0561))) (q (q (w 0x109c55e82b0827b 0x80e4ff85d50bae 0x1b4166ca9b10e1 0xd5e4ff8a8a85a3) (w 0x1bdc21088ed0811 0xc5c0f343759872 0xc5e41b89ff0ff2 0x27045168c010e65)) (q (w 0x1b444089ff027a 0xdc209ec2d10566 0x1f5c3d28479015a 0x11b40a684630802) (w 0xdfe2ac8356815b 0x78c2d3835b1b01 0x109c30a840903c2 0x27fc2ea87891382)))))) (q (q (q (q (q (w 0x1a8c39382b300da 0x4f61688679027a 0xdfc31183751101 0x376443d813d00da) (w 0x4f643d806d06fe 0x22da168d0571101 0xac21adca9b083e 0x17542eb84270642)) (q (w 0x1b409e832193fe 0x80a09ec13d06aa 0xd56036813d0c26 0xc5c1aa86830279) (w 0x1d32036c87700da 0x5c075857d045e 0x1dfc0668796827b 0x37243f185ef0482))) (q (q (w 0x142066c301029a 0x143984051875a 0x3bdc53b40058f0a 0x1e1425c42419b9e) (w 0x109c55e43558ea2 0xd647eb883486eb 0x3bcc59a435983c2 0x1ba442981470ca6)) (q (w 0xdfe440887101ca 0xe7630083fb20c9 0xf9c73f83e9017d 0x125443a40bf9b7e) (w 0x41921f3c5871102 0x404c7d181c10436 0xfd62fb8a7e87d3 0x58430b901310f5)))) (q (q (q (w 0x105e1278f4f0666 0x153c2dc82a307d1 0x11bc81485f714fe 0x3df42f686cb0cf2) (w 0xbfc17b806d049e 0x3df420b887b05f2 0x21cc43a806d10e2 0x42c4de88711efa)) (q (w 0x28d44d543e990e2 0x185c31886df0c8e 0x2ce14b80b28843 0x28d414bc15919a9) (w 0x26c05982d30356 0x3d3c0a38b350666 0xfd481440b397de 0x21ec1b2867908de))) (q (q (w 0x245c42543f58bda 0x21d41dc850d1b52 0x26dc05982f707ea 0x1b433c836510f6) (w 0x169c20488710216 0x257a059c3e90b52 0x2cc439902b0df6 0xfa42d485a70812)) (q (w 0xfa61a988f48167 0x242059c0b31101 0xd9471887270666 0x42c1f440918d46) (w 0x42c33c809110e6 0xdfe1bf83e68123 0x117c02b83ab07b9 0x1a8c1bf887a87d3))))) (q (q (q (q (w 0x11140d780b886ff 0x210c04d850d010a 0x2c8400740b99182 0x39b40d78041064a) (w 0x2e40538dcd09b6 0x16ec22d8475028e 0x42c2ac84950b72 0x27c824813a8083)) (q (w 0x406c26d82950646 0x104463815b014e 0x16a42d3840906fe 0x42c05980910b0e) (w 0x40a2020c06d10e2 0xbfc17c898b073a 0x1b2c20b846f2026 0x17b412783650082))) (q (q (w 0x2464de887500da 0x26dc51a8ae91075 0x185c317863104a6 0x270c497833302c2) (w 0x1041b2809101de 0x21ec440806d0bda 0x1c9c520887a8123 0x2443518e3114c6)) (q (w 0x1b412783650cf2 0xcd40b886008123 0x40a417b8f4f054a 0xa0c23783f51316) (w 0x21d204fc5ed0816 0x26dc210809f18ba 0x16a4204824f1102 0x21ec03685ed0b4e)))) (q (q (q (w 0x21ec1c88df2813f 0x39c23c89550f8e 0x2a041808e3101be 0x169c204840b013e) (w 0x17b412780910b52 0x246020828300da 0x20c473f83c3001d 0x27e204869b0812)) (q (w 0x244059c90310e5 0x1a2c28f40b99102 0x8fc051416185fa 0x28cc5398c2512d6) (w 0x2a0406f81611002 0x17b426b86cb0172 0x39c0488283022e 0x1e42020c06d0082))) (q (q (w 0x24606f8731137e 0x21f43b3804110f5 0x5a42e5826e8083 0x27420440a38e0e) (w 0x1424632810b1b7e 0xce444888748173 0x17345b680df066a 0x93c180901f1352)) (q (w 0x220405c887110e6 0x14242f980110146 0x1042d185af0c26 0x21f43b3806d0bda) (w 0x106036806f10f2 0x21f2051c06f10f1 0x2e616680418082 0x17c02b8ef50585))))))))) (q (q (q (q (q (q (q (q (w 0xefc2f488490322 0xcb4627856f0812 0x40a430b86bd0bee 0x1b2c2378ecb0a62) (w 0x17b41278021022e 0x109432241af9102 0x10241f8848b06c2 0x143469b808519c6)) (q (w 0x20ec0d788750772 0x1a5470d80210cf2 0x2e403688810bda 0x84439887b0082) (w 0x222c0f340858082 0xc340fd82cc835f 0x1bcc30b864703f2 0x2fbc1b8833305ae))) (q (q (w 0x2142f6824f0bfa 0x9be34a804100da 0xcb62dd854f1231 0xcb2059c26f0165) (w 0x19e42fe8bef05ee 0x161c5e18a1f10e6 0x214020806d0166 0x21ca042c88110f6)) (q (w 0x1bfc11140b38042 0x104111c871051e 0x2ca41f08f4084df 0x16ec2df843708d6) (w 0x2142ac84d70d96 0xcb654d88ae851f 0x408c15781671de9 0x15642f6824f1482)))) (q (q (q (w 0x1c9c16681170166 0x1b402086790042 0x59e14780850d46 0x59c524826f0659) (w 0x2bca137c041051e 0x6c40148e6917b6 0x31740c8863118e2 0x214a196c2b31892)) (q (w 0xa43c5436182ce 0x13cc27c84b70222 0x29b429683a70876 0x44626b8679078e) (w 0x11405f83c90811 0x192c0d8823900e2 0x185c3178631128a 0x21d41dc8c4918ba))) (q (q (w 0x1b42f6883b0222 0x2142ac81470b72 0x52c0b3826f0566 0x842022c361051e) (w 0x65c16081c50c86 0x47407180dd134e 0x11bc230846b0232 0xa3c1378361008a)) (q (w 0x2142ac806d0bda 0xf9c196883a808b 0x116c23084750172 0x161c5e1840b0b72) (w 0x1b42f68559008a 0x11643d80850d46 0x18bc34e82ed0de5 0x51409d8fd10a86))))) (q (q (q (q (w 0x1022042c0950b46 0x2e6338869b1696 0x194431882310de5 0x168c03c8095010a) (w 0x142404e80b91692 0x2d3c69b840880f3 0x2e602b81c2813b 0x21d403c88471075)) (q (w 0x10476e800f00da 0x1145a485a30a12 0x276603809c80f3 0x11428485a300f2) (w 0x1b1a03cc04502ba 0x2fe2d1862f077e 0x27205ec34f0179 0x1e4429409d8a0a))) (q (q (w 0x3f44021809e80f3 0xac2021c5a3017e 0x27e127879b02de 0x18c4199882d0de5) (w 0x27c17b86511e9e 0x168c020879b02de 0x21d4036824f008a 0xa4454e407980f2)) (q (w 0x1e603c8872813f 0x10a005c00b0109 0x211c41d800b0652 0x2f443a82990e0e) (w 0x1b42d180790e0e 0x168c04e8041008a 0x58c03c400b808a 0x11401d800b008a)))) (q (q (q (w 0x31bc681400b90fa 0x26941228aae8077 0x38c01d80dd1d9a 0x1b400580a28087) (w 0x1c0458287c8808b 0x102c51d83910b1a 0x13141c48a150032 0x156454d88b9018e)) (q (w 0x128c08988f30be2 0x23ac00380031c82 0x1b4020800b008a 0x156c60c400b90ee) (w 0x1f84064866e8083 0x1bbc3cb80eb0d0a 0xcd419c90230eaa 0x407c71884790666))) (q (q (w 0x3f52022c24f0506 0x31c4078811b0eea 0x2f845ac906280f3 0x406c339829506b2) (w 0xbe44cb408582ca 0x3a941988496813b 0x10a439540a388de 0xe4c3e087350b9e)) (q (w 0x29e40e1823f02ea 0x11bc67080670146 0x25644c840a3875a 0x28c2fc8f57017b) (w 0x19c5368f4916c6 0x253441240a388de 0x12ac22140bf8506 0x64c27b84151702)))))) (q (q (q (q (q (w 0x19348118c0b16c6 0x228c53c8f4919c2 0x3e413e846f00ce 0x1ad420784e28193) (w 0x19a434490291c56 0x93c1818a750bf6 0x3c67d1840281d7 0xebc1b3806717d9)) (q (w 0x26c47378fa301e2 0xcd412781971002 0x3ac23c87fd0fa6 0x1c2439b40f181f2) (w 0x11e40788e85038a 0x93c81180f901d6 0x3ac81185290bda 0x3ae07c85ed049e))) (q (q (w 0x21c2078ce191101 0x2c43c88810c16 0x390431588788223 0x129c39541678016) (w 0x398c6498815042e 0x267c4888171110e 0x37c56a84c50c92 0x8c6180855901ce)) (q (w 0x51c33d8ef310e9 0x38247318910848b 0x18dc365823084df 0x21ec0b3806d0016) (w 0xa3e62f88b08463 0x1a1435685f70229 0x8c416642958d72 0x1d2454683828463)))) (q (q (q (w 0x317c46042ed975e 0x2bdc5ce43298b82 0xcb60058705187a 0x21c4198c5c110e5) (w 0x21ca118c2310016 0x2a196c871065a 0xd66199834f81e2 0x24446f98a81183d)) (q (w 0x1ad21b0c3010506 0xdfe2ac8df3110e 0x3b0c2dd85170b7d 0x1e5c40a837f06ce) (w 0x156419c8335045e 0xe7669981c0845f 0x8bc18186b503ea 0x18dc11883590ab2))) (q (q (w 0xb021e4c06d0016 0x1d5c07480c51a66 0x6420a83910f92 0x37246f986b50cd6) (w 0x17c411783031d52 0xd642ac83610792 0x2c31b83350672 0x25aa074c23100da)) (q (w 0x37c073802b01ca 0x17c41518e6a845f 0x29cc11781c5037e 0x58406f8a811002) (w 0x215a117c0e70506 0x207439a877f1f26 0xdfc335868b102a 0xc1a1acc5590d62))))) (q (q (q (q (w 0x5e60bc87790f56 0xd6416b8be50382 0xa2c06282c0860f 0x408c117830686b3) (w 0x1940a885be860f 0x340c1c883c987a6 0x1ed43dd87c30ee2 0x7040e38197068e)) (q (w 0x37cc35a841503ea 0x7640ed85592046 0xfec493859a83eb 0x1ff41e483e18722) (w 0x1eec06e87c30ee2 0x65c1a3876f0f6a 0x7040e38f291226 0x408c0fa81f103f2))) (q (q (w 0xc1c0ec81db0ab2 0x6473141f5845e 0xc1e2ac8df30d6a 0xae015811b12d5) (w 0xb042628e630421 0x6fc1ac802b1e5e 0x8bc2ac8be502f2 0x7d42f8830705ae)) (q (w 0x64c00980ae8057 0xc1c16b802b1842 0x4e0fa85f1045e 0xe443e087b3068d) (w 0x1b2c6f986b5082a 0xae03685f10ab2 0x1eec3e187fd07c1 0x3ca448983470f6a)))) (q (q (q (w 0x1564365802b03f2 0x76c03685f109ae 0x646f9402b83b2 0x7e400c8912815f) (w 0x7d4009802b015e 0x2c31b86cb09ae 0x1564074823100da 0x3d3435c401382ce)) (q (w 0x1ca449385b90b0e 0x1ab41088685129a 0xc1c5f28e631d0a 0xccc00586370d96) (w 0xc2f886a30ab2 0xae03681870032 0x1a9c1d7866b1299 0x10d41c8870109ca))) (q (q (w 0x1ee43db87c30fa2 0x76c0ec83470f6a 0x61c2f880190056 0x4c43c80030946) (w 0x1b436580e902ce 0x89a009c87b0462 0x1c0c311874913c2 0x168c62d40af8926)) (q (w 0x2c381800710f2 0x2a009c3330026 0x2bc46940e988fe 0x2c03685f101d2) (w 0x5e618082cc8237 0xc009836d0222 0x3fd4005411190e6 0x293c43841bf8222))))))) (q (q (q (q (q (q (w 0x16ec0a3800b0e0a 0x44443d85870ab2 0xe72088c167037e 0x2c35c86730846) (w 0xc0435182f706ca 0x4c036836d069e 0x64c1ac8100837f 0x2aa44bc875f0422)) (q (w 0x914217845d0802 0x14a409d80ef0262 0x156481185b90136 0xbec17b81470006) (w 0x17f408b867b06da 0x102443d840b06e2 0x6fc2c385a90b4e 0x4c0058637069e))) (q (q (w 0x200204dc11100da 0x406519816101be 0x4043118ff50529 0x1b2c1af85592046) (w 0x1b4159800b0c6e 0x44404d834f0d46 0x1c1417641118026 0x15642dd814710e6)) (q (w 0x44443d85870016 0x2a04dc09b069e 0xdb417b81119282 0x2332098c8810026) (w 0x2c24788bd06a6 0xdb209dc09b0262 0xd24439417982f2 0x4c09d81790d96)))) (q (q (q (w 0x124115413b8136 0xacc00581798fca 0x26e09d809b00da 0x21e209dc62b0015) (w 0x220204dc0030136 0xdb417b83030222 0x1922088c09b0026 0x5c40b38559060a)) (q (w 0x156419641bf80da 0x44443d8167037e 0x4ec43c41118136 0xa0c540413b8006) (w 0x1ac40fc86ac837f 0x2c64e86b883eb 0x1f9400541f98d46 0x7d433582bd0322))) (q (q (w 0x26c009813b0ab2 0x1a8204dc87b0222 0xaa2088c5a30e06 0x19cc34e82e5132a) (w 0x18a428586eb0a9e 0x44417984090902 0x51c54d82f71d42 0x2c381837106da)) (q (w 0x4c45c585a306ca 0x44682080130136 0x21e42d1870318b5 0x26c098c00b0006) (w 0xd2408888728277 0x5e2088c13b0d96 0x44403681310566 0x236a04dc00b0136))))) (q (q (q (q (w 0x17c40058c5f03fa 0x1b241b6411180da 0x4c616680130016 0x17c40058329051d) (w 0x1144701413b80da 0x3fd4651902d0e92 0xc7a0fec8af0e0a 0x161c2c686b90d0a)) (q (w 0x156481683a709c2 0x39040fe85c1118e 0x5e20fec1130946 0x31c0fe82278662) (w 0x4ec43c806d0be2 0x4c409dc00b0c6e 0x3a1c55341318136 0x83c335866d0422))) (q (q (w 0x1240c881b1057a 0xc0c15986370fca 0x6444408e710ab2 0xdb417b87e51282) (w 0x1b443d80130016 0x34cc51941fd8262 0x8ae00581310026 0x4544608605021d)) (q (w 0x17c4005862318be 0x1c5c15e410f80da 0xe243f281910ba6 0x21e472081870ab2) (w 0x21ec0fe822b021e 0x4c00581310566 0x121c6c140138136 0x11fc14f817911a6)))) (q (q (q (w 0x1c0c03685f10c46 0x26c003811b0016 0x117462040138026 0xdac76185bf08ee) (w 0x1e5c3f3881506fe 0x156462287950e6a 0x84c1b08c248137 0x310c07381610202)) (q (w 0x8ec04d41018ab2 0x26e2ac8c43049a 0x6473182110579 0xae43c81870056) (w 0x3c208dc7a91101 0x1a6c55b40f182f2 0x16e44f284088263 0x383a0fec5870b4e))) (q (q (w 0x298409884090c0e 0x170481b86b90d36 0x37840fe86a310e2 0x4c11c86230ab2) (w 0x26c43c82270016 0x18dc036801302ce 0x7e2098c00b0006 0x4540fe85f71582)) (q (w 0x8e46f08179106e 0x21e415985590c46 0x59c09886cb0202 0x2c31b806d0026) (w 0x22d2080c87b0006 0x44600581110236 0x390408882b301e1 0x3c603681010016)))))) (q (q (q (q (q (w 0x4ec07885490599 0x84c61341118202 0x43c015411b9466 0x310c04d83070236) (w 0x3c42ac81110566 0x17c400586370d96 0x1b400981010376 0x1a0c074801390f6)) (q (w 0x67a009c8770026 0xa72015c339066a 0x5e4378406d8476 0x3252074c6230e0a) (w 0x3c61d383d114fa 0x11f423c80db0e6d 0x285c19986f10c2e 0x53453b85870506))) (q (q (w 0x43e77088528203 0x3c411241118026 0x12f408f896118da 0x271208dc013095e) (w 0x1e0445e41319416 0x3df4440413b86ca 0x2040c281d682cf 0x140c6b28b18830b)) (q (w 0x2bf408041bb895e 0x5f2080c155029a 0x7e65fc8a330f7a 0x24c20fec10110e5) (w 0x274463042258df6 0x1024837842b044f 0x3bc7818a728457 0x12bc31783bf09f6)))) (q (q (q (w 0x894440422f8026 0x35433b42258026 0x12bc113869b0a9a 0x4c4e0898f0026) (w 0xb4c1e1899a8463 0x8ee0d38b5309f6 0x43e009810f0461 0x91644084f10461)) (q (w 0xccc11dc9370475 0x4c08784af14ba 0x43e43d88730462 0x912069c0d30b7d) (w 0xd4c11d410f821e 0x4c11884af021e 0x2e1c49b8b52821f 0x43e0098231021e))) (q (q (w 0x2ca20ddc1bb10a5 0x6a477842319eee 0x1a6c33b8293001e 0x27fc4e085d713a2) (w 0x4c257810f126e 0x15b44cc8cc6821f 0x2f8c53941a989fe 0x91603b80128477)) (q (w 0x6ba126cc991101 0x6be3f288370346 0xa3e0ed8aa91ead 0x6a627f81a909e5) (w 0x236c46687270201 0x19e443488bd11fa 0x2164022885a8203 0xb542f9404590ca))))) (q (q (q (q (w 0x391a149c0130a06 0x4ec23788af029a 0x12bc45c88b110b2 0xa5614988528277) (w 0x11bc14a8b951c8d 0x2f2c1178b17095e 0x21d40878013186e 0x2f2c149813b0202)) (q (w 0x8940878013186e 0x2302080c87b10fa 0x1c9c02281fd115a 0x40435184bd0cf2) (w 0x30dc5e5829310e2 0xe4a022c10f0026 0x1cac34587c10caa 0x29cc06d8c25032e))) (q (q (w 0xe9c27d80ef125e 0x214c0338a6d0c3a 0x1b2c23781551316 0x2f2c0df84af097a) (w 0xd940878013186e 0x21c4080804510ea 0x1160098c370526 0x21f2015c02b0bb9)) (q (w 0xdc2022c87b008a 0x185c37983330bfa 0x1a54237824f1b4e 0x3b84434885d10b6) (w 0x391a080c10f0026 0x21d40fec46f158a 0x1142578101044b 0x59c0878bcb0026)))) (q (q (q (w 0x272c6304101808a 0x5347238dfb01e2 0x235c4328f7d1192 0x4c77084af11fa) (w 0x114080810f1796 0x4c25781a88203 0x17f40338dde82cf 0x218c7be88c7049e)) (q (w 0x40447988d511ee 0x3b8408781671796 0x214a080c013008a 0x3b845e584af044a) (w 0x59e0878013008a 0x1cf417b81e503a1 0x12bc7f483a30bb2 0x2d4c41d80951242))) (q (q (w 0x51c0a5810d09f6 0x11bc5368e47074e 0x59c0888875095e 0x2f2c00980450202) (w 0x12bc0d4887d021e 0x934022c87b0026 0xb5400741018026 0x34cc1ac4111820a)) (q (w 0x4c25e8e77027a 0x3a442d413d837e 0x43c1498859027a 0x2c7209ec101008a) (w 0x373c202845d1426 0x5340708e4701e2 0x4c25784bd0602 0x59e439810f0be2)))))))) (q (q (q (q (q (q (w 0x59c458802b1181 0x3a408741a9821e 0x114080813d0352 0x3a6009804500ee) (w 0x3b84080816710a5 0x40643a801301d2 0x11408083531fe9 0x4c022807701d2)) (q (w 0x14d4466404590f6 0x4c0dd888081d3 0x4f6637811a8203 0x43c03385f1029a) (w 0x45c09d80e902cf 0x17c402280130202 0x21d4009824d021e 0x2202074c0451536))) (q (q (w 0x4c70b80e9182a 0xe2455f887c81d3 0x4c5df82f1074e 0x21d40878bcb10a6) (w 0x4ee0fe88b88203 0x12bc09d816710e5 0x1bba09dc10f0026 0x372419982f70396)) (q (w 0x235c460824f1e4a 0x19e439381010276 0x2f2c07486a3008a 0xde46124101821e) (w 0x11427481008277 0x309c6158c2482cf 0x642a7852906f2 0xe2427d80ef18c2)))) (q (q (q (w 0x29b45ee8ce1074e 0x4c25786cb08de 0x4f20d4c10f00ce 0x21f209ec10f00ce) (w 0x3a40b382230352 0x4041b2810f1796 0x1f22074c875008a 0x47ec80ed0eae)) (q (w 0x306c08d80c501e2 0x12f44578a491c8e 0x19c08b8013095e 0x4f2076c10f0be2) (w 0x43c2f880ed158a 0x52c04c883a81db 0x181c1068871027a 0x3b464e831d0312))) (q (q (w 0x11408785f1052a 0x385c54d887501d2 0x11643d80450026 0xa5458e838909a1) (w 0xe9c27e810f095e 0x21d402280130e26 0x1160098045112a 0x16a42d3822b0025)) (q (w 0x35e447b4045808a 0x11444140998602 0x22646b6887081d3 0x12fc75387df0d9a) (w 0x155c65887cf1f4e 0x164423784d710ee 0xf741d3810c81db 0x3b2078c04b1416))))) (q (q (q (q (w 0x16fc2ac8a770b16 0x21dc074885308de 0x3b643a816d10fa 0x69c4a48fbd1415) (w 0x2ff451c84008203 0x2722087c5bf0fde 0x21cc440811b8e22 0x43e2c8810e827b)) (q (w 0x21c40b3c10b0249 0x20c41d41a9907e 0x135c27781a90377 0x3f0a0d4c10f08e2) (w 0x49441d89c3012a 0x6a443981bb107e 0x214c087847108b6 0xdc2087c0e901da))) (q (q (w 0x1f5c64b8f791862 0xa943358e068353 0x6a417f837303d6 0x16f422e87d71052) (w 0x4920d4c7ef17fa 0x3f0c04ac0951386 0x56c08d884f0106 0x16f422d88730237)) (q (w 0x216c6f688688377 0x153c37181a90376 0x16f42dd847108ba 0x3a40768637021e) (w 0x31a4197806a81db 0x5b4076887680d7 0x1c441938ed281db 0x3b60768874821f)))) (q (q (q (w 0x162c2c886871099 0x72e04181668377 0x21c20e8c33b0bfd 0x135c277883b0396) (w 0x16bc2fe814f028e 0x22020a7c0ed01d2 0x1864199864b083a 0x51c439887d1376)) (q (w 0x16dc2ac8a391cba 0xd0410f86d88397 0x3a40a781ca83cb 0x156409e41cb81da) (w 0x59a0e5c1cb029e 0x161c2da887101e2 0x20c47240f1828e 0x46a0b3c3251192))) (q (q (w 0x59c439827515d6 0x16e422d847108de 0x3c6074814701e2 0x378c055838b17b9) (w 0xd047b1864b186a 0x724368887d067e 0x3eb426b85b50b16 0x9cc04a80c08157)) (q (w 0x11bc19288c90106 0x51c05585b908b6 0x110a041c0e901e2 0xa0c1f6838b0982) (w 0xe2c3e98fa6812b 0x4f47d681bb13b2 0x18dc26b85b50392 0x1dc44ec811a8157)))))) (q (q (q (q (q (w 0x11c40e4815110e6 0x20c05585b908b6 0x72c07880e909ae 0x21d4429814f01da) (w 0x1ddc7b6408381ca 0x3704065817c8157 0x3674523803305f2 0x20c43b40338506)) (q (w 0x30619f81f88107 0x32e429889910e1 0x37ba00ec01d039d 0x2154301817f0ff2) (w 0x180c0bf8dee81db 0x32e07280ca81e3 0x9d41038b250039 0x3b4482401d834e))) (q (q (w 0x11426b83cf0fee 0x135c0e880cb0106 0x17fa076c0e50196 0x1fe45ac837d0666) (w 0x21ac1e7815b04ea 0x46e02284d7119e 0x21ca078c9b701e1 0x1c4418a414f81da)) (q (w 0x214a09ec13d10d2 0x17fc17b8333203a 0x9d409e855913be 0x135c08d814f0cba) (w 0x39407680cb0106 0x160c14b408390ee 0x1252065c18f074a 0x3b6343846f12ae)))) (q (q (q (w 0x5845228fad10fa 0x265c718411b8ab2 0x130c5b8413d9b4e 0x275c0d58873049e) (w 0x21220a7c46f0a9e 0x1da402b8151049e 0x3a9c3c98c530c2e 0x16e4017858b1962)) (q (w 0x59e2378fad0b7e 0x11433c8725029d 0x25c065414f8b5e 0x53c19384db1076) (w 0x135c08b810b02ce 0x11bc5ad88710d46 0x32e3b3808301d2 0x59c0a7ca391cb9))) (q (q (w 0x11bc5ad88450c32 0x2d6c4278117069a 0x46c45e87ff08de 0x11433c80cb0e3a) (w 0x3a426b80830b5e 0x1b4412940cb90fa 0x21d20b3c9851ace 0xa8c65240cb8196)) (q (w 0x137472e417d966e 0x10020c7c5910b66 0x162c23285b509ba 0xf5480183dc8393) (w 0x402451a81448397 0x7f630485d31922 0x5f6041817d1075 0x180c0fe8add0ba5))))) (q (q (q (q (w 0x8362a781fd9aea 0x63c0d485b7029d 0xd9c62985aa829f 0x405c1d5866b067a) (w 0x130c51c83d51f3a 0x6a462b85b7029e 0x9a0a7c557031e 0xdc00781c302de)) (q (w 0xe2464183cd0052 0x13ec08684a1098a 0x162c0e481cb074e 0x7f2013c10b0b0e) (w 0x5c464b410d90aa 0x129c02b8195038e 0x1f5c3ed8c8b18a6 0x5c40e3418f98ae))) (q (q (w 0x2fec586836907a6 0x11940c7868d135e 0x3eb401381a90b72 0x20c0be814f01be) (w 0x21c407480cb0c6e 0x210c5bf884e804f 0x22020a7c84302b6 0x32c2ac8965041a)) (q (w 0x110a0bec02710e2 0x5c4150823d19f6 0xdc0a881c3038a 0x1e4c64183cd0ed2) (w 0x13ec250829b098a 0x3eb42df81cb074e 0x22020c7c58b0b0e 0x63c23281bb021a)))) (q (q (q (w 0x3a4065863712ca 0x9c438810b022e 0x63e041817d01be 0x181c13884590cbd) (w 0x233413c84db164a 0x11c40a3814f021a 0x10c42dc85bb08b6 0x42c013817d031e)) (q (w 0x21c407480cb0c6e 0x3a2013c8750ece 0x32e26b80e509de 0x403c72e410d804e) (w 0x11bc55f8a39103a 0x130c43e85570ab2 0x351c467414f8106 0x5f631b890518b2))) (q (q (w 0x43e439810f1075 0x5c439d81970171 0x155c2a88de31cba 0x15c629876c8173) (w 0x117466d83df02a2 0x17fc2618f1f0172 0x5f407380e501be 0x153c2ac810d029e)) (q (w 0x9c041804509ae 0x1b440178ea680af 0x16e42c58fad0bfe 0x26fc076402f88de) (w 0xbe7d6802f148a 0x162c36780950801 0x4acfad0b72 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,14647106637932219383812),(3,123703179010133),(5,140203840405625),(9,17114497145),(10,97926828689898649003040838),(14,1085485720649785384),(16,12953264180),(17,249),(18,314470925711986937148620578848),(19,4361243011812521703610205967138869),(21,4611978782643293855769),(23,21103786602891600138178860922505191477),(25,21103786602891599437107996234508312616),(28,65894131807253458274287751),(29,14942245535912384790553),(32,563012082338471968),(33,2535558717676997346300432086204441),(34,17114521721),(35,9408803357876244897832),(36,17114734727),(38,152460957053539787164830354272960368492548),(39,1416249785052020353362744389029491710666063897),(40,4169432582853260091399),(43,35727302752768177795974811682928664629),(45,139102516093015),(46,7379269653164534194229),(48,4169432557562009690129),(52,9445881507354093748369),(53,172884214058002178283541249954970136281120),(54,2535578525321793620240471643389977),(55,544997683157966889),(57,84121834545192),(59,16174981321),(60,31434100686038189755015191),(61,7674750854956036792453),(62,84121834528808),(64,110510113595432),(65,64987585124560023427915816),(66,77077212224096680593768593),(67,563017027187785773),(68,110511187370024),(69,37782141857665005685907481),(70,72846045592851387268104264),(71,76775644243917303506591750),(72,309512818251381413798393987076),(74,1416238893690089320937947785928362255526043666),(75,869289846107152517),(76,554662125221656728397125492789),(77,37783064370525570110726185),(78,311994439989770625131672412204),(79,120410953179188),(81,1405117107468344778395863274293116260929839129),(82,2555893128923433728809661138010137),(83,1148524020133732499),(85,2292073236158236122397150500151302),(86,1967616586453945731687391428812817),(87,1148550411231764670),(89,10268180532),(90,8855337958877063618584),(91,66801010715975157009154181),(93,113263389401235),(94,171523084407766836592202464529404737691656),(95,215426956307248636475016888324),(96,21103786602891599437080972437586509849),(99,504453191883726920),(100,1393950399819943764893885368484132797114818585),(101,7932644933983625732149),(102,309519165554809381203885752345),(103,1842040971433844782),(104,986407080080089235),(105,37480279454750158468251680),(106,100067571884085),(107,1148549861475885239),(108,118209782169747),(116,14429438073),(117,20937876534428526660670805463234060313),(120,1139543210701733928),(121,109959283810345),(127,14499703821029274386472),(128,1085485719978450984),(135,1139543209627090960),(136,7969961830870668206214),(137,16979255381),(138,8892402629995918704692),(141,594249606863909742548529782837),(144,140200014921903),(152,972883632652959784),(154,309501634506904309066553769988),(156,544757997271497801815258947657),(157,20937633103413346686211257102198210582),(158,171523084407756925817779771394780966518825),(160,631421963628429085023327633540),(169,2576175541549215593437579004493896),(170,508963939007668229),(176,563003285439995957),(179,38387564205352826578477073),(181,9445881507352281227316),(182,14227513369),(188,1148550408949907497),(189,6862981519123384008744),(191,16979959848),(192,103363018915880),(193,14646994047942407692292),(194,110512730841128),(195,53332153114692),(196,11611185204),(197,972878135564640401),(198,11074052148),(204,158475065629483205501621837831),(206,77380144799408473029222553),(207,37781071932996831668412441),(208,96218475716648),(209,11745419304),(210,1148524020133732392),(211,12282290216),(214,1085469776321593476),(215,1148550410223910952),(216,819750800901324841),(217,314474553374970580061811040311),(220,7010587004608040738951),(222,69827377356839),(223,562980193548214313),(230,792724804889280552),(231,96768164659240),(232,4685860351023786680373),(233,91270472073256),(234,96768164429864),(235,96768030212136),(238,76773504597268781186072601),(239,220455974060076),(242,572008833413980207),(247,4686035998006323879961),(249,38388006873149258003284014),(250,68727664771117),(251,38388006895683750760710169),(252,2292169806059954746546154518151193),(253,508942495712141344),(255,10847365589124874829830),(257,138554571653160),(258,170161290326033190754244088088004068188184),(259,1085473624209555496),(260,123709555384467),(261,140203907276840),(264,68726725247027),(268,30239925592079),(270,132505044328614),(271,61026586763311),(272,38387453335714109019439118),(275,990911779219087566),(278,17531453764976303055118361),(280,487786460479108347909240356937),(281,103365100068916),(282,972861642219077777),(283,1085471975613522055),(285,14646962521644497838084),(288,119688268336826805729697824),(289,980482665629869768148489871384),(290,140203907424377),(291,237713202851774116047855476780),(293,4169459613796336648237),(301,33852284393686771224117264),(302,106114751782952),(303,118210990121000),(304,132501419229224),(306,139104395731121),(307,106114751766568),(308,97318390079528),(309,132503634845736),(311,170159794620031758767678806849788955738116),(312,8892267487368991350926),(314,132504104607784),(315,802216580738348209820047302660),(317,14631419981),(318,53332421566486),(319,14647043574892045975570),(326,16174915785),(327,37783064338996525166714933),(328,12550823988),(331,990904630581076113),(332,12953559092),(339,38388006967750691788636218),(340,103366039732276),(341,170161290326033190753875072140636267511832),(342,11946721332),(343,309519165370229344977742381060),(344,12617809972),(347,4685909891720541708343),(354,119860794826897),(355,12953354292),(356,2361467000100808409132),(357,7969961830873889693832),(360,14363033724),(364,33539064520726),(366,224853684854790),(367,314463066144443769439700271108),(369,508960090381541455),(371,38083524775852071021019158),(372,633901773564549400448321781800),(373,891782549570248757),(375,139102583955577),(378,14295441480),(388,562985691509088288),(390,4575067281746565644332),(391,11419330890554277057800244530499336064894746533912),(392,1148550410493558977),(395,16173662248),(396,139100906020916),(397,309519165554809374606010613785),(400,131954347769896),(405,1153060604707446836),(418,1432213955031851062),(421,14295834777),(426,119989097708553379005005828),(427,563000536660869160),(429,8781659038184674590745),(430,15089819488502061203481),(433,1144019321397625006),(442,1135039063399112893),(443,572025875844210733),(445,31435650361178962618818585),(450,20771479616322655425964912011175411718),(455,1002769818758124531896023425049),(458,33550569479150072576270380),(459,8302034753247149367456),(461,972895731106128007),(464,2398355982997856133142),(473,1013428127752904905),(474,1148550411231813822),(475,117659958190103),(480,8302007728899800744069),(485,21104030014089462360109902238228889646),(487,9372026963314640625769),(492,6612323048313472869391211394301958),(497,4685981958661032509487),(498,9408911450314413629510),(500,4169432578455213776903),(501,2576175538527343797788370534998086),(503,76171182045771649582137396),(505,436900845800923153),(508,8892312547007516442757),(512,224306412503116),(518,227808171195767131973393907737),(525,423386198628032519),(527,130847722627097),(529,103366038814757),(534,69826370838587),(536,38388006963239394573197385),(538,1787976884513071108),(542,38388006963239394103189529),(543,5608368711287790272536),(545,4501410923036805791794),(547,572019280922140745),(572,1819489987813892140),(573,572017630178107414),(577,68010194893611054184792209),(579,123709689569481),(580,38386973832958182785490948),(586,4612194978517903646793),(587,222855504012178968679329153063),(588,594278926820349147665411408005),(589,9445746381770938777753),(590,38388006927186405009727496),(591,436896997912944672),(595,4464440855001540378631),(598,14351972260597132320786),(601,139646366220380),(605,14497259725),(612,563003286044237904),(614,270246217769164845),(617,1148555909662122156),(620,232759931426677612220204359705),(623,824228557106110504),(628,12952436760),(629,563017029201076269),(631,38386567995586860485615640),(634,999917878961684612),(640,1010196855490247782702537982030),(645,9408924968811891384480),(647,4132570624300272697388),(649,2576175530365655480172649411510297),(652,4464621033075992436809),(653,2576168110886775899977863313866796),(654,15052948532648913477649),(655,563017030140862524),(657,4686031508153813434415),(658,572025876515373109),(659,4686022496006152257583),(660,2287643987311497232388),(666,16980287540),(667,3542193743102302847003),(670,824250001341349928),(671,378322711275036678),(672,981903480318476494),(674,76775054659769705311027350),(677,1144052857911525531),(688,139098422173749),(689,51682885181459),(690,633902378027459203914215727257),(691,132507191689388),(692,1008912430208385040),(693,8855337975369738035254),(696,123709353992393),(700,25389729855899471699968023),(703,38388006891179600975142974),(706,1153061707440578750),(715,3542202753600629358668),(716,314474553079579449162203340806),(719,68727664648261),(728,21104030014091880470053096371689832492),(736,140203907358903),(737,9408924968811891458255),(739,9445818456958974992544),(740,5192853998652575074272923622055969),(742,2398355985748178935849),(743,3186787),(750,4611978786491718869033),(755,581671),(759,562985691106353184),(761,999917878961709188),(766,123155503390753),(767,387356301359243317),(774,9298239987019668201577),(782,4169324488765286457369),(794,1139528367697559616),(799,116004785676310),(800,309503447969474753250602401796),(804,563000534983155748),(807,4612194978516494032937),(810,37783433377475084505653256),(812,14698610901),(813,140203907621070),(814,131954818097257),(818,18135842874295424141959174),(819,1013432526134952140),(830,139100905914420),(831,108310284689493),(840,16174981192),(841,132506252402889),(844,56825564333197164900786201),(847,1139528365683712054),(850,508960090381033489),(851,67076048461901),(853,16980295801),(861,319785813670150151),(864,1144046810798473288),(865,9445872513899807907892),(866,314473343821889584590173306905),(874,38388006891177951707627582),(877,1139542110049198132),(878,72543445338214382550589494),(880,990911778010693765),(882,9372026972116706992274),(883,96768164405288),(886,215419098289421144135301373970),(894,38386863152493740528181252),(896,47834259382294),(901,38386973832958183658029081),(902,139104395993140),(906,136905372737752),(913,77077913330979720786182196),(917,213856219611140),(918,216055242866692),(919,11678285876),(920,218254266122244),(922,213858904293420),(923,222652312633348),(924,16979886132),(925,224851335888900),(926,1148533365982740652),(928,131949516365897),(929,391858251249393671),(930,1010193228048634083570570797104),(931,3285261),(933,116556353568855),(935,16174932166),(940,2535541387121316089153520501325848),(941,3837314620635906121735),(942,906210194089666828643250847785),(945,12617670708),(946,1080973869852581973),(952,3318049),(953,3350817),(955,508942496181952557),(956,3252517),(957,314456416978594864540265103366),(962,3252519),(963,1085490668988268628),(964,13153763368),(966,216057927548972),(967,68725852823612),(968,217707194990636),(970,222105241501740),(971,224854020571180),(973,4464440855001540362265),(975,3285297),(977,216060075294796),(978,15089819488501457166344),(982,13289054248),(984,864775246732394560),(990,34088551882759),(991,104465886970006),(993,3219781),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,217709342736460),(1006,14757823148216879308818),(1007,3252323),(1008,3342435),(1009,15053106176229332672544),(1010,17114734758),(1012,3219555),(1013,3309667),(1014,572004985794387993),(1017,3318109),(1020,16174669864),(1021,563017579560869933),(1024,17531453724441157293981700),(1025,29319845718424221232062489),(1026,3187055),(1027,117107787350068),(1028,15089819498398605377561),(1029,3285359),(1031,11946795060),(1032,7969952814326302613564),(1035,1085491218744549511),(1039,69825095983126),(1043,1085491218744549509),(1045,378348000042336260),(1047,4685909891720541552693),(1048,9224371956932157210771),(1049,257516917642947066071391289352),(1051,16174653492),(1052,9445818456957498409000),(1054,4686036001855554265096),(1055,10805780496),(1059,544997682218082321),(1060,71934923550165873067368456),(1064,968384431072026756),(1066,1139543211708678344),(1067,3837170492802037260324),(1078,21460388860219056772554770),(1079,314455812589526081664652034054),(1090,27203708975713413387976720),(1092,792728653314195496),(1094,8302025744948517314766),(1095,15101239449),(1096,17281444704722641977908873823422398468),(1097,11006353460),(1098,123709488275657),(1099,572008835561480214),(1100,118209782161448),(1101,69827377619015),(1103,120),(1104,4686036006252661162044),(1105,391853303446970375),(1106,572018181410316313),(1107,119988027666791615414214681),(1108,292768064666279959),(1109,314474552969038610054706028588),(1110,37783101264002721608179737),(1117,391835709717291015),(1132,14430150752),(1149,309514329740787404001386004512),(1155,38388006927186405009727526),(1156,1139543209829236788),(1157,16980385856),(1158,69827377741886),(1159,8265109729449125257241),(1162,158880638222340),(1163,110511187443849),(1166,1144046261177532617),(1167,16174653480),(1170,1139543212849528884),(1172,64685132308767069810556968),(1173,67624126308374),(1174,51682885394454),(1175,34088551882774),(1177,1013428127551529110),(1178,118211795427461),(1179,14295277608),(1180,9372026972116706992281),(1181,9408911456361258533036),(1182,1013427027100229785),(1183,13429792697192867651637),(1185,76775054691295452928295118),(1187,138544975421525),(1189,309518863101984545312187187204),(1190,391843407506776071),(1191,7121298999746925633681),(1192,8006751703236677795904),(1193,139105067008213),(1197,2292169805758535074499574320668720),(1198,123709756711113),(1201,4095438417333848432646),(1202,10805780544),(1203,572024226576769071),(1204,11006279731),(1206,139102651064521),(1207,968384431072002180),(1208,123705863905296),(1209,4685981960860726730799),(1210,572025876515356727),(1211,1153060609002799292),(1212,3320765255823988736044),(1214,15973408808),(1215,100617126215720),(1216,7969952822020266737724),(1217,123709823836373),(1219,14905478154053365456928),(1221,36574175367821401210085417),(1222,139102718173394),(1223,14832804046),(1225,15089679859869974413318),(1229,100617327526020),(1230,16980385985),(1232,9297843613625530097688),(1236,10805780576),(1238,1013427024415604872),(1239,69825498669118),(1240,51682885427219),(1241,572025878663061551),(1244,5172633483635729551042338633334918),(1245,572019281593229374),(1246,999917328266371222),(1247,68725651234869),(1251,100615582834820),(1254,572025876515315765),(1255,572010485164728400),(1256,119861063303365),(1257,9408924952861186793480),(1258,38387453349224908236980228),(1259,140754468700334),(1260,14905541237433698803765),(1261,9298113876332685008950),(1262,1343597),(1263,69827377725500),(1265,1144053407936053374),(1267,571992890495336480),(1268,1148535566146781318),(1269,571992890495352870),(1270,4686035998007666155573),(1271,12282372271),(1272,14295834788),(1273,76774611829776611520815157),(1274,972895730502008965),(1275,7896161326732369723446),(1276,563017027993190445),(1277,9445881521649154269392),(1278,4132570621552836050990),(1279,11073388584),(1280,4685909891719199383577),(1281,572008834085085222),(1282,633898146602546530435076145214),(1283,14295834736),(1285,84122438541352),(1286,11007057972),(1287,572010484829167686),(1288,824257148368265256),(1289,3320792278522472734724),(1290,138554572898500),(1292,76775681885097558814146695),(1293,117112082825309),(1294,118761685950660),(1296,103366643712052),(1297,32989040255012),(1298,38387527266823185864245252),(1299,572010484829143110),(1300,1134960438116098101),(1302,16980222116),(1304,7896161326732369788982),(1305,34088551882790),(1306,16980091054),(1307,1139532766281162899),(1310,508963937866719277),(1311,792724803009544232),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1318,53882311630898),(1319,1153054008711504032),(1320,1148535566146920488),(1321,17593863946245),(1322,562985690569449504),(1323,508960090381426720),(1326,4612122903329531928601),(1331,4575211414528975290444),(1333,4169401049959085973512),(1334,4169401049959085973529),(1337,30240126844950),(1339,508960090515644448),(1340,4169292949822187552793),(1341,4686036006802416959543),(1344,562979093835259945),(1346,13154230309),(1347,9445602263833211363488),(1354,391858252256043033),(1356,572010484828979255),(1357,1499188),(1361,572010484829003831),(1362,117106310848599),(1364,4132561614353581309996),(1365,14647106647829904506884),(1367,3837251556495415623705),(1368,3468379745206075965444),(1374,1135039063399170237),(1377,571992889958408224),(1379,12483657775),(1380,141304224686144),(1381,15053106167432971141196),(1387,563000536661000252),(1388,292764215503224854),(1391,69827377741871),(1392,572010484829126688),(1393,117112149426308),(1396,990895282383364229),(1406,328793011515498503),(1407,4132570614954423861292),(1409,508963937396793361),(1411,508960090515800137),(1417,999917878962200726),(1420,1139529467276443854),(1422,4464440867097980248089),(1423,563017031214342189),(1425,14295531653),(1426,14429905031),(1427,391851654649405462),(1428,4649007398023202455628),(1432,123709756711065),(1433,91267988725847),(1435,436884902009708561),(1439,136904298913985),(1447,123709756727497),(1449,118209782145156),(1450,4612122914325856264217),(1452,12953559214),(1457,3837359664329499680776),(1458,69827377872990),(1459,77380661380305078804144288),(1463,572004985593061401),(1464,50174590946586115720118320),(1465,118761551593565),(1467,4169432575156343218193),(1468,508942496181780497),(1473,104465887019183),(1480,1122439),(1482,544758604907153001020634963993),(1485,292766963879583761),(1490,563009333223759925),(1494,1080943079768596521),(1496,137999850397758),(1497,562985691106394148),(1502,1787969185918369801),(1506,69827377872958),(1508,1819489987679658030),(1509,1080973869852729385),(1511,8191327264458147291289),(1516,4169401060404647960601),(1517,3136320334185749331972),(1518,4169432588350818648072),(1519,468425493705203782),(1521,1787959290313760772),(1523,1837530776884428881),(1524,4021822604766240997454),(1527,508942496047636512),(1529,279253416822448153),(1530,4575283472122610548780),(1532,34088551653395),(1533,53332421550148),(1534,572010485097603104),(1535,3837341644433029365768),(1537,391851654649405465),(1538,1139543210366345404),(1540,4575080794195117850668),(1541,378330957209452548),(1544,69822679752751),(1547,1076490610653593680),(1549,328785314934104086),(1550,12953329680),(1552,2361457992901419450412),(1553,37782916774043436552929324),(1554,4648867771589467684908),(1559,69827176046639),(1568,123315045791160495952724012),(1570,68725651284027),(1572,14430052518),(1573,571987392802971689),(1576,4464472393944773500953),(1577,218258762801158),(1579,69825297129531),(1582,15973671113),(1584,120960709206212),(1587,572024229395554336),(1588,572025876515348512),(1591,247720521641435143),(1592,57177356419077),(1594,118211795820694),(1595,122604070346814),(1598,572024229395554366),(1600,69826370822199),(1602,4685909891720541560857),(1605,1819489987478298665),(1609,4648863265240792809516),(1613,1139540462862303419),(1615,563012081533165641),(1619,132507191951564),(1621,1153060609002537147),(1622,123709353918617),(1623,1824027674583752780),(1624,1783495277937418316),(1627,77078245336349749439611014),(1628,563003286044188704),(1632,130300651741276),(1636,508942496047505425),(1637,563017030140936269),(1640,8191327264457543311495),(1641,1144046262788145329),(1646,9799016580),(1648,4612194969170645196841),(1650,563017030878896181),(1652,3837283095438514397189),(1654,8302034751048126169233),(1655,15101255893),(1657,14942295096402295554124),(1660,118757994471559),(1662,58337681405931213307429009),(1665,222656809082886),(1668,892997),(1673,572019281391935567),(1674,1842020078028251140),(1677,224855832338438),(1678,123709823819977),(1680,563003285842878496),(1681,563000535318634528),(1682,572025878663061566),(1691,17114456265),(1693,1153061709118578910),(1698,3579060193706555678737),(1702,1153060609606721729),(1705,4169401060405856100425),(1706,67625804152854),(1707,1787953244006555652),(1708,572024230469156911),(1709,118761685926095),(1711,972895731106570390),(1712,21103786568223535939442643953273323524),(1716,572025878461554743),(1718,549493036112338997),(1720,123709555384525),(1721,136905372737751),(1722,16980517028),(1723,4686035998007800373303),(1726,7969961826475842797703),(1727,4686036006805034360880),(1729,77380661380312225092722871),(1730,15101239497),(1731,216057591832582),(1732,14905541230836763238432),(1733,9372080965826292457557),(1737,138554573168781),(1739,571992890830938160),(1742,571992890495352854),(1743,571992890495377430),(1744,4685864843627626668057),(1745,9371513496330056687701),(1746,4169459613796873543697),(1748,118210990121107),(1752,37783101318059662709833774),(1756,572010484829118496),(1761,28412966872745219692101636),(1767,563003284903239712),(1768,314474552489423269086462836808),(1769,8302025743848535490655),(1770,14905541237437054328885),(1773,423386197419933718),(1774,139100905013300),(1775,31434469625427112065499144),(1776,16174997711),(1777,38386715538020300621275180),(1779,16174915780),(1788,2535578531971291479010751478612009),(1791,563017029805056045),(1792,132506252222647),(1795,13503588686185794093134),(1796,563000534513369133),(1797,391858251249369095),(1798,13503588680687027904590),(1803,14430150857),(1806,436896997912944662),(1807,9445746381771072995481),(1808,17114800353),(1810,572025879535558743),(1816,4612194960923569856553),(1817,314474552489441285133971152949),(1822,1148550410493608136),(1823,139654084280486),(1824,8322211925),(1825,328784215422476295),(1826,508960089911697440),(1828,727940177163600655280634904581),(1829,4361238031037185552546585131614233),(1831,1824000734870953990),(1838,1837521980522930254),(1841,4132561604457372418052),(1842,436900846203306001),(1844,936859236566179975),(1847,47833453633555),(1848,33539064520742),(1849,544757996422807953489852440646),(1850,549493036447866899),(1854,4649011904371877331020),(1857,972895730972303493),(1858,47832447107091),(1859,563017029335531597),(1860,1013430327178879126),(1861,1144030862040801305),(1862,123709286195287),(1866,139652338819167),(1867,819724955532304406),(1868,9371959417022582866041),(1870,391843407640846340),(1872,9445818456959444689056),(1873,53332421533776),(1874,508963937866604583),(1875,307043285955930541509908742220),(1879,123709421158521),(1883,123709689569425),(1884,53332622811168),(1885,123708011634800),(1887,1697280620208058318852),(1889,563003285440143392),(1891,963887429252202568),(1894,14905261978522136944672),(1895,3837359664329499680836),(1900,8302007728900136337558),(1904,999917329071923353),(1905,3542193746401240399948),(1906,314474553042920158092220284972),(1909,4686022496006420889679),(1910,572004986935435337),(1914,234200376306352132),(1915,1783478785128718412),(1916,1648379043718479921),(1917,27203708975713965157310508),(1918,14462495079258269073414),(1920,391847256133115929),(1921,15973531687),(1923,963883583378350217),(1924,1949831),(1929,2878016373705731522564),(1933,4685756755037546512428),(1935,3837359656632179826705),(1937,38386973868998523199995908),(1938,436884902143983641),(1940,68726725238869),(1941,3837251556495415607321),(1944,69827377856572),(1945,4685981954812607651913),(1947,17531453733450004876681220),(1948,68723436593188),(1949,1787976336301154310),(1953,3837359658831538552840),(1955,4685981958660092977200),(1956,3837283095438514528281),(1957,3837206520499544596488),(1959,508942496182009897),(1960,68726725271643),(1963,68726724976693),(1965,314470926228392185669124931588),(1967,563012080190865453),(1969,508967238012370989),(1972,20937105661722705870220209271324483606),(1973,391843405828792327),(1974,2140029502325107515398),(1975,4575283472122610491436),(1977,4612235519711716900941),(1980,1819524072808636460),(1987,8154032899861215109193),(1998,38387896246746154290192452),(1999,3837242549296160636935),(2000,98531291572679967443910697),(2002,319784162456428548),(2003,98531291608713162979352644),(2004,468412297619251205),(2006,572010485164662857),(2009,27808430148951558582378502),(2013,572025877991931983),(2014,118209782268051),(2015,120960574890131),(2016,3837206520499544596516),(2020,508963937866588197),(2021,1013431426824708302),(2024,15101305038),(2025,139101174472756),(2026,88255421988844984502124548),(2028,97926828689894800309157892),(2036,120960709206149),(2040,12953329760),(2041,990910129816879238),(2044,572024230267854903),(2046,87045352525140980528250889),(2048,4685909879623900274705),(2051,2140065532221906542598),(2053,68726725025851),(2057,4169459609948582707241),(2065,57177826205701),(2068,4169450606598088564777),(2070,17114734790),(2071,69825297080375),(2073,423386197420032007),(2074,13490380935),(2075,17114259631),(2085,15101304956),(2091,16980295892),(2092,119860794851527),(2096,4169459613796068098093),(2097,9408708775686329204896),(2098,4649079449018291306540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2603198 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c074802f10f9 0x24432086ba805f 0x277c1bb843107d6 0x11c41c580948173) (w 0x43c44040959e3e 0x135c2ff8333012a 0x39c05c80e901be 0x18dc0748c4b01be)) (q (w 0x20c02b80cb005e 0x404a013c875004e 0x3e72017c61b047e 0x5d455487c70726) (w 0x3d5c49f8f391036 0x154c2ad868703b6 0x25610a8afe80af 0x233205cc5070d01))) (q (q (w 0x238a065c8c70ab2 0x217a076c8fd0ab2 0x362c473410d9342 0x6e00d8392821f) (w 0x53e2ce85a11119 0xefc0078cd30dcd 0x1eb45928fbd0bc2 0xe346744171834e)) (q (w 0x142438d819c82fb 0x8647528220831f 0xc143c841958682 0xdc1ee419d85fa) (w 0x14144998ed88353 0x7261dc83c08377 0x3a0e5ca0b0255 0x53a0fec8171d06)))) (q (q (q (w 0x20ea0a7c5a11f96 0x152a106c301166e 0x18cc494421581aa 0x69c71f85e103c2) (w 0x2e0c0c2899a8433 0x40d471f835104ba 0x2b7c1644185834e 0x3bda110c593121a)) (q (w 0x1002111c5b304fe 0x3e420d82dd1c3a 0x3e41418f68844b 0x8be0a68c1a8457) (w 0x1a1c4ef8be90d5d 0x26c48178800847b 0x1844050424d9bb6 0x284429e40a18c1e))) (q (q (w 0x14a2129c1a7059e 0x9bc56b425d886a 0x9be2ac80e70602 0x8d2081c1031415) (w 0x101c37089c70412 0x8d6656851502ba 0x75c2ea82670c29 0x11bc0a68ae084cf)) (q (w 0x9e62a989be84e7 0x355407080f70e61 0x26fc3c88db10d5a 0x9fe2c4831b0b66) (w 0x20ea149c11909cd 0x373c200406980d2 0x22ec06d877a852b 0x345414a429b829a))))) (q (q (q (q (w 0x348411780e1093e 0x18a46c1422f829a 0x9f477d4295876a 0x28dc7f9429d857e) (w 0xefc1e184ed044e 0x16044eb81a30bca 0xf1c33c852b1102 0x12bc4c6429f913e)) (q (w 0x2f7408e8a56859b 0x153c16688fd0c1a 0x12bc50e84cf0712 0x254c6a642cd878e) (w 0x23da167c8c511de 0x227c16684cf0b02 0x356c58c42cd895e 0xb3c25782cd10d2))) (q (q (w 0x57c050429f853e 0x19dc06a8143027e 0x16047f485d50d6e 0x1c7439282b3064e) (w 0x5bc257889f0cf2 0x3cc2050c8791446 0x2af40a140d593ba 0x1754265839f1b26)) (q (w 0xacc25782150bae 0x14ac3518a2302de 0x50e44f83c70cf2 0x356a0afc0d510d5) (w 0x1543324215895e 0x23c42f58bdd06ee 0x20441c4821511d6 0x227c1418a2302de)))) (q (q (q (w 0xb3410a88e8859b 0x50c408865913a2 0xa7c511816f02be 0x3e1c47b40a18142) (w 0x260426788fd120a 0xdc3a18d550942 0x14ac16082171d7e 0x135c2b080f91e02)) (q (w 0x5c1e386790142 0x227c14180db1446 0x1cc40d482c08287 0xd043c88be3177a) (w 0xa0c060846f03f2 0x2840af843e8183 0x227c511816f097a 0x28f406040a18286))) (q (q (w 0x17ac06d80e108de 0x50e44f887d0183 0x220a0afc0371fb1 0x8ea0a1c87b0286) (w 0x6520d4c7911eda 0x214a0cac283043e 0x1222050c0a10286 0x288c46f88e7002e)) (q (w 0x304475414381ca 0x227c1e380830e16 0xf1c04181431d16 0x30643d80a1113e) (w 0x217c001802710c1 0x28406080b510c6 0x6a2050c3c7113e 0x7ac109833515fa)))))) (q (q (q (q (q (w 0x3841b98a2306de 0x50e3de8f6c8183 0xcec52389e71822 0x7ec0d441eb829a) (w 0xbe40f588ff15fa 0x53407080c105fe 0x3a9429d895a8183 0x3db42918c1103ca)) (q (w 0x1ef43bb88a905f2 0x36746d08a47139a 0x23cc47c85eb0676 0x30644f82830182) (w 0x291c0ca87bd0155 0x21ac237833b0066 0x30405a886510c6 0xce44f83c70142))) (q (q (w 0x24bc0998be30ec1 0x40bc19f82e10b16 0x36c51180170d1e 0x3d0c65840a18506) (w 0x7b483040ab97c6 0x52c12a8744816b 0x36c5de8f4317ba 0x1e644d789bb0fae)) (q (w 0x1e543cb87350592 0x137c45e40c18f22 0x12b2099c5610b1e 0x1dd42e7866f1d46) (w 0x5c06d819582ee 0x1a3c14280e5054a 0x1b4a0f2c46f0182 0x13620f5c6190b22)))) (q (q (q (w 0x3ccc09984c90ab6 0x1a3c0f581e50b1e 0x2f72060c46f0182 0x1a1c33280551ede) (w 0x14642c585910cd6 0x30430d83e30a4e 0x295a060c46f113e 0xf74200811d17be)) (q (w 0x1f341a183b1135e 0x11bc396873b0f6a 0x8562c08b9483cb 0x86445a421f9102) (w 0x87c041423b918a 0x87e1e3889f0476 0x1541ee8035023e 0x38458f813303ca))) (q (q (w 0x3f2406d82a50cd6 0x76c0ec8f630c32 0xb22060c46f0182 0x7663438bc50a4e) (w 0x2ef4326879d04a9 0x34c7a1841900c6 0x4cc10f846f14ae 0x36c072846f147a)) (q (w 0x18e30c861b0182 0x2ef44d7865512f1 0x1a1c17e819d0592 0x28f430d861900c6) (w 0x18e06d846f0182 0x32bc3e584151f4d 0xf8c3d387af0b22 0x28f40998c090616))))) (q (q (q (q (w 0x146421681d908de 0x11bc0608a3d00c6 0x18e019887d113e 0x2324060c1710431) (w 0x18c1e385eb0ad6 0x3e9a019c89f0066 0x942c887d30826 0x2f641398a771b12)) (q (w 0x1d0443e814d08de 0x21ec441889f0066 0x2ac53b402590a6 0xce03385f11836) (w 0x29da031c0a1033d 0x2ae23785f11c96 0x3942c5859114cd 0x17c453b8a571e86))) (q (q (w 0x852069c067113e 0x227c2f880d308de 0x9e013887681a7 0x227c2f883c701a6) (w 0x94440856110f2 0x4ce0708a1281a7 0x19545ee8b070aa6 0x226c34385f100ce)) (q (w 0x4ca0ecc89f14da 0x195444d81d90b16 0x29b406986870236 0x9403385f117ba) (w 0x21ec43e8883113e 0x1cdc0af81c2804b 0x1ac43ca82a30f8e 0x34e44f85f1137e)))) (q (q (q (w 0x46e11f8f4b1ab1 0x3ce2012c02510a5 0x1f3c3ca8fa70036 0x32bc2c785590f8a) (w 0x373c53b85bf1962 0x114177401b88de 0x94440889f0016 0x36c11188788267)) (q (w 0x373c53b8a57076e 0x227c01280450266 0x3e4704813a82bf 0x11bc2f5828303f2) (w 0x4ee44f89bf029a 0x2c1c2a9855b0449 0x21e4438813b0b66 0x9402286cb02be))) (q (q (w 0x21e209dc133113e 0x21ca0afc89f008a 0x1140af80cd008e 0x227c09983c7004a) (w 0x26fa023c87d0276 0x262c0cf413b96e6 0x22d20afc46f113e 0x227c2f8815f0146)) (q (w 0xacc051887882bf 0xe24099813b02be 0x2c25e86cb17ba 0x19e401280450a56) (w 0x11c2f883c700ce 0x60a012c87d113e 0x26fc7048791184a 0x361c77e40478506))))))) (q (q (q (q (q (q (w 0x28e14180f915fa 0x117c23384a91cf9 0x21b41ee8a9509ce 0x36c08e8a73042e) (w 0x227c2f580f91e02 0x96012887a8267 0x38406d891502ad 0x117c628413b9146)) (q (w 0x94429415f8752 0x17e4121864c804b 0x16cc77b89bf1c12 0x1db40a880511562) (w 0x11bc141815506aa 0xb9c1878a2280a3 0x81407d870109ca 0x33841418155017e))) (q (q (w 0x354a0c1c89f08de 0x17e43d1419f8aa6 0x1da4402876b0eba 0xfec1d4801483b3) (w 0x563b587c303b2 0x7664be8c170ba5 0x5b40edccef10f1 0x65c43741e5804a)) (q (w 0x46453982bf026a 0x4d614180e101b6 0x157c0e182a11499 0x1cc43f98fd9006e) (w 0x1e443ca87c50fbe 0x36c033889f0bd6 0x19c32a8b1f01a6 0x7e606d889f0bd6)))) (q (q (q (w 0x324c3b88e3102ad 0x392439842058f2a 0x158444042158f0a 0x227c02e88828433) (w 0x85210fc1e5078e 0x17ac00187c504ee 0x19c06d80e1113e 0x1f6c55583da842b)) (q (w 0x3dc2cc42239426 0x1a1c58f881f0442 0xc32a8222844b 0x28a11dc89f0bd6) (w 0x17e405e40a38266 0x8ec111868b08ce 0x57c03385eb0006 0x2a9400540bd913e))) (q (q (w 0x4ce44f81e5043e 0x36945bc82ff0139 0x227c2f581491992 0x52606b8870813b) (w 0x11cc5bb838903b1 0x9a444441d99086 0x340a084b10e7a 0x27a481b862f1e0e)) (q (w 0x69c49b897d0f5a 0x16bc05181488283 0x28c43841498d96 0x22bc04e88408447) (w 0x227c2f581d88477 0x76404e883a83b3 0x1b2c0a480a30476 0x1b2c111409d8b5e))))) (q (q (q (q (w 0xf1c04e81410b5e 0x87c00584d7004a 0x1f82005c89f03ca 0x1e3c271866f1a2a) (w 0xa8405e86890952 0x38444f879b0546 0x4ec08f409d81b6 0xd12051c06701f2)) (q (w 0x14dc10a82e10f6e 0x7e406982fd050a 0xc05e83fd0d12 0x3840af80670bd6) (w 0x28c11f824901b6 0x227c04e824f04a2 0x1b2c01285af0016 0x21f409981e5043e))) (q (q (w 0x24342878bc48017 0x11a41eb40258592 0x24fa04ec59f02ae 0x22c16e89bf103a) (w 0x10641c7408b9146 0x277c24e8f311ef2 0x214a051c3010a4a 0x207c221400b8016)) (q (w 0x5d416f84ab01f6 0xa0c7988a230bf2 0xa8c15540bd8d0e 0x2f622380bd113e) (w 0x227c470808311bd 0x3ee074889e81a7 0x3a443c413390f2 0x22d402288be8277)))) (q (q (q (w 0x52600e88728283 0x2c6f087f901e1 0xba2078c8791102 0x23ba0ecc70f10aa) (w 0x2cca0f2c905008a 0x86407841f9834e 0x70c2f38b1c81e3 0x35d42e9816f0712)) (q (w 0x227c03385f10c06 0x3c644080f10016 0x22aa10ac0e11449 0x319c703861f0b16) (w 0x65210cc6871b9e 0x277c07080db0b6e 0xddc14186871446 0x1f741ff8e0c832b))) (q (q (w 0x1f7c33780db0fb2 0x65417e819d03be 0xa0c07f88210432 0x3fe343896706ee) (w 0x86457e8d871041 0x656343896706ee 0x34a07fc4bd01fd 0x21ec1e380ff01ca)) (q (w 0x3fe005863701e2 0x77e4118cb11c0d 0x21e207fc0ff10e1 0x3fc43d81ef0292) (w 0x65207fc0f10016 0x2c31b8871026a 0x4d643d80ff01e2 0x1a1c61781bd0389)))))) (q (q (q (q (q (w 0x26fc0b080568293 0x52424e81ef004a 0x58644f85f100ce 0x3ce47ab816f13b9) (w 0x19c0a4849d004a 0x9631b889f0be2 0x3c4159816110f5 0x3fc09a800b0c6e)) (q (w 0x1c6c7f885c681ff 0x27340b685af10e6 0x21e400580f101fe 0x3804439413590e2) (w 0x4d407f800b02c3 0x277c2a78982826b 0x21e407288770602 0x3fe07f80f1026a))) (q (q (w 0x91c3b880550139 0x1cdc721886d0b2a 0x207c539821513b2 0x3c044b380e101b6) (w 0x1a1c385837701f2 0x3c4005863710e2 0x7e443d409d81fe 0x26fa09ac09d01fe)) (q (w 0x4d20cacf5717d2 0x276005809d02c2 0x27431b808b0049 0x9600580ff01e2) (w 0x8f2045c1ef10f5 0x464336881f1dda 0xe3c7bc85ef010e 0xc044ef84190a4a)))) (q (q (q (w 0x22c2d7868719ca 0x3c407f802501ca 0x233c02288c4804b 0x170400e88f0813b) (w 0x3fe0128132803b 0x4d6474804511f1 0x107a0b0c0251105 0x25f443841bd8c46)) (q (w 0x2c0b08623037a 0xc44439416181fe 0x3fc26b83c71106 0x377a0dec00b004a) (w 0x142c71e406d80da 0x51c44180130aea 0x6f4117887b00da 0x135c0b085f100ce))) (q (q (w 0xf1c078802501fe 0x2e44f800b0c6e 0x22ca012c2fd0141 0x1a7c45e406d9c02) (w 0x3c63ee866e8143 0x365a005c00b10a5 0xafa07fc2ff099a 0xa0c19f8f390af2)) (q (w 0x1ef40e8853e82c3 0xc0419d8d9f1446 0x1a1c2758a26837b 0x17c402b89be83a3) (w 0x1dac7fe4057913e 0x23ec57f878d16c6 0x26cc2c78e2500ae 0x15e44f85f10006))))) (q (q (q (q (w 0x12042c2829502f1 0x291a10ac7031c7a 0x3a0a1c33b0286 0x399210cc9371f7e) (w 0x87e5e48979195e 0x88e475804511fd 0x8be43a896d02d9 0x263a11dd0350431)) (q (w 0x2d4a11ec23b1a6e 0x31d427f82cb0102 0x90e2b088788103 0x90c440800b045d) (w 0x4c4f1422f9102 0x91e48788d48487 0xe2128c89510ed 0xe603d800f00e2))) (q (q (w 0x26bc15385b11489 0x21e2038cbc5121a 0x3d453981911892 0x259c01283770352) (w 0x8bc07088750d0e 0x204438407b8016 0x21dc005887510f2 0x3ce203dc0e500f6)) (q (w 0x89416487db1aae 0x1a1c6658b1f03d6 0x26cc2c7890d01c2 0x226c1498db88103) (w 0x9e402742258b1e 0x332c040822513fa 0x163c4d98e25121a 0x8bc343807b0e16)))) (q (q (q (w 0x2372027c22f03de 0x6a203dc8d3008a 0x4ea040cc250f7a 0x11a0f7c89f009e) (w 0x3dac819811f0b66 0x36c53982171d7e 0xa0c78080f901c2 0x220c11e887084ab)) (q (w 0x7bc12a887504d3 0x956005822f009e 0x954139c01311cd 0x95644f804f01ca) (w 0xcd406d80cd0099 0x17bc52e830101c2 0x334052404d829a 0x13c0f78255009a))) (q (q (w 0x82c43e404d845e 0x2962ad8aca809f 0x37fa066c69110f9 0x94443c41ef8ff6) (w 0x134005887510f6 0x2254123425181ca 0x231c0c288b6848f 0x304458425591aa)) (q (w 0x9de36586371182 0x8ee43885750475 0x23e445b823d0025 0x22c211ec89f11aa) (w 0x35e46088dd01ae 0x9e64608ebb1161 0x36c4522854f0431 0x207c0d485950052)))))))) (q (q (q (q (q (q (q (w 0x3e44b3833f0dfa 0x235412a88e11e02 0x1b2c31b80e101ca 0x227a10cc687163e) (w 0x51c2a7839700ba 0xb46d8811f148a 0x29cc0d485870b2a 0xcfc43b86fd103e)) (q (w 0x2c7c78080f912ce 0x6144fb41a98d0e 0x6a413b823b1186 0x227c26b86cb0432) (w 0x13412880e101ca 0x6a631b800b045e 0x5dc2fc8cf30ef9 0x2c7c1158a230d5e))) (q (q (w 0x11c70585330cd2 0x3e453982171d7e 0x35a0bbc2831e02 0x9cc0bb823d04d2) (w 0x39444f86370352 0x13412880db01c2 0x20e206bc00b045e 0x23403b88c10e36)) (q (w 0xacc78088770666 0x281c13c408d81ca 0x5dc03688c282ef 0x55a036c87d10f6) (w 0x1dcc04982570162 0x1fc43fa87470f3e 0x65420c84370abe 0x21c11580810d5e)))) (q (q (q (w 0x47c299866909ce 0xc40238e0b006e 0x29cc10b8ebf005a 0xa0c78080f9011a) (w 0x36c06b887d00da 0x8bc00580e501c2 0x1402016c251009a 0x3dc1d7403185ba)) (q (w 0x164c254881f09c2 0x3942af404787fe 0x17e43e987f3008e 0xc044ef8f311baa) (w 0x1c6c2827280db 0x21ec43a889f0103 0x153c68e406d80da 0x21dc043c30113be))) (q (q (w 0x22c43a889f000e 0x21c40278882811b 0x3c0419980ae809f 0x21d4027888310fa) (w 0x23e412288f2809f 0x227c046804f11aa 0x8bc026802d00da 0x225443c402d8016)) (q (w 0xb60168250809b 0x21d2027c0131105 0x672026c00b009a 0x1340b6406d914e) (w 0x2361648070809b 0x24e79c8a851ead 0x14c5b28f731e45 0x24c04681490c36))))) (q (q (q (q (w 0x2c7c2f688e90732 0x281c70b8687113e 0x22e04580e101b6 0x96031802500d9) (w 0x312c012824711d1 0xb40b6808b06ee 0x136026822f0016 0x9662583770049)) (q (w 0x136005804d10e9 0xa8c11f8fc11ab1 0x10cc4ef8a451b62 0x24c204854f0442) (w 0x21c1cc895d1a3a 0x281c2f68b1f0ae2 0x8b2031c89f0d0e 0x3c046258377067e))) (q (q (w 0x3a3444f406380c6 0x2fbc08e80a280db 0x21e44f85ed0602 0x22e2ca8d131f75) (w 0x55a031c06300d9 0x3cc445d82a300c2 0x1e446d887690e62 0x1a1c58f85ed0e6a)) (q (w 0x36c070889f0116 0x14c018406d810e 0x884036811b0c36 0x13403188748063) (w 0x14e005822f005a 0x18e072878711e5 0x77c4fe87cf008d 0x38942c782251996)))) (q (q (q (w 0x11e03186871366 0x17b41cc80930061 0x23840458687163e 0xc644f808700de) (w 0x3e40d986d10499 0x17b407080311e02 0x1a1c44f8047163e 0xe1431e8f9e8063)) (q (w 0x4747ab827d09ce 0x9404685630232 0x26cc712858f0536 0x2c7c2f680310636) (w 0x227c023808b0d0e 0x2c026805310ea 0x4ec012c02d045e 0x19ac58f4031913e))) (q (q (w 0x20401840479502 0x2c43a889f004a 0x227c0098e8a809b 0x14c00580cc80a7) (w 0x85c1024063804a 0xe6408e8093038a 0x2e6c5f78f4f115a 0x17b4180824f0056)) (q (w 0x227c0128053008e 0xae117802d00c6 0x24b201cc2c50071 0xa9432481190b66) (w 0x1b40b789f080db 0x14c031887b0636 0xb40188025009a 0x163413f4053845e)))))) (q (q (q (q (q (w 0x8fc803803709ce 0x46408e81c70386 0x17b418d80db0546 0x14c023822b05fa) (w 0x18c44f802b10f6 0xb40188025009a 0x214c0058875045e 0x96720843e8017)) (q (w 0x247437284b70765 0x209c1e2402b8a0a 0x23ac12989c7020e 0x1eb444c845310f6) (w 0x2a016c00b12fa 0x27ec69d4031911e 0x3c6b880ba809b 0x247c25781e70736))) (q (q (w 0x1fe46f08509126e 0x387c1b1849a80a7 0x21ca031c2750e36 0x1143fc8063139a) (w 0x374a036c00b113e 0x185c20486d9091a 0x1784744815d1fa2 0x291c6cf819101de)) (q (w 0x23340f288bd0676 0x1fe4029806303b2 0x142444f80451bc2 0x185c64040538016) (w 0x1ef40c8808f0bc2 0x18e19d80ff148e 0x22e447e899d1192 0x227c02280530446)))) (q (q (q (w 0x2067e8883080a7 0x21e09481050261 0x2c08089cd10e1 0x2360c7800a8117) (w 0x69c0858fbd0395 0x132047c00b0a12 0x21f2026c4810b4a 0x1b4457408b8116)) (q (w 0x23443e406d9192 0x97c029808b00da 0x220c43c800b005a 0xb644f8879008a) (w 0x114031808f10e1 0x21c0054053913e 0x1424439816900c7 0xb431b80530016))) (q (q (w 0x21ec43c80fb10f2 0x14e1058882805b 0x114c78389ef03a9 0x69c4be87ad1c7e) (w 0x21e02e88b880db 0x196a018c03110f5 0x1b2026c703009a 0xc443b406d94a2)) (q (w 0x227c016887b000e 0x3c0688540805b 0x140c2578d5b0736 0x2c49b88790063) (w 0x21c4029806c8117 0x21c2029c08b09ae 0x22c016805303f2 0x1d62029c00b0696))))) (q (q (q (q (w 0x12f4440800b022e 0x227c02d802d00a6 0xa92036c89f0276 0x22e00581170a7e) (w 0x3a54046c5031625 0x50c10d86d90b0e 0x27ac3de808b05f2 0x2c49780ef01fe)) (q (w 0x1b2c14184bd005a 0x14e03680530676 0x18e43c850300c5 0x1b644f8aa50265) (w 0x17ac02883550481 0x227c016800b022e 0xa0c07e808a80a3 0x2c08b8dc2811f))) (q (q (w 0x28e14182a5002e 0x3bdc1a3855b137d 0x24bc53982170146 0x5c1aa87b7011e) (w 0xa0c0058117054a 0x17ac0aa4017805a 0x14644f802d00a2 0xf7a057c05310e5)) (q (w 0x220a058c47100b2 0x2ee13a83870e0a 0x2ec43e805110e9 0x4cc00b82f702b6) (w 0x2bc03684bd00a6 0x5e005834b0016 0x5c4678a51115d 0x220a028c4d700a6)))) (q (q (q (w 0x5c0288871034a 0x146005834b0016 0x69400e817111e1 0x5c0288141013a) (w 0x5e029800b113e 0x273c1eb889b0149 0x23ec0a8847100b2 0x1dc43cb800b022e)) (q (w 0x40bc1bb89b30f2a 0x4a200ec0190b1e 0x376c077801d12a2 0x6747b68965000a) (w 0x23344d983770146 0x40cc02d84bd0016 0xb42c7902f0506 0x9d438e401d913e))) (q (q (w 0xccc17b837d0702 0x19e448680a302b6 0x227c2c786cb0b5e 0x7444080518016) (w 0xb400b8053097a 0x22ba00ec89f00b6 0xb400b858f09be 0x21c2029c053003a)) (q (w 0x40c4bf4059803a 0x2c13a805904a6 0x21c44f405980a6 0x5c36580590182) (w 0x2c1a58053003a 0x56c031800a802f 0x5e00580af002e 0x35dc46182b71181))))))) (q (q (q (q (q (q (w 0x21e444f801313e6 0x34a00ec017005a 0x278c19d8a9909de 0x45c00e88810c6a) (w 0xb42d780130016 0x233a00ec89f002e 0xa0c00988e704de 0x1a9c6e84053913e)) (q (w 0x230c46284a3018e 0x14e0298687139a 0x16644f801313e5 0x37c3a180e71e25) (w 0x230c46284a3141e 0x16434389cd03d6 0x13bc46f405380a6 0x18d44f1833b1532))) (q (q (w 0x741e380531102 0x4c016800b022e 0x20a00ec89f002e 0x2c00e805384be) (w 0x7644f8017005a 0x16600b804f113d 0x1448178ee51485 0x1a8c016858f1c4a)) (q (w 0x21e4343896706ee 0x18dc1688059003a 0x1d940284063802e 0x1a8c00e889f005a) (w 0xb44031805910f2 0x1e0c0ff4059802e 0x56c073872d024a 0x23c4251874301be)))) (q (q (q (w 0x74141801311ce 0x164044889f002e 0x39c04840598016 0x14444b80fd0ab2) (w 0xddc351801d0b1e 0x164016868712ce 0x14c00b82d110f2 0x227c00b802d0016)) (q (w 0x278c51488ce803b 0x14644f801311ce 0x137c45789ed1165 0xb42c78017003a) (w 0x21e4016801700a2 0x3c1a028c01705a2 0x1eb44be82070c4a 0x61202cc1a7079e))) (q (q (w 0x1640448063840e 0x23c445f8003034e 0x227c00b801311ce 0x1660058051003a) (w 0x22c44ed8f330861 0x163c00e84df1166 0x5c440802d00b2 0x94c081820680db)) (q (w 0x22cc0d3805d11c6 0x14400e8017113e 0x1b202ec0590016 0x18a02ec05d0226) (w 0x227c00b8013034e 0x22ca031c00b0112 0xb402e8063105e 0x164028801d002e))))) (q (q (q (q (w 0xb400b805310f2 0x126200bc00b113e 0x267443d401d816e 0x4ac005402d9102) (w 0x4ec74b887280a3 0x227c26b805101de 0x14403f885080a3 0x400441f40518016)) (q (w 0x20fa029c0170016 0x161c02988b107e6 0x14e005808d0252 0x21cc02980ef1d2d) (w 0x14444f802700a2 0x14644f84d70276 0x2643c88c5311c1 0xcec0cb85cd05f2))) (q (q (w 0x231c07f8a471896 0x135c00588b7026a 0x9a029c89f002e 0x14402cc5030a1a) (w 0x14644f800b00a6 0x227c02286590b59 0x3b8408584af1abe 0xfda029c0510016)) (q (w 0xeec02ec5450896 0x227c022807519a2 0x87a031c00b0216 0x20ec59b8eb905fe) (w 0x20fa036c0171586 0x51c03680758152 0x364007807f024e 0x16b462b852f0a8e)))) (q (q (q (w 0x1145e78d5f0b0e 0x18c44f800b0216 0xfe443e406d80a2 0x1d400b883b02ce) (w 0x12dc48b800f024e 0x42c031806d096a 0x9c43980510016 0x3ec43d889f00a6)) (q (w 0x14402c800a80a3 0x4ea028c87b113e 0x135c09480ef1d2e 0x1440ae8509113e) (w 0x142409440538016 0x2c085815d00b3 0x146439805100a6 0x1ec45883c305d5))) (q (q (w 0x17c426b800b0a1a 0x13e2029c89f002e 0x227c02283bb00ba 0x18e5c8800b0212) (w 0x5c0318a191795 0x2c084889f008a 0x14c096815d00c7 0x14e00581091722)) (q (w 0x1442f889f510e9 0x25ba036c89f002e 0x1fe005807580fe 0x5c44f85f110ea) (w 0x1b44b788748107 0x227c02985f10106 0x14e0058051002e 0x2342036c1c912dd)))))) (q (q (q (q (q (w 0x143403d88b109de 0x2c08b80530a06 0x5c02885f109ae 0x1744de4053913e) (w 0x2c031807f0772 0x35f202ec89f008a 0x42c0dd806d1722 0x2c085805d0016)) (q (w 0x14400b889f01e6 0x143443a405380a6 0x1442f8800b00a6 0x146439889f002e) (w 0x13d42a2845718b9 0xee428680090212 0x36a44fa800e8013 0x114286800900ea))) (q (q (w 0x14e005889f0013 0x2c6d4850d03f9 0x143449c8b4f090e 0x14c005889f008a) (w 0x14c013889e80a7 0x357c4a1808c804f 0x44202ec503095e 0x172031c00b0a06)) (q (w 0x18c005889f008a 0x2c28184af0736 0x3a240a740458b5e 0x2c281808d10f6) (w 0x12bc1cd8111008a 0x9c022c00b0a06 0xb6028802d004f 0x21ec028818f10f9)))) (q (q (q (w 0x21da02ec00b004e 0x12946f14045808a 0x1cdc3ef83e91ada 0x37c19f89d90f22) (w 0x135c43a8c9f0bfe 0x39c02e81bf00a6 0x1a1c00b8c4b008a 0x227c26b813b005a)) (q (w 0x9c43d402d90e2 0x9c0b48058804f 0x2c016810b00a2 0x17c40298874804f) (w 0x9e44f8017004e 0x9c44f8aa510f1 0x21e46bb8872805b 0x45c0de88c4808b))) (q (q (w 0x112028c0270016 0xf7a022c02d004e 0x2e942088fa1082a 0xa740da81b709ca) (w 0x1634539882b014a 0x14fc0ba87970fa6 0xce419a84790146 0x45c2ee83011766)) (q (w 0xa0c4a681bf0016 0x1140998873002e 0x292022c4bd005a 0x289c7dd80351326) (w 0x37e43368287125a 0x332c19b8553054e 0x38942c789df1e62 0x45c4d986871a4a))))) (q (q (q (q (w 0xd618080170016 0x4ea022c04510e1 0x2042028c89f00a2 0x33e4097800f003e) (w 0x5bc37680c31352 0xc0419c83351446 0x21ec28a80170bba 0xb402888730016)) (q (w 0x582022c871008a 0x22a028c00b022e 0x14e141892f0f7a 0x38ca02cc02710f1) (w 0xaec13e84e71136 0x26c43c8873118e2 0x312c692858f00a2 0x5c141894d037e))) (q (q (w 0x18e17a800a80bb 0x6481180b104b5 0xbf40ce82e7086a 0x1b600b81bf0506) (w 0x16344df855b051d 0x14c051827d184a 0x5c0df806d011e 0x3484200405380ba)) (q (w 0x1940a88dcf093e 0x1cac1098769038a 0x3a1451981750e76 0x45c029819310ae) (w 0x5c141894d0016 0x12f41b2805900c6 0x14c0c182f480a7 0x2c02e8117002e)))) (q (q (q (w 0x14e25e836500b2 0x20f41ef851d04b5 0x12a400c805f2046 0x1f7c73a866f017e) (w 0xa0c02887910f2e 0x5c0df86871896 0x12f4031800b022e 0xbd2028c05906ca)) (q (w 0x5c25e8117017a 0x14602c80510016 0x1c6c4418b670ac9 0x21f4005851502d2) (w 0x114028805310f6 0x15d4034405d805a 0x2c28a80171606 0x2c17a88830e0e))) (q (q (w 0x14c43d805d00a2 0x125a022c02d008a 0x7444838dff0aa6 0x5c005811700ae) (w 0x21c2028c9b30d0e 0x221400d4045808a 0x26cc2c781eb1996 0x11c00581170d0e)) (q (w 0x54200dc017033e 0x2c08b8a77002a 0x560cf846f002e 0x162029c02705a1) (w 0x11644f80450e96 0x274202bc1650315 0x15d411a405d8cb2 0x21ec106802c80d3))))))))) (q (q (q (q (q (q (q (q (w 0x9c449d406d802e 0x12140d5845108aa 0x188c71e87e5205a 0x564013888300eb) (w 0xd443e800b0696 0x114159887b005a 0x2ac2036c06d00b2 0x408c2d983890eb6)) (q (w 0x11bc09e8c450126 0xd4001811700c6 0x11c12780450566 0x2c43d806d17de) (w 0xc0400b889f00b2 0x1d3c5d64035805a 0xf4169833306da 0x1a433a89ad007e))) (q (q (w 0x274426789c7001e 0x15d410486590746 0xc0400b8045195a 0x2c01a8515005a) (w 0x19d40dc89ac806b 0x82426789c7001e 0x2c65685150746 0x1c14527403d8aea)) (q (w 0x163c6658050807f 0x16402282b30d0e 0x1941c489d2808f 0x210a028c0171e3e) (w 0x1144418051007e 0x11c43e800b12ca 0x21ec016803500c6 0x1d4023888280a3)))) (q (q (q (w 0x2c0ac8045004e 0x3bc31f873c80cb 0x418c67e894f04da 0x1141a9800b00b2) (w 0x41c33989b880db 0xc4c3df81210356 0xd4c036832316b2 0x11c03288ff1192)) (q (w 0x2c0ac8045004e 0x220c01f8872804f 0x163c43e800b02b2 0xb40288063004e) (w 0x21ec01a8059008a 0x20ea013c00b0696 0xfe00b80631606 0x126413184c70e79))) (q (q (w 0x48c0078097003a 0x15c0538085020e 0x542c3888310e6 0x2a4031802d0036) (w 0xd2c0138637007e 0x21ec01a8003008a 0x56005889f00b2 0x2c49e80030f61)) (q (w 0x16401a8015008a 0x31dc2e2401b913e 0xccc2e18481119e 0x57428a803d00ba) (w 0x24f44668575195a 0xd400a80450016 0x7644f805900b6 0x1a446488471085))))) (q (q (q (q (w 0x24f400d805d003a 0x227c0228017195a 0xd400580150a2a 0x227c02c800310ee) (w 0x6e2f882f4802b 0x5400b889f0016 0x21da00ec0530017 0x398c25940278016)) (q (w 0x15640c381ef01ce 0x17b42f88059004e 0x2c0098017002a 0x16200ac01d113e) (w 0x2c00a887b1d1a 0x5604f800b913e 0x1e244e8801783ce 0x2c41b8de10ff2))) (q (q (w 0x24dc57181ae803b 0x3d6a013c00b0092 0x186416c80371ac2 0x207c6018bf90586) (w 0x3e419d847b1b2e 0xb62f6824f2046 0x2c1cc851107dd 0x99c3b18cdc806b)) (q (w 0x24dc3c48427157a 0xde00589ff0baa 0xf600585351101 0xfe233852f0b2d) (w 0x11600583191955 0x352023c00b04c1 0x27fc01e82b105ee 0x2c27440518016)))) (q (q (q (w 0x21e449a803080a7 0x15e6bb803c8063 0x4e44bc864f13f9 0x332c0f9854f0aa6) (w 0x34945b2833f0682 0x15c46587b10be2 0xf434384bd0b1e 0xa0421140578016)) (q (w 0x2bfc0c989eb0382 0x27e417b82fb012a 0xcec3438bc51142 0x18dc00d80598016) (w 0x35c459884090866 0x193200dc03d0a2a 0x365c2e482fb1b62 0x164c30d824f06e2))) (q (q (w 0x24345e280590b0e 0x1a8c00d871f1796 0x1024219834b0d96 0x21ec28a8d711662) (w 0x21fc19d803d00ae 0x214c028803110e6 0xdd42eb401b80a6 0x27fc01e86a30baa)) (q (w 0xac402380318016 0x292028c00b13fe 0x17dc35786ad019e 0x1a14269820f0cbe) (w 0x10cc2248cb70362 0x1f9402481790c46 0x2c41b8e3d205a 0x135c1a582b31106)))))) (q (q (q (q (q (w 0xaa2029c03d0276 0x1ab417b8a1b0ba2 0x134c32f85f70d5e 0x32dc1f287230d0a) (w 0x188c1d384510892 0x38f4816804902f2 0xacc02988cf106e 0x4ec26b834b0042)) (q (w 0x972024c00b007a 0x1f6c3eb805f08f2 0x39ca029cecf17ba 0x163417183a90a9e) (w 0x17e40298fa91426 0x11bc0cf8ce12052 0x12425e887d049e 0x14409d82f50be2))) (q (q (w 0x2ca024c03d0036 0x12602480538016 0xd2c02bc2151105 0x3adc676405989ae) (w 0x169443e8b031076 0x14546b884091106 0xbd402c85f11662 0x14409d804910f6)) (q (w 0x634591401b8036 0x6c43f40498016 0x1c1c0b5401b90a6 0x385c46b40518016) (w 0x230202cc69111d6 0x385c46a86c5006e 0x27fc763803d0d46 0x16e00580590c6e)))) (q (q (q (w 0x16c7638e170cb9 0x2c02c863713fe 0xdc46440598276 0x18e00e88f280b7) (w 0x3c92032c2c71189 0x5344fc8c7d00d6 0x16c034c6870676 0x18c01e86a3003a)) (q (w 0x23a40348064803b 0x6c01e89ff003a 0x21ca00ec13b0016 0xf435186c5006e) (w 0x16443d85eb0c6e 0x318201bc01b003a 0x373c2a785530462 0x17ac0a68bd914ee))) (q (q (w 0x18e00582c680b7 0x1354594843300b9 0x373c2a785530a56 0x5345ec805b14ee) (w 0xdc09a8063013a 0x45c02c83c7003a 0x2c01e801b13fe 0xf421e887a803b)) (q (w 0x15400287da806f 0x373c24f811f14a6 0x1607c827d029a 0x1446780271191) (w 0xb02002c03d006e 0x9d40e7819112d2 0x15600580f913fe 0x74066800510fa))))) (q (q (q (q (w 0x9c47940058036 0x6c01b800511f2 0x33c4c34005803a 0x12ac38087e30fae) (w 0x47c5298f6b1816 0x9f40a681fb0082 0x21ca013c00b01f2 0x27fc25e802700c6)) (q (w 0x1400d801d007a 0x234a002c87b0016 0x76c002401d99de 0x1a446c288d6804f) (w 0xa241d68962806f 0x367459389f90586 0x3e4343833b1ff2 0x16602688828083))) (q (q (w 0xde01e80370082 0x2884135823703cd 0x3cc417b8233001e 0x247c5b785f70666) (w 0x27fc01e85d5126e 0x13446740418016 0x21f402a80370082 0x16002801b004e)) (q (w 0x5ea013c8a50365 0x185440381e30402 0xc43c484270466 0x27fc01e86a30baa) (w 0x21fc002800b0c6e 0x31a428d8d68800b 0x220a018c6871586 0x47c03c81910fca)))) (q (q (q (w 0xc403d85f100ce 0x2c01e807714aa 0xdbc1818030806f 0xf401b82230676) (w 0x2bfc0c98aae806f 0x20f44fc82fb06d6 0x1a1c19d89751ff2 0x21d42f880670276)) (q (w 0x23ca020c03d00ee 0x53402088eb19de 0x279c09d4037806e 0x17f2020c037049e) (w 0x15601e86a3006a 0x365a00ec01d11a9 0x76c00581351126 0x15400e879b02de))) (q (q (w 0x18dc1278041029a 0x6c08b8005006e 0x39bc38083ae803b 0x3e43e787310956) (w 0x22ec52a80670f22 0x47c56c830914a6 0x3aa01bc03d01f2 0x188c1ad402d805a)) (q (w 0x164020c00b11f2 0x21f401b814d0fda 0x7401b814d005a 0x76002801b007a) (w 0x3c2016c4111551 0x187c410880b0fd2 0x1a1c41e8bc5121a 0x64c15d82b90276))))))) (q (q (q (q (q (q (w 0x12f408f80c500f2 0x33403385f1007a 0x4dc0d640378016 0x263c113813f002a) (w 0x378402488370532 0x21e40a388730016 0x21d201bc87d006e 0x32c2024c8791c2e)) (q (w 0x7dc0f981991e76 0x1e5a02ac00b13be 0x1542d980a5205e 0x2ac2378a6d19c2) (w 0x1a1c32a811b107a 0x12bc46c85ed00ce 0x20ca01bc03d006e 0x243436a8f510c7a))) (q (q (w 0x31403c82bb178a 0x19c3438655023e 0x21e202ac00b0bda 0x1400e8049006e) (w 0x2ffa01bc13b0036 0x3d22024cee30b3e 0x7d455484110b3e 0x1242f88687148a)) (q (w 0x17c4033883d087a 0x207c34384bd019a 0x21d2024c03d01f2 0x17b40134035806a) (w 0xdc002803d0092 0xc4446040278036 0x135c43e80770d82 0x1964653841e8093)))) (q (q (q (w 0x16bc295887d0976 0x1241e384d7022e 0x6c01b801d004e 0x135c02b804080b3) (w 0x16402483c710fa 0x6c01b801d000a 0x10ac0a24041804e 0xe642e98a151b26)) (q (w 0x21d4024c03d0d46 0x35144398c1d0532 0x18dc00d8037000a 0x15e005801d0082) (w 0x5bc02480610ad1 0x235446389f10532 0x1a8c01a800b0c6e 0x15c2f68637007a))) (q (q (w 0x14020801b003a 0x153c2fc8c22806b 0x6426a823f1426 0x14ac67080c90712) (w 0x16bc13e846f17ba 0x3e426b8117097a 0x57c03383c70bda 0x10401a887b0016)) (q (w 0x6c002801d006e 0x14441d401b807a 0x9c00d88731106 0x10401a85ed1606) (w 0x21c443f8005003a 0x21ca002c00b1536 0x8c002401b967e 0x764ee8a44800b))))) (q (q (q (q (w 0x9e00589ff1ae9 0x11c435810d0039 0x9c44089ff000a 0x11c43340358016) (w 0xd600280350026 0x68433e8a2103cd 0x1cc0eb81d30656 0x68c33e40378016)) (q (w 0x3c03e818103a6 0xde0058a0d006e 0x2c4ff87391101 0x2c3518202807b) (w 0x276c53d80ec8083 0xf2024c6a313be 0x14a201ac0350082 0x16cc66040519f4a))) (q (q (w 0x27e430b8031022a 0x1a1c19d8d691ff2 0xc60058637000a 0x2202bcc9b03cd) (w 0xc409d40098b5e 0x2c39c40319102 0x189c33e805680b3 0x1640c48855124a)) (q (w 0x2400280310c06 0xd443f88710016 0x24e2004c85310f2 0x214c00280130a1a) (w 0xfaa018c8790012 0x26c46b902300a2 0x27e417d807111c6 0xcec3438d690092)))) (q (q (q (w 0x2c0028bcb1102 0xabc2538ef48093 0x338483283950326 0x11bc24a90230882) (w 0x1ec1279013188a 0x12447388ff021e 0x145e580131102 0x1443b40498016)) (q (w 0x39c40c88b7080a3 0x28f45fa830d0716 0x93c7a789bb2052 0x21d443e846f005e) (w 0x1a8c005833b135e 0xc402480511796 0x21c409d80350012 0x26429805310fe))) (q (q (w 0xbe43380211195 0x1a1c2f880c702a5 0x1a7c51889db0946 0x1455188b30142) (w 0x11e2018c63709ae 0x382c49587011c9e 0x84474e8d550606 0x17dc00c86ad0d6a)) (q (w 0x13142f883890ba6 0x368c44084a30006 0xc412188e7117e 0x1400984d7008e) (w 0x74a001c00b0012 0x1b74044872f0346 0x135c002803d1aee 0x220200cc00b13fe)))))) (q (q (q (q (q (w 0x90c4738da306ae 0x1400984d70032 0x1bc45c40198016 0x1bc47f40319166) (w 0x640188aa311ce 0x1400980090006 0x21ac6bb80248007 0x14009800310b2)) (q (w 0x2912001c87f0012 0x4c46784c51a12 0x230c0658e410946 0x135c01086350b5e) (w 0x24429800b000a 0x2c001802f0006 0x16fc3d28e5c8007 0x198c51f845b0096))) (q (q (w 0x39c463386170322 0x1c8418682db1902 0x8e460881ed00d2 0xcec4f3836f1aea) (w 0x5341b280130b5e 0x1402889ff0c6e 0x20244a540098016 0x310459480e317f6)) (q (w 0x32e47618d23086e 0x9c482810f16aa 0x1400980510012 0x276a004c637029a) (w 0x22f200cc005004e 0x50400c801d004e 0x2c4ff80030012 0x4c50088e68013)))) (q (q (q (w 0x200c642810e8033 0x6600980190226 0x4c00c81dd1165 0x5e00b84088033) (w 0xb6c6408c671df1 0xcec4f3836f1916 0x4ec012c829029a 0x5340288c6f1a06)) (q (w 0x1400c80090c6e 0x66a004c8710006 0x40bc7388cb10f0a 0x7b42ac8557061a) (w 0x1e8412c402f8016 0x2b468d8d0317ce 0x7b407a802f0b7e 0x2ff41d0836f1822))) (q (q (w 0x4ec0a6833b13ce 0x93c012402f80a2 0x1882012c14d13ce 0x11e405a8a3d0872) (w 0x7ec2f6824f1e4a 0x20a4766802511fe 0x1440178c6f1a06 0x21c40a680050026)) (q (w 0x1400180190012 0x16fc2c5802c8013 0x220200ccc670b76 0x1442ac8025804e) (w 0x9c00e8024804f 0x25da012c00b13fe 0x153c4a38ddd1592 0x9e005800900a2))))) (q (q (q (q (w 0x2aa4743866d17e5 0x3c6c00c89af18fa 0x1a1c28f81f5148a 0xc02886371102) (w 0x21ca00cc00b004e 0x9ec200402d8012 0x116c3308d1b0c5a 0x2ff42df8c6f18ce)) (q (w 0x124482c84f2805f 0x281482b883b0b0e 0x52c1c183330dae 0x1a143388fd3028e) (w 0x2c38886c30d2e 0x79c3428697005e 0x301402286c30a5a 0x3f4c13287110312))) (q (q (w 0x64301802d1212 0x45c2d78025004e 0x2c002800300a2 0x2c4ff82b08033) (w 0x9e002804e804b 0xd5a00cc8710032 0x18f47d987311f52 0x2f140cc87db0c72)) (q (w 0x7ac78d8bf9135e 0x291434385fb0bf2 0x32c46688c913be 0x1400985af119e) (w 0xa64012402d8016 0x14401680258016 0xb600180090032 0x1cc431e8fa91f65)))) (q (q (q (w 0x32c45fc8bc50332 0x7d42fc81f71e36 0x277c52285ed03d6 0x2c440887d0d0e) (w 0x16445ed840c805f 0x16ec52b85bf1c8a 0xc60718c6f17fa 0x1440168947005d)) (q (w 0x220c00180090032 0xac2016c0050026 0xbe00589ff1bba 0x2474219835d1cb9) (w 0x4c071803310ea 0x10cc7534033800a 0xd662e891d0c2e 0xd443a84c30c39))) (q (q (w 0x4c82b80330b6e 0x1a8c2ab85ed000a 0xe2019c87d0aa2 0x192c0d88239001a) (w 0x312430b8633080e 0xdec43a8c5d123a 0x20ec82b85ed08d6 0xbc019887d0d4a)) (q (w 0x1440028013005a 0x3600180090032 0xa473483891f65 0x113431984330362) (w 0x21d462e891d1892 0xcc352883b20ae 0x14009802d005e 0xc004801900a2)))))))) (q (q (q (q (q (w 0x185c7818fd48053 0x32c41d38ea70ef2 0x29ac7d6817d0b16 0xa4033846f160e) (w 0x51c2f686a3001a 0xbc019887d0062 0x1440048019005a 0x4c441800b0006)) (q (w 0x8c43f8871000a 0x2600582b08007 0xaa2006c00b0559 0x2c14840198016) (w 0xb6005818c8053 0x1b6a017c00b0d31 0x2c38640318016 0xd60058c208067))) (q (q (w 0x2a6a01cc00b101d 0x2c08a403d8016 0x12e00581f28093 0xa62027c00b106d) (w 0x2c3c440578016 0x16e00589fe80b3 0x2752010c00b0041 0x2c190405d8016)) (q (w 0x2e005831680c3 0x21fa031c00310f5 0x148443f40658e2a 0x54563406580ca) (w 0x13c2b3804880d3 0x180c3878045000a 0xc0c28740459102 0x22844868bc505f6)))) (q (q (q (w 0x1ac10781b080d7 0x2f1430b85e11e12 0x18c02280470676 0x18c02880070276) (w 0x18a023c02110e6 0x25e2023c04700ca 0x402c204855d00d2 0x18142208a451e52)) (q (w 0x1244fc8d690bee 0x1419d8bc50c2e 0x1966f08687009e 0x17847848a870361) (w 0x54750840880d3 0x189c5b281e70b0e 0x58c02b80690c2e 0x19442d800b0e36))) (q (q (w 0x1c43588611bc2 0x8c0278867009a 0x18c0288045008e 0xdc35f80088017) (w 0x17ca004c05b0baa 0x142457482970cce 0x2c43e40378906 0x39c40f880348017)) (q (w 0x6c479881c3041e 0x3c242f085f70322 0x220201ac0050092 0x15fc00e40338066) (w 0xcec001800510ee 0x140328876803b 0x10a019c0630066 0xa0400640438be2))))) (q (q (q (q (w 0x70c1b4816f057a 0x3a2006c067155e 0x18c6b9887f0066 0xef4040800e8067) (w 0x3e2f18bb1043a 0x3c0c881190585 0xb402d8513051a 0x185c43b8007003a)) (q (w 0x35a42c3868713f2 0xcec3558881178a 0x3e00280131d32 0x32016c05b0039) (w 0x10c2f8806b0326 0x1c00788d3005a 0xcec355888110ee 0x18c00280131d32))) (q (q (w 0x8c43f80330016 0x1c0128872800f 0x3e4858880801b 0x18a009c69300c5) (w 0xb60038025801e 0x102c6f3867f0b2d 0x2d940f380150812 0x5601a86170c4e)) (q (w 0x52019c01310e9 0x378402784d70006 0x1440198067107a 0x2c003800d005a) (w 0x4ec006801301e6 0x18c6b9887f09ae 0x2e0028eae800f 0x21f40318007113e)))) (q (q (w 0xa0400c400790e2 0x6440d189eb146a 0x4402e86170bc2 0x28b400483a510b6) (w 0x18dc002802b00b2 0x267402d86cb000e 0x18dc02080631102 0xa400c4009800e)) (w 0xfc501400d83ce 0xefc0c883d50812 0x18642ef85e1074e 0x9c4d70c2e))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(1,1491041),(2,213),(3,1491056),(4,7932919676649968304152),(5,15101247609),(6,103365771362468),(7,15100510272),(9,292676733442045421597430698713778076786743),(11,968387183273951404),(13,136904298913856),(14,55012175896547682106744887),(16,1581209),(17,249),(18,12214829120),(19,1032313),(21,1144046261848694985),(23,6936714396142231887897),(24,139104261480615),(27,557139516568461745436457377937),(28,1458349),(29,14942245535912384790553),(30,183),(37,4686035995257477783598),(41,1253440),(42,1416267481397020624961797561341399369083256857),(44,1605672),(45,1351720),(48,16107708456),(49,1835190),(92,16711950551),(103,1842040971433844782),(141,38387896287282397079478280),(191,16979959848),(209,11745419304),(230,792724804889280552),(293,4169459613796336648237),(339,38388006967750691788636218),(485,21104030014089462360109902238228889646),(492,6612323048313472869391211394301958),(573,572017630178107414),(740,5192853998652575074272923622055969),(810,37783433377475084505653256),(874,38388006891177951707627582),(920,218254266122244),(952,3318049),(970,222105241501740),(973,4464440855001540362265),(1005,217709342736460),(1008,3342435),(1012,3219555),(1013,3309667),(1054,4686036001855554265096),(1059,544997682218082321),(1060,71934923550165873067368456),(1096,17281444704722641977908873823422398468),(1103,120),(1158,69827377741886),(1208,123705863905296),(1209,4685981960860726730799),(1269,571992890495352870),(1314,69827377856604),(1340,4169292949822187552793),(1409,508963937396793361),(1506,69827377872958),(1517,3136320334185749331972),(1600,69826370822199),(1727,4686036006805034360880),(1777,38386715538020300621275180),(1808,17114800353),(1823,139654084280486),(1909,4686022496006420889679),(1941,3837251556495415607321),(1947,17531453733450004876681220),(1955,4685981958660092977200),(1959,508942496182009897),(1960,68726725271643),(1967,563012080190865453),(2004,468412297619251205),(2020,508963937866588197),(2068,4169450606598088564777),(2085,15101304956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2603198 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x92c23d8c811e6d 0x3c19d89730026 0x2400188750bd6 0xe9400883890bee) (w 0x1402d85d5084e 0x18dc03186cb0056 0x5a004c059000e 0x177c2f083bf0346)) (q (w 0xc40d1800c801f 0x38fc11481cc801b 0x24040bf800f001a 0xe9400f80b90012) (w 0x1402d85d5084e 0x18dc03186cb0056 0xaf2004c059000e 0x15542f58eeb1bc6))) (q (q (w 0x291446188c10aba 0x1c3438005003a 0x344f588ca801b 0xe471f82810322) (w 0x1a8c30a81e103d2 0x1642fb84270012 0x2e401580610baa 0x1b2c003863700b6)) (q (w 0x21d2004c4d700c6 0x18c365800d8056 0xda007c0070c6e 0x3d3c17b85092096) (w 0x18c42389711076 0x214c00480070676 0x46011887f001e 0x3600386370019)))) (q (q (q (w 0x34795816f005d 0x17b47a7837105ee 0x93c19d80630d96 0x227c0048011000e) (w 0x4e22f8f468023 0xea008c0110049 0x1e5200ac77102ae 0x47a00bc249047e)) (q (w 0x1a340ab866f0572 0x1cc45ed87db0eda 0x1e547e4817308ce 0x1e6c53c81970326) (w 0x5403380170026 0x3ea41ec40138bda 0x34448800100be 0xa9c29c866f0516))) (q (q (w 0x17243ea87e12052 0x3d7c1b882fb019e 0x35fc30d85871e9e 0x17b45e2871f121a) (w 0x135c36586370cf2 0xcec1b286a300c6 0x443438009049e 0x4a000c89f000e)) (q (w 0x2122006c0150fd6 0x185c7a8863b0c7a 0x19545e2890d0daa 0x712009c5ed0d0e) (w 0x1fa400b866f056a 0x55c299876b0ee2 0x1a1c2f6811b0096 0x4c19f83cb067e))))) (q (q (w 0x15408d8655107a 0x8442f8b0300ce 0x135c00180051186 0x442f680010d0e) (w 0x1600780070012 0x3200ac05310a5 0x19c009833f01ba 0x3c0028b03002a)) (q (w 0x2426b80030bda 0x21fc00080070022 0x603180010036 0x21fc000800b00c5) (w 0x21fc01380018046 0x18c71088828007 0xf443880010006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2603198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z183,(R (R Z3979 u15 15) u79 79),Z183,Z183⟩,Z1235,Z2045,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z534 u15 15),Z4165,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1513,Z2252,Z3297⟩,⟨Z923,(R Z1655 u92 92),(R u78 Z2374 78),Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1154 u151 151),(R u101 Z1933 101),(R (R Z2832 u51 51) u53 53)⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u10 Z1296 10),Z2064,(R Z3155 u117 117)⟩,⟨Z598,Z1539,Z2268,Z3313⟩,⟨Z968,(R u114 Z1757 114),Z2413,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R u37 Z1972 37),Z2871⟩,⟨⟨Z405,Z4067,Z405,Z405⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u10 Z2126 10),(R Z3205 u122 122)⟩,⟨(R u78 Z721 78),Z1571,(R u101 Z2310 101),Z3352⟩,⟨(R (R Z1011 u28 28) u148 148),(R u115 Z1810 115),Z2472,Z3632⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,Z1215,Z2019,Z2909⟩,⟨⟨(R u10 Z473 10),Z4115,(R u10 Z473 10),(R u10 Z473 10)⟩,(R Z1470 u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3246⟩,⟨(R u78 Z818 78),(R Z1604 u79 79),(R Z2353 u14 14),Z3445⟩,⟨(R u85 Z1060 85),Z1845,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793⟩,⟨⟨Z187,Z4019,Z187,Z187⟩,(R u57 Z1248 57),Z2049,(R u57 Z3111 57)⟩,⟨Z547,(R Z1523 u14 14),Z2256,Z3301⟩,⟨(R u114 Z927 114),Z1712,Z2383,Z3505⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u85 Z1159 85),(R u101 Z1938 101),Z2840⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,(R (R Z1336 u92 92) u122 122),(R u57 Z2076 57),Z3168⟩,⟨(R (R Z614 u74 74) u92 92),(R u78 Z1543 78),Z2273,Z3317⟩,⟨(R u115 Z972 115),Z1770,Z2425,Z3599⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,(R u101 Z1985 101),(R Z2882 u184 184)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4075,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1384,Z2145,(R Z3210 u122 122)⟩,⟨Z794,(R Z1578 u15 15),(R u101 Z2320 101),Z3384⟩,⟨Z1016,Z1819,Z2485,Z3641⟩⟩,⟨⟨⟨Z162,Z3938,Z162,Z162⟩,Z1220,Z2024,(R u57 Z2924 57)⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4124,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,(R u85 Z1482 85),Z2198,Z3257⟩,⟨Z822,Z1614,(R u78 Z2359 78),Z3469⟩,⟨Z1076,Z1853,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3697⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R u114 Z2797 114)⟩,⟨⟨Z247,Z4025,Z247,Z247⟩,(R u121 Z1268 121),Z2053,(R u57 Z3124 57)⟩,⟨(R Z559 u79 79),Z1527,Z2260,Z3305⟩,⟨Z936,(R (R Z1735 u33 33) u50 50),Z2390,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3867,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1169 85),Z1957,(R u115 Z2850 115)⟩,⟨⟨(R Z376 u136 136),Z4053,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z618,Z1548,(R u37 Z2278 37),Z3321⟩,⟨(R Z983 u81 81),(R (R Z1791 u33 33) u51 51),Z2437,Z3604⟩⟩,⟨⟨⟨Z148,Z3917,Z148,Z148⟩,Z1201,(R u101 Z1995 101),Z2889⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2167 u74 74) u122 122),Z3231⟩,⟨(R (R Z798 u14 14) u15 15),Z1584,Z2330,Z3415⟩,⟨(R Z1038 u116 116),Z1825,(R u114 Z2586 114),Z3647⟩⟩,⟨⟨⟨Z174,(R (R Z3965 u15 15) u79 79),Z174,Z174⟩,Z1224,Z2029,(R u121 Z2940 121)⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,(R u85 Z1490 85),Z2211,(R Z3262 u123 123)⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2366,Z3473⟩,⟨(R u21 Z1081 21),Z1866,Z2667,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3813,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1141 21),(R u37 Z1913 37),Z2814⟩,⟨⟨(R u78 Z287 78),Z4033,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1280 121),Z2058,(R u121 Z3138 121)⟩,⟨(R u10 Z566 10),Z1533,Z2264,Z3309⟩,⟨Z953,(R u114 Z1752 114),(R Z2406 u15 15),Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u37 Z1961 37),Z2860⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,Z1355,(R u121 Z2109 121),Z3188⟩,⟨(R (R Z670 u69 69) u79 79),Z1558,(R u37 Z2287 37),Z3326⟩,⟨Z995,(R u115 Z1799 115),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨Z154,Z3924,Z154,Z154⟩,Z1205,(R u101 Z2000 101),Z2900⟩,⟨⟨(R Z455 u74 74),Z4111,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u21 Z1452 21),Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z814 78),Z1597,Z2341,Z3424⟩,⟨(R u21 Z1044 21),(R Z1841 u164 164),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3663⟩⟩,⟨⟨⟨Z178,(R (R Z3971 u15 15) u79 79),Z178,Z178⟩,Z1228,Z2035,Z3052⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1501,(R Z2221 u123 123),Z3293⟩,⟨(R (R Z908 u17 17) u50 50),Z1642,(R u78 Z2370 78),Z3491⟩,⟨(R u21 Z1085 21),(R Z1870 u116 116),Z2767,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R u114 Z2790 114)⟩,⟨⟨Z184,(R (R Z3980 u15 15) u79 79),Z184,Z184⟩,(R u57 Z1239 57),Z2046,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,Z1515,Z2253,Z3298⟩,⟨(R u114 Z924 114),Z1656,(R u78 Z2375 78),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u101 Z1934 101),(R u115 Z2837 115)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4040,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u10 Z1305 10),(R u57 Z2067 57),Z3158⟩,⟨Z600,(R u78 Z1540 78),Z2269,Z3314⟩,⟨(R u115 Z969 115),(R u114 Z1758 114),Z2414,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,(R u37 Z1973 37),Z2875⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u10 Z2135 10),(R Z3206 u122 122)⟩,⟨(R u78 (R Z722 u74 74) 78),(R Z1574 u15 15),(R u101 Z2311 101),Z3372⟩,⟨(R (R Z1013 u28 28) u148 148),(R u115 Z1811 115),Z2482,Z3633⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z1216,Z2020,(R Z2910 u116 116)⟩,⟨⟨(R u10 Z474 10),Z4120,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u85 Z1475 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u78 Z819 78),(R Z1605 u79 79),(R Z2354 u14 14),Z3446⟩,⟨(R u85 Z1062 85),Z1846,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z1905,Z2794⟩,⟨⟨Z189,Z4022,Z189,Z189⟩,(R u57 Z1251 57),Z2050,(R u57 Z3112 57)⟩,⟨Z548,(R Z1524 u14 14),Z2257,Z3302⟩,⟨(R u114 Z928 114),Z1723,Z2385,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u101 Z1939 101),Z2841⟩,⟨⟨Z370,Z4048,Z370,Z370⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u57 Z2080 57),Z3178⟩,⟨(R (R Z615 u74 74) u92 92),Z1544,Z2274,Z3318⟩,⟨(R u115 Z980 115),Z1772,(R Z2430 u79 79),Z3601⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z1197,(R u101 Z1986 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4076,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1389 u92 92) u123 123),Z2154,Z3211⟩,⟨Z795,(R Z1579 u15 15),(R u101 Z2322 101),Z3385⟩,⟨Z1027,Z1821,Z2486,Z3642⟩⟩,⟨⟨⟨Z163,Z3939,Z163,Z163⟩,Z1221,Z2025,(R u57 Z2925 57)⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4129,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,(R u85 Z1484 85),Z2200,(R Z3258 u123 123)⟩,⟨Z823,Z1620,Z2361,Z3470⟩,⟨(R u21 Z1077 21),Z1855,Z2664,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3800,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1131 21),(R u37 Z1910 37),(R u114 Z2798 114)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4030,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1271 121),Z2054,(R Z3129 u53 53)⟩,⟨(R Z560 u79 79),(R u78 Z1529 78),Z2261,Z3306⟩,⟨Z941,(R (R Z1737 u33 33) u50 50),Z2394,Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z1958,(R u115 Z2851 115)⟩,⟨⟨(R Z377 u136 136),Z4054,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1341,(R u121 Z2100 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R u37 Z2281 37),Z3322⟩,⟨Z989,Z1796,Z2439,Z3606⟩⟩,⟨⟨⟨Z149,(R (R Z3919 u15 15) u79 79),Z149,Z149⟩,Z1202,(R u101 Z1996 101),Z2893⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1393 u123 123),(R (R Z2168 u74 74) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z799 u14 14) u15 15),Z1586,Z2332,Z3417⟩,⟨(R (R Z1039 u92 92) u116 116),Z1831,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3649⟩⟩,⟨⟨⟨Z175,(R (R Z3966 u15 15) u79 79),Z175,Z175⟩,Z1225,Z2030,(R u121 Z2941 121)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,(R u85 Z1493 85),(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨Z895,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2367,Z3475⟩,⟨(R u21 Z1082 21),(R Z1867 u116 116),(R (R Z2669 u50 50) u51 51),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u37 Z1914 37),Z2815⟩,⟨⟨(R u78 Z288 78),Z4034,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1282 u81 81),Z2060,(R u121 Z3143 121)⟩,⟨(R u10 Z567 10),(R u78 Z1536 78),Z2265,Z3310⟩,⟨(R (R Z959 u17 17) u51 51),Z1753,(R Z2408 u15 15),Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3897 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u37 Z1969 37),Z2862⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1358,(R Z2112 u97 97),Z3193⟩,⟨(R u78 (R Z718 u74 74) 78),Z1560,(R u37 Z2290 37),Z3327⟩,⟨Z996,Z1800,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z1206,Z2011,(R Z2906 u116 116)⟩,⟨⟨(R u10 Z462 10),Z4112,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u21 Z1456 21),Z2183,Z3239⟩,⟨(R u78 Z815 78),(R Z1600 u79 79),Z2343,Z3427⟩,⟨(R u21 Z1046 21),(R (R Z1842 u44 44) u164 164),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3665⟩⟩,⟨⟨⟨Z180,(R (R Z3972 u15 15) u79 79),Z180,Z180⟩,Z1229,Z2042,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,Z1504,(R Z2222 u123 123),Z3294⟩,⟨Z920,Z1647,(R u78 Z2371 78),Z3493⟩,⟨(R Z1102 u150 150),(R u37 Z1873 37),Z2768,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u101 Z1891 101),(R u114 Z2791 114)⟩,⟨⟨Z185,Z4017,Z185,Z185⟩,(R u57 Z1242 57),Z2047,Z3105⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,Z1518,Z2254,Z3299⟩,⟨(R u114 Z925 114),(R Z1657 u92 92),Z2376,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u115 Z2838 115)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2070 57),Z3166⟩,⟨(R (R Z612 u74 74) u92 92),Z1541,Z2270,Z3315⟩,⟨Z970,(R Z1760 u97 97),Z2416,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u37 Z1974 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4069,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1378,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3207 u122 122)⟩,⟨(R u78 (R Z723 u74 74) 78),(R Z1576 u15 15),(R u101 Z2313 101),Z3375⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1813 u97 97),Z2483,Z3635⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,Z1217,Z2022,(R Z2911 u116 116)⟩,⟨⟨(R u10 Z475 10),Z4122,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u85 Z1478 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3251⟩,⟨Z820,Z1606,Z2356,Z3447⟩,⟨(R u85 Z1066 85),Z1848,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u37 Z1906 37),Z2795⟩,⟨⟨Z190,Z4023,Z190,Z190⟩,(R Z1256 u17 17),Z2051,(R u57 Z3117 57)⟩,⟨Z554,(R Z1525 u14 14),Z2258,Z3303⟩,⟨(R u114 Z929 114),Z1727,Z2387,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u101 Z1940 101),Z2842⟩,⟨⟨Z372,Z4049,Z372,Z372⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2086 u33 33),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z616 u92 92),(R u78 Z1545 78),Z2275,Z3319⟩,⟨(R u115 Z981 115),Z1774,(R Z2432 u79 79),Z3602⟩⟩,⟨⟨⟨Z146,Z3914,Z146,Z146⟩,Z1199,(R u101 Z1987 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u92 92) u123 123),(R Z2164 u122 122),Z3225⟩,⟨Z796,Z1580,Z2325,Z3412⟩,⟨(R Z1036 u92 92),Z1822,Z2487,Z3644⟩⟩,⟨⟨⟨Z165,(R (R Z3963 u15 15) u79 79),Z165,Z165⟩,Z1222,Z2026,(R u57 Z2928 57)⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4130,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,(R u85 Z1487 85),Z2201,(R Z3259 u123 123)⟩,⟨(R Z828 u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u78 Z2362 78),Z3471⟩,⟨(R u21 Z1078 21),Z1859,Z2665,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R Z2803 u117 117)⟩,⟨⟨(R u78 Z284 78),Z4031,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1274 121),Z2056,(R u121 Z3132 121)⟩,⟨(R Z564 u79 79),Z1530,Z2262,Z3307⟩,⟨Z942,Z1749,Z2399,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3871,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R Z2856 u117 117)⟩,⟨⟨Z393,Z4055,Z393,Z393⟩,Z1352,(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z650 78),Z1554,(R u37 Z2284 37),Z3323⟩,⟨Z990,(R u115 Z1797 115),Z2444,Z3608⟩⟩,⟨⟨⟨Z150,Z3922,Z150,Z150⟩,Z1203,(R u101 Z1997 101),Z2894⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,(R (R Z2169 u74 74) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z800 u14 14) u15 15),Z1588,Z2335,Z3418⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z1839 u44 44) u164 164),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨Z176,(R (R Z3969 u15 15) u79 79),Z176,Z176⟩,Z1226,Z2031,(R u121 Z2944 121)⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,Z1496,(R Z2219 u123 123),Z3291⟩,⟨Z897,Z1634,(R u78 Z2368 78),Z3488⟩,⟨(R u21 Z1083 21),(R Z1868 u116 116),(R (R Z2670 u50 50) u51 51),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),(R Z1931 u166 166),(R (R Z2827 u51 51) u53 53)⟩,⟨⟨(R u78 Z291 78),Z4035,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1288,Z2062,(R u121 Z3144 121)⟩,⟨(R u10 Z576 10),Z1537,Z2266,Z3311⟩,⟨(R (R Z962 u17 17) u51 51),(R u114 Z1754 114),Z2409,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R u37 Z1970 37),Z2863⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2117,Z3198⟩,⟨(R u78 (R Z719 u74 74) 78),Z1562,(R Z2299 u173 173),Z3328⟩,⟨Z1001,(R u115 Z1801 115),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z1213,Z2016,(R Z2907 u116 116)⟩,⟨⟨(R u10 Z463 10),Z4113,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u21 Z1458 21),Z2185,Z3241⟩,⟨(R u78 Z816 78),(R Z1602 u79 79),Z2346,Z3428⟩,⟨(R u21 Z1050 21),(R (R Z1843 u44 44) u164 164),(R u115 Z2639 115),Z3666⟩⟩,⟨⟨⟨Z181,(R (R Z3977 u15 15) u79 79),Z181,Z181⟩,Z1230,Z2043,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,Z1507,Z2250,Z3295⟩,⟨Z921,(R Z1653 u92 92),Z2372,Z3495⟩,⟨(R u85 Z1103 85),(R u37 Z1875 37),Z2769,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3769,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u114 Z2792 114)⟩,⟨⟨Z186,Z4018,Z186,Z186⟩,(R u57 Z1245 57),Z2048,(R u57 Z3106 57)⟩,⟨Z546,(R Z1521 u14 14),Z2255,Z3300⟩,⟨Z926,(R Z1658 u92 92),Z2382,Z3503⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3823,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R u115 Z2839 115)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1319,(R u57 Z2074 57),Z3167⟩,⟨(R Z613 u74 74),(R u78 Z1542 78),Z2271,Z3316⟩,⟨(R u115 Z971 115),Z1765,Z2420,Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R Z1983 u167 167),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4070,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1381,Z2144,(R Z3209 u122 122)⟩,⟨Z777,(R Z1577 u15 15),(R u101 Z2317 101),Z3376⟩,⟨(R (R Z1015 u28 28) u148 148),Z1818,Z2484,Z3639⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,Z1219,Z2023,(R u57 Z2923 57)⟩,⟨⟨(R u10 Z479 10),Z4123,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u85 Z1481 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3252⟩,⟨Z821,Z1609,Z2358,Z3449⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1849,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3794,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1129,(R u37 Z1907 37),(R u114 Z2796 114)⟩,⟨⟨Z191,Z4024,Z191,Z191⟩,(R u121 Z1265 121),Z2052,(R u57 Z3118 57)⟩,⟨Z558,(R Z1526 u14 14),Z2259,Z3304⟩,⟨(R Z930 u81 81),Z1730,Z2388,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R u115 Z2849 115)⟩,⟨⟨Z373,Z4050,Z373,Z373⟩,(R (R Z1339 u74 74) u122 122),(R u121 Z2093 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z617 u74 74) u92 92),(R u78 Z1546 78),Z2276,Z3320⟩,⟨(R u115 Z982 115),(R (R Z1788 u33 33) u51 51),Z2435,Z3603⟩⟩,⟨⟨⟨Z147,Z3916,Z147,Z147⟩,Z1200,(R u101 Z1988 101),Z2887⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2166 u74 74) u122 122),Z3227⟩,⟨Z797,Z1583,Z2329,Z3413⟩,⟨(R (R Z1037 u92 92) u116 116),Z1824,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3645⟩⟩,⟨⟨⟨Z172,(R (R Z3964 u15 15) u79 79),Z172,Z172⟩,Z1223,Z2028,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,(R u85 Z1488 85),Z2205,(R Z3260 u123 123)⟩,⟨Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u78 Z2365 78),Z3472⟩,⟨(R u21 Z1080 21),(R Z1865 u116 116),Z2666,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3811,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1140 21),(R u37 Z1912 37),Z2806⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,(R u121 Z1277 121),Z2057,(R u121 Z3137 121)⟩,⟨Z565,(R u78 Z1532 78),Z2263,Z3308⟩,⟨Z944,(R u114 Z1750 114),(R Z2404 u15 15),Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3872,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u37 Z1960 37),Z2859⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,Z1353,(R u121 Z2106 121),Z3186⟩,⟨(R u78 Z651 78),Z1557,(R u37 Z2285 37),Z3325⟩,⟨Z992,Z1798,Z2450,Z3609⟩⟩,⟨⟨⟨Z151,Z3923,Z151,Z151⟩,Z1204,(R u101 Z1998 101),Z2899⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z801 u14 14) u15 15),Z1592,Z2340,Z3420⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z1840 u44 44) u164 164),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨Z177,(R (R Z3970 u15 15) u79 79),Z177,Z177⟩,Z1227,Z2034,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,Z1500,(R Z2220 u123 123),Z3292⟩,⟨(R (R Z906 u17 17) u50 50),Z1636,Z2369,Z3489⟩,⟨(R u21 Z1084 21),(R Z1869 u116 116),Z2753,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u101 Z1932 101),(R (R Z2829 u51 51) u53 53)⟩,⟨⟨(R u78 Z293 78),Z4038,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u10 Z1294 10),Z2063,(R u121 Z3150 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1538 78),Z2267,Z3312⟩,⟨Z967,(R u114 Z1755 114),Z2411,Z3548⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R u37 Z1971 37),Z2869⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2122,Z3199⟩,⟨(R u78 (R Z720 u74 74) 78),Z1566,(R u101 Z2304 101),Z3351⟩,⟨(R (R Z1010 u28 28) u148 148),(R u115 Z1808 115),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨Z157,Z3929,Z157,Z157⟩,Z1214,Z2017,(R Z2908 u116 116)⟩,⟨⟨(R u10 Z469 10),Z4114,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u21 Z1462 21),Z2188,Z3245⟩,⟨(R u78 Z817 78),(R Z1603 u79 79),(R Z2351 u14 14),Z3430⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1844 u44 44) u164 164),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3668⟩⟩,⟨⟨⟨Z182,(R (R Z3978 u15 15) u79 79),Z182,Z182⟩,Z1231,Z2044,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z533 u15 15),Z4164,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1511,Z2251,Z3296⟩,⟨(R u114 Z922 114),(R Z1654 u92 92),(R u78 Z2373 78),Z3496⟩,⟨(R u85 Z1104 85),(R u37 Z1879 37),(R (R Z2776 u50 50) u53 53),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

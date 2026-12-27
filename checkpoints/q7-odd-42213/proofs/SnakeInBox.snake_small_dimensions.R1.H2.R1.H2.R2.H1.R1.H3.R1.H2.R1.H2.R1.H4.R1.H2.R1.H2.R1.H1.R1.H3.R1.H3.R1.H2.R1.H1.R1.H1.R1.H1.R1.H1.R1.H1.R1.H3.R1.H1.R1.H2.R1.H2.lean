import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 1532079) (lf 15906480325) (lf 62129856946225)) (node (lf 110512261111943) (lf 106114751766697) (lf 5704933395) (lf 17114718399)) (node (lf 47832447000599) (lf 68723570860085) (lf 8255152219) (lf 3309861)) (node (lf 15100813457) (lf 117111478853765) (lf 53332488618016) (lf 3309933))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 14966989007) (lf 67076786634802)) (node (lf 13758472325) (lf 11289668611578937106450) (lf 119311307415701) (lf 16980517089)) (node (lf 1253401) (lf 12953559213) (lf 68725987057741) (lf 3162419)) (node (lf 11342749829) (lf 118211393167559) (lf 7449894983) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 139653010145376) (lf 9597689991) (lf 9597689991)) (lf 11879702671) (lf 44535388905489) (lf 17114783927)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 9076798002144061571222) (lf 3219847)) (node (lf 972865490711117960) (lf 11732696719620923932718) (lf 139103053717709) (lf 3227973)) (node (lf 10846928735012546469894) (lf 468414498119122952) (lf 62129453998121) (lf 1474612))) (node (node (lf 40133315338245) (lf 26941055115281) (lf 132505178595473) (lf 68726792364093)) (node (lf 117110136283283) (lf 9076653868811560468630) (lf 123709622493337) (lf 3277079)) (node (lf 990895282853200020) (lf 35738289143856) (lf 140202833862875) (lf 3293521)) (node (lf 468400752277356552) (lf 181425459019852) (lf 1957999) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 8707854109071898083468) (lf 508967238012370992)) (node (lf 92919001325701) (lf 132504104607917) (lf 14698586323) (lf 17114833137)) (node (lf 10256777027746147745798) (lf 68723570810925) (lf 14832853147) (lf 3326247)) (node (lf 123708011454617) (lf 954875284611965060) (lf 15101272273) (lf 3342703))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 16040714439) (lf 2023603)) (node (lf 113811198713999) (lf 12550856883) (lf 990909030104334484) (lf 16712081601)) (node (lf 17593863946248) (lf 16980091061) (lf 12839492374438441861196) (lf 3244349)) (node (lf 12148056197) (lf 117661570236615) (lf 60480119652422) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 139654889193596) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 53331750363153) (lf 2056315)) (node (lf 5570224147) (lf 30239992635415) (lf 123709622509781) (lf 3293443)) (node (lf 14698111123) (lf 106115691372719) (lf 1826911) (lf 3211591)) (node (lf 100617059360903) (lf 119310502125705) (lf 68727060930605) (lf 1736788))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 123709085556881) (lf 68726725247036)) (node (lf 99516071190661) (lf 8254890043) (lf 136904298930377) (lf 3277083)) (node (lf 1318945) (lf 869299194305052832) (lf 140202699612375) (lf 3277149)) (node (lf 792726454291169416) (lf 14631420108) (lf 69826572574799) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (lf 4094009357) (lf 7449747535) (lf 132507057660081)) (node (lf 110511187435657) (lf 132504104607889) (lf 14698569875) (lf 17114800353)) (node (lf 100615582834823) (lf 106115557187765) (lf 16846119067) (lf 3260715)) (node (lf 29139809902597) (lf 43435608825863) (lf 15906414757) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 123159664394326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 8781650092566125265038) (lf 1859795)) (node (lf 44532435656713) (lf 32988906012708) (lf 52232641372183) (lf 1144052860462170304)) (node (lf 119307280507017) (lf 35738356244535) (lf 15101305051) (lf 3162431)) (node (lf 25841275035655) (lf 1646665) (lf 8121098345) (lf 116558433779736))) (node (node (lf 13355901063) (lf 1450033) (lf 101553901283135817486237712) (lf 8523833435)) (node (lf 14161207443) (lf 30239925518358) (lf 123709622509769) (lf 3178761)) (node (lf 10805747853) (lf 140200551833775) (lf 69825498701911) (lf 3162443)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 1639371844329504812) (lf 2031736))) (node (node (lf 79790579942186610048679940) (lf 91880723694654925561987088) (lf 132505178546321) (lf 2089087)) (node (lf 14295408773) (lf 4501284810151336230938) (lf 9150593986187843240136) (lf 3211553)) (node (lf 53330676293649) (lf 46734143692805) (lf 1843297) (lf 3244383)) (node (lf 96768366002312) (lf 7315529805) (lf 13503584177088541343790) (lf 136351522422836)))) (node (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 7449862223) (lf 1007667)) (node (lf 7379454317793297612932) (lf 3959857203) (lf 5704925252) (lf 17114603713)) (node (lf 118209782145159) (lf 16980091067) (lf 68725987057755) (lf 3211569)) (node (lf 99517413531813) (lf 5839118407) (lf 129757540286628) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 62128917192783) (lf 17114800375)) (node (lf 7674566190327676371080) (lf 4026966052) (lf 51682885550102) (lf 1135043461647171776)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 139103322218709) (lf 3326271)) (node (lf 2751782919) (lf 44535120453641) (lf 8121032745) (lf 136349643374616))) (node (node (lf 22541666164743) (lf 35737416622097) (lf 132505178595529) (lf 17114816731)) (node (lf 99516071190675) (lf 1107989974220161190) (lf 119311441666201) (lf 3326217)) (node (lf 14832607393) (lf 35738356260913) (lf 12913153249393756520526) (lf 3293515)) (node (lf 216195324652584968) (lf 972891882211803272) (lf 16175177901) (lf 105564391079976))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 8855446076609772716176) (lf 69827176546398)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 9150593986187708924056) (lf 3326241)) (node (lf 10805780625) (lf 117111747322053) (lf 53332555735073) (lf 3178861)) (node (lf 483375) (lf 3984911095072614285324) (lf 131957436039342) (lf 109963377180726))))) (node (node (node (node (node (lf 155653) (lf 138550679928886) (lf 155653) (lf 155653)) (lf 12483674284) (lf 13758931085) (lf 62129722499121)) (node (lf 84122371432581) (lf 97318390276241) (lf 6107619411) (lf 17114587327)) (node (lf 47832446984211) (lf 35738221977645) (lf 6376087635) (lf 3326245)) (node (lf 15101075617) (lf 13490495621) (lf 15101321433) (lf 3342701))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 16040730831) (lf 2056439)) (node (lf 918828891648401540) (lf 12282405043) (lf 990910679573217476) (lf 16980517057)) (node (lf 18143619768329) (lf 16980123837) (lf 68725718556749) (lf 3227955)) (node (lf 99517413499013) (lf 113812943986823) (lf 7449894951) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 62128917192781) (lf 16577650871)) (node (lf 1204243) (lf 846776247694688404) (lf 9076770979996205891734) (lf 3227907)) (node (lf 155035032051730) (lf 11732696719070832541742) (lf 14832804045) (lf 3260741)) (node (lf 100617059377319) (lf 468418346611163144) (lf 66527500509225) (lf 1490998))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 123709085556937) (lf 68727664902236)) (node (lf 10268876933) (lf 1531963) (lf 136903762026697) (lf 3293463)) (node (lf 990895282853200012) (lf 35738289143840) (lf 123710025162959) (lf 3178845)) (node (lf 97318121824421) (lf 1695949) (lf 8523751535) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 1695823) (lf 508966138500743216)) (node (lf 110511187370117) (lf 132503030833297) (lf 14295916691) (lf 17114833121)) (node (lf 10256777044238822162438) (lf 11658630518499585720364) (lf 14967070931) (lf 3162411)) (node (lf 1008911880453030032) (lf 1630279) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 11074183301) (lf 136353669906516) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 13893165199) (lf 2056419)) (node (lf 113261375774854) (lf 12282388627) (lf 990910679573102740) (lf 16711950529)) (node (lf 2147688456) (lf 16980091053) (lf 12839492372788973043788) (lf 3277117)) (node (lf 810742502202318980) (lf 113263121064070) (lf 60480119652390) (lf 100065759117336))) (node (node (lf 11208351879) (lf 12819226767) (lf 62127843385361) (lf 8523849851)) (node (lf 369322658980085779) (lf 34638307581975) (lf 119311441764553) (lf 3318163)) (node (lf 14698373275) (lf 140200686117047) (lf 53332690034775) (lf 3227975)) (node (lf 95668787273862) (lf 119310502109321) (lf 62129722466349) (lf 1753174))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 132505178579089) (lf 16980598973)) (node (lf 117108257235077) (lf 4228341811) (lf 123709622395033) (lf 3293467)) (node (lf 35736342700049) (lf 1613893) (lf 140202699579599) (lf 3293533)) (node (lf 96768366002340) (lf 1679437) (lf 69826572574767) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 6375989319) (lf 1085498367919390896)) (node (lf 110512261177481) (lf 8855301943827497320616) (lf 1744981) (lf 17114800321)) (node (lf 118207768879239) (lf 12953559227) (lf 9224371956933029675162) (lf 3309867)) (node (lf 29140078338053) (lf 5839069255) (lf 15839543492) (lf 1179664))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 1712209) (lf 1859763)) (node (lf 44533509529617) (lf 4026966066) (lf 51682885648454) (lf 1144052860462039232)) (node (lf 119307280490633) (lf 69823350956091) (lf 139103053766869) (lf 3211583)) (node (lf 3154452519) (lf 44535120453701) (lf 7584161865) (lf 117657945423896))) (node (node (lf 13356032135) (lf 35737416622121) (lf 101553901350691461298487312) (lf 8523833403)) (node (lf 14161240211) (lf 34088551759894) (lf 136904298930391) (lf 3211529)) (node (lf 12684894357) (lf 1144019871287689390) (lf 69825498701903) (lf 3195211)) (node (lf 22542605918217) (lf 936859236700815496) (lf 1639378441399271468) (lf 2064508))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 132506252353681) (lf 69827243663455)) (node (lf 14295670933) (lf 12819341499) (lf 8265118743802991411352) (lf 3244321)) (node (lf 1297071879269580816) (lf 1459212463857270853) (lf 53332690051153) (lf 3277151)) (node (lf 96768365985928) (lf 6241755205) (lf 140203907735759) (lf 138550545711156)))) (node (node (node (node (lf 306264566675865605) (lf 123158724870216) (lf 306264566675865605) (lf 306264566675865605)) (lf 15906250925) (lf 7449731087) (lf 811091)) (node (lf 9731940485) (lf 3557187603) (lf 6174711876) (lf 16980582641)) (node (lf 819738705199775878) (lf 106115557138605) (lf 68725718605909) (lf 3260721)) (node (lf 11611218085) (lf 5302181895) (lf 15839297700) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 53331750412305) (lf 16712130775)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 119311441649815) (lf 3162371)) (node (lf 972865490711134356) (lf 69823216705591) (lf 15101305045) (lf 3350935)) (node (lf 30239724199943) (lf 57729796874309) (lf 7047028777) (lf 138548666662936))) (node (node (lf 40133852209159) (lf 62126769446959) (lf 114912858284177) (lf 17114816699)) (node (lf 117108257235091) (lf 1107989974220161174) (lf 136903762043033) (lf 3162391)) (node (lf 12684796045) (lf 35738356260897) (lf 12913288357932669026382) (lf 3342667)) (node (lf 468400752277372964) (lf 647245) (lf 16980484301) (lf 109962437656616))) (node (node (lf 110510650499207) (lf 132503030849705) (lf 1728595) (lf 69827176546366)) (node (lf 47830433718291) (lf 1548349) (lf 1794139) (lf 3178789)) (node (lf 12953329817) (lf 13758963909) (lf 53332622934096) (lf 3195245)) (node (lf 163831125229612) (lf 15906513101) (lf 139654017433774) (lf 116560447045686))))) (node (node (node (node (node (lf 141838207991812) (lf 139650191573046) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 14832738445) (lf 508967238281003088)) (node (lf 92918464454789) (lf 132503030833321) (lf 5839151123) (lf 9408965512754617893054)) (node (lf 47832446984199) (lf 68723839311925) (lf 4501428942933745877018) (lf 3211559)) (node (lf 106113677861009) (lf 14295867589) (lf 15101321425) (lf 3211631))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 14027448463) (lf 2023651)) (node (lf 96216999387271) (lf 12550840499) (lf 990910679573217428) (lf 16980385985)) (node (lf 2147688470) (lf 12685058221) (lf 12839366271999406669900) (lf 3309875)) (node (lf 12148121765) (lf 118210990497927) (lf 6644359207) (lf 1245208))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 53331750395921) (lf 2039929)) (node (lf 1812127763) (lf 103366241058964) (lf 9076798002144061472918) (lf 3252619)) (node (lf 155037179535378) (lf 106115691405495) (lf 16980353237) (lf 3293509)) (node (lf 96218610196615) (lf 468418346611146760) (lf 1941613) (lf 1572928))) (node (node (lf 40133852209157) (lf 35737416605713) (lf 132505178579145) (lf 68727664902204)) (node (lf 12147957909) (lf 4228358203) (lf 119311307448473) (lf 3326231)) (node (lf 990895282450497676) (lf 35738289045536) (lf 140202833862871) (lf 3195229)) (node (lf 92919941079177) (lf 1794253) (lf 7584211023) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 123158187999296) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 5436465223) (lf 16175177937)) (node (lf 110512261111941) (lf 106114751733905) (lf 14698602707) (lf 17114833089)) (node (lf 100615582834835) (lf 11658900736126696767532) (lf 14967070875) (lf 3195179)) (node (lf 1351717) (lf 47834058006599) (lf 1859683) (lf 3187075))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 14966972559) (lf 2056403)) (node (lf 1187857) (lf 1482805) (lf 1761367) (lf 16175079617)) (node (lf 88520954929301) (lf 9298023808194401697964) (lf 12839492374438441812044) (lf 3309885)) (node (lf 1368103) (lf 117661167575174) (lf 57181181886502) (lf 105563317338136))) (node (node (lf 13355835527) (lf 16040452239) (lf 62128917192721) (lf 8389615707)) (node (lf 10134659219) (lf 34088551858214) (lf 136903762043093) (lf 3326211)) (node (lf 119859250946194) (lf 140200686117039) (lf 69825498701915) (lf 3293511)) (node (lf 100067236438150) (lf 119311039013001) (lf 1639378441600868428) (lf 1835104))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 132506252353737) (lf 16980484285)) (node (lf 117110136316053) (lf 4228341787) (lf 136904298930329) (lf 3326235)) (node (lf 53328528744465) (lf 46734412161093) (lf 1008928926708973774) (lf 3342685)) (node (lf 792726454291169416) (lf 5436448837) (lf 8523735119) (lf 123157382692916)))) (node (node (node (node (lf 2483134469) (lf 139650862661696) (lf 2483134469) (lf 2483134469)) (lf 3984766962290204639244) (lf 7449731143) (lf 1007715)) (node (lf 110512261243017) (lf 1466419) (lf 50583239802948) (lf 17114734817)) (node (lf 118209782161559) (lf 12685107381) (lf 1810525) (lf 3326251)) (node (lf 1315075283132653572) (lf 47833655336967) (lf 15839543460) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 53331750412361) (lf 1728691)) (node (lf 114910844559501) (lf 3557179428) (lf 51682885648406) (lf 1144052859925168320)) (node (lf 119307817394313) (lf 35738356211759) (lf 14832853205) (lf 3277119)) (node (lf 30239321546759) (lf 40136939708425) (lf 7584161833) (lf 123155503644696))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 101553901350691461298454544) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 123709622509721) (lf 3227913)) (node (lf 14832378005) (lf 1144019321196298414) (lf 69825364451415) (lf 3244363)) (node (lf 26940786663433) (lf 972888033719779464) (lf 16980517101) (lf 2080894))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191824) (lf 8855446076609906966728) (lf 69827243532351)) (node (lf 117110136283269) (lf 12685107355) (lf 9150593986187843240088) (lf 3277089)) (node (lf 1297089471455625232) (lf 1459208065542299652) (lf 53332690051105) (lf 3293535)) (node (lf 385069) (lf 7315497029) (lf 140203907735727) (lf 139650057355316)))) (node (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 4058707078566841466894) (lf 811059)) (node (lf 11611021453) (lf 3959873587) (lf 121510599237843) (lf 16980582625)) (node (lf 963853893275631750) (lf 12953559221) (lf 53332555767885) (lf 3309873)) (node (lf 99517145063557) (lf 5839052807) (lf 7449944135) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 53331750395977) (lf 16712130743)) (node (lf 7674638256168252850316) (lf 103366241173668) (lf 9076798002144061571270) (lf 3187075)) (node (lf 972861642219094152) (lf 69823216672815) (lf 15101305037) (lf 3178821)) (node (lf 3691372583) (lf 44535120437257) (lf 66528037642313) (lf 139648178307096))) (node (node (lf 40134925950983) (lf 62125695688721) (lf 132506252353743) (lf 2072701)) (node (lf 12147925139) (lf 1107986125593821334) (lf 123709622493385) (lf 3211543)) (node (lf 846764701211852940) (lf 35738356162593) (lf 12913288357382577635406) (lf 3178833)) (node (lf 468396903785332744) (lf 745549) (lf 16980484269) (lf 117659019165736))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 5839167571) (lf 69827176415294)) (node (lf 30238247673863) (lf 35738222026805) (lf 6376104027) (lf 3195173)) (node (lf 15100813465) (lf 112713432342661) (lf 53332622934048) (lf 3244397)) (node (lf 1433773) (lf 14027432077) (lf 1974385) (lf 117659958689846))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 15906480269) (lf 508967238281003056)) (node (lf 110510650499205) (lf 106114751766673) (lf 14430150867) (lf 17114833145)) (node (lf 10256632912558071889926) (lf 68723839311917) (lf 14967087323) (lf 3227943)) (node (lf 123705863905425) (lf 14295801989) (lf 15101305041) (lf 3285391))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 14966972615) (lf 2023635)) (node (lf 113809185431687) (lf 12148170899) (lf 972894631594852500) (lf 16712081633)) (node (lf 1677901832) (lf 139100905971885) (lf 12839492374438441861204) (lf 3178813)) (node (lf 11611185285) (lf 118211393151111) (lf 7449665575) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 139654620758136) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 62128917192777) (lf 16712122584)) (node (lf 3422740499) (lf 1499191) (lf 9076798001593970114710) (lf 3260675)) (node (lf 155037179789339) (lf 140200686117051) (lf 16980353229) (lf 3342661)) (node (lf 100616656707719) (lf 119311039013063) (lf 68727060930637) (lf 1638472))) (node (node (lf 40134925950981) (lf 62126769446957) (lf 114912724066449) (lf 68727664771132)) (node (lf 14295441557) (lf 4094124083) (lf 136903762026649) (lf 3162395)) (node (lf 990895282853150860) (lf 35738154827808) (lf 140202833862863) (lf 3244381)) (node (lf 97318121808009) (lf 1794255) (lf 7584210991) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 131954281152576) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 6376005711) (lf 16175177905)) (node (lf 92919001391241) (lf 132504104607913) (lf 14430134419) (lf 17114800369)) (node (lf 118207768879251) (lf 11658900734477227950124) (lf 14698569883) (lf 3244331)) (node (lf 29140078370853) (lf 5302198343) (lf 15906660517) (lf 3219847))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 16040714383) (lf 2056371)) (node (lf 26940249612297) (lf 33538661834789) (lf 52232641470487) (lf 1144052860462170336)) (node (lf 119307280507029) (lf 1564735) (lf 123709890978005) (lf 3326269)) (node (lf 30239724216359) (lf 117661570228358) (lf 60480119423014) (lf 109961363914776))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 101553310987325458780586000) (lf 8389615675)) (node (lf 10403111059) (lf 34088551858198) (lf 119311441764505) (lf 3350935)) (node (lf 10403094669) (lf 140200551866551) (lf 53332690001999) (lf 3342663)) (node (lf 1384489) (lf 972891882211819716) (lf 1639378441600868396) (lf 1966192))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 123709085524113) (lf 1139548160517701820)) (node (lf 12147925125) (lf 8254906427) (lf 136903761928345) (lf 3178785)) (node (lf 53330676293657) (lf 42336097181701) (lf 1144037465621479630) (lf 3211615)) (node (lf 92919873962120) (lf 6241787981) (lf 8523735087) (lf 131953475846196)))) (node (node (node (node (lf 4630618117) (lf 116561655005256) (lf 4630618117) (lf 4630618117)) (lf 11879686309) (lf 5302181903) (lf 1007699)) (node (lf 7379454313395251101828) (lf 3691421747) (lf 6174711890) (lf 17114734785)) (node (lf 118209782145171) (lf 139100906021045) (lf 53332555817045) (lf 3178801)) (node (lf 1315079681447600132) (lf 4899528711) (lf 15168209060) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 62127843434569) (lf 1126035161941164210)) (node (lf 6493974569610265067656) (lf 32988906012708) (lf 47834259308566) (lf 1144050660901912768)) (node (lf 720660063086346376) (lf 69823350956087) (lf 123709890928845) (lf 3309887)) (node (lf 3691323431) (lf 57729796874311) (lf 8121032777) (lf 131951596797976))) (node (node (lf 1122313) (lf 62125695688745) (lf 123709085573321) (lf 16980598971)) (node (lf 10268876947) (lf 855784546461073558) (lf 136903762043081) (lf 3293449)) (node (lf 12684894349) (lf 1581121) (lf 69825364418639) (lf 3260747)) (node (lf 26940786647049) (lf 972891882211819656) (lf 16175177933) (lf 100066832859176))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 8855446076609906933904) (lf 69826438225983)) (node (lf 1237015) (lf 12819325083) (lf 9150593986187843141784) (lf 3293473)) (node (lf 1297089473536073744) (lf 1459212463857246212) (lf 53332689952801) (lf 3318163)) (node (lf 483373) (lf 7315628109) (lf 140203773255855) (lf 105565330604086)))) (node (node (node (node (lf 10000343173) (lf 136352864600136) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 14027448519) (lf 679987)) (node (lf 13758505101) (lf 3691405331) (lf 121510599237781) (lf 16980582593)) (node (lf 963870385950048390) (lf 139101174472885) (lf 68725987057749) (lf 3326257)) (node (lf 12148088997) (lf 12027664488512367419398) (lf 7047012391) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 62127843418185) (lf 17114783959)) (node (lf 7674638256168252850312) (lf 103366241173652) (lf 8191327264458147414166) (lf 3195139)) (node (lf 972865490711134344) (lf 11732417495893935570990) (lf 16980386013) (lf 3195205)) (node (lf 3691307015) (lf 468418346611163204) (lf 66528037642281) (lf 1376296))) (node (node (lf 13745036271621) (lf 35737416605737) (lf 123709085573265) (lf 68727731888189)) (node (lf 14295408787) (lf 1107989974220062870) (lf 136904298930389) (lf 3227927)) (node (lf 990879889287708812) (lf 35738221944865) (lf 123710025195735) (lf 3211601)) (node (lf 468400752277372936) (lf 745551) (lf 1135039063399170220) (lf 123156577386536))) (node (node (lf 110511187370119) (lf 132504104607919) (lf 6107603027) (lf 69826371108926)) (node (lf 47830433718279) (lf 68723839311931) (lf 6241869907) (lf 3227941)) (node (lf 12953329809) (lf 14295834821) (lf 53332622835744) (lf 3260781)) (node (lf 1532077) (lf 14832738501) (lf 62129856946257) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca425c3930965 0x2002426c3990a9e 0x18a416f484f8b62 0xc9416242d785ae) (w 0xb6a16fc0ef0346 0x67416248518546 0x192c33e485381de 0x215e23e84b490ab)) (q (w 0x216610e821f02b9 0x216e33186170929 0xd1e1a3834d0405 0x321a6c6170cf9) (w 0x28a42ec07f0116 0xa5c15944038806 0x218618e82be90bf 0x218e31f856b0979))) (q (q (w 0x21962d6861d05a1 0xb32433c3930971 0x6540fd833d035e 0x1af436286fb0e1e) (w 0x21a600286bb0d86 0x19ea435c1010249 0xbd40a6486d8bc6 0xb3a437c15f02ce)) (q (w 0x187c25a48718c32 0x21d606f800c90e7 0x125a43bc297059d 0x18fc260487988fa) (w 0x364074800c90f7 0x12fc31384c490fb 0x13162b183a1097f 0x21fe07a8381094d)))) (q (q (q (w 0x220627384ef102d 0x220440f84e51055 0x1ebc27187b09103 0x1292440c8810f72) (w 0x1a743f9488381da 0x204a3f8c7f10fda 0x2052442c6930d0e 0x221644288490d3e)) (q (w 0x1dfa443c78f0ea5 0x6243e6477f8f0e 0x222e2d886089113 0x223640d84d91061) (w 0x223426a84eb1031 0x201c2728808911b 0x224630b8678911f 0xde425148938966))) (q (q (w 0x201c275880c912b 0x1f1c27587cc912f 0x226e1d284be9133 0x41a44ec3370cf9) (w 0x3943e0489f8dba 0x228e31482be9143 0x80a452c6dd0211 0x8cc16648a78502)) (q (w 0xde42554233846e 0x22a614b82b4846f 0x22ae28a85c50cdd 0x22b640b80ed0fd1) (w 0x20ba365c6cb0dc5 0x20a2371c7f501da 0x1d62457c7ef01da 0x7ec1f087130eee))))) (q (q (q (q (w 0x22ce2fa82029163 0xafa45ac1c705b9 0x38400648b7854e 0x105c20d88929173) (w 0x106e1d2800c882f 0x1c52449c1990589 0x129238ac1fb0d9e 0x190416d48bb890e)) (q (w 0x22fe0e382d6917b 0x1b7a460c32f06c9 0x39c3f546df8f16 0x151425247eb81ca) (w 0x23162a183e89187 0x1b3c37248c78a6a 0x80a464c1070dcb 0x37c25548cb842e))) (q (q (w 0xafa466c3790a86 0x70c16b48cf8652 0x234e1a7820291a3 0xdfc16186350951) (w 0xa3c0f948d5833e 0x23660be87cc91af 0x226a46dc47d0931 0x5f409c489b8abe)) (q (w 0x237e328867c91bb 0x2386313863505b9 0x1262471c64105b9 0x1c4c0fd48e58c3e) (w 0x12440a485128e27 0xa040cc81f28293 0x44c087800c8923 0x5ec072814091cf)))) (q (q (q (w 0x23ae32182dc91d3 0x32467c2a3119d 0x7c2476c111021a 0x3d445c48ef851e) (w 0x23c61c283e89173 0x129a11bc543046d 0x36c00648f386fe 0x9ac1b248f581d6)) (q (w 0x23e62e2859491ef 0x129a47dc09b016d 0x192c33348fd870e 0x24061fd859291ff) (w 0x128a481c33706c9 0xcdc1664905870a 0x91411e8368920f 0x242e06b800c9213))) (q (q (w 0x38c0a0490d81c6 0x244620085de921f 0xfa2489c37f0b2d 0x138c32349158912) (w 0x246630f82b2922f 0x241248dc0cd0019 0x186444e49058a82 0x247e0368790923b)) (q (w 0x1c3c490c78b0d85 0x1cf41bb4923800a 0x24961f087510d7a 0x164c2cb82210bbd) (w 0xc5c1938202924f 0x1449087549253 0x640ee492187c2 0x1afc360889e9257)))))) (q (q (q (q (q (w 0xa5c15846c1800a 0x24b615182c0913f 0x164a497c5510965 0xa5c16649318bb6) (w 0xc6419582029267 0x24d612380aa8633 0x352366c6cf0d99 0x183c48846cf854e)) (q (w 0x16540f985970436 0x23e4331460f833e 0x24de06e800c9223 0x1cf41ba493981de) (w 0xf843a8893b8d7a 0x22de06e88b6927b 0x233a49fc2a90405 0x11f4259494181de))) (q (q (w 0x251632586629287 0x12624a3c3371265 0x5bc2be49498c36 0x253618286669297) (w 0xd8a4a7c4470b01 0x196c1014951860a 0x2556182836692a7 0x9ac0ef495782de)) (q (w 0x111c1e149598b82 0x2576037895b8b82 0x12e24afc1010f85 0xa5c16849618202) (w 0x25862a8896092c7 0x15fa4b2c5c90cc9 0x9441b34967888e 0x25ae2e081de92d3)))) (q (q (q (w 0x4a24b6c6010cc9 0x11342bf496f81ee 0x25ce2e2866292e3 0x124bac30510bd) (w 0x125a361c6c50d86 0x6342cd46c58c3e 0x1b1415a49778b8a 0x25ee0b7812a92f3)) (q (w 0x11f44bec101096d 0x260601781aa92ff 0x198a4c1c0f70249 0x78c2cd498587ea) (w 0x261e3bc85d083c7 0x26261f087510d7a 0x324c5c2a30579 0xa341b4498d854e))) (q (q (w 0x248e49181fa931f 0xb1415f81a91319 0x26460d2898a931b 0x1f124c9c4010711) (w 0x11242c049958d52 0x266630c82b2932f 0xefa4a6c94d060a 0x1c3c0fd499b888e)) (q (w 0x267630e82cc8e1f 0x267e24b86170cc5 0xf824d0c06f0781 0xc4410147558eaa) (w 0xc9418a82029347 0x269e30b8666934b 0x239415a49a9892a 0x26b601582be9357))))) (q (q (q (q (w 0x6524d7c21d057d 0x1aec35e89b18df6 0x5bc3e249b3800a 0x111c2268798936b) (w 0x26e62ee866e936f 0x12624ddc5dd0b29 0x186433e49bd86d6 0x270628e8494937f)) (q (w 0x1af635e86bb0009 0x24ec35d49c381fa 0x147c43c46bb800a 0x271607e81289277) (w 0xcfa4e3c69f0f89 0x1a1c3ea49c98e66 0x273623e84b69397 0x21124e7c1010f95))) (q (q (w 0x14cc1f449d18aa2 0x122c00649d38a82 0x275e0d4800c93ab 0x276625b861f05a1) (w 0x344edc3870b2d 0x277e30f84b693bb 0x191a4f0c10113b1 0xbc00649e3899a)) (q (w 0xacc30c866693cb 0x1b9e3c686e693cf 0x12aa4f4c5510af5 0xdfc25149eb870e) (w 0x122c155863693db 0x27c62a8857c93df 0x191a4f9c4e70c8d 0x20c05c49f589b6)))) (q (q (q (w 0x27e6277864693ef 0x177a4c0c9810b25 0x22743e249fb8446 0x27fe24384c093fb) (w 0x28062e483090cc9 0x221e1f088870edd 0x26c4fb455d8aba 0xbd617a832c93ef)) (q (w 0x1e4a196c0950281 0x9a41b34a0382e2 0x281e22387ce940b 0x1f52504c4470af5) (w 0xc6c4d14a0b8aa2 0x28360d482c09347 0x191a507c18d0571 0x121c2534a1189da))) (q (q (w 0x25ae037896a9427 0x191a50ac06f03bd 0x186c2d44a1789d2 0x19e250dc4b71433) (w 0x7fc1494a1d8bc6 0x80a50fc23f06a6 0x4721a2c3450692 0x262a510c009000e)) (q (w 0x12f24d6c2a3135a 0x130a511c48d0abe 0x28963218117091e 0x1e62513c1170019) (w 0x80a514c06f00d2 0x1cfa189c3130642 0x14c16e473f8f1e 0x17bc4584a2b80a2))))))) (q (q (q (q (q (q (w 0x186c2d64a2d8bda 0x28c60db85ae945f 0xb02519c045027d 0x28d607481410042) (w 0x19e251bc6150b51 0x4440e54a398c96 0x28ee16c82db047a 0xb7251ec08b121d)) (q (w 0x29060d68a3f81ee 0x290e09f801f0275 0xf12522c0e50589 0x28bc25b4a478896) (w 0x292e26489fe9493 0x293600f80210589 0x232a527c5c50b31 0x3b425348cb847e))) (q (q (w 0x294e2f18a3894a3 0xb0252ac6330579 0x121c5284a578c66 0x1b36366800494a3) (w 0x12da52cc06d0789 0x11bc05f4a5b8726 0x297e1c985ae94bb 0x234a530c2f306a5)) (q (w 0x91416e48d386a2 0x2984531c2a310a2 0x26bc1604a6190a2 0x29962b2887a935f) (w 0x6b4533c32f05ad 0x29ae2f1860694d3 0x1e7a536c5e10d09 0x2142537c26b04d2)))) (q (q (q (w 0x19243374a7191a6 0x85c1494a738b8a 0xa8c53082be94eb 0x29c63208a7094c3) (w 0xf5a53bc5e314bd 0x12c05b4a7988da 0x13c16c4a7b808a 0x29fe225879094fb)) (q (w 0x129a540c5390949 0x9b44074a838046 0x192c33d4a858f2e 0x2a262e3893c950f) (w 0x2a2e2e185bf1039 0x47e15182a7023d 0x24d2201c0290805 0x134426249358096))) (q (q (w 0x2a3631e8850898b 0x29424f1c63b13c5 0x3944304a51899e 0x27de0bc89f690c3) (w 0x29da20bc557082d 0x1b240024a778b66 0x1afe35f80048d93 0x7ea002c6c70009)) (q (w 0x1c340fd46c78e16 0x7ee38881fa8e17 0xa82386c7230541 0x1c8415047118e4a) (w 0x1c863a883e08543 0xf82391c75307c1 0x1d641f047258eae 0xf863ad83e08ea3))))) (q (q (q (q (w 0x1b6a398c78d0e61 0x1e3436346db8f1a 0xa863c682a08d8f 0x1bf2390c78d0e41) (w 0x1e3c3b246fd8f1e 0x1d5e3c7877a8ea7 0x1c2a35fc78f0d7d 0x1e3c391470b8f1e)) (q (w 0x1b563c586d48e47 0x1c1a37fc78b0dfd 0x1e2c3a047078f16 0x1d2e3c5874a8e83) (w 0x1d0a386c78b0e19 0x1e1c38d47438f0e 0x163c380048e37 0x1c920fdc78703f5))) (q (q (w 0x1ddc36b47258f0e 0x1bae3bb86ea8daf 0x1d1237bc7770ded 0x1ddc3a647458eee) (w 0x1d663bb87608e9b 0x1dd23adc7770ed5 0x1ddc36447618eee 0x1d463bb87508d93)) (q (w 0x1c0a39cc73b0e71 0x1cec37647038e76 0x1c2639d87088ddb 0x1cba36cc73b0db1) (w 0x1cec37c472f8e76 0x1c7e39d871e8df3 0x248a39dc61d0569 0x6443b2c29b0532)))) (q (q (q (w 0xfa23b5c2b90566 0xb023bac5610ace 0x22f23bbc19f054e 0xe54361477b91a6) (w 0x1e1e25a84b9090a 0xd923c5c5e30fdd 0x444006478d84de 0xa8c0ce82c08f1f)) (q (w 0x2a460e3800c951f 0x253a549c36b0951 0x92c05b4a9582de 0xac15e4a97847e) (w 0x120423f89209533 0x2a7622383c49537 0x248a54fc8e50565 0x80a550c1b30372))) (q (q (w 0x1b0a13ec28704fa 0xcbc1b44aa381f2 0x2a9e2a688de954b 0x2aa621c844307c1) (w 0x19e2062c0c50289 0x182a555caa90ca2 0x77a455c5811156 0xd9a556c1290596)) (q (w 0x143704aaf84d6 0x1e042e946e18216 0xfd424d4ab18ea2 0x2ad614f82ce9567) (w 0x145c24a4ab781f2 0x145c2a6857c9573 0x1f0c1a587d49577 0x2afe2b483e8957b)))))) (q (q (q (q (q (w 0x1caa560c61f059d 0xc3e187872b83f6 0xf42561c1b70b59 0x3cc2524ac58746) (w 0xe844314ac78a8a 0x15062a0889490c7 0x22563028a730cf1 0xb42539c6190599)) (q (w 0x21c0604ac9836a 0x194c19f4acb8136 0x110c2c04acd8e72 0x2a8e07e8aa2959f) (w 0x1e4a568c5e30c09 0x147c2c04ad382fe 0x1b1c393830a95ab 0xda41a586ae95af))) (q (q (w 0xd040fd873495b3 0x199a56ec2e515b7 0x18fc3424adf8c9e 0x289e08c8a2695c3) (w 0x2b8e116822f0cf5 0x2b96116822f0cfd 0x8b41158a7315c5 0x2b9e363871694e7)) (q (w 0x1c843ae4ae984ea 0xa7419d82cc95d7 0x2bbe15182be95db 0x2bc624384cb0981) (w 0x2bce175870d0e1d 0x16b257ac2491251 0x1c7c1f04af78c3a 0x2bee11682cc95f3)))) (q (q (q (w 0x2b7a57ec2090cd1 0xf42d64aff85fe 0x2c0e031812a9603 0x104c582c4190b51) (w 0x2c0601d8b00960f 0x1142584c32f0599 0x2002585c3df07ba 0x2c3640187f70d46)) (q (w 0xccc587c6530cf9 0x1a24346880e9623 0x205435188449627 0x1a5c4244b159626) (w 0x2c5e58a88431026 0xd8a58cc4870951 0x1bc1e14b1b85f6 0x15fc2088678963b))) (q (q (w 0xccc1b14b1f8aa6 0x2c8e037812a9643 0x125a592c0591389 0x82c57e4b278192) (w 0x2ca6321885095fb 0x12a2595c54910a9 0x19f2596c48701e6 0x152425f4b2f865e)) (q (w 0x2cce07b8b318716 0x19ea59ac5530cf9 0xfc442d4b378ca6 0x84c4c44b3987da) (w 0x2cf632686669677 0x1c4a590c2ff1641 0xd9259fc25304be 0x1cd41a14b418672))))) (q (q (q (q (w 0x2d1631586849687 0x190c1d281190985 0x2d2624384c6968f 0x19ba5a5cb111161) (w 0x247416746578cae 0xc740798aee923b 0x2d3e0db81dc969b 0x12fa5a8c47b0929)) (q (w 0xfa25a9c0f70716 0x1d425aac45908ca 0x1d525abc5530a9a 0x2ae25acc5530a9a) (w 0x13342524ab988fe 0x147c2be4b5b890e 0x1116222858096bb 0x9fe144827f0405))) (q (q (w 0x131a144c62f0581 0x200a5afc0f70716 0xc741624b618a3e 0x2d961d083e896c7) (w 0xd9a43fc48710fd 0xcdc48e4b67860e 0x1ec23883d6923b 0xf5c01183ce96d3)) (q (w 0x2db607084a696d7 0x76a54cca99057d 0x10c1e84b6f836e 0xe9408c84be96e3) (w 0x2dd604f816696e7 0x2dde07989a5057d 0x15fa57ccaf904e5 0x2de621a83bf0826)))) (q (q (q (w 0x15fa5bdc5030c41 0xfc1cf4b07960e 0x2dfe3a2878096fb 0x2e0e2e88b8186ea) (w 0x2e1619a81bd0599 0x2a8c5c3c1bf05a1 0x2e26389870f0d92 0x2e2e208840d0b51)) (q (w 0x2140064b07960e 0x7405e408580f2 0x9941b34b8d817e 0x2e3e0e182d884cb) (w 0x19925c8c5690979 0x10a41d54b93860a 0x261e3638986972b 0x5b45cbc4490afd))) (q (q (w 0x2e6e2ea866e9733 0x2e760d680f705ad 0xeba5cfc0e5057d 0x1fc0064ba1884e) (w 0x22c07481409747 0x2e9e08a813a974b 0x16bc5d4ca690cf5 0xeaa5d5c64b0bc6)) (q (w 0x13042618563008e 0x2ebe2e2859a975b 0x2ec616e80450279 0x5025d9c1150981) (w 0x23842614bb58106 0xdac52748e1822a 0x2ede21383aa949f 0x2ee62f2838f0b51)))))))) (q (q (q (q (q (q (q (w 0x1f6a5ddc5e30cfd 0x10c0a04bbd8b6e 0x295c2cb4bbf8276 0x2f0e31285969783) (w 0x10542f586531161 0x2f16259867f0cfa 0xda25e3c4890951 0x28bc4254bc98642)) (q (w 0x3dc16b81ad145f 0x21545e5c867065e 0x1f825e6c3930b6e 0x16442544bcf8b7a) (w 0xafc31786350cde 0x38c04181368b23 0x2f4e07a8a0c97a3 0x12aa5eac4870985))) (q (q (w 0x29f45464bd786fe 0x72a53ec2a30c7a 0x13c0064bd9809e 0x2f762f4867897b7) (w 0x2f7e07d80ff0d99 0x1e1e3aa83e10f0e 0xe3420bc4170839 0x1bfc3aa441d8bd2)) (q (w 0x2f8e1b584a297c3 0x191a5f2c4870945 0x3bc5064be789ae 0x27b626e89ec97d3) (w 0x22ea5ebc4dd17ad 0x1ac5234beb8992 0x2fb611e81ca948f 0x2f525f7c3251321)))) (q (q (q (w 0x152c2be4bf18232 0x14844a74bf38a32 0xc1c57e836697eb 0x13f4281849697ef) (w 0x128c01684a497f3 0xafc15389e497f7 0x5bc0924bfd858a 0x25b64b6867a97ff)) (q (w 0x12aa441c4e11105 0xb12600c0f10702 0x2844374c03833e 0x301e11081aa980b) (w 0x652604c5450cdd 0xdfc2cd4c0b8dfe 0x59c00e8138981b 0x109c261401d81c6))) (q (q (w 0xffc2534c0f8982 0x9a41b243ff894a 0x304e2f085a89823 0x21b260ac64b1139) (w 0x14dc2554c17866e 0x12f402884c09833 0x30761d384be9837 0x4a260fc5d50b29)) (q (w 0x154460a4c2180d6 0x309607388c29847 0xf62613c487099e 0x27c4374c2988b2) (w 0x30b6231858a9857 0x30be231837b07a1 0x300a618c5e3150d 0x226c1f44c33863a))))) (q (q (q (q (w 0x122c252489b898a 0x158c0898c1c986b 0xe94617889a983b 0x177a44dc07f0226) (w 0x122c4794c2f844a 0x30e602b8138986f 0x144a61dc33706c1 0x2592289c5610cb2)) (q (w 0xcdc1674561860e 0x30f60808965852e 0x30fe137844b0c11 0x1822620c48d1835) (w 0x27c0604c4384d6 0x311e04d815c988b 0x12fc03f842107a1 0x3ac47e4c498226))) (q (q (w 0x312e1d584bc91fb 0x31360bd80e502c1 0x22ee07684cf1175 0xb825f2c37f17c9) (w 0x12342604c4f865e 0x314e318859298a3 0x18c42cb8c070b25 0x315623683d8980f)) (q (w 0x4fa62bc0db186d 0x316e0888c5980fe 0x182a5d8c1111761 0x16b262ec66f0b8a) (w 0xd2c16b4c5f835a 0x318e04a83d898c3 0xb02632c5390945 0x11c4704c6781da)))) (q (q (q (w 0x15ba634c643008a 0x18f44f94c6b87ca 0x31be31982dc98db 0xaca4ffc64313fd) (w 0x15242c54c71852a 0x31d631e864698e7 0x14543374c7789de 0x67c06c82c098f3)) (q (w 0x31f604a813e98f7 0x67c4964c7f89d6 0x128625085969903 0x57a641c87305a1) (w 0x27d2642c53d013e 0xa9415e49f58c86 0x9dc4534c87833e 0xfdc27e83e0914f))) (q (q (w 0xcec19e88b09913 0x16b411a81c09917 0xfcc1df4c8d8b52 0x323e2e3843f0cc6) (w 0x32461e181230afd 0x324e15180f30581 0x1e925dcc5b31771 0xc6432b4c9582de)) (q (w 0x147c4d446578406 0x326618285d2992f 0x118e22b846307d1 0x2e423b2c7650565) (w 0x199a5c8c63f091a 0x13940a04c9b8612 0x2442784c9d812a 0x1b0264fc1370276)))))) (q (q (q (q (q (w 0xae414b829b0032 0x135425f4ca18566 0x2b240ca4ca3822a 0x1c3c36486ff020a) (w 0x83c3344ca58e26 0x93421785f8994f 0xc2465382b09953 0xb4401f84b69957)) (q (w 0xdac2cd4cad820a 0x2fc0a880ba995f 0x22d608c88b482a3 0x21fa658c9af14e1) (w 0x1594651487f8996 0x32d60748a8e9967 0x4aa448c8910969 0x31a409f4cb780d2))) (q (q (w 0x32e631a82c098d3 0x32ee24384cb11e5 0x14542e282fb0cdd 0x5c42c0860b06ce) (w 0xefa65ec26f089a 0x18b42634cbf87ea 0x154450e4cc18d0a 0x154433c4cc38c96)) (q (w 0x17443324cc58c96 0x33261888c86998f 0x4da665c4e511e5 0x12a2666c11100fa) (w 0x4046414ccf86fe 0x334e39c83e099a3 0xcb266ac2a905b1 0x254278432d89d6)))) (q (q (q (w 0x2e6a66bc13b026e 0x2b3a5cdc4950a2a 0xfbc2954cd98a3a 0x33762a8894a99b7) (w 0x2c7c2068617125d 0x3386219857e99bf 0x30ba671c53b0949 0x132c5f24c2f880e)) (q (w 0x315e2728c5697cb 0x22d25f8c64317e1 0xc7462648b58c86 0x32160c08c84989b) (w 0x226a470c64311c1 0x83464c489b89b2 0x33961338b669933 0x11da20ec5570839))) (q (q (w 0x31ea23bc47907c6 0x148c59c4479854e 0x31ee2a8884a9673 0x3220ec4370839) (w 0x14741f04ce78102 0x16e45de4ce98a2e 0x28a448f87ae977b 0x28a623e884a923f)) (q (w 0x33ae0dc805903b9 0x1e02676c10110ad 0x1bc0934cef8eb2 0x12da679c10119e3) (w 0x33d61c9848501f6 0x33de17282e70599 0x8b44cec99d0b55 0xe4c2d44cf9845e))))) (q (q (q (q (w 0xefc23d8a9299f7 0x4040934a938966 0x18de320863699fb 0x125a67fc03b0b5d) (w 0x3ec25a4d018c36 0x34161cc89209a07 0x341e42b84b301f6 0x3426391876f0ab5)) (q (w 0x342e31f848d098d 0x3436081829f05a1 0x343e29189850929 0xe344a1840f0785) (w 0x344e10381969a23 0x2ed268ac6fb032d 0x36409d4bb581d2 0x6240a04d17821e))) (q (q (w 0x282c3e54d1989c2 0x347623c800c9a37 0x347e22684491039 0x125c24d83711535) (w 0x1822690c6610b8e 0x2f72691c22b046a 0x82c5584bdd8c2e 0x199a692c6050c12)) (q (w 0x5ac1324d27860e 0x13c02984be84cb 0x10c02384be9a53 0x19442aa86789a57) (w 0x34be438867a9a5b 0x34c62aa85571161 0xfa2699c2990565 0x12a269ac46908be)))) (q (q (q (w 0xfbc2be4d378c62 0x133c41a4d398afe 0x139c3d948358f72 0x184a41ac835099a) (w 0x71c0f84d3b8baa 0x136c3d84d3d80fa 0x3dc25a4d3f904a 0x350e39287689a83)) (q (w 0x141c2b74d4599b6 0x35261cb85ac9a8f 0x20d632288351a7d 0xac013814d02c9) (w 0x85c30941658012 0x1af436842178442 0x4fa69fc0750da3 0x7026a5c179011e))) (q (q (w 0x1822383c70f0e0e 0x145c2be4d4d888e 0x154433f4d4f8a96 0xd9c1988b3e9aa3) (w 0xe341df4d5386c6 0x18742d54d55886a 0x6dc6acc2d11aaf 0x6f419e89329ab7)) (q (w 0x190c08b84c09abb 0x19bc3dd4d5f891e 0x326b0c5150a3e 0x29fc3d74d63811a) (w 0x34ac09c4a7f8f6e 0x4544ff4d658226 0x1c843b1852493ff 0x35a620f83aa9acf))))))) (q (q (q (q (q (q (w 0x17a433c840f0c09 0x2d0e0fd8b429ad7 0x35b62a7854b0ea9 0xb5c3bd81c3127d) (w 0x35be0748a0c927f 0x24826b8c8d30d09 0x13942554d7386da 0xe061c080eb1aeb)) (q (w 0x35de14b8101059d 0xb726bccd1b10a9 0x168c1664d7b822a 0x35fe2a88a289afb) (w 0x360609f80cd0281 0x113a6c1c1b71265 0x18ec5f34d8595d6 0x36262e488b09b0f))) (q (q (w 0xb6a6c5c1b703bd 0xb4a5ecc2d917b2 0x3ac68c4d8d8cee 0x363e07581409a33) (w 0xae26c8c393077d 0x32ba6c9c93d0032 0x1a40ef4caf831a 0x26064c085949b2b)) (q (w 0x4da6cbc4850c41 0x40c25a4d9981c6 0x28ce0278a329b37 0x24726cec115027d) (w 0x4e248ec5510202 0xb326cfc179121a 0x2b044be4da1937e 0x12c41694da38202)))) (q (q (q (w 0xbf418187149b4b 0x36a61a6884a9b4f 0xd926d5c51f1299 0x2bdc4834dad82de) (w 0x1b343a74daf836e 0x1afc4524db1873e 0x36ce0c881e0914b 0x1ca517c393145d)) (q (w 0x41452446d18da2 0x1bfc3874a49873a 0x193428d86629b6b 0x6dc57b82cc9b6f) (w 0x3dc533834c95ef 0x36e631482bc94cf 0xb4a6ddc5491b41 0x1bc0f04dbd836e))) (q (q (w 0x36bc6d28da09b7f 0xeaa6d2c1b7066e 0x179c4584dc180a6 0x371632586649b87) (w 0xe4c2d98c910971 0x15444b34c91888e 0x372619b867e9b8f 0x28b26e5c3371861)) (q (w 0x6dc53b4dcd8a32 0x212c30d8cfa94ef 0x3746073813a9b9f 0xeaa6e9c47b092d) (w 0x1945514dd5809a 0x37660c685989baf 0x6aa6edcaa30e1d 0x3e40924ddd8056))))) (q (q (q (q (w 0x2f362a88bcc9bbf 0xb326f0c2990561 0x2bb45744de3853a 0x154c2f6867895db) (w 0x1b343a383769bcb 0x37a614d86e09bcf 0x114a6f5c5a703b9 0xccc59b4aeb95d6)) (q (w 0x10345ee84b29bdb 0x37be1188d9497bb 0xf126f8c069089d 0x11bc2c54df380de) (w 0x37de11881de9beb 0x37e638781b50d85 0x198a6fdc26b06c1 0x2aa26fec64d09fa))) (q (q (w 0x37fe2be857f0a32 0x380632783010cc9 0xfc42e94e039162 0x381e10488b09c0b) (w 0xd82704c5c91915 0x15fa705c30704ce 0x82c3024e0d9552 0x1c3a708c6091c1f)) (q (w 0x5bc4a84e138daa 0x385e28e85809c2b 0x386617e825b1161 0x181270dc2ed028d) (w 0x38762e3866307de 0xdac2078413077d 0xce419987129c3f 0x388e51b886c9c43)))) (q (q (q (w 0xf82712c47d1a1d 0x3c44f54e27882a 0x38ae0728cd69c53 0x2874716c6150b55) (w 0x6dc6864e2f8bc6 0x38ce03683c29c63 0x111271ac1b7145d 0x41436144458a42)) (q (w 0x302e605870e9c6f 0x16aa71cc1bf1491 0x4f271dc2310472 0x10cc1e84e3d81d6) (w 0x3906109860a9c7f 0x131a721c17b1ba1 0x5c46084e458c6a 0x16407f81269823))) (q (q (w 0x106420786089c8f 0x392e00c81e09c93 0x1882726c5c70c15 0x105451c4e4f8a02) (w 0x394e2ab84b31ca3 0x395639287690a51 0xf541e9846d09e9 0xf7e1ef85289caf)) (q (w 0x1c4272cc51b1679 0x14f41f44e5b85d6 0x2f7c6744e5d8a62 0x125c2ba854f024a) (w 0xfc0ee4e5f88fa 0x398e3b185289cc3 0x33a433c8acd0cfd 0x210435088449ccb)))))) (q (q (q (q (q (w 0x399c34587cc9ccf 0x9ac1ae867f1ccf 0x7740f0816f0b4e 0x1aec00980191606) (w 0x3ec23e84b30726 0x331a734c3f301fe 0x39b63bc8e6b8c9e 0x39be28d87211162)) (q (w 0x6cc135825f0fa6 0x2c0c0ee81e106be 0xe6435d80130032 0x1992738c3f30726) (w 0x39a47384e738c9e 0x12cc24b84990f8a 0x215c07f80fb08fa 0x39c635287cc9cd3))) (q (q (w 0x1a343ea83571cca 0x640ee81b30b4e 0xe4c1cc86bb0026 0x215c07f80fb0202) (w 0x125c24c83f30966 0xe4c35d4e6588fa 0x12cc07f80fb1ceb 0xc741b44e7787e6)) (q (w 0x1f4c51c8e79957a 0x7840b482510b4e 0x4c00c8b0303ba 0x125c24c8e651cee) (w 0x11f425988570202 0x39ee34c87fe9ccb 0xf82732ce651cd1 0x2f7c35d8b1d081e)))) (q (q (q (w 0x1c82734c4b101f6 0x9ac7338e7d8aae 0x197429487630f8a 0x168c3104e678aea) (w 0x1c847378e629cff 0x1b1c06282f09cc7 0x19942e887790dce 0x16a43e9861d0c2a)) (q (w 0x97c1ae8e630832 0x399c3e2835f04d6 0x31611585750962 0x772733c5e31a49) (w 0x4c00c81e1018a 0x391c1f98e691606 0x11f424b849917f2 0x39f43b140c59cca))) (q (q (w 0x197434685290faa 0xb9c73f8a869cfb 0x192c4588e6305ca 0x5dc2ad826d04c2) (w 0xf8439286f90ee6 0x774115857508fa 0x1f4c73c855703c2 0x9442ba81691cfa)) (q (w 0x2c0c062835703c2 0x40473480130032 0xfcc7238e6517f2 0x31623e84970932) (w 0x104c03780631279 0xfcc06284b7024e 0x11f424b849917f2 0xbfc73540c59cca))))) (q (q (q (q (w 0x19d42d2862084c3 0x1c9619b867a8ceb 0x1dce0ee8d1303bd 0x344e00983b50d75) (w 0x104c00983b51279 0x4aa732c4b7024e 0x397c2ba8e6b8026 0x397e23e8499092e)) (q (w 0x3992062c0c50f7d 0x12641f9885717f2 0xb4a73cc47d092e 0x34be6978e7d8b4e) (w 0x125a73fc26f0c15 0x11f442b84991cee 0x1cae395830c9cef 0x169c33f4e818412))) (q (q (w 0xd7c15c87c09d07 0x6458181e10f8a 0x11f424c8e770026 0xa647404e85818a) (w 0xd5c3e082b50572 0x28e420a88b09d03 0x3a261cc88b09d0f 0xc247438abd06d1)) (q (w 0xad415c829905f6 0x8ac740851b0f82 0x640ee81e104a2 0x125c24c816907e6) (w 0x3a1473b80631606 0x11f442b84b30202 0x39a47324e77818a 0x12641f98bf91c8e)))) (q (q (q (w 0x39a673b847d092e 0xf82388c6c90e21 0x15542ab864b1c4a 0x31606287c09d03) (w 0x7841158b051161 0xa641048b0583ba 0x31415a82b90c3a 0xfcc00c84b103c2)) (q (w 0x125c24c8bf9024e 0x11f473b8e6900c6 0x7742d38d24818b 0x39de0b785809cd3) (w 0x19f433f85011c4d 0x3a1a713c6c91c42 0x3a1651c88550472 0x1eea743c0c50f7d))) (q (q (w 0x3a2e3da87bd0d16 0x1882746c68b0fa9 0x14046968e8f8b42 0x1d9c749c5291d23) (w 0x1aec1ba80c70e82 0x1d9e259803d07e6 0x37aa74ac3931279 0x3a540098deb8032)) (q (w 0x3a5e28d8a39082a 0x1d9a467c0e5119d 0x11f442b84b30726 0xb5c1978e828ecf) (w 0x6dc3fb4e83835a 0x11f425980f71d06 0x1c347488e889d07 0x2c4412f8da50e1e))))))))) (q (q (q (q (q (q (q (q (w 0x7840ee822b1d06 0x1d9c00180130032 0x215c23e84b307e6 0x11f425983f31d2e) (w 0x1f3474687d28e1b 0xb2616486208ecf 0x1d9a741c6cb020d 0xa8c65847678e1a)) (q (w 0x1f9c40a87f701ca 0xfcc1cc893c9963 0x22c417f8e629d13 0xbfc7394e638a36) (w 0x1d5c130870a9ce7 0x9ac1cc8e6284c3 0x7840ee822b04be 0x1d5e1f980130032))) (q (q (w 0x1d5c731c3931d11 0x32c628d80f71962 0xe4c0db892b0d75 0xe34490492b9a26) (w 0x40c4954e8986e2 0x1c343b38cb11d2f 0xf424b849907e6 0x1e9442b847d0966)) (q (w 0x16943b9470d9d0e 0x14043a386210e06 0x1aec49e8375018e 0x210a3b3c03d07e6) (w 0x20ea658c6a50d5a 0x32c474cc83f0d46 0x39a4136844e9963 0x1c843ae8cb103c2)))) (q (q (q (w 0x640ee85a71a5a 0xe4c42b83f30ece 0x1d7623e84b30732 0x344c49e80c71d21) (w 0xe4c1cc875d0026 0x11f4259803d07e6 0x3a34420475d90ae 0x1d743e987678d1a)) (q (w 0x10546f58e948ebb 0x32c623e84b31472 0xc745778e7b1009 0x1a643fa4aef81ca) (w 0x3a5c3f6caef0fda 0x12cc01e83f31962 0x1d7428d885708fa 0x105451c87ec95df))) (q (q (w 0xed4689893d0206 0x1d7428d8aef0026 0xfcc74387a50e1a 0x12cc01e84970932) (w 0x389a1dac85708fa 0x18341e7470d8d9a 0xca42b88d610d6e 0x22c2306c51f0f76)) (q (w 0x18823aec3990366 0xc08347ed85d2 0x2bbe674893d0dca 0x192433c889d082a) (w 0xfcc1b587af0c1a 0x1eb428b803d0716 0xfcc5774cb18ce2 0x4c7254aef8a2e))))) (q (q (q (q (w 0x2bbc001892a9ac3 0x3a1c514884d127a 0x11f4259803d07e6 0xb6a495c51710ae) (w 0xa8c4304deb8696 0x126449583b49c4f 0x2eea1dac47d092e 0xb6a495ce2f14d2)) (q (w 0x188e3118649165e 0x2cfa725c34505b5 0xa8c4714e699d06 0x3a0e0c387929cf7) (w 0x1b0274ac6890f6d 0x11f42598e97807a 0x3a1c3d24e9b90ae 0x63c18182b89d3b))) (q (q (w 0x7841ac89be9d3f 0x4c00c82b50572 0x126474f83f30e1a 0x63c10482b88e1b) (w 0x105432883e09d43 0x782751c67f0cfa 0x34b449e4ea58416 0x3a9e1c983990bc6)) (q (w 0x19fc32884151ca9 0xe4c1ba4ea98cfa 0x3aa471087451d57 0xad40c787c51d5b) (w 0x19742598e9b0536 0x11f424b849907e6 0x3a2419d88de9d5f 0x22a40c786bb10d2)))) (q (q (q (w 0x12cc01e82970206 0x125c24c83f310ae 0x3abe75788df88fa 0x18643508a1d101d) (w 0x64438682b5101a 0xf424b8eaf0006 0xed442b847d0966 0x64446f4eaf9d0e)) (q (w 0xcec58748df9152 0xa5c0c78868961f 0x3abe3528eae90d3 0x1f32758c5dd0b31) (w 0x3ab44094eaf9d5e 0x125c24c83f30966 0xc047424ead88fa 0xacc7568eb38a36))) (q (q (w 0x6440c78e9b0536 0x125c24c83f30966 0xc247424ead88fa 0xa6438688130a36) (w 0x3ab415a82b90536 0xfcc42b84b3007a 0x3a1623e84970932 0xa6c1598eb30fa5)) (q (w 0x125c24c83f30966 0x28e41864ead88fa 0x3a8436387270b4e 0x7740f082990456) (w 0x64400982b50572 0x3ace23e84990966 0xa6c15a818f1d59 0x3a141ab8eb31d36)))))) (q (q (q (q (q (w 0x3a1c75783b511be 0x396c20a87509d0b 0x396e30c89bf0cf2 0x24f23aec75d03b9) (w 0x19f2756c84d1096 0x3ab2757c65305ca 0x147428b84990322 0x3a6a75ac47d092e)) (q (w 0xad414d870d1d66 0x12cc01e84971d6a 0xed446f885708fa 0x15fa386ce851d0e) (w 0x1a2c41d48df881a 0xf40c886c09d0b 0x4c73481e09d37 0x3a6c15a82991d2e))) (q (q (w 0x19046f54e69807a 0xfcc0c88e749bd7 0x12641f98e749d2f 0x12cc01e8e75892e) (w 0xc3274dc85708fa 0x1b1c3ae87270a36 0x7740f08ea10456 0xae414c8e9b0026)) (q (w 0xfcc7348e97056a 0x12cc01e84970932 0x2112734c85708fa 0x17542d086071d0a) (w 0x16341b585990b8a 0x1f4c23e85010c42 0x3a161298305031a 0x1c843a1838d06e9)))) (q (q (q (w 0xfcc29487630ed2 0x1c3c3a08eaa8a53 0xbf418285291d0a 0x1f52294c18f07e6) (w 0x1f4c3e287438d1a 0xacc2948e630a36 0x39a4001829b056a 0x11f425984970932)) (q (w 0x14a63868e87076a 0x1c3613182570e1d 0x1d52734c3f70ba5 0x166a742c5230a36) (w 0xc046f04e978baa 0xf7e1ed83de9bc3 0x125c24c83f30d75 0x3aae0c888a89d37))) (q (q (w 0x39d6755847d1ce9 0x39d2759c3f50cd1 0x188273ac1050206 0x198a75ac2cd05de) (w 0x39d41da4eb78c32 0x11f429488570966 0x1aec6898db28a53 0x39d60018eac9b67)) (q (w 0x3a8415a82990eb9 0x1aec6898db30322 0x11f4259803d1cea 0x147428b8a2910ae) (w 0x11f424b847d0932 0x1a243f745298a52 0xed26d9c7f50fe6 0x1a243e743b58a52))))) (q (q (q (q (w 0xdb41ca8e888a53 0x3a8629487d29ceb 0x21143508d1b1081 0xed42568ea11092) (w 0x398601c8e609d5b 0x12dc01d803503b9 0xfcc72a4e619cc2 0x125c75dc4991d73)) (q (w 0xed42a885550aae 0x2032756c47d1d5a 0x395275ec6a10d46 0xfcc558860b0ae6) (w 0x125c24c8bf91d3e 0xed423e826b1c92 0x2a842d54ead9d5a 0x3b0635288409d7f))) (q (q (w 0x20fa3b3c7670f89 0x1d9c42488130d32 0x3b1634687c49d87 0x12b476187d31a36) (w 0x1f12761cead076a 0x15447568e719ce2 0x3ab63e98ec3076a 0x32a360c6c1096d)) (q (w 0x40c25b4ec38206 0x3b260db82d09d8f 0x3b2e20984191461 0xa6c35d8e890d81) (w 0x28b42d746c188fa 0x22c43b781b30ab6 0x74c1e14e898e46 0x3b363a383750b5e)))) (q (q (q (w 0x3b3e38a81b30b5d 0x3a2420784191d9a 0xacc0c783011cc6 0x148c28f86c1056a) (w 0x11f424c8bf9092e 0x95c12a84528d83 0x1d7c0d883c303be 0x1c8c458839500ba)) (q (w 0x1c3466341b1927a 0xdd43a287410f02 0xd401d83c303be 0x6c4209840f096e) (w 0x63c30c8299055e 0x106467f4cc79cc2 0xc0473181b1096e 0x39840c78cc70566))) (q (q (w 0x125c291851f0d82 0x6c623e849917f2 0xa64184875d1609 0x4c15a82b90c3a) (w 0x2fe429181b10322 0x6c623e84970932 0x1b061ca805d0781 0x148c129826b1cdd)) (q (w 0xd84710855a8ebb 0x1d44391876f0eba 0x1d7629184fd0a3e 0x3ab41da8e870361) (w 0x10643668ecc8363 0x12dc7448103081e 0x148c0c783011cc6 0x22a45fc82b30a3e))))))) (q (q (q (q (q (q (w 0x32b475584970932 0x3ab41da847d052e 0x1a843e741b18362 0x331e3a28700960b) (w 0xf0c3b98cff86ea 0x103c25b80350076 0x12da730c0010826 0xe5402e87730076)) (q (w 0x39843a8893d0e02 0x18ac2c943958002 0x1f0c46787a49cc3 0x6c474387d30f82) (w 0x39be7658d089cc7 0x77255ac1031569 0x343436680190026 0xf84765c1b71d5b))) (q (q (w 0x39bc2ab847d072a 0x125c24c83f317f2 0x6c43e04ecd88fa 0x3b4e135860a9da3) (w 0x398a6ecc5c51bb1 0xed40d88ecd9d9a 0x3b5e14e86209dab 0x3b660e7865d1da9)) (q (w 0x1fb275ac29d1d69 0x3ab41f04edb853a 0x292424b84990a3a 0x3b642a7854b036e) (w 0xed423e865d1cc6 0x83c0cb4a49839e 0x3b764a287d29db3 0x1e9276bc64f1dad)))) (q (q (q (w 0x389c3e14edf9112 0x3b8e12883689dc3 0x4ec02b83c31131 0x3dc072817b026e) (w 0x3424209840f096e 0x24ec29183b517f2 0x1f140e7847d092e 0x1ed434c87bc9dcb)) (q (w 0x1f140e780c51dca 0x73c7684ee59276 0x292652487d31dca 0x3b463e08ee10f49) (w 0x11f474083951d95 0x73c1da85550362 0x12647688ecb8a46 0x6c4062847d10f2))) (q (q (w 0x3b340e78a490f8a 0x6c41da8a490aa2 0x98436e4a49839e 0x5d41b24261820e) (w 0xd0c1e1806d03aa 0x1d1c37b873506ea 0x6cc38a871303f6 0x104c20784190b5e)) (q (w 0x1cd618382ff1a12 0x754766c17506cd 0x1d141ba83c300da 0x17443c187810df2) (w 0x16a42d786150cca 0xdd471981749da3 0x1ccc39b873f0dee 0x97c1b083670686))))) (q (q (q (q (w 0x310c76881f703ea 0x3424209840f0832 0x2fe424c80c50e6a 0x125c291893b076a) (w 0x1cd60e78a4908fa 0x94c12f826b04c1 0x4c3ab81e1096e 0xe5449d80030032)) (q (w 0x2fe424b85230932 0x3141da81b11492 0x3a22130c47d039e 0x5d23abc2ff060e) (w 0x83c1b381e100da 0x1d5c3ae866504be 0x3a0449e86f90726 0x98439a85570c96))) (q (q (w 0xed45fc8499018a 0x11f424b85231276 0x1c4a062c1cf1492 0x3b2c7374175866a) (w 0x148c49d8bf90932 0xed4062847d092e 0xe5475640c5839e 0x147467481b70932)) (q (w 0x3b542a7854b10f2 0xed423e80c51cc6 0x2a1a062c1cf0362 0x34220d8c2350462) (w 0xa5c65642619916 0xed604a8c54872b 0x1cd60cd85d90b29 0x166a3abc0c50f7d)))) (q (q (q (w 0x229a3aec19b0bb2 0x168c76d4a499992 0xa94459868498ab 0x2c0464648b38c5e) (w 0x38ce04d8030995b 0x2f02731c3050cd1 0x18641584bc1833e 0x3a262d282d09cdf)) (q (w 0x3ab617e83030e25 0x29e2765c2310b5d 0x300a53cc4eb012a 0x13ac1da4ed18652) (w 0x3b560bc8792876b 0x3b6e0b48581089a 0x1a243c98cbd0f9d 0x1efa770c65502f2))) (q (q (w 0x397c3dd4ee59806 0x3ba672f87ac9dcf 0xcc41b18c550599 0x171438a8605053a) (w 0x22ac337825b04ce 0x397c3d58e950652 0x3b9c32a868d1dd2 0x15cc28f851508fa)) (q (w 0x21e42a78ce90aea 0xca40728ee498ab 0x147c0628c550fa6 0x67c4c54c5590f2) (w 0x3a743e983291d2b 0x1f4a772c8790a3e 0x147c62a8ee5119e 0x25fc3e14c5590f2)))))) (q (q (q (q (q (w 0x13f468484130f4a 0x181a772c8790a46 0x3b943e94ee78cc2 0x3ba61f984989dcb) (w 0x3a2c4bf84131d75 0x315443c84fd08fa 0x315477287c30cba 0x11f47748d0892ff)) (q (w 0x3a2e62a887909fa 0x1f1a75dccd70fbd 0xcb409b80571a22 0x124c0728ebb0eae) (w 0x23640628645095a 0x3a2c20989cd01ee 0xd8a4bfc97f18aa 0x31543e64d1185fe))) (q (q (w 0xb740d685ae9d17 0x104c20c89cd01ee 0x21e429184fd1a12 0x2e3a75dc2a30c82) (w 0x26944494b8f91a6 0x3aea449c35111a6 0x238a4bfc97f18aa 0x1a2c3e948e3838e)) (q (w 0x1f04745897f18ab 0x21e428f87cc92ff 0x3aee007893c9d17 0x80a45fc111117d) (w 0x3b0a772c27b050a 0x643618ab51c36 0xe5414b82b50932 0x1e9270dc6ed08fa)))) (q (q (q (w 0x40473c4e5f9cbe 0x397e72f87cc9d87 0xd0a775cec50fa5 0xd9c30482e50472) (w 0x14a4776c26f0f1a 0x81470c4eef8f26 0xcbc469836506c6 0x1d5470d87c29c33)) (q (w 0x13f42a78ce90a3a 0x3bba778c97f10f2 0x1ce42ba857302f2 0x1d5470d87d31dd6) (w 0x25fc2a78ce90a3a 0x3a2c72f887909fa 0x296c75d800c9ddf 0x1e4c64f80f7021a))) (q (q (w 0x126432285291dda 0x1efc7778ccd08fa 0x386c7458eeb0fa6 0x13f44bf851d0eaa) (w 0x15d42a78ce90e72 0x12b406288790ae6 0x386e72f8ef10926 0x3445f8e190a51)) (q (w 0x386c06b80e30f7e 0x3bc477585750fa6 0x13f42a7851d018a 0x25fc7458e5f10f2) (w 0x60c3e24e198f9a 0x397e34c87c49c37 0x83c4d84e8b9c32 0x186400c86650d7a))))) (q (q (q (q (w 0x3ec54f82b30572 0x201a4d8c0c501fe 0x199275dc89718fa 0xdac30c818d175e) (w 0x11f424c82b30572 0x3a2c4bf8eeb860a 0x200a4bfce1918aa 0x1f5270cc7f70d1a)) (q (w 0x39ac24c497f92fe 0x33a2745c47d17be 0x3bb6745857f081a 0x24fc5e4c2811791) (w 0x1eb434687ba9ddf 0x4ac0098d069de3 0x3bce23e80ff02d2 0x38643e28abd1ddd))) (q (q (w 0x215c07b84991de6 0x145c74e847d1de2 0x25fc43c851d0a3e 0x15fc02b8e3e9c33) (w 0xf3c3d74e3f8256 0x10cc46d836b0766 0x191425684f50afe 0x12cc1c585710926)) (q (w 0x24c1ea4eef88fa 0x236c1c987af06d6 0x3a7477781710f22 0x124c32284ad09ea) (w 0x11f4259838b0ae2 0x125a777c97f1c32 0x12cc777816f1dda 0x25fc23e8e1910ae)))) (q (q (q (w 0x3bb667687a49c33 0x24fa70cc97f1c32 0x1a343f1493f91a6 0x5ec5e44eef8fb2) (w 0x1a34401834b127e 0x314777885701ee 0x15fc22687969793 0x7a2778c16902f2)) (q (w 0x71c33782210436 0x4dc07180d7001a 0x35c09d4ef38656 0x1f404a800d09e2) (w 0x2c4c7788ef30112 0x124c42b80f7127e 0x19542b88645095a 0x3bbc5e488130fee))) (q (q (w 0x31443c85150a3e 0x2f2600c8e9a9627 0xec4777c8a90932 0x3bc41c988209de3) (w 0x5ec2598e2b0fe6 0x3dc08181050d1a 0x11f4256849310ae 0x21e428f85710c8a)) (q (w 0x25fc70c8b130eae 0x3b8471547f38f8a 0x12b43e085710c8a 0x147c24987d30f7e) (w 0x25fc42b80f710f2 0x2c4e0628e190fe6 0x21e4715c51f0fa5 0x25c60b889709dc3)))))))) (q (q (q (q (q (q (q (w 0xe2c2bf843307a5 0x11f424c836b0966 0x3bce2948ee09de3 0xd7c304841515dd) (w 0x126401e85791942 0x3bc604a8ef095df 0x3bc42788d4b0f31 0x1914256849315de)) (q (w 0x215c1c980f70ae2 0x21e4589847d0966 0x25c43ab8e190242 0x1fce4bf87f31de6) (w 0xe4c3f981031ddd 0x11f42598857007a 0xdd23f9c97f1626 0x2fbc49f4aef87b6))) (q (q (w 0x215c07b8e9d0f86 0x141249fc7c112fe 0x3bb449f4b138c9a 0xa8c471493f92fe) (w 0x1f40448d1c91c7 0x1d5c07280f7026e 0x2fbe3e0885711b2 0x347634586951085)) (q (w 0x24fc4bf87f317dd 0x1fce3f987cc927f 0x3a6a5f7c90d19ad 0x126414d80191cea) (w 0x396423e82b30572 0xad26a5c03d060a 0x7a270cc4991792 0x397c3f94e758086)))) (q (q (q (w 0x12cc6a58c549ddf 0x1fcc777885708fa 0xae23f9c97f127e 0x31fc410493f9792) (w 0x1fce3f987d492ff 0x5bc2be8e8b19d1 0x3a2e2f386089793 0x3bbe19a825b06c9)) (q (w 0x32778c3710781 0x3a543e14ef3819e 0x1e9277ac757063a 0x1f043e28ef51d86) (w 0xb3c33a82d09deb 0x19e41758e8e8ceb 0x39461942eb8c96 0x332445381f29867))) (q (q (w 0x30cc3ab4e8f833e 0x30ce3e087c51dea 0x3bd60e2807d03d1 0x12da77bc4eb18b5) (w 0x35ca697c47d1a5e 0x169c6d04d7386e2 0x11f425983370cfe 0x15547324da18fe6)) (q (w 0x1fcc3258e2508fa 0x1d5c64087c29ccb 0x165c2c68c8c9df3 0x1c2424c836b033e) (w 0x1fcc062847d1d02 0x34ba77dc0ff0962 0x1e92697c7f3066e 0x399424c4efd8202))))) (q (q (q (q (w 0x39543d28efb08fa 0x155443c83f30aa2 0x1fcc23e84990aae 0x16b433982c89ccb) (w 0x67c2cb858d0b52 0xdac7328d2f0962 0x1d5c619847d0932 0x17ac33d42c98fe6)) (q (w 0x39960728ef88ce7 0xcb43e34ef98592 0x3bee6b98498865b 0x1fcc19b8ab508fa) (w 0x3a0a77fc1051866 0x4fc3e781690f1a 0x1f1c44c83b5012a 0x3bfc24c836b0f9a))) (q (q (w 0x3be419b8d2f01ee 0x15442aa85570592 0x1d5c3f98c3308fa 0x396a697ca290593) (w 0x146c2d08621018e 0x192c51c8e2510f2 0x1fcc42b847d0966 0x1de42e682149cb7)) (q (w 0x168431082a115e6 0xd743288d2d143a 0x3aa472a833906b6 0x5c1cc87a50256) (w 0x2c4423e80130032 0x1db4749401787e6 0xf458886cd0e22 0x12ca10ac47d0966)))) (q (q (q (w 0x854732847d002e 0x215c72d887907e6 0x236c3f98c330592 0x28743288e54802f) (w 0x67c74b42158732 0x3ec3dd8ea70f6e 0x12cc3ab80170006 0xdac732885708fa)) (q (w 0x21e41f982c91cb6 0x3a6a00bc8db0fe6 0x25ec65842a188fa 0x17361ab86450026) (w 0x1ebc15186230c19 0x3dc1ab86710f56 0x11f4259838b10ae 0x1914256857109ea))) (q (q (w 0x1734150460d8926 0x15c427a860d01f6 0x236c1b58879002e 0x12b42498e651a5e) (w 0x11f4259803d0c8a 0x1fcc61982c910ae 0x1f0461982c91b42 0x2f240b788de802f)) (q (w 0xac2150c47d0966 0x388454342c9841e 0x199410781948b9b 0x204a306c3050572) (w 0x1f3a388c6ad0d42 0x3dc25886ad1756 0xdc430687c514b6 0x192c00b80c508fa)))))) (q (q (q (q (q (w 0x28f448d460d8fe6 0x22641968c7f1dee 0x154446c860d0f8e 0x15541f983e10e06) (w 0xd82196c7f30aae 0xcb472a460d95c6 0x155c2aa855107e6 0x1f3443c88db0fe6)) (q (w 0xcb63e187f30aa2 0xae410780190329 0x181a3abc3050cca 0x3b2c698476d8bd6) (w 0x28041808c310bc6 0x39e43e784b11362 0xcb43d287c50d5a 0x3a0438187571c4a))) (q (q (w 0x5c46d87f30c96 0x1fcc2a887cd018a 0x15542a88eb8865b 0xcb446d87f30aae) (w 0xcb606287bf10f2 0x1ccc1758757067d 0x146c74287230dfe 0x126411c864b1c4a)) (q (w 0x11f42598a39082a 0x31423e8855092e 0xbae19680170fe6 0x1d44083829b1d21) (w 0xc0c71083990d96 0x15c41f98ea91942 0x11f4259803d0242 0x25fc3528eba820f)))) (q (q (q (w 0x2541ea47578ae2 0x1d5c0c48807112e 0x12cc1c581070726 0x1fcc23e885701ee) (w 0xdac175832d002e 0x28a2083c57111b6 0xd6c15c4757865a 0x344c74d812b0032)) (q (w 0xf41f9847d01f6 0xfcc75487a5112f 0x5c3f987570ae2 0xcb442b847d0966) (w 0x1a9438888429133 0xfcc3f982150f8a 0x237e23e84b30ae2 0x28741f082311599))) (q (q (w 0x1fcc5dd83991c5e 0x11f425988db07e6 0x1c2c4e4491b865a 0xcb444c88de92ff) (w 0x41e08388db05d6 0x3244cc1950569 0x28b433f48df80fa 0xc0c65049b19c42)) (q (w 0x26c61f987511362 0xcbc46c88bf17dd 0x12b424985171d52 0xe644d848bf8c8a) (w 0x2c4445f89b1807a 0x22fe07b812107e6 0x201c41086a31039 0x335c015890a9393))))) (q (q (q (q (w 0xf4c219857f02d2 0x25414781f31a7a 0x3a62566ce550f9e 0x27243e28acd0a2e) (w 0x191425684930732 0x3dc1c583f306d6 0x12cc3ab88bf1256 0x1fcc23e885701ee)) (q (w 0x236c175832d002e 0x225c75448bf820e 0x26c244bc3f30f6a 0x2c4444b85170542) (w 0xa8642b847d0966 0x395c0b680930f2d 0x124c3d6880f1c7e 0xe2c1b58645095a))) (q (q (w 0x1eda44bc47d0966 0xcfa4e4c7bb0d46 0x187414c89bf1c76 0x27246838019056a) (w 0xf41cc8ce90e72 0x1f3428b87c7112e 0xa8442b847d0966 0x13d43f98a2905d6)) (q (w 0x41c2498645095a 0xcb446d83f3117e 0x1f3428b891b002e 0x5c51482eb0542) (w 0xcb446d8107117e 0x26c2083c7c30fe6 0x21e2150c5171622 0x8543f04107820e)))) (q (q (q (w 0x1f8c24c83f30d42 0x12cc00b87f31a96 0x15c4196885708fa 0x242a10ac107018a) (w 0x62477b813b1486 0x1f6c27582150fb2 0x3dc3eb8e9d0eae 0xcb4062810710ae)) (q (w 0x65210ac47d092e 0x24ac3f042eb841a 0x1f8c15087d90d46 0x3a1c3f9851f11b6) (w 0x215c25980f70fae 0x11f410a87df065a 0x125c0628107002e 0xfbc1df40c588fa))) (q (q (w 0x8562588674820f 0xad41f980191241 0x85425b81030932 0xe5414b85550aae) (w 0x31400b87f308fa 0x1c3c19e8ea2842b 0x6410686cd0d86 0xfcc65082b51d5e)) (q (w 0x250c42b81030932 0xe5414b8121042a 0x31400b87f308fa 0x5c10a8eec802f) (w 0x5e23e8497018a 0x3160be84ed0275 0xa8c4d78e4b14c1 0xa861098ad6842b))))))) (q (q (q (q (q (q (w 0x5c3e8432d8472 0x13d62a48a6c872b 0x26940ce88ed14c5 0xa8c0728b9f125a) (w 0x147c4f846758c7a 0x8fc73a811c8eaf 0xa8c4d281c305b2 0x37425682bb0c7a)) (q (w 0x2a4416e47e39d2a 0x320406e80ef0fc6 0xe5431e82a30cea 0x13bc63e46758f82) (w 0x1fce10288b08fc7 0x215a44bc9a51d29 0x5c44cb48bf8aa2 0x250e1f883be9237))) (q (q (w 0xaf24cbc5e3146d 0xca452249b1852a 0x29544dd82029393 0x7cc11e8929190e) (w 0x67c04a89bb83de 0x29160818d729453 0x237a536c17f06d1 0x147c24b48df8112)) (q (w 0x3944d282c49523 0x7cc0f7823d159b 0x2bce0cf847911be 0x237c4ddc19f1375) (w 0x1a9c2ef447988f2 0x165c2ca82230802 0x88e0cf8a57058a 0x165c2ca802d1325)))) (q (q (q (w 0x264e2f18cfa91bf 0x20025cfc7bd0f6e 0xe4c4be88051326 0x208a5cfc47d173e) (w 0x201c3fc88211b96 0x1a9c3558b9f103a 0x1a4411188df0b1a 0xb02111c493033e)) (q (w 0x2e7e312862911be 0x191c279869d0445 0x12b4249819f173e 0x88e57983950cea) (w 0x27ea114c2290405 0x165c5d5c59506f6 0x285c35386251b72 0x154442a4bc9833e))) (q (q (w 0x295c1e5860e97df 0x183e323819f1782 0x1ed25e0c5c71b11 0x2f2423e87bb1522) (w 0xb04314860e9867 0x26944d8460f833e 0x7bc0d681c505a2 0x374077800d0102)) (q (w 0x200a4d8c7ff0202 0x183c4d8847d1522 0x2ffa63ec19f1792 0x26c463e8c7f8202) (w 0x183c5e4819f1866 0x20404689369363 0x339a49bc80d1d1e 0xc747478853116e))))) (q (q (q (q (w 0x24dc43c851f1026 0x22fa307cbc90c1e 0x26c430749378202 0xe541118af30cea) (w 0x3449c87768c1f 0x19d64dd8081011a 0x88e3e082230c1e 0x32307c3230fcd)) (q (w 0x19ea4d8ca3d1b02 0x10443034a3d846a 0xe244934af38c16 0x175c1bd859a9793) (w 0x300c52a88de9867 0x183619c860c98fb 0x321e18289991725 0x49a650c25b0ed9))) (q (q (w 0x107c1d74cb180b6 0x2eba66bc3d507b2 0x2a7c5c98baf86d6 0x25943e14ce7860a) (w 0x34be00c8a9e9a0f 0xc14507864b19cd 0x283e34887d50446 0xe52673c9750f85)) (q (w 0x32507c7d3141e 0x283c3e64d3d9456 0x352e52d87c6941f 0x88e1118dab141d) (w 0x7bc507c23d0399 0x88c3e94d8983e6 0x368635587c48447 0x88e11183950f9a)))) (q (q (q (w 0x38fe2f183931435 0x3956291851b1161 0x2b72552c2fb1549 0x396e1688e578462) (w 0x88e3e9893b0445 0x399602b838b07a5 0xad273ac68f0fa9 0x341273cc297031a)) (q (w 0x6fc4914d05873a 0x3a0e3288a1c9d03 0x11343044e858aaa 0x1e360b8878c9d0f) (w 0x145c0a386e70df5 0x32c18182fd032a 0xad424b80030206 0x11f414b8e190566))) (q (q (w 0xad418181948dcf 0x353c7064e8f8566 0x3836181835b0e2a 0x5d2748c6c91c41) (w 0x17c09541758662 0x24fe49f8a9e9d27 0xb9474cc20d0e55 0x3a8e34e87cc9d3b)) (q (w 0x282a753c3950446 0x88c1ca8ea70d0e 0x3ae634d87ce9d53 0x1f1a75dc223072a) (w 0x18f423e89f918f6 0x3a9c1ca87c30f4a 0xe5411186870faa 0x3b2e754885693f3)))))) (q (q (q (q (q (w 0x2eea776cd7f1d4d 0x3bb43e34ef7866e 0x3aec3c68ed50fc6 0x3a9c76580f7072a) (w 0x1f143d289f9066e 0x1f5411183950d3e 0x1f8e1ca82230d0e 0x11f424c8e6b1d35)) (q (w 0x3ec07f8ebb12ce 0x3aa43f1816f024a 0x271c1ca47e39d4e 0x1b9a111c2230fc6) (w 0x40c70c46e7839e 0x27e635587cc8fc7 0x21a270cc57510d5 0x10f41e248698322))) (q (q (w 0x3a9e12881e09cd7 0x3aa625a80f71255 0x32da18fc31f0f81 0x6dc6414cb782da) (w 0x22a40e981269d77 0x3b2e080829705a2 0xb5a776c2fb0571 0x41425a4ef98492)) (q (w 0x3c064e387d09dff 0x3c0e1c181a90b2d 0x1efa782ca8b0fb5 0x1f3a783c7cf0b7e) (w 0x5c2d88f098d46 0x16dc00b4f019e02 0x3c3630a8a1c9e17 0x5a787c29b1d35)))) (q (q (q (w 0x16c400b4f118b72 0x22a4175885e9e27 0x5c2d887e09e2b 0x67c63e4f179e22) (w 0x3c0678087c498fb 0x1eb2498c37b1261 0x1f4278cc7d91452 0x3a7c3b54f1b8d36)) (q (w 0x10ee21d857e9e3b 0x3c7e034816b0255 0x360a790cc770f49 0x16d45354f23866e) (w 0xd945818e909e4b 0x3fc42b4e9184d6 0x3c9e19b87c290af 0xd9c07d83031d21))) (q (q (w 0x15440b78857024a 0xce4706485784d6 0x383678082fd0aa2 0x3c043e788571e41) (w 0x3bfc3f148578f86 0x11f442b8297117e 0xc0c15947e38aa2 0x24fa42bcbc5137e)) (q (w 0x3fc07d88571c1a 0x252c6a781250a3a 0x1544780847d02de 0x1f1c3f187be90af) (w 0x252e1f88ab08fc7 0x272c34e87e30f99 0x4a23f1c7c11e36 0x5bc5914bc580b2))))) (q (q (q (q (w 0x383602e8d729a9f 0x1f32748c181017d 0x3ab478e4eff9afe 0x5e409b4f1d8d92) (w 0x3cae02e895a9e53 0x9ac796c5c11a99 0x1a7477f89ca9e5f 0x3cce12d8eac9e63)) (q (w 0x370a3f1cf310fc5 0x27c2044dc38bca 0x176c1bd854708ce 0x3cc60b883668813) (w 0x53279ac18f0561 0x1740ef4f378a1a 0x3cee03b800c9e73 0x27fa685c5691a15))) (q (q (w 0xa8c6b749ff899e 0x29ae2d88a6a9adf 0x35c279ec5b91b15 0x18a44594d718c82) (w 0x33e60de8cf89167 0x2f72311c62f0c45 0xca445b4bdd881e 0xb142a285909e7f)) (q (w 0x344a2c8c32901e6 0x3944514d138072 0x23dc3e74f418652 0x3dc546832f0d36) (w 0x3d0e780816f024a 0x1edc7a2c5b51d51 0x3d1e34d855108fa 0x3d1c63b8f451039)))) (q (q (q (w 0x11f42a88f430d36 0x3d0e4e587e31d46 0x3c0408083371b79 0x15445dd4dbd8f86) (w 0x191a7a2c7b70f6a 0x1a747a284ef1e82 0x3c043e183370d36 0x1f8c4e58f431b7a)) (q (w 0x3bfa3f1c7bf0f8e 0x19c4904dbd8d3a 0x252e4a586089243 0x1f8e4e58dbd0fc5) (w 0x1f3a6dec93d0931 0x1f043e6869b10ae 0x3c843e348578d3a 0x215e4e587c310ae))) (q (q (w 0x3c0445f81050dcd 0x1f8c4e588571d46 0x15443c5867e8dcf 0xcdc37387f10d36) (w 0x3c0432e89cb10ae 0x19b41e5859a8dcf 0x31d474a89bb033e 0x1fe42798c748cdb)) (q (w 0x12b424981210cea 0x19b43d544f38d3a 0x4cc4dd466d9452 0x18f463a88ed042a) (w 0x19b43fc87af196a 0x1f8c373868709e6 0x1a744208c7f09e7 0x1ef2336cf010d0e)))))))))) (q (q (q (q (q (q (w 0x1a1c411866d1452 0xf4a336c7e30dce 0x1a7440d478b8746 0x1fc608088bf0cea) (w 0x1fc433a84790f5d 0x1f8c37384f30cda 0x5ac035812a88f3 0x88c2d98eb889e7)) (q (w 0x88e3e887e308f2 0x14541b58e610cdd 0x19b6109860688f3 0xad233ac5b503b5) (w 0x23b409f46e78322 0x4a402b83d28fc7 0x215e04181388fe3 0x22fe133825b0e29))) (q (q (w 0x11f446d8479092d 0x1f7e2dc87de88f3 0x1f924ddc5b90f4d 0x2f3c7824a298b72) (w 0xd6c4cc4bcf9516 0x5c3448a28996b 0x167400b4e618446 0x189431982da9d47)) (q (w 0xdac10e8b9a9dff 0x3bfc2c985951302 0x1f5a782c5d50c46 0xcbc78283370b72) (w 0x3dc4978ea30cfe 0x5c3ef8551096a 0x88c23e8f011cc2 0x85415d84789d47)))) (q (q (q (w 0x175474b85930c4a 0x154425a80f70ce2 0x11f473080170fbe 0x2e6a782cea30446) (w 0x3c145cdc36b0652 0x154425a80f70c46 0x11f473080170fbe 0x1f5a311cea30446)) (q (w 0x188c2dc859d1b92 0x39843ef8551125e 0x88c780801708fa 0x188e1118f170d42) (w 0x3a5a3ebc6890fa9 0xbec1b582b9031a 0x175423e84790932 0x1f7e2ce84b288f3))) (q (q (w 0x24ba23cc4790f81 0x3ec28e812b1a26 0x5bc46d81250afa 0x2e6a46dc55108fa) (w 0x67c60f8e970c56 0x1f3c23c862308fa 0x88e11180170b62 0x1f3a23cc2fd0565)) (q (w 0x2e6e00b86238b62 0x344e3db80951039 0xad26e4c5b11039 0x38841b24e618536) (w 0x3c0607d81249d47 0x3a8e79983031d45 0x230e06f848b1185 0x15fa782c483125d))))) (q (q (q (q (w 0x178c4484f2199be 0x3ccc1b24f438aa2 0x3d167108f3386c6 0x4ac3df80690f25) (w 0x3d2611f82029e8f 0xd8c1b382671c41 0x120c32885049e97 0x7d47564f4d8aaa)) (q (w 0x31727a2cf451e96 0xd9a62ec2fb06be 0x3d2e18182b9040e 0x29cc2f58d230475) (w 0x1c9c363833d0466 0x3abc2de8447061a 0x19c36147278aa2 0x3d462de86049e9f))) (q (q (w 0x212a7a9c16f06c5 0x3fc5e24f558906 0x32960c78ca4978b 0xd9c1b18333167d) (w 0x329614b8ca49eaf 0x15b27acc14907d1 0x24c22b6c3e307ca 0x8c05c49318c62)) (q (w 0x120c25a4f5b8052 0x366e2428d9a9ebb 0x3d7e19e81af1265 0x1f12014c02910dd) (w 0x23642c54f618d4a 0x2b260828ac89ec7 0x17541bf8c5311e5 0x14cc24484a298a7)))) (q (q (q (w 0x3d9614b8ec88a67 0x1f1a7b3c61b0965 0xaf27b4c7930892 0x7fc1aa4f6b8332) (w 0x187c425435583fa 0x3dbe30f892e9edb 0x15027b8c0ed057d 0x6dc4f0454189ca)) (q (w 0x37262db8dc893c3 0x3dce2dd85b51039 0xd327bac33b0e25 0x28bc433884b0596) (w 0x3de612983649eef 0x129409c848b1745 0x24ba1c0c4e50702 0x19fc4df82cd0b4e))) (q (q (w 0x3dee2a88337069a 0x181a7bcc3391ef1 0x3df655888b10472 0x183a62dcc5b0019) (w 0xbbc19f460f8652 0x3aa2177cbbb143a 0x3502754ca1d0c2e 0x185c4254d4188f6)) (q (w 0x6dc7174f7f943a 0x1d447aa84509f03 0x34e47108cdf0eb2 0x97c13483630afe) (w 0x182266fc55106ce 0x38162f18a6b1c0a 0x5d27c1c2391685 0x3e161b3836304ce)))))) (q (q (q (w 0x1b244258e931615 0xce40b78ead0eb2 0x120c25a80fb154e 0x350e6a1852a9617) (w 0x13942528d410701 0x35060318bde8703 0x337a749c5511e41 0x12d407f816f1616)) (q (w 0xbba790c5510906 0xbbe7178bbb0462 0x15fa7c3c6a30f89 0x39c2554a07940e) (w 0x2a4a7c5c4e51f13 0x15ec28a80e70726 0x3b43e04f8d888e 0x25de1b5897681db))) (w 0x1b452c860b03c2 0xa5984da 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(11,66527433515093),(14,66498889919009148279898245),(20,66498963746517839428862085),(66,92918531629193),(98,1121520012542263444),(118,117108257234996),(131,3837341644433029382212),(143,963869838073323654),(164,1126021967399051411),(168,7674638250120938897544),(178,8117549280517546090629),(186,1819489987813892140),(216,69827377356839),(241,1062957276078612647),(253,220455974060076),(266,9372053975570247237780),(267,1085498366040055973),(273,16979255381),(276,12483657775),(281,30239925592079),(283,972894631259349140),(304,237713202851774116047855476780),(306,292766964148019217),(318,106115355779217),(319,132504104681649),(324,138000857333908),(336,4021678471983831351342),(356,490925348289396781),(363,104465886920854),(367,12148121733),(373,1315084628981489668),(375,96114288641321680421519414),(378,9298023808193998979227),(391,4575067281746565644332),(393,12953559214),(396,16980091054),(399,139101174472756),(406,33551713172779043142451252),(418,106115691372716),(419,140200686117036),(422,69825297276990),(426,139650796011693),(448,544758000001773577653359198295),(458,136346421878869),(474,8892344063958235553945),(495,1567320846489067599),(496,224306412503116),(511,972894631594926228),(513,108313439240333),(516,139101979877521),(523,38387453479846891496267846),(525,968384434159108228),(526,572019280922140745),(541,436900846203306001),(546,563003284902903825),(561,123709689569481),(571,1080987069898621072),(572,35738087759922),(584,869294245496037512),(592,1017932827092877461),(607,999917878962077846),(610,1013428127551529110),(633,40136536694801),(634,9408965512751395758175),(649,9408852908469007302810),(660,17114833008),(665,1139531116745236676),(672,9335011883480142913689),(686,4649007398023202455628),(688,563017031214440493),(694,123160269340877),(712,16980287669),(742,14905541237436853002284),(774,572024227247915055),(775,139100905013300),(785,16107118697),(795,9408965501757622247602),(811,1139540462862188716),(822,4169459613796068098093),(825,572024230469156911),(826,508933148923707428),(861,2804229396311381688324),(862,213856219611140),(863,216055242866692),(864,3837314620635906121735),(865,218254266122244),(866,6174711859),(867,213858904293420),(868,222652312633348),(869,3318039),(870,224851335888900),(871,7748447747163028619411),(872,21761550277852453192908804),(874,3252489),(875,3318025),(876,3350793),(877,3186967),(879,3252503),(880,3173083187703512612868),(881,9371635122109512581172),(882,3350807),(883,29140413915141),(885,3318043),(886,3350811),(891,3318049),(892,3350817),(894,3219749),(895,3252517),(897,3350821),(899,17531416839961858464342022),(900,3350823),(901,216057927548972),(902,1783487578738401321),(903,217707194990636),(904,132506251657280),(905,222105241501740),(906,224854020571180),(909,3285297),(911,3350833),(912,213861052039244),(913,216060075294796),(914,572024230267854903),(915,1416266120267552943684125611999735130320420908),(917,4575080794195117850668),(919,3350845),(920,3187007),(922,132506319167657),(924,3350847),(925,6644211748),(927,3219781),(928,3252549),(929,16980123774),(930,3318085),(933,3252551),(934,3318087),(936,222657145061452),(937,3219805),(938,217709342736460),(939,4686035998007800537120),(940,3318097),(941,3318109),(942,132504305901737),(944,3318111),(946,2213848004917117108228),(947,139096677417024),(949,2213848004917117394950),(950,4685981960860726591535),(953,88255421988844984502124548),(954,140202833862860),(955,99517144924307),(957,1148518522240204950),(959,3285357),(963,232759931426677612220204130308),(965,7674777890300112208007),(966,508960088569397265),(967,824242854582960260),(1003,16980516990),(1007,499957289307529298),(1009,7969817686545534091396),(1013,84122639433780),(1014,441397847553171506),(1016,62871559102898828831039510),(1017,6382978816356022435886),(1050,1121515609998917656),(1061,51682885648457),(1062,53332153090127),(1063,1080963974248079414),(1064,1107989974220185750),(1065,103366241099909),(1066,69827377741886),(1067,65287897906426778783719557),(1068,779213455983067284),(1069,563009333223923780),(1070,110511187443849),(1071,4026982453),(1072,106115020243097),(1073,9408812373322977894601),(1074,468412847844802582),(1075,51682885574678),(1076,314454301432251563378183651334),(1077,47832447057945),(1078,69827176570942),(1079,8117549265121833009292),(1080,67624126308374),(1081,51682885394454),(1082,117107988676740),(1083,34088551882774),(1084,6174728277),(1085,9408839395470833500310),(1086,99516071190662),(1087,968391031363379333),(1088,977347095474798616),(1089,8302025742199402438809),(1090,136897654390848),(1091,192970331111500),(1092,106113677860960),(1093,544997684701429808),(1094,977365238222078024),(1095,8006751703236677795904),(1096,572017632124526614),(1097,9408699765738161119380),(1098,5131994380165357688429141639807056),(1099,100617462071465),(1100,10773137257317372592132),(1101,1013428127148482695),(1102,572024229194113079),(1103,32989040255012),(1104,10268876852),(1105,135802303979668),(1106,3172948079714691497988),(1107,106115355779241),(1108,3691421732),(1109,5132068656567198261872026636910624),(1110,7379386762146062336052),(1111,8855126288044705611828),(1112,3320765255823988736044),(1113,77077913330979720920457388),(1114,968374537145360519),(1115,12617949331),(1116,117110136283270),(1117,990910129817165977),(1118,1148522370866495638),(1119,1842034374364053553),(1120,105007722922016),(1121,139102718173331),(1122,121510666346702),(1123,14832804046),(1124,15089679859869974413318),(1125,105015844151461),(1126,972894631259349139),(1127,139100503318681),(1128,855784546259771542),(1129,140200551833772),(1130,66498779297106896220397716),(1131,1085473624411111560),(1132,10805780576),(1133,4685909891720541642777),(1134,8302007694811517321352),(1135,1017930077441392789),(1136,7969961822626344386713),(1137,9408663735840825065607),(1138,5704810547),(1139,118207768879236),(1140,972883634532065416),(1141,968374537145335958),(1142,100615582834820),(1143,1085473624411127944),(1144,119861063303365),(1145,972894631594893460),(1146,117108257235078),(1147,508942496181854240),(1148,15167946861),(1149,6493974569610265034885),(1150,972894631594500229),(1151,69827377725500),(1152,124258841370820),(1153,571992890495336480),(1154,1139529467276443853),(1155,571992890495352870),(1156,869298093920936096),(1157,84122639843460),(1158,10268876934),(1159,972865490711019653),(1160,1017903684128817244),(1161,124259109773476),(1162,117112150016204),(1163,136905708183753),(1164,5570527285),(1165,436899746289295377),(1166,4685909891719199383577),(1167,900803498021822473),(1168,222852783929084819268595425286),(1169,2140029502323630850052),(1170,3320792278522472734724),(1171,1135039062660972740),(1172,139100905971886),(1173,6752183940748373983326),(1174,100617461989524),(1175,572010484829143110),(1176,139102382563529),(1177,34088551882790),(1178,13825794191),(1179,4685909891720541560857),(1180,12147925126),(1181,68725987008597),(1182,3320765255824928448516),(1183,25692699257131120405397510),(1184,139100503318661),(1185,4021858624766025973828),(1186,69827377856604),(1187,571992890495377446),(1188,6644473924),(1189,2515298598551167526545801852878892),(1190,68725651284021),(1191,508960090381426720),(1192,562985691710398496),(1193,140204578291884),(1194,562985691106377760),(1195,4612122903328927907865),(1196,4169292959168036388872),(1197,4169401049959085973512),(1198,4169401049959085973529),(1199,100061396803607),(1200,4685909891719534927897),(1201,30240126844950),(1202,571992890495377430),(1203,508960090515644448),(1204,97311141625888),(1205,4169292949822187552793),(1206,38388007008284184792236081),(1207,83015275585544),(1208,508960090515578897),(1209,130300517498972),(1210,68723839262773),(1211,7315431461),(1212,50583239565348),(1213,53330676228104),(1214,391858252256043033),(1215,2361467000100808409132),(1216,1062973768954380456),(1217,10133700633),(1218,563017029805252677),(1219,4132561606655657492524),(1220,4132561614353581309996),(1221,103366375415972),(1222,103366240927878),(1223,7121298999746523037841),(1224,103366375415981),(1225,4685981958661301002313),(1226,16712081472),(1227,572024780225314886),(1228,8254881845),(1229,4169432588350818664516),(1230,495453137776599078),(1231,68726725247061),(1232,3837251568591855493145),(1233,106115557138606),(1234,12685058222),(1235,68725651431484),(1236,563000536661000252),(1237,46733808017444),(1238,103366375415941),(1239,99517749108884),(1240,7969898751338826760326),(1241,1623493642813708484612),(1242,105559626096665),(1243,900799097895395409),(1244,1139548159443697837),(1245,756688308402987032),(1246,13221142610),(1247,69825297104947),(1248,436895898602676292),(1249,14351814601070975533060),(1250,247715573369208839),(1251,16980582464),(1252,139100368961689),(1253,16980582526),(1254,47834460635158),(1255,117651435364375),(1256,9372026914934182633559),(1257,139103053717710),(1258,117112149426308),(1259,99516876472454),(1260,391851654179504150),(1261,124259109470341),(1262,1017930624781140102),(1263,47833453846550),(1264,391851654179528729),(1265,16711868629),(1266,108312969494662),(1267,68725651243061),(1268,572010485164728400),(1269,990910679572709509),(1270,1013430876733325513),(1271,9224480046622218576019),(1272,572010485164728352),(1273,136905708183705),(1274,136903627563161),(1275,936832844864536709),(1276,16711688288),(1277,1135039063399170237),(1278,864760955631550519),(1279,999917329071923353),(1280,563017031214342189),(1281,79171347292193),(1282,292766963879641105),(1283,1080917243191697440),(1284,508960090515800137),(1285,139644487065687),(1286,99517748904069),(1287,100067437764742),(1288,136905708282009),(1289,972895731307806868),(1290,3837251556495415623705),(1291,136905708282057),(1292,60480119529542),(1293,495453139454443542),(1294,69827176570974),(1295,9372026958920956649640),(1296,117657945956485),(1297,9076811514592278274246),(1298,972895730301067411),(1299,118209782145156),(1300,1144006672785547369),(1301,1107994922022486151),(1302,4685972943763988234284),(1303,468426044132106278),(1304,495453138313469993),(1305,972869339471618183),(1306,7969808689242353901701),(1307,67627347935302),(1308,69827377872990),(1309,74355948493304304097362073),(1310,572024227046481959),(1311,1107986125593821207),(1312,1107986125592780823),(1313,972865490711134341),(1314,1825632291588037682010163356295174),(1315,4169432575156343218193),(1316,106115020234921),(1317,9076811516241478590614),(1318,103366240837765),(1319,124255820685381),(1320,968391031027835033),(1321,69827377897566),(1322,124807187701924),(1323,124806717800596),(1324,4169432579004969590801),(1325,47834259333142),(1326,68009493737162027396350088),(1327,495453139454468134),(1328,76775866208404963610247316),(1329,1107986125795221654),(1330,9408852906269715611798),(1331,6752255998341136670743),(1332,100615380787239),(1333,572023680713719856),(1334,869299194305052817),(1335,1080943079768596521),(1336,1148518522441531542),(1337,69822679752751),(1338,8855301943827497287845),(1339,4685981949313774182441),(1340,8892344063958369771673),(1341,6494006103054195196039),(1342,1121500773102297223),(1343,8855337958878606925848),(1344,9335065929974743187604),(1345,7969952822021810364549),(1346,8855301925678172479529),(1347,69827377872958),(1348,309519165997544756919897989124),(1349,1080973869852729385),(1350,1121500773102297238),(1351,824258248953725061),(1352,68725986992210),(1353,4462657519994195737160312458649670),(1354,4169401060404647960601),(1355,7047444454062500708488),(1356,103366241173637),(1357,3136320334185749331972),(1358,4169432588350818648072),(1359,46733808074805),(1360,2140020493476518051844),(1361,1787959290313760772),(1362,869291495843684413),(1363,69825498669118),(1364,1837530776884428881),(1365,123315119582654135588864081),(1366,257510570782376071020819980296),(1367,508942496047636512),(1368,4575283472122610548780),(1369,59929558425677),(1370,47832917008403),(1371,34088551653395),(1372,53332421550148),(1373,572010485097603104),(1374,106115690905654),(1375,1148540514956067020),(1376,45633893752854),(1377,468428242014363689),(1378,65289669037080275546341511),(1379,1139529467276443829),(1380,391843407506776071),(1381,7674750854956036792453),(1382,99517480599705),(1383,508960090381459488),(1384,572019282331631696),(1385,12953329680),(1386,563003285440167968),(1387,2361457992901419450412),(1388,5111781310923520682971924109066400),(1389,4648867771589467684908),(1390,4648867771589669011500),(1391,68725651243067),(1392,9408965508355497582782),(1393,69827176046639),(1394,69825296998447),(1395,167679415926828),(1396,33852284393686771224117264),(1397,33853465129440271045066768),(1398,2576143337577404545406726624821264),(1399,1459209714809741316),(1400,9076798001594171465878),(1401,508966138500735024),(1402,1139542110049312935),(1403,468412848314703913),(1404,2271852728392916064217720206721040),(1405,247725470584791078),(1406,68725651152941),(1407,68725651284027),(1408,57181181501447),(1409,22542136057861),(1410,16980385904),(1411,468428243826499616),(1412,105007051849766),(1413,1416249782725871370645382193296947706887086086),(1414,819723309419069494),(1415,69825297080375),(1416,69825297129531),(1417,4612109407376003186714),(1418,139096677548096),(1419,69277554966592),(1420,990910129817288852),(1421,103908211408928),(1422,3837283095438648746009),(1423,572024229395554336),(1424,572025876515348512),(1425,40134926139417),(1426,247720521641435143),(1427,50583239319571),(1428,968378385771700374),(1429,122604070346814),(1430,990910129817288885),(1431,105011884277854),(1432,972895727079120967),(1433,972895723387936791),(1434,572024229395554366),(1435,69826370846779),(1436,68725181653069),(1437,4132561614353581310013),(1438,68725651497020),(1439,1819489987478298665),(1440,571992890025566240),(1441,4648863265240792809516),(1442,9408947493957323702462),(1443,7969961829224622252167),(1444,9076798001594171441302),(1445,314465183056012789434441646124),(1446,117110941868213),(1447,468404600568053768),(1448,116004651442244),(1449,999917878961037335),(1450,132505782591689),(1451,1824027674583752780),(1452,1783495277937418316),(1453,1121517267924459668),(1454,563003286044188704),(1455,9076798001593969074199),(1456,9297978721614351212598),(1457,106115020128404),(1458,981902929958609095),(1459,562985690770808864),(1460,8892303531561723240583),(1461,972891882211819653),(1462,7969952822025031950483),(1463,468404601037856804),(1464,65289669010057028514799751),(1465,8191327264457543311495),(1466,8117490733720645304465),(1467,117110136520878),(1468,3837359659931050475552),(1469,549493036985049138),(1470,12027664488512367419431),(1471,2990405),(1472,1643855650264489988),(1473,33853944681730844303654916),(1474,35737819299887),(1475,30239925387271),(1476,143617669132005410184198504452),(1477,57181181976655),(1478,7674638256168252850309),(1479,77078097622773475076047017),(1480,1148538315999994054),(1481,563017030878896181),(1482,131405062922374),(1483,436900845800652817),(1484,436900845800595473),(1485,131949516218453),(1486,104465885880343),(1487,1112505669616312484),(1488,122609909424262),(1489,905307647540011140),(1490,7969898762884168753285),(1491,7969961814378463568020),(1492,6752183940748978012199),(1493,76171182090801048517583012),(1494,609134509375722247366001213577),(1495,11006746693),(1496,74356907723996135383269511),(1497,74357129233564152391721113),(1498,7969808679346279424133),(1499,122608969900166),(1500,62128984285257),(1501,69826572435518),(1502,109962438058089),(1503,972865490711117959),(1504,37783101318059662709833774),(1505,16577495204),(1506,391835709717291015),(1507,990912328840544404),(1508,76171182090807096301387908),(1509,55312193593522814957699135),(1510,55313042283380487353983049),(1511,1080973873006977129),(1512,720660063086321797),(1513,117110136520837),(1514,9076770979996407218326),(1515,1013430876733251732),(1516,9076653868811560534184),(1517,91819355553924),(1518,572019280922157135),(1519,1842020078028251140),(1520,161084493905996),(1521,990910679573217349),(1522,120960709206217),(1523,136905708200137),(1524,12148162693),(1525,1013430876867567764),(1526,97318054715526),(1527,572025878663061566),(1528,7969961830873688367239),(1529,563003285842878496),(1530,4612194978516762697760),(1531,563000535318634528),(1532,6376087637),(1533,990910679573217413),(1534,887312492832915590),(1535,53330676228118),(1536,990910679573143685),(1537,103366241099924),(1538,66498963782546636447826053),(1539,950367285595668612),(1540,1139548160517644476),(1541,2140029502325107499012),(1542,129756667912356),(1543,9076770979996205965462),(1544,436884902143926289),(1545,131398619643974),(1546,572025878461554743),(1547,572024230469181495),(1548,8302007727800557535380),(1549,9076798002144061571207),(1550,8302007728900203028615),(1551,139104396001444),(1552,328780366661992465),(1553,4686035998007800373303),(1554,1139529467276443801),(1555,139102651064473),(1556,8892303534860459868296),(1557,66498963782546636447826065),(1558,68010268698602297154412704),(1559,138554573168781),(1560,69827377897534),(1561,132504910110884),(1562,990910679572709523),(1563,972894630990479507),(1564,7969714099905612644361),(1565,571992890830938160),(1566,4685864843627626668057),(1567,4169459613796873543697),(1568,9076798003793396162695),(1569,4169459613797343305769),(1570,7674768869354546274440),(1571,6936696432327499325573),(1572,534855084371945943980223701127),(1573,609133602681357536394523246726),(1574,990898033041555609),(1575,9076622340864584368191),(1576,9076798003793396162710),(1577,9335137987568781041812),(1578,17114603644),(1579,117111478493331),(1580,7969898751338826875015),(1581,65289410674554309681758340),(1582,5132068666238604818779713179197473),(1583,91816201044038),(1584,1148524020133838998),(1585,7969930299079092674713),(1586,9335065929974743187652),(1587,959366238378950809),(1588,65289927183388373549236359),(1589,1144037465621381325),(1590,136903493345433),(1591,1108010315185176726),(1592,12012978229),(1593,8302025743848535490655),(1594,16711876791),(1595,136902688039065),(1596,1139548160517439581),(1597,572010484829143113),(1598,954873084783272105),(1599,436896996973273113),(1600,100617462030484),(1601,423386197419933718),(1602,1013422626436186257),(1603,68726725025845),(1604,1837528577726980174),(1605,38386715538020300621275180),(1606,88859885105833825941127174),(1607,37783433377475084505653318),(1608,4169401061505099178009),(1609,117110270763172),(1610,83569393803297),(1611,563003285440069692),(1612,110016271317448633482649637),(1613,563017029805056045),(1614,7859218291844841676948),(1615,5030592243528567605032049909596305),(1616,4685981960860726730799),(1617,8302034750497363517593),(1618,1764713253186938012756388855562244),(1619,563000534983090213),(1620,16108085391),(1621,563000534513369133),(1622,88859885105833825941127191),(1623,15838257189),(1624,40133852315655),(1625,9408852905718818726041),(1626,553978492522766369),(1627,53329065615377),(1628,116010624778388),(1629,118211795820692),(1630,76473781971626089083576337),(1631,4021858626415561875526),(1632,631423777755100336306609701014),(1633,572025879736885335),(1634,572025879535558743),(1635,2662693),(1636,106115422920873),(1637,959382182840967316),(1638,6752269527285920596103),(1639,990909030104375444),(1640,423386197419933721),(1641,175378145067084),(1642,1107989974488637606),(1643,7969957320676856627334),(1644,508960089911697440),(1645,12839492372788973043793),(1646,4685909894469454929945),(1647,314470623480495998646658342944),(1648,114905475432480),(1649,1013428677710069908),(1650,563012080190726176),(1651,100063947268149),(1652,1837521980522930254),(1653,468396903651024903),(1654,423386199433338905),(1655,2990417),(1656,40134926082070),(1657,391853303446970393),(1658,47833654960147),(1659,33539064520742),(1660,57178296033327),(1661,495453140192780361),(1662,47832447000584),(1663,1319596477093814276),(1664,6644531285),(1665,423386199231766547),(1666,3320805788221507256324),(1667,819724955532304406),(1668,4649011904371877331020),(1669,1148538315932745878),(1670,47832447107091),(1671,563017029335531597),(1672,562985691710447648),(1673,8855198339041673674776),(1674,1747425245675167748),(1675,7969961813278951940243),(1676,8301994206003068993669),(1677,139652338819167),(1678,140202833051760),(1679,1080973868241920017),(1680,309519165997522238921828179974),(1681,508963937866604583),(1682,307043285955930541509908742220),(1683,563017029805154349),(1684,999917878961823879),(1685,999917878961578119),(1686,69826371084375),(1687,382838957232398341),(1688,38386900045993434027507756),(1689,4027015221),(1690,123709689569425),(1691,1022438075987951764),(1692,53332622811168),(1693,1139543212849496240),(1694,9076694401208206639236),(1695,21762140573662811898560516),(1696,15089828488003660734473),(1697,4575211414528975290444),(1698,37480131907821365780660300),(1699,1144037465621504206),(1700,468428242215550983),(1701,109957001920534),(1702,4169459613798484222000),(1703,436889300391763993),(1704,572017632325853246),(1705,14905261978522136944672),(1706,3837359664329499680836),(1707,60480119267366),(1708,495453137306697750),(1709,495453137306722326),(1710,69822679785519),(1711,999917878961954963),(1712,468412297619251205),(1713,905316443633033350),(1714,67103352950413652806238343),(1715,3542193746401240399948),(1716,114912388505734),(1717,4686022496006420889679),(1718,1783478785128718412),(1719,100617461899397),(1720,9408965508355497320620),(1721,27203967239142594794635270),(1722,8117526769666905809044),(1723,391847256133115929),(1724,9371909829592087273534),(1725,9076766458802244731033),(1726,499953988624900146),(1727,572010484829167689),(1728,972865490711109768),(1729,34088551882793),(1730,29017540449518823783596048),(1731,16711868617),(1732,819748051920945286),(1733,468404601037856776),(1734,4685972946511357853718),(1735,7969952794534355206277),(1736,468422195371647044),(1737,27203708975717813850701877),(1738,3837138962656239230993),(1739,549493036447842323),(1740,720660063086248069),(1741,51682885427219),(1742,7969961814378463568008),(1743,7969682573058617966726),(1744,16711950400),(1745,391851654649405465),(1746,4685941416916590977065),(1747,1842007985816510510),(1748,572008835561627710),(1749,563003285440045109),(1750,436884902143983641),(1751,4685941407570742140969),(1752,25994783138088232987705348),(1753,810717210481655860),(1754,161082346160172),(1755,68726725238869),(1756,135802303979684),(1757,1004372540053184550),(1758,27203967257159742553391108),(1759,3837251556495415607321),(1760,113263121064103),(1761,4169464109700120789036),(1762,69827377856572),(1763,4685981954812271992864),(1764,131954818097257),(1765,572025879736623159),(1766,314474553005963631645853958188),(1767,495453139924344905),(1768,972894628239057046),(1769,14160724053),(1770,113263121064079),(1771,14647043587536429703177),(1772,124257968168997),(1773,17531453733450004876681220),(1774,810742502202318997),(1775,30238717452307),(1776,68723436593188),(1777,34088820334630),(1778,69827176439887),(1779,3099395315889243996164),(1780,25993897608793307228454916),(1781,1148524020133937302),(1782,69826370871355),(1783,31434395815932269334568977),(1784,6815127335798129937043953392230409),(1785,3837283095438514528281),(1786,68010268698602296885641361),(1787,3837206520499544596488),(1788,143617668984422448746939432964),(1789,508942496182009897),(1790,68726725271643),(1791,15053106176229332729888),(1792,68726724976693),(1793,309517654139239919536151314476),(1794,901258736569867132567126671404),(1795,27203708975711765798461486),(1796,2576175538829759688598221079699511),(1797,563012080190865453),(1798,222854899623056136559195734025),(1799,4169459613797343174701),(1800,508967238012370989),(1801,145689183371308),(1802,4612122903329531928601),(1803,436895898468458528),(1804,3579096243397382823961),(1805,15100813376),(1806,4612235519711716900941),(1807,887266307572621385),(1808,1819524072808636460),(1809,4685981961960238399550),(1810,563017029469773901),(1811,106115154485401),(1812,120960776315013),(1813,138544975421525),(1814,67627347935270),(1815,572019282063114278),(1816,47832447131667),(1817,7231862348606625349765),(1818,3837346153530214768681),(1819,14647106637931078631428),(1820,57180443566087),(1821,57181181829167),(1822,7969952790685863182469),(1823,4685981958660562690070),(1824,4169432579004164341805),(1825,972894630453649558),(1826,9076798001593164652694),(1827,47831507476487),(1828,508963938873499696),(1829,9076667379610442629270),(1830,4612194982365254754352),(1831,441403896880578610),(1832,572025878461669447),(1833,572025877991931983),(1834,37782363340203724858834988),(1835,4648867771589668995111),(1836,68725584339004),(1837,311980235037594166445973274646),(1838,15101305038),(1839,17114603584),(1840,3557064723),(1841,563009333223759925),(1842,936859236565573641),(1843,314474250848327227831791239244),(1844,1639378441399410732),(1845,3837359658831538847752),(1846,117270416693082401068769324),(1847,67623992074276),(1848,16979329088),(1849,68726725025851),(1850,16712081534),(1851,436899746759057433),(1852,11073413173),(1853,1148518522441482390),(1854,499938595462111254),(1855,4169450606598088564753),(1856,17531453733450005816164356),(1857,69826572435547),(1858,69826572410967),(1859,4169459613798484017169),(1860,445895399463862294),(1861,508963937866612783),(1862,16980385918),(1863,10773191302162571132932),(1864,8301971678658546483336),(1865,572010484829118496),(1866,103366375415977),(1867,139104395755684),(1868,4575080794195117850661),(1869,3136315827283694764036),(1870,4575080795294830805029),(1871,35737685041193),(1872,17113776240),(1873,122106193763014764986277920),(1874,4021858607171692167176),(1875,797194311400980488),(1876,6752080350259759005783),(1877,30240126869509),(1878,1819489987679658030),(1879,69825297096763),(1880,1139534963693428900),(1881,563000536124137532),(1882,441397847418920998),(1883,68726725247027),(1884,16980582512),(1885,423386197419958294),(1886,139104394936384),(1887,272378244329916712253816717316),(1888,1144053406526062688),(1889,47834460512281),(1890,17114832960),(1891,391858252256043027),(1892,30239925542934),(1893,391843407708102681),(1894,87046201079882417162092560),(1895,123616723807704897261240361),(1896,139100369002644),(1897,4169450606598088564777),(1898,10805780496),(1899,563003834994483255),(1900,1315111018065862660),(1901,725163660230271068),(1902,138546988810332),(1903,106113677393944),(1904,138544975372373),(1905,869299194304921649),(1906,132503634845865),(1907,37783101322570959925256240),(1908,51132995616845),(1909,562997787881906229),(1910,12684009508),(1911,508942495712141344),(1912,3837305613436785328133),(1913,85222285688964),(1914,6494042136800291659911),(1915,572019281391788087),(1916,1076464776828543126),(1917,27203967257159742351622150),(1918,83568722632727),(1919,124807321936022),(1920,47830903496723),(1921,124258304303237),(1922,572010485097619526),(1923,131952670613609),(1924,16980123760),(1925,66526292648009),(1926,69826572476510),(1927,25692699257127271980384260),(1928,66526292647977),(1929,66528037494869),(1930,1315081331319046148),(1931,1080956277666537557),(1932,76471974546533565092659224),(1933,16980516984),(1934,19647000130797661356867588),(1935,35736879570961),(1936,21103766303149022363293721451213168665),(1937,571992890495377449),(1938,572019282331172905),(1939,100064081485887),(1940,689133216293068936),(1941,4169401049959085973511),(1942,4169459609948582707241),(1943,4169459609948582846505),(1944,436884902009765905),(1945,14905478154053499658272),(1946,270245118056177705),(1947,122608030015634),(1948,3837251556495415623687),(1949,689131017068421252),(1950,544965794703155208),(1951,16980025491),(1952,139104798285977),(1953,572019281593294870),(1954,14905541230836763238432),(1955,92368640671769),(1956,105015844151468),(1957,35737685041184),(1958,572007736318550042),(1959,14647043579839378432006),(1960,4464621033075992297545),(1961,436884902144081945),(1962,51683154124873),(1963,14905541204448148529184),(1964,9224371956932157210771),(1965,7674732831760427630725),(1966,51683154124822),(1967,571987392802971689),(1968,16980385856),(1969,68010268698602297355346016),(1970,30240126869526),(1971,54432134520902),(1972,109960827248721),(1973,846776247694762153),(1974,51682885574707),(1975,572010484829044787),(1976,959370086871089305),(1977,131954817966121),(1978,14905541203348301398060),(1979,4685941420766358216759),(1980,571992889958408224),(1981,572010484829003831),(1982,20605326104470140549101725518068580396),(1983,572019281391968329),(1984,4685981958661032304681),(1985,4649079440771954163756),(1986,14905478154053365456928),(1987,16980516928),(1988,990910679573102745),(1989,990909029500354713),(1990,527408702317604845025187520585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c23d8be30781 0x39c1c04be39096 0x34b466982ee8703 0x334e2f18f81109a) (w 0xdfc27285451f11 0x1f1a7c7c8231f13 0x18c42cc4f919f12 0x287430b8cd29f27)) (q (w 0x110c44a4cd38aa2 0xc8c2a885e319a6 0x151478487430f7e 0x1a8c78347438f8a) (w 0x22542dc87d8912b 0x32b425c47438e86 0x225642583930c36 0x197421a8f551a89))) (q (q (w 0x15fc2be8d390446 0x76c157862099a7 0x337c1ac85a70b42 0x34b446784b30fd2) (w 0x1fe42418501154e 0x3e3c7498f7b1a8a 0x15fc69c8cd30fb6 0x14a4111865d0afa)) (q (w 0x12b42948d1b0e86 0x334e4b387c6855f 0x3b4c3df4cdf855e 0x111c2c08d4307ee) (w 0x152c3e382230cba 0x1d0c1578cdf0a9e 0x12c43f842af9f12 0x186c58347f18716)))) (q (q (q (w 0x19746a1840d0966 0x337e69c857f0446 0x3e26241884b0f5d 0x302263dcc7b0fa9) (w 0x1fa41948ac70c5a 0x3e2463d88231e42 0x15c432284ad09ee 0x337c24185d50afe)) (q (w 0xae43d44ac78afa 0x19bc17d82bb0256 0x6343158d3700ae 0xdfc74b859307a6) (w 0x120c259838b158e 0x145434485d519be 0x1f3c2bf84330afa 0xaee3a182af0f7e))) (q (q (w 0x441068e1300e5 0x1ce2d381df03b6 0x84410680630035 0x1cfc38586bf06e6) (w 0x3ec08083430e66 0xf4303823900e6 0x19bc25a84b30b8a 0x351417d82e50906)) (q (w 0x1efc1358aaf06ca 0x10e435b86710caa 0xaec2fe8967089a 0x15f42bf8d390a2a) (w 0x15c432282230cba 0x208a00dc74306ae 0x1ce2a887bd1646 0x3cc17d82b91b65))))) (q (q (q (q (w 0x6343158d371812 0x1cc1bf8e970b26 0x197434485d50a8a 0xd0a039c7cf0aa2) (w 0x7d4106873916de 0x110c1728f7d1552 0xd9417d86551156 0x17f41358aaf0d6e)) (q (w 0x153c2a587bf00e6 0x1974157801b0aa2 0x1d0c1ab85710c8a 0x121402e86bc8037) (w 0x1d8c25983c30026 0x350c295838d1aaa 0x8461f98d9080e7 0x88c32e857b00e6))) (q (q (w 0x3d3c1e042af8f7e 0x1214254836b0d82 0x39c1c984b308f6 0xabc21a843d0eaa) (w 0x1f1c2a28f550f7e 0x13940738c52855f 0x1ca157c7cf055e 0x15ec76983f71eaa)) (q (w 0x1ce111865d088e 0x39c3e3837f1ae9 0x1d0c3df82af00e6 0x1d0c00d8c950a8a) (w 0x12b43448d1a80e7 0xcac1948980855f 0xcbc3428c090c4a 0x31741b085e10b8a)))) (q (q (q (w 0x1f3c1358c431da6 0x19542a485450f7e 0x1cc2bb82af0d6e 0x19143a183570036) (w 0xcac0d5401b8ae2 0x34dc60480f101e6 0xdfc74b85930c56 0x6c2ea8545177a)) (q (w 0x27f200dc01b1e0e 0x88c32e8d430ca2 0x1c143a98cda80e7 0xaee42588950906) (w 0x212c43381ad14cd 0x219a195c7f7145e 0x23c073813701ee 0x1f1a1a1c1691406))) (q (q (w 0x23b409e43738702 0x1a2403987d48703 0x15fc21a8d390d46 0x1ce4b387cf0afa) (w 0x1f52254cf770fad 0x217c454820d0e4e 0x12a432e868d0f9e 0x1f02360c7c5052e)) (q (w 0x1fac30787279806 0x1b0600d82230d82 0x317439fc6550d6d 0x111c2bd885f0a2a) (w 0x12a42b886450f9e 0x1ce03986c106ae 0x1cc3f58ed10f81 0x2c5a039c01b0446)))))) (q (q (q (q (q (w 0x15f2195c5fd0656 0x88c32e857f0576 0x1a8c19544a9839e 0x12a41a180730cba) (w 0x1f3a039c0730036 0x318a039c0731f1a 0x1a8c403888f06fe 0x12a627283d88657)) (q (w 0x484689881d06fe 0xdfc2728c628d83 0x1a247bd88228e87 0x10cc3a187c68ea7) (w 0x88c3a9832a8f53 0x15fa3a9c01b0e86 0xdca3d4c01b0f52 0x1cc3d481690a8a))) (q (q (w 0x1fbc4578c8080e7 0x316c3e143739002 0x25464e8d8101d6 0x38da3d4c16909ca) (w 0x16443e047d78206 0xabe15780728fdf 0xf0c1df801306ed 0x35b43a08393112b)) (q (w 0x1602457c4471157 0x84645784470422 0x1cc15782230f9e 0x22543a08d6c855f) (w 0x26062428ec6915f 0x1a243e78c5d10bd 0xabc2bb8ec50a8a 0x1afa4fec65500e6)))) (q (q (q (w 0x4c03886d31302 0xe4c71c83bf0786 0x282c4fe87ee9303 0x68471949fd80e6) (w 0x4dc086800d070e 0x1f0c5018ccd011e 0x6c76280e702d2 0x12b468d89fd055e)) (q (w 0x3c643f3407380e6 0x1d447568f84855f 0x1ce0398f908fcf 0x350a3d4c7a90f8d) (w 0x1e924fec60507ee 0x3b1463f807380e6 0x27f64fe858094cf 0x12e42d388910fa9))) (q (q (w 0x169c4484ac78202 0x2c5e50e87d49123 0x299c563cac71905 0x12b468d80730202) (w 0xdfc1e94a6794ce 0xc9c5c789289807 0x1f3a5c7c6410546 0x34b43914c099f0e)) (q (w 0x1f5417785e30e66 0x15fc69c8c090872 0x358a177cec514ce 0x2c1c6a247338102) (w 0x3512629c61b0906 0x300a62dc4b30906 0x10cc3e387930126 0x195465e801b0716))))) (q (q (q (q (w 0xaec21c8d3918b6 0x73c533857f0afa 0x14a432e82230036 0x94469d4c5b85de) (w 0x34b458585e106ce 0x20047498d451617 0x3fc2198d39100a 0x88c2bf857d024a)) (q (w 0x2c2c4114c5d8cba 0x4946a280ff0866 0x88c1cc857f1a72 0x31ba585c57d0cba) (w 0x166c2c981e50c4a 0x2c2c2ea837f1806 0xe2c62e80f70866 0x73c53382bb024a))) (q (q (w 0x1cc2be857f0036 0x7963e7865d0446 0x7946a28501162d 0x1974629884d0966) (w 0x15f42bf8d390446 0x7961778c5b0f82 0x2f7c008873b1959 0xaee092812b0962)) (q (w 0xbbe2a5854f13f9 0xbba15dc7090575 0xaee15d854b1552 0x346a177c3231dc5) (w 0x14060f284ad0a52 0xdfc0cd85dd0b35 0x19543e187c71ae2 0xaec2f082110a92)))) (q (q (q (w 0x299c03981e50a02 0x1974111801b039e 0x7963e081e51416 0x792108ca670f85) (w 0x5bc76241e58b22 0x302215dc07303ca 0x140603981e502de 0x16463d18abd131d)) (q (w 0x17f435b83231d52 0x15c432282bb0a02 0x5b40b48a670036 0x846108807303ca) (w 0x3b1440a83230b21 0x6c10881690aa2 0x7940b6816f14ce 0x3384360407380e6))) (q (q (w 0x7962db85b10f6e 0x1164232853307d1 0x223c403832b06fe 0x88c0f286a30f5a) (w 0x84603985b70036 0x16c410885511629 0x404563421180e6 0x1a8c422884f0aa2)) (q (w 0x1a3410880730b62 0x16c429442118f8a 0x16f43fc42bb80e6 0x1d4c3fc43239002) (w 0x6c2bf84330e86 0xcac2a88f8e8657 0x1ef2195c0730b6e 0x792280c7ab1ef6))))))) (q (q (q (q (q (q (w 0x140419588450aa2 0x844039801b0b62 0x167449741e58576 0x34e46a184831a5a) (w 0x15447498cdd0577 0x88c32e8c7f100a 0x1a2403981e50422 0xcac63f88008657)) (q (w 0x1cc10881e50b62 0x8462d887b683cb 0xcae641859f0971 0x1f1a294c62300e5) (w 0x3dec7c745918b6e 0x1a24280459d8d12 0x7940b785b70b3a 0x1ea2280cf8700e6))) (q (q (w 0x14040b787ab0b6e 0x7947c380730036 0xfa449885408a03 0x1d0c29983d5083e) (w 0x15061bf84e5012a 0x16c41958ec513a1 0x1504108810100e6 0x1cc00d8dc9109e)) (q (w 0x1504108432b8a02 0xcac0b7859d9b92 0x1cc00d81e50a02 0xcae2db882283cb) (w 0x34e41db8f051a89 0x1544749857d0afe 0x1cc111865d0686 0x1f1c2a8801b1f0e)))) (q (q (q (w 0xd0e03986890656 0x154474982bb0af9 0x5bc2db87ae8577 0xd0c344832b0576) (w 0x3e1c03982230cba 0x18ac776866e80e7 0x6343e085450577 0x1cc1bf8e970b26)) (q (w 0x70c0f540738baa 0x3a5418b89291dca 0x79400d8073033e 0x1ce2d8880e8037) (w 0x1f1a00dc01b0a51 0xe4c4d041e599e6 0xd0e00d87cc862f 0x18545d443b78d42))) (q (q (w 0x286c67d85af01ee 0x178c1c98a310fee 0x1d9c3ec880f100e 0xedc5e7801b0d4a) (w 0xfc439145018686 0x99c3828a6b0c12 0xce419b87070382 0x185401d886d0666)) (q (w 0x33ec50d85af1a5a 0x1f843f2841d0bc6 0x31cc42545298726 0x1e8c30d8433030e) (w 0x1b0661f8cfb1886 0xdac2c9863118c9 0x1cee76983bf0b8a 0x120c2428b011241))))) (q (q (q (q (w 0x212c4338be30c36 0x1e8c0c3858b0a92 0x1cec219843f0896 0x14e427086c10bca) (w 0x646f341878726 0x25ac0f0843f0372 0x33d40378317163a 0x61c3de46c18726)) (q (w 0x88c422826b0d82 0x1be41098ecc830f 0x310c1f883e11562 0x29ac3608c3f1a5a) (w 0x1f3c135841d0bc6 0x88c32e8529030e 0x61e3458bcf0036 0x113c1b380b103c1))) (q (q (w 0x2ac43af8213041e 0x310c1f88bdd0e46 0x178c1358d2d14d6 0x1f6c40e88230163) (w 0x6c32e868b030e 0x14041a183b7179e 0x140607384a4830f 0x782294c61d1c75)) (q (w 0x1c8c107875f1be2 0x18241f88bdd1562 0x1b062f18d2d14d6 0x1cee1bf8f8b0f6d) (w 0x1d0e1d88f8f0f79 0x1664337821d1bb9 0xab43a18a6b0b8a 0x1ef210ec26b06fe)))) (q (q (q (w 0x87405886e38dc6 0x6c111865d0e76 0x18b45eb8f070762 0x3d8429c89ed0c62) (w 0x9ac36087d48163 0x3d8434580b10f9e 0x197478387bf0686 0x61c1d883b70036)) (q (w 0x61e02282e08163 0x16a210ecac114b5 0x340a1dbc6150962 0x6046fa46c1890a) (w 0x3fc1ce8a1a8e77 0xe76746834281ff 0x1d0e50d82cb0b5d 0x19ec3a9c61519f5))) (q (q (w 0x3d841a1475f8bc6 0xefc1b786c88ecf 0x162c2198ead1a62 0x2e141c98da90a92) (w 0xcdc55a8e39052e 0xedc5dd47a98606 0x1ea440e85e310da 0xa5c46c82b308f2)) (q (w 0x18221dbc33712ca 0x162c383843304ce 0x286c2d785490076 0xccc40085e31efe) (w 0x16ba3d4c3930672 0x1f3c2f18a1b173a 0x13840e783930f52 0x4fa3d4c7c7065e)))))) (q (q (q (q (q (w 0x319423d8a5b01ee 0xf0c1df805706d6 0x36a42a4858b0866 0x1f1c27085390726) (w 0x6c1db88d90f52 0xe742a084e10a72 0x2c41a186a10ece 0x1c8c2e58a6a876f)) (q (w 0x704383870504ce 0x286c2d7803b0383 0x178c6968393083a 0x1e9220ec3390666) (w 0x15043da43b7876e 0x16742db86a11036 0x2a040cf8cb88b3b 0x172e27086e30fea))) (q (q (w 0x1b8e19b875f0f9d 0x22b40cf8cb91105 0x10743af47a98fd2 0x172c3d486e306e6) (w 0x88c2a087670d16 0x6c2ce83b7039e 0x2c41a186a10a72 0x19dc25c401b8f4a)) (q (w 0xdce0808da31436 0xf021dbc29908f1 0x381220ec36f00ca 0x1b1c159877906b2) (w 0xb245354479876e 0x21b423c82670606 0x7042d5861d0c2a 0x328223cc5e3076e)))) (q (q (q (w 0x11e40fa825b1296 0x11e62f18d2d0732 0x21b42ab83390381 0x16bc2d486151e1a) (w 0x3fc69683b708f2 0xe7461e87cf0bc6 0xd0c35081cf0cba 0x6e00d87670162)) (q (w 0x34243b7841d0d7d 0x12e424184190ab6 0x40471c897d1436 0x1f0207fccf50726) (w 0x6c3f741c1833e 0xe7623183d88037 0x27b4299848b0e66 0x6c6e484dd06fe))) (q (q (w 0x2c41a185390d42 0x2c619c83608037 0x5021a1cae704e5 0x17e220ec0571daa) (w 0x134425e44798852 0x67c0f545338aca 0x15066e082d68a73 0x16a22adc0c90dc1)) (q (w 0x132425e459d8b72 0x123c5d645cb890e 0x1cce5b5800c8dc7 0x85a3b3c919092d) (w 0x7f41f184650bf6 0x1dbe00881da8bf7 0x2e4a3d4c1af1bf1 0x23fc3ea47d98b8a))))) (q (q (q (q (w 0x1f861fa85d08fb7 0x1fa65c5840f1ecd 0x1f2a447c1710afd 0x2d7c1e148ad8446) (w 0xa5c6f449198252 0x4ac159803500ca 0x6c3e44921824a 0x187c14d893e9263)) (q (w 0x252e0b58792927f 0x14c17049658f8a 0x26861118930931f 0xfa24e8c69d0fa1) (w 0x19ea20fc41f07f6 0x282e2f189fd9c5a 0x1cca533cae303bd 0x115c1d08b731abe))) (q (q (w 0x28a22bc56309a2 0x960b18161004a 0x14ca399c18d03c1 0x142c2b745338c7e) (w 0x19fa285c4bf0986 0x3642540c5530bd2 0x12ec1d64ac18b66 0x12ee12f8b66875b)) (q (w 0xbfc6984ac782de 0x1cfc3374b0b860e 0x2c561848f348e7f 0x276e0d48a5713b5) (w 0xf8258bc20d03b5 0x4c54d4b678a32 0x4ac24d8497006a 0x3cc5f54b6b824a)))) (q (q (q (w 0xaac08b80d4973b 0x18d425e40d5891e 0x88c3fd4ba98c52 0x5c4054bad8ffa) (w 0x29662258a58979f 0x2f7638a87830ba5 0xd825f1c5511efd 0x370c3024beb860a)) (q (w 0x476066811c987f 0x314e24185551095 0x63430c87d90b35 0x1f6618282b90566) (w 0x316e111801b104d 0x7a2158c3050561 0x15ac55f4a499492 0xe7c3a5870e957f))) (q (q (w 0x1d2475a870a98bb 0x1c2a631c39f1536 0x2c043c282d1053a 0x318e00b8c630be2) (w 0xb3401c80c71b61 0x33e471d8f3d05a6 0x18ec3234c65836e 0x12ca639c4db18df)) (q (w 0x41a63dc48309fa 0xfdc6b3410787e6 0x221e44385589903 0x4544ff8bb70985) (w 0x2ede26784870c86 0x3302616c53d1859 0x320e31f842b085e 0x32760df83970b5d)))))))) (q (q (q (q (q (q (q (w 0x131a650c481092d 0x2d5c7104cb98756 0x2b9e5738270999b 0x216a66dc33b166d) (w 0x131a42dc36d0b8e 0x14545f24cdf8236 0x2df42d44ce18afa 0x197c1594b7d8b56)) (q (w 0x14ec255465f8c32 0x292e2b28a4a9a07 0x344e137816b06cd 0x30ea5cec53b1739) (w 0x25b6325833712da 0x198a69dc037024d 0x148c42d4d458b8e 0x358e26484a690b7))) (q (q (w 0x35d63aa874b16f9 0x15ea6c0c5b51f01 0xa8c31b4d918a3e 0x36c627184a28c6f) (w 0x36ce2418dfd0965 0x3776223854b0af5 0x306a681c4e11a05 0x185c25b4de78abe)) (q (w 0x37c623e84949bd3 0x28e2480c901124d 0x326face490bd2 0x130460d810f11fa) (w 0x44447148fd899e 0xade36282b691c7 0x2122362c1711409 0x19ac15f4a058a3e)))) (q (q (q (w 0x14842c0466b8c5e 0x2da702c43d1bf3 0x10960bf80c1084a 0x19d2709c5d70b25) (w 0x9ac5f5467584d6 0x38de0378b4e9c67 0xd9a746c06f1231 0x2712749c2130416)) (q (w 0x33c0ae49c580b6 0x14240a64eb5819a 0x2db62458b6c8a13 0xac2763c3010f51) (w 0x8c45a142b1852e 0x15f420784509d9b 0x13742c54ed18b02 0x3bb63c185d09dcb))) (q (q (w 0xbd60af82f502cd 0xdda72dce5b059d 0x39c6714f0587da 0x157e2af8c5099c7) (w 0x340a786c5350949 0x14ec7724d0381ce 0x82410382b89dcb 0x3c8634e87d29e33)) (q (w 0x504252802313a9 0x5f429d8d03177e 0x147c59c858093ab 0x3360668cba9e6b) (w 0x124c28a87eb0949 0x30661c28c188fd7 0x30161f2853d1809 0x2aa7a7c0e30271))))) (q (q (q (q (w 0x10ac4fb4f55849a 0x1c8c5ac8e829ecf 0x35d2741c7490e96 0x1ea26baccd9160e) (w 0x9b46ca4f77853a 0xcec19e8ad684db 0x1704131860a9b2b 0x318e6328c629ef7)) (q (w 0x31965c88c410755 0x1b0a217c42f1ea9 0x12f27aac06500b6 0x2eca7bec487099e) (w 0xcdc6ca4bb38c86 0xdfc31889269b2b 0x22527c0c4e311e6 0x178c7114f858e82))) (q (q (w 0x2e1e5808b869c47 0xb5631a82d5098d 0x121c5f2886313a5 0x21c6438872493a7) (w 0x31aa6bacabb1ae9 0xdb44e04c6b87c6 0x19e420a83be9383 0x15ea7c3c553086a)) (q (w 0x28e27c4c553086a 0x23fc1728663065a 0xb72196c64b10aa 0x3e2e32182ab022e) (w 0x300e04083a31805 0x38a2541c0eb1505 0xa440604f8d8a76 0x39c46e4f8f830a)))) (q (q (q (w 0x3e46078887491bb 0x3e562be816f0659 0x3abc4588307067d 0x192c33e8a390472) (w 0xd927cbc7510e6e 0x5b46104f998412 0xf0c78283c09843 0x3e7618983689f37)) (q (w 0x162a7cfc00910dd 0x3d543aa4fa18302 0x3e9619b8a0a9f47 0x1904342862f05b1) (w 0x1fa620687e89f4f 0xbce17982191e91 0x186458a4f4983d2 0x444544fa98ac2))) (q (q (w 0x3c127d6c12b1f57 0x6410787e116fe 0x12cc30d8cac96ff 0x1de42e74cad8972) (w 0xf7429345cf8d8e 0x275c4ee45278a5a 0x1bc2e183c08a5b 0x27762348e9093af)) (q (w 0x1f2a748cf8b0019 0x268c4c84faf802e 0x1dec5304991868a 0x1eca4d7c2a3135e) (w 0x1f227d8c7b10446 0x6947584fb3915a 0x2a165378a849d63 0x1f827dac34b06d1)))))) (q (q (q (q (q (w 0x234c66a4fb78f06 0x3ee600b87c899ab 0x2c4a0c5c18b10dd 0xf62589c47f0a36) (w 0xfc4458446588ca 0xd9c1b18669045a 0xa827ddcbf715fe 0x3ef633382a185ca)) (q (w 0xde01c803713b1 0xb4a4ecc619120d 0x167e0808da30b3e 0x292a5cecb9d0f81) (w 0x304c3424a4b8c7e 0x1812609c6490c2a 0xdbc4a14da397ba 0x1c4c08386c9128a))) (q (q (w 0x19921b7c5ef145a 0x250e18383610416 0x12bc14e8d7d1dad 0x2ad410e855506de) (w 0x12be71c839310aa 0x366c425848306dd 0x38e4257833b0cee 0xfc465f436f8726)) (q (w 0x28e2257c107128a 0x32fe42a8ab58472 0x3daa1d6c0510759 0x3d44ed4d7d8636) (w 0x10b62168c8293b7 0x358a641c48d1bcd 0x138446e4d63890e 0xd261a4899091bb)))) (q (q (q (w 0xc5a4c8c0091809 0x16cc4c943178b76 0x30160888c689327 0x28c23afc5b30ebd) (w 0x16ec71b4c698b72 0x38de2d98e3e9bcf 0x2aa014c02d0051 0xb606080b90482)) (q (w 0xbd2055c5b70ff1 0x88c3e942418806 0x15c42758f6285eb 0x11f428d84968807) (w 0x3424291849689d7 0x15c467689cd0826 0x404111884908fa 0x1efa4e6c7bd100a))) (q (q (w 0xcdc2cf4ced8b72 0x1454201459f802e 0x28b45858e6c8807 0x1d442e685ef0e42) (w 0x67c4de859a8b9b 0xbec2e28dc4833f 0x28e20cfce95033e 0x13ac4e647df8fbe)) (q (w 0x26f617a8b9b0d2a 0x9924e6cec30fed 0x167c3e14265860e 0x167e5cd86ad139a) (w 0x305419b89430b99 0x167c3d586ad0f5a 0x192c2758e251ca6 0x2e6c2fe847d137a))))) (q (q (q (q (w 0x225c3fa459f85ea 0x70c29c45cd9dd6 0x3bac2e687f504f6 0x1a5435687e5102a) (w 0xbd45cd80170b72 0x3bac3e045398b3e 0xbd429c859f033e 0x5c67687c508fa)) (q (w 0x28a20cfcb9b0d5a 0x1f7c1c58a790d2a 0xbd45cd847d0966 0x100a29cc017033e) (w 0x15240cf8b9b08da 0xdac1da87be8807 0x11f429c8403092a 0x5c2dc819f1736))) (q (q (w 0xed60a18f4c833f 0x67e0cf8f0b0f8d 0xc246e2820f113d 0x2f0429289448807) (w 0x199a236c7210ec6 0x13f433345398a3e 0x10f470b459f8c9a 0x16c6ef86cc8b9b)) (q (w 0x35c23f2c12b00ca 0x1fd60ff82010bf2 0x190c00581171971 0x14fc1948166912f) (w 0x27361a282d8937b 0xb3a514cafb03b5 0xb12173c2e705ca 0x159460d4a7981d2)))) (q (q (q (w 0x37c61a4afb8c7e 0x2e6e5fc88869617 0x30d622f85630b15 0x28e265cc4131ca1) (w 0x80a6efc411081e 0xaa477f88d10e6a 0x1cbc1f0473585b6 0x8c411c85ae91a3)) (q (w 0x16d40db8fa49c2f 0x39460458f4e9c4b 0x21926b1c3871ac5 0x3b5e2dc8e6d836e) (w 0x27b2775cc2d16c9 0x1e82785c4890a5e 0x154475d4f4d82da 0x2efc0064ebb8202))) (q (q (w 0xde01a80369e9f 0x220e244852f1105 0xe4c2a88bcb1b51 0x3a406c8d3c9797) (w 0x12046b94da98546 0x3d8e24d849708fe 0x316608984d918b1 0x32475c2a311d5)) (q (w 0x13645d28c591a2e 0x43c2478a64974b 0x148c5754a6589aa 0x35040954f6b8a36) (w 0x2aa46fc4d41824a 0x37fc2a7854b07c2 0x37fe2a88cbe9bf3 0x13d62bd84f50c11))))))) (q (q (q (q (q (q (w 0x26c626c8c591361 0x2b527d2c3ab1445 0x6cc2d54fbf82de 0x277c1674fc18bce) (w 0x1016202815c93bf 0x12fc1d280911b3d 0x301c01089129b3f 0x147c4a74fc38c62)) (q (w 0x1d427e3c16f1f8b 0x18745614fc98a42 0x3f3628f8df09f97 0x15fa7dbc7151f6d) (w 0x254c3424fcf886a 0x17446db4fd18bf2 0x37127e9c78307c2 0x3ef44a24fd59d26))) (q (q (w 0x170c58e4fbd8c96 0x367e26c8d9e9faf 0xf8242bc0e310ad 0x3eec2c04fd98fd2) (w 0x8ac11785ae9f77 0x3f7670b83651fb7 0x14842bd83f10cc5 0x3f862b988ae9fbf)) (q (w 0x16b27f1c7151fa5 0x11ec30d82d116be 0xcd43634fe58c3e 0x3dee2e48f7a9fcf) (w 0x2f024e0c6171381 0x2d4c1694fe98a9a 0xcdc0db85b91b5e 0x3fae02281cc96a7)))) (q (q (q (w 0x32c27f6c0650789 0x14ec7d04cb181fa 0x3fbe2688eea9f43 0x1814304820b15cd) (w 0x4046c68cd095cf 0x3fc654d84989b1b 0xafa215c42b1ba9 0xf526eac2a701b2)) (q (w 0x28a220fc593083e 0x268c3e04a29835e 0x3fce20985a89347 0x2612664ccc90f81) (w 0x276433d498587e6 0x1f4a4ecc337036e 0x3e45c44ff58036 0x295425082c49fef))) (q (q (w 0x3fe631389ae8943 0x28727fdc16f06cd 0xa7c7bb4997932e 0x319e1518c669eef) (w 0x19fa7fec6a90f9d 0x3ffe19786711a36 0x261a800c8ad0fa5 0x19641f45003962a)) (q (w 0x401e12281cca00b 0x3e407e88691151 0x6dc4998f650676 0x6f467c823aa013) (w 0x402e19e82330bde 0x8ea806cfad1545 0x8cc2f781bd14e6 0x88c414500f867a))))) (q (q (q (q (w 0x52420d50118036 0x217a0a4c6590ad2 0x1cdc1a090138602 0x120c1cc8fdf0ea2) (w 0x35dc25a84b90c2e 0xa5c08082d1037a 0x2b7e1808ade8973 0xb3c17382311d31)) (q (w 0xfd45c1501585a2 0x126c00c8b82a02f 0x3a0280cc8a9133e 0xa5c43b82d10462) (w 0x403c6f288b09d03 0x39445d18138a037 0x18fc2b48c509747 0x40761d183ce98a3))) (q (q (w 0x284a80fccbb1065 0x26145c1502197fa 0x198c4bc849b0322 0x147c30f86171956) (w 0xa6c6cb4b839522 0x14c02283d09b2f 0x409672a8496a047 0x20ba813c19f0f91)) (q (w 0x1f2a814c839033e 0x1ab43e7502ba04e 0x11402182d6a05b 0x40c62af83e8a05f) (w 0x126c4c2847f1311 0x5742848166a067 0x1f02190c321206b 0x83c15c5037969a)))) (q (q (q (w 0x40ee1848dc52073 0x2ca408b88530019 0x174281ec2a3116a 0x11461f8845119de) (w 0x5a41b482910f25 0x32dc10984510b02 0x199c17d8349128a 0x154c32587cf0f7e)) (q (w 0x12441e484c699df 0xd146af848f022e 0xc74429903d001a 0xa8c68d8643116a) (w 0x19c43e38cef0a92 0x1f22248c7c11f2a 0x1f04248851f169a 0x68c53c44918fa6))) (q (q (w 0x218643087c08347 0x29e642a8aa511fd 0x12443e08e270f49 0x1f52248d02d0f9a) (w 0x1f3c2488aa58d2e 0x131a248c7cf0d46 0x7c0064b4d96ca 0x389e62d883099df)) (q (w 0x21526e6c5211b99 0x3ab47ab503d92fe 0x33143e54f579ef2 0x410627387a4a07f) (w 0x255a23ac42308e9 0x138c63a495784d6 0x27d64fa87a4a087 0x2aba822c4d30f99)))))) (q (q (q (q (q (w 0x2d5c7a25047860a 0xff61fe8474a093 0x11d66008b0b0019 0x37e2825c3070e29) (w 0x26940b3504d9a82 0x2fee4638bfaa09f 0x1f4a770c2231dc1 0x22c2828c22312ea)) (q (w 0x38416150539672 0x215c79d5055854e 0x152c7ae48578272 0x1f040798b629e77) (w 0x3d761988d1096c7 0x380a798c26f1e61 0x3ddc1694e039402 0x40843e04f77859e))) (q (q (w 0x3b1e1848ec6a043 0xc7468b8a4d1e9d 0x415e0bd88e901ca 0x1f02786c4891e19) (w 0x2ed47a742bf857e 0x39626d8d1701ca 0x2ed62bf84fd1a85 0x3960bc80e50f81)) (q (w 0x135e27784d71f61 0x202a7a7c651110d 0x248a7d8c8090446 0x3de455b8b251606) (w 0x202a491c3371642 0x1e7a82cc80d09a6 0x33dc187479f9a3e 0x416e34987c49a3f)))) (q (q (q (w 0x17a45e0505d8faa 0x138c2668818a0bf 0x418e5c883e8a0c3 0x21da832cffd100d) (w 0xb2433250679546 0xfbc6e142c98612 0x2c2a834c6070c16 0xcdc4a8506b8a76)) (q (w 0x2004689879492a3 0xdfc785839ca0db 0x19d60db8674873b 0x288a7f3c3311fcd) (w 0xc743e04a238c76 0x41be2e38894863b 0x15ea838c2431719 0x3112839c4390a9e))) (q (q (w 0x332a622c17f0522 0x2a643e04ccb81ce 0x129e31684a69533 0x3e5a83ac065024d) (w 0x359a7cbc8551916 0xcf423650778aae 0x2a1c66d8e1d0aae 0x11b63258d2d1472)) (q (w 0x1822624c3a11891 0x492696c5eb15ca 0x2626ebc12b1bae 0x251283cc0bf171a) (w 0x147c25785391676 0x2cee2a9854d0c96 0x37f27eacfd51c41 0x1d2776c7151dda))))) (q (q (q (q (w 0xcdc43846d78dae 0x41ee07987c090e3 0x3f3a7d1ccf51f45 0xe142554fcf8a9e) (w 0x1f0283ec0e70a86 0x171c3344a8d951a 0xf9c2b48c64a0ff 0xa9e15387c098cb)) (q (w 0xb22840c5190af9 0x26b43e042c98c3e 0x3ce079904e935b 0x413e2f58ae30c11) (w 0xdca841c3011a65 0x29aa1b9c3930b6e 0x81c7375085841e 0xc0c74983671726))) (q (q (w 0xc9619287c09cdf 0x1f020ccc1990f81 0xb043e042bd857a 0xb7e16f87c08583) (w 0x1f02428c8510f81 0xc6c3e043118622 0xb0e16187c08637 0x1f02162c2c50f81)) (q (w 0x3bc3e0485390a6 0x37606e87c081df 0x1f0206cc0d90f81 0x3a43e040e181c2) (w 0x3d607a87c081d3 0x1f020cec19d0f81 0xa943e042a38546 0xc5618a87c0854b)))) (q (q (q (w 0x1f020d2c1a50f81 0xab40d541a98352 0xca619487c08357 0x1f02193c3270f81) (w 0x23543e048e991d2 0x262e4c587c091ab 0x1f024a0c9410f81 0x24b43e049a5934a)) (q (w 0x293652687c0925b 0x1f02528ca510f81 0x29843e049299252 0x29c653887c094c3) (w 0x1f02531ca630f81 0x28343e04a35946a 0x295652a87c0941b 0x1f0252bca570f81))) (q (q (w 0x47c3e04a8f951e 0x1dde3bb87c0823f 0x1f02594cb290f81 0x2bd43e04b2d965a) (w 0x22e645c87c095eb 0x1f025bbcb770f81 0x24e43e04a7d94fa 0x2ff65fe87c09273)) (q (w 0x1f025f4cbe90f81 0x31343e0487d90fa 0x1b3e36787c0989b 0x1f02603c2ad180d) (w 0x22ec3e0487f90fe 0x324e64987c09177 0x1f0268bcd170f81 0x35bc3e04db99b72))))))))) (q (q (q (q (q (q (q (q (w 0x233e46787c09adf 0x1f0273dce7b0f81 0x22cc3e04215842a 0x3a5674a87c09167) (w 0x1f02449c8930f81 0x2b343e048a39146 0x2e7e5cf87c0959b 0x1f024e4c9c90f81)) (q (w 0x3d043e048b7916e 0x3cfe79f87c09e83 0x1f02781cf030f81 0x35f43e04f719ee2) (w 0x2e3e5c787c09afb 0x1f024edc9db0f81 0x18dc3e04a499492 0x238e47187c08c6f))) (q (q (w 0x1f02335c66b0f81 0xd243e04b6d96da 0x26be4d787c08693 0x902296c52d0f81) (w 0x26343e04241855a 0x2f4e5e987c0931b 0x1f02758ceb10f81 0x26f43e048839106)) (q (w 0x23ae47587c0937b 0x3f0a144c2890f81 0x36a43e042ad855a 0x319e63387c09b53) (w 0x1f025d2cba50f81 0x12843e04fc39ff2 0x3fe682a87c08943 0x1f020d1c1a30f81)))) (q (q (q (w 0x415c3e04dd59baa 0x3ce07987c0a0ab 0x26aa3e0cc7d0f81 0x221a63ec0130022) (w 0x192c33d88550832 0x421e5518126a0af 0x2962697cd2f0571 0x63c15c50898b7a)) (q (w 0x251464d8988a117 0xb447af8dda9937 0x186c2d54ddb852e 0x21a619d8868a11b) (w 0x63c499833b1bb5 0x96c4814ddb8322 0x3bdc66c8b56a11f 0x322277bc2b31d5a))) (q (q (w 0x2b8c7034c899b4e 0x35ac3038dfd05ca 0x387451c8a871b8a 0x33c5ed4d6b8c96) (w 0xa8c42882d910a6 0xb0a5edc6411126 0x3afa848c2a5062a 0x23ca75fcdc30322)) (q (w 0x11c45c852d0c62 0xf3e5b683cf07b2 0x2752296ca570b2d 0x35bc47649d589c2) (w 0x2d2631f8b48a127 0x412a717c5511c5d 0x36d476c504b85fe 0x148483f4ed98b92))))) (q (q (q (q (w 0x42566008874a0ff 0x425e24384cb10c5 0x208a075c0eb13d5 0x2dc45ea49eb97ca) (w 0xfa406684c496e3 0x3365f285370a5e 0x23cc1e88d2b19dd 0x2d942b1848706fe)) (q (w 0x14bc26883e908c6 0x3360668be50a6e 0x11b2297cd8d1ab1 0xe7c7e5446d998a) (w 0x14de0db8b25059a 0x158e19c8e710fa5 0x33be5d981151f85 0x40626acc6290581))) (q (q (w 0x192c28f849b130a 0x267c55990189b1b 0xb445c388a49ce3 0xc827e1c61f0902) (w 0x160c263432183fe 0x11cc83c45838986 0x3a960c78ea488e7 0x1602709c37b1c25)) (q (w 0x1f143e6844d1406 0x136408981389f97 0x9c051501980fe 0x42661fb85d0a0f3) (w 0x426e18286671726 0x166a84ecb1f1161 0x2d541ec509f8382 0x42868278fe896ab)))) (q (q (q (w 0x2722851c33713f9 0x178c62150a58382 0xca445082bea14f 0x3f0e30d8fc2a153) (w 0x42ae11a82391265 0x42b62df82570c12 0xb4c01e829f0211 0x6dc2dc8af7120e)) (q (w 0x42be19b870f0dbe 0x42660fb90991c01 0x69c2cc82250061 0x315c42e84a8834f) (w 0x1864332422586fe 0x18747e087648953 0xae4159818f0322 0x3a2e12b8e8aa163))) (q (q (w 0x18c4272837f083d 0x89462b885d0912 0x107e22d8ac4844b 0x23ca112c2251995) (w 0xdfc046801f055a 0x2b161f183ae855b 0x384c0408c2907d1 0x18c42448c07001a)) (q (w 0xdfc2518e291616 0x3422c8c028947 0xdfc24583e9180e 0xfa422c901c9807) (w 0x300c43a88f288b3 0x128c2a1853508b2 0xab45aa4c0786fe 0xdfc2518535180e)))))) (q (q (q (q (q (w 0x1164781800c855b 0x8dc4798f0d0c62 0xdfc1568b6d20f6 0x1e940b68792855b) (w 0x1e9222cc471044a 0x89423884591e8e 0x331481d8dcc88b3 0x132c6f087cb13d2)) (q (w 0x7040c682ad0866 0xdfc3ec44a388b2 0x27a634b87c491e7 0x1f5422c81c111e6) (w 0x18440f944a38946 0x11641e684a30b36 0x1eea1e6c2ad06fe 0x5b43cd44a39e9a))) (q (q (w 0x128e251801b0f66 0x427c2c9818d0575 0x1f4c1bf85d51d2e 0x116421985810a2a) (w 0x132c23883cd0946 0x13743e68225055a 0x13743e643cd855a 0x2043c54459855a)) (q (w 0x3622308c00d0947 0x128c1e984271ae2 0x10c17044a38be6 0x263a3c5c3d3008a) (w 0x6942cd405180a2 0x22444b0498f8bb2 0x404448c55119a2 0x28b41048b1696db)))) (q (q (q (w 0x15445878b17836e 0x14646e28cc51376 0x1eec3d389450a42 0x17542e2845916da) (w 0x16e458b4c07844a 0x14da58bcb0f1472 0x2c941cf8c690cee 0x2d642ba874b0b72)) (q (w 0x14646e28b170aa6 0x20dc3ee89450a42 0x8941d88c070f66 0x171422c82ad0996) (w 0x380480d45378baa 0x148432582970806 0x235258bc9450a32 0x371417d8b1720f6))) (q (q (w 0x132c41b89450a2a 0x17542e28459055a 0x2db43d245378a6e 0x14de22c8537044a) (w 0x166c0c688a9213d 0x166a46ac37f0a6e 0x2c5e1bf85371cf2 0x6dc0ee8e650b59)) (q (w 0x301e3ee85b916db 0x4042dc81b70a5d 0x34da614c7bf0a5f 0x308c196851520f6) (w 0x6c2a88c290f76 0x63446a8b17180e 0x14dc2c9859b0b1a 0xab4265822506fe))))) (q (q (q (q (w 0x2db2196c459079a 0x33b43df83cd06fe 0x404744897c8a6f 0x381a46ac61b0c3a) (w 0x76c290851919ee 0x213451486630cca 0x1e9c4dd87bb036e 0x16342c985c511aa)) (q (w 0x14dc30e86150c36 0x6c112845906fe 0x1eb4739870a8a6f 0x81c2f886970f0a) (w 0xf4c02b81df19f2 0x2b0c2d5838b0732 0x1ef44dd87bb036e 0x1fc23d3c5fd0f4e))) (q (q (w 0x187c75b897d0aea 0x1fc60808cd105a2 0x17143f881b70f7d 0x16342e287a70fa6) (w 0x14dc0c689130b36 0x11641e6822506fe 0x2d1229bc01b065a 0x14dc3e547a78c4a)) (q (w 0x70229bc2ad0996 0x1f2a158c18d0562 0x1e9246ac2ad0996 0xa3c0f649bb939e) (w 0x49c5ff87c500ae 0x1e943e987f1035a 0xf342cd85c51376 0x116429b88d50036)))) (q (q (q (w 0xdfc11282ad0996 0x1f4c15889e883db 0x235400d853703da 0x7b419687d483db) (w 0xac62448c0283db 0x40fa196c2250f49 0x25142e286130bc2 0x132c3ea87d3051e)) (q (w 0x122622c83cd055a 0x122229bc53507d1 0x122635185150d2e 0x1fc640188f30fed) (w 0x23120f1c1e305b1 0x14d40f186130be6 0x18cc35987f111a6 0xf3426e85930c4a))) (q (q (w 0x15141bf875d03da 0x78e15684e30912 0x231632486630fa5 0x184429b48d58a2a) (w 0x1fc446a858f13de 0x17142eb81a103da 0xf342a2848903c6 0x3374409453786fe)) (q (w 0x19043ea8945106e 0x7b426587f10a6e 0x151419682ad0a2a 0x78c2e2848908b2) (w 0x15244b2857c8a6f 0x128c2f980931ae2 0x18ac28a853507d2 0x346c4da857c8947))))))) (q (q (q (q (q (q (w 0x128e28a84cb0946 0x128c4018e630fed 0x17142eb85371226 0xcb4244854503c6) (w 0xf34156837f0eba 0x78e28a81ed08b2 0x398c196c9e90fa9 0x17143e98515128a)) (q (w 0x12261bf8e970b36 0x18cc5f689cd0d65 0x128e2c986130c4a 0x10a425185c51db9) (w 0x6ac01083d3000e 0x138c0f183cd06fe 0x137424487d50a2a 0xb6a251c8c7055a))) (q (q (w 0x109c342862f1442 0x190429a83e90852 0xf4c56284a311a6 0xdfc0d580070042) (w 0xab411283cd0996 0x2f62251c1e30912 0x3ffc5ec45378d02 0x189431985370faa)) (q (w 0x176410b85930bc2 0x132c1bf84a303fa 0x12241568459079a 0x7b43e1854503c6) (w 0x15447ca880283c7 0x1ff43d588050036 0x7b422c84cb044a 0x12260f182ad0a2a)))) (q (q (q (w 0x1acc251c01b0f95 0x17f41d884890922 0xab426e84e30996 0x231431b448983c6) (w 0x78c156849d0a2a 0x12762e284890d12 0xb1417d86690fa5 0x1a2424f849d0b1e)) (q (w 0xab428a81e30912 0x15243d3449d8b8a 0xfa464a85f30afa 0x14543e285430a6a) (w 0x263c469849d0b26 0x17f4248822506fe 0x122422c81e30762 0x1f0a0f1c1ed0f86))) (q (q (w 0x17cc3d341ed83da 0x14dc10b44899742 0x17642c9859b0c66 0xf341bf81fd0eba) (w 0x1e2a10bc1ed0c82 0x1341e9449d80a2 0x9ec0e18081049e 0x244c10181ab0bea)) (q (w 0xdfc24e86330552 0x85c4698641079a 0x1cd40d5424f83da 0x7b410b88d30c82) (w 0xab4265824f023a 0x12241d7449f844a 0x127c77f8912875f 0x132c112824f023a))))) (q (q (q (q (w 0x7b410b88d3055a 0x244c1d783d2849f 0x93c003802b003e 0xf3415684cb06fe) (w 0x85e0f6821711a6 0x21d2127cf6f0569 0x202a1d7c9130056 0x93c41b88f311de)) (q (w 0x71c04083d30716 0x17542ec81ab075e 0x164c0c6802b0faa 0x11641e6837f1226) (w 0xab4265821703da 0x12741978d78849f 0xf3441b80df001a 0xac319862503da))) (q (q (w 0x85c22c87d50576 0xdfc0c682ad0996 0xae127858f03c6 0x21cc19780f71dfd) (w 0x186401585510cfa 0x63412781ed056a 0xae22c82170faa 0xcbc1a28d791029)) (q (w 0xaec24e88748577 0x176407887d30fb2 0x18cc0158e970b36 0xdfc10b824f0c4a) (w 0x11641e682ad0996 0x3734767402b83da 0x1464290830907c2 0x38044a28dc50b72)))) (q (q (q (w 0x1f5449788370fba 0xe2c5d084291ae2 0x102c003802107a6 0x6842e285d50bb2) (w 0x18b423d89150562 0x333c48985931c26 0x132c1bf802b1a6e 0x78c22c83cd055a)) (q (w 0x28c0c5400783da 0x341d183d300f6 0x384c781848b122a 0x89469b8ccf178e) (w 0x263c0f183cd09ba 0xec42fe849106fe 0x41ec15681ed000e 0x138c3e88007800e))) (q (q (w 0x384006402b855a 0x37e06f8c368317 0x2ca20f1c07b083d 0x21fc0c541ed944e) (w 0x17fc51b418b9976 0x12ca10bc6690cce 0x153c2f283991432 0xab65f08194849f)) (q (w 0xd8a003c0071779 0x121c67142b19faa 0xebe224888e8577 0x14641058b212139) (w 0x5bc30683670a42 0x192c18288ff1726 0xf362a690808417 0x1b1c5ab8ab5154d)))))) (q (q (q (q (q (w 0x3e243bc87811312 0xf4e10986610ba2 0x1c1a20fc463079d 0x84c1b0403f807e) (w 0xf4a133c2670c0e 0x147c4a28fdf05ca 0xf4e32588550a72 0x11664588e551679)) (q (w 0x59a244cdc50b92 0x3642248c09b01de 0x81c44f449d888e 0x12ce2078fd2893f) (w 0x181229bc4471ea1 0x6344d5458f886e 0x17462c9859506d6 0x176603b8113026d))) (q (q (w 0xeaa2f9ca4f0935 0x18ec2698a231906 0x413c6918e2c8beb 0x10f41df46118bc6) (w 0x3e641b1461386da 0x2cec1cb8f628c6f 0x1a062db85530a3e 0x1c2c30a874916f9)) (q (w 0x258a359cb370cf6 0x8ac7164735807a 0x383c724475d95c6 0xf9c2fa478b881e) (w 0x1f660198f628beb 0x131a3eec5ef150d 0x1fc6321848f022e 0x2f8243acbe90019)))) (q (q (q (w 0x640ca847f06da 0x21fe4bc84970936 0xb9c16981bb15ad 0xec43b41bb81fa) (w 0xfb45b542e79266 0x308c17a488f8936 0x23562f18d74918b 0x24c2477c5c31e71)) (q (w 0x1ee2456c7cb115a 0x1a9c3e848f38d3a 0xa9c18f82be9227 0x25960ce82c4922b) (w 0x38fa4c7c5e10861 0x28f449949bb8202 0x1b247ab49cf867a 0x2143df49ef9606))) (q (q (w 0x664513877a810b 0xa8c5c7898b1532 0x190444982d89433 0x3d2416c4a238546) (w 0x15847108c30946f 0x38742aa85570ea2 0x28f62f1864b1d52 0x38746f683391a61)) (q (w 0x15842f18c3114a6 0x2bac7c24a4f8c96 0x155c20b4ab58eaa 0x284a20bcddf0bda) (w 0x3bac25f4ac5803e 0x2ca6268873a962f 0x352259ece950f7d 0xa6c0c890b11542))))) (q (q (q (q (w 0xacc15c861d0532 0x16140a84b458b76 0xb7425f804b008a 0x1a9c2698119143e) (w 0x546151863d1456 0x267a2c2c95309e9 0x3e44e1499f8a3e 0xcf42018f749387)) (q (w 0x2d865b087fa943f 0x2dae41782231071 0x1efa5b6cceb13dd 0x3a8c8454b8f8382) (w 0x10e43a883651c42 0x16d428e85171886 0x2e862f1816f04d6 0x2ef653e811d1519))) (q (q (w 0x5bc14b908f1ded 0x2f662258e7e978f 0xac48258ae31681 0x11141e6875107c2) (w 0x2ff2158c64b02e2 0xf360768a51063a 0x133c5a0c1131c85 0x2ff63e58be1879a)) (q (w 0xb120f9c1f30f7d 0x2932601c0e90352 0x13540a08c07863a 0x1f2c07487cd0312) (w 0x30de3bb87be9853 0x3262bc31d0589 0xc746148ccb9baa 0x34ac2a48a389853)))) (q (q (q (w 0x178c4448113027e 0x1a4c35488411076 0x333e26d869f0fa6 0x3f8a66ec34903d9) (w 0xfec1e84ce39a1e 0x16dc57b43fb8802 0x170c3e087be8803 0x343e1a487fe8f83)) (q (w 0x3a9a698c633057d 0xc741628369031a 0x15c03e87bf0b86 0x228441e881b026e) (w 0x34de0898ccf18b2 0xd526a4c2a50579 0x18d402984c70d06 0x6646be8db91492))) (q (q (w 0x44c03e8cc90406 0xa544304355858e 0xd543df81b7059a 0x1efa1aacd37065e) (w 0x292602b807d169e 0x1541c58401171d 0xaf2200c18d1492 0x1efc0db82cd052a)) (q (w 0x92c11f84011dea 0xcbc08983551212 0x316440d87c11a6e 0x34dc6878ccf107a) (w 0x1f2c5fe8c291112 0x22845df4355863a 0xd540c484d50803 0x1e8a1aac7cb1852)))))))) (q (q (q (q (q (q (q (w 0x29e4059800d0106 0x1f06128857d0af6 0x1f0441ec51f0f91 0xf3668b8401079a) (w 0x15246958c070019 0x21821e6cd17079a 0x1006603800d054e 0x228c2638635057d)) (q (w 0x23fc53c82fb0a92 0x18a472247c1907a 0x11242bd88610a92 0x20bc41187a30a3e) (w 0x100403b80470f82 0xf3426781330262 0xd1a099c17b04a2 0xc741b482c5034a))) (q (q (w 0x944099817b1142 0xf3626c90548267 0x4ce1aa87cb0266 0x364200c2a70581) (w 0x20f64508c568f83 0x15c3df81e1031a 0x68a099cced0266 0x136447441a38636)) (q (w 0x3bca444c1330f96 0x2f843e448e98226 0x26a45d786689213 0x147c0d482c505f6) (w 0x4dc0878113001a 0x26dc3cf49a99212 0x6147b485808f3f 0x242428f89a902d2)))) (q (q (q (w 0x1fe422388009213 0x1e7c0c28137022a 0x222445089089353 0x4ce1aa87cb0266) (w 0x19bc0b385db0145 0x131c2a4857b0a2a 0x340898137008e 0x18d40d481a50f3e)) (q (w 0x27247a086a30cd6 0x22840bd8f3f2152 0x1f4c1aa87cb063e 0x36448a40a38266) (w 0xda454b82028cd7 0x9f452681a3004e 0x27242ec82a5001a 0x28c0c288a12152))) (q (q (w 0x1f4c335831f0f96 0x9e3e583cd0266 0x196c17c88e9026d 0xda445381e7054a) (w 0x20f44b28199068e 0x1f2c450831d02f6 0x235c01340a3804e 0x1dda099c0270382)) (q (w 0x22403e800d01b2 0x1aba099c0270266 0x68e32290a50ae2 0x68a0e0c2fb0fb5) (w 0xd5401380a30266 0x106c26140278fa2 0x4ce15282f88147 0x1f2c01384db20a9))))) (q (q (q (q (w 0x68e5ca8684804f 0xafa0f3cfcd05e9 0x1a4c3e842f98c5e 0xf3611287c686ab) (w 0x57442c827d20f1 0x1a0c2b68f3706d2 0xd1c10f832089b7 0x12b40bd84db0d0a)) (q (w 0x1a6417c88a3004e 0xafc15382a5058a 0x15407b8ec885f3 0x8941d487c31492) (w 0x63478387bf095a 0x1c9c78b87c9131a 0x80c124824d0bee 0xa9414a8027058a))) (q (q (w 0x1a5c1aa82bf0546 0x15616281a505f2 0xf940a684051899 0x2efc27784e71792) (w 0x37541528c03001a 0x15469886af057e 0x1fbc3e4424d82f6 0x936013824d0446)) (q (w 0x9c17cd0270fa1 0x4ec08f82be8643 0x62401384ad177e 0x13b4190411f849a) (w 0x47e126811f09c2 0xcbc3e684ad1af1 0x1f54152827f06d2 0x12b4126c4f11ee2)))) (q (q (q (w 0x47c35187d300aa 0x2efc6654321804e 0xc8616280210642 0x1aa4190824d0281) (w 0x9c25686a30fa6 0x9360bd811f00aa 0x2d72190c6a30fa5 0xa94430435582d2)) (q (w 0x2cbc1b4427f84fe 0x9fe325835504fe 0x346c13f82250f91 0x15408f824d0f9a) (w 0x1543ea8027095a 0x47c356811f0642 0x1560cf87d0804f 0x9a08fc5bf002d))) (q (q (w 0x1c7834027863a 0x9e4508026800f 0x936423832b002d 0x1f5203ec07d0f7d) (w 0x27e47fe86931986 0x9fc63987ca84ff 0xd5634f87d284ff 0x2f8c3e3427f84fe)) (q (w 0x101611287f88753 0x1efa26dc0e713a9 0x2e5c3c941ef83de 0x22e416144f18f8e) (w 0x19ae1728b368adb 0x4ac07c80fd1a7d 0x97c38a469f824a 0x369c1b183670666)))))) (q (q (q (q (q (w 0x158c33947279ef2 0x1f6e2e38ad08eef 0x7c49481c3146d 0x6741518a8f1532) (w 0xb640e189a4907b 0x148c82b48598546 0x67c47f88618a36 0x22263e687d50fa6)) (q (w 0x3404d8083016d 0xb64088810d048e 0x234c53888591476 0x19041518325134a) (w 0x22843c982a3057e 0x20e0b48171192a 0x1dd40b185110d09 0x11a472e85f907d2))) (q (q (w 0x29ec05c828b08be 0xa2e0258045013a 0x117c1f485891e19 0x35c2453c9dd017e) (w 0x1dd40fe82430a22 0x11a4079815f10de 0x41ec29d800b016a 0x10c48028d70816b)) (q (w 0x1dd434a82930486 0x2d405c809d013e 0x40d205ad07b114e 0x7fc192809d1d6a) (w 0x90e0748a8e82bf 0x43406c8641135d 0x238c1ab8243001a 0xbe43e542438f4a)))) (q (q (q (w 0x32cc27084ed05f3 0x39ec0e580531466 0x1f22029c64114c6 0x424c0294395872a) (w 0x1e9404181690f9a 0x15c52e40538486 0x9ac4b581df0f8e 0x1f442dc86950f9e)) (q (w 0x2fb41a88247151a 0xb743df81ad0396 0xa8c4a5864102d2 0x232c4c5408380a6) (w 0x117c05380bd0487 0xc94298853d07d2 0x13405c4469813a 0x306c6858589008e))) (q (q (w 0x16d43e880170f96 0x1a5428787cf0d22 0x58c3e48f37029a 0xc9404e846901e6) (w 0x1904469834f06a2 0x2fa026c00b0f7e 0x34a42c486950526 0xa2c00b87cb0aca)) (q (w 0x2d44d285b90f92 0x11402581c90fa2 0x1341708a8d00a2 0xa8c3df894b0106) (w 0x14c320816906ae 0xb7c06e800c809b 0xb745388893038e 0x1904151804d10a2))))) (q (q (q (q (w 0x136029816f0f9a 0xeb43e88ee51f71 0x17dc2c584310d22 0x26942b3845f0152) (w 0x32140b0851307d2 0x3408e80cf01a2 0xe52041c7cb1442 0x1240218a7d016a)) (q (w 0x1904151808300a2 0x1a443e840518f96 0x90c05b40b58b72 0x234c1a78325013a) (w 0x20c02880490086 0x1f22028c7bf016a 0x20e28a853b10f2 0x41ec5bb81c31445))) (q (q (w 0x1a443e8819f0f92 0xa8c3e5808300a2 0x10bc838405186ae 0x196463286850b12) (w 0x1244594886f134a 0x20e04d80ef0aca 0x2e43d380210b31 0x159405485f71eb6)) (q (w 0xa4c5c6402191a6 0x5743428bdb085e 0x177c01089a512a6 0x14c472e8d350d2a) (w 0x26444de88d30106 0x34077809b02be 0x1442b281170232 0x1343e686411296)))) (q (q (q (w 0x5a4029812102de 0x32543e6402186ae 0x135427082f8809b 0x22840b480c50276) (w 0xa8c51a800c80a3 0x144088810d0262 0x424c09b405182d2 0x146450816900a2)) (q (w 0x852029ca030f99 0x1443e640838c7a 0x2fbc1ae81e0816b 0x23c3e587bf000e) (w 0x2f343cd40c580ae 0x4dc0b880c50f32 0x139426788cf0fa6 0x6343ea81690276))) (q (q (w 0x2284010909318ce 0x228404187d1016a 0x298205ac0212126 0x14c0418c9f0c86) (w 0x840b488a1016a 0x146849805106ae 0x6b41978a0b1609 0x23ac42887bf0b72)) (q (w 0x3ecc08c88b50c86 0x3cfc4a087ef001a 0x374a05ac2a30fa6 0x10642f784c71caa) (w 0x2a1c4a182e30a92 0x298c197835310aa 0xa8c08c8a2b10a2 0x3163ea864b06ae))))))) (q (q (q (q (q (q (w 0x3406e848f0d9d 0x1f2c47581cb10a6 0x3bc62340d1833e 0xbdc0688117001a) (w 0x252c0b4835706a6 0x222417d819f0f96 0x2d4197865d0ae2 0x843ea80510f4a)) (q (w 0x26c52680b681a3 0x92c11f8117001a 0x222417d80d114c6 0x252c2b88169065e) (w 0x67c3e580c50cba 0x1443d287d5016a 0x45c43a40d18042 0x1f2c06280d110a2))) (q (q (w 0x1f5405a82a3033e 0x11cc3e740c58042 0x8f45eb8007147a 0xb6442c804f048e) (w 0x1f5405a894b02d2 0xa8c15f8b770a76 0x841ab907b14c2 0x3143e48b9d0f96)) (q (w 0x41da003c0510f4a 0xcbc42a80d18aaa 0x23fc6e283f7000e 0x2e7415f87cb05f6) (w 0xa8c06287c920f6 0x843ea80b50ae2 0x105c63d8d66800f 0x23fc6e2839307ee)))) (q (q (q (w 0x137417d87c7018b 0x14ec83d84a51146 0x190c3e5819f0f92 0x1f5405a80070c4e) (w 0x1e72003c5710042 0x1ed2079c79102de 0x13208ec16b02e2 0x132003c051000e)) (q (w 0x285c6a5413180a2 0x1f243e5847d0c7a 0x22dc006907b0232 0x3dc15189ad057e) (w 0x53600381310fa2 0xcbc61886a70f9d 0x1f3a0afc0210faa 0x285c3e384731c6e))) (q (q (w 0x3dc00681170f96 0x17d469a41c98c7a 0x7245c68a2108de 0xb6442c823d048e) (w 0xca43e9815f14fa 0xa8c3ea814d134a 0x8409887d10c7a 0x536028800702d2)) (q (w 0x1464a580510f49 0x1d7c3e5414d829a 0x5443e387d50f9e 0x71c53a80bf08de) (w 0xd5c00680450096 0x3bc197802102d2 0x1a9c4d2898b01ba 0x2a3404182dd14c6))))) (q (q (q (q (w 0x4c401082a30c7a 0x1c3e88051029a 0x861ee8558800f 0x32028cbf90ab1) (w 0x20e45a883d1e7e 0x2742077c6430546 0x1f4c34587d5016a 0x6b41978a0a816b)) (q (w 0x1f5451388eb10a2 0x4c63218a19107a 0x2a641978a2710a1 0x2abc13582fb1b5a) (w 0xa8c2d881310f7e 0x1f1a098c643000e 0x1f542f18d871e5e 0x53407787be829b))) (q (q (w 0x1f3409887d10d0e 0x1f1a05ac7d3016a 0x1f543e68dc7122e 0x1f4431e86870d3a) (w 0x2d43e58fb31342 0xc3a05ac7d3000e 0xd8c31b82e31ef2 0x1a2419783530faa)) (q (w 0x49407b885114c6 0x1f2c321800706ae 0x1a6c3e889a10f7e 0x3be3e980b50f9e) (w 0x2d32098c02b0f8d 0x20c077414d88f6 0x1f444d087cb0c86 0x1f4c05a87cf0d36)))) (q (q (q (w 0x6c5d640838546 0x3d541e140b58ffa 0x3d8c5808cf081df 0x34041068bb910fe) (w 0x5462de89790ece 0x3d8c7aa8b01024d 0x2ee4240836d0eaa 0x340424b849b17f2)) (q (w 0x96c6d1415f8b7a 0x157417e8e490832 0x15fc7a589212092 0x16f400b844702de) (w 0x78673b87aa8393 0x420211fc2e71ec5 0x147c24d42438b3e 0xa2e3218c4e8497))) (q (q (w 0x135a149c0270f49 0x47407942dd89c6 0x47631482d481e7 0xbd216ac17917a1) (w 0x136462442df8eae 0xbe62358c4485ef 0x2732192c02b1f01 0x123c44b434f8546)) (q (w 0xe562da8fc086a7 0x2d52217c63d1761 0x9c67744318706 0x11a62da8e8a88bf) (w 0x38d2239c4eb05e9 0x8bc3ae44918b76 0x135e2f5905e845f 0x3daa004c0090051)))))) (q (q (q (q (w 0x192c30640298a3e 0x13ae0bc885689cb 0x329220bc399082d 0x16c475444ed8322) (w 0xdbe2db836e8a1f 0x1efa140c2810f7d 0xa143df42838506 0x6660cc87be850b)) (q (w 0x1efa13bc2770f7d 0xa3c3df428d851a 0x9ee13d87be851f 0x1efa13cc2790f7d) (w 0x24c3df408f811e 0x25604a87be8127 0x1efa044c0890f7d 0x2043df407980f2))) (q (q (w 0x6760ce87be8103 0x1efa0e1c1c30f7d 0x66c3df41c5838a 0x6860d087be8337) (w 0x1efa046c08d0f7d 0x7ac3df41c7838e 0x7a60f487be83d7 0x72a0f8c1f10f7d)) (q (w 0x73c0d541cb839e 0x25e0e780968357 0x11b204cc1cf0131 0x3a946e241cf802e) (w 0x2e3c2cb446d8612 0x164c11081aa8a23 0xa3c0f845138b2e 0x17bc71d867a8a7b)))) (q (w 0x201c11288088b2f 0x17d60e3800c8b33 0x17de0bd83451f39 0x25fa306c2a31ee1) (w 0x2b8c1a146cfa076 0x103c2cf8fba8687 0x4415a47578b02 0x75d824e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(3,100609676443681),(4,990911778010693765),(11,66527433515093),(13,139102516093015),(14,66498889919009148279898245),(16,12913153249393488019533),(18,66498447197157976790220944),(19,12953264180),(20,37783064352511172675223568),(21,16174981321),(22,62871743399174749788635270),(27,47832446869511),(31,21460573363691889757585447),(38,123155503390753),(40,12913153249393488076878),(41,123154966519841),(42,136354542051413),(57,1080969471806218304),(60,79723788034088),(62,84121834545192),(64,110510113611816),(65,824226905892225049),(66,80274080735272),(68,84121834528808),(70,110510113595432),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,7379346223155702169641),(76,7379382251952721133609),(81,609131789255712103353644368004),(85,900819989153259574),(88,571992890830880815),(90,1139528365683712054),(98,38388006891176302305943612),(102,123709488275657),(104,38386936975519726260879436),(106,968374535534575763),(108,84122639949876),(110,10000425012),(111,118761551634579),(112,117107988783156),(114,1121514514984083508),(116,84122639835188),(117,990910679572750469),(118,117108257234996),(119,119989724879847384238202898),(121,1008889889078911009),(122,117107988668468),(127,38085000673021548472754201),(131,468425493705203782),(142,8191322751510859112615),(143,544997683157966889),(152,16174981192),(153,9224227824150619832372),(164,77077138554231571474866308),(166,609133602755144509390490615891),(168,36574175421881090755174425),(175,36574175435395738733453337),(178,8117549280517546090629),(186,1819489987813892140),(195,74355948493304302285168775),(197,968391031362994228),(204,95118829191208),(205,11611185192),(206,90718635196456),(207,123703179010133),(208,11074052136),(209,631424986976067847868867133574),(210,11611185204),(211,8338811121961370976389),(212,11074052148),(213,774709854475821097),(216,69827377356839),(221,158475065629483205501621837831),(224,139650661326940),(225,100617059360808),(226,96218475716648),(227,100616522227752),(228,168800160858374197514638827182708870258713),(229,95668719894569),(231,314474553374970580061811040311),(240,55011733039563781911879734),(241,7969925795479465107591),(242,900767757921230873),(243,53332153114692),(244,792724804889280552),(245,96768164659240),(246,968378385771298868),(247,91270472073256),(248,96768164429864),(249,96768030212136),(253,220455974060076),(261,4686035998006323879961),(264,1080947481573662744),(266,9372053975568166846516),(267,37783101295542764286033980),(270,391853303916847126),(273,16979255381),(274,14295834777),(276,12483657775),(279,69825968087087),(281,30239925592079),(283,972894631259349140),(287,27808430148949908912529461),(288,5111711973284187454607561032073269),(289,563003285842657312),(293,68725986992196),(294,9372062992111659311189),(295,508963939007782991),(304,237713202851774116047855476780),(306,562985690569318417),(307,4169459613796336648237),(310,4169432557562143907857),(315,106114751782952),(316,97318524297256),(317,132503030849576),(318,106115355779217),(319,16711688345),(320,106114751766568),(321,97318390079528),(322,132503030833192),(324,137999716352052),(325,7932924208294592167999),(326,106114751537192),(327,132504104607784),(329,12952436760),(336,4021678473083544305710),(337,12282388532),(338,12550823988),(339,12013690932),(342,27203708975702418741567492),(343,76471974546469242857127960),(344,4686035998007196393489),(347,414377898989232164),(349,1013428677844312217),(350,103366039732276),(351,103366039601204),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(356,563017029201076269),(362,84122707042437),(363,104465886920854),(366,1139547609486663704),(367,572010484829167648),(371,34088551882759),(373,1315084628981489668),(375,1139516821348810801),(377,12819341489),(378,8322211925),(379,7933032307332046069895),(380,1085480223091335304),(391,4575067281746565644332),(392,106115557187636),(393,12953559214),(394,12685107252),(395,391853304319385625),(396,16980091054),(397,106115557072948),(398,12953559092),(399,139101174472756),(400,16174817404),(401,8855337975369738035254),(402,9298280526568509481108),(403,139100905906228),(404,16980090932),(405,1144024264971591785),(406,16174268480),(417,314473646348316744244521140240),(418,106115691372716),(419,140200686117036),(420,106115691372596),(422,69825297276990),(423,9076667379610039926836),(425,8191322755910046507155),(426,16711688316),(439,314474553374961560216091942956),(441,4686017978110793146393),(448,7969817682696907849860),(458,62128984023081),(462,1013428677709996168),(468,900789752046559319),(470,119310435016855),(471,436900845800923153),(474,85233956170207278378991634),(475,4362559541),(486,14295441480),(487,7969952820925855989812),(489,38388006963239394573197385),(495,1567320846489067599),(496,224306412503116),(509,8744729581171271843976),(510,8855513638850856026253),(511,972894631594926228),(512,90169886793780),(513,572025875844210733),(514,959366786456289334),(516,139101979877521),(523,69827377684559),(525,968384434159108228),(526,972861642083794953),(527,68010121106633659432599604),(530,7637821338010592051336),(533,13423403151),(534,9408807865323961368719),(535,75263602088707107264299143),(536,8892312547007516442757),(541,436900846203306001),(546,563003284902903825),(552,33853944704252141176717328),(555,1013428127551529143),(556,309510702373046261654355296300),(559,67103352950426297189957684),(561,123709689569481),(562,8892303533760948240520),(564,62127776063529),(566,38388006927186405009727496),(569,6107619413),(570,990910679573143686),(571,1080987069898621072),(572,131957435981998),(580,2576175538828874190838386907365422),(584,423386198628032553),(590,4612194978517903646793),(591,270246217769164845),(592,977398229745565748),(593,139102583955577),(595,1130522268021588116),(596,68726724984883),(599,4686036001855420047430),(601,1010196855121231822689615314988),(604,2555893124389851323875048970166297),(605,562985690569449504),(607,999917878962077846),(610,1013428127551529110),(619,38388006967750691788636218),(621,15101239449),(626,572025876515356719),(629,7969682573058819375249),(630,215419098289421144135301373970),(632,900799096821628960),(633,40136536694801),(634,42374213577169033840686215347518963760),(640,990910679573217433),(644,121508518387858),(645,628947897159993720095716720790),(647,6752080354658409496663),(648,124257967702056),(649,1017921276784058409),(659,1567320846489067604),(660,57178832920623),(662,107763146588212),(663,4686017978109585072153),(665,9408852905719624179910),(667,4464621033075992436809),(668,563017030140862524),(670,1085473624209555496),(672,7600959387707968512150),(685,3173213809135472132100),(686,4649007398023202455628),(687,9076811514592278274198),(688,563017031214440493),(689,572025328839942191),(694,7859159749997756465204),(705,9076811512392852226198),(706,347128891874316298711202260550556442034224),(711,4169459615997977288777),(712,13422764137),(715,572024229865472047),(716,864775246732394560),(718,544996034628599849),(719,68725852823612),(741,9076811516241478590662),(742,436895898267099168),(743,4575296993365510701100),(744,129757539377205),(748,7932820611758059298951),(761,1017903683054829653),(762,824250550828695592),(763,7121267467952397320345),(765,9372031469668080656549),(774,959370087005102132),(775,139100905013300),(776,572019282062999599),(777,3837359663229853835334),(785,16107118697),(795,35738289020960),(811,1139540462862188716),(815,68727731888181),(821,69826370838587),(822,4169459613796068098093),(825,572024230469156911),(826,508942495712092196),(832,314474553374966069314754093129),(847,21762694075073012154105860),(857,2576138397907649428783172820516908),(861,2804229396311381688324),(862,213856219611140),(863,216055242866692),(864,51682885181459),(865,218254266122244),(866,436884902009708561),(867,213858904293420),(868,222652312633348),(869,3318039),(870,224851335888900),(871,314474551271816547086895587374),(872,21761550277852453192908804),(874,3252489),(875,122406395747280599906304004),(876,3350793),(877,3186967),(879,3252503),(880,3173083187703512612868),(881,609134509375722241865087606921),(882,3350807),(883,29140413915141),(885,3318043),(886,3350811),(891,3318049),(892,3350817),(894,3219749),(895,3252517),(897,3350821),(899,17531416839961858464342022),(900,3350823),(901,216057927548972),(902,1783487578738401321),(903,217707194990636),(904,132506251657280),(905,222105241501740),(906,224854020571180),(909,3285297),(911,3350833),(912,213861052039244),(913,216060075294796),(914,572024230267854903),(915,15090008645184774283296),(917,4575080794195117850668),(919,3350845),(920,3187007),(921,743151116342337544),(922,319785813670150151),(924,3350847),(925,8302034753247350694033),(927,626472622134718654160500687036),(928,3252549),(929,4058752118410801831991),(930,3318085),(933,3252551),(934,3318087),(936,222657145061452),(937,554003234286133321),(938,217709342736460),(939,37782510959200007860224032),(940,3318097),(941,3318109),(942,238718269719232517),(944,3318111),(946,2213848004917117108228),(947,50583239622709),(949,2213848004917117394950),(950,4685981960860726591535),(951,3837138962656239099909),(953,88255421988844984502124548),(955,4686031508153813434415),(957,1148518522240204950),(959,3285357),(963,232759931426677612220204130308),(965,4169459613798350053421),(966,508960088569397265),(967,824242854582960260),(975,1080973871396167761),(979,1148548762098712766),(980,17531453724441157293981700),(992,90170222338100),(1003,1787976884513071108),(1004,608036532934787145),(1005,4686036006805034369101),(1006,69827377479727),(1007,4686036002406316826706),(1008,1639371844329447468),(1009,7969817686545534091396),(1010,1842012383460196377),(1011,2292135137996567806704209902288928),(1012,57180443779151),(1013,7969952822022145548340),(1014,441397847553171506),(1015,16980287540),(1016,999917328065290387),(1017,6382978816356022435886),(1018,77078245453455434848886967),(1050,1121515609998917656),(1061,51682885648457),(1062,53332153090127),(1063,1080963974248079414),(1064,1107989974219931700),(1066,69827377741886),(1069,563012081533165641),(1070,110511187443849),(1071,4026982453),(1072,38388006891179600975142974),(1073,9408812373322977894601),(1074,468412847844802582),(1075,51682885574678),(1076,314455812589526081664652034054),(1077,47832447057945),(1078,69827176570942),(1080,572017630178107414),(1081,51682885394454),(1083,34088551882774),(1084,6174728277),(1085,9408839395470833500310),(1086,84122639843380),(1087,27808430148949908308459560),(1088,977347095474798616),(1089,1013430326977044532),(1090,136897654390848),(1091,3542202753600629358668),(1093,544997684701429808),(1094,977365238222078024),(1095,3394583760066339667993),(1096,4685909891718528049174),(1098,97926828689898649003040838),(1100,10773137257317372592132),(1101,1013428127148482695),(1102,572024229194113079),(1103,32989040255012),(1104,10268876852),(1106,3172948079714691497988),(1108,3691421732),(1109,257520848127757985293758201929),(1110,16980295801),(1111,2109610787862593415526467190202438),(1112,3320765255823988736044),(1113,77077913330979720786182196),(1115,12617670708),(1116,117107988676660),(1117,990910129816936500),(1118,1148522370866495638),(1119,1842034374364053553),(1120,105007722922016),(1121,139102718173331),(1122,4685909891720541642807),(1123,14832804046),(1124,15089679859869974413318),(1126,972894631259349139),(1127,139100503089204),(1128,174278633439308),(1129,140200551833772),(1130,2576145825548327948498682289651744),(1132,10805780576),(1133,4685909891720541642777),(1134,1013427024415604872),(1135,1017930077441392789),(1136,7969961822626344386713),(1138,5704810547),(1139,118207768879236),(1141,968374536339898420),(1142,100615582834820),(1143,4464440855001540378631),(1144,119861063303365),(1145,1139534410984390680),(1146,117108257235078),(1147,508942496181854240),(1148,15167946861),(1149,6493974569610265034885),(1150,9076798001594171539609),(1151,69827377725500),(1152,1135039062661013700),(1153,571992890495336480),(1154,1139529467276443853),(1155,571992890495352870),(1157,84122639843460),(1158,10268876934),(1159,972865490711019653),(1160,1017903684128817244),(1161,16175079544),(1164,40878264097695863098152565067800059912),(1165,436899746289295377),(1166,4685909891719199383577),(1167,900803498021822473),(1168,3173168776439746789401),(1169,314474551308673998739841744921),(1170,3320792278522472734724),(1171,1135039062660972740),(1172,139100905914420),(1173,6752183940748373983326),(1174,100616321007668),(1175,572010484829143110),(1176,139096341798996),(1177,34088551882790),(1178,13825794191),(1179,4685909891720541560857),(1180,10000318516),(1181,68725987008597),(1182,3320765255824928448516),(1183,3136270784692700471302),(1185,563017027993190445),(1186,69827377856604),(1187,571992890495377446),(1188,6644473924),(1189,79169199546393),(1190,68725651284021),(1191,508960090381426720),(1192,4686035980413466746912),(1193,140204578291884),(1194,562985691106377760),(1195,37783101264002721608179737),(1196,4169292959168036388872),(1197,4169401049959085973512),(1198,4169401049959085973529),(1199,100061396803607),(1200,4685909891719534927897),(1201,30240126844950),(1203,508960090515644448),(1204,97311141625888),(1205,4169292949822187552793),(1206,4686036006802416959543),(1207,83015275585544),(1208,508960090515578897),(1209,130300517498972),(1210,68723839262773),(1211,7315431461),(1212,50583239565348),(1213,53330676228104),(1214,391858252256043033),(1215,2361467000100808409132),(1216,257517825259743560169148317712),(1217,10133700633),(1218,68727664648261),(1219,4132561606655657492524),(1220,4132561614353581309996),(1221,103366375276596),(1222,103364026220596),(1223,8191291231262276173935),(1224,1013422626838839429),(1225,572019281660403785),(1226,16712081472),(1227,572019282063114310),(1228,8254881845),(1229,4169432588350818664516),(1230,495453137776599078),(1231,68726725288021),(1232,16979533911),(1233,106115557081140),(1234,12685000756),(1235,68725651431484),(1236,39881201086846613326574170358040633398),(1237,46733808017444),(1239,9076662876008936013876),(1240,968384431541919880),(1241,1623493642813708484612),(1242,105559626096665),(1244,1139548159443697837),(1245,38387564205347329557323801),(1247,69825297104947),(1248,553996086185402441),(1249,1751930493294796804),(1250,328793011515498503),(1251,16980582464),(1252,139099228020788),(1253,16980582526),(1255,572024226576769071),(1257,9408979007059282010313),(1259,4464440867097980248089),(1260,572017630178107433),(1261,14295277620),(1263,391851654649405462),(1264,391851654179528729),(1265,16711868629),(1266,108312969494662),(1267,68725651243061),(1268,17114734656),(1269,9371936899574268936264),(1270,1013430876733325513),(1271,314456416978594864540265103366),(1272,572010485164728352),(1273,136905708183705),(1274,136903627563032),(1275,936832844864536709),(1276,16711688288),(1277,1135039063399170237),(1278,572017632795410470),(1279,999917329071923353),(1280,563017031214342189),(1281,79171347292193),(1282,9372080965826292457557),(1283,1080917243191697440),(1284,508960090515800137),(1285,572019282062852134),(1286,97866468073524),(1287,100067437764742),(1288,136905708282009),(1289,972895731307806868),(1290,3837251556495415623705),(1291,136905708282057),(1293,495453139454443542),(1294,69827176570974),(1295,14905541237433698803765),(1298,972895730301067411),(1299,118209782145156),(1300,3837170492802037260324),(1302,4685972943763988234284),(1303,468426044132106278),(1304,495453138313469993),(1306,7969795168547397214260),(1308,69827377872990),(1311,1107986125593821207),(1312,1107986125592780823),(1313,972865490711134341),(1314,1825632291588037682010163356295174),(1315,4169432575156343218193),(1317,1148541614467752086),(1319,4686036006805034426433),(1320,968391031027605556),(1321,69827377897566),(1322,124807187562548),(1323,124805576818740),(1324,508963937396793361),(1325,47834259333142),(1327,495453139454468134),(1330,1148541614467260563),(1331,38387896246718663949074440),(1332,100615380787239),(1333,572023680713719856),(1334,869299194305052817),(1335,1080943079768596521),(1337,69822679752751),(1339,4685981949313774182441),(1340,58337164770965571198763100),(1342,1121500773101920308),(1343,8855337958878606925848),(1344,572019281593229374),(1345,7969952822022145908869),(1346,1080969473349263401),(1347,69827377872958),(1348,309519165997544756919897989124),(1349,1080973869852729385),(1350,1121500773102043188),(1352,68725986992210),(1353,4462657519994195737160312458649670),(1354,4169401060404647960601),(1356,103366039478324),(1357,3136320334185749331972),(1358,4169432588350818648072),(1359,46733808074805),(1360,2140020493476518051844),(1361,1787959290313760772),(1362,16174817406),(1363,69825498669118),(1364,1837530776884428881),(1365,123315119582654135588864081),(1366,257510570782376071020819980296),(1367,508942496047636512),(1368,4575283472122610548780),(1369,59929558425677),(1370,18611301549299293467516058235602255888),(1371,34088551653395),(1372,53332421550148),(1373,572010485097603104),(1374,106115690905654),(1375,140202699579596),(1376,508954592017981508),(1377,468428242014363689),(1378,7969961830873553772677),(1379,4612122903328390979609),(1380,391843407506776071),(1381,7674750854956036792453),(1382,95668518723636),(1383,508960090381459488),(1384,572019282331631696),(1385,12953329680),(1386,563003285440167968),(1387,2361457992901419450412),(1388,5111781310923520682971924109066400),(1389,4648867771589467684908),(1390,4648867771589669011500),(1391,68725651234869),(1392,9408965508355497582782),(1393,69827176046639),(1394,69825296998447),(1395,2292184663456304618860934349520912),(1396,33852284393686771224117264),(1397,33853465129440271045066768),(1398,2576143337577404545406726624821264),(1399,1459209714809741316),(1400,9076798001594171465878),(1401,508966138500735024),(1402,1139542110049198132),(1403,468412848314703913),(1404,2271852728392916064217720206721040),(1405,9408852906269715611783),(1406,68725651152941),(1407,68725651284027),(1408,57181181501447),(1409,22542136057861),(1410,16980385904),(1411,468428243826499616),(1412,105007051849766),(1413,120960776315027),(1414,819723309419069494),(1415,69825297080375),(1416,69825297129531),(1417,563001636575420442),(1418,562979093835259945),(1419,557140121105163047491668803734),(1420,990910129817288852),(1421,103908211408928),(1422,3837283095438648746009),(1423,572024229395554336),(1424,572025876515348512),(1425,40134926139417),(1426,247720521641435143),(1427,50583239319571),(1429,122604070346814),(1430,990910129817288756),(1432,972895727079120967),(1433,972895723387936791),(1434,572024229395554366),(1435,69826370846779),(1436,68725181653069),(1437,2576175538527343797788370534998086),(1438,103366374359080),(1439,1819489987478298665),(1440,7969961830873352577159),(1441,4648863265240792809516),(1442,4169292956420062674985),(1443,7969961829224622252167),(1444,9408839394920943370390),(1445,314465183056012789434441646124),(1446,609133602755144512689227243670),(1448,116004651442244),(1449,549710667369640007403244544041),(1451,1824027674583752780),(1452,1783495277937418316),(1453,1121517267924459668),(1454,563003286044188704),(1455,9076798001593969074199),(1456,9298113876332685008950),(1457,117110941712436),(1458,981902929958609095),(1459,15053106167432971141196),(1460,8892303531561723240583),(1461,1144053407936053374),(1462,2576123530838933611215395311788050),(1463,468404601037856804),(1464,4990007617582904262690735348285575),(1465,8191327264457543311495),(1466,8117490733720645304465),(1468,3837359659931050475552),(1469,549493036985049138),(1470,98531513050716736928202824),(1471,4132561611055247695909),(1472,1643855650264489988),(1473,37783064370525570580521001),(1474,35737819299887),(1475,468428241007689735),(1476,143617669132005410184198504452),(1477,57181181976655),(1479,11073388584),(1480,1148538315999994054),(1481,563017030878896181),(1484,436900845800595473),(1485,3542202751401538994252),(1486,123709488275508),(1487,1112505669616173108),(1488,2576145823432523242677601590124569),(1489,65289410570967669760229522),(1490,968384431541919796),(1491,7969961814378463568020),(1492,999917878962077875),(1493,76171182090801048517583012),(1497,8191327264458147291289),(1498,307038449625372706996845379616),(1499,7933059328379182063750),(1500,62128984285257),(1501,69826572435518),(1502,75263528333258758529654836),(1504,37783101318059662709833774),(1505,16577495204),(1506,391835709717291015),(1507,314470925711941895104361832473),(1509,6752080345311486861385),(1510,55313042283380487353983049),(1511,7896071221203576725568),(1513,117109934825524),(1514,9076770979996407218326),(1516,4169450606597618802705),(1518,4575283464424686731308),(1519,1842020078028251140),(1521,572019281593294921),(1522,120960709206217),(1523,136905708200137),(1524,11946467380),(1525,562985691710398512),(1527,572025878663061566),(1528,7969961830873688367239),(1529,563003285842878496),(1530,4612194978516762697760),(1531,563000535318634528),(1532,6376087637),(1533,972894631594934405),(1535,53330676228118),(1536,990910679573143685),(1538,7969961814378463568007),(1540,16979460160),(1541,2140029502325107499012),(1542,129756667912356),(1543,9076770979996205965462),(1544,436884902143926289),(1545,77078097798420454123044934),(1546,572025878461554743),(1547,572024230469181495),(1548,1013428677710028948),(1549,9076798002144061571207),(1550,8302007728900203028615),(1551,139104396001444),(1552,436889297707253777),(1553,4686035998007800373303),(1554,1139529467276443801),(1555,139102651064473),(1557,66498963782546636447826065),(1558,8302034751047589240992),(1559,138554573168781),(1560,69827377897534),(1561,132504910110884),(1562,68010194893611054184792209),(1563,81373725884456),(1564,7969714099905612644361),(1565,571992890830938160),(1566,4685864843627626668057),(1567,279807093712953672398535082028),(1568,9076798003793396162695),(1569,4169459613797343305769),(1573,609133602681357536394523246726),(1576,1148538315999994006),(1577,69825095983177),(1578,17114603644),(1581,1139533859148005463),(1582,212949263467218826628199448582),(1583,91816201044038),(1584,1148524020133838998),(1585,51839470476738916504685416950760845239868972393072837232205021188),(1587,959367336950964276),(1588,544996032749428777),(1589,139653010940109),(1590,136903493345433),(1591,16711876823),(1592,12012978229),(1593,16711868569),(1594,16711876791),(1595,136902688039065),(1596,1139548160517439581),(1597,51133398310982),(1598,46732801024005),(1599,436896996973273113),(1600,4021822604766240997454),(1601,9076811514592278274183),(1602,1013422626436186257),(1603,68726725025845),(1604,269899643983874461590041829422),(1605,38386715538020300621275180),(1606,88859885105833825941127174),(1607,37783433377475084505653318),(1608,4169401061505099178009),(1609,117110270623796),(1610,83569393803297),(1611,563003285440069692),(1612,110016271317448633482649637),(1613,2576175541549953472209375438929973),(1614,495453138514796551),(1616,6174711827),(1617,8302034750497363517593),(1619,563000534983090213),(1620,16108085391),(1621,563000534513369133),(1622,88859885087828774354337832),(1623,15838257189),(1624,40135865606151),(1625,9408852905718818726041),(1626,553978492522766369),(1627,53329065615377),(1628,69827377619015),(1629,118211795820692),(1630,76473781971626089083576337),(1631,69827377741871),(1632,631423777755100336306609701014),(1633,572025879736885335),(1634,572025879535558743),(1635,2662693),(1638,38386973868998526354579500),(1640,423386197419933721),(1641,900782054391398432),(1642,9408947465916823994534),(1643,7969957320676856627334),(1644,508960089911697440),(1645,69826370822199),(1646,968380035038740532),(1647,4990022472863264961743147158880390),(1648,7933059328923166031904),(1649,2535603291679103700820683603165228),(1650,563012080190726176),(1651,100063947268149),(1652,1837521980522930254),(1653,468396903651024903),(1656,40134926082070),(1657,391853303446970393),(1658,47833654960147),(1659,33539064520742),(1660,57178296033327),(1661,495453140192780361),(1662,47832447000584),(1663,1319596477093814276),(1664,6644531285),(1665,123709353918617),(1666,3320805788221507256324),(1667,819724955532304406),(1668,4649011904371877331020),(1669,1148538315932745878),(1670,47832447107091),(1672,562985691710447648),(1673,508942496047505425),(1674,1747425245675167748),(1676,8301994206003068993669),(1678,140202833051760),(1679,37478951158557066876256294),(1680,309519165997522238921828179974),(1681,508963937866604583),(1682,307043285955930541509908742220),(1683,563017029805154349),(1686,4685981958661032509487),(1687,46733271146501),(1689,4027015221),(1690,123709689569425),(1692,53332622811168),(1693,21442154643463),(1694,9076694401208206639236),(1695,21762140573662811898560516),(1696,1842020079102066713),(1697,4575211414528975290444),(1698,563017031214661709),(1699,1144037465621504206),(1700,103366643712052),(1702,4169459613798484222000),(1703,436889300391763993),(1704,572017632325853246),(1705,14905261978522136944672),(1706,3837359664329499680836),(1707,60480119267366),(1708,135800693096500),(1709,495453137306722326),(1710,69822679785519),(1711,999917878961954963),(1712,468412297619251205),(1713,1013428127953748101),(1714,67103352950413652806238343),(1715,3542193746401240399948),(1716,114912388505734),(1717,4686036006805437251688),(1718,1783478785128718412),(1719,100615582687284),(1720,9408965508355497320620),(1721,27203967239142594794635270),(1723,391847256133115929),(1725,9076766458802244731033),(1727,572010484829167689),(1728,572019281391706153),(1729,34088551882793),(1730,29017540449518823783596048),(1731,16711868617),(1733,468404601037856776),(1734,2576175538527085489315496675680300),(1735,7969952794534355206277),(1737,27203708975717813850701877),(1738,4685756755037546512428),(1739,549493036447866899),(1740,720660063086248069),(1741,51682885427219),(1742,7969961814378463568008),(1743,8191322753158113050769),(1744,16711950400),(1746,4685941416916590977065),(1747,1842007985816510510),(1748,9076694401206528942132),(1749,563003285440045109),(1750,436884902143983641),(1751,4685941407570742140969),(1752,9187469457737461080260),(1753,563009333156831302),(1754,161082346160172),(1755,68726725238869),(1756,135802303840308),(1757,1004372540053184550),(1758,27203967257159742553391108),(1759,3837251556495415607321),(1760,113263121064103),(1761,4169464109700120789036),(1762,69827377856572),(1764,131954818097257),(1765,572025879736623159),(1766,38388006958735794878496812),(1767,495453139924344905),(1768,972894628239057046),(1769,14160724053),(1770,103364361871412),(1771,1787969187931750425),(1772,124257968168997),(1773,38385424153325907137044505),(1774,4169401060405856100425),(1776,68723436593188),(1777,34088820334630),(1778,69827176439887),(1779,328793012119568409),(1780,67625804152854),(1781,1148524020133937302),(1782,69826370871355),(1783,31434395815932269334568977),(1784,50583374045252),(1785,3837283095438514528281),(1786,4686036006805034360880),(1787,3837206520499544596488),(1788,15053106176229332672544),(1789,508942496182009897),(1790,68726725271643),(1791,572025878663061551),(1792,68726724976693),(1793,2535603291982183741980529763196974),(1794,563003284903239712),(1796,2576175538829759688598221079699511),(1797,563012080190865453),(1798,222854899623056136559195734025),(1800,508967238012370989),(1802,4612122903329531928601),(1803,57179302780975),(1804,3579096243397382823961),(1805,15100813376),(1806,4612235519711716900941),(1807,887266307572621385),(1808,1819524072808636460),(1809,572019282062917694),(1810,572019279445549097),(1811,1139533865389334624),(1812,120960776315013),(1813,138544975421525),(1814,67627347935270),(1815,4685981958661233893414),(1816,47832447131667),(1817,4612194960923569856553),(1820,57180443566087),(1821,57181181829167),(1822,7969952790685863182469),(1824,4169432579004164341805),(1825,972894630453649558),(1827,47831507476487),(1828,508963938873499696),(1829,9076667379610442629270),(1830,4612194982365254754352),(1831,441403896880578610),(1832,7969898751338826875013),(1833,572025877991931983),(1834,37782363340203724858834988),(1835,4648867771589668995111),(1836,68725584339004),(1837,38083524775852071021019158),(1838,15101305038),(1839,17114603584),(1840,3557064723),(1841,563009333223759925),(1843,314474250848327227831791239244),(1844,1639378441399410732),(1845,3837359658831538847752),(1846,468412847844827158),(1847,562985691106353184),(1848,309518863138878033458666840108),(1849,68726725025851),(1850,16712081534),(1852,11073413173),(1853,1148518521434718260),(1854,499938595462111254),(1856,17531453764975202066907140),(1857,12064742643487639978060),(1858,69826572410967),(1859,4169459613798484017169),(1862,40878264097695863098152565068404097049),(1863,10773191302162571132932),(1864,968374536339767428),(1865,59927746158624),(1867,139104395755684),(1868,4575080794195117850661),(1869,3136315827283694764036),(1870,4575080795294830805029),(1871,35737685041193),(1872,17113776240),(1877,30240126869509),(1878,1819489987679658030),(1879,69825297096763),(1880,1139534963693428788),(1881,563000536124137532),(1883,68726725247027),(1884,16980582512),(1885,4685909891718528180249),(1886,139104394936384),(1887,153824911800108382728458775752732230066194),(1888,1144053406526062688),(1889,47834460512281),(1890,17114832960),(1891,309503447969474753250602401796),(1892,30239925542934),(1893,391843407708102681),(1894,4648863265240792793127),(1896,831929559901807477600748306448),(1897,4169450606598088564777),(1898,10805780496),(1899,544974041510125590),(1900,309519165997400627436425879556),(1901,725163660230271068),(1903,106113677393944),(1904,6510272597),(1905,869299194304921649),(1906,8302034749398523125920),(1907,37783101322570959925256240),(1908,51132995616845),(1910,309518863249585521697912897580),(1911,508942495712141344),(1912,3837305613436785328133),(1916,1076464776828543126),(1917,27203967257159742351622150),(1918,83568722632727),(1919,124807321936022),(1920,47830903496723),(1921,124258303909940),(1922,1459212464192790532),(1924,16980123760),(1925,123709756711113),(1926,120411020501140),(1927,25692699257127271980384260),(1928,66526292647977),(1929,66528037494869),(1930,1315081331319046148),(1932,3557171245),(1933,16980516984),(1934,19647000130797661356867588),(1935,35736879570961),(1936,16711950460),(1937,571992890495377449),(1938,572019282331172905),(1939,100064081485887),(1940,689133216293068936),(1941,4169401049959085973511),(1942,4169459609948582707241),(1944,508960088569380881),(1945,14905478154053499658272),(1946,563003285440143392),(1947,122608030015634),(1949,53332421566486),(1950,544965794703155208),(1951,16979746868),(1953,572019281593294870),(1954,14905541230836763238432),(1957,35737685041184),(1959,38387933104204405648506956),(1961,436884902144081945),(1962,1787969185918369801),(1964,9224371956932157210771),(1966,562985691509088288),(1967,571987392802971689),(1968,16980385856),(1969,414377900197355526),(1970,30240126869526),(1971,7674777889197714972805),(1974,51682885574707),(1977,131954817966121),(1979,2287643987311497232388),(1980,571992889958408224),(1981,4612194969170645196841),(1982,9076798001594171441305),(1983,572019281391968329),(1985,4649079440771954163756),(1987,38387896246746154290192452),(1988,572010485164662857),(1989,118209782268051),(1990,123709555384453),(1991,72845455346594921403482248),(1992,14295408774),(1993,129756533653668),(1994,38388006895683750760710169),(1995,314474552378742799696000426028),(1997,97926828689894800309157892),(1999,8117549265121832960133),(2000,8302034751048126169233),(2001,27204041026120539168776201),(2002,609134509486407218157068025990),(2003,9408911456361728368806),(2004,4612194960922965811241),(2005,30240126607365),(2006,247727118711201797),(2007,117655865196629),(2008,1139528367697559616),(2009,16980295892),(2010,9408708775686329204896),(2011,4132561602807366795308),(2012,116556353568855),(2013,309514329667076999896604573728),(2014,38388006873149258003284014),(2015,4612122914325856264217),(2017,257517523212801133245089644548),(2018,4612194978517299568672),(2019,37783101264013718066831385),(2020,14942425702990713929806),(2021,8265006115322755514385),(2023,436896997912944672),(2024,631423777828887307653108580524),(2025,123315045791160495952724012),(2027,4464472393944773500953),(2028,15053011587992103034956),(2029,57179302666287),(2030,468412848515964960),(2031,563017030140936269),(2032,2109610787862814789968349610188870),(2034,74357129228999521345134630),(2035,1751935993403334700),(2036,2576175538829759720132764454305838),(2037,100067236438153),(2038,3837283095438514397189),(2039,68010268689594547875405984),(2040,3136297815087563980804),(2041,495453140192845903),(2042,117106310848599),(2043,143617669132005410184198545412),(2044,959370085729984564),(2045,436884902009765913),(2046,16711688304),(2048,14362312789),(2049,2535578531971291479010751478612009),(2051,105015575634054),(2052,571987392802922521),(2053,572014330972094511),(2054,14646962521644095184919),(2055,69822679760943),(2056,1139542655241158743),(2057,68723436609589),(2058,37479061866044756433608726),(2059,4132561604457372418052),(2060,7933005263191407755399),(2063,8855396532612066312278),(2064,65289927318511755197464628),(2065,7969930299079092658311),(2066,37782068178787746623897644),(2067,123709286195287),(2068,9371959417022582866041),(2069,123709421158521),(2070,15101075568),(2071,104465886683271),(2072,74357239914028594380767382),(2073,2535603291679989189576067904028716),(2075,117110941868084),(2076,59927410679853),(2077,69827377405997),(2078,314474552378625695109095997484),(2080,136903762026520),(2081,136903493492919),(2082,136903762042976),(2083,4612194960922965778464),(2084,314470925711986937148620578848),(2085,1842040971433844782),(2086,37783101264014815430705177),(2087,4686022496006152257583),(2088,391859901187940405),(2089,309512213788597724866498904108),(2092,9187455935386055524416),(2093,17114800192),(2094,16711139392),(2096,1121515618521759816),(2097,9408812373322709434566),(2098,1121506265894813760),(2099,14646994047942407692292),(2100,279807093712967188693767290924),(2101,123709555384467),(2102,72542264440274665255387161),(2103,6571810230749138825169523169632326),(2105,508960090381541455),(2106,40133852315653),(2109,14295408692),(2110,118761551667353),(2111,563012082338471996),(2112,563003286044237856),(2113,8389091381),(2114,4686017992402766503973),(2115,1787959290313637892),(2116,544997682218082321),(2117,32988905971753),(2118,60480119529510),(2120,102815344263220),(2122,8117540287063193198726),(2123,1148536116775346377),(2124,13429792697192867651637),(2125,110016861820450413839032364),(2128,172884214058004657791356654391719614857274),(2129,4685968447860204036134),(2131,4685981958660092862505),(2132,139100167544884),(2133,61026586763311),(2134,36574175367821401210085417),(2135,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c3a3afc0891d21 0x190c6bd47758c3e 0x1e7614d8e8e8f23 0x3a3a3dfc6fd0d7e) (w 0x270c80a483d9b6a 0x215e65086c890a7 0x154c2b9904f1161 0x80a42cc64b0a42)) (q (w 0x652142c28504f6 0x1b1c08486fb0006 0x3ab417e83030d96 0xb3c0df82b3056a) (w 0x398a0dfc297059a 0x71c470486f8a3e 0x4f443ac90d074a 0x222604a84d9022a))) (q (q (w 0x166a2edc5db0e7d 0xb2449c5d7070a 0x17942c748978132 0x30402080bc8b1f) (w 0x25f42d289628083 0x26205ec61b0202 0x1a643ea401f803e 0x169635587d08133)) (q (w 0x1f4c3e785e3039d 0x1ab404c87cb1b92 0x228e3e185a50d4a 0x346206dc0db0275) (w 0x43406d48a78112 0x50401188ec81b7 0x62468180e71c86 0x178c3e748b589c2)))) (q (q (q (w 0x6c3d848cb950e 0x1f400648d78f76 0x229c06d88e18fc6 0x232c07b8a6881b7) (w 0x1f1c1c98a1b0b5e 0x178c2fe89a10fa6 0x73c3e148a78b62 0x16c42f189a10fa6)) (q (w 0x420c38541cf914e 0x290c602890a914f 0x232e08a817b174e 0x238e0e3811905ad) (w 0x121c5ea8c0f0a81 0xf409345418c86 0x231c60048e98072 0x2e4429a81489213))) (q (q (w 0x72a0a4d0971212 0xaac7c588bd06a2 0x22c04a807f001a 0x3248ac115027a) (w 0x150248bc08d0102 0x10bc0064541822a 0x2b82217c6350916 0x2b0c2f0861d1612)) (q (w 0x191a245c1b71462 0x22471e49418c72 0x25f61c38a5092cb 0x3a409686350145) (w 0x28e6ea82c5057a 0x44608881c718c1 0x24020f6c34b03d9 0xdfc32383cf0c4a))))) (q (q (q (q (w 0x26b66a384a4879f 0xa120d5c5fb0355 0x7c63c881f10552 0x388a232c37b08c9) (w 0x2d4a2fdcbbb1662 0x3a450649b79b76 0x1f8e6c787e2937b 0xb12213c4271b81)) (q (w 0x324e6c0e9033a 0x2f924e8cd3d17e2 0x18c428949d58a8a 0x27760238bd48a27) (w 0x2772011c0231589 0x9140e549dd8086 0xaac08b8f8b05b6 0x4fc03e88f4822f))) (q (q (w 0x1f448641cb8276 0x7ba506c13b027e 0x80a507c1f3141e 0x234c15482d70386) (w 0xfbc6844a198ef6 0xdbc3a18a8687df 0x2e3c4964a218726 0x28ae13b82029447)) (q (w 0x22a2519c2ab1bd5 0xc042764a378032 0x28ca276c8a910be 0x190466a4a33821a) (w 0x2cfc0ba8de29477 0xfdc4c34a3d84be 0xb6417981ea9493 0x1f7619c87dc949b)))) (q (q (q (w 0x36c252eccf51ea9 0xd3a289c37f0a26 0xd3e18d89a30386 0xf1e62883c71a15) (w 0xeac5a484f9097d 0x298e1a588e294c3 0x7ca4d9c3711365 0x71402282030332)) (q (w 0x133c473887a94d3 0x29c673c81e890f7 0x3451284271abd 0x1f404481350ebe) (w 0x109e0158822826b 0x117a3afc1b71339 0x186c580445f9b52 0x29d63528808933b))) (q (q (w 0x49c24b899d1ec5 0x2e3c2cd499d80de 0x159457d8c4a94f7 0x226c0064a8f8c7e) (w 0x23c42eb8a7a952f 0x29a653481ea8baf 0x36a562cc831f49 0x1e1a06dc4e10312)) (q (w 0x212c30f84830dce 0xd3e1a78b3c8f0f 0x2da584c02b0f9d 0x222c12880bf07fa) (w 0x89a1fec5e11952 0x2ca60cd809d0506 0x6b4263838b0b59 0x163477f87910d06)))))) (q (q (q (q (q (w 0x45431f86330c62 0x17740cd85948c67 0x2cbe044800c8f23 0x8840f94b3180fa) (w 0x1e4450c421b8436 0x1ae46e48633022a 0x1ae47d987c30c8a 0x6644c542218c8a)) (q (w 0x43406c89ae8333 0xa8c51a88e08c67 0x39ec07485f48f23 0x3a63208633135e) (w 0x1e922fac6c91e65 0x722470cc95024a 0x17343e7896717f2 0x207465e80748393))) (q (q (w 0xd43df86d30392 0x23843d2812b18fa 0x1f2464a86550cba 0x1ae43e687c51b92) (w 0x350a0e4c2210c8a 0x4644754221820e 0xc9c0cc4119838e 0x70c4948b3c8333)) (q (w 0xa8c0cc88d305b2 0x1ae43e186410392 0x36ac3e941c98c8a 0x1efe3e287c90da7) (w 0x1ff2470cbcf1011 0xf82475c7fb002e 0x24e451148bf917e 0xbf442f498b8232)))) (q (q (q (w 0x17942c7878b17ba 0x259c2c084fd0fce 0xa5c5c285cd088e 0x37243e387cf0fcf) (w 0x2e141ad81be946b 0x28d45a7c85f052e 0x6fa51ac65d095a 0x28d25aac297170a)) (q (w 0x390251ac7c90242 0x28d43e24b778412 0x1efe3e687bf0392 0x20cc40c8b4f0fcd) (w 0x238409080171b56 0x32241b347e79b92 0x9bc1d78bd91236 0x2e14223898102e2))) (q (q (w 0x205c4148825049e 0x238414b81210fce 0x7243df87cd1b92 0x1f9e5c781e88f7f) (w 0x2f7439f83311635 0x10643c586050b8a 0x160427e85150aba 0x19142e689671dde)) (q (w 0x1cfa3c5c447002e 0x13d42e285150652 0x1914197835d0c16 0x28d622386550c7e) (w 0x3cfc2ec89cd0019 0x5a43c988a10652 0x37243388cbd0f16 0x17663e787d30caa))))) (q (q (q (q (w 0x17644e6c65d0d71 0x372400b87cb0c8a 0x7243df87c90f8e 0x17d22ecc7cd0f8a) (w 0x214c37d45f5956e 0x1e2c3e947bf9e2a 0x1346e481c90ce2 0x1e92429c7cf0bb2)) (q (w 0x2fdc2594b1b9f8e 0x1f945ae8fbf0b9a 0x147c58d87b702de 0x1f1c0e485d910a6) (w 0x38441fb8bdc8967 0xcd434285e10c0a 0x1f962a4832f0662 0xe2c2c781070ab9))) (q (q (w 0x3dc33784bf0b8a 0x1f947a9812505f6 0x111c33884ad0c7e 0x259c27e85490a2a) (w 0x882429c65502de 0x214c4128393049e 0x5bc4b384fd105a 0x1ec44148a95139a)) (q (w 0x7246e484b3102e 0x1f1432285d909f2 0x1d5c2be41c98f9a 0x1f4c110c3050a3e) (w 0x4b43c844b38d12 0x288c0748633025e 0x1a240e440e98c82 0x29ea0e4c6d3025f)))) (q (q (q (w 0x267c24d85c506d6 0x4bc0e487d30a3e 0x7267a58ff6825f 0x17660b780070f55) (w 0x2c1c1b5858d0a21 0x70c4d2475796f2 0x2e3c1518b3d149a 0x1142429c6410f23)) (q (w 0xb3475b824b0776 0xcd41b282590456 0x16042078fd30e2a 0x2bfc2be8f3517ee) (w 0x13fc727424b8a3e 0x29a459781f284b3 0x2284566909104f6 0x1f221ddcb8f0f82))) (q (q (w 0x126a097c7c5025e 0x25e4228c99f12ee 0x1f324bbc51f09ff 0x273662a812f825e) (w 0x426a53dc19f0f95 0x1c0c39087831772 0x83c30e81950df6 0x197c15982b90a46)) (q (w 0x3964697894d190e 0xab232fc9cd060a 0x186430e8a011772 0x34bc72c82b30572) (w 0x198468042ad90b6 0x16aa381cbb90b1e 0x8ac7ed83b31292 0x39546e190690c0a))))))) (q (q (q (q (q (q (w 0x1c0c43f851b0cc2 0x216c84182ad0612 0x197c407868b1026 0x2082156cdc9025e) (w 0xe6c2d4465f8d16 0x2a2430e893f1b86 0xacc15c8523041e 0xedc4a68a9f190e)) (q (w 0xc1472c881d1a5e 0xab4403865f1b92 0x2cbc0a042ad825e 0x1354450817d1aca) (w 0x4bc156856514ca 0x29403c80b68737 0x2de4d2893902b6 0x2fc04f80a707d1))) (q (q (w 0x80a053cd350082 0x10405f809d014a 0x29c1f38ac50b12 0x337a052c63f00f2) (w 0x196424683ab1eb2 0xf9631f83e707ca 0x3406780d30b05 0xfa41d58991190a)) (q (w 0x24e408c87c2819f 0x34c51187c281a7 0x196c0a5813281a7 0x60405b80a5014e) (w 0x2e2053c93900f2 0x53c65485f90846 0x80c4a9813315c2 0x29c1418279134a)))) (q (q (q (w 0x24e42b2818100f2 0xdc400240a78f26 0x51409186e9078a 0xa741788603059e) (w 0x2adc72c864f1ce6 0x1c3c1c780ee800b 0x22fc05bc43719f2 0xd8c1b08ab7000a)) (q (w 0x32c4053832f1c16 0x344c42d80d31cb2 0x9e410140a79b92 0x4244052828301df) (w 0x1e4a052c793171e 0x10dc30441338302 0x216c72c8dc308b2 0x181c2d382d0828b))) (q (q (w 0x15842e486191826 0xcd4198832f028a 0x53e68987928297 0x3e430b858f1df5) (w 0x52c2b085c901fa 0xcd41988e59028a 0x39741f280ce828b 0x15940a288bf0816)) (q (w 0x216c1638e590c7e 0x344c099814f0662 0x4cc05380a51b92 0x2963d280d31a26) (w 0x39cc00286011939 0x1405b8458800b 0x2adc1b18e0b10b6 0x34c052836104b6))))) (q (q (q (q (w 0x163e78dc90f4a 0x186c1d986610929 0x38ec7ee86090c0e 0xd6c1ac8b430bce) (w 0x1f0a052c2ff060e 0x1c3a053c2fb167a 0x2de19a835b1bae 0x3bbc3878f550255)) (q (w 0x3d8c6db9068819f 0xd7c65887031a42 0xbfc05b8ab7019e 0x1f3c6e480a7060e) (w 0x4bc1cd87a5000a 0x4bc53d89cd055a 0x1a543e487c70f8a 0x8d43834005825e))) (q (q (w 0x2de0d681ea814f 0x33e3e9868d0009 0x4540068b311b31 0x5ec5318a3301a7) (w 0x9dc2c2412f8f86 0x5161b482510502 0x5141978703047d 0x147c223885f05f6)) (q (w 0x5ec3e687cf0c7e 0x1f1c0978dc9004e 0x1f4a097c005019e 0x18fc1a741458d1a) (w 0x147c0af849c829f 0x1f343e387cf04f3 0x33e067812f0f4a 0x33a097c6890fa5)))) (q (q (q (w 0x1efa067c0050d2e 0xa0e454885f052e 0x1f240028699019d 0x33e2f08ae0800b) (w 0xab651b8fab1539 0x14642908661187d 0xbc60bd890e859f 0x5c77085b71035)) (q (w 0x40ac3e480050f96 0x26147d14005800a 0x111c1278ac10786 0x21d448a434f8726) (w 0xe6e3e1800509b2 0x15ac1f483fb0e7d 0x554628841b097e 0x4b406b80e302a6))) (q (q (w 0x1f942bf412d89b2 0x21dc76a8fcb089a 0x1954096813d01ee 0x5a426c863f0c8a) (w 0x1f3c3e989b102f2 0x1f144d881690442 0x1404a839b025b 0x32ac73841538f9a)) (q (w 0x204c28f8155852e 0x17f41d886890da6 0xece34488128443 0x54c1cd82210009) (w 0x88431141538f9a 0x1f34002839b02a6 0x1824206893c82a7 0x8865a183591fba)))))) (q (q (q (q (q (w 0x8843c686d71e65 0xacc24c85171b86 0x1b8414d84811942 0x3d2c66c8c7d006a) (w 0x1f3c1db81250256 0x3a1a110c04d0f4a 0x19c4110435984de 0x143e284ad0762)) (q (w 0x12ca110c7cd02a6 0x33fc747439b809a 0x120465084990a3a 0x31f401a86e10536) (w 0xece4bb83b287f7 0x54c11087cd0736 0x188c6d5812e8443 0xe6c1d980728737))) (q (q (w 0x3a3a110c2210f9a 0x4944e186fb052e 0x1f143d2816f1f5a 0xece80681248737) (w 0x54c110839b0f99 0xdd4663819482a7 0xae454f8523041e 0xc144a68c871a5e)) (q (w 0x54c34583b10fa6 0x54e3e487c5000a 0x8868418987190d 0x229c38c8273088a) (w 0x3fec1cdc363045a 0x1036182816f1cde 0x20ec4198dab05e9 0x4ba211cfaf0b62)))) (q (q (q (w 0xfd449e4445860a 0x11cc0f3886f109a 0x34bc3e582f508fa 0x108c3e684450762) (w 0x54c53d8153000a 0x177459441538f8a 0x54e0a987c883cf 0x420c15985291685)) (q (w 0x7bc11e89288847 0x2545c781f30146 0x111631f8ba509b2 0x9141248abf15c1) (w 0x7a420481e70406 0x7a60498655171e 0xb6454c81c31251 0x6643bd88d3144e))) (q (q (w 0x1f0c0ccc63f0546 0x1e52122c7d302a6 0x2d842c0844d02f2 0x9260b4865d0ffe) (w 0x92408c887d1229 0x223a124c4d9174a 0x2b5422ccb5d081e 0x1ffc5b0847382de)) (q (w 0x9244c5865d0f56 0x9160a98005048a 0x4bc42181991001 0x320ccc24502a6) (w 0x44c0878a0f033a 0x914450813c848b 0x12ce04a84d90493 0x1eac0f0816f08b1))))) (q (q (q (q (w 0x19743ff8b610966 0x54c00281990f22 0x1f4a0ccc7c50c7e 0x7860a98005088a) (w 0xca40f380ef03d1 0xfa42b5814c81df 0x3dc0098d0b0932 0x4ac092869f074a)) (q (w 0x102407790911272 0x1e4c02687a5171e 0x195465e863f0762 0x6640a981e1000a) (w 0x2e92077c7cd0fa6 0x22c20a6c51f1db6 0x33942c0840f17f2 0x2bfc7778cd90afa))) (q (q (w 0x1f340a6804d0a3e 0x6640a9800501de 0x5a417d896881df 0x13645d280a303e6) (w 0x2fe44c440a3812a 0x16045fb899f081e 0x4fc0b48f350afa 0xb1c04a84d9048a)) (q (w 0x3efa0a6c7a50a3e 0x11cc0a641e188b2 0x3bc3e68ea10a3e 0x3be0cc8153000a) (w 0x1f120a6c4b30f59 0x32ca077cfaf01de 0x23645d2419988be 0x14c47f741e78ae2)))) (q (q (q (w 0x24c39d818107ae 0x1e920f4c4d108de 0x18fc0cc41e783ce 0x17e43d341998aca) (w 0x70c2b28f0308ae 0x916151863f05b2 0x54c07781e70009 0x91417981f283cf)) (q (w 0x340ce808d167a 0x159440181191abe 0x41a2046c5fd09a2 0x182a122c51b0cc2) (w 0x11166db8af320a6 0x115e2cd836b0935 0x171430385e70889 0xbfc137824508ae))) (q (q (w 0x7a48368795060e 0x15945c785fd1316 0x171422b408d811a 0xbfc122844508b3) (w 0x1e4c689826f04ca 0x2e3c0f4894b1dde 0x15940f3808d0fa6 0x54c077868b000a)) (q (w 0x1a543e7408d8f8a 0x177a046c0ef011a 0x16541bd83cb0436 0x3eba077cb8f0a22) (w 0x28c002408d811a 0x2345c780730c7e 0x16c4046407382a6 0x23403982108147)))))))) (q (q (q (q (q (q (q (w 0x1364074824880e7 0x13412541e7812a 0x1ed43c881e98f56 0x28c31f808d03ce) (w 0x1403986890fa6 0x3a40a6407382a6 0x54c00280730f5a 0x13412587cc80e7)) (q (w 0x1e443e987c30242 0x28c311863f0d12 0x1ce0398153011a 0x28e28f89a71521) (w 0x188a039c0730f89 0x1ce039808d0d2a 0x2b340f781c5141d 0x3b0c41940e9812a))) (q (q (w 0x213c07482110b62 0x54c0028853171e 0x1ed2074c073011a 0x5362fe83bb03d2) (w 0x79e3ff893b0ff9 0x20c20f4c16f0495 0x5340f381e91d86 0x1a243e988530bfa)) (q (w 0x3a4039808d02a6 0x1f240398a7b0f8a 0x2362c688f880e7 0x5ec17888e71419) (w 0x13fa074c4d9012a 0x536346880316c2 0x19644a980a907d1 0x147c22888a88153)))) (q (q (q (w 0x1cc0a6868d0fa6 0x3c4c418414d8f9a 0x1cc34c814c82a7 0x66c51d8228829b) (w 0x16a42cd81ad007e 0x198c6e185c50b56 0x185c30d847f130a 0x2a44180830906d6)) (q (w 0x147c16380a30936 0x7a61468a6c83cf 0x1f343e781e70289 0x1f3c2d88073029a) (w 0x418a0a6c0730d32 0x18d41bd841b10c6 0xaf42888f0301de 0x2e3c18e8a55116e))) (q (q (w 0xa3404981f281df 0x1434680ee8127 0x512077c073029a 0x1e6c0b6844d15aa) (w 0x16c401380170f66 0x54c0a68b8f0126 0x1403987cf01de 0x163e480ef14f6)) (q (w 0x22a484183091815 0x1a5c002409390be 0x36ac800400580e6 0x3be7d987d280e7) (w 0x39bc12d90830e29 0xc140b78ffb1bf2 0x38146b68966829b 0xd4477c8d7082a7))))) (q (q (q (q (w 0x11e408e41e783fa 0x47616b88bd15c2 0x3d8a114c1b911dd 0x11a42f28da719d2) (w 0x9ac79684470452 0x1954342832f1bf6 0x9161358f2d0bc2 0x14742f28e9f1561)) (q (w 0x15242bd82498a2e 0x111c796860b048a 0x16e431f865d04d6 0x143e687cf0f8e) (w 0xbec0b28030848b 0x151c3fa837d0142 0x106c42e890d06ce 0x2dcc5378b650742))) (q (q (w 0x146cf8d5f097e 0x45426c8c510caa 0x28608a8d9f00a6 0x145c21c8ab120d1) (w 0x15f42bf830305fa 0x16fc135865d155e 0x5942048a0282cb 0x15242b583e907d6)) (q (w 0x1f0c08a8c510142 0x28612284d9000a 0x12047248bf91b79 0x336402c86e102ca) (w 0x134581812b024a 0x16fc13582230f4a 0x4760f3811c82cb 0xec400280a102c9)))) (q (q (q (w 0x2863e687cf048a 0x3cb4305824909e9 0x1f2a0b2c26b088e 0x1f3436982230142) (w 0x360c19781648143 0x16fc32a865d0f8e 0x2a8c3d241658c7e 0x64402b870f025a)) (q (w 0x19d479e8331031e 0xa5c5c28d831eca 0x16fc13580a106ae 0x140508165000a) (w 0x4b63e687cf1f66 0x25d441f41658da6 0x286050812d02ca 0x4b615a8caf0935))) (q (q (w 0x1f120b2c3971e55 0x91634680a18142 0xf1c68583c9017d 0x21c47d424998a2) (w 0x9f46548249144e 0x18fc32c87f50d0a 0x3e9a124c17f0696 0xd2c05c8ca9126a)) (q (w 0x1fc41e48d5e8497 0x1ee043807b001a 0xfa404f84670495 0x392a043c17f0492) (w 0x2d3405c8635013a 0x5fc1a5863f085a 0x92622d83e707c6 0xa1c65480a91ae1)))))) (q (q (q (q (q (w 0x289c04d8acb0172 0x21c1f1845b0492 0x1f1a03dc17f00f6 0x21e2a487d3093a) (w 0x4546f5862f0239 0x2a63388abd0f86 0x1f4c3e382790f49 0x28412280870152)) (q (w 0x136446587c28153 0x186c23f8ebe8173 0x25e465085c90b8e 0x200c4cf90831522) (w 0x1e4a08ec5bf16c2 0x2e43d28cb700f6 0x10e4544407b800a 0x126c2bd819108fe))) (q (q (w 0x147c4cf89791522 0x47403d85490fa6 0x1412280a90762 0x1408f87cb0142) (w 0x18b41c5848a80f7 0x28631f84c1097e 0x22a454881911f85 0x2a62df811f036e)) (q (w 0x3f424d85c70d75 0x2a44cf81510dce 0x1f4c28f8f651942 0x914002807b052e) (w 0x315403dc7cd0f9e 0x3ea42118e328153 0x2a43e28671060a 0x1ea054c0050b72)))) (q (q (q (w 0x1f12054c0a90d32 0x4763e980b992ea 0x1ec054868b0d32 0x3d9407b80a080f7) (w 0x1ee03d87ce8153 0x54630385c50e7d 0xf0a0bcc17916e9 0x5fe21b805d0722)) (q (w 0x14e2122cb7715b9 0x1c3a124c3010c9e 0x92e65086c315be 0x1f2a132c04d12cd) (w 0x230445e426f823e 0x9e61518007022a 0x28d41078d1f1bf5 0x111c3c584691da6))) (q (q (w 0x19c43e38675036e 0x9e43e180270b7e 0x1ec3e9800504d6 0xb4414f86d0850f) (w 0x28424580f70072 0x10241f44039836e 0x4401c856b0ad2 0x16fc3c986751e7a)) (q (w 0x13641d8826b0caa 0x9e43e18121050e 0x142df8cbd04d6 0x1f3403d87d30caa) (w 0x356c19780ce8073 0x1f12067c1b705a6 0xe603d80270072 0x3bbc3d280830f85))))) (q (q (q (q (w 0x17843038213061e 0xd9419782e515c2 0x16fc135804d155e 0x195403d80050072) (w 0x15f428a85da84f3 0x2abc17d83570c8a 0xd46579844e850f 0x2afc02682870f99)) (q (w 0x1401c82790a92 0x174c5c08ab88073 0x181c21c82131562 0x1f4a13cc88b1a9a) (w 0xe63e98ec50072 0x48c168829f1d35 0x3cf44b5806300b2 0x2fe42ae4287836e))) (q (q (w 0x3cd42be8581081e 0xdee28f84ad0ce2 0xdf60db8fe51521 0x18fc00385bf0f86) (w 0x3b64222439186f6 0x3cf42f380110743 0x382c135875f0cea 0xe4401c43c78b7e)) (q (w 0xb21c8c00500f6 0x119c04888a12032 0x21c0268053013e 0x5a41c8856b157e) (w 0xe432e807b06f6 0x21e01387c4805b 0x7b2048c5bf06f9 0xdee3e182a317d2)))) (q (q (q (w 0x24401687c500f6 0x24601c863f000a 0x267c54885ff2119 0x16fc2bd837b036e) (w 0x2442a487c50a3e 0xe4002807b005a 0xe600387c2805b 0x24628f85f3133d)) (q (w 0x3bbc18382ff0741 0xdee13585bf155e 0xe466fd82ff078d 0x1f321bdc37b0ce9) (w 0x9ac143402d805a 0x11143308856850f 0xd9418382ff02ea 0x2c941358eef155e))) (q (q (w 0xb0a1d0c5bf1606 0x2d9415283d113ca 0x57429885870a12 0x6643e1415d82ce) (w 0x66603d802d09aa 0x33c1c5862d0a65 0x28407b85651dae 0xd6c0a540cf8aca)) (q (w 0x16fc135839106f6 0x28407b87c70f8a 0x16fc0cc80270c7e 0x3c34587d3000a) (w 0x1ec4508d65001a 0xb4532856509aa 0x30bc7c98532801f 0x6a443280310716))))))) (q (q (q (q (q (q (w 0x3dc2df81b70706 0x340078ba30116 0x159400288a11aca 0x1354345819914ca) (w 0xb40be807b005a 0x15946288b16801f 0x28652a88de8063 0x1f1c1b280a5155d)) (q (w 0x19c413587c3000e 0x16fc34587d300f6 0xb472f8005005a 0x57404d8792814b) (w 0x4a417d805700d2 0x357c5138939155e 0x1f143e18b73000e 0x30b4018869901ee))) (q (q (w 0x1ec3d280a509a2 0x3c0168565000a 0x29600787a48063 0x4a6410806f1e79) (w 0xe840db8fe5050d 0x159431f826b0252 0x1a2c00285bf0062 0x1a643e280a5005a)) (q (w 0x13440674129805a 0x16fc0188129019f 0x2632018c005005a 0x247c09541299272) (w 0xc43d281690302 0x3e002802d001e 0x52e40180831025 0xc1c0998def1685)))) (q (q (q (w 0x19c4557836505fe 0x52c70d85bf02d2 0x1ec0c0868b150a 0x1401680a50062) (w 0xb4067800e80f7 0x60c03d80050b7e 0x3e3e7802d0062 0x9ba016c31d0251)) (q (w 0x20ca018c005001e 0x1400780311e22 0x1484567400f8f92 0x9f41898fb48063) (w 0x37ac31782a903ce 0x5bc826407b830a 0x18642ba8d44814b 0xb4403181251a0a))) (q (q (w 0x3cf44f08cd11a1a 0x33e0808f3b036e 0xb4c168829d15b5 0x19a41f784b48253) (w 0x185c3268ed315e6 0x9ac18385610b92 0x52e3b781de8267 0x2ab20aec06319f9)) (q (w 0xdc364418180de 0x5d40db8d0d03be 0x9ac0ae81010266 0x4cc0ae8f770b7e) (w 0x2aba01bc1010b7e 0x4ce7d48307000e 0x576719800706c9 0x3a0c1c3750931))))) (q (q (q (q (w 0x1f346d58185825e 0x441de90168333 0x76c0ef8ab91b6e 0x2d0c20782310aba) (w 0x16045fb8f350afa 0x19c457f87c3000e 0x147c002800f0bfa 0x16e40c28199095a)) (q (w 0x16e40024199800a 0x6663e681991f5e 0x79e3fb80270f55 0x2142137c697001d) (w 0x9bc3e2427d822a 0x1f2a0ccc199050f 0x2c547db42d19e22 0xc1414b886f192e))) (q (q (w 0xdee7f38d1486eb 0x441bd8307194d 0xe4679e81b703b6 0x147c64b87e10cd1) (w 0xdd428f83908743 0x6641988335030a 0x16e4002800f0bfa 0x1bc0aa4375800a)) (q (w 0x32847558035114a 0x77c2e181548723 0x2c543d489630722 0x3aac14b82491942) (w 0x1ca418541558a3e 0x395c0ed81970dfe 0x126a185c0a305ca 0x55418543919ac2)))) (q (q (q (w 0x1602185c51f0722 0xf1e1de806d02e6 0x6d41a088570e6d 0xe44334820f03b6) (w 0x7d60fa81f70a3e 0x7d4107c213133d 0x405c24d41f58616 0x7d42e1851f133e)) (q (w 0x6400981d883eb 0x7d456b81af0936 0x55428f80a305ca 0x55410780a282ab) (w 0x3c2fe8671095a 0x6141ba8199000a 0x1a543e6800505a2 0xc1401c40a3801e))) (q (q (w 0xd941b081850073 0x55613787c50146 0x33020ccc1ad11dd 0xb4c2f0838b01ee) (w 0x18fc0db875f15ee 0x7660aa80a3000a 0x10442d083b918c5 0x3cf40db875f15ee)) (q (w 0x147c1c8857b002e 0x28c00785fd0ce2 0xfa41f58549000a 0x7643e685690ad6) (w 0x1f0a0aac155030a 0x1a2400741d991a6 0xd9401c836083eb 0x19c455e87c48073)))))) (q (q (q (q (q (w 0x55405181850072 0x1f4c31f837c8073 0x554341800503ea 0x5c3e587cd0072) (w 0xd8418381848073 0xe614380390146 0x198a051c2971629 0xe20aac6670426)) (q (w 0x142dc800f0d2a 0x3b4421a8fd28073 0xe841af8f350b02 0x1b1c38a87590ef2) (w 0x7d628f8aff0e26 0x17f4129825f0f9a 0xe40028269001e 0x2ffa01cc287030a))) (q (q (w 0x7d20c2c6c901f2 0x147c57e826904a6 0x83e843870e83eb 0x1f2400786950071) (w 0x191461386b88073 0x3df460d81a28427 0x68e26784870c7e 0x2d22109c2130071)) (q (w 0xe4083838b1306 0x3a4c3bf8e6884df 0x350c295858f0ed2 0x1524137c4fd04de) (w 0x1eac54a816f12ce 0x20043ff87f70ff2 0x19746e480390926 0x27143f285f4850f)))) (q (q (q (w 0xab42238967152a 0x197464a87cf0f4a 0x2ffa168c63f0caa 0x5bc14b8b850392) (w 0x1f346e482d08393 0xbf47d681c885a3 0x1ebc0e4c85f02de 0xa1c3e282d11036)) (q (w 0x2bd43f342d18426 0x181412885c50e7e 0x372432285e11a9a 0x26e2185c515088e) (w 0xc2c57081d9064e 0x14542a4891900ae 0x111c2ec8a9512ce 0x1ffc3fb87f90f56))) (q (q (w 0x84c243863f1002 0xb4401c86551b92 0x41c2d38cf683b3 0x163c3028d43061e) (w 0xbec12d873f0b8a 0x1f941b1863706ca 0x259c2c0851509fa 0x195432e84930c8a)) (q (w 0x134185c4470072 0xc2a193c63f0f6e 0x2d22185c16f0c7e 0xd061c583b912de) (w 0xb44193830b0f9d 0x84c32286b903b2 0x1f143e687c71b92 0xb463a2889483b3))))) (q (q (q (q (w 0x1ae4185c4cb13a5 0x76601c864503b2 0xe4193c9ff0f49 0xdf6267854086eb) (w 0x9963db82650f5d 0x4f21d0c37503b1 0x133c08a89dd01ce 0xf2631f8039176e)) (q (w 0x7641d0854904ca 0x7660ec83c90f6a 0x1f1c4b3826f129d 0x37240b780390926) (w 0x1ae40ec87cf0cba 0x152466942658c8a 0x994137c7cf02de 0x7663e287cd03b2))) (q (q (w 0x1ae2132c909144d 0x76418583a18c8a 0xcc43e141d98072 0x1f1c1168e051162) (w 0x255473783630486 0x27dc501430b860a 0x3420587d30616 0x10ac6b4810f0756)) (q (w 0x133c7be84c11836 0xc2e01c84870c7e 0xc2c3d589750f75 0x502185c1d90d12) (w 0x408400681590046 0x22ec0768c1b186e 0x8e243863f099e 0x50601c830b0f4a)))) (q (q (q (w 0x68c0acc387094d 0x3443b88f5065e 0x130460d80f7021e 0x1fdc3d684cf0046) (w 0x8e01c84870c7e 0x8e01181410f99 0x17f420681c91005 0x8c0ec86890f9a)) (q (w 0x68e09781d88283 0xc2e6e0804f098d 0x13ec03c855d09e1 0x224c14283e90fce) (w 0x19c45c787572122 0xe483d87c70b6e 0xfa429a83e50616 0x224c243863f095a))) (q (q (w 0x1f9a03ccb8f0072 0x131c02783318086 0x55c2b643c9874e 0x7f445980bb017e) (w 0x734803824708c2 0x15c03587e70f26 0xa1403c83c90256 0x381483d8b8f2122)) (q (w 0x484243863f0f8e 0x7640d1816f0072 0x8e3e681410046 0x299447a8d630019) (w 0x13242438afb0f56 0xe4182885f00f3 0xe4193868b0fa6 0xcbc0ac8ae08177))))))))) (q (q (q (q (q (q (q (q (w 0x23d400687f710ee 0x2ec3d68bb714ca 0x10a452580f715f6 0x172c2648487151e) (w 0x85a05dc63f0072 0x29947fc87b705f6 0x284c5c78387001a 0x2bec45c84a50a2a)) (q (w 0x1eba0a0c4870992 0x50400683bf14ca 0x22e4509836b070e 0xe424384c915f6) (w 0x1a2c05d87d31b92 0x18fc0ec85cb0716 0x22417840bb8072 0xb3a0a0c4cf10f6))) (q (q (w 0x320abc85f2106 0x5020accb3105e2 0x2ec3d28039090e 0xc4c0e18fa68177) (w 0x3c4253414187fa 0x18bc16d83ad144e 0x10a44cd8ae106d6 0x3f42078c63f0716)) (q (w 0x68e1408277068e 0xeac6e080470fcd 0x131c1858330808f 0x11dc4c741cd808e) (w 0x1f9c128828d1a9a 0x131c02780490086 0xe4243863f074e 0xc1472b40439b92)))) (q (q (q (w 0x2b843248a0110be 0x1f0c43b8963065e 0x1f4c52580f70ce2 0x18fc2e584290d16) (w 0x7642648487151e 0x3e32024c7cf0072 0x292c0248a270992 0x7645ce81d90072)) (q (w 0x91415940498072 0x258c1188297088e 0x514024404f9b92 0x3c640ab894e83fb) (w 0x41bc1e1860b0246 0x270c263873d0716 0x121c249863f01ee 0x55e15684470072))) (q (q (w 0x19c40ab804f10ed 0x1246e480bb06ae 0x1f3c0fe87c30f9a 0x13e02486990f8e) (w 0x1e4c56c80850281 0x1f342238c2115a6 0xd4c0d18a6101ee 0x2ec090863f0c8a)) (q (w 0x13c3468a630696 0x26c21241418092 0x30843c9828d010a 0x1fc4263800d01ee) (w 0xe4243863f01e2 0x298c1a58dc90176 0x1f340a0804f0092 0x12434c87c70f9e))))) (q (q (q (q (w 0x2160708c36809f 0x68c02381cd19bd 0x11e01c84870c7e 0x10a418d834715c1) (w 0x67426382c50512 0x10c006811b01ea 0x121c31f8085008e 0x13c34c80bb0242)) (q (w 0x1a643e680390092 0x13c0a787cf0092 0xfa2021c7c70092 0x3a40a4811b119a) (w 0x2bc401c90970996 0x121c31f84cb1836 0x10c01c80cd03b2 0x425c31f8af104ca))) (q (q (w 0x10e01c80430996 0x1602023c1a103e5 0x387c2ae4049976a 0x8e01187c4809f) (w 0x52420d88cd16c9 0x2ee84b84cb1212 0xe4021802b0045 0x8c34b80428047)) (q (w 0x3a601580388047 0xd9a078c12f0085 0x13473783050736 0xe44ff80430bfa) (w 0x3802078c02301e2 0x27a207ac1f71312 0x3c63e6804301e2 0x46e26580bb0979)))) (q (q (q (w 0x26bc160819d144d 0x1a5c08c82a31172 0x18fc01c802301e2 0x8e02186950086) (w 0x43c0068a8305e1 0x121c2678c1b0982 0x10e01c82130c7e 0x18fc7b28b5f0915)) (q (w 0x121c32a828701e3 0x10c01185b90072 0x195407841418742 0x2572078c83f0ffe) (w 0x210c4108f6516be 0x50434687bb1006 0xe4243863f01e2 0x3c601185b90086))) (q (q (w 0xe2c26380f7024d 0x53e4ae806f0293 0x121c40087f90f56 0x42b4122876a833b) (w 0x1ebc6c18165088e 0x6862dc80a30f6e 0x16e47b281570f8d 0x426456f41578046)) (q (w 0x2a8c67c8b890efa 0x3d9403781df01f2 0x1b9c0ab881d036e 0x67414b80a30342) (w 0x16e431f80390ce2 0x5043e683570046 0x18fc08d804301e2 0x2572021c039090e)))))) (q (q (q (q (q (w 0x121c0a740f18292 0x10c1ba863f0f8e 0x46c3e780230072 0x1f3401c84870c7e) (w 0x23f208dc12f0087 0x50601c84870c7e 0x1eac4ba86970f59 0x50608d80430282)) (q (w 0x90c21a892513ad 0x2c0c74683411c0a 0x124c31f830502de 0x8c2e18039090e) (w 0x25d440341498f8a 0x50434b81490ff2 0x10c01580430236 0x5243d241418072))) (q (q (w 0xe40a089ff0236 0xac02186970f8e 0x10e3e680390086 0x2c8a08dcd4f0045) (w 0x306c0c54141800e 0x266c3e741498996 0x3df4528838b06d6 0x10c3d2863f0072)) (q (w 0x53e3e380231516 0x3c208dc11b0f89 0x1bc01c84870c7e 0x1f1c0a787cf0046) (w 0x2fec2198f6681e3 0x43c00683bf0f2a 0x306c1c5836b1236 0x3df452887eb0982)))) (q (q (q (w 0x121c3d581e7099e 0xe2c07b8ed6829f 0x18fc2678f7d0982 0x1e940118039090e) (w 0x10c01c863f029e 0x46a0a7c0230b86 0x1f1c078814f0d2e 0x121c31f814881e3)) (q (w 0x46c19380f08237 0x7b20a4c0390086 0x504011414f97a6 0xa8c0a4814f0f8a) (w 0x10c01c811b01e2 0x10c01c811b0f8e 0xe403c80438f9a 0xe402184c90152))) (q (q (w 0x8c67880230b86 0xe40218a4b01ee 0x1e601c8043173a 0x1fe2054c5b90045) (w 0x33401180791cda 0x172c1c58a4b01ee 0x2a401c80430c7e 0x3dc0118cf106ea)) (q (w 0x1f1c02180391496 0x8e01c8043019a 0x10e01c84cf0f49 0x121c3e989050071) (w 0x15ac2b483e90072 0x281a021c0430046 0x1f1409087cd009a 0x4bc01185650a92))))) (q (q (q (q (w 0x2c62021c1450086 0x339c3e2407991e2 0xc2416740a98086 0x111c2bd885f2106) (w 0x10c1d88dc90f9e 0x1f3401185490f86 0x2a434b80230aca 0x8c2b281d88153)) (q (w 0x231c7c8807881e3 0xd2c1be87a480f3 0x2a41d8803901e2 0xec413787c481e3) (w 0x1e2078c02301e2 0xe4011856b0ad2 0x1f3405480f114c6 0x140203cc0230aca))) (q (q (w 0x150c24387a5099e 0x8c2b5856907d2 0x10d457c40a98072 0x39bc2bf9081045a) (w 0xc140268f5306ce 0xfa41f585650f8a 0x17f4021856b0ad2 0x15245cc812100f2)) (q (w 0x15943e680a90046 0x10e03c86970046 0x121c26780ed07fd 0x15a41f487a500f3) (w 0xe402180230ad6 0x41ec4638c2a81e3 0x5a40b680850f26 0x152407887cf12ce)))) (q (q (q (w 0x8c2b5856907d2 0xfa42eb80430072 0xe4011856b0ad2 0x8c2b287cd0086) (w 0xe4267907c8087 0x8c2b5856907d2 0x1e944da8a06810b 0x2160118549010a)) (q (w 0x111c7bd82cf1689 0x1f3c223857b2106 0x170c0118549028a 0x2cb2042c0850086) (w 0xe404288f1118e 0x216011856b0ad2 0x10444b801f1f3d 0xa4417c809f0a86))) (q (q (w 0x5a44da879308d6 0x2e64591812107d2 0x152401c80850152 0xec401185690ad6) (w 0x8c2b287cd0086 0x3382020c7c7003f 0xe401180410a92 0x42542338b708083)) (q (w 0xde42a180bb046e 0x5b43e387930996 0x15ac2b483e90c7e 0x8c01c80a90082) (w 0x8c2b287cd003e 0x1fc2011c7d5003f 0x15c59883c30716 0x147c27e8e668083))))))) (q (q (q (q (q (q (w 0x111c2c089670a3a 0xd941178da68087 0x2167a58e2106c6 0x1bfc7aa82eb1cc1) (w 0x3fc204fcc7d16b2 0x2a62bf8435077a 0x10a04fc09f1241 0x1f2401189670aa6)) (q (w 0xf82021c7c70f9e 0x2162e68abb010a 0x1f1205dc19b044d 0x2d5c04280f18642) (w 0x160428f85530b9a 0x3d2c0ca8978810b 0x4be08a81368237 0x46a0a2c337047d))) (q (q (w 0x2d647b180010dfe 0x2142b985530b9a 0x185c64d83208237 0x1f142a985fd092e) (w 0x15cc2e68abb0236 0x2160118043010a 0x2d2c7108ae506c9 0x15fc21a8f4b0ea2)) (q (w 0x217a08dc5cd1576 0x2c320a4c8a91d32 0x7a4025834514e2 0x4dc06b815b001a) (w 0x2fc04d809d11ce 0x1a8c3d0808f1f1e 0x12e2fe828f02f6 0x2fe2bf84330f8a)))) (q (q (q (w 0x53e3d686a30f75 0x10d4014811b017e 0x2142bf857d0892 0xa601180430bfa) (w 0x10e59082b10685 0x27a014c0290f91 0x2a409585cd095a 0x4ac032805b0046)) (q (w 0x1f1c01487c90b9a 0x2163ec890c8053 0x26e09b809b11cd 0x1f3c3e181151255) (w 0x242c097409f8aea 0x2d52054c08f05aa 0x71c0f840bf866e 0x1f0c04781150152))) (q (q (w 0xaac06941378f26 0x34e32188e305b6 0x12b405f8137013d 0x2a204fc17102d2) (w 0x1e4c3e181150fb2 0x3e240b88169028a 0x8c2b8804d013e 0x1fcc1a2409f8052)) (q (w 0x1f3c3e28a810bd6 0xcbc33e867f0ca6 0x5a43e1811501a6 0xa42ba851d0a2e) (w 0x2fe77186088153 0x2a6011809f0151 0x217c454820d0619 0xbbc3e940d38e5e))))) (q (q (q (q (w 0x2a042f4832f0c12 0x33a40b487c50f9e 0x147c2ba8b0f01a6 0x8c04f80a90af2) (w 0x147c07840a98052 0x2a6054809f01a7 0x15dc3e18041025d 0x26a2020c1690a92)) (q (w 0x4be3cf880f011e 0x1f141478a790095 0x10cc2248447025e 0x5a404280410af6) (w 0x2a72020c0231f12 0x2b9c64580af06da 0xcec19e8e110c12 0x153411f86770f9e))) (q (q (w 0x302057cf890aee 0x203c047828d0136 0x15ec21984470f3e 0x2140208169015e) (w 0x3c2042c0231f12 0x12a047c5fd0d02 0x5cc3e286f7143e 0x15ec2198449047e)) (q (w 0x8c7c48085011e 0x27c01480a90082 0x2fa020c7c70f4a 0x34ca025c32f0cee) (w 0x26fc15940859d5e 0x1ce4458833f16ee 0x21428e851719d2 0x2b9c2f4808f9a5a)))) (q (q (q (w 0x21fa04dc0851a5a 0xc843e7409f841a 0x15e42ba851f0136 0x1040b7816d0faa) (w 0x1d9a04dc01f0052 0x26c7c48979013e 0xa400f87d5136a 0xdc4141409b8082)) (q (w 0x147c80a8123078a 0x217c14b816f0af2 0x26cc24d409f9152 0x32c4106809f1942) (w 0xa404d885f1152 0x7ca014c7c70082 0xa43e440418336 0x26e2f18cda8053))) (q (q (w 0x27e33c8cb50cfd 0x3fc2014c5910051 0xf141f5838f00ce 0x2a61b58389077e) (w 0x2a2057c447214d 0xbe2ca8593005e 0xbb42a685170a09 0x2ac454d8653166e)) (q (w 0xf141b6837117ba 0x16345dc85ab03aa 0x14dc70885c5005e 0x5942f184691e5a) (w 0x8c3e78029088e 0x428424e402f8f8e 0x1f3c054c64b088e 0x147c12489451f12)))))) (q (q (q (q (q (w 0xbe011802f0f8e 0x38ca05fc66b0e55 0x26fa060cc431f06 0x1e92097c2950516) (w 0xd6209bc0f719e2 0x55e4b88c110cee 0x33a20adc1170019 0x5962a985750e4e)) (q (w 0x147428b8e9f1459 0x59408d8b11013e 0x3d8c1af822882cb 0xf820b8c5810ece) (w 0x153421e85770e4e 0xefc70683c28337 0x6866b98b50833b 0x5c67c4819b02e1))) (q (q (w 0x2cfc0cdc2291ec5 0xd740cd41a38ea2 0x15ec21e81a3154e 0x3e240b8811b1622) (w 0x46e011802902ca 0x16720b8c18f0619 0x37942f6838f0c2a 0x1740dc81dc8337)) (q (w 0x34bc11487648347 0x7dc0fc8eaf04ea 0x46c069802e839b 0xe5c0d084c683ab) (w 0x8bc13a41a18716 0x3d8c11481a3040e 0x6745ab84490e3a 0x15242a681a10c26)))) (q (q (q (w 0xcfa0cecca10336 0x2a9c0e683971c2e 0x1c8c398871b1ec6 0x5cc37886ef0dea) (w 0x15ec2be8449087a 0xa40cd81d5033a 0x190c011802f0bfa 0x46c3e181150242)) (q (w 0xacc0b882b48237 0xe5c14d8d7282e3 0x73458e8df302e2 0x2c8c65b85790aea) (w 0x33a4397871f029e 0x147c2fe81650336 0x353c3d2414f8a2e 0x4dc6e984c082cb))) (q (q (w 0x3a6209bc6430a92 0x3d8c01d861714ce 0x25e404284970ece 0xf4c3d2806f19e2) (w 0x53c7c48165026e 0x8c3e1811b09f2 0x17f401485710c8a 0x2ac2017c7c7005e)) (q (w 0x256c796860b082a 0x2ddc67b81d303a2 0x42b442f88a90292 0x3e240a24085888e) (w 0xdb4042411b8046 0x111c2bd849b17f2 0x251456f80a8810b 0x33da042cf89010a))))) (q (q (q (q (w 0x217c0a48f63036a 0x8c04287ce8153 0x3b1c39a40858236 0x100c1e98b3b0496) (w 0x3e24054413791fe 0x3aac09b80231ebe 0x17f40118f5f1942 0xa40ea811b010a)) (q (w 0xad2017c7c7005e 0x3e1a042c2b31d3a 0x6444c4874506ee 0x380484c8de10f02) (w 0x1464290864b03ee 0x1f5434387d08153 0x4de28f87d30237 0x2a0445f85e31a99))) (q (q (w 0x17a43024145876e 0x19bc10285c51162 0xaa40e183190406 0xcbc16d82d70c5e) (w 0x260c0a7c3390666 0x190c0b78447028a 0x2a043a88f44828b 0x369a0b8c51d0a2e)) (q (w 0x22fc33f83610bd6 0x147428b8a8119d2 0x15d45dd419d8aea 0x68e08a87a48343) (w 0x14540a781a102e1 0x111c321851d0a2e 0x145c28a81450346 0x4de3e781370a3a)))) (q (q (q (w 0x1f1c3e8864317cd 0x2c3c0ce4137826e 0x3c9c3e181710aea 0x46e3e781370236) (w 0x42a09bcd93153d 0x3c6c08d41459602 0x1f3c2d987c68237 0x2f9c08d87d10d36)) (q (w 0x278c3e487d10c76 0x278c3e4411b8fa2 0x46c3e9851f0fa2 0x53e6a787c68237) (w 0x2f943e441718236 0x5c628a851f02e2 0x1e920cec0e70f79 0x5c43e48b5b01ce))) (q (q (w 0x5c628a851f0fa2 0x20820d0c687105d 0x39c3dd8d4f17ca 0x27aa0dac82d16b6) (w 0x2d6c343819d1a9e 0x5943e3419d8342 0x5945a387c282cb 0x3e4426684871e46)) (q (w 0x6d40ce8b5b184e 0x5c408d87c90a2a 0x272c3e941658fa2 0x2be2da80ae833b) (w 0x6863e18c770f8d 0x6840ce8ba10f49 0x1f3c0ce8f23015e 0x1f440b8811b02ca)))))))) (q (q (q (q (q (q (w 0x46e34d87d2815f 0x1f340b887d1015e 0x18ec0058116815f 0x5962698c6e822f) (w 0x3a7c84d40af815e 0x2be05787d082e3 0x676406851f1025 0x13343e441a19012)) (q (w 0x1f2471587cc836b 0x74605789c6839b 0x756421851f1051 0x18220ecc3092115) (w 0x278c0e641e784ba 0x281441741cd83a2 0x7360e687d083a3 0x7b615a801906ed))) (q (q (w 0x15620f8c3711fd9 0x16940e641f7871e 0x1f42057c0af0f8a 0x9fc3e241cd98e6) (w 0xc04184870e83fb 0x1b2c593810a8427 0x4ac0928f45006a 0xdb44c4421782de)) (q (w 0x125c24d866308fe 0x27604e80ba844f 0x2ee26884c52061 0x6aa118c5e31e59) (w 0x6ae2328c330116 0x2f0211bc4d51839 0x135415d423f8602 0x6d60da87d0848b)))) (q (q (q (w 0x85a123ca950f49 0x12b412387af178e 0x6d605781b50f9e 0xa5c55b83b71711) (w 0x1f440da9044842f 0x211454a8822836b 0x271c0da87bd1082 0x6d63e884d3015e)) (q (w 0xa340f4809d0689 0x3c543e287c30f26 0x1c040ca82b705f6 0x2b442e285c916ae) (w 0x5b43e98a530fb6 0x111c2d9894f03e2 0x1f1c26687c90f4a 0x2763e880af0f9e))) (q (q (w 0x134c04e83570d69 0x134c3e681b50fa2 0x2ac204ec7d50fa2 0x21443641b58a9a) (w 0x11a424b861f0c2e 0x1f2454a84470cba 0x153411f41f1899a 0x294c56889e71bca)) (q (w 0x7c423487d30c96 0x1f1c3d284471ee6 0x6cc11781de83e3 0x41140f887ce848f) (w 0x1f44057809d0faa 0x7c60b7905a813b 0x7c43e780af129d 0x1f1c3d2809d0fa2))))) (q (q (q (q (w 0x1f4204ec7d1208a 0x2760e6809d18de 0x7360068113181d 0x2763e88d870139) (w 0x15345ab8aa90fb5 0x92606687cc83e3 0x92e3e889950139 0x9760f58feb03e5)) (q (w 0x2bc34d894d0fa5 0x276125809d0fa2 0x4da057c5571439 0x391c3b54137860a) (w 0x9960bb8d408497 0x155442a8cbf12fd 0x35b47aa897a84df 0xa066cb8b8884eb))) (q (q (w 0x4945ef80650255 0x27c46f2852107c2 0x1992141c16f0c96 0xa1e32588ff1902) (w 0x3dda144c5bb145d 0x434598428b8fae 0xa362dd8d8a821b 0x24476906b09d5)) (q (w 0x340c270817d07ce 0x2f8c403400981ce 0x16cc4dd4291901e 0xaae04e87ca8553) (w 0xade40a827f0f79 0x1eea15dc4050f55 0x9fc3d242d5844a 0x18f426f864685af)))) (q (q (q (w 0x1d0c61842eb8fa2 0x250415b42ed8bc6 0xb5e16b87c4856f 0x272c177c3a90f99) (w 0x1f4c3e8809d0f96 0x1f544af8f4285e3 0x1f2c3e686872086 0x240217cc7d1013a)) (q (w 0xdfc1ec8db10c62 0xbe43e9430b89c6 0x2f8c4e542f185e2 0x309431389f285f3) (w 0xbd417c88810f4a 0xbc43e687d10f96 0x144a178c7d3013a 0x3ac21742f99802))) (q (q (w 0x19c2f38f1c81d7 0x41414681031e5a 0xb54410410584d6 0xbc404e80ee85ab) (w 0x39c07542f18f9e 0x1f4479082f081d7 0x380c11f885e85e3 0x16cc3ed854d0aa6)) (q (w 0x294c3258d5d088e 0x1d7479d8d04847f 0x1b0414b810112c2 0xe4c17643138aa2) (w 0xbbc15542ed8b66 0x36c42a1892685df 0x1894313865d06fe 0xbc417784e30c8e)))))) (q (q (q (q (w 0x1a4c3ea42ef8fa2 0x208a177c7d105de 0xbbc3e2431b8d26 0x335c1d188c685df) (w 0x37c48b830b07aa 0x9d206fc4e306fe 0xbc45fa8bff01f6 0xbbc15587c702de)) (q (w 0x197433886b484eb 0x9d4669430b86ae 0x37c13ac2ef02de 0xbc432e87d1013a) (w 0x1daa193c7cf0f9a 0x111c234864b1402 0x1a4c4024331872e 0x3b2c3e284e318ea))) (q (q (w 0x1f441558551067f 0xd04529833e8683 0xbc419382ab04ea 0xc9c17889570fa2) (w 0x1f4213ac7cf0f9a 0x41043e8432785ae 0x2504411433f84ea 0xc1483f88aa8683)) (q (w 0x124c2a88341088e 0x1f4419f87c70b66 0x2743e587cd064e 0x227a193c2f104ea) (w 0x2f8c15b4345832a 0x1ebc13f8806856f 0x1c215bc2b704ff 0xf0c3a380130db2)))) (q (q (q (w 0x34019899b112a 0x2c2c22384931c52 0x16cc28a85211e62 0x1c61828a090726) (w 0xadc038830b0681 0x1f3417887cb0fa2 0xcfc193809d04ea 0xbc432e87d101be)) (q (w 0x4147644071813a 0x171c7694105852e 0xade1c98447115e 0x1f440fe82750f49) (w 0x129407587c283fb 0x41415b8a090a2a 0x3dcc19f87a501ce 0x7f43e882f10f96))) (q (q (w 0x9d404e87cd00e2 0x3ca075c7c70926 0xc947c8904703c6 0xdfc17c88c70a86) (w 0xbbc11284e30cba 0xbc43e8807101d6 0x1a4440a40718f9e 0x1aac405880705da)) (q (w 0x1c43e882f1013a 0x1c435582eb0fee 0x1a443ea40eb8fa2 0x1f440388dcb01e7) (w 0x82c2f101d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,140201960611880),(3,100609676443681),(4,68010194880095855645499537),(7,140203840405625),(11,66527433515093),(13,139102516093015),(14,66498889919009148279898245),(15,17114521721),(16,12913153249393488019533),(17,14429438073),(18,66498447197157976790220944),(19,12953264180),(20,64987585124560023427915816),(21,16174981321),(22,12953108532),(23,532378297340395715772730220597),(24,563012082338471968),(27,20937876534428526660670805463234060313),(28,17114497145),(31,21460573363691889757585447),(32,96768634191912),(33,172884214058002178283541249954970136281120),(35,96766151139368),(36,37480279454750158468251680),(37,3914970567321262461349009656774719),(38,123155503390753),(39,487786460479108347909240356937),(40,12913153249393488076878),(41,123154966519841),(42,136354542051413),(56,1080987070166401077),(57,963823652276019253),(60,968391031631585332),(61,77077212224096680593768593),(62,84121834545192),(64,110510113611816),(65,824226905892225049),(66,4575080795294293966894),(67,10268180532),(68,84121834528808),(70,11006746723),(71,1416251145018474405369302162680699977290137653),(72,1017903684128612437),(73,4611933745547038752772),(74,110511187370024),(75,7379346223155702169641),(76,15101075582),(77,69826572148791),(78,14429388853),(79,4685968442362645880865),(80,7822320310543424069684),(81,562980193548214313),(82,37783101264014817041391641),(83,33549831559837081724575750),(84,172884213855158275206949467534898590294057),(85,900819989153259574),(87,572024230469361743),(88,571992890830880815),(90,1139528365683712054),(91,96768029425703),(92,105561505325109),(93,9076811512392449597590),(94,445904195556909081),(95,38387970060725903742582828),(96,171523084407756925817779771394780966518825),(98,38388006891176302305943612),(102,123709488275657),(103,2535600816101699329326913209835545),(104,38386936975519726260879436),(105,1085420842752057408),(106,968374535534575763),(108,84122639949876),(109,8301994206005082398760),(110,10000425012),(111,76171514195251917972119592),(112,117107988783156),(114,1121514514984083508),(116,140203907424377),(117,72543408390639054506950709),(118,117108257234996),(119,14363033724),(120,16174252096),(121,16711950462),(122,37783064338996525166714933),(127,38085000673021548472754201),(130,72543408390639054506876981),(131,468425493705203782),(134,824242854582886440),(136,9408708772935536533544),(139,1121514516997365801),(140,968374534258720808),(141,16712081532),(142,138551350452277),(143,544997683157966889),(148,38083524748825525051768854),(150,1062900095299002418),(151,64986515060297305875529779),(152,16174981192),(153,6752071343057886617641),(154,64987142326163054724718632),(155,309512213788584212969044844597),(160,6751837129488111837209),(162,84024181827384105335185426),(164,4575080792545649139758),(165,468400752277372933),(166,37783101264014817041489945),(167,900773256150458393),(168,344406966260192025929000348118082049081392),(169,119688268336826805729697824),(170,68727664771117),(171,38387564205352826578477073),(172,7969862718693047320616),(173,9076766458799291662377),(174,55312968442330208312623145),(175,36574175435395738733453337),(178,16711950551),(184,110016861820450413839032361),(186,1819489987813892140),(188,8117490733720175542417),(191,4169432578455213776903),(192,257513593392104541819395899417),(193,11953873010817193541636),(194,122407318197095717618630660),(195,74355948493304302285168775),(197,968391031362994228),(204,6161757496309298044935),(205,4686017983608754085929),(206,9298167925025503092800),(207,123703179010133),(208,9298167936027263213632),(209,118209782145048),(210,11611185204),(211,8338811121961370976389),(212,11074052148),(213,628946385707521749333855084585),(216,69827377356839),(218,314474250700721752793368068140),(221,158475065629483205501621837831),(223,212945334089298137266373591064),(224,139650661326940),(225,100617059360808),(226,96218475716648),(227,100616522227752),(228,436884901674262553),(229,7969952794534355320872),(230,609131789255712106652380577924),(231,900789752583561303),(232,9372081013107238641757),(234,9298239993615932465245),(236,68723033874473),(240,37782510945685360687185945),(242,900767757921230873),(243,4169459613797343158289),(244,869299194304798760),(245,96768164659240),(246,11953868503918561370162),(247,91270472073256),(248,1010281480482142292326658875487),(249,96768030212136),(250,37783064370525570110726185),(251,105784551419033653416108103),(253,220455974060076),(261,4686035998006323879961),(263,17531453733450004876558340),(264,1080947481573662744),(265,1783494176009527342),(266,9372053975568166846516),(267,160950945486684026669115842564),(269,130303738839080),(270,391853303916847126),(272,37783064275938982014337068),(273,16979255381),(274,14295834777),(275,309521886191328365325746511916),(276,544975690307805191),(279,69825968087087),(280,4685981954811332263977),(281,30239925592079),(283,1013428127551135879),(287,38388006967742992791035957),(288,5111711973284187454607561032073269),(289,563003285842657312),(290,123709488275609),(291,572014330435149832),(292,118211795820640),(293,26296350424623101667254297),(294,9372062992111659311189),(295,508963939007782991),(300,53882311630898),(302,819751900882960424),(304,237713202851774116047855476780),(306,1012721998336620028675001360400),(307,4169459613796336648237),(310,4169432557562143907857),(311,314474552268048816757071593516),(315,106114751782952),(316,168800160858406388187343378112873033498628),(317,132503030849576),(318,9076766462650870865972),(319,1121506263210393624),(320,166074079865079588576507910836727935344644),(321,314474552489423269085858766873),(322,132503634845736),(323,38388006891177951573426236),(324,423386198627917862),(325,119989097609474187471429636),(326,328793012589371400),(327,132504104607784),(328,72542928739268188256788544),(329,12952436760),(336,4021678473083544305710),(337,12282388532),(338,12550823988),(339,12013690932),(340,4685981949313774182425),(341,8053768245),(342,34155991763769905492959237),(343,76471974546469242857127960),(344,4686035998007196393489),(349,959366781020323864),(350,103366039732276),(351,103366039601204),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(356,563017029201076269),(359,2535581006340987696144941712883756),(360,122407576537094889790840902),(362,1135024212407812120),(363,16710631448),(366,1139547609486663704),(367,572010484829167648),(371,34088551882759),(376,131949717815349),(377,12819341489),(378,8322211925),(379,7933032307332046069895),(380,75263749811297729317871657),(391,4575067281746565644332),(392,106115557187636),(393,38386973832969728664444953),(394,12685107252),(395,391853304319385625),(396,16980091054),(397,1121506271331074120),(398,12953559092),(399,139101174472756),(400,16174817404),(401,8855337975369738035254),(404,16980090932),(405,1144024264971591785),(406,16174268480),(408,2576175538829316890175409020641321),(417,314473646348316744244521140240),(418,88253798688883894416375812),(420,106115691372596),(422,69825297276990),(423,2535603291982036199559735286505497),(424,55829868002678163399809617816247992336),(426,16711688316),(439,314474553374961560216091942956),(441,4686017978110793146393),(445,19647369106217581253271556),(448,7969817682696907849860),(456,3837337145229770563589),(458,62128984023081),(462,1013428677709996168),(471,436900845800923153),(473,1787959292192882713),(474,85233956170207278378991634),(475,4362559541),(477,132501419229224),(483,5841574154027289832424932825563145),(486,14295441480),(487,76171514195253017483747380),(495,1567320846489067599),(496,224306412503116),(509,16118633946589588744202783229368000521),(512,90169886793780),(513,572025875844210733),(518,37783064370514574189068313),(523,69827377684559),(525,968384434159108228),(526,972861642083794953),(527,68010121106633659432599604),(529,311998672668985313533373095980),(531,1144046810798473288),(536,8892312547007516442757),(541,436900846203306001),(546,2535581007550171734135710301929516),(555,129753378685013),(556,90167269097557),(561,123709689569481),(564,62127776063529),(566,38388006927186405009727496),(570,990910679573143686),(580,2576175538828874190838386907365422),(584,423386198628032553),(591,270246217769164845),(592,977398229745565748),(593,139102583955577),(596,68726724984883),(599,4686036001855420047430),(604,2555893124389851323875048970166297),(605,562985690569449504),(607,999917878962077846),(619,38388006967750691788636218),(621,15101239449),(626,572025876515356719),(630,37782141844153106822406162),(633,40136536694801),(645,628947897159993720095716720790),(647,6752080354658409496663),(659,1567320846489067604),(662,107763146588212),(663,4686017978109585072153),(667,4464621033075992436809),(668,563017030140862524),(670,1085473624209555496),(685,3173213809135472132100),(686,4649007398023202455628),(687,9076811514592278274198),(689,572025328839942191),(712,13422764137),(715,572024229865472047),(716,864775246732394560),(719,68725852823612),(743,4575296993365510701100),(744,129757539377205),(748,5608247083309310836769),(763,7121267467952397320345),(765,65289927034751441219420222),(774,959370087005102132),(775,139100905013300),(776,572019282062999599),(793,9076662876009137332276),(811,1139540462862188716),(821,69826370838587),(822,4169459613796068098093),(825,572024230469156911),(826,508942495712092196),(857,2576138397907649428783172820516908),(862,213856219611140),(863,216055242866692),(864,51682885181459),(865,218254266122244),(866,436884902009708561),(867,213858904293420),(868,222652312633348),(869,3318039),(870,224851335888900),(871,314474551271816547086895587374),(874,3252489),(877,3186967),(879,3252503),(880,3173083187703512612868),(881,609134509375722241865087606921),(882,3350807),(883,29140413915141),(885,3318043),(886,3350811),(891,3318049),(892,3350817),(894,3219749),(895,3252517),(900,3350823),(901,216057927548972),(902,1783487578738401321),(903,217707194990636),(904,132506251657280),(905,222105241501740),(906,224854020571180),(913,216060075294796),(914,572024230267854903),(917,4575080794195117850668),(921,743151116342337544),(928,3252549),(929,4058752118410801831991),(930,3318085),(933,3252551),(934,3318087),(936,222657145061452),(937,554003234286133321),(938,217709342736460),(940,3318097),(941,3318109),(942,238718269719232517),(944,3318111),(946,2213848004917117108228),(947,50583239622709),(949,2213848004917117394950),(950,4685981960860726591535),(953,88255421988844984502124548),(954,3136270780844275187716),(955,4686031508153813434415),(957,1148518522240204950),(963,232759024400262499071686942745),(967,824242854582960260),(974,10773191302161899872260),(992,90170222338100),(1003,1787976884513071108),(1005,4686036006805034369101),(1006,69827377504303),(1007,4686036002406316826706),(1008,1639371844329447468),(1009,7969952807179208827016),(1011,792724803009544232),(1012,57180443779151),(1014,441397847553171506),(1015,16980287540),(1050,1121515609998917656),(1054,160949736487063924946220941316),(1061,51682885648457),(1063,1080963974248079414),(1066,69827377741886),(1067,1824008432324231172),(1068,21104030014091880470053096371689832492),(1069,563012081533165641),(1070,110511187443849),(1071,4026982453),(1072,38388006891179600975142974),(1075,51682885574678),(1076,314455812589526081664652034054),(1077,47832447057945),(1078,69827176570942),(1080,572017630178107414),(1081,51682885394454),(1084,6174728277),(1088,977347095474798616),(1089,1013430326977044532),(1090,136897654390848),(1091,3542202753600629358668),(1092,968384433085423656),(1093,544997684701429808),(1094,977365238222078024),(1095,3394583760066339667993),(1096,4685909891718528049174),(1098,97926828689898649003040838),(1100,10773137257317372592132),(1101,1013428127148482695),(1102,572024229194113079),(1104,10268876852),(1105,1013427577325887670),(1108,3691421732),(1110,16980295801),(1112,3320765255823988736044),(1114,1013427027100229785),(1116,117107988676660),(1117,990910129816936500),(1121,139102718173331),(1122,4685909891720541642807),(1124,15089679859869974413318),(1125,972895729965523097),(1127,139100503089204),(1128,174278633439308),(1130,2576145825548327948498682289651744),(1131,5608368711287790272536),(1132,10805780576),(1133,4685909891720541642777),(1134,1013427024415604872),(1136,7896161332229927927872),(1138,5704810547),(1139,118207768879236),(1140,4764934151),(1141,7896161326732369788982),(1142,100615582834820),(1144,119861063303365),(1145,1139534410984390680),(1146,117108257235078),(1147,508942496181854240),(1151,69827377725500),(1153,571992890495336480),(1155,571992890495352870),(1160,1017903684128817244),(1161,16175079544),(1163,110510717607976),(1166,4685909891719199383577),(1168,3173168776439746789401),(1169,314474551308673998739841744921),(1170,3320792278522472734724),(1174,100616321007668),(1175,572010484829143110),(1176,139096341798996),(1177,34088551882790),(1179,4685909891720541560857),(1180,10000318516),(1182,3320765255824928448516),(1184,17114800344),(1185,563017027993190445),(1186,69827377856604),(1187,571992890495377446),(1190,68725651284021),(1191,508960090381426720),(1192,4686035980413466746912),(1196,4169292959168036388872),(1198,4169401049959085973529),(1201,30240126844950),(1202,7969952790685863157800),(1203,508960090515644448),(1205,4169292949822187552793),(1206,4686036006802416959543),(1209,130300517498972),(1210,68723839262773),(1212,50583239565348),(1214,968391028141760564),(1215,2361467000100808409132),(1216,257517825259743560169148317712),(1218,68727664648261),(1219,4132561606655657492524),(1220,4132561614353581309996),(1225,572019281660403785),(1226,16712081472),(1227,572019282063114310),(1228,8254881845),(1230,31435465893738775279116313),(1231,68726725288021),(1232,16979533911),(1233,106115557081140),(1234,12685000756),(1237,46733808017444),(1238,628941248031092350388593606804),(1239,9076662876008936013876),(1243,4381532826993512702689191240474662),(1244,1139548159443697837),(1246,97866803617844),(1247,69825297104947),(1248,553996086185402441),(1252,139099228020788),(1253,16980582526),(1255,572024226576769071),(1256,609131789255725604258800877700),(1258,139102651064521),(1259,4464440867097980248089),(1260,572017630178107433),(1261,14295277620),(1263,391851654649405462),(1264,391851654179528729),(1265,16711868629),(1267,68725651243061),(1270,1013430876733325513),(1271,314456416978594864540265103366),(1274,136903627563032),(1276,16711688288),(1277,1135039063399170237),(1278,572017632795410470),(1279,999917329071923353),(1280,563017031214342189),(1284,508960090515800137),(1285,572019282062852134),(1286,972865490711134248),(1287,819745301262811176),(1288,136905708282009),(1289,972895731307806868),(1290,3837251556495415623705),(1291,136905708282057),(1292,1148518521837371432),(1293,495453139454443542),(1294,69827176570974),(1295,14905541237433698803765),(1296,314474553374930035018700349484),(1297,100615246479400),(1298,972895730301067411),(1300,3837170492802037260324),(1301,869296994543566888),(1302,4685972943763988234284),(1304,495453138313469993),(1305,1148524020133732499),(1307,37936842579973),(1308,69827377872990),(1310,14905261975772955222054),(1311,1107986125593821207),(1312,1107986125592780823),(1313,972865490711134341),(1314,1825632291588037682010163356295174),(1315,4169432575156343218193),(1316,4132561616001506328620),(1318,74355911599816155940028456),(1319,4686036006805034426433),(1321,69827377897566),(1322,124807187562548),(1323,124805576818740),(1324,508963937396793361),(1325,47834259333142),(1326,1787976885721047049),(1327,495453139454468134),(1332,6862981519123384008744),(1333,572023680713719856),(1337,69822679752751),(1338,1139534415010627648),(1339,4685981949313774182441),(1342,1121500773101920308),(1343,8855337958878606925848),(1344,572019281593229374),(1347,69827377872958),(1349,1080973869852729385),(1350,1121500773102043188),(1352,68725986992210),(1353,4462657519994195737160312458649670),(1354,4169401060404647960601),(1355,8302003217600370327684),(1358,4169432588350818648072),(1359,46733808074805),(1360,2140020493476518051844),(1361,1787959290313760772),(1362,16174817406),(1363,69825498669118),(1364,1837530776884428881),(1365,123315119582654135588864081),(1367,508942496047636512),(1369,59929558425677),(1370,18611301549299293467516058235602255888),(1371,34088551653395),(1373,572010485097603104),(1374,106115690905654),(1376,508954592017981508),(1377,468428242014363689),(1379,4612122903328390979609),(1380,391843407506776071),(1382,95668518723636),(1385,12953329680),(1389,4648867771589467684908),(1391,68725651234869),(1393,69827176046639),(1395,2292184663456304618860934349520912),(1396,33852284393686771224117264),(1397,33853465129440271045066768),(1398,2576143337577404545406726624821264),(1399,1459209714809741316),(1403,468412848314703913),(1407,68725651284027),(1408,57181181501447),(1409,22542136057861),(1410,16980385904),(1412,14295834736),(1415,69825297080375),(1416,69825297129531),(1417,563001636575420442),(1418,562979093835259945),(1423,572024229395554336),(1424,572025876515348512),(1425,40134926139417),(1426,247720521641435143),(1429,122604070346814),(1430,990910129817288756),(1432,84122438541352),(1433,972895723387936791),(1434,572024229395554366),(1435,69826370846779),(1436,68725181653069),(1438,103366374359080),(1440,7969961830873352577159),(1441,4648863265240792809516),(1449,549710667369640007403244544041),(1451,1824027674583752780),(1452,1783495277937418316),(1456,9298113876332685008950),(1457,117110941712436),(1459,15053106167432971141196),(1460,8892303531561723240583),(1461,1144053407936053374),(1462,2576123530838933611215395311788050),(1463,468404601037856804),(1465,8191327264457543311495),(1467,508963937866719277),(1469,549493036985049138),(1470,98531513050716736928202824),(1471,4132561611055247695909),(1473,37783064370525570580521001),(1475,468428241007689735),(1476,143617669132005410184198504452),(1477,57181181976655),(1479,11073388584),(1481,563017030878896181),(1485,3542202751401538994252),(1486,123709488275508),(1487,1112505669616173108),(1492,999917878962077875),(1493,76171182090801048517583012),(1497,8191327264458147291289),(1500,62128984285257),(1501,69826572435518),(1502,75263528333258758529654836),(1504,37783101318059662709833774),(1505,16577495204),(1506,391835709717291015),(1509,6752080345311486861385),(1510,55313042283380487353983049),(1513,117109934825524),(1518,4575283464424686731308),(1519,1842020078028251140),(1524,11946467380),(1525,562985691710398512),(1527,572025878663061566),(1529,563003285842878496),(1532,6376087637),(1538,7969961814378463568007),(1540,16979460160),(1541,2140029502325107499012),(1542,129756667912356),(1543,9076770979996205965462),(1546,572025878461554743),(1547,572024230469181495),(1548,1013428677710028948),(1551,139104396001444),(1553,4686035998007800373303),(1554,1139529467276443801),(1558,8302034751047589240992),(1560,69827377897534),(1562,68010194893611054184792209),(1563,81373725884456),(1564,7969714099905612644361),(1565,571992890830938160),(1566,4685864843627626668057),(1568,9076798003793396162695),(1569,4169459613797343305769),(1577,69825095983177),(1581,1139533859148005463),(1582,212949263467218826628199448582),(1583,91816201044038),(1587,959367336950964276),(1588,544996032749428777),(1589,139653010940109),(1590,136903493345433),(1592,12012978229),(1593,16711868569),(1594,16711876791),(1596,1139548160517439581),(1597,51133398310982),(1599,436896996973273113),(1603,68726725025845),(1605,38386715538020300621275180),(1606,88859885105833825941127174),(1607,37783433377475084505653318),(1608,4169401061505099178009),(1609,117110270623796),(1612,110016271317448633482649637),(1614,495453138514796551),(1616,6174711827),(1617,8302034750497363517593),(1621,563000534513369133),(1622,88859885087828774354337832),(1628,69827377619015),(1629,118211795820692),(1631,69827377741871),(1633,572025879736885335),(1634,572025879535558743),(1635,2662693),(1638,38386973868998526354579500),(1644,508960089911697440),(1645,69826370822199),(1646,968380035038740532),(1649,2535603291679103700820683603165228),(1652,1837521980522930254),(1653,468396903651024903),(1657,391853303446970393),(1658,47833654960147),(1659,33539064520742),(1660,57178296033327),(1661,495453140192780361),(1664,6644531285),(1665,123709353918617),(1667,819724955532304406),(1668,4649011904371877331020),(1670,47832447107091),(1672,562985691710447648),(1678,140202833051760),(1681,508963937866604583),(1682,307043285955930541509908742220),(1683,563017029805154349),(1687,46733271146501),(1689,4027015221),(1690,123709689569425),(1692,53332622811168),(1693,21442154643463),(1694,9076694401208206639236),(1695,21762140573662811898560516),(1696,1842020079102066713),(1697,4575211414528975290444),(1699,1144037465621504206),(1700,103366643712052),(1702,4169459613798484222000),(1703,436889300391763993),(1704,572017632325853246),(1705,14905261978522136944672),(1706,3837359664329499680836),(1707,60480119267366),(1708,135800693096500),(1709,495453137306722326),(1710,69822679785519),(1712,468412297619251205),(1714,67103352950413652806238343),(1715,3542193746401240399948),(1717,4686036006805437251688),(1719,100615582687284),(1723,391847256133115929),(1727,572010484829167689),(1728,572019281391706153),(1729,34088551882793),(1730,29017540449518823783596048),(1731,16711868617),(1734,2576175538527085489315496675680300),(1738,4685756755037546512428),(1741,51682885427219),(1742,7969961814378463568008),(1744,16711950400),(1746,4685941416916590977065),(1747,1842007985816510510),(1749,563003285440045109),(1750,436884902143983641),(1751,4685941407570742140969),(1753,563009333156831302),(1756,135802303840308),(1759,3837251556495415607321),(1762,69827377856572),(1764,131954818097257),(1765,572025879736623159),(1766,38388006958735794878496812),(1767,495453139924344905),(1768,972894628239057046),(1772,124257968168997),(1773,38385424153325907137044505),(1774,4169401060405856100425),(1776,68723436593188),(1777,34088820334630),(1778,69827176439887),(1779,328793012119568409),(1780,67625804152854),(1782,69826370871355),(1784,50583374045252),(1785,3837283095438514528281),(1786,4686036006805034360880),(1787,3837206520499544596488),(1788,15053106176229332672544),(1790,68726725271643),(1791,572025878663061551),(1792,68726724976693),(1794,563003284903239712),(1796,2576175538829759688598221079699511),(1800,508967238012370989),(1802,4612122903329531928601),(1803,57179302780975),(1804,3579096243397382823961),(1805,15100813376),(1806,4612235519711716900941),(1808,1819524072808636460),(1809,572019282062917694),(1810,572019279445549097),(1811,1139533865389334624),(1813,138544975421525),(1814,67627347935270),(1815,4685981958661233893414),(1816,47832447131667),(1817,4612194960923569856553),(1820,57180443566087),(1821,57181181829167),(1827,47831507476487),(1828,508963938873499696),(1830,4612194982365254754352),(1832,7969898751338826875013),(1833,572025877991931983),(1834,37782363340203724858834988),(1837,38083524775852071021019158),(1840,3557064723),(1844,1639378441399410732),(1845,3837359658831538847752),(1846,468412847844827158),(1847,562985691106353184),(1850,16712081534),(1854,499938595462111254),(1856,17531453764975202066907140),(1857,12064742643487639978060),(1858,69826572410967),(1863,10773191302162571132932),(1867,139104395755684),(1871,35737685041193),(1877,30240126869509),(1878,1819489987679658030),(1879,69825297096763),(1880,1139534963693428788),(1881,563000536124137532),(1884,16980582512),(1885,4685909891718528180249),(1886,139104394936384),(1888,1144053406526062688),(1893,391843407708102681),(1894,4648863265240792793127),(1897,4169450606598088564777),(1898,10805780496),(1900,309519165997400627436425879556),(1903,106113677393944),(1904,6510272597),(1906,8302034749398523125920),(1907,37783101322570959925256240),(1908,51132995616845),(1910,309518863249585521697912897580),(1912,3837305613436785328133),(1918,83568722632727),(1919,124807321936022),(1920,47830903496723),(1922,1459212464192790532),(1924,16980123760),(1925,123709756711113),(1926,120411020501140),(1928,66526292647977),(1929,66528037494869),(1932,3557171245),(1935,35736879570961),(1937,571992890495377449),(1938,572019282331172905),(1940,689133216293068936),(1947,122608030015634),(1949,53332421566486),(1950,544965794703155208),(1951,16979746868),(1957,35737685041184),(1959,38387933104204405648506956),(1962,1787969185918369801),(1966,562985691509088288),(1967,571987392802971689),(1968,16980385856),(1969,414377900197355526),(1970,30240126869526),(1974,51682885574707),(1977,131954817966121),(1980,571992889958408224),(1981,4612194969170645196841),(1983,572019281391968329),(1994,38388006895683750760710169),(1995,314474552378742799696000426028),(1997,97926828689894800309157892),(2000,8302034751048126169233),(2003,9408911456361728368806),(2006,247727118711201797),(2008,1139528367697559616),(2009,16980295892),(2012,116556353568855),(2013,309514329667076999896604573728),(2014,38388006873149258003284014),(2018,4612194978517299568672),(2019,37783101264013718066831385),(2020,14942425702990713929806),(2023,436896997912944672),(2027,4464472393944773500953),(2028,15053011587992103034956),(2031,563017030140936269),(2032,2109610787862814789968349610188870),(2036,2576175538829759720132764454305838),(2041,495453140192845903),(2042,117106310848599),(2045,436884902009765913),(2046,16711688304),(2048,14362312789),(2049,2535578531971291479010751478612009),(2052,571987392802922521),(2053,572014330972094511),(2055,69822679760943),(2056,1139542655241158743),(2057,68723436609589),(2063,8855396532612066312278),(2065,7969930299079092658311),(2066,37782068178787746623897644),(2067,123709286195287),(2068,9371959417022582866041),(2069,123709421158521),(2070,15101075568),(2071,104465886683271),(2073,2535603291679989189576067904028716),(2075,117110941868084),(2076,59927410679853),(2077,69827377405997),(2078,314474552378625695109095997484),(2081,136903493492919),(2084,314470925711986937148620578848),(2085,1842040971433844782),(2086,37783101264014815430705177),(2087,4686022496006152257583),(2088,391859901187940405),(2092,9187455935386055524416),(2094,16711139392),(2096,1121515618521759816),(2098,1121506265894813760),(2099,14646994047942407692292),(2101,123709555384467),(2105,508960090381541455),(2106,40133852315653),(2109,14295408692),(2113,8389091381),(2114,4686017992402766503973),(2116,544997682218082321),(2124,13429792697192867651637),(2129,4685968447860204036134),(2132,139100167544884),(2133,61026586763311),(2135,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4404e8c750ff9 0x155c2aa828683c7 0x20120fec5711efe 0x78c0fe869118ea) (w 0x41424980eb060a 0xbc43e8807109be 0x3ac63a87f881d7 0x1f4403884df020a)) (q (w 0x41626d87a481d7 0xbc432e809d01bd 0x3ac17c80eb0fa2 0x1c429d87d109be) (w 0x3b8442040718f9e 0x1c43e440df905e 0x1c477087c881d7 0x3684038c7cd0556))) (q (q (w 0x18744c941e38fa2 0x148c18281370566 0x192c057894d0a36 0x1c43e880eb01e6) (w 0x1f3c15582f103c6 0x1c44ca87d080e3 0x3ae63f8840815f 0x1ffa09bc02b0ff1)) (q (w 0x2bc17a8dab20a2 0x2fcc14141e38556 0x25443fd87ff026e 0x1a6c35387d303c6) (w 0x2bc3e882ab00e2 0x5bc61e87fe826f 0x1c435380af026e 0x201209bc7d10556)))) (q (q (q (w 0x1a3c057813701d6 0xaac03887d10d4e 0x1f4408d807081d7 0x3dc63882da826f) (w 0x154443341e3824a 0x385419781e283fb 0x3ac09b83050c7a 0x1a9c3e687d1015e)) (q (w 0x48402687d100e2 0x1f4403886a7015e 0x4de272876a81d7 0x5bc5e28f0113dd) (w 0x9d635387cc83c7 0x1f2a141c0710fa2 0x1e920fec09d03fa 0x3b546e8428781d6))) (q (q (w 0xa1c27381fd01ee 0x1f442a887c9075e 0x1f5404e87cb015e 0x7f4347807083fb) (w 0xac13f41fd8fa2 0xa1e3e8807101d6 0x7f40388551084d 0xb52155c09d0f96)) (q (w 0x1f4403880eb0d36 0x1ebc82187aa856f 0xa1c60a87d485ab 0xa1e0fe82ab056e) (w 0xa1c16a8c6d0f85 0x1f2407581fd0fa2 0xa0c03887d10d1e 0x1ce04e807281d7))))) (q (q (q (q (w 0x3aa04ec64b02e1 0x1ce3e680af00e6 0x1c6039891300e1 0x111c04d8b770e55) (w 0xa5c2db900b047e 0x1ce42f87cf00e2 0x16dc8558cf91a99 0x1cc3ea409b80e2)) (q (w 0x402c0a440738392 0x178c66d82970b6e 0x57c0f640af80e2 0x5dc70e8661148e) (w 0x2bc3258a531ad6 0x1c3c3a0885f0766 0x178c66d87130dee 0x1c414b85b72016))) (q (q (w 0x3ae104866c815f 0x3ac05783570d6d 0x20ec42085e310be 0x1c42db864500e6) (w 0x5c60f88a5280e7 0x1bfc156872b0689 0x336c2238e110e1e 0x1c5437f81711d1e)) (q (w 0x384466d870f0e26 0x111c15685e30136 0x1cc3db87b50f7a 0x1ce03882970b6e) (w 0x49c1e188e90215 0xa6c4df8f550aa2 0x25fc36f84470566 0x154c33c409b8e1e)))) (q (q (q (w 0x23a41e141ed8bd2 0x34cc04d41f180b6 0x111c2f18e110c22 0x30c204dc0710b6e) (w 0x26c335872b12fe 0x111c2f186111c22 0x26e3e780710b6e 0x259c29b83f72091)) (q (w 0x5bc03885e3152a 0x1cc3ea809b0f9e 0x1caa039c7a50f9a 0xbc3e4409b9d5e) (w 0x23c3288d42805f 0xe3c2238a1d1412 0x4024591816f12ba 0x2a742f1853707ea))) (q (q (w 0x6d4038806f0b86 0x178c29b8e1107ea 0x170c0378447153a 0x1f54038895d071e) (w 0x25fc1728330811f 0x2574804820b1862 0x1f542238f7b08d2 0x1f343e78073011e)) (q (w 0x285401d876a80e7 0x95c6fb8672811f 0x1ce03987a4836b 0x1220fec01f0f95) (w 0x16dc1c9824f020e 0x1f2c038894f088e 0x1cc00f800f0926 0x1a34405404980e2)))))) (q (q (q (q (q (w 0x1240b78ff5106e 0x1c4039801f001e 0x20cc00d88428093 0x1cc00f800f0092) (w 0x2b6c833404980e2 0xa5c56f8cab0e1e 0x54c0918de8847f 0xf0c2a58a5d069e)) (q (w 0x1c42db84471922 0x1243e587cf0726 0x1260388073003e 0x1ce001810b20e9) (w 0x1263d280490f99 0x24920a9c5191bb9 0x1a9440540138026 0x83e841820e8507))) (q (q (w 0x5dc1358305011d 0x420c09387130dee 0x23e03780710b7a 0x1cac37f879d1ea9) (w 0x2484032866b0e1e 0x2482143c5e30256 0x2eea143c28701d6 0x1ddc21b843f1e9e)) (q (w 0xaae2de86110ac6 0x1c42de8571050e 0x1943b242878bc6 0xae215bc12b00b6) (w 0x3ac0388f19210a 0xa1e143804885ab 0xae216dca751059 0x19ea172cd331816)))) (q (q (q (w 0xacc30c829912fe 0xbae2f180af017e 0x1c94711865103ed 0x16aa0fbc5e3066e) (w 0x21b201fc5a9007e 0x187430a82b306b6 0x1d840fbc1f7007e 0xbac6f6809f0e26)) (q (w 0x15c415585e30b7a 0x1c42de82d500e2 0x7dc04f42eb8bc6 0x37b438987610b7a) (w 0x1220fbc5e300e2 0xfa143c28705d6 0x2fc159861d0532 0xa0e141883685d7))) (q (q (w 0x385a143c2870fa9 0x2bc4bf86110772 0x420c0958921060a 0x192c5008c310b7a) (w 0x1cc0ca42ed80e2 0x1bbc37e86db00e7 0xe5c0bb82b50de2 0x38ec70b844b0c3a)) (q (w 0x30c4057897f0c22 0x16f4176864b1402 0x7da057c0712106 0xbb43258a010fba) (w 0x2be2b887d5015e 0x7de18489991401 0x2be02480af050d 0x6e61cb81b90b5d))))) (q (q (q (q (w 0xb52143c0bf0ed5 0x6e414342d58bc6 0xb542b882ab0bc6 0x3262176c0710b7a) (w 0x9ac6218a6b087e 0x1e0c0858e6105da 0x19ac38987150d96 0x1bc09382d50ed6)) (q (w 0x16f42f181b92012 0x1f5403885710556 0x25fa0dcc0af0092 0x2c8c841808f02d6) (w 0x40243258a01036a 0x1c403785bd1862 0x15c405781b90faa 0x180401f408f8092))) (q (q (w 0x18742118beb04b6 0x1c40fe808e815f 0x40a400d8848811f 0x73c3ea41b9895a) (w 0x25fa0e7c3b100e2 0x420c618903b1c2e 0x73e0e7808e83fb 0x23c0e78ff5001d)) (q (w 0x12a4159400f80e2 0x12434c81ce84b7 0x18745dc8d66839f 0x253415985c718f6) (w 0xe4c2de8017190e 0x15c43e2830500e2 0x3c0478049039e 0x385c543400f8f9e)))) (q (q (q (w 0x12bc81d8a2d1162 0xe4c2db841718a6 0x1e92024c0712106 0x5fc3b5400f801e) (w 0x216c3258a010912 0x5b4095408fa106 0x8c038406b80d6 0x1f2a0e7c7cb02ff)) (q (w 0x7c40242ab8046 0x7c41b42ed8ffa 0x6c40ef42ef9092 0x1f120d8c64b15c6) (w 0x40ec4c342f18d5a 0x192c5c983f709ca 0x1f3217cc30511fe 0x7c405430b8416))) (q (q (w 0x7c4204325902a 0xa1405b43279062 0x22a41718cf7031a 0x2de14b81490566) (w 0x24a078c0f1001d 0xa5c2db900b20ea 0x261c4a2414980e2 0x28dc1e2843d0af2)) (q (w 0xecc0a48aa30246 0xa5c2db900b0e1e 0xa1603890130806 0x251451c85a104b1) (w 0x11043a889871bfa 0x28dc1e083c5071e 0xecc551812302ee 0x1c4c38781490dee))))))) (q (q (q (q (q (q (w 0xa5c2db900b2106 0x52614280710806 0x2d5c21e81f100e5 0x25fc36586ff10aa) (w 0x420c2db87130e1e 0x49a039c0712076 0x1c3c3658f55028a 0xad430e85970e26)) (q (w 0x51603885b71cc2 0xcbc15982fb06d1 0x17bc2cb8a870c3a 0x16dc569814500e6) (w 0x17f40a4828f0c96 0x40ec841806b001e 0x1ab43e6807101e2 0x17b40284073801e))) (q (q (w 0x1c4c54388550ec2 0x1cc3e2405192fe 0x8404f4073839e 0xf041c785a708a6) (w 0xecc7aa8a37078a 0x1c3c5c487590ec2 0x83417e8ead0392 0x22a442f8947156e)) (q (w 0x16dc14b900b066e 0x36b2010c07109e6 0x20f2078c22f0672 0xadc37082fd0536) (w 0x16c7a581250042 0x3c40b7812b00ca 0x1f4a010c0710b6e 0x3c3e680f18d42)))) (q (q (q (w 0x3c2fe80730042 0x51684182f88043 0x3c2fe80730042 0x316c41f4021839e) (w 0x52649887d280e7 0x1af43a2805b1f35 0x29a02dc6fb0e02 0x33ec2d68a5b0076)) (q (w 0x65415a861d0c3e 0xee03883930b6e 0x217c83a820d1d01 0x420c67a81011152) (w 0x33ec05385ac839f 0xae415a83090c3a 0x403283c10032 0x1c484183930b6e))) (q (q (w 0xc2481c825a80cb 0x19402d803b014f 0x5c1c99083039e 0x5240388cf50b6e) (w 0x8403885b7002e 0x8bc78c872a8043 0x1b9c6df82b90532 0x2c8c0b785b70322)) (q (w 0x16843f6403b80e2 0x63c02dc0bf0e56 0xa6c73080c90566 0x4024093803b0dc2) (w 0x5bc2db806f048e 0xee1cb80711646 0x25fc0ef85a7150d 0xec84181d915d2))))) (q (q (q (q (w 0x16dc03782472012 0x1c4591816f00d6 0x187475782b28077 0x16dc1148b0115d2) (w 0x26c3b5406580e2 0x3c646df406580ca 0x420c81e409b831e 0xec7eb857700ca)) (q (w 0x49c591806b02de 0x1bc12390090136 0x156201dc0710b6e 0x156c02d40658ca2) (w 0x49c39582990dce 0x91c04d83970ed6 0x1c42db900900de 0x27c032867a80b7))) (q (q (w 0xd7c3b08a150b4e 0x1dac02d8ead06b6 0x26c5918397071e 0x1c42db806f048e) (w 0x1874580405b8076 0x77a032c76b0566 0x1be42d181770166 0x3c1428187470c42)) (q (w 0x3abc3738b9b110e 0x1cac2f6829905d2 0x19401d8b23017e 0x1bc093809b048e) (w 0x275c7eb83ed0b6e 0x328204fc07100b6 0x1b0c7cd845307be 0x1d643ad82291ac2)))) (q (q (q (w 0x3ab41af870f0e8a 0xfb404f84f3076e 0x2c8c02d8fd713ae 0x26c12380650076) (w 0x1c42db806f024e 0x15641ee8eec80b7 0x19f433d87610bda 0xc04325871312fe)) (q (w 0xec032805b060a 0x1bc0939009048e 0xaac03885b70136 0x8400780710bfa) (w 0x1cc0b587108077 0xf840248aeb1a82 0x1e1c2fe8c530aa2 0x3f5c3f4831707da))) (q (q (w 0x12603883930b6e 0x16e0398ff505b5 0x261c37c825504c9 0x2dfc3c18dbf2106) (w 0x17f402d8db30fc2 0x26c1f68071002e 0x1f3468e81b880b7 0x342463d805b129a)) (q (w 0xfb43c38b230aee 0x16dc7eb87e9062e 0x17f403880490726 0x3e00780210076) (w 0x8642f820d1151 0x30ea007c00f0f49 0x288201dc303093e 0x3db2024c0710b6e)))))) (q (q (q (q (q (w 0xe4c4f382b31fc2 0x16e03885b7002e 0x10f42908eb3077d 0x192c164892e80cb) (w 0x16dc00b80c480e7 0x2b7a04dc30500e2 0x27e03885c30152 0x170c00b8dff0e26)) (q (w 0x91c45840a980e2 0x12bc55a80f500da 0x1d4405480710b86 0x5c6298417095e) (w 0x2a61c980710b86 0x261c44a8db31fb1 0x1d1c1c98071002e 0xf1c1e140c58e2a))) (q (q (w 0x31421e8521077e 0x1c42e187130dee 0x1fa416840c98726 0x31ec84c89890f02) (w 0x5c56f8e01020e 0x3d61c980710b86 0x11b4039806d1569 0x314c20b84af0152)) (q (w 0xe4c03885c3002e 0x94c70b836080e7 0x199c2f887528153 0x1c541ed81070f12) (w 0x1c42e180f5018a 0x182a039c0730726 0x1d72062cbdd06a2 0x2aa430540f58216)))) (q (q (q (w 0x49401a812a820f 0x5261418830806b 0x79a0dcc2db104d 0xc08541cf889a) (w 0x1cb418682b283cf 0x19cc55387510c32 0x1d20f8c1f91502 0x15dc36a812b006a)) (q (w 0x7c760407596b2 0x18120fcc2ef0292 0x1c545ee90491556 0xc07a42299bda) (w 0x22c45ab843a81eb 0x3c2440442559d5a 0x21630c808484b3 0x5bc09283fb0255))) (q (q (w 0x7b446842658f92 0xa641f98517061a 0x25e44d582b90c32 0x3ac05f4283856a) (w 0xa5c80585e310be 0x3c4ea87c681d7 0x1c42d880ea850b 0x3ac05b87ce81d7)) (q (w 0x1c41558297201e 0x16c416a82ea816f 0xe7a075c5e300e2 0x7c47418e1711d2) (w 0x3ac30884430872 0x3c03885b105aa 0x4b417d8c7883e3 0x4b62e8862b0566))))) (q (q (q (q (w 0x24f433782fb1a5d 0x125c1f985150a2e 0x186430f8de50932 0x17542e8862b025a) (w 0x7c460442998f9e 0x268403882ab016e 0xa143e540b780e2 0x1f240f8c0710036)) (q (w 0x75c13c82b2856f 0x235466c812b0c3a 0x6442f180710b72 0x184422182788593) (w 0x178c2dc80bf04ae 0x18642ba8a1c84f3 0xb2413c82b30ece 0x9e616a82830322))) (q (q (w 0x12b403885b9056e 0x962141c00f016e 0x3c0f882830532 0x16e413c882484b3) (w 0x6cc042427980e2 0x15447178d51143a 0x178c03885b904f2 0x12b412c82aa810b)) (q (w 0x214784425980e2 0xe412c88e116d6 0x1c405b85b903e2 0xa141324085801e) (w 0x3c04281c9095a 0x3ecc2518070816f 0xe45b540b7816e 0xc0c221822883e3)))) (q (q (q (w 0x9ac2f18aaf1116 0x2db2114c0710b72 0x96603885b91cc2 0x175401a87750259) (w 0x1f3a132c7fb1002 0xd941978eff183e 0x49409580f703ae 0xa14132818d02de)) (q (w 0x2c0c007822904b2 0x214791816f1ef2 0x23940964265816e 0x3a5c2ea882506d6) (w 0x2064419818d0056 0x3de40f1822904b2 0x214007826502de 0x8e40a8412d816e))) (q (q (w 0xbec18182fd1686 0x20cc1358aaf06ca 0x6c2a288390d12 0x19140bf81f10392) (w 0x16e40b783570ae2 0x21405b812d00e2 0x201c352881a810b 0x3af43e740b78492)) (q (w 0x403c05f85e3025b 0x54614b885f0042 0x4b603885b10259 0x18545c583f11735) (w 0x1ddc308876d0cfe 0x178c075822f0ac6 0x54409684ad1812 0xb6a075c0b70372)))))))) (q (q (q (q (q (q (q (w 0x389c0a4819f0036 0x3ae03880eb025b 0x25fc3a28aef0d65 0x38b43bb41498e26) (w 0x91c14341518366 0xb542f1800100c6 0x2a7a0f1c0710b72 0x5420a4c0bf0292)) (q (w 0x5220a8c5e30b72 0x78c0a880bf1a66 0x402460485e305aa 0x3ac05b81b90b72) (w 0x2de038812d095a 0x17bc0d9856313f9 0x7e419240bf8b72 0x1c409684ad016e))) (q (q (w 0x19445bd889c816f 0x168c22a83f907c2 0x3ae4a382970bda 0x1acc33f86151fe5) (w 0x3eb2096c3370e4a 0x178c2e780eb02d6 0x28dc00a8527025a 0x369c36487590eb6)) (q (w 0x2adc17383b71d5a 0xec454885f2016 0x2dc2568297066e 0x32342f6839e802b) (w 0x42c3ae861d007e 0x1d3436580030002 0xedc38587050e26 0x2c0469d85ac8007)))) (q (q (q (w 0xa6c364803f91d2 0x1bec0018e8f0c3a 0xe1db87130d8e 0xfc3708d3f024d) (w 0xae430e829b0326 0x3d2c181816b0566 0x12b400a80038006 0x560078085016e)) (q (w 0x2df42ac874b0ee1 0x185432885a90826 0x17bc19c867b0cfe 0x11fc2ac834c807f) (w 0x642f687610932 0x22a410b812d0e26 0xedc01f83370076 0xfc00a80030077))) (q (q (w 0x3c04280b7095a 0x245c26e839c802b 0x206441284dd1186 0x1c449880711c4e) (w 0xec01f800281d7 0x5471380eb033e 0x3c04280b700e2 0x21458287cc8007)) (q (w 0xe03880030b62 0x31200ac0cd0f91 0x178c792888b07e2 0x1d6458285b904d6) (w 0xedc74f87cd0e26 0x1c405b80bf1e3e 0xe00780850006 0x208c42080cd105d))))) (q (q (q (q (w 0x1a2c41c403b803e 0xec0f88e270036 0xbd4155403b80e2 0x214001803b00e2) (w 0x19e2001c7d3001e 0xee2f781b31c5a 0x2a9c26b88591289 0x79a01fca8710aa)) (q (w 0x1d401a81250dbe 0x28e40e7857716b2 0x25fc2f5904f1c3a 0x40ec841864b007e) (w 0x21684186ce80eb 0x2de40c801f1045 0x103205fc039105d 0x16c40b840c5829a))) (q (q (w 0xac3e440eb80e2 0x1c4c07587cf1b1a 0x100c14b900f0e2a 0x1c415587c72026) (w 0x42e2e28c0c81d7 0x1d20a4ccbb0f95 0x1d607580710b62 0x3c00187c71612)) (q (w 0x147c819899e81d7 0x40ec03a87c91522 0xc3258de5001e 0x1d603882ab01d6) (w 0x3784700818d0215 0x2dc5a18071017e 0x39bc0e4822d0416 0x5bc6d58e151ff6)))) (q (q (q (w 0xc0078075060a 0xc4c042407580e2 0x154410588551fbe 0x8fa075c64b1bfe) (w 0xa5c3ae84b91c32 0x3ac0808963037a 0x15f41158ee68217 0x32342f384b10b56)) (q (w 0xad4184861d0e2a 0x1c245ef80110572 0x37e4092812b006a 0xd603890830b62) (w 0x50a0a6c52116cd 0x120c32685050d82 0x2f0408341518a96 0x1c5c138814d02a2))) (q (q (w 0x1c5438986c70dd6 0x348c6ab82b2820f 0x420c2d88579059e 0x1e4a0b5c5e700e2) (w 0x5b43e28abd03d2 0x5ac4f382fb01d6 0x93c841816d020e 0x1c408580350b62)) (q (w 0xc0fb800300ea 0x153c3f4857e806b 0x42e09887ce820f 0x3b840758131017d) (w 0xc01a87cf00e2 0x1d40628075001e 0x543e540358006 0x16bc65c839e802b)))))) (q (q (q (q (q (w 0x43ae874d0596 0xa5c8078093143e 0x1b9407a81948003 0x1d243a782b50dfa) (w 0x23a471d839f0c3a 0x40fe80851972 0x16c42f18c31014e 0x603882ab00e2)) (q (w 0x43e782f10f99 0x60078003006a 0x201a03ac0990f89 0x40b43e24093a05a) (w 0xcec3ae8280818b 0x40405e8d5d0806 0x2f632582971aee 0x12c430e875d1131))) (q (q (w 0x1bfc38a81fd1c76 0x38743aa83e12106 0x3a142f18a531402 0x105c32585b11862) (w 0x202205ec0bd00e2 0x67c049802b205a 0x2f43e780710f9a 0x24c03a87cc8127)) (q (w 0xd4001800f0002 0x1d624080ca8003 0x24e03885b1149d 0xedc05380af0565) (w 0x1c42d88305190e 0x20ea049c9750126 0x2be40d884101d2 0x2fa05ec0930289)))) (q (q (q (w 0x2bc038819f0216 0x1c40078093017a 0x24e0018001006a 0x1f2a00ac0150f8d) (w 0x139417240af819a 0x541828d2f014e 0xc000800f0126 0x1f52000c0350f9a)) (q (w 0xc9c05780158072 0xd40498001016e 0x1f1a000c071001e 0x37d201ac00f015e) (w 0x88472a85bf04d6 0x148c05383b709ca 0x1f241828071129a 0x2e6c12b8e488127))) (q (q (w 0x178c52980511c3a 0x16fc84180a70c96 0x24c2b880c500e2 0xc00080350f92) (w 0x83c0e98dda806b 0x3aac4e780519152 0x432580a7006a 0x3d7c02840358006)) (q (w 0x7f2028c0a71d56 0x38745ac874b073e 0x6c42f580591472 0x420c053803f12fe) (w 0x1c432581ed0b7e 0xc2c58487cd00b3 0x2e0c3e4409380a2 0x24c3e6820b00b2))))) (q (q (q (q (w 0xd4001800f0002 0x1f1c001800100a2 0xc1409b4035801e 0x166053822080a3) (w 0x391c02880851861 0x3612042c64b1402 0x413c2ab80691c3a 0x21465f81b50bd6)) (q (w 0x391c841805104de 0x192c0388a010b7e 0x1a676585711612 0x1f1c034902700e1) (w 0x3c0018001006a 0x1a407587cc80d3 0xaac01ac003006a 0x1864500406980e2))) (q (q (w 0x376412d4085962a 0x28fc25a40938572 0xc1470d8ee50a92 0x408c76587c30126) (w 0x189c31a847b0c62 0x118c29d89ed08ea 0x426e837f1e16 0xd4034819f017e)) (q (w 0x3c3e3800300e2 0x1c401c80de8127 0x29c007810a814f 0x3e01a80690126) (w 0x2144f3816b0495 0x24c00787cd209a 0xd6001800100d2 0x1ba433181511781)))) (q (q (q (w 0xe5438a81fb029a 0x93c04286190c3a 0x77a053c0710b7e 0x3ec3618aa10e1a) (w 0x1c472385bf024e 0xf845548e4c815f 0x51c24280ca817b 0x3cec05e86ed0d9a)) (q (w 0xad405781d70246 0x391c12780a70dce 0x1c482680850b7e 0x3c3e680350602) (w 0xc00080690126 0x28e45898a2c8003 0x1e92001c71316ae 0x11f43ef40018002))) (q (q (w 0xbd401ac017001f 0x24e17a88d680d3 0x36047b28b331461 0x43c0898158814f) (w 0x1f12057c001141a 0x2f63e1800101b6 0x1aba062c1cb0001 0xcbc17d8369051e)) (q (w 0x191442a885f02f6 0x1c42a886710ae2 0x5ec05740cb8002 0x42ac70b823a815f) (w 0xa5c0de823319f2 0x1c400d811c819b 0xab434b87ce81bf 0xd5c14b8e5b0fae))))))) (q (q (q (q (q (q (w 0x8442f87d50426 0x1c42db8393019a 0x1c400d87d30f8e 0x228c3e640cd81be) (w 0x1f2c16380df019a 0x312066c001044a 0x37e00087e3021a 0x16e1c9806500b5)) (q (w 0x1c42c883050f8e 0x5f406f40e98f8a 0x427087c301bf 0x1f4c06680e90f9a) (w 0x411280710036 0x33606687c281d3 0x3e9a075caa501d1 0x152430d85e118be))) (q (q (w 0xe4c4338a5b1436 0xd2c07b87c701eb 0x3bfc1c381a681f7 0x2cc400680fb1432) (w 0x444519834b11ea 0x191407586af0002 0x3a406680db0036 0x3206dc0710002)) (q (w 0x4445198b31008e 0x36c6e4832b051e 0x40748071019a 0x11e3e58001044a) (w 0x1fdc403840306dd 0x1fe2066c071198a 0x308c18280ab00b6 0x16e0238071019a)))) (q (q (q (w 0x201c010c0210091 0xfdc06840498fee 0xc146e288ff10aa 0x3360248493066e) (w 0x124066809b0ff1 0x6c3e9804700b6 0x314c391404980e2 0x17b42578cad0e0a)) (q (w 0x2ac3fc8a390726 0x16e03885510196 0x1f3405e80210f8d 0x1c400d804700b6) (w 0x6c3e9804906ae 0x1bac1da404980e2 0x287c6f28dcd1f2e 0x100c6cd885f161e))) (q (q (w 0x1544325867d198a 0x4112804880b7 0x1c45e687c68093 0x427080de8137) (w 0x124023809b0f9a 0x6c3e98001044a 0x20ba023c7cb00e2 0x143ea4049849a)) (q (w 0x1fea04dc071008e 0x15447ef806900b6 0x26c3258071008e 0x1a681387cc80b7) (w 0x3bc038804700b6 0x1042fb405b808e 0x14f414780418386 0x2544228dab102a))))) (q (q (q (q (w 0x12417a8f130f9a 0x14322882f2052 0x402d8071008e 0x202400788e0800b) (w 0x1f22007c55100e2 0x11c00783050a72 0x1c403480050c96 0x16dc5e5400f808e)) (q (w 0x11c00780ee8093 0x254020853c801f 0x1f3c1478047102e 0x16c5e685510a1e) (w 0x3c00280710002 0x140388551006a 0xd6023807100d2 0x6e42a8850f1e11))) (q (q (w 0xd5c01a87d305ea 0x11c02d8005001e 0x8c002c7cb00e2 0x894411400f80e2) (w 0x48480781be806b 0x12b419b82970002 0x3c3e287c3000a 0x426c80ae801f)) (q (w 0x2bc0004041800a 0xa42678047800a 0x400280710082 0x13543e64041801e) (w 0x14000804700b7 0x2224007c00f0082 0xe02020c0050002 0x3144b2813501ce)))) (q (q (q (w 0x4540388029099e 0xa60028001001e 0x45432186e31661 0x11e0028001001e) (w 0x1a602080290f99 0x1a402388d91b39 0xa40028001001e 0x104014805b0082)) (q (w 0x3c8c002c0050002 0x12b415587c50f86 0x1364017400f80e2 0x39c7864029899e) (w 0x1c400f80010ade 0x190c08a8487181e 0x26b2020c00113fe 0x104007404791ea))) (q (q (w 0x142c21083d68083 0x7c03f8b73074a 0x408a864300e2 0x34e4181825480b7) (w 0x147bc87930d8a 0x2560568ed480d3 0x22c09c816900d2 0x13ec28680d5001a)) (q (w 0x303c2a4856f1622 0x454321801f1766 0x3c02d80710002 0x55c21887ce80d3) (w 0x4e404a80050f26 0x1234247885d001a 0x408a805b00d2 0x12643e4405b801e)))))) (q (q (q (q (q (w 0x142c23d82f706d6 0x38c20d800d0986 0x1c400f800101ae 0x408a864300b6) (w 0xbc3e28041001e 0x3e3e680710082 0x10600282530161 0x2007c00f02fd)) (q (w 0x1f34038800f0052 0x3a7c020876a801f 0x341c1554029800a 0x1c4256813b01ee) (w 0x4007817d09aa 0x1a6122800080b7 0x135461a817907d1 0x195a045c00102fa))) (q (q (w 0xfa40ff8201080e 0x2c11b8d651e6e 0x59c0b0808b012e 0x1ac2005c53f003a) (w 0x1c432280010356 0x265c3e7401d800a 0x28941c5801d0d42 0x3944616800d0a92)) (q (w 0x4e400f80bb00fe 0x454038817d09aa 0x3c02d86430002 0x2c18287d2803b) (w 0x190c2af800505f6 0x5f426a81150272 0x23c04e400b8002 0x1de43e387c90fa6)))) (q (q (q (w 0xedc74f80410d8e 0x9ac0cc408b800a 0x1a845cd87cf025e 0x2a7c3b3836d07be) (w 0x22c32e87c70f92 0xacc01481fb0ed2 0x4542b883b71d3e 0x1402084ad0002)) (q (w 0x1a400e800b00e2 0x2e0bf800f00b6 0x1f3a00eca970001 0x1a843e3879314b2) (w 0x135409f80770fa6 0x14400e811302fa 0x1474f800d0066 0x2c00080d701c6))) (q (q (w 0x1c425682ab001e 0x16e4038400b8f8a 0x1652005c00b000a 0x58c01285c5043e) (w 0x1dac6e682fb128a 0x1451c908303b2 0xcc005817b0642 0x1524002803b16d2)) (q (w 0x13641d28113097e 0x351c63580230002 0x15bc286850b0c4a 0x7c03f83d70842) (w 0xe9408984bf00e2 0x1f0a007c00109b2 0x44c25f85491b02 0x1400084d9074a))))) (q (q (q (q (w 0x1c425682ab0f9e 0xa007c7cd001e 0x33a43e9857b1672 0x50c6f28c1f0cee) (w 0x1ba430a858d1462 0x1c543e48b87007a 0x6340c7886903f6 0x6dc6c181dd0676)) (q (w 0x1412382971eca 0xc06b8c388007 0x3dc728800d0186 0x2c0bd87c31eca) (w 0x4112800509b2 0x178c05380048007 0xc3e787c3003b 0x12b4155800109b2))) (q (q (w 0x1ab43e6800f00e2 0x136400e40038016 0x1f0c00080030f9e 0xe03884ad0556) (w 0x400584d91195 0x1c400285b90006 0x42438c248007 0xc0178070801f)) (q (w 0x94267800e804b 0x43e986a50f9a 0x39ac4c3400f8016 0x284c4a2805706d6) (w 0x1c5407b814d0272 0x39c0cd809f1eca 0x2c000817b0f8e 0x147af80a30006)))) (q (q (q (w 0x1f32014c49300e2 0x2c01480338d5a 0xca007c00f0bfa 0x3a014c00b004a) (w 0xaac0008029099e 0x1f3a007c071095a 0x1f32007c00f003a 0x3c26784d5004a)) (q (w 0x1c425682ab0002 0x303c023400f8f86 0x133c24389ff1682 0x15c401781150c86) (w 0x2c038801f0002 0x763e6800f0006 0x13545218c0502b5 0x2c002801d0312))) (q (q (w 0x400781150c86 0x170c00187c68017 0xe03880050016 0xc0388ff50f95) (w 0x532007c0b90017 0x24bc729803d1192 0x400c30f829b10e6 0x3f7c199851909ae)) (q (w 0x33142a888ff1b8a 0x4846ff864b17de 0x7618280050002 0x1f2a007c00f0f85) (w 0x366c27640038006 0x960028f5f0aa2 0x13b2014c3cd0001 0x28c14b8e5b0206))))))))) (q (q (q (q (q (q (q (q (w 0x96012885f000a 0x38147e78bf307c1 0x1bbc0ef806d02e6 0x64436686bd045a) (w 0x6bc5148d0d1266 0x2b240008121004a 0xc0148005052e 0x84014402586ae)) (q (w 0x943e680990006 0x3e3e1800b001e 0x420c30f8b150191 0x1c8a010c289046a) (w 0x14840b986f1049e 0x40908a0912ce 0x3ee4001402582a6 0x23c2007c071001e))) (q (q (w 0x14ec004402f9e1a 0x2a403280588013 0x1400183050726 0xce3e6800b0052) (w 0xa422383b70181 0x21400782c7003a 0x1400187cd0066 0x1cc3cc401d8016)) (q (w 0xcbc1b0826904a6 0x904022820505c2 0x24313863511ba 0x23c425288ed001a) (w 0x14ec8358f0d070e 0x3c073817d1a06 0xc00d800506ae 0x1384005830500e2)))) (q (q (q (w 0xce0008225003a 0x189c31a818711b9 0x41ac25288ed001a 0x340c07384e1070e) (w 0x3c01dc53b0002 0xcc719832f003a 0x373a00ec0050016 0x4090884b0042)) (q (w 0x1f3a010c003000a 0xa40108551065a 0x1f3400e80030016 0xa452c87928043) (w 0x3dc07a4033800a 0x1f543e28abd00f6 0x2c66180250a92 0x8401980ad0052))) (q (q (w 0x1f3400e800f058e 0x1662005c0010006 0x3c00088b5002e 0x1c4001801d0016) (w 0x2054595858a8043 0xbc197869508ba 0x39c0be84e10076 0x22d4409853b1a06)) (q (w 0x74005800f0002 0x6e03880030036 0x2440790890f2d 0x22d4010802f0036) (w 0x3c00280e71a06 0x400584e100e2 0xc00b87c9003a 0x170c1e6400980e2))))) (q (q (q (q (w 0x1403880010017 0x3b843e480018012 0x409c00140058006 0x1c400080050f9a) (w 0xcdc0db89b68003 0x30dc6ac81cc8007 0x121c26780ed171e 0x852002c00112fa)) (q (w 0x52c35f4009822a 0x42485786dd04be 0xb4c1cb829d018e 0x6dc6d785ef120e) (w 0x3e19b85c313b2 0x5e08085e310e1 0x6e45c84010019 0x276c0f581f3008a))) (q (q (w 0xf5200ecb8f051e 0x62c26583a50102 0x17ea010c00106fe 0x178c19b887101ee) (w 0x43f787d2804b 0x46445c8a228053 0x2f0c52640338002 0x2cf41518b8f06fe)) (q (w 0x45c4e8403b8002 0x342838c40807b 0x25f46ac87c107d2 0x1426788bb0083) (w 0x1e4020404581da 0x3b400284cf1176 0x160008b8f0f4a 0x1e40008b8f0089)))) (q (q (q (w 0x143e540418002 0x11600083ba800b 0x8940228c230521 0x308c3d640478052) (w 0x160028029008e 0x1600281050f99 0xa4a023ca550b29 0x137420f40518002)) (q (w 0x166000837f1e16 0x2d4a002c0510009 0x1f4419b88550a92 0x143e58029099e) (w 0x2c6d2405b8f8a 0x1402d87c50fa2 0x72002c0510f4a 0x1143e7400b8002))) (q (q (w 0xf0c0308924803b 0x93c560898100ca 0x740a984470726 0x8942498dc9079a) (w 0x136c3e682fb0f96 0xb1401480450082 0x1f4400080ed171e 0x3b641bd8de2803b)) (q (w 0x19d42348f3d0022 0x46000826b036e 0x1e24391904b00c9 0x2bdc19a85f10f0a) (w 0xe4c52f854f0a96 0xaac2e181b70922 0x198a028c5fd0052 0x1c8c29080650542)))))) (q (q (q (q (q (w 0x385c30a85f10f0a 0x153c2a58af71586 0x6dc248839314be 0x17f402880010b86) (w 0xa2a028c0290556 0x1d543a8806702ea 0x2a4a02dcd55153a 0x153c839838d0a2a)) (q (w 0x171c02d8d61124a 0x111c0a98f7b1da6 0x3b424987cf04d6 0xaac1e685c300a2) (w 0x40148005003a 0x16e000808680a3 0x1a543ea405180a2 0x1e4c69a8fa080c3))) (q (q (w 0x1f542b387cf14b2 0x3b42708c1907d2 0xf3403085c31106 0x1400e80510f9a) (w 0x9a414640058002 0x143e8401d80da 0x34441a140058f4a 0x36b40b789430562)) (q (w 0x2072028c64b066e 0x8609888330042 0x206c6b581ed1fd1 0x17146b540618c96) (w 0xcec19e8061181a 0xa461885e314a6 0x16c40108001171e 0x1f12010c2ab0042)))) (q (q (q (w 0x146002802900a2 0x18615380e10581 0x7ac12e81c50035 0xb1c028828f13b6) (w 0x37943e78001171e 0x6e3e680290c96 0x250c59a80431b59 0x10e325833702de)) (q (w 0x2b9a00dc01b0555 0x178c19b833b00d6 0x16f4223904f1862 0x843e680290c96) (w 0x2cb2028c0050036 0x381428a8519009e 0x16f40b78a9512ce 0x45b1404f8002))) (q (q (w 0x1574205802e80cf 0x145428c84f70956 0x2a5402789671c0a 0x41ec033832502de) (w 0xec400d8051064e 0x145c781210042 0x1f1200dc0010052 0x6c5c78c7f00ce)) (q (w 0x6e3e68001000a 0x1f2a010cb9d1031 0xbe00d8001173a 0xcdc3928e7d13bd) (w 0x2072027c1010c96 0x3fa028c13100b2 0x1441b980698b6e 0x6c002802f0ae2))))) (q (q (q (q (w 0xaac6e58028805f 0x2e74033880a80a3 0x45c780510002 0x13c03487c680d7) (w 0x15c4035802900b2 0x19e0338806809f 0x17941308d6702a9 0x1d0c6f48c8f0906)) (q (w 0xe4c433821d14b6 0x13c03384930b7a 0xbc02c806b0202 0x14014801b0ae2) (w 0x6e3e88001171e 0x3172017c00100c1 0x36bc7bc8b211972 0x12ec59185b9016e))) (q (q (w 0xa4015804f964a 0x41ec65d804e80c3 0x401480611066 0x199c5248664809f) (w 0xd7c1668619053a 0x3cf4103825306ba 0x1f1c03781b71bce 0x20ea030c0290056)) (q (w 0x5bc0308833173a 0x206a027c001009e 0x13a010c0010042 0x13e002801b00a2) (w 0xda028ce310d85 0xa409887cf002e 0x13c679886b02de 0x262200bc01b000a)))) (q (q (q (w 0x81c576403787e2 0x6dc6f38f3d048e 0xdda027c06f0b86 0x644c28773198e) (w 0x3cf402780b31be6 0x1bc2e181b71bce 0x42c59180010c96 0x6615584930052)) (q (w 0x483d8cbb0f8d 0x2342d5404f8f96 0x379c2f1818d1ad6 0xa400c85bf036e) (w 0x1400d8017009e 0x14bc00d40198556 0x201a027c0050032 0x1f3c01584270d2e))) (q (q (w 0x6c00b804f19e6 0x4a2030c0050032 0x356c2f380cf04c6 0x6c2df8101036e) (w 0x18401480050032 0x1bca027c017009e 0x49c031817700a2 0x6dc71c826d10d6)) (q (w 0x5c02785bf0202 0x6c03080050032 0x1043d540058fa2 0x71c01d40178066) (w 0x319c51187af1172 0x660008b8f0576 0xf0c56080650025 0x111c12781530726))))))) (q (q (q (q (q (q (w 0xbec02288010646 0x136c63382c50f9a 0x2e3c014849301da 0x643d280010762) (w 0x22009c0170f96 0x1e94000864301da 0x143e5801f0f86 0x5e00287c28013)) (q (w 0xd47108fc91f75 0x12ec083824306c6 0x694003877b05f6 0x35bc476860d0b72) (w 0x124c0138c670b32 0x1e9400080290546 0x18cc3c740138026 0x1243ea86410ef6))) (q (q (w 0x9c6338d6f034a 0x4c3d280010546 0x2400280170f9a 0xbcc8174009820a) (w 0x4e0e381eb03de 0x66000907b1445 0x333200dd01f1039 0x30c452981330062)) (q (w 0x32ec418880b0bb2 0x41ec81b802900b2 0x38745ab401f8002 0x178c52981331c42) (w 0x7c01088071862 0x481b80290c96 0x7c0a480b6803f 0x6409081310036)))) (q (q (q (w 0x50200dc00120f6 0x40dc3e2801f8002 0x5c000801b0032 0x1f3a00dc009000a) (w 0x6c0148131014a 0x8600480170032 0x20ea018ca4f0f9d 0x76a019c81d00b2)) (q (w 0xbfc161818d1d9a 0x9ac557815d05f6 0x8409880310066 0x6415180070976) (w 0xa400d8005002e 0x40dc3e2800120f6 0x1f12002c001002e 0x1400f8001206e))) (q (q (w 0x16e400480170032 0x163e880170032 0x278c002400985ae 0x191c83d8d58802f) (w 0x6e0008005171e 0x165200bc0170f95 0x14b452b838513f6 0x7e00080290cba)) (q (w 0xc444d1827714d1 0x7e83d801e8043 0x269418a827b14d1 0x3400d84a10002) (w 0x44ed8b8f005e 0x2e3c00d84a1003e 0x308c13a40318002 0xce00b8029000a))))) (q (q (q (q (w 0xa43258c170f9d 0x39d400240338066 0xa432e83ce806b 0x1eba01dc001000a) (w 0x10744ac4041879a 0x7600e81b70f9e 0x3bf2024c3931cd9 0x104024907b003a)) (q (w 0xcc01a803b1ee6 0x7600080170062 0x22042dd8efd0091 0x1914249801d09ce) (w 0x760188005002e 0xc400e802b03c9 0x412c1b34033802e 0x412c5544035829a))) (q (q (w 0x2f0401a86690b02 0xec3e34035866a 0x5c00e8cf30066 0x2fcc01a403b8062) (w 0x5bc1cc8f5d11ee 0x207440d89e104d6 0x33cc01d84df09c6 0x7401880050052)) (q (w 0x763e18033002e 0x412c1b18ac71c41 0x38142f7875107c2 0x5bc6628de517e6) (w 0x7400440318c96 0x1a3c44888148067 0xcc080801d0016 0x4192005c005002e)))) (q (q (q (w 0x17f4015800b19e6 0x5c019801d000a 0x6c00f84a08017 0x7e000800b171e) (w 0xa432e84e3079d 0x1f1c015c001000a 0xcc01dccf3006b 0x2e00f800b002e)) (q (w 0x203200fc2750009 0x276c26f800d0042 0x2e3c00d802f0942 0xea00dc001000a) (w 0x6c00b8009003e 0x263e1801d0016 0x2e0028c6d0f49 0xc43ea40178012))) (q (q (w 0x6400b87cb0262 0x14004868f13c6 0x1435487c50052 0x124c41a8c748037) (w 0xf440c401d800a 0x4151863d20c2 0xa8c31e803c8043 0x353c01040298002)) (q (w 0xa8c5e9801b0056 0x2400e8019000a 0x40dc405401d8002 0x2f4c00c80290043) (w 0x7400280090546 0x133401040298002 0x14004801d0052 0x6c01a401d8002)))))) (q (q (q (q (q (w 0x43998c928043 0x1bc3e7826b0053 0x647b98021002e 0x5e004801b0056) (w 0x24b40d6818d03b9 0x1f141a48bbd05b2 0x5c01a800b00de 0xac7b9801d095a)) (q (w 0xa8c636863d0036 0x40048019000a 0xa200bc01f0017 0x3dcc3e387a500de) (w 0x5c01587cf04d6 0x2400c800518da 0x1400589f90f8a 0xca463c8456800b))) (q (q (w 0x262ea8c1f0c56 0x283a005c4591289 0x349200bc00d0112 0x2a042f1886d1382) (w 0x27243e94019888e 0x2b3200dc001171e 0x5c03e81ef038a 0x760008b8f0f82)) (q (w 0x23fc5b0896d03a9 0x743d2401f8cba 0xa600582aa8043 0x205a015c5b916dd) (w 0x42ba007c82f001e 0x2bfc32587dd1a4e 0x1f4c007851f0556 0xe43e8400f800a)))) (q (q (q (w 0xa40c6802a805f 0x17f43e9851f03ea 0x130a014c0050f92 0xe0c006841b0226) (w 0x307c74b86250c62 0xc600084d90f82 0x11c406c841b07ad 0x9a402b87a3027a)) (q (w 0xc01581dd11ce 0x426c85b9036e 0xa4018818d0352 0x1f0c00080050072) (w 0xa401c800e8053 0x44e4400f800a 0x44c79487a28053 0x3cfc14a800d120e))) (q (q (w 0x15c00088a12152 0x6dc01581dd04d2 0x6340d485b90072 0x4002800f0052) (w 0x1f2c01087d10f86 0x1364001400f8f4a 0x1f2c01087a50556 0x754113881c8007)) (q (w 0x250c17f803f1052 0xcdc325801f166a 0x7e0028a8b0fa6 0x111c7698f7b0021) (w 0x1f4c00f8845016e 0x460028a8b0072 0x1f3a00fc0050f91 0xcdc55387c70032))))) (q (q (q (q (w 0x4400f8a8b0cba 0xaac010800f0006 0x2a001c7d10f86 0x15c400288090342) (w 0xe001805a801f 0x1e92008c1c503dd 0x15cc69240038006 0x662f18d810aa6)) (q (w 0x178c0db8d010b55 0x9c40840218b7e 0x16e46d240298f72 0x2d45b088788057) (w 0x12b4002802b0ff6 0xac788882e8057 0xc0028039008a 0x308c42788ea8057))) (q (q (w 0x6e25680050036 0x6c4178f131089 0x369200dc0050072 0x308c3e990110b7e) (w 0x1fec08f88008063 0x20bc08f88448067 0xac00d80330062 0x6e00280390006)) (q (w 0x1eac3de8c230125 0xc00280390036 0x86410d80468037 0xae0008b8f03e6) (w 0x153c2a5805d1489 0x212c14680491be2 0x170417a851f08fa 0x6e00d87d08063)))) (q (q (q (w 0x12b47d88b8f001d 0x202417a8039102a 0x16e40008005004e 0x14256802711c2) (w 0x6c00187a50002 0xe000801b0052 0x6b43f380570255 0x824021830f19ee)) (q (w 0x240c1b1825114e6 0x42fe816f066e 0x45c78008801f 0x21240e881e08013) (w 0xe400f800f0012 0x2d82007c16f000a 0x6e00287fb0012 0x6c00580091005))) (q (q (w 0x1400787fb05da 0x260008b8f0006 0x3e01c891d105d 0x88c43c893703a1) (w 0x2012007c039001e 0xe400787fb11b6 0x240c0db8a3c801f 0x614155801b82de)) (q (w 0x240b78b251606 0x1f0c0018005001e 0x17c2f182728013 0x2d5c361871d0256) (w 0xc3c5878cdb16b2 0x4104851f0a3a 0x16042a9888e8053 0x29cc07e80290afa)))))))) (q (q (q (q (q (w 0x240c0928363156e 0x7c155816f066e 0x5d410686748053 0x6c422826b1b5a) (w 0x2c9458181851aa6 0x5bc00280390052 0xc00780090f86 0x153401b4009800a)) (q (w 0x3e58f857d0b02 0x6e00480d3003d 0x2a9c59a8ab31311 0x14e40aa89451b2a) (w 0x7c2fe87d30c96 0x1f1200dc0010036 0x6e00d86a30012 0x45c78a550121))) (q (q (w 0x5600280148053 0x30c200dc7c30036 0x23fc4a285c91b2a 0x20540ce8813101e) (w 0x400280390ae2 0xc7401487d28067 0x6c00f80330002 0x18041c840298012)) (q (w 0x2adc54381bb0d86 0x171c7ca8d9516b2 0x23fc4a285bf02aa 0x43e987cf0c96) (w 0x6c00f80291c56 0xe43ea80030012 0x2e3c5344003800a 0x80c13b89390002)))) (q (q (q (w 0x18bc15289b90053 0x183c3e282c5057a 0xce0008b8f0a2a 0x126c1b58eb10051) (w 0xb1415e8a55054a 0x2e3c01987c5063e 0x16fc00c40298002 0x1f3c28b865d0a3a)) (q (w 0x6401087ce8033 0x6c00f80030052 0x1401c87d50012 0x7cc0158a2a8007) (w 0xb415e8081054a 0x260008b8f063a 0x115a001c0030f85 0x43258b8f12e6))) (q (q (w 0x6e52a89108033 0x5bc47f83071245 0x6e000801a8043 0x1f4a001c0030fa1) (w 0xafa014c0031d72 0x147c00088a10382 0x13bc34786470c52 0x1e940018029003e)) (q (w 0x13bc4a086b48067 0x3ff401987b7006b 0xa432e80030ae2 0x35fc462827e8053) (w 0xa400f868f0faa 0xce0018c730f96 0xcc3fc8d7f1009 0x31cc3e5868f003e))))) (q (q (q (q (w 0x1f3c3d280030052 0xce08d80028053 0xde00083151a91 0x6201dc0a10589) (w 0x21e441c40198a3e 0x147c3478d870032 0x147c0104019803e 0x1a3c00f80190faa)) (q (w 0x6a00ccffd0f8a 0x643e1401b85f6 0x6601480030066 0x1f54325801b11fd) (w 0x7c28f8b8f0d1e 0xa00dc14f0002 0x64019801b132a 0x663e780030052))) (q (q (w 0x6e31d82dd0c8d 0x8600080050075 0x43e98b8f0652 0xcdc00d88f70053) (w 0xbd43e587d30032 0x1f4c4e58003003e 0x24e4296401b8006 0x45c780810796)) (q (w 0x15c401a87a48067 0x6c32e83570bfa 0x1f1a01dc0030032 0x1f1a018c7cb0062) (w 0x6400d803b1f8a 0x361c3e5401b803e 0x13201ec2f50077 0x15c401e865d006a)))) (q (w 0x7c00c85fd0006 0x14a01ac01b06ae 0xf6000857101ca 0xfe0008b8f0041) (w 0x74135803d0061 0xd400d80190006 0x15c400d804d003e 0x37))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,16644489313),(2,213),(3,100609676443681),(4,13490462760),(5,738660166266486869),(7,314473646348546454217017360416),(8,788220103871225896),(9,851280945893924904),(10,1032313),(11,6715353517291604066344),(12,12214730849),(13,819708462857904152),(15,84),(16,13423313060),(17,14429438073),(18,65289926931160952604205111),(19,12953264180),(20,13422788648),(21,11610947624),(22,12953108532),(23,17114792148),(25,119310501617704),(27,1532068),(28,17114497145),(29,16711753814),(31,13423312936),(37,3914970567321262461349009656774719),(42,136354542051413),(58,382833457862197267),(62,84121834545192),(65,824226905892225049),(95,116556689252436),(110,10000425012),(120,16175079548),(121,16711950462),(150,2576138397907649401757726295834668),(167,900773256150458393),(174,55312968442330208312623145),(175,36574175435395738733453337),(178,16711950551),(192,257513593392104541819395899417),(193,11953873010817193541636),(207,123703179010133),(209,118209782145048),(244,869299194304798760),(247,91270472073256),(249,96768030212136),(253,220455974060076),(264,1080947481573662744),(280,4685981954811332263977),(307,4169459613796336648237),(318,9076766462650870865972),(337,12282388532),(340,4685981949313774182425),(343,76471974546469242857127960),(354,103365100077108),(363,16710631448),(365,1013426472713093184),(367,572010484829167648),(376,16175079488),(396,16980091054),(397,1121506271331074120),(398,12953559092),(420,106115691372596),(426,16711688316),(546,2535581007550171734135710301929516),(564,62127776063529),(605,562985690569449504),(607,999917878962077846),(719,68725852823612),(793,9076662876009137332276),(867,213858904293420),(868,222652312633348),(895,3252517),(903,217707194990636),(905,222105241501740),(928,3252549),(992,90170222338100),(1005,4686036006805034369101),(1006,69827377504303),(1067,1824008432324231172),(1072,38388006891179600975142974),(1078,69827176570942),(1090,136897654390848),(1091,3542202753600629358668),(1094,977365238222078024),(1101,1013428127148482695),(1104,10268876852),(1110,16980295801),(1112,3320765255823988736044),(1127,139100503089204),(1142,100615582834820),(1145,1139534410984390680),(1147,508942496181854240),(1155,571992890495352870),(1161,16175079544),(1185,563017027993190445),(1186,69827377856604),(1198,4169401049959085973529),(1205,4169292949822187552793),(1206,4686036006802416959543),(1230,31435465893738775279116313),(1239,9076662876008936013876),(1246,97866803617844),(1274,136903627563032),(1285,572019282062852134),(1288,136905708282009),(1291,136905708282057),(1297,100615246479400),(1308,69827377872990),(1312,1107986125592780823),(1321,69827377897566),(1339,4685981949313774182441),(1342,1121500773101920308),(1343,8855337958878606925848),(1347,69827377872958),(1350,1121500773102043188),(1373,572010485097603104),(1409,22542136057861),(1424,572025876515348512),(1425,40134926139417),(1429,122604070346814),(1435,69826370846779),(1438,103366374359080),(1479,11073388584),(1487,1112505669616173108),(1492,999917878962077875),(1493,76171182090801048517583012),(1501,69826572435518),(1504,37783101318059662709833774),(1505,16577495204),(1524,11946467380),(1532,6376087637),(1546,572025878461554743),(1547,572024230469181495),(1560,69827377897534),(1588,544996032749428777),(1593,16711868569),(1594,16711876791),(1599,436896996973273113),(1605,38386715538020300621275180),(1614,495453138514796551),(1617,8302034750497363517593),(1628,69827377619015),(1633,572025879736885335),(1645,69826370822199),(1646,968380035038740532),(1649,2535603291679103700820683603165228),(1653,468396903651024903),(1694,9076694401208206639236),(1717,4686036006805437251688),(1719,100615582687284),(1728,572019281391706153),(1731,16711868617),(1738,4685756755037546512428),(1744,16711950400),(1751,4685941407570742140969),(1756,135802303840308),(1764,131954818097257),(1765,572025879736623159),(1778,69827176439887),(1786,4686036006805034360880),(1796,2576175538829759688598221079699511),(1806,4612235519711716900941),(1809,572019282062917694),(1810,572019279445549097),(1834,37782363340203724858834988),(1844,1639378441399410732),(1850,16712081534),(1885,4685909891718528180249),(1903,106113677393944),(1904,6510272597),(1908,51132995616845),(1912,3837305613436785328133),(1928,66526292647977),(1962,1787969185918369801),(1968,16980385856),(1969,414377900197355526),(1977,131954817966121),(1980,571992889958408224),(2014,38388006873149258003284014),(2019,37783101264013718066831385),(2048,14362312789),(2066,37782068178787746623897644),(2068,9371959417022582866041),(2069,123709421158521),(2092,9187455935386055524416),(2094,16711139392),(2129,4685968447860204036134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1f0c00d82d70005 0x7bc11e82028037 0xdc01981f30056 0x763238001171e) (w 0x6c6c38c7f0f95 0x3f1c3e3402b8006 0xac00d80190052 0x60447b4029803e)) (q (w 0x3dcc3e3826b02de 0xac00c85fd0052 0x202a014c7c30036 0x361c8008cc30012) (w 0x7431c88148057 0xac00180290012 0xc00c8029003e 0xfc18e87c4803b))) (q (q (w 0x76014801d0002 0xae82e8ebb0075 0x14746458b371161 0xe5c1318f630a2e) (w 0x25742348231071e 0xd542f18807088e 0x3822018c01f0056 0x294c3ed86050a9a)) (q (w 0x192c2f184471bca 0xc4325867b0f8e 0x17f40158f730bc6 0x25741c7899c8063) (w 0xd628f88848067 0x1f1401a80330635 0x17f40158f73003e 0x64001801d0062)))) (q (q (q (w 0xe3e180290036 0xa8a00cc0010589 0x40cb401b8002 0xa60008a8c803b) (w 0x2fa2015c00114f9 0x46dc40318002 0xd60008d6e8067 0x2e7a01bc001119d)) (q (w 0x4157403b8002 0xfe0008d94807b 0x26ba020c0010691 0x47de40438002) (w 0x11e00080dc808b 0xc72024c0011141 0x45c7404d8002 0x9e0008026809f))) (q (q (w 0x1a028c0010105 0x43e040078002 0x15e0008b3c80a7 0x337202cc0011445) (w 0x4319405b8002 0x17e00089bc80bb 0x9f2016c0010059 0x226c00b40018002)) (q (w 0x42030c04f00a6 0x8400b831900fa 0x1f32008c04f00a6 0xa7467140178006) (w 0x1f7465c89430c3e 0x6dc6d78337120e 0x2f0a010c5b90c96 0x125a031c0331756))))) (q (q (q (q (w 0xa7481240659dd2 0x5a033c2cd0c3e 0x2184005406981e2 0xcdc00180050f92) (w 0x12b402780690017 0x1b247aa8ef080d3 0x3954389870f071e 0x1a401187d080d7)) (q (w 0x1f22034c0170d4e 0x1a407880050042 0x8c00b8913002e 0x8600b86a70fa2) (w 0x250c0db87dd00cd 0x2a1c60a84190c96 0x67c005804f066e 0x40a445687d30f92))) (q (q (w 0x8400b80050072 0x1f4a005c0171226 0xbc400b40219ec2 0x8400b400b8016) (w 0xe6002902a8047 0x2e3e1800b0f9d 0x104c30d8065110d 0x360463485ab17f2)) (q (w 0x1960db85bf0bc6 0x17f40308dc90049 0x20ac005801709aa 0x1ec416d800518e6) (w 0x92033c017000a 0xf403084d10422 0x5c352800b0bfa 0x201c4468024807b)))) (q (q (q (w 0x1252034c4ad0f5e 0xdb43bc86051cd2 0x6f445886c7087e 0x282c30b8651071e) (w 0xcdc133886d1c46 0x84036c5e319b6 0x372400b86a500d2 0x2c2fe87d3007a)) (q (w 0x3201ec00300ce 0x12fc5d4811300be 0x152430a85a90716 0x17e2f18bbb0cf6) (w 0x1ee4008806111e5 0x5c3e9803d0d3a 0x5c03087a48023 0xbec0248018807b))) (q (q (w 0x1f14027800b12da 0x29fc0254019804e 0xcbc2fe804d03d2 0x28e43d68c311dbe) (w 0x372400c85e31b96 0x2c00885fd0006 0x16cc02f4011807a 0x14c408881f066e)) (q (w 0x13c01384d518e6 0x2c01e80110f72 0x92008c01702ca 0x5c01084d10b62) (w 0x19c435840198016 0x2c2fe80090cba 0x2600c801702ca 0x6600b81650fa1)))))) (q (q (q (q (q (w 0x1b409640098012 0x282c13387c9037a 0x178c00283371b96 0x372401180218016) (w 0x12b4004800b0bfa 0x1d8c2cf85248047 0x1724363803f008a 0x28e466d80031ad6)) (q (w 0xcf42f1864b1c3a 0x1d2012c00b1862 0x1ac0a380f9053e 0x1ba464e8bf902be) (w 0x35ac2e487c703f6 0xcf42f18a3919b6 0x8401180251862 0x2c2fe8dc9095a))) (q (q (w 0x2600c80110012 0x460048e250015 0xc00280650f91 0x1f440058009095a) (w 0x2600b80111b42 0x460048039002d 0x2f0c019869d1755 0x20ac27486470c4a)) (q (w 0x660278005102e 0x13c323862500c5 0x8e00887d08043 0x201a010c4e90041) (w 0x8c01086ab1b96 0x4400c90010cba 0x2400b800b0bfa 0x8685182da8033)))) (q (q (q (w 0x192c60b86ab1011 0x6dc2f185b50042 0x4002010c0051056 0x5c00c80211b96) (w 0x4600480110016 0x4400b8da10045 0x666e587ac8023 0x641548dcb20b1)) (q (w 0x284434e86ab0fa6 0x13c011803b0c8e 0x5c0058003000a 0x1f2a001c0110762) (w 0x24008800314ee 0x2fc41540038016 0x1f4400180148013 0x2c07980168017))) (q (q (w 0x32001c7c30006 0x16400d8031008e 0x15c02780130006 0xcbc014400b8006) (w 0x1e9401b8002801b 0x4600180510fa6 0x192c28f800f1289 0x1ed40248042801f)) (q (w 0x190c1ab81a3001e 0xc003801f0976 0x2aec3da400f8016 0x11141978bc10002) (w 0x9ac2df815d1bea 0x2c8425d8643001e 0xc003801f1ef2 0x148c0c1400f8016))))) (q (q (q (q (w 0x1b2442b8b230902 0x2c2dc801399d6 0x1d040078b03003a 0x3de438787130dfe) (w 0x7c00384bb1642 0x328a007c00b0006 0x190c00d80351a7a 0x1741978b2b0006)) (q (w 0x1e9400186430002 0x1c4a000c00f06ae 0x1bfc00e87410026 0x2c8425d8b030e1e) (w 0x1c00f80011ef2 0x2c2dc800b0006 0x63e88011002a 0x1f32007c00313ea))) (q (q (w 0x361c005800f029e 0x134c63a400f8002 0x60018001001e 0x240058f11108d) (w 0x43e54009800a 0xb7c02a87cc8003 0x22007c003000e 0x1400f800f005e)) (q (w 0xb7c3e640058002 0xc00280070d4e 0x263e78001003e 0x1f3c0048e750009) (w 0x23b400683648013 0x1413587a5006a 0x2c00180070012 0x4770801e800f)))) (q (q (w 0x12dc520896a801b 0x1f3450b87c70726 0x24135801b001a 0x11f400180050c7a) (w 0x400f80070016 0xc402d40018f8a 0xc00d87cb0002 0x2c788801e800b)) (w 0xb2002c0050fa2 0x1400080410056 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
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
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u101 Z1937 101),Z2863⟩,⟨Z177,Z1219,(R u57 Z2074 57),(R u128 Z3246 128)⟩,⟨Z522,Z1507,(R u37 Z2284 37),Z3495⟩,⟨(R u78 Z818 78),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z291 78),(R Z1256 u17 17),Z2158,(R u128 Z3304 128)⟩,⟨Z565,(R u78 Z1540 78),Z2343,Z3553⟩,⟨(R u114 Z925 114),Z1796,(R u51 Z2606 51),Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1158 85),Z2024,(R u121 Z3038 121)⟩,⟨Z405,(R (R Z1338 u92 92) u122 122),Z2219,Z3320⟩,⟨(R Z617 u92 92),(R Z1577 u15 15),Z2372,Z3635⟩,⟨(R Z957 u17 17),(R (R Z1842 u44 44) u164 164),Z2666,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z154,Z1194,Z2047,Z3178⟩,⟨Z495,Z1393,Z2262,Z3427⟩,⟨(R u78 Z720 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2411,Z3694⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z1957,(R (R Z2884 u64 64) u184 184)⟩,⟨Z181,Z1223,(R u121 Z2096 121),(R u128 Z3292 128)⟩,⟨(R Z534 u15 15),Z1518,(R u101 Z2311 101),Z3506⟩,⟨Z822,(R Z1760 u97 97),(R u128 Z2478 128),Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨Z336,(R u121 Z1274 121),(R Z2168 u122 122),(R u128 Z3308 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R Z2353 u14 14),Z3601⟩,⟨(R u114 Z929 114),(R (R Z1812 u97 97) u115 115),(R (R (R u51 Z2615 51) u59 59) u179 179),Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),Z2029,Z3105⟩,⟨(R u1 Z421 1),Z1355,Z2250,Z3325⟩,⟨(R u78 Z651 78),Z1584,Z2382,Z3644⟩,⟨Z979,Z1853,Z2768,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1199,Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u21 Z1456 21),Z2266,Z3446⟩,⟨Z777,(R Z1653 u92 92),Z2420,Z3746⟩,⟨(R Z1036 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2814,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1084 21),(R u37 Z1961 37),Z2901⟩,⟨Z185,Z1228,(R u121 Z2109 121),(R u128 Z3296 128)⟩,⟨Z546,Z1527,(R u101 Z2322 101),Z3522⟩,⟨Z897,Z1772,(R u114 Z2586 114),Z3895⟩⟩,⟨⟨⟨Z87,Z4124,Z87,Z87⟩,(R u21 Z1140 21),Z2009,(R u121 Z2942 121)⟩,⟨Z371,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,(R u128 Z3312 128)⟩,⟨Z600,Z1554,(R u78 Z2359 78),Z3606⟩,⟨Z942,Z1818,(R u51 Z2652 51),Z3929⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2034,(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2254,Z3351⟩,⟨(R u78 Z708 78),Z1597,Z2388,Z3661⟩,⟨Z990,Z1866,(R (R Z2776 u50 50) u53 53),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z162,Z1203,Z2056,Z3211⟩,⟨(R u78 Z503 78),(R Z1470 u157 157),Z2270,Z3470⟩,⟨Z797,Z1727,Z2435,Z3753⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1908 37),(R Z2830 u53 53),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨Z191,(R u57 Z1242 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u128 Z3300 128)⟩,⟨Z558,(R u78 Z1536 78),Z2332,Z3546⟩,⟨Z920,(R u51 Z1782 51),(R (R u114 Z2592 114) u122 122),Z3906⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2019,(R u121 Z3026 121)⟩,⟨Z401,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3316 128)⟩,⟨Z613,Z1562,Z2367,Z3612⟩,⟨(R u51 Z946 51),Z1825,(R u51 Z2656 51),Z3937⟩⟩,⟨⟨Z149,Z1190,Z2043,(R u121 Z3143 121)⟩,⟨Z488,(R Z1389 u92 92),Z2258,Z3359⟩,⟨(R u78 Z713 78),Z1608,(R Z2404 u15 15),Z3668⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1870 u116 116),(R u114 Z2792 114),Z4019⟩⟩,⟨⟨Z173,Z1214,Z2063,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1496,Z2275,Z3475⟩,⟨(R u78 Z814 78),Z1749,Z2450,Z3810⟩,⟨(R u21 Z1050 21),(R Z1931 u166 166),(R (R Z2855 u115 115) u117 117),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4063,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),Z2875⟩,⟨Z178,Z1220,(R u57 Z2076 57),(R u128 Z3247 128)⟩,⟨Z528,Z1511,(R u37 Z2287 37),Z3496⟩,⟨(R u78 Z819 78),(R u114 Z1754 114),(R u128 Z2467 128),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R Z2164 u122 122),(R u128 Z3305 128)⟩,⟨Z570,(R u78 Z1542 78),Z2346,Z3557⟩,⟨Z926,Z1798,(R u51 Z2607 51),Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2025,(R u121 Z3041 121)⟩,⟨Z406,(R Z1339 u122 122),Z2220,Z3321⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1579 u15 15),(R u78 Z2373 78),Z3637⟩,⟨Z967,(R (R Z1843 u44 44) u164 164),Z2667,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z155,Z1195,Z2048,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),Z1447,Z2263,Z3428⟩,⟨(R u78 Z721 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2413,Z3742⟩,⟨Z1016,(R u101 Z1889 101),(R u51 Z2811 51),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨Z182,Z1224,(R u121 Z2100 121),(R u128 Z3293 128)⟩,⟨(R Z538 u15 15),(R Z1521 u14 14),(R u101 Z2313 101),Z3517⟩,⟨(R Z828 u79 79),Z1765,Z2483,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4121,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1277 121),(R Z2169 u122 122),(R u128 Z3309 128)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u78 Z1546 78),(R Z2354 u14 14),Z3602⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179),Z3924⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),Z2030,(R u57 Z3106 57)⟩,⟨(R (R Z429 u10 10) u137 137),Z1358,Z2251,Z3326⟩,⟨(R u78 Z654 78),Z1586,Z2383,Z3645⟩,⟨(R (R Z985 u81 81) u115 115),Z1859,Z2769,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1200,Z2053,(R u128 Z3188 128)⟩,⟨Z500,(R u21 Z1458 21),Z2267,Z3447⟩,⟨Z794,Z1712,Z2425,Z3747⟩,⟨(R (R Z1037 u92 92) u116 116),Z1905,Z2815,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R Z2908 u116 116)⟩,⟨Z186,Z1230,Z2117,(R u128 Z3297 128)⟩,⟨Z547,(R u78 Z1529 78),Z2325,Z3524⟩,⟨Z900,(R u51 Z1773 51),(R (R (R u114 Z2588 114) u116 116) u122 122),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u21 Z1141 21),Z2011,(R u121 Z2943 121)⟩,⟨Z373,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3313 128)⟩,⟨Z606,Z1557,Z2361,Z3608⟩,⟨(R u51 Z943 51),Z1819,(R u51 Z2653 51),Z3930⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2035,(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2255,Z3352⟩,⟨(R u78 Z709 78),(R Z1603 u79 79),Z2390,Z3663⟩,⟨Z992,(R Z1867 u116 116),(R (R Z2778 u50 50) u53 53),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z163,Z1205,Z2057,Z3225⟩,⟨(R u78 Z504 78),(R u85 Z1475 85),Z2271,Z3471⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1733 u33 33) u50 50),Z2437,Z3754⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1910 37),Z2840,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4105,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u85 Z1106 85),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨(R u78 Z284 78),(R u57 Z1245 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u128 Z3301 128)⟩,⟨(R Z559 u79 79),Z1537,Z2335,Z3548⟩,⟨(R u114 Z922 114),(R u51 Z1784 51),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),Z2020,(R u121 Z3028 121)⟩,⟨Z402,Z1331,Z2205,Z3317⟩,⟨(R Z614 u92 92),Z1566,(R u78 Z2368 78),Z3613⟩,⟨Z953,Z1830,(R u51 Z2657 51),Z3938⟩⟩,⟨⟨Z150,Z1191,Z2044,(R u121 Z3144 121)⟩,⟨Z489,(R Z1390 u92 92),Z2259,Z3422⟩,⟨(R u78 Z714 78),Z1609,(R Z2406 u15 15),Z3670⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1873 37),(R u114 Z2796 114),Z4022⟩⟩,⟨⟨Z174,Z1215,Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1500,Z2276,Z3488⟩,⟨(R u78 Z815 78),(R u114 Z1750 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R (R Z2858 u115 115) u117 117),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,(R u101 Z1940 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z179,Z1221,(R u57 Z2080 57),Z3263⟩,⟨Z532,Z1513,(R Z2299 u173 173),Z3500⟩,⟨Z820,(R u114 Z1755 114),(R u128 Z2469 128),Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨Z332,(R u121 Z1268 121),(R Z2166 u122 122),(R u128 Z3306 128)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u78 Z1543 78),(R Z2351 u14 14),Z3560⟩,⟨(R u114 Z927 114),Z1800,(R u51 Z2610 51),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2026,Z3052⟩,⟨(R u1 Z417 1),(R (R Z1340 u92 92) u122 122),Z2221,Z3322⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1580,(R u78 Z2374 78),Z3639⟩,⟨Z968,(R (R Z1844 u44 44) u164 164),Z2753,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z156,Z1196,Z2049,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R u21 Z1449 21),Z2264,Z3430⟩,⟨(R u78 Z722 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3743⟩,⟨Z1018,(R u101 Z1891 101),(R u51 Z2812 51),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4070,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u128 Z2899 128)⟩,⟨Z183,Z1225,(R u121 Z2102 121),(R u128 Z3294 128)⟩,⟨Z541,(R Z1524 u14 14),(R u101 Z2317 101),Z3519⟩,⟨Z883,Z1770,Z2488,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨Z353,Z1288,Z2170,(R u128 Z3310 128)⟩,⟨Z592,Z1548,(R Z2355 u14 14),Z3603⟩,⟨Z936,(R (R Z1815 u97 97) u115 115),(R (R (R u51 Z2618 51) u59 59) u179 179),Z3925⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),Z2031,(R u57 Z3111 57)⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2252,Z3327⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,Z2385,Z3649⟩,⟨(R (R Z988 u81 81) u115 115),Z1862,(R (R Z2774 u50 50) u53 53),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z160,Z1201,Z2054,(R u128 Z3199 128)⟩,⟨Z501,(R u21 Z1461 21),Z2268,Z3449⟩,⟨Z795,Z1723,(R Z2430 u79 79),Z3749⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),(R u51 Z2823 51),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4078,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u150 150),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨Z187,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3298 128)⟩,⟨Z548,(R u78 Z1532 78),Z2329,Z3525⟩,⟨(R (R Z906 u17 17) u50 50),Z1774,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),Z2016,(R u121 Z2944 121)⟩,⟨Z395,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3314 128)⟩,⟨Z609,Z1558,(R u78 Z2362 78),Z3610⟩,⟨Z944,Z1822,(R u51 Z2654 51),Z3931⟩⟩,⟨⟨Z139,Z1188,Z2036,(R u121 Z3132 121)⟩,⟨Z455,Z1381,Z2256,Z3353⟩,⟨(R u78 Z710 78),(R Z1605 u79 79),Z2394,Z3665⟩,⟨Z995,(R Z1868 u116 116),(R u114 Z2790 114),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z164,Z1206,Z2058,Z3227⟩,⟨Z505,(R u85 Z1481 85),Z2272,Z3472⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1735 u33 33) u50 50),Z2439,Z3755⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z2841,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u78 Z287 78),(R u57 Z1248 57),Z2144,(R u128 Z3302 128)⟩,⟨(R Z560 u79 79),(R u78 Z1538 78),Z2340,Z3550⟩,⟨Z923,(R u51 Z1785 51),(R u51 Z2600 51),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2022,(R u121 Z3029 121)⟩,⟨Z403,(R (R Z1336 u92 92) u122 122),Z2217,Z3318⟩,⟨(R Z615 u92 92),Z1571,(R u78 Z2370 78),Z3632⟩,⟨(R u51 Z954 51),Z1831,Z2664,Z3939⟩⟩,⟨⟨Z151,Z1192,Z2045,Z3158⟩,⟨(R u78 Z491 78),(R Z1391 u92 92),Z2260,Z3424⟩,⟨(R u78 Z718 78),Z1614,(R Z2408 u15 15),Z3689⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1875 37),(R u114 Z2797 114),Z4024⟩⟩,⟨⟨Z175,Z1216,(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1501,(R u37 Z2278 37),Z3489⟩,⟨(R u78 Z816 78),Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),Z2859,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z180,Z1222,(R u121 Z2093 121),(R u128 Z3291 128)⟩,⟨(R Z533 u15 15),Z1515,(R u101 Z2304 101),Z3501⟩,⟨Z821,(R u114 Z1758 114),(R u128 Z2475 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨Z333,(R u121 Z1271 121),(R Z2167 u122 122),(R u128 Z3307 128)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1544,(R Z2352 u14 14),Z3598⟩,⟨(R u114 Z928 114),Z1809,(R u51 Z2613 51),Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2028,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R u1 Z420 1),Z1341,Z2222,Z3323⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1583,(R u78 Z2375 78),Z3641⟩,⟨Z970,Z1849,Z2767,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z157,Z1197,Z2050,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z498 78),(R u21 Z1452 21),Z2265,Z3441⟩,⟨(R u78 Z723 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2416,Z3745⟩,⟨Z1027,(R u101 Z1895 101),(R u51 Z2813 51),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4075,Z35,Z35⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u128 Z2900 128)⟩,⟨Z184,Z1226,(R u121 Z2106 121),(R u128 Z3295 128)⟩,⟨Z542,(R Z1525 u14 14),(R u101 Z2320 101),Z3521⟩,⟨Z894,(R u51 Z1771 51),(R u114 Z2574 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨Z370,Z1293,Z2183,(R u128 Z3311 128)⟩,⟨Z595,Z1553,Z2356,Z3604⟩,⟨Z941,(R (R Z1817 u97 97) u115 115),(R (R (R u51 Z2619 51) u59 59) u179 179),Z3928⟩⟩,⟨⟨(R u65 Z128 65),Z1180,Z2033,(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2253,Z3328⟩,⟨(R u78 Z702 78),Z1592,Z2387,Z3651⟩,⟨Z989,(R Z1865 u116 116),(R (R Z2775 u50 50) u53 53),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z161,Z1202,Z2055,(R Z3209 u122 122)⟩,⟨(R u78 Z502 78),(R u21 Z1462 21),Z2269,Z3469⟩,⟨Z796,Z1725,(R Z2432 u79 79),Z3752⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1907 37),(R u51 Z2824 51),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4103,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨Z190,(R u57 Z1239 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u128 Z3299 128)⟩,⟨Z554,Z1533,Z2330,Z3545⟩,⟨(R (R Z908 u17 17) u50 50),(R u51 Z1775 51),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3903⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),Z2017,(R (R u121 Z2945 121) u122 122)⟩,⟨Z400,(R (R (R Z1313 u10 10) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3315 128)⟩,⟨(R Z612 u92 92),Z1560,Z2366,Z3611⟩,⟨(R u51 Z945 51),Z1824,(R u51 Z2655 51),Z3936⟩⟩,⟨⟨Z141,Z1189,Z2042,(R u121 Z3138 121)⟩,⟨(R u78 Z486 78),(R Z1388 u92 92),Z2257,Z3357⟩,⟨(R u78 Z711 78),Z1606,Z2399,Z3666⟩,⟨Z1001,(R Z1869 u116 116),(R u114 Z2791 114),Z4018⟩⟩,⟨⟨Z172,Z1213,Z2062,Z3231⟩,⟨Z512,(R u85 Z1487 85),Z2274,Z3473⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1737 u33 33) u50 50),Z2444,Z3756⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),Z2852,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4111,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R u78 Z288 78),(R u57 Z1251 57),Z2156,(R u128 Z3303 128)⟩,⟨(R Z564 u79 79),Z1539,Z2341,Z3551⟩,⟨(R u114 Z924 114),(R Z1787 u33 33),(R u51 Z2604 51),Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2023,(R u121 Z3037 121)⟩,⟨Z404,(R (R Z1337 u92 92) u122 122),Z2218,Z3319⟩,⟨(R Z616 u92 92),(R Z1574 u15 15),(R u78 Z2371 78),Z3633⟩,⟨(R u51 Z956 51),(R (R Z1839 u44 44) u164 164),Z2665,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z152,Z1193,Z2046,Z3168⟩,⟨(R u78 Z492 78),(R Z1392 u92 92),Z2261,Z3425⟩,⟨(R u78 Z719 78),Z1620,Z2409,Z3690⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1879 37),(R Z2803 u117 117),Z4025⟩⟩,⟨⟨Z176,Z1217,(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1504,(R u37 Z2281 37),Z3491⟩,⟨(R u78 Z817 78),(R u114 Z1752 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3814⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),Z2862,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

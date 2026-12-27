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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561655005256) (lf 57349) (lf 57349)) (lf 11879686309) (lf 14027448519) (lf 2056419)) (node (lf 92918464454789) (lf 3557187603) (lf 1761367) (lf 16175079617)) (node (lf 10256777027746147745798) (lf 12953559221) (lf 12839492374438441861196) (lf 3260721)) (node (lf 95119098552453) (lf 5839052807) (lf 60480119652390) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 62128917192781) (lf 8523849851)) (node (lf 1216014783430647814) (lf 12617949362) (lf 123709622509781) (lf 3326211)) (node (lf 2214797321) (lf 69823216672815) (lf 1826911) (lf 3195205)) (node (lf 30239724199943) (lf 44535120437257) (lf 68727060930605) (lf 131951596797976))) (node (node (lf 13355786375) (lf 62125695688721) (lf 132505178579145) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 1107989974220062870) (lf 136904298930377) (lf 3211543)) (node (lf 103364831690892) (lf 35738356162593) (lf 140202699612375) (lf 3342673)) (node (lf 216195324652584968) (lf 1695949) (lf 69826572574767) (lf 98967321215016))) (node (node (lf 40134925950981) (lf 106114751783057) (lf 12470404365078758055954) (lf 17114833089)) (node (lf 3556974597) (lf 68723839311931) (lf 14967087323) (lf 3195173)) (node (lf 12953329817) (lf 13758963909) (lf 8302034753247350751392) (lf 3309933)) (node (lf 483375) (lf 14832738501) (lf 508967238281003056) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 14966972615) (lf 1859763)) (node (lf 92919001391241) (lf 12282405043) (lf 52232641372183) (lf 1144052859925168320)) (node (lf 100615582834823) (lf 12685058221) (lf 15101305051) (lf 3178813)) (node (lf 11342749829) (lf 118210990497927) (lf 8121098345) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 62127843385361) (lf 8523833403)) (node (lf 113261375774854) (lf 1499191) (lf 123709622509769) (lf 3227913)) (node (lf 87971199107208) (lf 106115691405495) (lf 69825498701911) (lf 3211591)) (node (lf 10846928735012546469894) (lf 468418346611146760) (lf 1639378441399271468) (lf 1376296))) (node (node (lf 11208417415) (lf 35737416605713) (lf 123709085524113) (lf 69827243532351)) (node (lf 1204243) (lf 4094124083) (lf 9150593986187843240136) (lf 3326231)) (node (lf 120958896783500) (lf 35738289143840) (lf 1843297) (lf 3277149)) (node (lf 468400752277356552) (lf 1679437) (lf 140203907735759) (lf 117659019165736))) (node (node (lf 40134926082057) (lf 132503030833321) (lf 14698602707) (lf 17114734817)) (node (lf 1243022086067339268) (lf 68723839311917) (lf 16846119067) (lf 3326245)) (node (lf 15101075617) (lf 13490495621) (lf 15839543492) (lf 3285391)) (node (lf 1532079) (lf 15906480269) (lf 1085498367919390896) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 16712130775)) (node (lf 7379454313395251101828) (lf 12282388627) (lf 51682885550102) (lf 3187075)) (node (lf 118209782145159) (lf 9298023808194401697964) (lf 139103322218709) (lf 3326269)) (node (lf 12148056197) (lf 117661167575174) (lf 8121032745) (lf 92369177608216))) (node (node (node (lf 2617319431) (lf 139654620758136) (lf 2617319431) (lf 2617319431)) (lf 12819226767) (lf 101553901283135817486237712) (lf 17114816731)) (node (lf 44533509398537) (lf 30239925518358) (lf 119311441666201) (lf 3211535)) (node (lf 972865490711134344) (lf 140200686117039) (lf 12913153249393756520526) (lf 3195211)) (node (lf 100617059360903) (lf 936859236700815496) (lf 16980484301) (lf 1638472))) (node (node (lf 1122313) (lf 62125695639569) (lf 8855446076609906933904) (lf 69827176415294)) (node (lf 3422740499) (lf 8254906427) (lf 1794139) (lf 3293467)) (node (lf 53328528744465) (lf 869299194305052832) (lf 53332555735073) (lf 3244383)) (node (lf 792726454291169416) (lf 6241755205) (lf 139654017433774) (lf 139649252048936))) (node (node (lf 79791760605869319544422404) (lf 106114751733905) (lf 6241820741) (lf 16980582625)) (node (lf 30238247673875) (lf 11658900734477227950124) (lf 68725987057755) (lf 3195179)) (node (lf 1008911880453030032) (lf 1630279) (lf 15839297700) (lf 3219847)) (node (lf 4094042157) (lf 6376005711) (lf 811091) (lf 109964048269376)))) (node (node (node (node (lf 303109) (lf 139652204838996) (lf 303109) (lf 303109)) (lf 4228243495) (lf 62128917192783) (lf 16577650871)) (node (lf 11611021453) (lf 3557187621) (lf 9076798002144061571222) (lf 3252619)) (node (lf 1253401) (lf 35738356211759) (lf 139103053717709) (lf 3309887)) (node (lf 3154452519) (lf 40136939708425) (lf 62129453998121) (lf 109961363914776))) (node (node (lf 4765048839) (lf 26941189333009) (lf 132506252353743) (lf 68727664902236)) (node (lf 2951695242168969052172) (lf 855784546461073558) (lf 123709622493337) (lf 3227925)) (node (lf 14698111123) (lf 1144019321196298414) (lf 140202833862875) (lf 3342667)) (node (lf 26940786663461) (lf 647245) (lf 8523751535) (lf 1966192))) (node (node (lf 40134925950983) (lf 91882494649641645491191824) (lf 6107603027) (lf 9408965512754617893054)) (node (lf 945853788618670227) (lf 12819325083) (lf 6376087635) (lf 3277089)) (node (lf 1297089471455625232) (lf 46734143692805) (lf 53332488618016) (lf 3178861)) (node (lf 96768366002312) (lf 6241755149) (lf 62129856716849) (lf 123157382692916))) (node (node (lf 92919001325703) (lf 8855301943827497320616) (lf 120960776315090) (lf 16980385985)) (node (lf 47832447000599) (lf 12685107381) (lf 68725987057741) (lf 3326251)) (node (lf 29140078338053) (lf 47833655336967) (lf 7449894951) (lf 83572547584016)) (node (lf 3020201997) (lf 5302181903) (lf 2056439) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 12685025453) (lf 14966989007) (lf 2056403)) (node (lf 92919001325701) (lf 3959873587) (lf 52232641470535) (lf 1144052860462170336)) (node (lf 10256777044238822162438) (lf 139101174472885) (lf 12839492372788973043788) (lf 3309873)) (node (lf 11611218085) (lf 12027664488512367419398) (lf 57181181886502) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (lf 4058562945784431820814) (lf 53331750395921) (lf 8389615707)) (node (lf 96216999387271) (lf 12148162724) (lf 119311441764553) (lf 3350935)) (node (lf 17593863946248) (lf 11732417495893935570990) (lf 53332690034775) (lf 3227973)) (node (lf 3691372583) (lf 468418346611163204) (lf 62129722466349) (lf 136349643374616))) (node (node (lf 10134610055) (lf 35737416605737) (lf 114912724066449) (lf 16980484285)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 123709622395033) (lf 3227927)) (node (lf 120957017735308) (lf 35738221944865) (lf 140202699579599) (lf 3277139)) (node (lf 468400752277372964) (lf 1794253) (lf 8523735119) (lf 100066832859176))) (node (node (lf 22541666230281) (lf 132504104607919) (lf 14430150867) (lf 17114800369)) (node (lf 5704458245) (lf 68723570860085) (lf 14832853147) (lf 3227941)) (node (lf 15100813465) (lf 112713432342661) (lf 1859683) (lf 3342701)) (node (lf 163831125229612) (lf 15906480325) (lf 508967238012370992) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 16040714439) (lf 1728691)) (node (lf 110511187435657) (lf 12550840499) (lf 51682885648454) (lf 1144050660901912768)) (node (lf 118207768879239) (lf 139100905971885) (lf 139103053766869) (lf 3244349)) (node (lf 99517413499013) (lf 118211393151111) (lf 7584161865) (lf 138548129792016))) (node (node (node (lf 882795696314450053) (lf 136355548954736) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226791) (lf 62128917192721) (lf 13946306041455445753914)) (node (lf 1187857) (lf 34638307581975) (lf 136904298930391) (lf 3293449)) (node (lf 972865490711134344) (lf 140200686117051) (lf 69825498701903) (lf 3227975)) (node (lf 100617059377319) (lf 119310502109321) (lf 16980517101) (lf 1474612))) (node (node (lf 13355901063) (lf 62126769446957) (lf 132505178546321) (lf 69826438225983)) (node (lf 188435) (lf 8254890043) (lf 8265118743802991411352) (lf 3195163)) (node (lf 120958896832652) (lf 35738289045536) (lf 53332690051153) (lf 3293533)) (node (lf 97318121824421) (lf 5436448837) (lf 140203907735727) (lf 123156577386536))) (node (node (lf 79790579942186610048679940) (lf 106114751766673) (lf 14430134419) (lf 17114734785)) (node (lf 1243039678253383684) (lf 68723570810925) (lf 9224371956933029675162) (lf 3211559)) (node (lf 106113677861009) (lf 14295867589) (lf 15839543460) (lf 3342703)) (node (lf 12483674284) (lf 8707854109071898083468) (lf 1007715) (lf 131953610063926)))) (node (node (node (node (lf 73733) (lf 131955623329876) (lf 73733) (lf 73733)) (lf 3288719399) (lf 1712209) (lf 16712130743)) (node (lf 7379454317793297612932) (lf 1482805) (lf 119311441649815) (lf 3195139)) (node (lf 819738705199775878) (lf 1564735) (lf 15101305045) (lf 3162431)) (node (lf 810742502202318980) (lf 117661570228358) (lf 7047028777) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 101553901350691461298487312) (lf 17114816699)) (node (lf 44533509529617) (lf 34088551759894) (lf 136903762043033) (lf 3244303)) (node (lf 118757994471560) (lf 140200551866551) (lf 12913288357932669026382) (lf 3244363)) (node (lf 95668787273862) (lf 972888033719779464) (lf 16980484269) (lf 1736788))) (node (node (lf 40133315338247) (lf 62126769446929) (lf 8855446076609772716176) (lf 69826371108926)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 6376104027) (lf 3178785)) (node (lf 53330676293657) (lf 1613893) (lf 53332622934096) (lf 3293535)) (node (lf 96768366002340) (lf 7315497029) (lf 1974385) (lf 100067638165556))) (node (node (lf 84122371432583) (lf 132504104607913) (lf 50583239802948) (lf 16980582593)) (node (lf 47830433718291) (lf 11658900736126696718380) (lf 68725718605909) (lf 3244331)) (node (lf 1351717) (lf 47834058006599) (lf 7449944135) (lf 3277179)) (node (lf 3288702989) (lf 7449747535) (lf 811059) (lf 116561118134336)))) (node (node (node (node (lf 565253) (lf 123159664394326) (lf 565253) (lf 565253)) (lf 3154436111) (lf 53331750412305) (lf 2039929)) (node (lf 13758505101) (lf 4094074917) (lf 9076770979996205891734) (lf 3260675)) (node (lf 2214797335) (lf 69823350956087) (lf 14832804045) (lf 3326271)) (node (lf 30239321546759) (lf 57729796874311) (lf 66527500509225) (lf 116558433779736))) (node (node (lf 9597689991) (lf 62125695688745) (lf 123709085573265) (lf 68727664902204)) (node (lf 114910844559501) (lf 1107989974220161190) (lf 136903762026697) (lf 3277077)) (node (lf 119859250946194) (lf 1581121) (lf 123710025162959) (lf 3178833)) (node (lf 22542605918217) (lf 745549) (lf 7584211023) (lf 2031736))) (node (node (lf 13745036271621) (lf 106114751783081) (lf 5704933395) (lf 17114833145)) (node (lf 3556974611) (lf 9224227824150620029082) (lf 8255168603) (lf 3293473)) (node (lf 1297089473536073752) (lf 1459208065542299652) (lf 15101321433) (lf 3195245)) (node (lf 96768365985928) (lf 3984911095072614285324) (lf 62129722695729) (lf 131953475846196))) (node (node (lf 110511187370119) (lf 1466419) (lf 118761551708356) (lf 16712081633)) (node (lf 47832446984211) (lf 139100906021045) (lf 68725718556749) (lf 3178801)) (node (lf 1315075283132653572) (lf 4899528711) (lf 6644359207) (lf 1179664)) (node (lf 7315234853) (lf 7449862223) (lf 2023651) (lf 136352327729216))))) (node (node (node (node (node (lf 155655) (lf 123158724870216) (lf 155655) (lf 155655)) (lf 15906250925) (lf 16040730831) (lf 2056371)) (node (lf 110511187370117) (lf 3691405331) (lf 52232641470487) (lf 1144052860462170304)) (node (lf 100615582834835) (lf 12953559213) (lf 12839492374438441812044) (lf 3326257)) (node (lf 99517145063557) (lf 118211393167559) (lf 60480119423014) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 136354475212896) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 62128917192777) (lf 8389615675)) (node (lf 113809185431687) (lf 103366241173668) (lf 136903762043093) (lf 3178761)) (node (lf 119307280507017) (lf 11732696719620923932718) (lf 69825498701915) (lf 3293509)) (node (lf 3154436103) (lf 468414498119122952) (lf 68726792233005) (lf 138548666662936))) (node (node (lf 11208351879) (lf 26941055115281) (lf 123709085556881) (lf 1139548160517701820)) (node (lf 7674638256168252850312) (lf 1531963) (lf 136904298930329) (lf 3277079)) (node (lf 120958896832666) (lf 292768064666468384) (lf 1008928926708973774) (lf 3178845)) (node (lf 468396903785332744) (lf 1794255) (lf 8523735087) (lf 105564391079976))) (node (node (lf 40133852274697) (lf 106114751766697) (lf 14698586323) (lf 17114800353)) (node (lf 5704687641) (lf 35738221977645) (lf 14967070931) (lf 3260709)) (node (lf 12953329809) (lf 14295834821) (lf 15906660517) (lf 3211631)) (node (lf 1433773) (lf 13758931085) (lf 508966138500743216) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 13893165199) (lf 1126035161941164210)) (node (lf 110512261177481) (lf 12148170899) (lf 51682885648406) (lf 1135043461647171776)) (node (lf 118209782161559) (lf 16980091061) (lf 14832853205) (lf 3277117)) (node (lf 12148121765) (lf 117661570236615) (lf 7584161833) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 101553901350691461298487368) (lf 17114833147)) (node (lf 26940249612297) (lf 34088551858214) (lf 123709622509721) (lf 3326217)) (node (lf 118757994471574) (lf 106115691372719) (lf 69825364451415) (lf 3342663)) (node (lf 96218610196615) (lf 972891882211819716) (lf 16175177933) (lf 1490998))) (node (node (lf 13356032135) (lf 35737416572945) (lf 132506252353681) (lf 69827176546398)) (node (lf 417811) (lf 4228341811) (lf 9150593986187843141784) (lf 3244315)) (node (lf 1318945) (lf 35738154827808) (lf 53332690051105) (lf 3342685)) (node (lf 92919941079177) (lf 6241787981) (lf 140203773255855) (lf 131952670539816))) (node (node (lf 79791760533807327459983364) (lf 132504104607917) (lf 14698569875) (lf 17114603713)) (node (lf 1243039680132431876) (lf 11658630518499585720364) (lf 1810525) (lf 3227943)) (node (lf 123705863905425) (lf 14295801989) (lf 15168209060) (lf 3252619)) (node (lf 1417261) (lf 1695823) (lf 1007699) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 136353669906516) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 53331750412361) (lf 17114783959)) (node (lf 1207006484530044932) (lf 33538661834789) (lf 9076798002144061571270) (lf 3219847)) (node (lf 963853893275631750) (lf 35738356244535) (lf 15101305037) (lf 3211583)) (node (lf 1368103) (lf 1646665) (lf 66528037642313) (lf 100065759117336))) (node (node (lf 2617434119) (lf 1450033) (lf 123709085573321) (lf 2072701)) (node (lf 2951623176328392572936) (lf 100617327796375) (lf 123709622493385) (lf 3178773)) (node (lf 155035032051730) (lf 140200551833775) (lf 12913288357382577635406) (lf 3260747)) (node (lf 100067236438150) (lf 972891882211819656) (lf 1135039063399170220) (lf 1753174))) (node (node (lf 22541666164743) (lf 91880723694654925561987088) (lf 1728595) (lf 17114718399)) (node (lf 14161207443) (lf 12819341499) (lf 8255152219) (lf 3211553)) (node (lf 53330676293649) (lf 46734412161093) (lf 53332622934048) (lf 3318163)) (node (lf 792726454291169416) (lf 5167947789) (lf 62129856946257) (lf 105565196386356))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 121510599237843) (lf 16980517089)) (node (lf 30238247673863) (lf 106115557187765) (lf 53332555767885) (lf 3260715)) (node (lf 29140078370853) (lf 5302198343) (lf 7047012391) (lf 3309947)) (node (lf 7315267629) (lf 6375989319) (lf 679987) (lf 117660629778496)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 53331750395977) (lf 16712122584)) (node (lf 13758472325) (lf 32988906012708) (lf 9076798002144061472918) (lf 3293443)) (node (lf 1677910025) (lf 69823350956079) (lf 16980353237) (lf 3350935)) (node (lf 3691323431) (lf 44535120453641) (lf 1941613) (lf 117657945423896))) (node (node (lf 10134560903) (lf 35737416622097) (lf 132505178595473) (lf 68727664771132)) (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 119311307448473) (lf 3293461)) (node (lf 12684894349) (lf 35738356260913) (lf 140202833862871) (lf 3211601)) (node (lf 26940786663433) (lf 745551) (lf 7584210991) (lf 2064508))) (node (node (lf 40133315338245) (lf 97318524493969) (lf 6107619411) (lf 17114833137)) (node (lf 5704458259) (lf 1548349) (lf 6376087579) (lf 3326241)) (node (lf 1297089473536073744) (lf 1459212463857246212) (lf 15101305041) (lf 3244397)) (node (lf 385069) (lf 15906513101) (lf 62129722499121) (lf 138550545711156))) (node (node (lf 110512261111943) (lf 3691421747) (lf 120960574963908) (lf 16712081601)) (node (lf 47832446984199) (lf 16980091067) (lf 12839366271999406669900) (lf 3211569)) (node (lf 1315079681447600132) (lf 5839118407) (lf 7449665575) (lf 92368640737296)) (node (lf 4094009357) (lf 7449731087) (lf 2023635) (lf 138551351017536))))) (node (node (node (node (node (lf 141838207991812) (lf 131954818023496) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 14027448463) (lf 1859795)) (node (lf 110512261111941) (lf 11289668611578937106450) (lf 47834326425623) (lf 1144052860462039232)) (node (lf 118207768879251) (lf 16980123837) (lf 123709890978005) (lf 3309875)) (node (lf 12148088997) (lf 113812943986823) (lf 60479716769830) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 53331750363153) (lf 8523833435)) (node (lf 113811198713999) (lf 12617949348) (lf 119311441764505) (lf 3211529)) (node (lf 119307817394313) (lf 11732696719070832541742) (lf 53332690001999) (lf 3342661)) (node (lf 3691307015) (lf 468418346611163144) (lf 1639371844329504812) (lf 139648178307096))) (node (node (lf 13355835527) (lf 62125695672361) (lf 132506252353737) (lf 2089087)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 136903761928345) (lf 3293463)) (node (lf 990895282853200012) (lf 35738289143856) (lf 1144037465621479630) (lf 3195229)) (node (lf 468400752277372936) (lf 14631420108) (lf 13503584177088541343790) (lf 109962437656616))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 14295916691) (lf 17114800321)) (node (lf 5704687621) (lf 68723839311925) (lf 14967070875) (lf 3309861)) (node (lf 15100813457) (lf 117111478853765) (lf 15906414757) (lf 3244399)) (node (lf 1532077) (lf 14832738445) (lf 16175177905) (lf 117659958689846)))) (node (node (node (node (lf 9798992004) (lf 117661971955796) (lf 9798992004) (lf 9798992004)) (lf 15906218125) (lf 16040714383) (lf 17114800375)) (node (lf 110512261243017) (lf 12550856883) (lf 47834259308566) (lf 3162371)) (node (lf 118209782145171) (lf 16980091053) (lf 123709890928845) (lf 3309885)) (node (lf 11611185285) (lf 113263121064070) (lf 8121032777) (lf 1245208))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 101553310987325458780586000) (lf 16980598971)) (node (lf 44532435656713) (lf 34088551858198) (lf 136903762043081) (lf 3244301)) (node (lf 118757524684936) (lf 140200686117047) (lf 69825364418639) (lf 3162443)) (node (lf 100616656707719) (lf 7969930299079227113608) (lf 16175177901) (lf 1572928))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 8855446076609906966728) (lf 69827176546366)) (node (lf 679955) (lf 4228341787) (lf 9150593986187708924056) (lf 3277083)) (node (lf 35736342700049) (lf 12953575613) (lf 53332689952801) (lf 3211615)) (node (lf 97318121808009) (lf 7315529805) (lf 131957436039342) (lf 138549740404776))) (node (node (lf 79791760605864921497911300) (lf 132503030833297) (lf 1744981) (lf 16980582641)) (node (lf 1237015) (lf 11658900736126696767532) (lf 53332555817045) (lf 3162411)) (node (lf 123708011454617) (lf 954875284611965060) (lf 129757540286628) (lf 3187075)) (node (lf 3288703013) (lf 5436465223) (lf 1007667) (lf 139650191573046)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 62127843434569) (lf 17114783927)) (node (lf 9731940485) (lf 4094074931) (lf 8191327264458147414166) (lf 3227907)) (node (lf 963870385950048390) (lf 69823350956091) (lf 16980386013) (lf 3277119)) (node (lf 30239724216359) (lf 44535120453701) (lf 66528037642281) (lf 105563317338136))) (node (node (lf 4764917767) (lf 35737416622121) (lf 132505178595529) (lf 68726792364093)) (node (lf 2951695233922430500872) (lf 105015642742935) (lf 136904298930389) (lf 3195157)) (node (lf 155037179535378) (lf 1144019871287689390) (lf 123710025195735) (lf 3293515)) (node (lf 1384489) (lf 972891882211803272) (lf 1957999) (lf 1835104))) (node (node (lf 40133852209159) (lf 91882494582086001678942224) (lf 5839167571) (lf 17114587327)) (node (lf 14161240211) (lf 12685107355) (lf 6241869851) (lf 3244321)) (node (lf 1297071879269580816) (lf 42336097181701) (lf 53332622835744) (lf 3342687)) (node (lf 92919873962120) (lf 7315628109) (lf 62129856946225) (lf 109963242962996))) (node (node (lf 110510650499207) (lf 132504104607889) (lf 990910679573217476) (lf 16980517057)) (node (lf 47830433718279) (lf 12953559227) (lf 68725987057749) (lf 3309867)) (node (lf 29139809902597) (lf 5839069255) (lf 7449894983) (lf 3342715)) (node (lf 4094009381) (lf 7449731143) (lf 67076786634802) (lf 123158187999296)))) (node (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 4228243471) (lf 62127843418185) (lf 2056315)) (node (lf 918828891648401540) (lf 103366241173668) (lf 9076798001593970114710) (lf 3318163)) (node (lf 18143619768329) (lf 69823216705591) (lf 16980353229) (lf 3178821)) (node (lf 2751782919) (lf 57729796874309) (lf 68727060930637) (lf 123155503644696))) (node (node (lf 11208302727) (lf 62126769446959) (lf 123709085556937) (lf 563017030879117372)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 136903762026649) (lf 3326229)) (node (lf 14832607393) (lf 35738356260897) (lf 140202833862863) (lf 3293521)) (node (lf 26940786647049) (lf 181425459019852) (lf 69826572574799) (lf 2080894))) (node (node (lf 40133852209157) (lf 132503030849705) (lf 5839151123) (lf 17114833121)) (node (lf 5704687635) (lf 35738222026805) (lf 4501428942933745877018) (lf 3178789)) (node (lf 10805780625) (lf 117111747322053) (lf 15101272273) (lf 3260781)) (node (lf 483373) (lf 14027432077) (lf 508967238281003088) (lf 139650057355316))) (node (node (lf 84122371432581) (lf 3959857203) (lf 120960776315076) (lf 16711950529)) (node (lf 10256632912558071889926) (lf 106115557138605) (lf 12839492374438441861204) (lf 3244337)) (node (lf 99517413531813) (lf 5302181895) (lf 60480119652422) (lf 98965710602256)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 2023603) (lf 139650862661696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a41ac3770915 0x1faa41bc37d0a4e 0x17fc16048398b12 0xa2415e42b98572) (w 0x20ee0c282a68583 0x123241ec6210ca1 0x8240a0483f88ae 0x17b42394841840e)) (q (w 0xcc40f548438c72 0x17b4328432b8656 0x1ec042800e8663 0xf961f2809e908b) (w 0x1252423c3010541 0xac2424c6150a86 0x1242425c5830be6 0x65c156484d86ee))) (q (q (w 0x1bcc0bd81e30642 0x1a5c34886990dbe 0x193a427c0070d1e 0x61c15248518b72) (w 0xb5c09d48538c16 0xaba42ac1430296 0x17d424648578bde 0x216e13e82ae90b3)) (q (w 0x127242ec6150931 0xe1424bc4970bfa 0x131c400449d8a76 0x12f440a485f897e) (w 0x1e6a42fc85f1012 0x217c3d187990976 0x131c262880490bf 0x2094261880890c3)))) (q (q (q (w 0x13043cf486190c2 0x218643087a30f32 0x1d7a431c7710e61 0x5bc3db475f8ed2) (w 0x219e2c485e290cb 0x21a640284b11035 0x21a425684c31005 0x21ae2f6864c90d3)) (q (w 0xd7c23b486d8916 0x1fc426187f690df 0x21ce1c4849690e3 0x1b2a43ac31b0ca1) (w 0x21de3a786cb8ee2 0x3fa43cc1610f5d 0x17fc150487b8d82 0x21fe360810090fb))) (q (q (w 0xab2440c26503d5 0x11fa10dc21f0436 0x1674322488386be 0x1a7c363488589da) (w 0x1bdc3aa87368d3f 0x7aa363c1e3077e 0xa3415045cb8b96 0xfe41fe886c910f)) (q (w 0xff61c4800e87f3 0x1be2436c17f054d 0x11e237cc1e30d46 0x185c15e488988c6) (w 0x2236189834a9117 0x11e2361c76d0d85 0x146c1e3488f8a3a 0x1b22449c50d1123))))) (q (q (q (q (w 0x7aa364c0ff0d46 0x146c23f48958402 0xc34150435f86be 0x226619981ea912f) (w 0xd94152860b08f9 0x9cc0ed489b830e 0x58c0b087f6913b 0x22860b187b6913f)) (q (w 0x4aa439c53710e5 0x189c32848a382c6 0x229e30b82be914b 0x13aa37bc6f703c5) (w 0x3a09cc46d0272 0x4ca236c10b020e 0x186415f48a982c2 0x225e14488969157))) (q (q (w 0x22b60848105001d 0x11ea457c36b078d 0x22c09548b186ca 0x22d6127834a9167) (w 0x11ea45bc59d0ad5 0x188431e48b986da 0x22f61ee85689177 0xab245fc31b0695)) (q (w 0x8941a848c18636 0xb9c45d48c38456 0x231e1f185b4918b 0xf1a464c3650ad9) (w 0x17bc43a48cb88ca 0x233e29488c1119b 0x1a5a468c0670ef1 0x1c37988d38eda)))) (q (q (q (w 0x1a4438f835c91ab 0x16d246bc3bf0e5e 0x23662b4856d0416 0x16d4102820b03b5) (w 0xbec18581ea91b7 0x1c469873285f7 0x1a5443d48d3877e 0xa7234ac0070d26)) (q (w 0xa24151487b84fa 0x237e294848a91bb 0xab2470c5b10ad1 0xc3c0f548e384fa) (w 0x1a8c35042fd85fa 0x1a8e14680d88d43 0x15b410285e7118d 0x231e0c3856b03b6))) (q (q (w 0x2396348871f06b5 0x7aa473c3bf0e5e 0x115c24548e9851e 0x23b6310863891d7) (w 0x1552477c31b11c5 0xb9c31e48f182a6 0x23d6212855891e7 0x7aa47bc2e70691)) (q (w 0xb9c1a648f98c66 0x71a47ec15311f7 0xe9a47fc599049e 0x1a4480c599084a) (w 0x241607c87ac9207 0xac2483c0f90921 0x242e07c890984fa 0x18ea486c529120d)))))) (q (q (q (q (q (w 0x10942ab490f8b42 0x244e11a834c9223 0x18ea48ac599038d 0x3bc09149178bae) (w 0x246e21585569233 0x1a48ec59d0c71 0x15c234bc6990d2e 0x247e2ce869982e6)) (q (w 0x115c490c0f9091d 0x249601481929247 0x15c2493c3d30c71 0x1d642d341cb8396) (w 0xefc39786911253 0x24b6144829e9257 0xd42497c28d001d 0x23540f1493184e2))) (q (q (w 0xa840c8892e91ab 0x634496492f854e 0x24d633e87ae9267 0xe8a49bc4270ab1) (w 0x1bcc0f14939884a 0x24ee2f982ac8de7 0xefa49ec0690749 0xbd40f547338e66)) (q (w 0xc2417c81ea927f 0x250e2f6863c9283 0x198c416494588e6 0x19bc41749478cb6) (w 0xa824a3c9471066 0x1b7c0bd4949840e 0x1c34786911297 0x253e0a987ae929b)))) (q (q (q (w 0x2546212842b0f09 0x19124a9c27b0549 0x16cc2b549558b66 0x25662f7865092af) (w 0x1a4adc4f508e5 0x3d4348c6910d1e 0x1c472868e92bb 0x239629488ea8d1f)) (q (w 0x1eba4afc0f50245 0x1c5419149618ce6 0x259632d87be92c7 0x11e24b3c457091d) (w 0x142c1e3496989da 0x119c007496b8a32 0x25be0c8800e92db 0x25c624785f50561))) (q (q (w 0x3c4b9c36d0ad9 0x25de2fa848e92eb 0x18724bcc0f912e1 0xa4007497b894a) (w 0x25fe294855292fb 0x11da4c0c36d08fd 0xa44306498386ca 0x14a42aa498588ce)) (q (w 0x262625f861c930f 0x18724c5c07f017d 0x24942b4498d898e 0x263e10685b4924b) (w 0x18ea4c8c4630931 0x1d3a4c9c5a105d6 0x14d4431c3bf10c6 0x262e04b898a932b))))) (q (q (q (q (w 0x4ca16bc2d70621 0x265e2638311811e 0x123a4ccc1550ef5 0x9341a6499b81de) (w 0x267e2128552933b 0x24fa4d0c5290f7d 0x644151493f85fe 0x2696262861c9347)) (q (w 0x24524d3c46308f5 0x130430e491580d2 0x26ae2f8857e9353 0x16e432649ad891e) (w 0xca419681ea935f 0x2c00481148653 0x26c614482a0822b 0x26ce23485370929))) (q (q (w 0x1864087846b0935 0x26de087800e936b 0x26e603480630f09 0xbde17b830503d5) (w 0x1b1a390c7710e41 0x160a4ddc5c30b8a 0x6742c249bd8be2 0x270601f8130937f)) (q (w 0x270e09980210545 0x19324e2c5eb0afd 0x4240d949c78c42 0x272615d82bd044a) (w 0xafa4e5c0850265 0xa824e6c19501de 0x26f424749cf8c0a 0x274e250899093a3)))) (q (q (q (w 0x15ba4eac021054d 0x89c44a49d78b3a 0x27662dc89c6912b 0xea24edc609053d) (w 0x182415149dd86a6 0x1a86350800693bf 0x123a4f0c0670751 0x112406249e386ee)) (q (w 0x279e1bb858493cb 0x22624f4c2d5066d 0x8ac15f4899866a 0x27a44f5c2890582) (w 0x252415149e98582 0x27b629e885c9293 0x6544f7c3130571 0x27ce2dc85e093e3))) (q (q (w 0x1e224fac5b70cb1 0xb024fbc24f049a 0x187c32249f99132 0x27a415049fb8b3a) (w 0x185c4fc49e98512 0x27f62dc89e693f3 0x2f24ffc4470769 0xaea500c03f008a)) (q (w 0x16e42c24a038092 0x1de62148778940b 0x11ea503c51108f1 0x9443fc4a098046) (w 0x18843274a0b8f06 0x283e2cf88e6941b 0x28462cd8597100d 0x45e144828d022d))))))) (q (q (q (q (q (q (w 0x12721f2c02707c9 0x184c160449d8952 0x25ee308897a9427 0x262a50ac4a7134d) (w 0x14bc1fc498b82be 0x27f62c589fc87f3 0x1a34ec69d000d 0x1a6c00346938d26)) (q (w 0x1a6e37781e2800f 0x78a377c6f103c5 0x1c1c14341e38dea 0x1bc639783be850f) (w 0xefa37ac731077d 0x1cdc1df47078e6a 0xefe39c83be8e5f 0x18aa230c74308c1))) (q (q (w 0x1ddc31547318ee6 0x18ae3ba862a8e6b 0x1a6a389c76f0e25 0x1dbc378469b8ede) (w 0x1ade3b886b68de3 0x1d1a370c7710dc1 0x1dc43ad47378ee2 0x1a4e3b886928e73)) (q (w 0x1bd2377c7710ddd 0x1db435446f58ee2 0x1ae63b686b88d53 0x1bb2371c76d0dc5) (w 0x1db439146ed8eda 0x1cae3b6872a8e47 0x1c02372c7690dc9 0x1da400347018ed2)))) (q (q (q (w 0x78e3b481e2800f 0x1aaa383c7690e0d 0x1d5435e46ab8eaa 0x1b463aa86d08d7b) (w 0x1c9236dc7550db5 0x1d5439f47258eaa 0x1d0e3aa874a8e7f 0x1a723a3c7550ea5)) (q (w 0x1d54397469d8eaa 0x1c6e38e871a8e5f 0x1ab2374c71d0dd1 0x1c7435f46ad8e3a) (w 0x1c4638e87108d7f 0x1c1236ec71d0db9 0x275c32047058e3a 0x11fc23d84ed0c0e))) (q (q (w 0x14e429f83c68e3b 0x61c14682a28e97 0x1d5644c888a8ea7 0x117c3adc3790d2d) (w 0xd2a3b4c48d0922 0x424007476d84a6 0xa240c282a28edf 0x165421485e48ee3)) (q (w 0x1dd61a9847c8ee7 0x2f23bbc15311e9 0x234a50bc2270462 0xea250cc45b08b2) (w 0x67c46a4a1b884a 0x9840f54a1d8332 0x3c434b426184d6 0x287e189835084d7))))) (q (q (q (q (w 0xefa452c5251149 0x1792510c4190842 0x71a442c559110a 0x155a511c1230556) (w 0x93c1a64a258c96 0x28a600386c4944f 0x46c1574a2b8206 0x1cbc3b085a8945b)) (q (w 0x28c614282ae945f 0x13bc2394a3381e2 0x13bc2928554946b 0x1eb419787be946f) (w 0x28ee2a083c69473 0x1c3251ec5f5055d 0x28fe178870d83c6 0x160a520c0070d75))) (q (q (w 0xe144244a43833a 0x146628c886e9093 0x21be2ef89fb0c99 0xac24fdc5ef0559) (w 0x10842ac4a458336 0x9ae07a826a948f 0x177a524c0690245 0x5943bd4a4b8b72)) (q (w 0x293e27b8558949b 0x294634d870905d9 0xcbc3414a538596 0x78c38b4a5586a2) (w 0x29661638a57864a 0x294e3208a530c71 0x18f252dc4a308f1 0x185432c4a5d8c4a)))) (q (q (q (w 0x26de08889b694bf 0x298610a82170c9d 0x298e10a82170ca5 0x85410989fb14c1) (w 0x299634d86fa93f7 0x1bc439d4a6784b2 0xa0c18f82ac8e77 0x254e0b9895294d3)) (q (w 0x160a535c22f05f5 0x84c1594a6d8be6 0x8541564a6f842a 0x29ce0f8864094e3) (w 0x1c0a53ac2e114b9 0x29040764a778e4a 0x29e601b85829483 0xfd453dc3fb0afd))) (q (q (w 0x29fe18189b094fb 0x1bfa53cc03514f1 0xc4c1564a818d2e 0x1d2406e85029507) (w 0x2a1639987070d2e 0x296a543c3230c9d 0x18a43284a5b88c6 0x1fe2545c3171513)) (q (w 0x20ba546c65d0cc2 0x2a3654687ff0cee 0x20b43fe866b1065 0x118c23e4a8d951a) (w 0x2a4616e8348951f 0x1932549c069074d 0x2a56295855707e6 0x290254bc3170691)))))) (q (q (q (q (q (w 0x109c1d44a998196 0x2a7602a895e9537 0x29ca54fc0190389 0x18641604a7383ea) (w 0x2a8e290883c9543 0x125a552c3130ca1 0x3bc553c3710a42 0x2aae29586509553)) (q (w 0x210a556c6290c9d 0x24aa557c3cb079e 0xba446a4ab183fe 0x2ad6311863c9567) (w 0x1bda54bc2e1152d 0xd2a55bc2370486 0x1c5c1934ab9863a 0x2aee30086588e2f))) (q (q (w 0x1b1a55ec463093d 0x11642394abf9516 0x18be31786449583 0x26c2466c8cd055d) (w 0x6740e24ac38602 0x2b1e22a8472958b 0x2b260778371092d 0x2b2e21b8441078d)) (q (w 0x1cba566c3530749 0x1cca567c52b0a4a 0x28d2568c52b0a4a 0x13dc2aa4a3588b2) (w 0x2b56211855895a7 0x98e136826303d5 0x127a136c6050545 0x1fb256bc0ef06e2)))) (q (q (q (w 0xc041534ad989ee 0x2b761c283c695b7 0x233256fc2e90699 0x8c1d648cd8636) (w 0x6740e14ae1876a 0xe24088849695c7 0x2b9e04d814a95cb 0x2a6a574c9410541)) (q (w 0xfd42ab4a9b80ca 0x48a575c4150746 0xe740914aed80ae 0x29ee1ba8a7a95df) (w 0xe0a53eca7d0aad 0x1c943b04af18072 0x6c579c5a706b6 0x68c1564af583fe))) (q (q (w 0x69c1584af78632 0x1bcc34e826b15f3 0xfbc2bf4afb8dee 0x29f653e8afd87e6) (w 0x20603a8081001d 0x2bfe062801f0185 0x1252124c2490699 0xb9c31d4b018a82)) (q (w 0x2c16205838e9607 0x155a494c69b1251 0x16ac3224b07884e 0x2c2e18d83489613) (w 0x654586c0ef0571 0x2c462048392961f 0x4b2589c07b001d 0x27c43274b15821a))))) (q (q (q (q (w 0x2c66020838e962f 0x2c6e24c849b0a76 0x4ba58ec59d0ae1 0x126258fc2bf007e) (w 0x1fc0994b21821a 0x2c96204838e9647 0x2c9e2dd83750afd 0x1f1a594c5b90ca5)) (q (w 0xf40994b2b8b1e 0x277c2b64b2d825a 0x2cc62fd856c965f 0x20d2599c46508f9) (w 0xae40ca89bd937a 0x2cd6426831301de 0x2cde1bb858f107a 0x11f259cc5950f99))) (q (q (w 0x181430586450ace 0x118c24d45678542 0x2cf61b2847e9677 0xa243098a031425) (w 0x2cfe02481b29407 0x169a5a0c049001d 0x16fc3264b438846 0x3cc07b86a0968b)) (q (w 0x1ccc1df8769168f 0xffe1fc83fe8ed3 0x11da5a4c5bf06e6 0x12bc30e4b4b86a6) (w 0x260e25a8982895f 0x222259ec4b51679 0x8940d94b4d8942 0x2d461848932969f)))) (q (q (q (w 0x2d4e27885230aa9 0xd325aac4f911e9 0x25f25abc2e914e6 0x2d6615382a1051a) (w 0x11e248bc9170c9d 0xd9c23f4b5b8972 0x1cc60f1873096bb 0x21525afc187054d)) (q (w 0x82c0c94b61813a 0x2d9628e864496c7 0x15c25b3c6e302f5 0x7c0954b6986ca) (w 0x102424d401f8296 0xf8423d4b6b8932 0x9341a543e188f2 0x2dbe2db857e96db))) (q (q (w 0x214243ac62110e9 0x143c23f4b718636 0x1254025849896e7 0x2dde1c5849696eb) (w 0x48a5bcc5ab0ad5 0x6744674b7b80ca 0x2df62948874919f 0x2dfe23184a7111d)) (q (w 0x2cf25c0c437076d 0x10fc2b04b838a26 0x10fc1b083ae970b 0x2e262dc8a0c970f) (w 0xf1a5c5c30116bd 0x11e2439c49d10e6 0x42c5bb4b8d88ce 0x2e1c4394b778a76)))))))) (q (q (q (q (q (q (q (w 0x21ce03d810b0712 0x22c25c3c20f0b69 0x1440954b8f88ce 0x2e4e18d83469723) (w 0x13ae29c863109d5 0xaba29cc2e9121d 0x2e5613e890f8636 0x10a42f14b9781f2)) (q (w 0x11a45ba4b9984a6 0x2e7612785e29737 0x12525cfc0970281 0x5840a24ba1871e) (w 0x2e9627b84729747 0x1262444c4a71111 0x181c2b44ba788d2 0x15b45b185689753))) (q (q (w 0x111c1db4b638c0e 0x2eb603d81309757 0x179258fc109163d 0x160a5d7c6450b3a) (w 0xcbc15c4bb1832a 0x2ed604783b69767 0x26225dbc51108ed 0x182415f4bb98c26)) (q (w 0x264630c89909777 0x18725dec5210ac1 0x2f062638bbf8c26 0x130c5e1c08f0261) (w 0x2f1e0c388dc978b 0x50a5e4c8590561 0x23525e5c5150136 0x2bdc15883150196)))) (q (q (q (w 0xa2c14f4bcd855a 0x96c4404bcf830e 0xf5c26983be9103 0xc7c19086c697a3) (w 0x160c10e81a897a7 0xf441d14bd58afe 0x2f5e2cf841f0c72 0x2f661d3811f0aad)) (q (w 0x1e3a593c58b164d 0xbf43174bdb82a6 0x39c350462f83d6 0x13dc4a24bdd81be) (w 0x10d421f83c697bf 0x39428e8812887f 0x643508bd097c3 0x2f8e14e863d0c76))) (q (q (w 0x2c0630a84691601 0x13225f2c2eb0c79 0x2f9e094812d0116 0x2fa608684ad092d) (w 0x18ec1eb81fb1251 0x29140bd4beb8c7a 0x1bcc34e86e301fa 0x136c39a4bed8dee)) (q (w 0x15ec2fb883f17ba 0x7ec3204bef88ae 0xefc37b84fb17e3 0x39c06f8bdd0d3a) (w 0x136c1fa8bef053a 0x115c4b3857b0bee 0xb9c3984bef907e 0x17dc26d8bef05ca))))) (q (q (q (q (w 0x20fc4b384570af6 0x8cc20785ce8e63 0xbac5f8829c97df 0xac401c848e97e7) (w 0x14f45f44bf581fa 0x21ae435848c97d3 0x22c25fbc60b0545 0x19125fcc4630946)) (q (w 0xd34276859d05ba 0x10ac0aa85590bca 0xf4c1d14bfb84a6 0x1964301849e97fb) (w 0x188429489ae97ff 0x1884294864c9803 0x30162d3863a9807 0x22c2603c2f5179d))) (q (q (w 0x1e40944c09897a 0x16dc2ef4c0b8212 0x303e1b2847c981b 0xefa608c0f91791) (w 0x130c1884c138e36 0x4a404784c88623 0x13b45844c15825a 0x13d45234b0988e6)) (q (w 0x30661e68502982f 0x237a478c52911e1 0x306e54a83ef0bda 0x307623184a1140d) (w 0x2e1a60fc51308f1 0x12f45c74b8787d2 0x2e8e1808ba29843 0x21ca5e5c1671795)))) (q (q (q (w 0x92c56f48738962 0x2d262978b489847 0x114622983c108a1 0x20d2229c4fb155d) (w 0x105c5a44aaf8a52 0x13bc27a83be9693 0x2cae2c88b2a984b 0x23464dc88d10f31)) (q (w 0x7124dcc4571069 0x20fa613c19f00aa 0x1cfc3b04c2981f2 0x117c079848e9857) (w 0xb241564c2d86ee 0x24ec2c04c2f858e 0x30c610b82151277 0x1dd2619c3770afd))) (q (q (w 0x1dd624583a308aa 0x18b4306c6170c19 0x30de01a8584986b 0x1a841bc85b9091e) (w 0x30e62f88b49077e 0x123261dc0310351 0x6bc0eb4c3d81e6 0xdf44694c3f80f2)) (q (w 0x1bd43a785329883 0xefc27984729887 0x311e350868f188b 0x312607d82850561) (w 0x312e27d892708e5 0x11cc31e801b1565 0x1a4435a80e89567 0x23ac1f883a6989b)))))) (q (q (q (q (q (w 0x7bc0be4c4f86e6 0x314e36f817c98a3 0x4ca62ac1070259 0x1ed262bc4b902de) (w 0x1d4c0074c599342 0x10ac213880698b7 0x3ec07e8c4c98bb 0x8742f14c5f81f2)) (q (w 0x17b45a24c618426 0x178c0fa8a2e968b 0x13642304c638bbe 0x1366174863c88c3) (w 0x402124c14f0491 0x319615782ad006a 0x319e024804d092d 0x31a601e8041092d))) (q (q (w 0x31ae313852d0c99 0x1b1a636c8570c9d 0xf1a637c52d0a5e 0x11f2638c4450876) (w 0xf342aa4c738c0e 0x16ac2f44c758aae 0x31e6077848c98ef 0x306463dc7070e91)) (q (w 0x31fe270854698fb 0x2c012813b0291 0x82c10085e88293 0x320634886a48403) (w 0x1bb40d44c8380de 0x10942f146ed8de6 0xd3418a8ab6990b 0xdcc1d14c878692)))) (q (q (q (w 0x10944734c89882a 0x32362f985809917 0x32460ce8c8f8562 0x324e0d1832111c5) (w 0x11ac30c810f0931 0x275e30489d6992b 0x1e6264bc087001d 0x4aa3bcc7a10ef2)) (q (w 0x264264cc10b18d2 0x1d1427e4991821a 0x135e26b8c9b8de2 0x253614e80191299) (w 0x238a64ec401071d 0x2f4c3638a0d043a 0xbac17184fb09e6 0x19341f885de993f))) (q (q (w 0x78c38b4ca18b7e 0x328e0658c4c8e2f 0x329629385230e65 0xae43aa81ab11d1) (w 0x329e44c865891d3 0x11fa654c35511a5 0xd9e1b38cab897a 0x32b613e80f9055d)) (q (w 0xafa657cc591079 0x15e41564cb1821a 0x32d629489b89967 0x12ba65bc19d11c5) (w 0x168436344af8c22 0x32ee0ce81c69973 0xaf265ec2e30ded 0xaca59fc2bb167e))))) (q (q (q (q (w 0xddc1d14cbf8c96 0x330e03181c69983 0x331615885f51241 0x1232492c9250ad5) (w 0x1244e04cc781f6 0x332608681309383 0x233629480f91199 0xab2665c15f0255)) (q (w 0x28f44904ccd92b2 0x12241594ccf81f2 0x334e047812899a3 0x335616f82e50df1) (w 0x2b4266bc3311069 0x54c1a54cd98d2e 0x67453688c099b7 0xe0c350872c99bb))) (q (q (w 0x21fe349887e8e5b 0x1b24dec3771379 0x3f44e84c819902 0x7dc1a649d18702) (w 0x338637186f299bf 0x338e31184f30c71 0x29b60ce8a6d0559 0x27be07789ef0661)) (q (w 0x3332672c5ff053d 0x1a40e44ce78a42 0x126c58c812a99d3 0x33ae06f86949633) (w 0x3332586c3131619 0x67418d8cdd19a2 0x33b6026838e99a3 0xd32677c5bd0d8d)))) (q (q (q (w 0x188431d4cf18536 0x162c5ec849099e7 0x194a5ecc42506ee 0xc6c5c44cf58636) (w 0x33e627889ba99ef 0x30ca4fec19d13f9 0xe3a67dc8350be2 0x36c57d4047808e)) (q (w 0x2cda67fc0e119fb 0x36c4694b378a52 0x340e13f829c9a03 0x299a682c2830559) (w 0x170c3264a6994d2 0x6c54c4d078a56 0x1a84393835c9a13 0x34362798ac09a17))) (q (q (w 0x156239dc73b0865 0x343e20e83a907a2 0x95c02f80571501 0x344618b8aac9503) (w 0x2d161f78b450915 0xea2661c2191985 0x11242b04d1380d2 0x1bcc0cd86969a2b)) (q (w 0x346612783469a2f 0x346e31184d30c71 0x288268ec11b107d 0x347e2aa855709e2) (w 0x348631282e30c75 0x1b1a691c3cf0b51 0x16845e94d2583e2 0x34a612583469a4f))))))) (q (q (q (q (q (q (w 0x7d42ef4d2b85d2 0x1bca697c5e31a5b 0x54c47b46a98d52 0x34ce27a85589a63) (w 0x3e401980311989 0x34d61e685e4998b 0x167c31c83cd0bbd 0xfc41fa83a29a6f)) (q (w 0x177a69dc3531a73 0x1bda69eca210b3e 0x214269fc31d062e 0x115c6254d41938a) (w 0x35162f585809a87 0x31226a3c5b9135e 0x6744de4d49833a 0x2b5627c8ad49a97))) (q (q (w 0x1a5a6a6c2210bc5 0xc543794d4f81fa 0x354e5b386f29aa3 0x16026aac1a713a1) (w 0xa726abc2190442 0x6e61a388e30372 0x1792514ca2918c9 0x5840964c6583fe)) (q (w 0x356e305849e9ab3 0x1a5a5b6c15516d9 0xe40e34d5d81ce 0xfec1f885e29abf) (w 0x358e01b8ca29ac3 0x359622b883f0916 0x123a6b3c01d0391 0x35ae41f8d6987ea)))) (q (q (q (w 0x86416381f70ded 0xd340e381c90d3a 0x46c08e80f70696 0x48466f817c9adb) (w 0x11ca66fc1c70386 0xf3c5e88d6f8d1e 0x337c2be88670bc2 0xe0434e86a10dce)) (q (w 0x35b441f848f1ac2 0x93c06e80e308ae 0x1a841c0848e9ae3 0x167c2f24d73968e) (w 0x134c5604d7588a6 0x35de39383bf06b6 0xe040e3802f12cd 0xb241a34d79833e))) (q (q (w 0x35aa143c287059a 0xb3439983490236 0x29d417085f709e6 0x1a7434b86f70c4a) (w 0xb3606e80e308ae 0x3116393835b1889 0x122c6b5c3f7138d 0x1d242804d7b8a5e)) (q (w 0xef428047078e0e 0x35fe10c81c29afb 0x1a8424780551abd 0x13cc55a4d5f968e) (w 0xfbc27787329b03 0x155c2458c750aaa 0x14541e34d8388ae 0x19e43f44d858a12))))) (q (q (q (q (w 0xc343d789b11b0f 0xe40e24d898a46 0x3dc02a848f1b17 0x363e38a83249b1b) (w 0x20ba6c8c7450a01 0x1eda6c9c8290cea 0x364e6c98d958cbe 0x365e3f5865d0fdd)) (q (w 0x1d64602c6251809 0x13cc37886c71b33 0x3676312863a9b37 0x1a745458ab71ad9) (w 0xd126cfc0f301ee 0x77c0ee81f7064e 0x18f21a2cc5102fa 0xb34170862509f6))) (q (q (w 0x90c55b8d930f7a 0x7140e481990af6 0x360c6b88d9f068a 0x1c5437383770f5e) (w 0x474349869d0d2e 0x3e414980e30236 0x122c41f80f701e6 0x19e43db42cd88ae)) (q (w 0x28e418083509b07 0x368653f87ac9b3f 0x1fa26d1c173054d 0x29341a84da58cda) (w 0x84c11a80a1016a 0xc046d181c50392 0xf4c1ea88ed1472 0x311c27d84730796)))) (q (q (q (w 0xddc1be8da10f7a 0x46c08e86930d62 0x3cc07b82cd01c6 0x115c41f848b01f2) (w 0x2a4c1f883be859b 0x12240798b470d1e 0x2ab42bc85f68d63 0x366c6c845798592)) (q (w 0x16e46314d918de2 0x30161708c049b37 0x35c46b68ab70486 0x1a5c65285010f5e) (w 0x1a7434887450ec2 0xa4c07b80e301ba 0x47423883a509a6 0x15e41a445018912))) (q (q (w 0x2adc0e283170c52 0x14cc3d78d6d18a2 0x14041dc84f50af3 0x1d3c08d82cd09a6) (w 0x1a4c34e86e708ae 0x3dc071811d01ba 0x93c21945018526 0x1ebc1a281c9049a)) (q (w 0x1a3c1de852d1526 0x1a5c24486b1194a 0x1a74373873d0e2a 0xa4c07c80f70d26) (w 0x1d3c08d8578868b 0x474349869d0dce 0xf2c2ac829301ee 0x11cc1a283b90776)))))) (q (q (q (q (q (w 0x38c16684570a02 0xd1608e811b01ba 0x722219c1690f6d 0x10cc6cf82351b46) (w 0x134c1df852f0602 0x7ec0fb863e8a03 0x367c11a81c902fa 0x14b46c487bd0866)) (q (w 0x140423986b109b6 0x3e41498457194a 0x1ef2219c33b01ee 0xf4c23945019b42) (w 0x14cc28084fb11da 0x14061dd83b908ae 0x309423983cb0ab1 0xd1421983b90a02))) (q (q (w 0x1a8434b874f0dce 0xb3422b86930d3a 0x3dc07c80dd01c6 0x36321a2c11d0236) (w 0x1ba46af86a118a2 0x18a42be864e8867 0x314455b8341038a 0x19241a345018dce)) (q (w 0x15ec0be85f703ee 0x14040e381c9050e 0x48c1c0869d0dce 0xb242fb4501891e) (w 0x18a455683490aee 0x15e61218ab71a7e 0x1924358c57b0bed 0xd2c66f82870c93)))) (q (q (q (w 0x48434e86e70af2 0x1ebc143c50100aa 0x37421987570a66 0x123c1fa829301c6) (w 0xb342698457068a 0xb3424783f5184a 0x38c06e83450866 0x1eba280c4570526)) (q (w 0x134c299850119a2 0x1d5c166848f07ea 0x38c06e83450866 0x193a280c4570526) (w 0x309428045798636 0xa4c07180dd0866 0x115c1a2848f07ea 0x18ac2fb4501859a))) (q (q (w 0xeec1bb8d7699bf 0xa1c2474d5f8a66 0x357c22b80e301ba 0x10cc3ab848f07ea) (w 0xa1e22b80e301ba 0x1ebc1438cd11abd 0x1d5c166848f07ea 0x38c06e83450866)) (q (w 0x1962143c4570526 0x7c40e44c0d981a 0x357e31282ed03ee 0x1c2638483810d21) (w 0x1a46b6c3cb06b5 0x1ebc0a981230ab2 0xd142198727050e 0x11cc14980e301ba))))) (q (q (q (q (w 0x1eb2143c4570a02 0x3632280c3011362 0x32324a9cbf512a6 0x67415982b10c96) (w 0x134c646c5330a02 0x10cc3ab848f07ea 0x38c06e84570526 0xd6c1dd8c8c9ae3)) (q (w 0x1d5c393848f07ea 0x115c23982930866 0x3742478d7106ee 0x71a646c45701c6) (w 0x1fb26b8c1c518a2 0x26c43f78d898cc2 0x8841924d8d8602 0xac42f982830b02))) (q (q (w 0x1a4c38a819d0566 0xcec1808d8d12a6 0x19040908d5e92a7 0xf4c4a985590c72) (w 0x123c1ad87090796 0xcec14984330e4e 0x1c241aa83be8e13 0x14a42918c2508e6)) (q (w 0xfd42198287191a 0x38c06e8345091e 0x1ea41498457059a 0xb362be82b2850f) (w 0x94c2f2434598da 0x1c262f78c4a8867 0x1c3c17681dd0649 0x254e349869d0e2a)))) (q (q (q (w 0x1eaa386c70d05dd 0xa1e1438c6d81ca 0x14bc3108d43077d 0xf2c3474c8d8a5a) (w 0x36360a985589abf 0x1e7c3d3865f0f49 0x1a7e34f80fe9b3f 0x368610c817d0385)) (q (w 0x13cc36382e11b21 0x36761708d9c9b23 0x1ce639c8c050ddd 0x234a602c37d1b21) (w 0x10ba6d1c35906e6 0x16a42ef4da784a2 0x36943f74da9848e 0x1f7a6d2c3011362))) (q (q (w 0x36966d287d90cda 0x36ae3fe88970fc1 0x359a6d6c8970fdd 0xcbc15e4d67802e) (w 0x351c4f88b289b5f 0x187c55282bc9b63 0xca415e4aa58bf2 0xfdc6d485e29b67)) (q (w 0x2a7e0098a9e9b53 0x36d600980190391 0x32c6da869f156d 0x2a2c6688695006e) (w 0xdc06582870f5e 0x1a7e41f84570916 0x229a6dbc65f0fd1 0x36b46db8db98512))))))))) (q (q (q (q (q (q (q (q (w 0x1fb46dc88329b6f 0x36ec27d8c049b77 0x93c12181951b6e 0x646da81c5046e) (w 0x20fc0778d650026 0x2b12602c4570916 0x35946dbc0130032 0x1a7c3d78c051b7b)) (q (w 0x36e46cb469f850e 0x36ec12780ef1b5a 0x6746c34d9781de 0x26c43f64a7f94fe) (w 0x15f44e34d878602 0x4c00c81c51b0e 0x115c24582931aca 0x20f43de4dbb850e))) (q (q (w 0x71453f8dbb0556 0xa1c6b280130032 0x1a7e149869f107e 0x1e3a11cc2390de5) (w 0x6c6b14a7f850e 0x115c41f84730916 0x1a7c1498dbb850e 0x36fe0738cea8d3f)) (q (w 0x1bcc55b82e51725 0x1eaa6e0c6970d3a 0x189c1df469f8d3e 0x370e329865107ee) (w 0x33aa6e2c1f50391 0x20fc22b848b006e 0xddc4384ceb81ce 0x3702438c89f025a)))) (q (q (q (w 0x21c454588ef032e 0x115c245803701de 0x1a7c06f80e7107e 0xa1c53f869f1b7e) (w 0x20fc22b848b006e 0x227e2e0865290e3 0x2a226e0c0b91901 0x5d44274a89863e)) (q (w 0x7c4571484f84fa 0x2a24427829d05de 0x1a5c3858ceb04fa 0xdc14380e701be) (w 0x18d441f84570916 0x21c634f88710676 0x20f417583210de5 0x213c14e87bd1b8f))) (q (q (w 0x3ec07386971512 0x21c434f8ceb04fa 0x115c41f848b006e 0x36ac3ea469f850e) (w 0x1b0441b86f490e3 0x11cc51a84f501fe 0x122c01b8d650036 0x36f441f80cb08ae)) (q (w 0x194234fc69f050e 0x70a6d5c629058e 0xc6c15582ef03e2 0x213c14e8dc7196e) (w 0x39c34b870b1512 0x1a7c675827d01f6 0x115c2458037050e 0x361c3ee469f907e))))) (q (q (q (q (w 0x36be30b8dae9b0f 0x1784036842d0171 0x185c16140b9838e 0x91c11d86f29b7b) (w 0x37261eb85a89b8f 0x372e27d84f30e65 0x15c211cc2450471 0x32040e242458b56)) (q (w 0x1a5c37982390426 0x340e1718d029b9b 0x9626bec3b91af9 0x177a216c42d016a) (w 0x71a216c42d1b4e 0x37340e14da79b82 0x15ec0e14dc1943a 0xbbc39a81f10bee))) (q (q (w 0x1a5c3858dc105d6 0x1cd61438cea85df 0xdc6e7c0cb0d29 0x374641f84570916) (w 0x1dfc261816d1165 0x30143ec87930fae 0x6c6da8473049a 0x1a7c14383771ba2)) (q (w 0x20fc22b848b01de 0x177c12c48b38e6a 0x36943d74c05816a 0x1cd645987350d3e) (w 0x2f320ddc1bb0751 0x35f46b748b3833a 0x371c0e14bcd8772 0x65c0e14d6f985e)))) (q (q (q (w 0x1a843a68bcc9afb 0x2e604a80b8979b 0x36961ec83cd1b4d 0x1d0410d82210172) (w 0x1a9c34b86af0d42 0x15dc05c4dc78d26 0x2841688da50bee 0x1a843a08dc717da)) (q (w 0x1a9c34b86b30d5e 0x10b205cc19d0d26 0xf346024095812a 0x17dc2bb809507b2) (w 0x6fc5f680a105a2 0x1d046e480b91862 0x1acc35786a10ec6 0x1b5c0ad819d0dfe))) (q (q (w 0x87c05040958d2e 0x17dc2bb85de8143 0x2fb405a82d104b2 0xf546d38c31037e) (w 0x11cc34783cb07a6 0x5d4459815b012a 0x67437f86d704fa 0x115c5e68cb70142)) (q (w 0x373204ac6970d66 0x70c14e81f1185e 0x25613e819d012a 0x11cc050c3d30c81) (w 0x2d634b8dcb188e 0x2e622b829b06fa 0xa7417182eb1b81 0xddc04a827d0172)))))) (q (q (q (q (q (w 0x3f407d828701ce 0xab416885f6812b 0x122c04a8d648173 0x1cd441f828708ae) (w 0x56e2f78638812b 0x25639a8db70129 0xdc5ee88371849 0x6fe41f84570916)) (q (w 0x39c34783cb0aa5 0xdc0df84730196 0x26e441f84570916 0x19743ed41bf812a) (w 0x365a10fc7df0fba 0x93c0ca821f033a 0x4c00c81c9038a 0x1a7c143883f1aca))) (q (q (w 0x87e0df809509ee 0x1f7a216c6611b59 0x21c46c3842d0cc2 0x4c00c81c5033a) (w 0x87c0df82871aca 0x25634f809509ee 0x25604a81bf1b75 0x6fe32f865d1045)) (q (w 0xd6a10fc65d0f71 0xde46d1442d874e 0x87c3de469f86aa 0x19d462c88288d5f) (w 0x12043578833105e 0xcc6c546b3812a 0xd401781c48dff 0x56237fc6ff091e)))) (q (q (q (w 0x34fc1a38349049a 0x1eda39ac1750536 0x1acc04a85290cea 0x1792359c7bd0f72) (w 0xf5c69a474187a6 0x197c3df48718e0e 0x21c25e6c7b71167 0x1ef2438cd6109a6)) (q (w 0x1d041df4bcd979a 0xf4c51747419442 0xa6c1a6854f0bca 0x1d045ee86ff02ea) (w 0x148c22b824f1ac2 0xd3414d86fe980b 0x11cc612854d17ba 0x115c1278d61180a))) (q (q (w 0x28bc1728346980b 0x2e742f2864b07a6 0x1bfa69ac24f1ac2 0x1cbc36e8bdd0e6a) (w 0x14b469a83cb077e 0x30144388bcd08e6 0xa1c22b824f1ac2 0x20a2359c6b3012a)) (q (w 0x1cd63d786610cf2 0x20cc3fe866d104d 0x19843d74bcd8e6a 0x2f343de8c59180b) (w 0x2f3635980950902 0x1acc69acd830f5d 0x1ef45e680950a52 0x2f3607d848e8d67))))) (q (q (q (q (w 0x6741584d6586ee 0x161411085c69b07 0x35dc1bb819d196e 0x361e3b583bd0776) (w 0x362e1fa83fb137d 0x365e1df8d610b4d 0x368e37c81990b09 0x369624783fb186d)) (q (w 0x1a3c6d3c69513c5 0x17bc238863f07a6 0x115c14c86ff052e 0x35a231fc0df01ce) (w 0x1bfc34b8dcb0d2a 0x35a606f80e708ae 0x115c14c863f08e6 0x19041e98d968533))) (q (q (w 0x29d455b8d8117e6 0x369a31fc76305ce 0x115c6cbc0df01ce 0xa6c17182ee9b5b) (w 0xeec34a80b5091e 0x18fc6d6835b0772 0x2f7434e8727191a 0x115c14c80df01ce)) (q (w 0xfd46d240b588e2 0x28422b8c430533 0x1bfc14d88bb1b02 0x1acc22b8471016a) (w 0x169a177c287012a 0xde402c87611202 0x19041e988e70e5e 0xa6c17785270a46)))) (q (q (q (w 0x11c405a86ff02ea 0xa1c04a86b301ce 0x3fc24740b588ae 0x1c1df86c507ea) (w 0x37c073845717ba 0xde402c83a485df 0x67c1c08a048d8b 0x14cc310863b0b4e)) (q (w 0x1cbc37a87610e9e 0xa6427d84d309ee 0x35a40ba829b05de 0x2d423984d309f6) (w 0x115c3598095050e 0x1a5c6c58dca816b 0x115c13e8bf501be 0xa6c6b7429981ce))) (q (q (w 0x1a5c6c38d81033a 0x2f7464680e701be 0x281622b827d17ea 0xb8c11c8d7d0ded) (w 0x2fcc32081570536 0x14cc1e583d30ab2 0x362c3ab827d077e 0xa64239863f140a)) (q (w 0x1a7434b8c8d0da6 0xa1c06f8bdd0d22 0x2fd407386b3012a 0x2d605a845704fa) (w 0x1b9a11cc6750f71 0x35c41ad82998e4a 0x123c0178035074e 0x18fe00083f507e2))))))) (q (q (q (q (q (q (w 0x1646b88035091d 0x1cbc47386e706f2 0x27e2359c0010c7e 0x28164d18949115a) (w 0x369a6b4c0cb13c5 0x1acc6b4801b08ae 0x239c359c45706aa 0x225c3d64d698036)) (q (w 0x2d46b7c7bd0f56 0x28c607d8a309afb 0x1a8400e80170389 0x35c26c3c19d1892) (w 0x369e0cd8da58066 0x3f40cd8da5091d 0x17926d2c6e10d26 0x369c6c34dad849e))) (q (q (w 0x278c1dd8d770dd2 0x361e00d84570912 0x115c24780b518bd 0x2d404a8d870036) (w 0x1d3c6a48da49b0f 0x25422b8d870a66 0x35f46c5801b016a 0x93c4384d87812a)) (q (w 0x361c22b84731b26 0x35f466887bd012a 0x361e62f848e90e3 0x31326c5c2830bed) (w 0xa0c05c4d93953e 0x369600d8c4c8173 0x369e6248a9f01d1 0x35c26ddc1fb02f9)))) (q (q (q (w 0xfd42478035005e 0x1ad435d86f10dca 0x3706002800101d2 0x362a6e3c8ed0f79) (w 0x1b946284d8b8c4a 0x313435d86ff1af2 0xa1c05a845701d2 0xb746c046bb836e)) (q (w 0x3146432878e8dcb 0xfd431f8dcf091d 0x14043d7463f8772 0x14060db80b50f56) (w 0x6dc05a82871b25 0x14040ce8c4913a2 0x274611a83508a03 0x1b435381990ddd))) (q (q (w 0x1bfe37f81c30392 0x140368199038d 0x1a6c35586bd01d2 0x1bfc0be86df0dce) (w 0x19040aa82e90686 0x1acc1e583d30ab2 0x149c05a82871ad2 0x13dc53a80950a46)) (q (w 0x2e9400d8501036e 0x352435d400588ae 0xacc0cd8da48d57 0x36ec32046b39462) (w 0x2adc1cc82e90392 0x1cbc47386c70dc6 0x29d42918527194a 0x156419f86408dff))))) (q (q (q (q (w 0xc6437f83cb07a6 0x1462f848f0d66 0x115c27b8ba50036 0x6dc14380b5012a) (w 0x6640e140058a02 0x190417486ef02fa 0x1d1c1e986e1156e 0x2542998c430e9e)) (q (w 0x6c53a8005016a 0x115c0db850108e6 0x36ec11b81c28d67 0x35dc2bd86e90df2) (w 0x136424789e30bee 0x136c68d80cb019a 0x25435986bb0776 0x11cc00d8a75016a))) (q (q (w 0x18fc22b81b70a02 0xa1c22b84730036 0x18fe0db80b5012a 0x1ace24783f51885) (w 0xa1c05a84571946 0x6dc04a84d3000a 0x1ce436046ff89f6 0x36441fa848f01fe)) (q (w 0x36d411b8243049e 0x13ec6e086ff0006 0x25422b863f09a6 0x14040db8287016a) (w 0x6c3554003800a 0x115c00180ff88e6 0x115c62f86b28c7f 0x134c0018005016a)))) (q (q (q (w 0x18fc27d81b7012a 0x70a001c0031b6e 0x934174853917d6 0x1b418e83171a7e) (w 0x15ec2bb8d71141a 0x33424789e30bee 0x1cbc6e086bb1946 0x14b43108d430a5e)) (q (w 0x1ab43748457016a 0x2541438003191a 0x364231fc1b70a02 0x36d411b8243049e) (w 0x115c6b484730c7e 0x14b40028287016a 0x18846a180950a5e 0x33440db85010006))) (q (q (w 0xd32001c5010006 0xc6437b400582b2 0x321c1a582e90c7f 0x115c07f46ab956e) (w 0x3fe00181b71afa 0x309435f819d1b4d 0x35f4438852701fe 0x2d404a85010006)) (q (w 0x2832001c1b7050e 0x310a04ac21d0432 0x9f45fa40b597a6 0x2eaa143cbdd01ff) (w 0x305c6454501811e 0x275c32046b38ab2 0x2d7c0c382dd0546 0x1bfe23983530d77)))))) (q (q (q (q (q (w 0x1e3a39ccb8b14fd 0x1ce639c887198da 0xe9a4ebc0030f51 0x2f7434f815700a6) (w 0x35d43a088e70dba 0x3032029c0df0036 0xd3c2ff86050b3a 0x2d7c4ef82a30ade)) (q (w 0x6c359854f030e 0x149c291847306a6 0x209a1a7c52108ae 0x19b422b834f0dfe) (w 0x1bfe33587b8869f 0x2fcc4a6434f869e 0x318417186f2974b 0x3fc4718697129a))) (q (q (w 0xd441898a3904fa 0x1ef4029823514e6 0x1acc0a681190006 0x37c22b84730036) (w 0x1b7412081569757 0x18941e983bf0d8e 0x14c31e864114e6 0x115c239801b0d66)) (q (w 0x25340f7874080a7 0x9f407f829d17ba 0x90606f800308ae 0x2eac16e80530f79) (w 0x1acc2a787ab0232 0x149c29184730036 0x1ce44eb834f08ae 0x19b43db40538dfe)))) (q (q (q (w 0x16bc2b8405380a6 0x2fcc363434f8306 0x1ebc02987be8e73 0x68c2de858480a7) (w 0xeec2994bab86ee 0x19840294beb8772 0x322e6038880981b 0x14c60689a10e69)) (q (w 0x172c32c40538f5e 0x1e522e5c6050516 0x35ca606c7d301ca 0x115c3c98d6981ba) (w 0xa1e22b82869aeb 0xd2c34b80fd14dd 0x1bda6bbc3191462 0x9f45d24d7996ae))) (q (q (w 0x35f617380ff01be 0x35de6bb8a751af1 0xaa6bcca7917a9 0x2fcc5b34d91812e) (w 0xf4c2f78ca5053a 0x2d9e17386410c7a 0x1fb46c9c2e70c81 0xcfc42b4da58fa6)) (q (w 0x123a6d3cd430c82 0x2d1c09186a10066 0x36de22b815301ba 0x369a35dc6bb0fd9) (w 0x369e22b847307a6 0xd4c597c187165d 0x275c6e0c45708e6 0x37462f7829c9b9b))))) (q (q (q (q (w 0xac418c83150e61 0x2d9c3de473190b6 0x6c0018dcd0f56 0x2d9e029845708e6) (w 0x902398c27d0e61 0x90614387410686 0x23ce3d288f30f25 0x115c23983530d75)) (q (w 0xfd42478c5f14fe 0xa4c239801b1886 0x2d7a6e6c45716ce 0x136c53f863d05ba) (w 0x1f0a6e6c7bd1b9a 0x11cc1a980030d76 0xfd46c346bb88ae 0x115c239801b0526))) (q (q (w 0x1a6c18c82b29b0f 0x3a462686b50072 0x3343588c489ba7 0x136462f848f1ba6) (w 0x1aec6c38c4309b6 0xa4c5b3805314ea 0x46422b84730036 0x35da35dcdcd0f7a)) (q (w 0x14cc6d387510e8e 0xeec1dc801b18be 0x1f3c3e1845708e6 0xc35d82931b82) (w 0xa7235dcb6700a6 0x18f42f786998d32 0x36941738d778b3a 0x1aec23983530fa6)))) (q (q (q (w 0x35f23e9c45700a6 0xc3e987ab08ae 0xd1a3e9c0530d76 0x35f614e894d03de) (w 0xb7c17281a30de5 0x123c2c282ab1afa 0x115c62183f507f6 0x9f45f586970006)) (q (w 0x15ec1584d878eae 0x171a6d3c4891b4b 0xd342c281590ee6 0x35f40f781fb0556) (w 0x1dce13e829d129a 0x370616f82e50ded 0x2f144058af70ee6 0x17dc6d3848f01de))) (q (q (w 0x1b5c6c383bd09b6 0x1dac34b869d02c6 0xa1c07f827d0f4a 0x1f7441380e501be) (w 0xc3e987cf0fda 0x1aec239801b16ce 0x29fa35dc45700a6 0x1f423e9c6bb178e)) (q (w 0x1aec1448003140a 0x1f4e3e986bb178e 0x1f663cf80e50fb1 0x364c173859d0d31) (w 0xd4c47987930bde 0x1f4c22b805308e6 0x3dc1d3868e8d33 0xfd41f8848f023a)))))))) (q (q (q (q (q (q (q (w 0x2d9c34c80dd1886 0x1a6622b84730036 0x364c6ba875717d5 0x6c5b3869907a6) (w 0x1f4c029845708e6 0x35d44f18c448d33 0x1612502c4570912 0x8fc2ea834b0432)) (q (w 0x311455985a7074e 0x46c08e80f70ec6 0x394502848f168e 0x346c47984d901ba) (w 0x1a641de83bb09b6 0x115c239801b14ea 0x18f21dec7d300a6 0x1f4c3d546999ba2))) (q (q (w 0xbc392842c8fa7 0xfc40bd848f0dce 0x310c5f9829d07ea 0x18f46c082ef0bde) (w 0x1f4c6c982e707a6 0x11cc00d83bd0232 0x2d9c029800308ae 0x27fa177c6bb0552)) (q (w 0x1ef21dec4c3011e 0xc5466f42ef85de 0x334518848f1b4e 0x123a066c0e918be) (w 0xc345af40e986f2 0x14062618500885b 0x2d7c4ef86430add 0x11cc1a989d7030e)))) (q (q (q (w 0x1f2a321c2ef08ae 0x3943ed46bb8cbe 0x190c43847d38f42 0x1ae414380cc91e7) (w 0x115c652872f077e 0x1cc24ffc5230a4e 0x1df45f380ff01de 0x115c240846f0f82)) (q (w 0x5540a685490c36 0xacc01c8c4c8e63 0x1f6c2f283411462 0x123c1b883b10896) (w 0x1f5c62f877f011e 0x90410f477d8232 0x15640aa87310efa 0x27fc1e5835507a6))) (q (q (w 0x6c1a986350006 0x149c08c845708e6 0x190c47987ad0a46 0x1eaa120c05305de) (w 0x94c03547318c86 0x1df60018d61189e 0x1bca074c0fd01d1 0x123c3b982df05ca)) (q (w 0x136c2fb8da71756 0x1dac001877d1886 0xa1c3ab8beb0d2e 0x1a4436986a504fa) (w 0x6fc06f845701fe 0x37c3ab8beb0d1e 0x1eb4398828701fe 0x11cc00d82ef0482))))) (q (q (q (q (w 0x23cc08c845700a6 0x57c3bd41bf8f7e 0x5342ac842b0483 0x1324044813289b7) (w 0xd6c35983951332 0x12042378ca50e46 0x148c29385490c36 0x136c22b84730036)) (q (w 0x762359c0030f52 0x8d45f38659056e 0x17944cc808f0b6e 0xf4c60b87b10bbe) (w 0x1ea435983cb06aa 0x11cc438821f09b6 0x115c240846f0a92 0x18b429080030c36))) (q (q (w 0xbbc0298d950c2e 0x14e3df81bf0c86 0x1f120dfc0e31b6d 0xade330830d16be) (w 0x19743bd8bfb0f71 0x1ea2177c62d02be 0xc3de830d16be 0x24b2321c05309ee)) (q (w 0x1cc618686b3830e 0xfd43c789230f59 0x14c27d84d31886 0x38c6b447738f7a) (w 0x248c1fa85330eae 0x14c26984571b3e 0x1dcc3d686350c86 0xadc3de47738c86)))) (q (q (q (w 0x209c188880a856f 0x10b435d477d8f9e 0x33400983a90efa 0x1d3c3a386b7056e) (w 0x14cc27d83cd07a2 0x134c00184571886 0x22843d6811900a6 0x1f2a066c7730c86)) (q (w 0x313c3d842b7982a 0x275c188812900a2 0x186c240846f056e 0x259c07788a10006) (w 0x1dcc32180cd07ea 0xade1708348819b 0x161235bc6430f6d 0x259c07782bf032a))) (q (q (w 0x134c62183f507f6 0xa2430b805309f6 0x22644a0886c8d77 0x190c35d4773866a) (w 0x6bc45340cd819a 0x1aee32f87bc8c87 0x3363d586b7019a 0x1ade02984f70f6d)) (q (w 0x3343bec29310e1 0x1f0660287bc8eff 0x178c1638221064d 0x87c129876d069a) (w 0x1f3e0af87bd0ef6 0xe8c0778cd30f61 0x1f3c3d48381091e 0x152c00184570f82)))))) (q (q (q (q (q (w 0x2f74238871b0a9a 0x1dfc2938c25050e 0x1edc02980cd0d6e 0x1ade0b487ae819b) (w 0x1ec23e0c66d0f5d 0x1ea42388bc51a72 0x310c1fa848f01de 0x1524269800308ae)) (q (w 0x13ec066877f02c6 0x14e06686bb00a6 0x3360fc81ef016d 0x1a52029c0530f7d) (w 0x155400d80371a3a 0x20fc06584730916 0x1cc43f041f988ae 0x13dc53f87bd0cc2))) (q (q (w 0x1f5433087dc8eff 0x1dfe0fc84f70efe 0x1e4c3d287310f29 0xfbc612473194fe) (w 0x1cc40a981bf0aae 0x7e427b877f0916 0x30920dfc05308ae 0x33ac0df41f997ba)) (q (w 0x6fe0df80e500a6 0x6fc398cc290f1d 0x53460a41bf80a6 0x186c240846f0aaa) (w 0x2264474477f8a92 0x20fc077877e8f9f 0x334c1bb880a8eff 0x3bc33081610916)))) (q (q (q (w 0x1dfc27b8457107e 0x1ebc02981bf13ae 0xf2c1cb868e8eff 0x154c23980cb0036) (w 0x20fc22b848b006e 0x186c1778c148fbb 0x1ef43d484810a92 0x3bc3ee84f708de)) (q (w 0x6fc3bf8053107e 0x13dc3de41bf8006 0x1dfe0aa891a85df 0x29fc3d68b510f9d) (w 0x1eac029883f01de 0x21b631184de8fbb 0x1f7602987310fb9 0x316a321c2890c85))) (q (q (w 0x3bc09480790106 0x1eac41f88a113ae 0x1f763ee8053037e 0x1bda453c1bf0f6d) (w 0x36fa474c94d05be 0x115c245803701ca 0x1f7402988f3907e 0x5623eec0530e62)) (q (w 0x2f143d84159816e 0x275c1bb80ef1237 0x14c41f848b1142 0x115c0df88a70fba) (w 0x16f42f140538f7e 0xc6411f834a837f 0x2d1c1f783be8fbb 0x38c2ab8a3718ea))))) (q (q (q (q (w 0x3a453c5290236 0x2e2c4eb49ff81a6 0xac2502c7ab0f5e 0x742324c2af0c92) (w 0x123a53fc1ad00f2 0xe921a2c457068a 0x32a2559c3590026 0x15f46664b6786b2)) (q (w 0x115c245831b0ca6 0x38c3504b8b80a6 0x2f1c3d64bab81ba 0xc6c1a24beb93ae) (w 0x3e43c7434580a6 0x2fac5028345188b 0x32a62e0864e989f 0xde4247802f0749))) (q (q (w 0x333618887b086f3 0x11bc669c8a1182a 0x317a66fc61b0902 0x3bc66f4c5f9566) (w 0x122462f89d70a52 0x313c5f58a05068a 0x2e2c5f5434580a6 0xd163d58a05068a)) (q (w 0xd1422b83791b2d 0x1df41a243798232 0x33321bcc37913af 0x14c1bc85291142) (w 0x2816450812886f3 0x14c29483790f6d 0x2fae0fd829c86f3 0x34fc32785d7068d)))) (q (q (q (w 0x1884173863b1326 0x317e69f8a0c989f 0xc3d4837913ad 0x1a0433a87fc86f3) (w 0x333607789e293af 0xde266fca61068d 0x30e43dc4ceb88e2 0x350c18886810f62)) (q (w 0x37c07385f70f5e 0x22ec14b82e71142 0xd1402984570c42 0x1dec2148238852f) (w 0x1a7c0288089074e 0x1ef41a280df140a 0x228418887b1199a 0x14a422b8ceb052e))) (q (q (w 0x1edc1bc80530a5a 0x178214bc0530a52 0xa5c3be43118b82 0xa5e00187a9068a) (w 0x37c07386971b95 0x39c46a437988e6 0x23cc1a2469f81be 0x7ec2f24297852e)) (q (w 0x258e377896291e7 0x305261cc079001d 0x19dc4034c159142 0xe8a675c7f11016) (w 0x2d9c1df8d1d879a 0x123c55980fb0d42 0xa5c22b80ff06ee 0x14c297852d068a))))))) (q (q (q (q (q (q (w 0x192624486489567 0x27ec10d81590695 0xb9447441598636 0x1c40acc1591afa) (w 0xf341ec86d70d4a 0x1c1c34b86910d3a 0x9f418d837901ce 0x3ec297852d08e2)) (q (w 0x3fc5598649091e 0xd14001805304fa 0x2f8a1bcc29708ae 0xf6613e8621193e) (w 0x1c1e2a488a11235 0x2acc324848f01de 0xd14029845704fa 0x26e438348e9852e))) (q (q (w 0x1c1e474883f01de 0xf64474c6790f49 0x123c1bc80fb0f2e 0x14c29786491246) (w 0xa5c22b80ff04fa 0x1c1c3988549068a 0x23c5024379852e 0x248c247879f01de)) (q (w 0x14a455988050c92 0xd14029845704fa 0x2da1ecc379052e 0xa7205bc1fd03e2) (w 0x1bcc0ab80b7019a 0xfe4190831f0aae 0x13d46128dc307de 0x2de36b88eb04fa)))) (q (q (q (w 0x1c405b8c150fb1 0xa1c34b86910d4a 0x3bc07d89b901ce 0xf646148b8b107e) (w 0x186c240846f06f2 0x115c07f82930006 0x2de14b834500a6 0x33613e831b02b1)) (q (w 0x228460a8bc519d5 0x1e7c474879682b3 0x3bc0668a4b02b2 0xf541e583d3091e) (w 0x2d9c1df864900e2 0x14a4296852f191a 0xc30d848108de 0x11cc072805304fa))) (q (q (w 0x1a5c36b869d050e 0x3fc07386910d4a 0xa5c22b80b701be 0x334c3c74053868a) (w 0x35b42a9407188de 0x20fc1bb80ef00e2 0xa1c393805311d6 0x2dc072847301ce)) (q (w 0xd1422b861b0902 0xe00187a9052e 0x14e0b184c50259 0x1c62b88b870055) (w 0x2de009801b1435 0x115c41f88a70915 0x25246d989e8819b 0x7fc52841598512))))) (q (q (q (q (w 0x1eea143c22103fb 0x14844fa42978006 0xde627b8986868b 0x2f0a1eacbc70f55) (w 0x250435943d9898e 0x1926294883e87f3 0x54c4908aef0ab1 0x55449b46a581f2)) (q (w 0x1cc61e783a28e0f 0xa9a453c5b91389 0x255c0f548eb861a 0x89417d8bcf13b6) (w 0x23c48dc1d703b6 0x3ec5b34937830e 0x27d60b2835092af 0xa9a559c0831871))) (q (q (w 0x75c1128aef9282 0x61c3a98ab303b6 0x246e0c3891a9567 0x16d24e7c30d139d) (w 0x15ac10683e30cf6 0x61c4ef82a70ada 0x2e2e2ff82a2841b 0x187426586710419)) (q (w 0x120423781871716 0x3092106cab3052e 0xd844c74ab39ae6 0x14a441e4bc38ad6) (w 0x277c1d588c6978b 0x231e30e8187165e 0x231a597c59f1971 0x231e0c382a30bfe)))) (q (q (q (w 0x8325e7c0f90c91 0x316a463c297118e 0x231c48d807d010e 0x1f52106c7ab041a) (w 0xfcc2f048c7860e 0xdbc46c491b8bca 0x16b41b0857097c7 0x30e618e8cde982b)) (q (w 0xe4a188c23f0621 0x316e1d983b70802 0x278a58ec3531639 0x1a5c3a84c8d88ae) (w 0x1ec422b8ccc8ea3 0x32e65ca87ac993f 0x2efc3df80ef041a 0x1ec264fcc9f0982))) (q (q (w 0x30dc6df4c8d991a 0x3943e985b906ee 0x1ec4154820d0526 0x26a426287bf191a) (w 0x19ec3328613177e 0xa4c5ca8c0c8fa7 0xc6c07e8d7c986f 0xa4c06f8c0d04fa)) (q (w 0x6dc0298c3705ce 0x3943d34c0d841a 0x327c3e98c0d00a6 0x1ef414b8665041a) (w 0x231627b88c48fa7 0x28123e9c7d30f6d 0xc42c14a0580a2 0x1ec261bc3a5181b)))))) (q (q (q (q (q (w 0x3bc309898d13c6 0x3236072878f08ae 0x3c1f1808311b5 0x1824148856d0ad6) (w 0x158c2c143e3987e 0xddc5ef83530ada 0x1f3c0c182e70f62 0x60c1f182bf032a)) (q (w 0x26343df86630f9e 0x231414b8c8d0c26 0x3943c7820d0fa6 0x8940da43e3841a) (w 0x236e0ed81d70f9f 0x1efa462c8c50fdd 0x2e92462c8c516fa 0x1ec413e82e701d2))) (q (q (w 0x183c4c687ad01be 0x8340db8457118a 0x1f4c072878f09ee 0x1ef414b820d07c6) (w 0xf8e33f87ae81d3 0x1f4e07482970f6e 0x23162dc83771359 0x2e9627d84f30d8d)) (q (w 0x296250fc2dd143d 0x32361588c3f8432 0x1ee2074c0e90f5d 0x199c4d04c9f8cfa) (w 0x5844cb87b0999b 0x26e614b80e91372 0x33344dc89d90f4d 0xa5c0748667193e)))) (q (q (q (w 0x1562074c7bd0fa6 0x3a23e9c1510856 0xec2074c20d01ca 0x1eda4dcc05106e2) (w 0x198c3df4ccd8cf6 0x31061c08c4099a7 0x26ba66fc1a711a9 0x178a675c52d0c4e)) (q (w 0x5543b64d698856 0x18fe18a863e8edb 0xa5c07486710f6d 0x35b432d89a09adb) (w 0x1ee26bac0e9052e 0x3a414b8d878cde 0x263455787b09b2b 0x1eb43c7861308ae))) (q (q (w 0x196c3df8d6d052e 0x20fa4c6c29701d2 0x32d46b6483f9aea 0x1db412083d90f62) (w 0x20fc07782971b2a 0x1e3c4c6831b1ada 0x3a414b86730f5e 0xa5c074865b0f7e)) (q (w 0x1eda074c20d01ca 0x5dc427420d8cfe 0x1db620e83a887b3 0x36c241fc2350391) (w 0x2782427c48d01de 0xc0c3d5498d884e 0x35b60ce8bc88607 0x12326bac22f0571))))) (q (q (q (q (w 0x25843dd4d9581fa 0xda40c8856c92c3 0x367e50887c69b2f 0x369e3dc85970f51) (w 0x1ee26d8c6610f7d 0xc2c48db38cee 0x163c001496192c2 0x242e0ce890a9b6f)) (q (w 0xa6e1c5eb135d 0x16240014dcd8b22 0xc2c487cc9ba7 0x25843d74dd59b9a) (w 0x23861b088e092c3 0x24de3e289370f2d 0x155a6ebc66f0f75 0x1a746e04dd98836))) (q (q (w 0x37765e0878e9bb7 0x237a6efc31b196d 0xc6c3d64de1806e 0x115c6df848c9bc7) (w 0x12326dfc52901ca 0x14a422b8dbf1bc2 0x37760728ddc9b7f 0x28ba44fc89f1b81)) (q (w 0x37743d84de1879e 0x39c34e889e9bbb 0x1eb244fc52901be 0x115c44f85291b2a) (w 0x2584127834712c2 0x37744b08de31bba 0x19c43db87b90f52 0x227e3d58dd712ca)))) (q (q (q (w 0x3326cac0550245 0x1645b340cd8a52 0x37760b380c49baf 0x4a26f1ccb50f6d) (w 0x1644804de582be 0x379e2cc8c849203 0x378e3388de312c9 0x227a6f4c23f1b81)) (q (w 0x16ec6774de39bc6 0x110c04d83ea99df 0xfae2d883610a3e 0xa72221c1550699) (w 0x139c09d4deb82ea 0x37be02c81c69bdb 0x26426f8c073001d 0xa244d14991894e))) (q (q (w 0x27ce2c489f29be7 0x329a6fac5911975 0x17fc2e54ca78c2e 0x30c60d18c308b97) (w 0x2d12552c6051549 0xb1c4a94b4587e2 0x311e50c8c4692a7 0x159a6fbc30d110d)) (q (w 0x159e18682a70a3a 0x234a6fcc30d10f9 0x37ee20f88d380c2 0x25826f0cde10bc5) (w 0x132c5df4dfd919e 0x37fe1c383b08997 0x17e62fc86050585 0xe92700c1ff0bc1)))))))))) (q (q (q (q (w 0x37ee2cc83a31bf6 0x22b2701c58d0385 0x22b40984e059be6 0xe5444b889e9c0f) (w 0x33606687ee9c13 0x1f44150827b1b05 0xc3406680f90c92 0x227c70487b70f1e)) (q (w 0x2924406489f872a 0x33407c86490fa2 0x1e52704c96102a6 0x38243c887a7119e) (w 0x208a467c89712c2 0x20a43f4866f13fa 0x225c46788050f96 0x27a244fc89f1bc6))) (q (q (w 0x25846f1833b1c0a 0x1eb244fc89f0c26 0x1edc3df87a91bfa 0xec244fc7bb113e) (w 0x227a467c12300a2 0x4aa44fc7bb0cb6 0x19c444f4de380fe 0xe042c3489f8f76)) (q (w 0x22822c3c695006a 0x3bc4cb89650c92 0x131c44f808f025e 0x237c411464990e2) (w 0x1a542c580e88d2b 0x227c22b83770cde 0x19c44b286490f62 0x3a63dd889f085a)))) (q (q (q (w 0x1926125823f0df1 0x1e4234ac5910f95 0x16443e847cb8b22 0x284459c8d9e90e3) (w 0xc32e8870913f 0x15cc001499781d2 0x17ec30482bc9673 0xd4c1038b089b3f)) (q (w 0x367c2b4856b124a 0x1f0a103c5ab154a 0xc4c103831b0b22 0x3bc46f8b390ca6) (w 0xc34a8529091a 0x3a422b8961132e 0x15a42fd8158840f 0x123407786470b56))) (q (w 0x265c00186950a52 0x2ce610380e908ae 0x2c261a9830d1611 0x12340778aa51672) (w 0x265c00186950a52 0x81e10380e908ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,87046201079882417162092560),(3,220453289377796),(15,66498889919009148279898245),(35,113263121064079),(41,136904298406038),(56,9298239984823329423493),(64,92918531629193),(74,69827377356839),(80,563000536124137532),(90,237713202851774116047855476780),(91,508963939007668229),(92,441397847418920998),(102,76773504597268781186072601),(116,139096274690133),(127,391858251249393671),(138,117657945956485),(139,963869838073323654),(156,1126021967399051411),(164,8117549280517546090629),(172,1144049557564727446),(173,68726725247027),(220,19647332235249081842548777),(221,31435023117832311015792677),(223,508963937866612783),(229,1062957276078612647),(241,220455974060076),(252,3579087231799477575686),(254,4021678471983831351342),(256,1085498366040055973),(259,76473450430175756423979093),(262,16711688288),(269,30239925592079),(271,17114833008),(284,16980385904),(288,10805780496),(290,139104395755684),(292,292766964148019217),(304,106115355779217),(305,132504104681649),(309,1787959290313760772),(310,16845807780),(323,33551713172779043142451252),(331,136346421878869),(332,2662693),(347,562985691710447648),(348,104465886920854),(352,1107989974220185750),(358,499938595462111254),(363,9298023808193998979227),(375,138544975421525),(379,12953559214),(381,139100905971886),(382,16980091054),(385,139101174472756),(392,4685981960860726730799),(404,106115691372716),(405,140200686117036),(408,69825297276990),(418,9408965512751395758175),(423,132504305901737),(431,118761551667401),(435,990909029500002437),(444,4686035998007800537120),(478,8892344063958369771673),(479,224306412503116),(490,12282306612),(492,314454301432251563378183651334),(496,118761551708365),(497,16711950400),(498,108313439240333),(501,139101979877521),(508,100617462071465),(510,968384434159108228),(511,38387453479846891496267846),(534,16980025513),(537,4169450606598088564753),(543,123709689569481),(545,436884902009765905),(552,1080987069898621072),(553,68725181653069),(560,14757823148216879308818),(566,118207768879236),(587,999917878962077846),(590,1013428127551529110),(599,16711868617),(613,75263897376242569917685912),(619,3542193743102302847003),(620,563017029805154349),(621,725163660230271068),(629,9408852908469007302810),(640,8892344063958235553945),(652,9335025395928628043977),(668,563017031214440493),(691,16980287669),(700,572024230267854903),(707,272376430535340895293610803204),(741,77077913330979720920457388),(764,1130507972356915350),(774,9408965501757622247602),(789,14905536733288342437946),(791,1139540462862188716),(799,1819489987813892140),(801,9408663735840825065607),(804,1842034374364053553),(839,2804229396311381688324),(840,213856219611140),(841,216055242866692),(842,1008898683628757088),(843,218254266122244),(844,563000534983155748),(845,213858904293420),(846,222652312633348),(847,3136207730449156767750),(848,224851335888900),(849,945855437886111891),(850,240188176125317713932891643929),(852,145689183371308),(853,122106119759861839340838944),(854,3350793),(855,17113776240),(856,549484239281078311),(857,103366375415977),(859,15100813376),(860,3252501),(861,17114603644),(862,3318037),(863,3350805),(865,3252503),(866,3837314620635906121735),(867,3320765255823988736044),(868,15089679859869974413318),(869,3219739),(872,3318043),(877,3318049),(878,3350817),(880,3219749),(881,3252517),(882,103912238178389),(884,3350821),(886,17531416839961858464342022),(887,216057927548972),(888,213861052039244),(889,217707194990636),(890,216060075294796),(891,222105241501740),(892,224854020571180),(895,17114341488),(896,3285297),(898,3350833),(899,436899746289295377),(900,562996688169050163),(902,4575080794195117850668),(904,3350845),(905,3187007),(907,4648863265240792809516),(909,3350847),(910,7969952814326302613564),(912,3219781),(913,3252549),(914,3318085),(917,3252551),(918,25994783138088232987705348),(919,222657145061452),(920,4021858624766025973828),(921,217709342736460),(922,139096677417024),(923,3219805),(924,2535529008627396288674104045092910),(925,33853465129440271045066768),(927,3318097),(928,1010193228048634083570570797104),(929,3318109),(931,3318111),(933,140202833862860),(936,192965498683396),(937,12148088979),(938,1148518522240204950),(941,14647106647829904506884),(943,3285357),(948,232759931426677612220204130308),(950,3837359658831538847752),(951,824242854582960260),(952,100617462030469),(953,1148522920622334121),(954,544757996422807953489852440646),(955,4169401060404647960601),(956,8855337958878606925848),(958,10201243701),(959,508960090515578897),(992,17114603584),(997,756688308402987032),(999,100067437764742),(1001,508960090381033489),(1004,1008905282778824789),(1006,508942495712141344),(1050,51682885648457),(1051,53332153090127),(1052,1080963974248079414),(1053,103366241099909),(1054,69827377741886),(1055,797194311400980488),(1056,95118830076058),(1057,563009333223923780),(1058,110511187443849),(1059,12953493682),(1060,9408812373322977894601),(1061,468412847844802582),(1062,51682885574678),(1063,55313042229327945775374418),(1064,69827176570942),(1065,116011094679721),(1066,990911775527551116),(1067,67624126308374),(1068,51682885394454),(1069,34088551882774),(1070,9408839395470833500310),(1071,977347095474798616),(1072,977347096280104984),(1073,192970331111500),(1074,106113677860960),(1075,544997684701429808),(1076,977365238222078024),(1077,572017632124526614),(1078,4612109407376003186714),(1079,5131994380165357688429141639807056),(1080,1144006672785547369),(1081,1013428127148482695),(1082,572025878461554743),(1083,2875675),(1084,10805780544),(1085,32989040255012),(1086,16577429685),(1087,3172948079714691497988),(1088,106115355779241),(1089,990910679573176521),(1090,5132068656567198261872026636910624),(1091,12617949331),(1092,120960709206169),(1093,1148522370866495638),(1094,105007722922016),(1095,139102718173394),(1096,121510666346702),(1097,14832804046),(1098,105015844151461),(1099,16980041909),(1100,140200551833772),(1101,8117526769666369167529),(1102,1085473624411111560),(1103,1080973873006977129),(1104,10805780576),(1105,1013428673683046536),(1106,69825498669118),(1107,572024780225314886),(1108,118760209064072),(1109,968374537145335958),(1110,100615582834820),(1111,119861063303365),(1112,118761551708361),(1113,16980385918),(1114,508942496181854240),(1115,15167946861),(1116,118761551708293),(1117,69827377725500),(1118,124258841370820),(1119,571992890495336480),(1120,571992890495352870),(1121,869298093920936096),(1122,4685981958660562690070),(1123,1139514621653680180),(1124,124259109773476),(1125,117112150016204),(1126,4685909891719199383577),(1127,62871559102898828831039510),(1128,900803498021822473),(1129,222852783929084819268595425286),(1130,2140029502323630850052),(1131,3320792278522472734724),(1132,1135039062660972740),(1133,819748051920945286),(1134,12282405028),(1135,572010484829143110),(1136,139103389196489),(1137,34088551882790),(1138,572010484829167686),(1139,3320765255824928448516),(1140,1013416029232005144),(1141,16980025508),(1142,69827377856604),(1143,571992890495377446),(1144,4685909894469454929945),(1145,4169432579003291901989),(1146,508960090381426720),(1147,562985691710398496),(1148,140204578291884),(1149,562985691106377760),(1150,4612122903328927907865),(1151,4169292959168036388872),(1152,4169401049959085973511),(1153,4169401049959085973529),(1154,100061396803607),(1155,423386198426705945),(1156,30240126844950),(1157,391843407708102681),(1158,4685909891719534927897),(1159,571992890495352854),(1160,508960090515644448),(1161,97311141625888),(1162,4169292949822187552793),(1163,38388007008284184792236081),(1164,83015275585544),(1165,508966138500735024),(1166,130300517498972),(1167,13154230309),(1168,391858252256043033),(1169,391859901523484697),(1170,1062973768954380456),(1171,563017029805252677),(1172,4132561606655657492524),(1173,4132561614353581309996),(1174,103366375415972),(1175,12617949318),(1176,7121298999746523037841),(1177,103366375415981),(1178,16712081472),(1179,76471974546533565092659224),(1180,4169432588350818664516),(1181,495453137776599078),(1182,3837251568591855493145),(1183,106115557138606),(1184,12685058222),(1185,68725651431484),(1186,563000536661000252),(1187,136897654390896),(1188,12148162733),(1189,1747420847360221188),(1190,18135842874295424141901830),(1191,105559626096665),(1192,900799097895395409),(1193,311980235037594164794558038020),(1194,1139548159443697837),(1195,1825632291588037682010163356295174),(1196,69825297104947),(1197,436895898602676292),(1198,14351814601070975533060),(1199,247715573369208839),(1200,139094060081216),(1201,2361467000100808409132),(1202,16980582526),(1203,47834460635158),(1204,118761551708253),(1205,139103053717710),(1206,117112149426308),(1207,99516876472454),(1208,391851654179504150),(1209,124259109470341),(1210,1017930624781140102),(1211,47833453846550),(1212,391851654179504153),(1213,16711868629),(1214,108312969494662),(1215,572010485164728400),(1216,120960776315013),(1217,1013430876733325513),(1218,9224480046622218576019),(1219,572010485164728352),(1220,136905708183705),(1221,936832844864536709),(1222,3837359656632179826705),(1223,1135039063399170237),(1224,999917329071923353),(1225,563017031214342189),(1226,4649007398023202455628),(1227,9335137961174662570069),(1228,79171347292193),(1229,83018967040070),(1230,292766963879641105),(1231,508960090515800137),(1232,139644487065687),(1233,12148162693),(1234,136905708282009),(1235,118761685950660),(1236,136905708282057),(1237,60480119529542),(1238,495453139454443542),(1239,69827176570974),(1240,12617965749),(1241,9076811514592278274246),(1242,972895730301067411),(1243,118209782145156),(1244,936859236565573641),(1245,4685972943763988234284),(1246,468426044132106278),(1247,495453138313469993),(1248,972869339471618183),(1249,7969808689242353901701),(1250,67627347935302),(1251,69827377872990),(1252,74355948493304304097362073),(1253,972888031169290373),(1254,1107986125592780823),(1255,16980598965),(1256,869299194304921649),(1257,9076811516241478590614),(1258,103366240837765),(1259,132506251657280),(1260,69827377897566),(1261,124807187701924),(1262,887266306565939208),(1263,15235195044),(1264,3837283095438514528273),(1265,47834259333142),(1266,68009493737162027396350088),(1267,495453139454468134),(1268,9372053980518184034454),(1269,1107986125795221654),(1270,9408852906269715611798),(1271,6752255998341136670743),(1272,100615380787239),(1273,572023680713719856),(1274,869299194305052817),(1275,1080943079768596521),(1276,1148518522441531542),(1277,69822679752751),(1278,4685981949313774182441),(1279,85222285688964),(1280,6494006103054195196039),(1281,1121500773102297223),(1282,84122706640905),(1283,1139534415280120018),(1284,972894631594369157),(1285,8855301925678172479529),(1286,69827377872958),(1287,309519165997544756919897989124),(1288,1080973869852729385),(1289,1121500773102297238),(1290,118211795779737),(1291,7047444454062500708488),(1292,3136320334185749331972),(1293,4169432588350818648072),(1294,2140020493476518051844),(1295,869291495843684413),(1296,1837530776884428881),(1297,257510570782376071020819980296),(1298,4685972947612547407904),(1299,508942496047636512),(1300,212944427136656475319624056836),(1301,3173083187703512612868),(1302,279253416822448153),(1303,4575283472122610548780),(1304,47832917008403),(1305,34088551653395),(1306,53332421550148),(1307,572010485097603104),(1308,106115690905654),(1309,1148540514956067020),(1310,45633893752854),(1311,4575067281746565644332),(1312,378330957209452548),(1313,468428242014363689),(1314,247725470047715335),(1315,508960090381459488),(1316,328785314934104086),(1317,572019282331631696),(1318,12953329680),(1319,563003285440167968),(1320,2361457992901419450412),(1321,37782916774043436552929324),(1322,5111781310923520682971924109066400),(1323,4648867771589467684908),(1324,4648867771589669011500),(1325,120960709206217),(1326,68725651243067),(1327,9408965508355497582782),(1328,69827176046639),(1329,69825296998447),(1330,167679415926828),(1331,33852284393686771224117264),(1332,2576143337577404545406726624821264),(1333,1139542110049312935),(1334,468412848314703913),(1335,30239858483222),(1336,247725470584791078),(1337,68725651152941),(1338,68725651284027),(1339,2662705),(1340,57181181501447),(1341,468428243692281929),(1342,468428243826499616),(1343,6494042136800291659911),(1344,18610672678221916912980718385530798089),(1345,105007051849766),(1346,307037240588845604125068541956),(1347,787368252881775604444546121774),(1348,69825297080375),(1349,69825297129531),(1350,69277554966592),(1351,120960709206212),(1352,103908211408928),(1353,3837283095438648746009),(1354,572024229395554336),(1355,572025876515348512),(1356,378330957544996868),(1357,3837359656632179695633),(1358,247720521641435143),(1359,57177356419077),(1360,968378385771700374),(1361,122604070346814),(1363,972895727079120967),(1364,972895723387936791),(1365,572024229395554366),(1366,69826370846779),(1367,572010484829143113),(1368,4132561614353581310013),(1369,1967624014698792004302781861216260),(1370,68725651497020),(1371,1819489987478298665),(1372,571992890025566240),(1373,9408947493957323702462),(1374,9076798001594171441302),(1375,314465183056012789434441646124),(1376,50583642480708),(1377,12953510069),(1378,468404600568053768),(1379,116004651442244),(1380,999917878961037335),(1381,132505782591689),(1382,887266306096152584),(1383,1824027674583752780),(1384,1783495277937418316),(1385,563003286044188704),(1386,563003284902903825),(1387,9076798001593969074199),(1388,9297978721614351212598),(1389,12953493668),(1390,981902929958609095),(1391,562985690770808864),(1392,972891882211819653),(1393,468404601037856804),(1394,8191327264457543311495),(1395,990904630581133457),(1396,12148162734),(1397,3837359659931050475552),(1398,328780366661992455),(1399,12148129956),(1400,12027664488512367419431),(1401,33853944681730844303654916),(1402,4132561606656597205053),(1403,35737819299887),(1404,30239925387271),(1405,143617669132005410184198504452),(1406,57181181976655),(1407,7674638256168252850309),(1408,1148538315999994054),(1409,563017030878896181),(1410,131405062922374),(1411,436900845800652817),(1412,76473782548137974314999890),(1413,571992890830938144),(1414,100616454529047),(1415,104465885880343),(1416,122609909424262),(1417,905307647540011140),(1418,972895729294246041),(1419,6752183940748978012199),(1420,4990007617582793573218541529931926),(1421,609134509375722247366001213577),(1422,11006746693),(1423,9076770962401871995015),(1424,74357129233564152391721113),(1425,972865490711093381),(1426,122608969900166),(1427,62128984285257),(1428,69826572435518),(1429,109962438058089),(1430,118757994471559),(1431,37783101318059662709833774),(1432,16577495204),(1433,120960977641668),(1434,55312193593522814957699135),(1435,55313042283380487353983049),(1437,9076770979996407218326),(1438,123709823819977),(1439,9076653868811560534184),(1440,91819355553924),(1441,110016382146549456971333649),(1442,572019280922157135),(1443,1842020078028251140),(1444,572019280922140745),(1445,990910679573217349),(1446,123709823836373),(1447,97318054715526),(1448,12282405037),(1449,563003285842878496),(1450,4612194978516762697760),(1451,563000535318634528),(1452,108314513285254),(1453,1013430876733325465),(1454,990910679573143685),(1455,12617949353),(1456,8117549289861649940613),(1457,950367285595668612),(1458,1139548160517644476),(1459,27203967239142594794635270),(1460,129756667912356),(1461,9076770979996205965462),(1462,436884902143926289),(1463,131398619643974),(1464,572024230469181495),(1465,1013428677710028996),(1466,9076798002144061571207),(1467,8302007728900203028615),(1468,139104396001444),(1469,328780366661992465),(1470,4686035998007800373303),(1471,139102651064473),(1472,8892303534860459868296),(1473,15101239497),(1474,68010268698602297154412704),(1475,138554573168781),(1476,69827377897534),(1477,16577372324),(1478,120960776315027),(1479,118761551634579),(1480,972865490711134217),(1481,571992890830938160),(1482,571992890495377430),(1483,4685864843627626668057),(1484,4169459613796873543697),(1485,9076798003793396162695),(1486,4169459613797343305769),(1487,846764701211828357),(1488,609133602681357536394523246726),(1489,990898033041555609),(1490,37782363340203724858834988),(1491,9076798003793396162710),(1492,15839420612),(1493,224855832338438),(1494,7969898751338826875015),(1495,626473225859542464713911304240),(1496,91816201044038),(1497,1148524020133838998),(1498,7969930299079092674713),(1499,9335065929974743187652),(1500,136903493345433),(1501,1108010315185176726),(1502,8302025743848535490655),(1503,16711876791),(1504,136902688039065),(1505,76171182090801048517583012),(1506,572025878663061566),(1507,12282405033),(1508,423386197419933718),(1509,123708816703633),(1510,391858252256043027),(1511,4685909891720541560857),(1512,1837528577726980174),(1513,38386715538020300621275180),(1514,88859885105833825941127174),(1515,37783433377475084505653318),(1516,4169401061505099178009),(1517,83569393803297),(1518,224855832567814),(1519,563003285440069692),(1520,9335133486711153532953),(1521,76171182090807096301387908),(1522,563017029805056045),(1523,614085967227608350223638904977),(1524,9408852905718818726041),(1525,490925348289396781),(1526,1764713253186827332293595865694212),(1527,16108085391),(1528,563000534983090213),(1529,563000534513369133),(1530,391858251249369095),(1531,14161453220),(1532,14430150857),(1533,76473781971626089083576337),(1534,4021858626415561875526),(1535,631423777755100336306609701014),(1536,572025879736885335),(1537,572025879535558743),(1538,17114832960),(1539,106115422920873),(1540,117112082866329),(1541,824251651280019591),(1542,468428242013986823),(1543,120960574963913),(1544,423386197419933721),(1545,175378145067084),(1546,132504910110884),(1547,508960089911697440),(1548,12839492372788973043793),(1549,4685909891720273322016),(1550,139103322169557),(1551,123709555384530),(1552,117111478493331),(1553,563012080190726176),(1554,1837521980522930254),(1555,468396903651024903),(1556,423386199433338905),(1557,2990417),(1558,47833654960147),(1559,33539064520742),(1560,57178296033327),(1561,495453140192780361),(1562,9408979012556504359090),(1563,3837364160231941636103),(1564,572024227247915055),(1565,10846928735012546469897),(1566,423386199231766547),(1567,4648867771589668995111),(1568,3320805788221507256324),(1569,4649011904371877331020),(1570,83568722632727),(1571,309510702373046268248740380676),(1572,47832447107091),(1573,563017029335531597),(1574,234200375970807812),(1575,14905541237437054328885),(1576,106113677393944),(1577,1747425245675167748),(1578,972895727750684819),(1579,1013427027099984008),(1580,139652338819167),(1581,7969957320676856627334),(1582,1080973868241920017),(1583,14905541237436853002284),(1584,508963937866604583),(1585,307043285955930541509908742220),(1586,4169432579004164341805),(1587,999917878961823879),(1588,999917878961578119),(1589,69826371084375),(1590,12080291865),(1591,38386900045993434027507756),(1592,123709689569425),(1593,124809335447748),(1594,53332622811168),(1595,1139543212849496240),(1596,83019436843090),(1597,191870819483724),(1598,37480131907821365780660300),(1599,1144037465621504206),(1600,21761550277852453192908804),(1601,21762140573662811898560516),(1602,4169459613798484222000),(1603,14905261978522136944672),(1604,3837359664329499680836),(1605,106115020234921),(1606,311980235037594166445973274646),(1607,495453137306697750),(1608,495453137306722326),(1609,69822679785519),(1610,999917878961954963),(1611,905316443633033350),(1612,8191327264454791602311),(1613,3542193746401240399948),(1614,114912388505734),(1615,16711688304),(1616,4686022496006420889679),(1617,234200376306352132),(1618,1783478785128718412),(1619,9408965508355497320620),(1620,572024230469156911),(1621,990909029500354713),(1622,391847256133115929),(1623,9371909829592087273534),(1624,9076766458802244731033),(1625,499953988624900146),(1626,572010484829167689),(1627,34088551882793),(1628,819724955532304406),(1629,468404601037856776),(1630,14905532195049400811564),(1631,4685972946511357853718),(1632,468422195371647044),(1633,31434395815932269334568977),(1634,391843405828792327),(1635,423386199232012307),(1636,7969961814378463568008),(1637,972861642219069576),(1638,16712081504),(1639,391851654649405465),(1640,4685941416916590977065),(1641,16712081534),(1642,1842007985816510510),(1643,572008835561627710),(1644,38386973868998523199995908),(1645,436884902143983641),(1646,4685941407570742140969),(1647,17531453733450005816164356),(1648,161082346160172),(1649,68726725238869),(1650,135802303979684),(1651,1004372540053184550),(1652,3837251556495415607321),(1653,69826572410967),(1654,113263121064103),(1655,4169464109700120789036),(1656,292763116058746912),(1657,69827377856572),(1658,572017632124346423),(1659,572025879736623159),(1660,314474553005963631645853958188),(1661,495453139924344905),(1662,143617669242703890125752049668),(1663,17531453764978502212616217),(1664,27203708975707365537005572),(1665,68723436593188),(1666,34088820334630),(1667,69827176439887),(1668,378340305340129286),(1669,3099395315889243996164),(1670,68725584339012),(1671,3837359658831538552840),(1672,69826370871355),(1673,3837283095438514528281),(1674,68010268698602296885641361),(1675,143617668984422448746939432964),(1676,508942496182009897),(1677,68726725271643),(1678,3837341644433029382212),(1679,15053106176229332729888),(1680,68726724976693),(1681,1639378441399312428),(1682,27203708975711765798461486),(1683,2576175538829759688598221079699511),(1684,508942496182009901),(1685,563012080190865453),(1686,4169459613797343174701),(1687,508967238012370989),(1688,4612122903329531928601),(1689,436895898468458528),(1690,16979329088),(1691,4612235519711716900941),(1692,468426593351049284),(1693,887266307572621385),(1694,1010196855158192875277879296077),(1695,1819524072808636460),(1696,4685981961960238399550),(1697,563017029469773901),(1698,67627347935270),(1699,572019282063114278),(1700,47832447131667),(1701,3837346153530214768681),(1702,4169432579004298559535),(1703,14647106637931078631428),(1704,14610114074992051601452),(1705,2140029502325107499012),(1706,57180443566087),(1707,57181181829167),(1708,118760209064086),(1709,9076798001593164652694),(1710,1787975784867184646),(1711,2988696837048477204484),(1712,508963938873499696),(1713,319784162456428548),(1714,391858252457369619),(1715,468412297619251205),(1716,4169459613798484017169),(1717,572025878461669447),(1718,423386197419958294),(1719,8321941556),(1720,88255421988844984502124548),(1721,15089828510543649062916),(1722,1076464776828543126),(1723,7231686686777123766325),(1724,88859885105833825941127191),(1725,572025877991931983),(1726,160950945671151469604966121478),(1727,3837206520499544596516),(1728,68725584339004),(1729,30239925542934),(1730,15101305038),(1731,16980582512),(1732,1148524020066385974),(1733,563003834994483255),(1734,436899746759057433),(1735,14462814842529937571886),(1736,882795696649994373),(1737,563009333223759925),(1738,184665178586136583),(1739,124258304303237),(1740,117270416693082401068769324),(1741,314474250848327227831791239244),(1742,68726725025851),(1743,124807321936022),(1744,5922721114836959459402475278508036),(1745,123616723807704897261240361),(1746,445895399463862294),(1747,131952670613609),(1748,7383104139014942495836986222895145),(1749,69825297096763),(1750,4169450606598088564777),(1751,1148524020133937302),(1752,16980123774),(1753,16980123760),(1754,57177826205701),(1755,66526292648009),(1756,1148518522441482390),(1757,1315111018065862660),(1758,9408695262138332397718),(1759,4685909891720541552693),(1760,1819489987679658030),(1761,69826572476510),(1762,4021858607171692167176),(1763,138546988810332),(1764,1639378441399410732),(1765,1783494178157273166),(1766,66526292647977),(1767,243207575561093124),(1768,67623992074276),(1769,66528037494869),(1770,1080956277666537557),(1771,222854899623056136559195734025),(1772,436900846203306001),(1773,19647295310230786880356356),(1774,8301971678658546483336),(1775,571992890495377449),(1776,2515298598551167526545801852878892),(1777,7969714099905612619909),(1778,84122707042440),(1779,4169459609948582707241),(1780,14905478154053432549425),(1781,270245118056177705),(1782,122608030015634),(1783,3837251556495415623687),(1784,689131017068421252),(1785,12282404997),(1786,544965794703155208),(1787,16980025491),(1788,16980566197),(1789,2292135137996457148764911801876486),(1791,7674777890300112208007),(1792,4169459613796068098093),(1793,508933148923707428),(1795,7969817686545534091396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16442b98cf50f85 0x1a5429488df040e 0x25840018457132e 0x3a46ea867501d2) (w 0x1a5632e87be840f 0x1eda3e1c5730915 0x23ba4cbc2a91b7e 0x115c46f8dbf0aea)) (q (w 0x2a9607489610006 0x3fc0d18ddb1af9 0x1fa418d88ef04fa 0x37c0738997154a) (w 0x1a5410381b708ae 0x3fe33a87ab12c2 0x48c2ac80331abd 0x54c07c89210d4a))) (q (q (w 0x115c239801b01ba 0x9143008b088d4b 0x81c22b818716f2 0xc2c487b901fe) (w 0xb7c4a640e981d2 0x16243dc40ff83be 0x2aca477c003040f 0x20dc35280dd01c6)) (q (w 0x162422b88230f42 0x162440349618006 0x2a9607b848c932f 0x155a559c45d11bd) (w 0x16e44354b099836 0x37a41a54b398a52 0x357e69f8cf58692 0x36fe0fd81ef0bc9)))) (q (q (q (w 0x34fa6f4c22703d5 0x37f61a4834d0496 0x14b422e862709bd 0x37f40ee8dc09c0b) (w 0xd0c5d74d5f9abe 0xe42484baf85ba 0x1a5a01cc0fd0562 0x16542ef4dfd80c2)) (q (w 0x382e12681c89c13 0x20d2706c1530691 0x4841d44e0f88ba 0x384e1e583a49c23) (w 0x2bb26cac0f71b29 0x5d45f64aed81ee 0x33c667881c897db 0xd341a48317156d))) (q (q (w 0x2fb613e8bec9c2b 0x151270bc139078d 0x15a22a2c3c10786 0x181c4704e1998e6) (w 0x9c01180be91c3 0x387622e848c9c37 0x1ad40754e1f8a5a 0x6414e4e218d22)) (q (w 0x117c6634e239c42 0x373c22f848c998f 0x65c4714e259c42 0x9c42a4e278642) (w 0x38a633c87ae804f 0x2912715c8a10ac1 0x9f47114a4581fa 0xd945d488b09c47))))) (q (q (q (q (w 0x119423b4ba98b56 0x9f46c1450b8a16 0x38be2f8848a9c5b 0x38c63bd84270f61) (w 0xce2719c17f053d 0x20d219cc1e503ce 0x12f428c4e358bea 0x38de0ce89788a33)) (q (w 0x25e60ce837712f1 0x201a4cbc58f132d 0x1bda71cc5930b1a 0xaac1984e3b863e) (w 0x38f64de884d106a 0x382a71fc2370695 0x119c5894e0b80ce 0x12f41b384790256))) (q (q (w 0xab42be88de86cf 0xc6c198865312b2 0xc7471f43318a52 0x1b1c11085e092b3) (w 0xc344634e3f945e 0x39066638e20918f 0x2ca44d782d10645 0x26bc2f6884e85a3)) (q (w 0x31e622a8c78909f 0x390e4d785ed1069 0x10c2722c19d1a8d 0x306c39f872f1c1e) (w 0xd242ab8c751a7e 0x14a41a68243049a 0x27cc69185e29837 0x88438b4d238b72)))) (q (q (q (w 0x39262dc8c909c8f 0xd341a4824b0c7d 0x3704070869c9c97 0x123407988a5063a) (w 0x31ec2814e4d88ba 0x11e463c836698f7 0x14a45844367897a 0x54c7268c1a9613)) (q (w 0x14a422e848d01ee 0x2ca410c82d098f3 0x19dc3d742d19a8e 0x13b41bb87749a8f) (w 0x247a727c4250aa6 0x27842f281c906a6 0x1b5a128c25100ce 0x2d2c1d2491f8d2e))) (q (q (w 0x278641a837708aa 0x20dc6358c1305a1 0x11fa5a5c5b91c8a 0x304e1b284bd0a3a) (w 0x304c3d84e51901a 0x3956303856e9ca7 0x14a44d785ed1695 0x2d2c210886e9697)) (q (w 0x1ea418385290b72 0x1ebc28e8db31b62 0x2d2e33b8da690df 0x21bc5a585910f89) (w 0x17c46bc849090df 0x31f25a5c83506ee 0x3a431a84151c1e 0x36c62ab855518ea)))))) (q (q (q (q (q (w 0x15dc0e182950bed 0x1f5c60d833d0afa 0x229463588970916 0x31f43f1845d09aa) (w 0x1f1c7288b090662 0x15542ab8c751b62 0x21bc10f80e90c6a 0xa56240821f18b2)) (q (w 0xa54198c9110f61 0xf5c6d687a89837 0x18d4212855918f6 0x149c29187b101d2) (w 0x304c43782951836 0xdc424488ce852b 0x122c2f88a7c919f 0x3a431a8c7b07de))) (q (q (w 0x1e62609cc750aae 0x1efa60dc45d106a 0x180c5b24aaf955e 0x31e43eb830d111e) (w 0x133460d8aaf101a 0x16ac2a4861b0902 0x2abe2aa8c1308ba 0x2abc609c3651c31)) (q (w 0x1554276865d0b56 0x21bc14a87a90f72 0x7dc354806c955f 0x15f40e381c3002a) (w 0x1c546da869280db 0x1b407980f9064e 0x167401b85e10442 0x1174322848d0916)))) (q (q (q (w 0xd2c63e82dd058e 0x18b43d4824f144e 0x10ac20c868b0c8e 0x13b455785d31222) (w 0x18d42aa855718ea 0xcec2a4861b01d2 0x2b3423f406d90de 0x203403481230912)) (q (w 0x152430d8481099a 0x147460985290f4e 0x1aa63dc865d0b56 0x7dc38d8ae3064d) (w 0xb1c71f8a2103ba 0xb7431688850842 0x93c513868b0696 0x148c3d486a90ba6))) (q (q (w 0xa5403685290a4e 0xcec2a4861b0c6a 0x164348406d90de 0x122c1d3801708be) (w 0x140c1b98c890e8a 0xf44660429598f6 0x18d42a98295064f 0xe92354c7a901d2)) (q (w 0x11f41a986c51bfa 0xddc245845508be 0x1aa420a841d0e66 0x1ec428e8e0f0f52) (w 0x1aa425e8ba88d53 0x383c14a46a98f72 0x10942a98dad07ae 0x32aa14ac0e90c6a))))) (q (q (q (q (w 0x1aa414a87b106ca 0x2f6c28e886f0f52 0x316214ac86f00da 0x2492354c4810cba) (w 0x2d942fd830f061a 0x16dc2ce83130cb2 0x2e746d68baf068e 0x14743d487b9049e)) (q (w 0x1aa4345862d0a42 0xcec03682950a9e 0x1b62a4861b10de 0x16ac28e8c131655) (w 0x1b60368da700da 0x117437587371831 0x27ba14ac8351696 0x26f441a884d032a))) (q (q (w 0x3bc426430f8fc2 0x5344cc80890252 0xd9e1b387b08e37 0x388239bc8ad025d) (w 0x38f434a486f816e 0x3a443787b88d2b 0xe434a8cc70232 0x2d7c3d5469584fa)) (q (w 0x10b621687aa90df 0x2a3234ac06d0d2a 0x1552187c5d3061e 0x3a431a8557052a) (w 0x19dc1874925836e 0x249438d86950c6a 0x1ee2187c69500da 0xeda187c30f1c9e)))) (q (q (q (w 0x12f45da4695897a 0x104c3d8892586ca 0xd9a4f7c06d0aae 0xc3c4f7814d0a3a) (w 0x1fac5e387da861f 0x1f6e07d8d4e86cf 0xc3a4f7c5670f55 0x5c1ae46a98d52)) (q (w 0xddc557c3a70746 0x1094566cca50e46 0x109419385589697 0x3a43dc83279696) (w 0x3292354c30f0d52 0x2f325a5caaf0e46 0x35547108b5f88be 0x2ebc14e801906ee))) (q (q (w 0x301428e865d0f72 0x1aa42a7811901d2 0x2d9613e862d061e 0x1ac3538b5f0d25) (w 0x35541d183a7002e 0x2d944f74b5f86ee 0x36425b2c30f1342 0x414007836d0312)) (q (w 0x266460580890252 0x1b4602814d0f5a 0x120462c8b650d52 0x24dc3ea430f861e) (w 0x1cbc6e08e4a8d53 0xc3e1878e528fab 0x31ea49bc01902f5 0x1a825b2c5df07ae))))))) (q (q (q (q (q (q (w 0x223a5d4c0e101b6 0x226c266485390a6 0xc3c3c74baf90a6 0x123422e8c18976b) (w 0x171a5e6c5570aaa 0x149c1bb89ad064e 0x26b424186b09817 0x302c6418bfb0b8e)) (q (w 0x2f3429385230c56 0x1a4434e87650e8a 0xc6418a8cc50d26 0x48c15880e101b6) (w 0x18d45da80f9195a 0x191c03681b701d2 0x2f6c602827d0c5a 0x2eba315c30f180a))) (q (q (w 0x2902358c51d061a 0x22125d7c013198e 0x1ab43778a210496 0x13341ca806f0d4e) (w 0x12043d5830d10a6 0x1562037c1b70a92 0xc54037485396ca 0x29046248a330432)) (q (w 0x2ebc291821f17f6 0x3e40918cc50026 0x1b430d80e9176a 0x18ac1878c050c5a) (w 0x54c358879280df 0x1204602862b00de 0xc3c03685490c36 0x15f443587be80df)))) (q (q (q (w 0x21aa187c0f90922 0x26bc3df462b8afa 0x1bc1878bc88d63 0x120462c8bb501f2) (w 0xd941d8406f80de 0x17c4241857e861f 0x117c0708c828907 0x12441c0848d0246)) (q (w 0x11740708a8490d7 0x221663a8555091a 0x1bd2542cd470f71 0xb442dc871518d6) (w 0x31d454284190f7e 0xb46602806f0aae 0x124420d80331109 0x21ae2ab886b0246))) (q (q (w 0x31f2442c07d192d 0x2d962f8845d14fa 0x2ebe245845d18f9 0x1dec5e4c08d061d) (w 0x1b41b884130f62 0x31d45d7862d17f6 0x155c2aa82950832 0x3a403681b700de)) (q (w 0x2ebe168821f0c6a 0x16dc1a6823518ed 0x31f45e6cc6b1c9a 0x31d43f787eb1612) (w 0xa5443580f70826 0x6dc07485570aaa 0x2f344064c0b8c6a 0x21ac63e80f70826))))) (q (q (q (q (w 0xdf42ab8c75036e 0x2f362aa863501d2 0x15a40e685fb1775 0x16ac1b2830f0ae2) (w 0x302c0778413179a 0x1bc14a886b06e2 0x15542ab806d036e 0x1ee431a80e9176a)) (q (w 0x31f426a86b0839b 0x2d9441b848b039a 0x155c63a80e90c6a 0xb445d787ab0aaa) (w 0x148c2938852839b 0x38406d8d72852b 0x148c510829485a3 0x274214ac48305a2))) (q (q (w 0x87c62c42d1860e 0x15c210fc1cd0902 0x329c1b281830b66 0x148431687ad0f62) (w 0x87c14a85b7064e 0x1b40378bb5039a 0x7344d0863501d2 0x1bc3d641cd8f56)) (q (w 0x7362b381cc843f 0x2ed40e681531809 0x7340a98a84852b 0x28e44984327976a) (w 0xc1c42784838f1a 0xa5419385d30d16 0x1bc03685490c36 0x2ed40e68151029a)))) (q (q (q (w 0xc1c241421f843e 0x5342948c050ffe 0x54c037806d043e 0x1be5da81cd02a2) (w 0x7363f585950fc5 0x237a10fc51d1825 0x31ec22e8c6b0ae6 0x16243d0429598ea)) (q (w 0xc9e103806e860f 0x1462241c58f0f61 0xecc20083c711c2 0x12f404789250a16) (w 0x265c18384d586ca 0x159e2c787f08a33 0x31f22b9c58f1019 0x155c63a839b1566))) (q (q (w 0x1c6c2948b090aaa 0x351c03780e90c6a 0x15cc3d8852900da 0x1552036c06f0cba) (w 0xa562948b09052a 0x54c1cdc58f0f31 0x19742b982950d63 0x1bc074863500da)) (q (w 0x1b62d5821f1a8e 0xc9a037c5890ff1 0x25e43d8406d80da 0xa561bb893c843f) (w 0x19d4193c06d0f6d 0x3bc2f58b168e37 0x1f844d68c330b0a 0x1fc42dc8377137e)))))) (q (q (q (q (q (w 0x19e439a87c50ff2 0xc9c38d889f00da 0x1f165a387268e6b 0x27cc2f183cf0de9) (w 0x1bb40d4824b0dd6 0x214418b831d0636 0x161463585eb006a 0x2d242dc8c33135a)) (q (w 0x1f361bb87cd0fa2 0x104c0b68bbd1069 0x30cc5ce878d0be2 0x181c5db48539732) (w 0xe8c2ce83530ad2 0x29e4469486b9b5a 0x27842f8845d08be 0x15842908835109a))) (q (q (w 0x107c214878d02da 0x214c2dd886b0826 0x5b61bb85110972 0x107c0cf801d1a15) (w 0xa5454989150392 0x214e1bb8c2d00d2 0x93c429816d0f4d 0x120b6c0e9105e)) (q (w 0xefc51786dd03fe 0x2e646358b9d079e 0x2d242dc89f310a6 0x1f340b687b9049e) (w 0x227c03680e90c6a 0x2bc0e440058cbe 0x7fc0fd842f069a 0x2d1437a8a2f0e7a)))) (q (q (q (w 0x31ac4f98b9d079e 0x201c40685b9049e 0x18d432f80050f8e 0xc9c38d889f00da) (w 0x144459e40058e6a 0xb0a002c005064e 0x28f44f140af807e 0x17ac244857e82db)) (q (w 0x12260f789f2885f 0x124236ec01b0749 0x30f238dc0f70702 0x59c68a473588be) (w 0x3dc1c089ac8e7b 0x1f3645983268f8f 0x214e4d682ab0b09 0x193c435c5eb1865))) (q (q (w 0x38a4193489f8b72 0xe8c1ab869c9167 0x15842098dc118de 0x2bdc1bb8cd70a42) (w 0xc6c5188d5504fa 0x10bc59448d385ca 0x234c40385b910a2 0x28c44508d7d01fe)) (q (w 0xc6c5ca827d1aaa 0x104c12585e2885f 0x148401a85610dda 0x16e472189ad0b0a) (w 0xddc18e83170fd6 0x26b4587858491a7 0xddc46987b90b72 0x1ec418984b9036e))))) (q (q (q (q (w 0x278c077813091a7 0x1441a98bb708aa 0x158420983a70746 0x14441bb8cd70a42) (w 0x228446987b10972 0x14440db806d085e 0x22cc3e684d50972 0x10be00283270cea)) (q (w 0x92c37a85a313e5 0x168e0d486ed0dd6 0x2d244d68585006a 0xc5c2dc8c6b06ee) (w 0x10bc3c746ed863a 0x201426a879e885f 0x146628c858f0cea 0x1f7c503818717ed))) (q (q (w 0x227c3dc48d38972 0x2fdc5ad48e18636 0x227a3ebc7d7030e 0x1f5c47083670dda) (w 0x1354459865f11a6 0x1b428c842f036e 0x1419386750a22 0x192c248406d8f1e)) (q (w 0xd9e07c8ccf135a 0xe9207fc27f01fd 0x348a217c35700be 0x1a6c4a68759067a) (w 0x2fac4f944d581fe 0x214426a824b05ca 0x168c2c085f30bd6 0xc4226ac5b901fe)))) (q (q (q (w 0x13540ee823f1bc2 0x26b41be80db0623 0x31ac3e38b97036e 0xdf418844d58b72) (w 0x168a188c5b918d6 0x370c428852f063a 0xc442c2857f0bd6 0x31ac26a80f301fe)) (q (w 0x2e5c3dc85b90f8e 0x19d40db86350f9a 0x1b44598005064e 0x1d3c217869280db) (w 0x11741fd85331886 0x355449089ad0922 0x3fe616837701f2 0x27ba188c1870f55))) (q (q (w 0x10fc1db406d80da 0x260c2858467110a 0x1b44cb84b506ca 0x1419385110cea) (w 0x1b618e8346800b 0x95a193c0cb1c41 0x904099442f94ca 0x102c2e7443f80a2)) (q (w 0x14f4254849489ab 0x61e0c381d28a17 0x1252288c5910afd 0x2c6a28cc4630942) (w 0x2b8400745a388d6 0x1d3e07086968ddb 0xf0422085d10401 0x540e145d183ca)))))))) (q (q (q (q (q (q (q (w 0x1f5e0cb8d168f9b 0x221634b8dcb1c41 0x169a44fc8bb0f7d 0xfc471748b387a6) (w 0x5542ab48d395fa 0x1f5c13582b091c3 0x249613e80db01c2 0xe9a498c0e90f69)) (q (w 0x1eca49ec12315ae 0x53c3bd49a1800a 0xb0a4f9c7af13c3 0x3a44d04a07809a) (w 0x10041ee83c6947b 0x10066a2864e87bb 0x32543764a858b72 0x12a421a838515ca))) (q (q (w 0x5cc0e444358a76 0x142e30a850a8ddb 0x125c24d84e50a8d 0x14ac2df865289cb) (w 0x2b862c58cc09567 0x25321c8c4930721 0x4c09144938b42 0x2b7e1218ade95fb)) (q (w 0xb846374b0982a6 0x29d43794b0f85d2 0x18b43454b1796ae 0xbac6f5468b8c8a) (w 0x2d167208e249637 0x25ce0c889df12e5 0xefa5b2c1f70385 0x43c06c4b9989e2)))) (q (q (q (w 0xd2a06cc46b0522 0xc446a4baf94de 0xacc57e81230506 0x2ed65198baf055e) (w 0x2ede2ff860b0929 0x2eee3f380e90fc9 0x9425dec0030fe9 0x1d8c2d442518852)) (q (w 0x14a47214bcd8df2 0x302e173834697ef 0x304e22e852d1069 0x306607480051021) (w 0x74260dc2e70539 0x150c51d4c3d9916 0xe0c39586f29477 0x1ca405c86ee98ef))) (q (q (w 0x1bba05cc3831432 0x29e43b282b10506 0x2e600180b90b8e 0xab401980d10e59) (w 0x30c46ab8df50566 0x184430e472d833a 0x122a63ec4b318f3 0x3472641c45d09a6)) (q (w 0x17745574c8b87a2 0x32ae1eb8c9a992f 0x126a431c8630a61 0x18640868991164a) (w 0x2e12592c4a708c6 0x39c5144b858a2a 0x3572514c27d01be 0xdec2c24cc181be))))) (q (q (q (q (w 0xe3c24f4d0b834e 0x2e2458689ac9a2b 0x2b3c69f4b0d8b72 0x4844ee8a8e9a2f) (w 0x2996532825493bb 0x210a68ec31f1559 0x127a691c3550b3e 0x2bc42bf4d478226)) (q (w 0x144c23f4af18b02 0x274e29e89d29a9f 0x3576129814f0699 0x2e4a6bec5131699) (w 0x245e310831b122e 0x1a7422e852d1549 0x38407280db09fa 0xa2461a47438e86))) (q (q (w 0x2e4e27d8d22954b 0x30d606e80e30d39 0x3912691c4a108f5 0x13dc2a94d918b1a) (w 0x1836144860c9b63 0x122a6e1c4bb08ed 0x154a6e5c45d1a36 0x353a6f0c4250a46)) (q (w 0x14dc5ba4d4f8972 0x37f62f6848e9bd7 0x2362707c45708e5 0x16fc4e348bd917a) (w 0x22e40074e199ac2 0x129c24c8b75020e 0x190e08486429173 0x2672712c0db0d25)))) (q (q (q (w 0x13dc419499d82aa 0x38f61b9872e9c5f 0x107471fc4f90ab1 0x31c20380bc9c83) (w 0x16b42b4416582ca 0x380e1278e02880f 0x1242605c24f1815 0x1a45624e458a4e)) (q (w 0x14d629a85529c9b 0x393e02b80350245 0x24f23a7c0db0e9d 0x7d41a64e5180d2) (w 0x15c4af4e5383fe 0x395e069814092bf 0x11ea271c4e30275 0xb8c3eb4e5988ce))) (q (q (w 0x397613e8c1a9cb7 0x15642aa83f10861 0x398625a85609cbf 0xb5e0a182d70295) (w 0xd72646cc8d055d 0x14dc5d34e638796 0x399628684788a6f 0x1ef2730c5131cc1)) (q (w 0x8c4b64e678ce2 0x353c596813308f2 0x15624b6c1630a26 0x2dca734c4f708a6) (w 0x14545b04b7386d6 0x8cc0544b618786 0x39ae206898a8153 0x2942736c2830fad)))))) (q (q (q (q (q (w 0x1792737c31f0642 0x2e2738c599048e 0x2e6c1c740b98e5a 0x103c054472d9602) (w 0x17c02b86968153 0x118c2538494881f 0x2c8630c8b209ce7 0x17d422d87d70561)) (q (w 0x39be18d8e6e9ceb 0x22c41b2860711b1 0x1c8c5574e778976 0x35062dc8d409cf3) (w 0x239a57cca7915f1 0x127a73dc4730036 0x25aa15ac60b056a 0x25ae2318a5b1092))) (q (q (w 0x5f242bc8570af1 0xd544ad4e7d8032 0x19341fb83a292b7 0x154a1fbc52b082a) (w 0x271a73fc52b082a 0x22ec1638639050e 0x11ca143c621107a 0x2c2a740c0e31432)) (q (w 0x43c15f4b0b82a6 0xc3a741c6190522 0x31a187c07d070e 0xa1a13bc16b04ee) (w 0xc8a742c55502a6 0x8846d586c705d2 0x1c643108651138e 0x7c41a54e878e5e)))) (q (q (q (w 0x2dee0a88b7a9d13 0x3a2e1d38e630749 0x2a3a746c2f706a1 0x7c45da4e8f86da) (w 0x3a4e0b385609d23 0x2a1274ac40f0e65 0x2c5b04e978636 0x389274cc16316c3)) (q (w 0x181415d4e2581c2 0x234a74dc6170cb2 0x80c6f443ef87de 0x17bc58d42d585aa) (w 0x17c46bc48d38a72 0x13fa6bcc4910916 0x25d227fc5050776 0x166c1d2450592de))) (q (q (w 0x11146ee496f80d2 0x3776741800e92eb 0xa926f4c0030f69 0x24ca74ec18d0616) (w 0x27a2499c329127e 0x252614489490eaa 0x3a7e3cd80e90f39 0x282a750c9310f65)) (q (w 0x23440e38a0b93ee 0x3a9619783509d47 0x1eca753c7631165 0x5c442a4ea98006) (w 0x3aae07287b282e3 0x21b622c84f310d9 0x1942756c1f5068d 0x1d643788a0d07f6))))) (q (q (q (q (w 0xb9c3108ead0b4e 0xb9c67984fb09e6 0x3ab617386210c7a 0xeda757c28f1129) (w 0xf3c3634eb18882 0xd341a48641042a 0x7f2759cb5714ea 0x3ad631e81fd858e)) (q (w 0xc6019803112e1 0xaca4b8c5ef1181 0x3ade07c8ccf0aea 0x274a75cc11b0691) (w 0x2dbc32c49d38c2a 0x1cc25b7c61f0bd6 0x322c34e88ed06ae 0xd5e2e289bb0dee))) (q (q (w 0xba41a381f50c75 0xa0c6598d8a8e63 0x5b42968357090a 0x35541bb883d1462) (w 0x20d422e8356890b 0x121418f864b198e 0x2ff21abc3771aaa 0x121664588ed079e)) (q (w 0x20f45fec221138d 0xe4602583909967 0x37aa6c5c2ff1c65 0x118c6914deb88d2) (w 0x38ce25c88a29a47 0xa52196c32d1265 0x16444df42958b26 0x39161b98e449267)))) (q (q (q (w 0x2312726c5931c99 0xc645d74ebb8b16 0x2c665b58b18975f 0x325a724c58d1c91) (w 0x163c40545db8bb6 0x3af62c787e2992f 0xd4c2388d771b25 0xf9416b4d7785ce)) (q (w 0xf9607487bc85af 0x130e2a484c31c55 0x36046718af51581 0x2eaa1ddc3bb09e6) (w 0x312c3ab85ef17ea 0x259c1fa8c430a66 0x20cc22b85491852 0x1e9c3f780f901d2))) (q (q (w 0x350c6bd8e7a9067 0x2bd62c887a89583 0x2fd61df83811755 0x38ae001831b1d6d) (w 0x15d45fa87090561 0x259c1fa84570006 0x130a2bacc2901f2 0x2c3c6cc44c389da)) (q (w 0x317c2e286f11376 0xf543d447098e5e 0x1f0e3e189c687ab 0xe5433483bb1065) (w 0x20ce1f288ef0ba6 0x9222bac5750fc1 0x38ac3d6424985d2 0x174c1dd86810aea))))))) (q (q (q (q (q (q (w 0x15d61f2839511de 0x21d418d87310e11 0x15d43ca86810f2e 0x18841dd8d431af6) (w 0x174c1ca84571066 0x1f7a2bac3e511de 0x61a1fcc0e507f2 0xfe43ef825f0356)) (q (w 0x19a43e887a701ca 0x15d447780030b22 0x15d45e38c6c830f 0x259c2f9858687f3) (w 0x37c0fd83811836 0x2c0c3258bdd01ce 0x1e5c3c987091d5a 0xaa43e183bf07f2))) (q (q (w 0x174c1dd8d431af6 0x15d45e3839511de 0x61c31084570006 0x1a040018af507ca) (w 0x19a4438418791de 0x122c3e18371077a 0x61c1f288ef08ae 0x111c26143bd8006)) (q (w 0xfe6290818711de 0x11cc1a985010f51 0x23bc22b83bd07f2 0x61e0018591030e) (w 0x1ec21dec1351c09 0x21ea0c3c1871b6e 0xfe61758cf303f6 0x1d1459784fd11d9)))) (q (q (q (w 0x13dc31e44478de2 0x188c269863c8987 0x48c07a8baa8a03 0x161e20e8d328aeb) (w 0x1bc62ba80571755 0x79c0f485cf194d 0x340878d148e13 0xc340a547938c32)) (q (w 0xca415d47d18a2e 0x1fcc0c387f48fbf 0x29c40e148338ff6 0xb2416382ae90e3) (w 0x185429e8b748593 0x365461a86aa91df 0x10ec29d85608d57 0x259e1fa8d6a8a77))) (q (q (w 0x29c61f983f1138d 0x2f1e10c82210b09 0x2fd62c6819d1d2d 0x348a62fc0850255) (w 0x6744254c6d86da 0x2b72691c5911a2b 0x141c4c14d33970a 0x14a46b6498388ca)) (q (w 0x2cb40074d6b81f2 0xc601780309adb 0x141e232850716b5 0xddc2948b3519ad) (w 0x42c2588bac966b 0x22ae14488aa96b7 0x272c5ad8c55001d 0x11ac4f649cb8962))))) (q (q (q (q (w 0x1cea4f6c4ad020e 0x38fa5d6c4f309f6 0x149c29183bf1442 0x14a46594cd79a3e) (w 0x154c1a285e29a3f 0x36662588132868b 0x1bd42078e13074d 0x1d9e2e387650ece)) (q (w 0x25ba6dbc38f1365 0x54c5274e0586a6 0x25de4bb82ae9c27 0x502715cc350ded) (w 0x22c66543e787ce 0x2d8c01088c88117 0x13dc47a4ccb8c0e 0x1cba73dc1531c7f))) (q (q (w 0x17cc5214e9789f2 0x3ade27b8e0e9d5b 0x155a753c6f91d4d 0x23e432c4ebf882a) (w 0x169c6714ec18b9e 0x33ca761c763077e 0x3ad44764ec59ca6 0x166c5494eb58c42)) (q (w 0x17e62fc86589527 0xefa045c4b10115 0x3acc2ac4ec787de 0x84c10b85849d67) (w 0x17e2764cbc70696 0x15fc2c185b7032a 0xf3c31c45f98c2e 0x2f22765c4f90aa6)))) (q (q (q (w 0x152c5a54bc98896 0x3b3e37c8ec29d9b 0x3b4620e83551a25 0x17c41588ad70b05) (w 0x1a6a769c5f508aa 0x6c1ad4ed58632 0x39c62d08e709daf 0x2cba4adc5ed12b5)) (q (w 0x2b241594ed98a4a 0xc6c0ce859119ba 0x3b6e01f81b49593 0x34ca749c5131d25) (w 0x7d45324edd8952 0x3042532c5df0bc6 0x11a65fc0f9197e 0xf741d94047881a))) (q (q (w 0x65c43843dd8ad2 0x21c649f87aa881b 0x1eaa49fc3f50afd 0xf444934c07980e) (w 0x6744b8864e87a3 0x143de49278636 0x3b7e54f8a4092e3 0x18a4141831f05a5)) (q (w 0x3b8e2fe89489dc3 0x3ac51883191aa1 0x5ec37386e30d7a 0xe45a246bd8032) (w 0x28c60a9834c8073 0x39b2453c8a7135d 0x31643294d51850a 0x1ef2736c3130c8e)))))) (q (q (q (q (q (w 0x2c6c4944ee59262 0x3ba631883c69dcf 0x55a775c26b15a1 0x1a6c3b186d31686) (w 0x8ac0da4b438df2 0x3bbe07288109ddb 0x712778c0e51031 0x3c407a83d9023a)) (q (w 0x6744718e2d063e 0x20f47658bd29de7 0x88a77ac62107f2 0x86c2e281a31862) (w 0x27ec1114ef78642 0xc8410d85c50346 0x1407488129df3 0x150409c83fc9df7))) (q (q (w 0xb8c52e41398c62 0x2bce1e98af29dfb 0x39c2398bf30c82 0x9f427b84c30bda) (w 0xac410c8cde9dff 0x1b1a66fc27d10b6 0x4aa780cef91a0e 0x2e9a589cc5f1626)) (q (w 0x220a5d3c6150a82 0xe1c1d6450f8a1e 0x3c0e5ac89a69107 0x2062782c1870f65) (w 0x1ed2783c821030e 0x1a043dc4f099e0a 0x3c3629b83c69e17 0x52a287c4b50a1d)))) (q (q (q (w 0xc14787c14109c6 0x2b0e56187aa860b 0xf3c2188c2b0b4d 0x62e0c582a68863) (w 0x22ea423c8470f55 0x303a50fc83d143e 0x13e467c4c2b89da 0x34060708d0099f3)) (q (w 0x38564ac8dc11c29 0x1e3a788cc030f69 0x36c4a64f13897e 0x35de6bb89449e2b) (w 0x23f2202c405089d 0x12ec5df444f849e 0x357e5678d5e91fb 0x1be21efc3df0809))) (q (q (w 0x25040a5440585d2 0x3c6644984789e2f 0xa9278dc4530d8d 0x378c6f842a5851a) (w 0x148c70e4de38256 0x2b6e56d87aa9be3 0x110a70ec315056d 0xb9c6bb444384a6)) (q (w 0xd45144d7789ee 0x28a613e82af055a 0x35461578d510565 0x6e6173827d0371) (w 0x396a781cf030f55 0x27546b64e5b85d6 0x584454830118aa 0x39962328e649e3b))))) (q (q (q (q (w 0x35b2150c2a10f55 0x2c8e2598c551646 0x31ea6b6c2dd17bd 0x2c8a78fc55709a6) (w 0x3a43fa4b2382be 0x38c46a4f218fe6 0x2a5c4ac8a33153a 0x12ac3fa48d58636)) (q (w 0x31743c44f238fee 0x31766178a3e8f13 0x3c963df86670f5d 0xf1a793c5bf165d) (w 0x327c3f84f299602 0x3cb62ee81c69e57 0x2fae1758beb0c75 0x2c6c797c9250de5))) (q (q (w 0xf346774f3184fa 0x2e32799c5e10bca 0x33dc3d64f358a26 0x3ce618d88f69e6f) (w 0x3cee3f58d5d0f01 0x3b52701c19d1c05 0x18444d94ed5862a 0xc0618087aa9367)) (q (w 0x2bfa79ec59f155d 0x149c2a94f3f8452 0x29bc6a64f418832 0x11ee301847a94df) (w 0x35360d181a71c55 0x155468f8dab1685 0x22ec47681ff12fe 0x20f45e98e8692ff)))) (q (q (q (w 0x36ae2978c9a9687 0x34dc2978321088d 0x31ac4e38a0d1a3a 0x2bfc04944478c42) (w 0x2ac44764093818a 0x188427b84850986 0x34fa558c52b0a4a 0xc6c42b4c6b9d8a)) (q (w 0x3a1e6168e9490af 0x1eaa74ac5271d7d 0x167c3204a139426 0xf142a0872c9d7f) (w 0xa3614687aa8e5b 0x2faa762c4f10aa9 0x26c43d54f438bea 0x170453085e29363))) (q (q (w 0x3d1e13f8f149e8b 0xd9e1bb858f06cd 0xd3458181ef1ba1 0xea26e8c2e51ca6) (w 0x1eaa7a4c3d1083e 0x5fc3d543098612 0xa7e14f87aa82ff 0x1eaa151c2a30f55)) (q (w 0xbd43d542c18582 0xbfe17f87aa85eb 0x1eaa153c2a70f55 0x6143d5483b9076) (w 0xa2614487aa830b 0x1eaa145c28b0f55 0x6343d542f985f2 0x6460c887aa831b))))))))) (q (q (q (q (q (q (q (q (w 0x1eaa0c9c2930325 0xc2c3d5430d861a 0x226e44d87aa8617 0x1eaa496c92d0f55) (w 0x25043d54897912e 0x237646e87aa9283 0x1eaa4eac9d50f55 0x27a43d542fb85f6)) (q (w 0x27e64fc87aa93d3 0x1eaa4f5c9eb0f55 0x268c3d549c39386 0x276e4ed87aa9347) (w 0x1eaa4efc9df0f55 0x45c3d547718ee2 0x1d4e3a987aa822f 0x1eaa550caa10f55))) (q (q (w 0x2ba43d54a6b94d6 0x280e50187aa95d3 0x1eaa5a8cb510f55 0x2e8c3d54b5996b2) (w 0x1a8e35187aa9747 0x1eaa5b1c29316c5 0x37cc3d54ce599ca 0x36e66dc87aa9be7)) (q (w 0x1f620acc1590f55 0x172c3d547d98526 0x1ace35987aa8b97 0x1eaa3b9c7730f55) (w 0x2bbc3d5487d90fa 0x2e2e5c587aa95df 0x1eaa475c8eb0f55 0x37e43d54887910e)))) (q (q (q (w 0x37de6fb87aa9bf3 0x1eaa6cbcd970f55 0x25cc3d54d8b9b16 0x30f661e87aa92e7) (w 0x1eaa306c60d0f55 0x273c3d546438c86 0x2a9655287aa939f 0x1eaa196c32d0f55)) (q (w 0x14143d549499292 0xb5e14982d68a0b 0x1eaa74ece9d0f55 0x1f443d5492f925e) (w 0x22ae45587aa8fa3 0x332a136c26d0f55 0x3b8c3d542938526 0xa9615287aa9997))) (q (q (w 0x1eaa0c5c18b0f55 0x3c5c3d54ee39e3a 0x3c5e256872c8f57 0x193c41e83fb10c5) (w 0x16541284f1d8c42 0xf6618f83d89e97 0x34927a6ccd517a1 0x178468d82c714c2)) (q (w 0x271c5068cf31942 0x2d02650c6211a6e 0xb0415d883b01a6 0x2d0630b87730512) (w 0x346e14582f9053d 0x10428286071161 0xeb672c83ad076e 0x25b2282c9df0ad9))))) (q (q (q (q (w 0x37cc456496d8972 0x2af630a8abc9e9f 0x36ea202c2e10809 0x3afa670c5a119c2) (w 0x128c4244dbb89f2 0x118c4584ebf88c6 0x32fc6474f518952 0x111e6018446991f)) (q (w 0x2a7415683831d59 0x31d43994cbf833a 0x3ab6070811b0d2e 0x34d618e8d350f79) (w 0x332e590810d1995 0x127a182c1e70609 0x24a2adc49b0ab6 0x5d46e24093889a))) (q (q (w 0x101e1b08406889b 0x1edc21589990ab1 0x1c443b14dc58f5e 0x3d4e012809e8e23) (w 0x3d56173851d103d 0x2c0c7abc3d70b4d 0x1b1a7acc2e70c7a 0xc442b84f5b952a)) (q (w 0x2b2e56583b69ebb 0xa8a7afcf451db1 0xc6c2004f6184f6 0x3d8e76a894a8803) (w 0x3d960738a2910f6 0x238a7b3c30d0541 0x354a110c21d0442 0x354e31e8bf30c4a)))) (q (q (q (w 0x165c11d82210bc5 0xdc14281009ed3 0x164453688c10566 0xc6c37986c3033a) (w 0x77c7ab8d209ed7 0x15bc107802a9eaf 0x3d543fa418f831e 0x30844228694841f)) (q (w 0x8ec0df469586ca 0x12f41b283dc837f 0x308442284650c0e 0x22c21eecc090d2a) (w 0xa4e1b280870526 0xf1a1c9c3c10725 0x3c203807d1702 0x2e34303846516c6))) (q (q (w 0xf061b284771302 0x2d8c0078437061d 0xc3e1b28467078e 0x11de1e384371105) (w 0x146c286830f1161 0xa4c56546958782 0xd941e0850d0d2a 0x11dc6cb800e8527)) (q (w 0xd7c4588e650c0e 0xa4e1b282931cb2 0x15643c781510ef5 0x119460743c187ba) (w 0x104c22583c109da 0xf0621b8441078e 0x1a6221bc4ed18e5 0x1efa220c2e71856)))))) (q (q (q (q (q (w 0xf043db444b91da 0x1eda1e0c293096a 0x37fa23bc293096a 0x220e007869580fa) (w 0xec42048ca711b5 0x281a458c5c90d2a 0x6342b8404b8096 0x18ac48648db8b5e)) (q (w 0x3e4315c5291822 0x26ec0f88b64921b 0x14a45448a07833a 0x13c46798c030f96) (w 0x1e943c888ed09f2 0x16ac2ce8477121a 0x16445034b6387ba 0x32fa503ca89138e))) (q (q (w 0x2a741c189330c96 0x2b442a6872b0b22 0x13c46798a070a56 0x207c3e488ed09f2) (w 0xf741ca8b630f3a 0x167423b82930946 0x3484780472b8b56 0x13e4310827d07f2)) (q (w 0xb7444d88ed09e2 0x207c47684ed19e6 0x167423b82930946 0x1e3a395c72b0b56) (w 0x11dc39583dd121a 0x207c33b820e8e57 0x1448687a4841f 0x324c57d420f841e)))) (q (q (q (w 0x2d0a44dc27d01c2 0x14a422e8d071d96 0x17dc067889b0f3a 0x83c31083f91a06) (w 0x3d7413e8c0f053a 0x11dc14984a307ba 0x5cc2b485630c0e 0x33e1b2872b0ae2)) (q (w 0x14a4668897f0f49 0x1e743c887cb000a 0x1f242c88ef2841f 0x303c276820f121a) (w 0x11dc14984a30ba6 0xd9439585690c0e 0x160a107c3dd019e 0x226e0ce81c51372))) (q (q (w 0x323a499c7c90b22 0x25fe07c8591033a 0x10dc14349b98f52 0x14a44dc87a516fa) (w 0x33c1078933000a 0x15a42b8856302e6 0x128c1ee83650e56 0x33e23b83c10526)) (q (w 0x1ea41e083651135 0x3694490420f95ea 0xa1e2f885f301f2 0x13e42788c2f1a49) (w 0x103431c863b0386 0x1f2c3d2819d106e 0x15a42ce82870f22 0x17cc2f585f10ac6))))) (q (q (q (q (w 0xf7423b8365041e 0x3674377420f800a 0x171c33587650f2e 0x1440e38c3103de) (w 0x16041b8837d0762 0x1f2c3d2819d1486 0xa1e2e987910f4e 0x56c490854d119d)) (q (w 0x3e460882b10bea 0x10dc0ce87a8886f 0x167414387bd0b3a 0x5cc46485710ac6) (w 0xf041ee8365041e 0x83e00280cf08ee 0x1ed2143c5fb1575 0x83e14984a3041e))) (q (q (w 0x10de0b98e5d0621 0x1cae14984a30f69 0x1e3c07c89f30245 0xec45e480510f23) (w 0xf741438b110cd6 0x1a5439582930946 0x17241b283c1041e 0x14404687908f97)) (q (w 0x83c1a7832b07ba 0x7523c8c72b06ca 0x1f2c77687910bce 0x83c15483c10d2a) (w 0x31ca0eac3650ae2 0x30540ea83c70a1a 0x19ac3d741d586ca 0x7543de84370bcf)))) (q (q (q (w 0x7563958005041e 0x7560ea80cf0f7d 0x363a187c465061d 0x2bec0d382e51c4a) (w 0x242414e8219058e 0x5cc06d80e1195a 0x2324188827d019e 0x1cac07c81d5041e)) (q (w 0x1a56335879688cb 0x1efc23287a5086e 0x1cac00281d51192 0x33e1ee80cf041e) (w 0x3c420eac3dd0f1d 0x23b42ce85e90b6e 0x128c3df87bd04e6 0x83e23b83c10526))) (q (q (w 0x83a21bc50d078d 0x83e33b84ed0cd6 0x11063f684410fc1 0x22420e5c1cb0575) (w 0x14340e585e90b92 0x5cc34384411132 0x15a42b885fb0c12 0x11d406783c1096a)) (q (w 0x83c28e8365069e 0x1ef20e5c2930976 0x13b4232c61f0c72 0x261444184368e57) (w 0x5cc220872b0aca 0x16b40c480cf08ea 0x147410781cb0b3a 0x10de1b282930782))))))) (q (q (q (q (q (q (w 0x23b440f88f10ff9 0x110421b86170f7e 0x11d427680cf0946 0x11dc28e81d50526) (w 0x5cc0e5859d041e 0x14844f98554886f 0x22c42e4808d194e 0x1804276850d078e)) (q (w 0x31644a785548883 0x110627684a30882 0x11043f68d930fc1 0x16742d684371192) (w 0x754107851d0396 0xf041498365069e 0x72e27680cf08ee 0x364c0eac5e70f7d))) (q (q (w 0x16743de84ed11da 0x83e1b282450ae2 0x18245a787df0d0d 0xd3e2b485e90bf6) (w 0x102c1a7859d1b8d 0x64c01083b10012 0x12ec0e583c106ca 0x12d410787bf09da)) (q (w 0xaf21a7c8930526 0x102432c8605022a 0x185c28683c70816 0xec41c9834f1132) (w 0xd940c980090042 0xa4c1ee83c10946 0x2cfa1a7c1cb041e 0x39b459f43938caa)))) (q (q (q (w 0x17ec30483930f7e 0x16bc10085690b6e 0x128c1b2834f03ca 0x83c14984770782) (w 0x33c3d6851d0396 0x14a474287ec8397 0x1f9c3ca87ef000a 0x33c23b84a307ba)) (q (w 0x8060e5829309da 0x2b0c34380050f69 0x12d425d84a30402 0x1832100c1cb0526) (w 0xa4c23a84ed08ca 0x1674100865d0396 0xb7432087bc841f 0x19741078565054e))) (q (q (w 0x167427681cb0402 0x15542908286841f 0x14341e38bdb0b92 0x15a427687af0a36) (w 0xd9446d8899041e 0x11dc0e58ac307ba 0x72e06787ad0402 0x368a067c0cf0f59)) (q (w 0x13e417583bf19f2 0x23b4679859109e2 0x237c40f87c91a42 0x2c442058ca70f7e) (w 0x2401083b106e2 0x16742d585af07da 0x1154465830f0312 0x23242b484070c06))))) (q (q (q (q (w 0x128c1b28c73181e 0x72c23b83c10526 0x27c0b84009819e 0x3c1c383b100ee) (w 0x101c6cb84671196 0xf746398c0f1666 0x236c0e583c1096a 0x33c0048ac306ca)) (q (w 0x12ec3dd80098526 0x26dc55040778526 0x18f42ea89c4819f 0x36545d441718c82) (w 0x122a100ccd70397 0x149c2dd837d1356 0x260048b2a841f 0x307a149cc6b0691))) (q (q (w 0xcc350430f88c6 0xe4e21388e0869f 0x13c40fa8a971eb5 0x54c61c834d09f2) (w 0x188417388bb1606 0xec62928ec483eb 0x1a6c5678bfd1149 0x39fc3ac87611256)) (q (w 0xf060ff86370b4e 0x92c14e81fb0bc1 0x7fc1a3440785ca 0xf0221bc24b0bc2) (w 0x13dc4768ecb058e 0xf06310883d0986 0x11063638ba51569 0x36c222ac0970295)))) (q (q (q (w 0xfc47614465884a 0x11de2128e0888eb 0x2c82245c4170bbd 0x42c0944565895a) (w 0x39451445a780e6 0x26cc6f5838e8b5f 0x35122e4c6110956 0x17a62dc8f4518c2)) (q (w 0x18061aa841d0745 0x3132306ce890691 0x4c090869d197a 0x312c2c383a908b6) (w 0x7fc4958355083a 0x130c55888ed06f6 0x163c292852b09ee 0x1ca4578445b8c42))) (q (q (w 0x2ab432786ef0bd6 0x195601b89088c23 0x1cae53082131a89 0x1e461f88d2d1ac1) (w 0x28322e4c3c50b91 0x43c24f47c98b8a 0x3a3e5c61908d6 0x68452848839346)) (q (w 0x68607a82c90566 0xb26471803510b5 0xb9c13e8bf31ec9 0x226e2f78bf29123) (w 0x11cc1e580e311cd 0x23265be83e49163 0x1a9c69c839300d5 0x37c66086930e66)))))) (q (q (q (q (q (w 0x286c27a83a30066 0x37ba353c425146a 0x24c44d048cb8b36 0x19ec3dd48cf8f6a) (w 0xa3418182a091b7 0x23c62db841091c3 0x2312490c45f13c5 0x1a7470a48c581f2)) (q (w 0x2043d4493181c2 0x185c3b982ba8103 0x34fc5c449338512 0x14b4297872f0a72) (w 0x16e4310884f1a6e 0x344418e8c6e9343 0x16e45c489d91a6e 0x39e24d5c6210a72))) (q (q (w 0xffa4d9c7330e76 0xffe53885c30a5e 0x18f24dccd33092d 0x12a439e49c592d2) (w 0x1ace35987a893e7 0xd3a503c47114e9 0xd3e1d483a30026 0x252a550c8f90689)) (q (w 0x9f460d8ed501ce 0x2576078895c9297 0x2ad619083f91c75 0x208255dcad90fc9) (w 0x101a410c81901d2 0x19644cb87b90b6e 0xe5415783131296 0xdc515440784fa)))) (q (q (q (w 0x2b6618887a89297 0x2ae2219c4290865 0xefc149840514c2 0x55456a83b10e5e) (w 0xc045ac42938c42 0x42c6ac43b1942a 0x1ea255cc3b1094e 0x64415341db83b6)) (q (w 0x2bc618089d495ab 0x1edc0b784ad0266 0x1d4c3d44b118f6a 0x2c44443800e9657) (w 0x14844e34b118602 0x2194085813118d2 0x19f441488230b72 0x12cc33987bd0cce))) (q (q (w 0x2cce19680ce8263 0x29b259fcc4b1d9d 0x21bc3d44b598b1e 0x1fa25b2c59b16c7) (w 0x18241504b81865a 0xd440b9883e9793 0x1ea42cd8301054e 0x2014094805100f2)) (q (w 0x5cc14f483f904a 0x4c45ad883e97fb 0x195c19c483f8216 0x30f4305804d093e) (w 0x7ac0bf8d8b19ca 0xaa40858079180e 0xab413d88468673 0xc4c19c87a9033a))))) (q (q (q (q (w 0x2b143d44339907e 0x2b62562c05100f2 0x2b14027837116b2 0x9ec14f4b5982e6) (w 0x29fc3d4819d055a 0x230c118822716b2 0x20fc189810b0672 0x20945ad880516ca)) (q (w 0x219441f8b810262 0x4c618087b51622 0x4c40b784ad1659 0x1e32098c7b51622) (w 0x287c059800f00fe 0xce611a85550aa6 0xce441fc4f70f65 0xce662a8b2d0762))) (q (q (w 0x14846348af1001d 0x211a19ccc550672 0xec6578800f051a 0x21f424f860b0541) (w 0x22ec50f82dd0a42 0x17fc6ad483f907e 0x109c2a988470a42 0x2064406878d09ee)) (q (w 0xec40398041107e 0x8d419c84a7024a 0x634195407382c2 0x5841808351054e) (w 0x3b8a039c23500e6 0x1ed403983398962 0xa3415140738262 0x7240b98ada8763)))) (q (q (q (w 0x2bd403980510f52 0x62e17f818a80e7 0x1cc3da84b11151 0x211e08589fe907f) (w 0x1902432cab90f65 0xb74461c945163a 0x3c27b8191054e 0x219409481070216)) (q (w 0x1e264a8878893ff 0x5340b58e310ab1 0x219643284f713fe 0x4343f184250fd5) (w 0x25463c4816b0252 0x1ed4039883f10c9 0x16c404f40738262 0x154c27686450296))) (q (q (w 0x4a4020849f0a42 0x6343c4800f0216 0x19dc4e7860b0322 0x37dc7b388eb1bf2) (w 0x4c43da830302c2 0x7aa04fc0730f7a 0x62c0128351142e 0xa2c007826113aa)) (q (w 0x5ac7b388eb0b4e 0x238418187b5013e 0x1ed419c80730f7a 0xb6c4238128804b) (w 0x22040e7828b0c66 0x20ec0bf832b06a2 0x1ed4180816115b6 0x22740124073804a)))))))) (q (q (q (q (q (q (q (w 0x3a04fc0250622 0x27c04180790ea6 0x1524341409f804a 0x227a0c5c61b085a) (w 0x27c0c541cf85ba 0x1eec098802500e6 0x942598ee2804b 0x2c1432c40258f6a)) (q (w 0x27e00c81c080e7 0xa82098ceb707c9 0x199c3dd418b8c0a 0xc0e1ee87b085b7) (w 0x50442082611ea5 0x195c2a28ded06a2 0xcac10483048623 0x12040b083110cb2))) (q (q (w 0x19b40c5887d004a 0xa84146828b054e 0x13c0778d828317 0xf741c687ad158a) (w 0x5cc6d387a90902 0x21bc6ea87b3125e 0x7ac11782330b9a 0xa2c13d8025054e)) (q (w 0x19ac16d82a10512 0x13e153818d0316 0xf0c09d83e71745 0x2cb426384bf17c6) (w 0x221c1458ad5001e 0x13c5e486830542 0x27bc3d9413b82c2 0x4ee012813b01d2)))) (q (q (q (w 0x940c5cf050f75 0x4b408b82a08413 0x5bc0128481165a 0x131410441178276) (w 0x45e09d81170972 0xc4c3db8481195d 0x1efc145826306a2 0x19dc3de804f0542)) (q (w 0x1a040b08025022e 0x61c3dd4025822e 0x45e2cb8002809f 0x369a012c3010049) (w 0x15cc00140098012 0x1e43d4413b9062 0x199c60087be80f3 0x1ed2104c20d193e))) (q (q (w 0x1ef2104c20918fa 0x82610482338ce6 0x1f8a131cbf70f61 0x75c3d442db87ba) (w 0x1ec4583877a83af 0x398c2438dfa860b 0x3da438f8909082e 0x5dc5f686911cb6)) (q (w 0x117422f827d148a 0x38f41d2431185c6 0x1bdc030801b1e92 0xb8c188840d1c42) (w 0x17b422f845d1c46 0x9f458d8a450b36 0xce61638aac8623 0xd3418b82430df1))))) (q (q (q (q (w 0xe364ac8cd50692 0xc9a1f3c59f1495 0x10b616483278032 0x6ac4a0448790b6) (w 0x3c72259c2890576 0x22ec279c4f309f6 0x1edc3df87bd030e 0x25c03f80bc8a8b)) (q (w 0x424082822d001e 0x27e425989c90576 0xa2418489411132 0x1dec14482a10c2e) (w 0x1fe0a6815517b6 0x1d2c0a384e90cb1 0x11146c285cf078e 0x280405f826f0876))) (q (q (w 0x51e022803f0132 0x10ec1e3855f1cc9 0x329a137c975018a 0x1d2c0f2822909d2) (w 0x11143d5814310aa 0x2ee289800d0176 0x8a42088ee9194d 0x26c3a5866904f2)) (q (w 0x9bc05d80bf0132 0x26472b8f0e8177 0x25220a1c1e70612 0x1dc400781050c2e) (w 0x8a63c786430676 0x13140c5c18b0f69 0x1344e08be90972 0x185c4f58db90366)))) (q (q (q (w 0x9be14b87b2809b 0x5343db8f4f0099 0x136114878f00fe 0x71c3d8805113c9) (w 0x19a43dc824f122a 0x8b450987bb0b22 0x6540d98b4f066a 0x185c0a682bf0f52)) (q (w 0x8a6026828913c2 0x30c14bc8951259 0x14541e3843b014a 0x1eac04c83090a12) (w 0x226419983350132 0x19a413c80c4888b 0x1ed429e8c670abe 0x16443d981470006))) (q (q (w 0x6c43dd80bb1282 0x284c025803f008a 0x278411484450586 0x53419d82890f52) (w 0xb02022c04d0c2e 0x1edc30b80450ee6 0x3aa2022c04d02a6 0x19941c887bb1cc2)) (q (w 0x29c2e685610822 0xf1c4a0853f0876 0x3545e5814509d6 0x1ed408a800f01a6) (w 0x280c05d826e81ab 0x3540258043007a 0x2ee3da86170512 0x16440a3c6650f75)))))) (q (q (q (q (q (w 0x26414b80bc8363 0xf444c83330612 0x6c406a80bb0086 0x61c0a340bb8f52) (w 0x24ca06ac5130f66 0x35405d8ae90356 0x2ee19d82890f6a 0x19642af80a91e7d)) (q (w 0x21544a086310e5a 0x25c29e845513e6 0xa1c010856e81ab 0x29c2e68e1b017e) (w 0x2bfa010c8990a7a 0x19645a080a904f2 0x844a088f90282 0x361463886690b6a))) (q (q (w 0x1f4444c80d50a12 0x3c04b814316c2 0x2ec29e810f0222 0x1143db861713c2) (w 0x534026811902a6 0x2f6c3db40218676 0x12b425c818a808b 0x1360a68053025a)) (q (w 0x49414489c3001d 0x5340268109020a 0x1347a78128809b 0x26643db404d829a) (w 0x29e309815880a7 0x722054c04d0f6d 0x1ea40048bc50682 0x2ee02880890f6a)))) (q (q (q (w 0x2ec3c28b370f0d 0x225c3de812902aa 0x53409684bd094e 0x3d3c46e81730f7e) (w 0x29c3dd80a90042 0x27a2054c0211e9e 0x14c0538be70c32 0xcec010814d0152)) (q (w 0x1ef2026cf4f009a 0x171471540a9912e 0xcdc5068731058a 0x44416089eb0626) (w 0x1efc310833b005a 0x3c23586a28177 0x1ed445581b31076 0x2e7c00740bf830e))) (q (q (w 0xcdc16c80bf021e 0x1ed44f0814d0676 0x15242a282dd030e 0x1e3c05483130c6a) (w 0x2f205fc021009a 0x43c007809713aa 0x2fc4f58231044e 0x534189854505ba)) (q (w 0x2ec31a89e10a92 0x1e3c05481870f6a 0x220a05fc021009a 0x2ec05f82c1021e) (w 0x2a414481870f6a 0x2ee010804d0f1e 0x244d080930f71 0x1241168225167a))))) (q (q (q (q (w 0x27840a682bb0966 0x2ba428987bf0152 0xcec4f482890542 0x1ecc6be87b50042) (w 0x26026878f0176 0x20f405fc52d1b55 0x33cc1eb80090626 0xa843da82dd1176)) (q (w 0xa2405d87b31afa 0x843df80a90a92 0xffc6418c9a8013 0x22ec679837707ae) (w 0x12d416e87b10177 0x1ecc289847910fa 0x17f430c87b5030e 0x843df80a90012))) (q (q (w 0x2602680450a92 0x1ee206ac04d0089 0x1efc1898b890cf6 0x3aec3dc41258042) (w 0x1ed44d487b10126 0x184c077800f021e 0x11242e48c708127 0x8b40498aff022a)) (q (w 0x280c15d84b3044a 0x250418687bd024a 0x184c14487bf1362 0x53401080d50f76) (w 0x1e3a049c04d0012 0x13604989e1009a 0x1eec0268021014d 0x30743d940098012)))) (q (q (q (w 0x13603b87b08043 0x24e3f380051775 0x1e52053c40f074d 0x140476240d59b1a) (w 0x2f7c16e829e821f 0x496012878e822b 0xf920a1c5ff0569 0x350c1f2414786f2)) (q (w 0x6c603b8e768317 0x1e4a113c2890fbd 0x185478b422988d6 0x9be3098b1e8463) (w 0x332a13cc3691595 0x16340df4297804a 0xad61dd83e4837f 0x1caa160c5931a95))) (q (q (w 0x17047934217842e 0x2e0058026858b 0x30e2013c4f71759 0x57c6f142d98c42) (w 0xcce1be83fe8613 0x2fb219bc18712c1 0x1624427437982ee 0xffe2cf85da8777)) (q (w 0x1ea21abc58f06ad 0x99c3d4426584ca 0x9a613487a884cf 0x1ea20c0c1810f51) (w 0x96c3d4417f82fe 0x9c613887a884b7 0x1ea2139c2730f51 0x97c3d4427584ea))))))) (q (q (q (q (q (q (w 0x97612e87a884bf 0x1ea2044c0890f51 0x23c3d4408d811a 0x20e04187a8811f) (w 0x1ea203ac0750f51 0x6143d4407d80fa 0x6ae0d587a8830b 0x1ea20d6c1ad0f51)) (q (w 0x6243d441838306 0x21e04387a88313 0x1ea20d7c1af0f51 0x7443d441d383a6) (w 0x7660ec87a883a3 0x64a0d9c1b70365 0x6dc0484193836e 0x6de00184468123))) (q (q (w 0x10461a58e910691 0x33ca21dc2831ed5 0x15b2222c2eb089a 0x82c0c9444795b2) (w 0x762226c56d0ad2 0xf743f9445584e6 0x6bc00744b38fe2 0x5841948e8c896b)) (q (w 0x13e42d286408653 0x54c70e86aa897b 0x10be530842e89d3 0x15641f885011d65) (w 0x14560418ddc89d7 0x12d22a2c6191961 0x184c6cf82b9130a 0x152c7a286c6896b)))) (q (q (q (w 0x152e31084f90a56 0x9a6134825f03d5 0x4ba2b6c4f71b25 0x169604784b1021a) (w 0x1c60c4836900e1 0x15c22d8c5b10d15 0x122a2d6c5ad06d6 0x105c557448b8b76)) (q (w 0x103c35087330e4e 0x30a2e4c05f00ae 0x1efa01dc0c70076 0x19fc3dd40c38cda) (w 0x1ee42dc81b68b9b 0x30c3da89970f7a 0x1eb42e686790d02 0x176e0418c568b9b))) (q (q (w 0x22b2319c1050259 0x353c6ac81330046 0x15ba321c4b902de 0x16e43dc456f98e6) (w 0x143cd4673941a 0x1e400746a38f4a 0x176e2ed86331c0e 0x161433980ef13e1)) (q (w 0x1ef43d88377135a 0x16242dc85d3147a 0x1ef40db87ac8b0b 0x16142c485b9147a) (w 0x161649b8d02836f 0x2c52319c6e10dde 0x44415c467382c2 0xb9469446ab835e))))) (q (q (q (q (w 0x1cae4498b5c8dc3 0x1cac580850d0271 0xcd40d941399d7e 0x3c1488e831116) (w 0x4bc042808f00f6 0x2fe4408472b821a 0x1f4007472d81ca 0x9bc007474b810e)) (q (w 0x297a137c60b08ce 0x290c2db85f31506 0x1872233c19d137e 0x20c09747538c1e) (w 0x1dce1b68a148ee3 0x42608481af1765 0x208a067c32f019d 0x22f23c9c80500ee))) (q (q (w 0xd9430e83ad0bf6 0x1ea663f8478875b 0x3ac20c9c5d10325 0x2a9c6a045d186c2) (w 0x339c56447ab9652 0x10262048cec8fa3 0x296a3efc185054d 0x181c226451d8a3a)) (q (w 0x20ee0208b3a889b 0x20ea41fc023134d 0x1f3c0eb483b807a 0x3abc0ec47cf83b6) (w 0x7aa0ecc2b9057e 0xa3c15c82bf8356 0x310a420c7551132 0x122c39943cd879a)))) (q (q (q (w 0x213e1e5873a908f 0xddc1ab88531419 0x219612d81ea90ab 0x1232437c2911b5d) (w 0x21ba1fac48f07ea 0x18fc682486f820a 0x24a243ec243156e 0x7640eb488187ae)) (q (w 0x74a0ecc1af00fa 0x1f22441c2bb05aa 0x30b420747c9863a 0xd942268dc2912b) (w 0x1c6e294871a889b 0x1e4e2c4858f0f25 0xbfc43881ab044d 0x2af42678496844f))) (q (q (w 0xcbc3554897871e 0x7ac0bf81da8d57 0x325a44ec1ad007e 0x11b442e489f80ee) (w 0x102464a485d894e 0x49c28a800f136a 0x2032093c0790106 0x67449d440980ee)) (q (w 0x238633c87f28a2b 0x2e822b8cad90ae1 0x23e630a853d11de 0x36da44ec89d03a5) (w 0x5bc2ed49339bd6 0x3843b445db8972 0x1aca3b4c83508ba 0x1dc3dc4227844e)))))) (q (q (q (q (q (w 0x3141ef80bc926f 0x16dc5f78867046a 0x2641338210817b 0xdc42c142118306) (w 0x151432b8195093e 0x182430385631b3e 0x15aa1efc10d0c2a 0x3a2a2c5b30306)) (q (w 0x195e03c86098106 0x816102820b03b5 0xf7c08685451081 0x1eb430d868d132e) (w 0x82e30d868d1d42 0x25220bfc17f1259 0x1a7467a43df820a 0x24b63be87b28a8b))) (q (q (w 0x322c63d420b8416 0x6bc08888aa9277 0x5fe185817e8223 0xaec0d582fb0d65) (w 0x5fe144817f1132 0x1a343d686170416 0x35dc3de41af8c36 0xbee5de87f28417)) (q (w 0x22ae3f280030fcd 0x2baa324c649077d 0x156426987d508e2 0x2bdc2c384251222) (w 0x1ec43dc87d584fa 0xcfc2d74961932e 0xd1423886a692eb 0x39c2d783130682)))) (q (q (q (w 0x25843dc87b1084a 0x18b44cb86150902 0xd3a353c7b30232 0x31921a7c0df08e2) (w 0x1a9c3d7496183e2 0xc4c2d746a7835e 0x1ef427b8890930b 0x268624088918232)) (q (w 0x6bc35387af0f66 0x23cc66f46a78f6e 0x37c07783150682 0x25d443d812d0b5e) (w 0x1f540738425029a 0xbec001881d1006 0x3d341a647d5932e 0x94c1c984330e0e))) (q (q (w 0x2bdc2128b5f02aa 0x2004409880f041e 0xbec13e81190faa 0x1a9c26487b7132e) (w 0x742219c1af0c36 0xc5454844c995b2 0x177c2ce8bcd0d16 0x13b44ca83fb0f22)) (q (w 0x24443ee855909a6 0x1094001861b0b0e 0x13b4186868a8d4f 0xd042f283450b3a) (w 0x18b430a861b0626 0x1f7c0074791884a 0x1dec1868df70b4e 0x191c5fd86a7029a))))) (q (q (w 0x1ee43de862d132e 0x1f5631a868c8b4f 0xc3da861b0b4e 0x10cc3d987b1132e) (w 0x10ce3db87af035e 0x1ef22d3ca330a89 0x265c0d786470d4e 0x1f7e3dc8433008a)) (q (w 0x11d2479ce7b0f1d 0x2b4c709858716ae 0x23cc3d081530de2 0x6bc21987df09ee) (w 0x4758f62 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,139102516093015),(3,220453289377796),(4,100609676443681),(5,990911778010693765),(15,66498889919009148279898245),(16,139103322169428),(18,12953264180),(19,37783064352511172675223568),(24,47832446869511),(28,28412966872745219692101636),(29,7674638256168252833927),(34,123155503390753),(35,13423403151),(37,9076694405056833142919),(38,16174981192),(39,136354542051413),(41,123154966519841),(54,571992890830880815),(55,1080969471806218304),(56,9298239987570229420072),(57,631424986976067847868867133574),(58,79723788034088),(59,16174981321),(60,84121834545192),(62,110510113611816),(63,9408663689654356574241),(64,80274080735272),(65,84121834528808),(67,110510113595432),(68,84122371432488),(69,968384431072133265),(70,110510650499112),(71,110511187370024),(72,7379346223155702169641),(73,1139528365683712054),(74,69827377356839),(79,216195324652355589),(80,563000536124137532),(83,119989724879847384238202898),(84,12281937972),(87,74355948493304302285168775),(90,237713202851774116047855476780),(91,508963939007668229),(92,51839470476738916504685416950760845239868972393072837232205021188),(93,38388006891176302305943612),(94,39881687924100338730787830122947682384),(95,38386936975519726260879436),(97,15101075582),(102,76773504597268781186072601),(103,9408807857626910064692),(106,55011733039563781911879734),(108,118209782169747),(116,16979255381),(127,38085000673021548472754201),(132,9408708772935536533544),(135,563003285842657312),(136,968374534258720808),(138,53803250067910460447424564),(139,544997683157966889),(146,12952436760),(147,64987142326163054724718632),(152,53332153114692),(156,9408825884671951413449),(157,9372062992111659311189),(161,8191322751510859112615),(163,572010484829167648),(164,8117549280517546090629),(172,1144049557564473396),(173,68726725247027),(178,7637821338010592051336),(182,391853303916847126),(184,37783101295542764286033980),(191,9408979023549807624232),(192,95118829854760),(193,11611185192),(194,90718635196456),(195,123703179010133),(196,11074052136),(197,67076048461901),(198,11611185204),(199,1017921279536201861),(200,11074052148),(201,628946385301675345521116880937),(208,158475065629483205501621837831),(213,100617059360808),(214,96218475716648),(215,5172608727857701159370474001973288),(216,1135044009590882505),(217,95668719894569),(219,900789752583561303),(220,4611978786491718869033),(221,31435023117832311015792677),(223,62127776063529),(229,15089828494601804316697),(230,8855337975369738035254),(231,139650661326940),(232,792724804889280552),(233,96768164659240),(234,16174268480),(235,91270472073256),(236,9076703408405582241832),(237,96768030212136),(241,220455974060076),(250,4686035998006323879961),(252,3579087231799477575686),(254,4021678473083544305710),(256,309519165554809374606010613785),(258,130303738839080),(259,16107118697),(260,16711688345),(261,1134960438116098101),(262,16711688288),(263,508963939007782991),(264,1062952877763469352),(267,69825968087087),(269,30239925592079),(271,900767757921230873),(272,61026586763311),(275,1107991623486570536),(276,8191322755910046507155),(280,9408852907918982971545),(281,16711688316),(284,16980385904),(288,10805780496),(290,139104395755684),(292,562985690569318417),(296,508963937396793361),(301,106114751782952),(302,97318524297256),(303,132503030849576),(304,106115355779217),(305,900789752046559319),(306,106114751766568),(307,97318390079528),(308,132503634845736),(309,1787959290313760772),(310,16845668404),(311,75263602223833240040579204),(312,106114751537192),(313,132504104607784),(314,132503030603816),(315,72845455346594921403482248),(316,8892312547007516442757),(323,1148548762098712766),(324,12282388532),(325,12550823988),(326,12013690932),(329,4686035998007196393489),(330,391853304319385625),(331,8191327264456335106100),(332,2662693),(335,103366039732276),(336,12617924660),(337,11946721332),(338,103365100068916),(339,12617809972),(346,504453191883726920),(347,562985691710447648),(348,104465886920854),(351,837770147548946472),(352,423386198628032553),(354,38388006967750691788636218),(356,34088551882759),(358,499938595462111254),(360,1139516821348810801),(362,12819341489),(363,623988277988792413892524507189),(364,572025876515356719),(365,959366786456289334),(375,138544975421525),(378,106115557187636),(379,12953559214),(380,12685107252),(381,7896161332229927927872),(382,16980091054),(383,106115557072948),(384,12953559092),(385,14295441480),(386,900799096821628960),(387,1080947481573662744),(388,972861642219077777),(389,139100905906228),(390,16980090932),(391,123709555400917),(392,170161290326033190754244088088004068188184),(403,378322711275036678),(404,7121267467952397320345),(405,140200686117036),(406,106115691372596),(408,900782054391398432),(409,69827377684559),(411,72541157532059547558486071),(412,69826370838587),(418,42374213577169033840686215347518963760),(423,123616502397244664659386421),(427,314474553374961560216091942956),(431,118761551667401),(435,4686017978110793146393),(444,215419098289421144135301373970),(454,15090008645184774283296),(456,119310435016855),(457,436900845800923153),(461,900803496478842904),(470,76171514195253017483747380),(472,11007057972),(477,6752080354658409496663),(478,85233956170207278378991634),(479,224306412503116),(480,38388006963239394573197385),(486,38084705520616069168504910),(488,68727664648261),(490,12281348136),(492,314455812589526081664652034054),(494,14295834777),(495,9076662876009137332276),(496,118761551708365),(497,16711950400),(498,8322211925),(499,4686036006805034369101),(501,139101979877521),(503,57180443779151),(506,47834259382294),(507,38387896246746154290192452),(508,572025875844210733),(510,968384434159108228),(511,802222928558244474498472001585),(512,4685968447860204036134),(514,1842040971433844782),(515,190836492476324347738893255507821096257219341716881430),(516,1144046810798473288),(518,3837170492802037260324),(519,1787969185918369801),(520,2398355982997856133142),(534,25389729855899471699968023),(535,314473646348316744244521140240),(536,33853944704252141176717328),(537,5172608727857701159370476150005800),(538,1013428127551529143),(539,4169459613796336648237),(541,21103948817592915165494936686861557784),(543,118757523587081),(544,309510702373046261654355296300),(545,508960088569380881),(546,38388006927186405009727496),(547,124257967702056),(549,139646366220380),(550,75263749797780328735481897),(551,37783101264002721608179737),(552,1080987069898621072),(553,68725181653069),(554,1085473624209555496),(557,2576175541247722039826465530912814),(560,14757823148216879308818),(562,4612194978517903646793),(563,631424986090592554348200779817),(566,118207768879236),(570,347127895643015478456835465437603636453416),(571,4464621033075992436809),(573,138003206545604),(577,13422764137),(578,4686036001855420047430),(579,3099332257800228479000),(580,4686017992406793035813),(581,508966138500735049),(585,2535581007850779731441294495596550),(587,999917878962077846),(590,1013428127551529110),(599,16711868617),(601,864775246732394560),(602,619045283134129908060538306600),(606,563003284903133229),(609,563017030140862524),(612,792724803009544232),(613,75263897376242569917685912),(618,131957435981998),(619,3542193743102302847003),(620,563017029805154349),(621,725163660230271068),(625,121508518387858),(626,628947897159993720095716720790),(628,309514329482587034013875380249),(629,37782510959200007860224032),(633,38388006891179600975142974),(639,1567320846489067604),(640,68725852823612),(642,13154680884),(643,123709756711065),(645,9408852905719624179910),(647,123709353992393),(648,544996034628599849),(650,495453137776599081),(652,9076811516241478590662),(654,139102651064521),(666,866596112242166784197556568142),(667,9076811514592278274198),(668,563017031214440493),(669,68010194893611054184792209),(674,279794096210699653364920139780),(677,21104030014091880470053096371689832492),(685,9076811512392852226198),(690,8302034750498168823961),(691,900825486711398464),(694,4612172460519162650677),(695,1062970472634286244),(696,129755525840936),(697,1144024264971591785),(698,15089819488501457166344),(700,572024230267854903),(706,10773461521438949605416),(707,436895898267099168),(721,609134509375722241865087606921),(722,968384433085423656),(723,2292073236158125441925010654543876),(726,132505447014564),(727,387356301359243317),(728,626472622134664608764942352572),(740,18777455033915313796304622396339535881),(741,77077913330979720786182196),(742,1013427577325887670),(744,1085486271211053192),(749,8301994206005082398760),(755,17114734656),(756,572019282062999599),(764,631416522429119541329540169798),(768,3837359663229853835334),(772,689131016531525672),(774,35738289020960),(776,2576138397907649428783172820516908),(789,4685909891718528049174),(791,1139540462862188716),(793,14499703821029274386472),(799,1819489987813892140),(801,1013427027100229785),(804,34155475169369098644045873),(810,319785813670150151),(811,84122438541352),(825,972895729965523097),(837,626472622134718654160500687036),(839,2804229396311381688324),(840,213856219611140),(841,216055242866692),(842,1148550406331695128),(843,218254266122244),(844,563000534983155748),(845,213858904293420),(846,222652312633348),(847,3136207730449156767750),(848,224851335888900),(849,5608368711287790272536),(850,29319845718424221232062489),(851,1551065097140638711703854271480551865613545402081506418720),(852,76471974546469242857127960),(853,9408807857626910089256),(854,3350793),(855,17113776240),(856,60451899335923152221380641),(857,103366374359080),(859,15100813376),(860,3252501),(861,17114603644),(862,215426956676192526798804000792),(863,3350805),(865,3252503),(866,3837314620635906121735),(867,3320765255823988736044),(868,15089679859869974413318),(869,3219739),(872,3318043),(877,3318049),(878,468414498118631429),(880,508942496181952557),(881,3252517),(882,103912238178389),(884,3350821),(886,743151116342337544),(887,216057927548972),(889,217707194990636),(890,216060075294796),(891,222105241501740),(892,224854020571180),(895,17114341488),(896,3285297),(898,3350833),(899,436899746289295377),(900,77078245453455434848886967),(902,4575080794195117850668),(904,2990397),(905,3187007),(907,4648863265240792809516),(909,572010484828676103),(910,7969952814326302613564),(912,3219781),(913,3252549),(914,3318085),(917,9408812373322373718169),(918,8265109729449125257241),(919,222657145061452),(920,563017027993190445),(921,217709342736460),(922,51682885181459),(923,972878135094739076),(924,2535529008627396288674104045092910),(925,33853465129440271045066768),(926,8302034753247350694033),(927,3318097),(928,1010193228048634083570570797104),(929,1002769818758124531896023425049),(931,3318111),(933,110510717607976),(935,218256615088134),(936,192965498683396),(937,17114800344),(938,1148518522240204950),(941,14647106647829904506884),(943,3285357),(947,171520924371698959144977193805692927156242),(948,28412966845735168343711769),(950,3837359658831538847752),(951,824242854582960260),(952,972861642218971176),(953,118211795427461),(954,544757996422807953489852440646),(955,4169401060404647960601),(956,8855337958878606925848),(958,10201243701),(959,508960090515578897),(964,1080973871396167761),(968,1563334790684322467466445081416215080751908096514166521889),(969,1008923422640382048),(980,76775054691295452928295118),(981,65289927034751441219420222),(992,17114603584),(993,4686036002406316826706),(994,1463717709329129476),(995,495453139454074887),(996,69827377504303),(997,999917328065290387),(998,3837138962656239099909),(999,819745301262811176),(1000,4381532826993512702689191240474662),(1001,508960090381033489),(1002,1117024664017174653),(1003,17531453724441157293981700),(1004,1008889885857849397),(1005,1787976884513071108),(1006,508942495712141344),(1040,1144053407936053374),(1049,9150598488138068787264),(1050,51682885648457),(1051,53332153090127),(1052,1080963974248079414),(1053,9076770979996406718599),(1054,69827377741886),(1055,972895731307323525),(1056,1148518521837371432),(1057,563009333223923780),(1058,110511187443849),(1059,119687825592454887055654985),(1060,9408812373322977894601),(1061,468412847844802582),(1062,51682885574678),(1063,33853465129440271045009424),(1064,69827176570942),(1065,4058752118410801831991),(1066,314474553374930035018700349484),(1067,572017630178107414),(1068,51682885394454),(1069,34088551882774),(1070,77077212323192368895565956),(1071,977347095474798616),(1072,977347096280104984),(1073,3542202753600629358668),(1074,869296994543566888),(1075,544997684701429808),(1076,977365238222078024),(1077,554003234286133321),(1078,563001636575420442),(1079,1148524020133732499),(1080,106115557081140),(1081,1013428127148482695),(1082,572025878461554743),(1083,2875675),(1084,10805780544),(1085,32989040255012),(1086,14905261975772955222054),(1087,3172948079714691497988),(1088,4132561616001506328620),(1089,74355911599816155940028456),(1090,37782363308648837968609284),(1091,12617670708),(1092,120960709206169),(1093,1148522370866495638),(1094,105007722922016),(1095,139102718173394),(1096,5111546059091866621675968131407912),(1097,14832804046),(1098,1787976885721047049),(1099,42374172957890139978940767218468831366),(1100,140200551833772),(1101,563017579560869933),(1102,6862981519123384008744),(1103,9298244497766121152617),(1104,10805780576),(1105,1013428673683046536),(1106,69825498669118),(1107,572019282063114310),(1108,118760209064072),(1109,7896161326732369788982),(1110,100615582834820),(1111,119861063303365),(1112,227808171195767131973393907737),(1113,1639371844329447468),(1114,508942496181854240),(1115,15167946861),(1116,9076798001594171539609),(1117,69827377725500),(1118,1135039062661013700),(1119,571992890495336480),(1120,571992890495352870),(1121,738659064540209212),(1122,38387564205347329557323801),(1123,139100905013300),(1124,4685909891720541642807),(1125,4464440855001540378631),(1126,4685909891719199383577),(1127,16980295801),(1128,900803498021822473),(1129,4612194960922965811241),(1130,2576175530365655480172649411510297),(1131,3320792278522472734724),(1132,1135039062660972740),(1133,16175079544),(1134,12282265652),(1135,572010484829143110),(1136,1139534415010627648),(1137,34088551882790),(1138,572010484829167686),(1139,3320765255824928448516),(1140,1013416029232005144),(1141,16979886132),(1142,69827377856604),(1143,9408852906269715611783),(1144,8191291231262276173935),(1146,508960090381426720),(1147,562985691710398496),(1148,77077323008161510292308168),(1149,562985691106377760),(1150,136903493492919),(1151,4169292959168036388872),(1152,4169401049959085973511),(1153,4169401049959085973529),(1154,100061396803607),(1155,423386198426705945),(1156,30240126844950),(1157,391843407708102681),(1158,572010484828921881),(1159,571992890495352854),(1160,508960090515644448),(1161,97311141625888),(1162,4169292949822187552793),(1163,4686036006802416959543),(1164,83015275585544),(1165,508966138500735024),(1166,130300517498972),(1167,158880638222340),(1168,47833654935571),(1169,391859901523484697),(1170,119988027666791615414214681),(1171,572017630178107433),(1172,4132561606655657492524),(1173,4132561614353581309996),(1174,14228324405),(1175,12617564212),(1176,314456416978594864540265103366),(1177,74357239927539943622688968),(1178,16712081472),(1179,14295834736),(1180,4169432588350818664516),(1181,307040565245584056394688569414),(1182,40878264097695863098152565067800059912),(1183,495453140192845903),(1184,12685000756),(1185,68725651431484),(1186,563000536661000252),(1187,136897654390896),(1188,1107991073731559476),(1189,3173159765939943784452),(1190,18135842874295424141901830),(1191,105559626096665),(1192,4868310679546705728334973842890806),(1193,311980235037594164794558038020),(1194,1139548159443697837),(1195,1825632291588037682010163356295174),(1196,571992889958408224),(1197,553996086185402441),(1198,1751930493294796804),(1199,328793011515498503),(1200,508963937866719277),(1201,2361467000100808409132),(1202,16980582526),(1203,69827377619015),(1204,118761551708253),(1205,9408979007059282010313),(1206,15101239449),(1207,4464440867097980248089),(1208,117106310848599),(1209,14295277620),(1211,391851654649405462),(1212,391853303446970393),(1213,16711868629),(1214,108312969494662),(1215,4686017978109585072153),(1216,120960776315013),(1217,123709756711113),(1218,860234813532463157),(1219,572010485164728352),(1220,136905708183705),(1221,936832844864536709),(1222,3837359656632179826705),(1223,1135039063399170237),(1224,999917329071923353),(1225,563017031214342189),(1226,4649007398023202455628),(1227,131954818097257),(1228,79171347292193),(1229,83018967040070),(1230,436884902009708561),(1231,508960090515800137),(1232,5111699580582105311804485678833704),(1233,11946467380),(1234,136905708282009),(1235,118761685950660),(1236,136905708282057),(1237,4686036006805034426433),(1238,495453139454443542),(1239,69827176570974),(1240,12617965620),(1241,18611301549299293467516058235602255888),(1242,972895730301067411),(1243,118209782145156),(1244,557140121105163047491668803734),(1245,4685972943763988234284),(1246,468426044132106278),(1247,495453138313469993),(1250,7969952822020266737724),(1251,69827377872990),(1253,118210990178457),(1254,1107986125592780823),(1256,869299194304921649),(1257,1148541614467752086),(1259,132506251657280),(1260,69827377897566),(1261,124807187562548),(1262,544758604907153001020634963993),(1263,15235055668),(1264,79169199546393),(1265,47834259333142),(1267,495453139454468134),(1270,1148541614467260563),(1271,16980287540),(1274,869299194305052817),(1275,1080943079768596521),(1277,69822679752751),(1278,4685981949313774182441),(1281,1121500773101920308),(1282,84122706640905),(1283,562996687296536635),(1284,972894631594369157),(1285,1080969473349263401),(1286,69827377872958),(1287,309519165997544756919897989124),(1288,1080973869852729385),(1289,1121500773102043188),(1290,118211795779737),(1292,3136320334185749331972),(1293,4169432588350818648072),(1294,2140020493476518051844),(1295,58337164770965571198763100),(1296,1837530776884428881),(1297,257510570782376071020819980296),(1298,4685972947612547407904),(1299,508942496047636512),(1300,3173222820734921252888),(1301,3173083187703512612868),(1302,279253416822448153),(1303,4575283472122610548780),(1304,436884902009765913),(1305,34088551653395),(1306,53332421550148),(1307,572010485097603104),(1308,106115690905654),(1309,140202699579596),(1310,16979533911),(1311,4575067281746565644332),(1312,378330957209452548),(1313,468428242014363689),(1314,391843407506776071),(1315,508960090381459488),(1316,328785314934104086),(1317,572019282331631696),(1318,12953329680),(1319,563003285440167968),(1320,2361457992901419450412),(1321,37782916774043436552929324),(1322,5111781310923520682971924109066400),(1323,4648867771589467684908),(1324,4648867771589669011500),(1326,68725651243067),(1327,9408965508355497582782),(1328,69827176046639),(1329,69825296998447),(1330,2292184663456304618860934349520912),(1331,33852284393686771224117264),(1332,2576143337577404545406726624821264),(1333,1139542110049198132),(1334,468412848314703913),(1335,34155991687203214269472790),(1336,69827377635407),(1337,68725651152941),(1338,68725651284027),(1339,2662705),(1340,57181181501447),(1341,468428243692281929),(1342,468428243826499616),(1344,18610672678221916912980718385530798089),(1346,572019282062852134),(1347,787368252881775604444546121774),(1348,69825297080375),(1349,69825297129531),(1350,69277554966592),(1351,120960709206212),(1353,4464472393944773500953),(1354,572024229395554336),(1355,572025876515348512),(1356,378330957544996868),(1357,3837359656632179695633),(1358,247720521641435143),(1359,57177356419077),(1360,347128891874316298711202260550556442034224),(1361,122604070346814),(1362,9408979012556504358964),(1364,972895723387936791),(1365,572024229395554366),(1366,69826370846779),(1367,97926828689898649003040838),(1368,2576175538527343797788370534998086),(1369,572019281593229374),(1370,14905541237433698803765),(1371,1819489987478298665),(1373,9298113876332685008950),(1374,9408839394920943370390),(1375,314465183056012789434441646124),(1376,2576175541549215593437579004493896),(1377,12953509940),(1379,116004651442244),(1380,549710667369640007403244544041),(1382,257520848127757985293758201929),(1383,1824027674583752780),(1384,1783495277937418316),(1385,563003286044188704),(1387,9076798001593969074199),(1388,11073388584),(1389,12953354292),(1390,981902929958609095),(1391,562985690569449504),(1392,508954592017981508),(1393,468404601037856804),(1394,8191327264457543311495),(1395,990904630581133457),(1397,3837359659931050475552),(1398,391853301903335431),(1399,11678285876),(1401,4132561604457372418052),(1403,35737819299887),(1404,468428241007689735),(1405,143617669132005410184198504452),(1406,17593863946245),(1409,563017030878896181),(1412,4612122903328390979609),(1413,4685909879624235933721),(1414,453136229485999194528864198726),(1415,314474552415622775944287592494),(1417,7969898751338826875026),(1419,14610384306913283522592),(1420,609131789255712102804559700118),(1421,562979093835259945),(1424,8191327264458147291289),(1425,136903627317393),(1426,7933059328379182063750),(1427,62128984285257),(1428,69826572435518),(1429,9865429032),(1430,118757994471559),(1431,37783101318059662709833774),(1432,16577495204),(1433,968380035038740532),(1434,6752080345311486861385),(1435,55313042283380487353983049),(1436,572019281593294870),(1438,123709823819977),(1439,2535603291679103700820683603165228),(1441,314474552378742799696000426028),(1442,3468379745206075965444),(1443,1842020078028251140),(1444,572019280922140745),(1445,2109610787862593415526467190202438),(1446,123709823836373),(1448,12282339380),(1449,563003285842878496),(1450,4612194978516762697760),(1451,563000535318634528),(1453,968384431541919879),(1454,990910679573143685),(1455,257517825259743560169148317712),(1456,123708816752773),(1457,12616892456),(1459,27203967239142594794635270),(1460,129756667912356),(1461,9076770979996205965462),(1462,436884902143926289),(1463,77078097798420454123044934),(1464,572024230469181495),(1465,123709555384525),(1466,9076798002144061571207),(1467,8302007728900203028615),(1468,139104396001444),(1469,436889297707253777),(1470,4686035998007800373303),(1471,139102651064473),(1473,15101239497),(1474,8302034751047589240992),(1475,138554573168781),(1476,69827377897534),(1477,16577232948),(1478,120960776315027),(1479,118761551634579),(1480,972865490711134217),(1481,563012081533165641),(1482,571992890495377430),(1483,4685864843627626668057),(1484,15053106167432971141196),(1485,9076798003793396162695),(1486,4169459613797343305769),(1490,37782363340203724858834988),(1491,1148538315999994006),(1492,224853684854790),(1493,224855832338438),(1495,292764215503224854),(1496,91816201044038),(1498,19647332212725034982252566),(1499,999917878962077875),(1500,136903493345433),(1503,16711876791),(1504,136902688039065),(1505,76171182090801048517583012),(1506,572025878663061566),(1507,57179302780975),(1509,123708816703633),(1510,4575283464424686731308),(1511,4685909891720541560857),(1512,1837528577726980174),(1513,38386715538020300621275180),(1514,88859885105833825941127174),(1515,37783433377475084505653318),(1516,4169401061505099178009),(1517,83569393803297),(1518,224855832567814),(1519,563003285440069692),(1520,9335133486711153532953),(1522,563017029805056045),(1524,9408852905718818726041),(1525,563017027187785773),(1528,563000534983090213),(1529,563000534513369133),(1530,572019279445549097),(1531,572019281593294921),(1532,14430150857),(1533,76473781971626089083576337),(1534,103366038814757),(1535,631423777755100336306609701014),(1536,572025879736885335),(1537,572025879535558743),(1538,17114832960),(1541,4612194960923569856553),(1542,468428242013986823),(1545,69825095983177),(1546,132504910110884),(1547,508960089911697440),(1548,1139533859148005463),(1549,562985691106394148),(1550,139103322169557),(1553,563012080190726176),(1554,1837521980522930254),(1555,468396903651024903),(1556,423386199433338905),(1558,47833654960147),(1559,33539064520742),(1560,57178296033327),(1561,495453140192780361),(1562,222656809082886),(1563,3837364160231941636103),(1565,10846928735012546469897),(1567,4648867771589668995111),(1568,3320805788221507256324),(1570,83568722632727),(1571,309510702373046268248740380676),(1572,47832447107091),(1573,563017029335531597),(1575,14905541237437054328885),(1576,106113677393944),(1577,1747425245675167748),(1581,7969957320676856627334),(1582,37478951158557066876256294),(1583,7969898751338826875013),(1585,307043285955930541509908742220),(1590,123709488275589),(1592,123709689569425),(1594,53332622811168),(1595,212949263467218826628199448582),(1596,16711876823),(1597,4575211414528975290444),(1598,16711868569),(1600,21761550277852453192908804),(1601,51133398310982),(1602,4169459613798484222000),(1603,14905261978522136944672),(1604,3837359664329499680836),(1605,468425493705203782),(1606,38083524775852071021019158),(1608,495453137306722326),(1610,999917878961954963),(1611,1135017065582633065),(1612,8191327264454791602311),(1613,3542193746401240399948),(1614,114912388505734),(1615,16711688304),(1616,4686036006805437251688),(1617,234200376306352132),(1618,1783478785128718412),(1619,9408965508355497320620),(1620,572024230469156911),(1621,4021822604766240997454),(1622,391847256133115929),(1625,69827377741871),(1626,572010484829167689),(1627,34088551882793),(1628,819724955532304406),(1629,468404601037856776),(1632,218258762801158),(1633,31434395815932269334568977),(1634,391843405828792327),(1635,51682885427219),(1636,7969961814378463568008),(1638,16712081504),(1639,391851654649405465),(1640,4685941416916590977065),(1641,16712081534),(1643,15053106176229332672544),(1644,38386973868998523199995908),(1645,436884902143983641),(1646,4685941407570742140969),(1647,17531453764975202066907140),(1648,309519165997400627436425879556),(1649,68726725238869),(1650,135802303840308),(1652,3837251556495415607321),(1653,69826572410967),(1654,113263121064103),(1655,4169464109700120789036),(1656,31434469625427112065499144),(1657,69827377856572),(1659,572025879736623159),(1660,38388006958735794878496812),(1661,495453139924344905),(1662,143617669242703890125752049668),(1663,17531453764978502212616217),(1664,3320765255823653019654),(1665,68723436593188),(1666,34088820334630),(1667,69827176439887),(1668,378340305340129286),(1669,495453138514796551),(1670,68725584339012),(1671,3837359658831538552840),(1672,69826370871355),(1673,3837283095438514528281),(1674,468412847844827158),(1675,38386973868998526354579500),(1676,508942496182009897),(1677,12550701108),(1678,69826370822199),(1679,572025878663061551),(1680,68726724976693),(1681,544974041510125590),(1683,2576175538829759688598221079699511),(1685,563012080190865453),(1687,508967238012370989),(1688,4612122903329531928601),(1690,572025328839942191),(1691,4612235519711716900941),(1693,887266307572621385),(1694,1010196855158192875277879296077),(1695,1819524072808636460),(1696,572019282062917694),(1698,67627347935270),(1699,4990022472863264961743147158880390),(1700,47832447131667),(1702,3136207731548534136857),(1703,123709353918617),(1704,2287643987311497232388),(1705,2535528999559530187260511503294468),(1706,57180443566087),(1707,57181181829167),(1710,508942496047505425),(1711,314470925711986937148620578848),(1713,319784162456428548),(1714,391858252457369619),(1715,468412297619251205),(1716,4169459613798484017169),(1717,4685909891718528180249),(1718,851249055560015940),(1719,8321941556),(1720,88255421988844984502124548),(1721,15089828510543649062916),(1722,1076464776828543126),(1723,563003285440045109),(1724,88859885087828774354337832),(1725,572025877991931983),(1726,15101255893),(1727,3837206520499544596516),(1728,68725584339004),(1729,30239925542934),(1730,15101305038),(1731,16980582512),(1732,1148524020066385974),(1736,572019281391706153),(1738,391835709717291015),(1739,124258303909940),(1740,968384431541919880),(1741,314474250848327227831791239244),(1742,68726725025851),(1743,124807321936022),(1744,5922721114836959459402475278508036),(1748,7383104139014942495836986222895145),(1750,4169450606598088564777),(1751,1148524020133937302),(1753,16980123760),(1754,57177826205701),(1757,563012082338471996),(1758,9408695262138332397718),(1759,508963937866588197),(1760,1819489987679658030),(1761,9187469457737461080260),(1762,8265006115322755514385),(1764,1639378441399410732),(1765,563009333156831302),(1766,66526292647977),(1767,243207575561093124),(1768,562985691106353184),(1769,66528037494869),(1771,222854899623056136559195734025),(1772,436900846203306001),(1773,19647295310230786880356356),(1775,571992890495377449),(1776,4169401060405856100425),(1778,84122707042440),(1779,4169459609948582707241),(1780,117655865196629),(1782,122608030015634),(1784,53332421566486),(1785,12282011700),(1786,544965794703155208),(1787,16979746868),(1790,67625804152854),(1792,4169459613796068098093),(1793,508942495712092196),(1794,7268562140733347536921),(1797,3837251565841264443409),(1798,436884902144081945),(1799,50583374045252),(1800,3837283095438514462745),(1801,4612122914325856264217),(1802,14905541204447678767136),(1803,9224371956932157210771),(1804,4686036006805034360880),(1806,562985691509088288),(1807,69825095983126),(1808,378315564046663684),(1809,25389656068923175989297158),(1810,216057591832582),(1811,571987392802971689),(1812,16980385856),(1813,3136207726600731697158),(1814,30240126869526),(1815,9372080965826292457557),(1817,1013427024415604872),(1818,51682885574707),(1819,391851654179528729),(1820,131954817966121),(1823,4612194978517299568672),(1824,563003284903239712),(1825,572019281391968329),(1826,436896997912944662),(1827,4649079440771954163756),(1828,572019278774345750),(1829,14905478154053365456928),(1830,328793012119568409),(1831,328784215422476295),(1832,40878264097695863098152565068404097049),(1833,59927746158624),(1834,129756533653668),(1837,309503447969474753250602401796),(1838,562985691240636452),(1839,831929559901807477600748306448),(1842,14698610901),(1843,16711950460),(1844,563003285440143392),(1845,7674777889197714972805),(1847,4685756755037546512428),(1848,4612194969170645196841),(1849,9076798001594171441305),(1850,210474894029341685010047090692),(1853,37783101264013718066831385),(1854,160532187676709),(1855,572010485164662857),(1856,27808430148951558582378502),(1858,38388006895683750760710169),(1859,27204041026120539168776201),(1861,97926828689894800309157892),(1863,120960709206149),(1865,8302034751048126169233),(1866,436896997912944672),(1867,14942425702990713929806),(1868,123708816695429),(1869,9408911456361728368806),(1870,139100167708724),(1871,1139528367697231896),(1872,16980295892),(1873,594271672232197614029959929894),(1874,9408708775686329204896),(1875,4132561602807366795308),(1876,116556353568855),(1877,14227513369),(1878,1967626491485306554723745220673542),(1881,309514329667076999896604573728),(1882,38388006873149258003284014),(1884,292768064666279959),(1886,900819989153259574),(1887,1148536116775346377),(1888,631423777828887307653108580524),(1889,123315045791160495952724012),(1890,563003286044237856),(1891,15053011587992103034956),(1892,468412848515964960),(1893,563017030140936269),(1894,2109610787862814789968349610188870),(1896,31435650361178962618818585),(1897,74357129228999521345134630),(1898,1751935993403334700),(1899,178125984563269),(1900,2576175538829759720132764454305838),(1901,100067236438153),(1902,68010268689594547875405984),(1903,31435170597194464908951558),(1904,571990141984759834),(1906,14362312789),(1907,2535578531971291479010751478612009),(1909,314466089934835922396606816260),(1910,105015575634054),(1911,1008922871206420505),(1912,1144030862040801305),(1913,4685941399323599511577),(1914,314474552489441285133971152949),(1915,572014330972094511),(1916,69822679760943),(1917,1139542655241158743),(1918,68725651234869),(1919,309518863323345474196097916981),(1921,7969961830873016877108),(1922,123709286195287),(1923,9371959417022582866041),(1924,123709421158521),(1925,15101075568),(1926,74357239914028594380767382),(1929,136903762026520),(1930,18135842874295424141959174),(1932,118761551708366),(1933,309512213788597724866498904108),(1934,38388006891177951707627582),(1935,307038449625372706996845379616),(1936,1139528367697559616),(1937,9187455935386055524416),(1938,16711139392),(1940,9408812373322709434566),(1941,1121506265894813760),(1942,34156176262740237086933000),(1943,17531453764976303055118361),(1944,37781071932996831668412441),(1945,279807093712967188693767290924),(1946,123709555384467),(1947,819724959559327809),(1948,4686035980413466746912),(1949,72542264440274665255387161),(1950,6571810230749138825169523169632326),(1952,508960090381541455),(1953,563017029201076269),(1954,4686022496006152257583),(1955,18136064248735107538690054),(1957,544997682218082321),(1960,123709488275657),(1963,13429792697192867651637),(1964,110016861820450413839032364),(1967,172884214058004657791356654391719614857274),(1968,11006279731),(1969,19647369106213182938324996),(1971,16980000820),(1973,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c69783d71799 0xc5418c86590b6e 0x2652378c5210626 0x16741b8848b1916) (w 0xb740778645092e 0x1bc4706860d176a 0x109432384810c2a 0x2444269852109da)) (q (w 0x24ea322c62d02a6 0x19144078377041e 0x54c48884d3102e 0x1e6c40987770faa) (w 0x6bc4cb84751002 0x1ebc30d8433099e 0x2240ed41af8f6e 0x9d63c08ad904ea))) (q (q (w 0xb9c27b84eb0aa9 0x197423ac7bd0867 0x1c1c35982748c8b 0x13ac16e87b109ee) (w 0x19743de84f70aaa 0x9d2322c1af0c8a 0x1b8c3ae407f80fe 0x82c03f427582f6)) (q (w 0x6bc32281550cba 0x19746bb8c9680ff 0x1f5632e81ae8c8b 0x1f54001889100fd) (w 0xa9c1a98d6c80ff 0x15c23efcad90a0a 0x1ef22b8c59d06a6 0x1fe3ea807f0fbe)))) (q (q (q (w 0x197464b8d770fbd 0x11d203fc1af00fe 0x11d63ea807f008a 0x2654686857119c5) (w 0x15541f88e690006 0x1e522b8c4f70ab2 0x111a3efc1530012 0x2bac53e83530ac6)) (q (w 0x338c0718af2901f 0x1142b848919a1a 0x1f5423a86470f7a 0x163c401447580fe) (w 0x220c0d589408ae3 0x1f5656c82890d66 0x3bc24c860b053d 0x3b0c16e86f9175e))) (q (q (w 0x156429083f109d6 0x29d42aa8e6916ae 0x1f5475e804509ee 0x174c30a865d192e) (w 0x186c267864515b2 0x15c607485709107 0x10c2479c6170fa9 0x9ec0ad8115073e)) (q (w 0xd2c11e8213055a 0xfc476186f90632 0x15547348b570ab2 0x1ac408ac4f714ea) (w 0x15c464b88f31d7a 0x11d43228ad91106 0x1fe0d785d300fe 0x6be47b8dd11ec5))))) (q (q (q (q (w 0x76a109ce5d0032 0x346c12f889d0c12 0x8f656c83b115de 0x2be203fc07f0f65) (w 0x1fc3d7439f8bd6 0x6be0d78e5c80ff 0x228a03fc07f0f6d 0x1aec03f4431821a)) (q (w 0x58c66487ac88eb 0x15c64f68657095a 0x1ee44c9861f080d 0x3bc42d831519be) (w 0x18540d7814d0256 0x12b432b857101be 0x6be073853d13da 0x6bc203c1870f69))) (q (q (w 0x10c20d7c47500fe 0x22146a94431895a 0xf1c10c81a707da 0x3bc74c890910b6) (w 0x37c64c812b001e 0x12b408c80e710f6 0x4aa2b8c27d0cae 0x19164f68657095a)) (q (w 0x216c10c81a70d3d 0xb8c32280ef1212 0x1f840b1857105d6 0x27b411886570862) (w 0x11d40d788330a7a 0x6be3be807f0c36 0x1f8a218c65f1015 0x58c32b8cc90ae2)))) (q (q (q (w 0x152443489ed0462 0xb9c0c388030a7a 0xdfe1bf857e8463 0x8c42b8c0e50f31) (w 0x1fc0d787f10862 0x32643048132835f 0x14f44f684ad02c6 0x2941e3423180fe)) (q (w 0x31c401d80c50136 0x26405181ea8137 0x24cc2af803b018a 0x185403a809b078a) (w 0xe3c70b8d468077 0xf141e1863108d2 0x35c2ad40998c2a 0x2d845e5800f01a6))) (q (q (w 0x1eb204dc3c7071e 0xd6400340a387aa 0x4dc08f86cf0752 0xa0c16985dd055e) (w 0x28cc6c086251b3a 0x1bcc1ba80a6814b 0x7aa053c4171862 0xec13380d384ba)) (q (w 0xee3bd8ad91a36 0x178a06bc1670ef5 0x36046778441082e 0x15f4158425d9726) (w 0x16842f78b6f0bc2 0xc54189825d0a72 0x35743bd425d8632 0xd3408d825c84cf)))))) (q (q (q (q (q (w 0x361404c809a8787 0x14f41e1864907da 0x2e4c1548d810c2a 0x357406b8267062a) (w 0x357406b803b132e 0x342a01dc78f0146 0x26e6ce80a50bae 0x2e4c04d80a70881)) (q (w 0x8fc51983491a56 0x1e3c051803b068e 0x11ca01dc7b9132e 0x17842f883970c6e) (w 0x16f46ab8ec90bc6 0xba419f833d0e2e 0x1acc3d6409b85c2 0x30d431f40a385ba))) (q (q (w 0x29e19f895f014b 0x99e3ee895f1c55 0x99c08d8d4d0565 0x28c17482e1014e) (w 0x8c43c7803b0f72 0x101c23a81af00fe 0x1ecc3d887af00fe 0x28e0ca89e68077)) (q (w 0xea053c2751eb1 0x198401dc07f0cd2 0x195c094407f8f7a 0x1eb40b0886f021a) (w 0x33042498846835f 0x8c613e8d8101be 0x9f4118839f0985 0x99412d8aa08463)))) (q (q (q (w 0xb744c28351046a 0x120427b84250462 0x1edc3dc8b930c2a 0x6bc4cb802502c2) (w 0x6be01d807f0f62 0x1ef2113c615044d 0x1df411342678cc2 0x9d60d7803b0f5a)) (q (w 0x21fc52c82211a15 0x37c07385af19be 0x1e845c9823105c6 0x39413e84f717e6) (w 0xa82118c5710fb2 0xdd45db8b670dca 0x286c1d3837106f6 0x23d429080dd0242))) (q (q (w 0x1ee427b842508ca 0x8c43d887b70f1e 0x133c240833b0c8e 0x6bc03f82750c36) (w 0x1ef203fc03b132e 0x19ac03f41af8cba 0x1ecc01d866d0076 0x8c62db8a5e80ff)) (q (w 0x19ac03f89971bd1 0x3a1a01dc7b30076 0x83c57083a707a2 0x1caa03fc377084a) (w 0x9d63d6803b0962 0x371421586f10aad 0x4bc077885b0482 0x53425886150c5a))))) (q (q (q (q (w 0x1ee43de8d9902be 0x1ebc6cc814d0866 0xec0478275067b 0x21e409643978f6e) (w 0x37c0738cdf01de 0x13dc77f8bf305c6 0xe5432e89a10ffa 0xe7e2e9827d0962)) (q (w 0x1edc1cb82750076 0xe5c1cf8206872f 0x9d63db803b04ea 0x1df21cbc2531ad1) (w 0x1c4007427584ea 0x27b432f808f10e6 0x1df401d82750cd2 0x92c67e42758f66))) (q (q (w 0x9f47068a31062a 0x92e0a980e10fba 0x1c5c31280a71a05 0x28c41a4821501c2) (w 0x29e17381531ba2 0x208c40e8d7707c9 0x239a1cfcde90b12 0x4c42b6883707a6)) (q (w 0x1ed41f28457056a 0x1edc1ca80e70ba6 0x101c13a803b073e 0x84213ac7af04ea) (w 0x9d43d942118b66 0x8bc51d8a5e84eb 0xfac10881eb0456 0x2343168ad903a2)))) (q (q (q (w 0x5fe30a817e83a3 0x8ae3de82750f5a 0x1564215815f0f01 0x53431a87e91576) (w 0xe7e25889cb0e56 0x1c414f828d001d 0x38c6238ad9005a 0x1e0416e808d01ba)) (q (w 0x305c3e983f109d6 0x2aec0a98a4f15a6 0x174c1ca87950fd2 0x8ac1cf83d50c6a) (w 0x1faa038c2750076 0x9d40d7882d02fe 0x614007422b80e2 0x4bc08581070f9e))) (q (q (w 0xe7e04784b1051b 0x114c5ab88911329 0x54c1e1cad307e2 0x2aec1cf879501aa) (w 0x18d400183950fd2 0xec323822b0faa 0x1ebc038861504ea 0x84406981d080e3)) (q (w 0x1dec56c8d1b061a 0x9d401d862d17f6 0x272a069c7b70f7a 0x343206ac4f709b6) (w 0xfc439186c71dae 0x15546118559162e 0x13dc53a87dd182e 0x1edc06a8395008a))))))) (q (q (q (q (q (q (w 0x34e038803b01a6 0x76c0a682dd1225 0x35604789cb054e 0x7463c782a9073d) (w 0x7440a983c31c25 0x13dc00183950c8e 0xec06987b70d5e 0x1e5a038c07104ea)) (q (w 0x1c43d740d3873e 0x22844e540719bd2 0x142476e41d18a92 0x23439e8167076a) (w 0x1e3a108c4a90892 0x14f414b41d183a2 0x10d42e782868457 0xaec0d5853d1b2e))) (q (q (w 0xea143c2890c2a 0x76a0e8c07103a2 0x21c359828705aa 0x44464a800f030a) (w 0x174c254853d0fda 0x246c78d85e4810f 0x276c2b5411199c6 0x17842de8110850f)) (q (w 0xb8412982870b3a 0x3cec3c082dd05d2 0x2b642e983d50422 0xa1a043c0870a7a) (w 0xb8408882978b3a 0x3574129824905ba 0x8444f087dd0ef6 0x74404387bd15b2)))) (q (q (q (w 0x1c432f803b0a7a 0x1ee2043c7af04ea 0x1c603880870cd2 0xd841d582050b69) (w 0x21e56c84470ad6 0xea038c0711bd1 0x1c456c806f01aa 0x1624038406f84ea)) (q (w 0x1c4037830681ab 0x12c41ea828c80df 0x11408a41d1811e 0x2b643ea82118f2a) (w 0x185403881d10f3e 0x1bc32e87bd01aa 0x34a037c2750076 0x9d401d806f07aa))) (q (q (w 0x2b6408a87b680df 0x1ef43d68119008a 0x81c30a865d0faa 0x1bc13a807101aa) (w 0x19a4103406f8f5e 0x1f3a037c06f00e2 0x23c57781d7035a 0x162419b881c81a7)) (q (w 0x23cc56c883901a6 0x1bc03882750076 0x8f4108879e81a7 0x22c206ac5d315b2) (w 0x115c15a8ad307e2 0x1f9c27b81531c26 0x54c08a41d18fd2 0x2eac3ab8532822b))))) (q (q (q (q (w 0x248c15a838106fa 0x74408a881b1852 0xe543238ad901aa 0x19743de88f30ba6) (w 0x1bc03882750076 0x1bc20387af01a6 0x158c45b406f8f66 0x12c404788a880e3)) (q (w 0x374c3da803b00de 0x206a069c77d0f72 0x16ec1bf40d59ba6 0x167c50785eb0d1e) (w 0x2f7c6c086410c7a 0x9c44fa411589ee 0xff44248f2883a3 0x365c043860b06c2))) (q (q (w 0x276c443829f088e 0x76a043cad90602 0xa5a046c271011a 0x1984043420785ba) (w 0x21e03780d30076 0x5442158a4f04cd 0x94001879d0f0e 0x34c56c808d0b12)) (q (w 0x1bc3dc808701aa 0x1ecc04384070076 0x3b9201dc06f0cd6 0x2c41a5406f9aee) (w 0xefc39785750c7e 0x21e21181530836 0x1ad2046cea10f79 0x6407584871daa)))) (q (q (q (w 0x1ba42c286f88163 0x28c466b8dd1047e 0x2442069c2e702a6 0x306a06ace41194a) (w 0x329a108c27d1ec6 0x9260f283351aea 0x222c52f84d50285 0x67c46541438572)) (q (w 0x94c0df869e84a7 0x1b8416f824f084a 0x18b432c83131a32 0x9d61278de70b6e) (w 0x94c2dd8cc10e65 0x14842a984ef09ea 0x93c2128de704ea 0x1edc3dc87b10c2a))) (q (q (w 0x52401542758076 0x1c241b1809d05ba 0xff4422834d0a3e 0x125c4fb8add070a) (w 0x18b401d808b192a 0x14c08684b1174e 0x3cca045c10d0116 0xb7c2778419145e)) (q (w 0x289c2aa855705ca 0x2762cb824f0c6a 0xf2404e83eb1331 0x22c2908543078e) (w 0xec3d6810d174e 0x50a045c2750962 0x22c3be409d8492 0x7e2045c7b70f72)))))) (q (q (q (q (q (w 0x379c12983450b76 0x1ed20a1c24f084a 0x1edc10580e90116 0x32dc18981428117) (w 0x18542cb862d0f62 0xcf4135878e8287 0x5d40bb80510de6 0x38b47018df5062a)) (q (w 0xcec13e8af7196e 0xec2cb824f0116 0x3a8401d808b0286 0x50e10587b70f72) (w 0x3bc6fa8a050fb1 0x50c4118e2d049e 0x2402045c03b0116 0x22c3d7414386f6))) (q (q (w 0x1ec20fcc6610293 0x82e29087bd08ca 0x4346d786050139 0x1df43238a390f5a) (w 0x2760a481f90416 0x1df425886730f59 0x45c3da8149013a 0xdc4233409d8076)) (q (w 0x185424c84970c06 0x50c05b887e8293 0x2962105c5971c5a 0x21fc08a8037178e) (w 0x2c6c08b820b01ce 0x37c7168cb704fa 0x2743de80e50b2e 0x7e4045803b0c8e)))) (q (q (q (w 0x27653c8a2a8117 0x22e3db808b0f71 0x8bc0d941158d76 0x12e02586591b7a) (w 0x12c3d783131815 0x159408686030c16 0x14f430a87ad17d2 0x19b401d81150116)) (q (w 0x1df2025c77d0116 0x38b40778149095a 0x1644045853d0096 0x3bc0a4404b8076) (w 0x12e02587b8822b 0x12e02584070115 0x6ea045c15f15cd 0x29620afc29d08e2))) (q (q (w 0x189426141b392c2 0x3bf437941bb85c6 0x8be06f81f98d2e 0x1ed213ac0451221) (w 0x2234445428d822e 0xa5e1448009021a 0x1e440fd8c5d1a31 0x109435381bf1b5a)) (q (w 0x191c3d88e03033a 0xa5c3d680250b2e 0x12c3de803b049e 0xac41428c8085ab) (w 0x52423380ef0066 0xfac1e34335833a 0x5419a85430a82 0x165c3bd8e031bea))))) (q (q (q (q (w 0x12c41ca824f0c5a 0xa5c3d6811905aa 0xec2cb8bfb049e 0x1edc02587bd0c5a) (w 0x32441898230852f 0x1eba118c19d0566 0xa5e0258025052e 0x7fc51f87dd1add)) (q (w 0xb1c52f85b70bc2 0x114513834b0626 0xbc216ac597049e 0xbc60ff85a90e22) (w 0x12c01d829705a9 0xf3c17842d58c5a 0x297c2db88670bc2 0x289c1a58313058e))) (q (q (w 0x16c2178c24f0b2e 0xcec30d855509da 0x1143db8a2705ba 0xa5c16a85211476) (w 0x1ef460287bd0076 0xb560908df4852f 0x1c5c10c8bfd0385 0x4466708110866b)) (q (w 0x380c6fa85bd002a 0x165c695824f0a2a 0x186c19d868c866f 0x1eba19ec2970c6a) (w 0xcf40258345804a 0x67c02a8f2c86c3 0x3744ca8c4719c6 0x1204323878f01c6)))) (q (q (q (w 0x15642108419084a 0xd8e27b85970aaa 0x32c01b811d1901 0x177464889bf1bea) (w 0x2a7c4738ce30baa 0x165c0ce8ed308e6 0x10ac210842509ee 0x32442eb8a5286ff)) (q (w 0x268c0674385848e 0xe7e3d68289019f 0xf0e19e87af0096 0xe121bfc41906fd) (w 0xdfc0df82d50236 0xf0c3c784f70b2e 0x12c01d836106c6 0xd8619e82970c2a))) (q (q (w 0x48464885d91be9 0x154c3c7839f0236 0xd143d784f70b2e 0xcf41b085210aaa) (w 0xa5c27b803b0096 0xcf600487ac852f 0x1f7417482e10221 0x4461278597144e)) (q (w 0xcde68c82e1066d 0x1eda088c1111c05 0x93c16a4297852e 0xd2c17480a485ab) (w 0x29654e824f144e 0xa2c1d7897d053d 0x14242ae84e315ba 0x1eb20a0c14b0282)))))))) (q (q (q (q (q (q (q (w 0x12c14b84ad0456 0xdc4301850a8457 0xd8629e8d230462 0xd821b1c0590389) (w 0xd8629e814901de 0xcdc088833f04b9 0x1ec43d78597049e 0x9430a814901de)) (q (w 0x1ef401d85970456 0x326400780110cbe 0x27b429e84ad0096 0x39542854111852e) (w 0x212c0158371170e 0x165c0ce83690322 0x444589808501de 0x14f401d8c99001e))) (q (q (w 0x12b432f822b13da 0xa5c0b1804b052e 0x14f45d389b88057 0xd2c04d8a268223) (w 0x93c3d680090f62 0x197c3de804b0c8e 0x1f0401d82970b2e 0x25c3bd409b852e)) (q (w 0xb7402880630282 0x32544db8a270246 0x1ebc3d68ae50012 0x2e14088866d01de) (w 0x12c3c7809b0952 0xac14b853d0076 0x26e015878e80c7 0x44640580691be9)))) (q (q (q (w 0x93c08882d50149 0xa5c32f803b00c6 0xa5c33687af0136 0x4462548360814b) (w 0xa5c2cb8063014a 0x120408140638076 0xd2c35b40a5806a 0x1a4c36080a51446)) (q (w 0x234409180cb006a 0x38c0b38ea31416 0xac031878f029a 0x5a401d82970b2e) (w 0x1fb2015c063052e 0x330c38b40358152 0xd2c17082e901ae 0x165c0a68647144e))) (q (q (w 0x197c50580350d6e 0x26c031804b02ce 0xaa01ac03b052e 0xec2cb82970222) (w 0xa5c0318169006a 0x454118402b8f72 0xc0449740358b22 0xec015828c8097)) (q (w 0x18c6e6881c80c7 0xae3d9803b0056 0x35c2031c4f9148d 0x2a7c4ae811d0dbe) (w 0x98417b8ea48137 0x36bc302828f0492 0x291471040a582d6 0x36d46d040a984fa))))) (q (q (q (q (w 0x335c17486e9080a 0x93c66d81531462 0xf3424640d78b2e 0x188c6d6891b0c82) (w 0xba429c85a10bda 0x1f340e34111849e 0x5060348a22822b 0x31240e380310d39)) (q (w 0x3e4088863f033a 0x35442cb824f1b6a 0x165c12781111b6a 0x24513403181f2) (w 0xd2a088c8d305d2 0xaa0a4cc0b0012 0x232c3484167835e 0x2bcc38b87590432))) (q (q (w 0x281c2b681751166 0x37c4a184730d32 0x5a617384f701ce 0x5ae5f98af30ad9) (w 0xac2e9864702d1 0x5a63db81670076 0x338c00a83a115e5 0x26540e181c7146a)) (q (w 0x155438b83f10432 0x242ac8b571cd2 0x174c3238a750f5a 0x120427b803b0056) (w 0xec2c8816702d2 0x37a42c8803a82d3 0x1e520b4c7b702d2 0xaa115c7e1004a)))) (q (q (q (w 0x9263d782318cd6 0x37343da416982d2 0x2f7c58d8ea684bb 0x986173827d0ada) (w 0x2fc2146ced518a5 0x70c00a828d05d2 0x190214bcdf5033a 0xb5627b8bdf1166)) (q (w 0x59c13084f7052d 0x174c0b483150632 0xec2c8803b0056 0xbc072887e84c3) (w 0x3bfa14bc0df01ce 0x71c0e0859b0536 0x2c6c3eb8909052e 0x39c13e81bb01be))) (q (q (w 0x1ba473e840c852f 0x18943ac87630d36 0x13dc31e82d50bde 0x1b8c38582ec866f) (w 0x30fc0e1817d82fa 0xac2176c337058e 0xbb2142c2850196 0x1562176cdb5052e)) (q (w 0xcde1d0806702ae 0x1c8436d8c3506b6 0x66c19287150e32 0xf4c0fd81c30392) (w 0x13dc6da8bdf0c82 0x14d21b0c1dd03be 0xdfe1ad83b908a6 0x1c8436d8747066e)))))) (q (q (q (q (q (w 0x254c38a871901ba 0x338c421819b064a 0x7dc0ff81c30392 0x77c27b8db506c2) (w 0x70e14b82ed03ba 0x2f7c320801b15e5 0x47443f41c989ee 0x2bcc0ad42ed805e)) (q (w 0xbb473a82b108e6 0x30fc0be81c1050a 0x724163829709ee 0x27a0adc1c30b36) (w 0x56c52881970026 0x166c14b81c9058e 0x1c4c19240138386 0x19041e9835b0e3e))) (q (q (w 0x166c27b864717be 0x1d1c1bf409f8076 0xc9438a87190e42 0x27c0ff8ce31086) (w 0x166c24084f70c8e 0x27e0ee81df0076 0x210a0adc01b17bd 0x27c0ad81ff0036)) (q (w 0x191c24081c30026 0x5a401d802b0ba6 0x9740b384f704c2 0x13ec49440138076) (w 0x1eda04fc63d0c76 0xb8419a40138026 0xac334801282b7 0x174c78587fc8027)))) (q (q (q (w 0x5f6334802a82d3 0x59c0e0c2e70679 0x1ebc009834b068e 0xbc65141c38462) (w 0x2ffa0e4cdb51bea 0xacc2db837101de 0x18540ce851514da 0x8c60e180130076)) (q (w 0xfcc2bb839d0171 0x37d40ce851514da 0x13dc6da85530006 0x4c01585d30c8e) (w 0xf1c1e485210076 0x8c43db85410a86 0x1eb205cc1c302ce 0x7041a341c39132))) (q (q (w 0x28e43d741c18696 0x4c0b381c10c8e 0x4740e440b98172 0x36d46a8803b1bea) (w 0x2e401d8013196e 0x59a05cc0030f6a 0x2e4009834705d2 0x9f458d40138492)) (q (w 0x18f40ff86388173 0xac33480128383 0x3b0a009c03b0b22 0x39a42ac8e5f082a) (w 0x1cfc3ac82d50686 0x29d437b869b0df2 0x90c3db81c989ee 0x93401585d3046e))))) (q (q (q (q (w 0x9240b380130076 0x93411b81c88027 0x4a0b3c4f714e6 0x3cc2009c7b302fa) (w 0x1a320bec319062a 0x1ca0e4c61b16fe 0x118c30a8e7316ea 0x7240094073894e)) (q (w 0xc4c06d85448393 0xf5c2ef85b714be 0x118c49e805f00ae 0x37220ffc6150026) (w 0x122c3a48e530ebe 0x134c0ff8c7b0a06 0x54c488852103ff 0x1f8c3ca84250eee))) (q (q (w 0x11bc3f587e90fc2 0x18b431a89970026 0x257c37885a68463 0x2dc21289110eee) (w 0x18d45ed87b90f1e 0x1edc4cb86150c5a 0xb9416f8cfe8493 0x1e64125825d95ee)) (q (w 0x92413e8807100a 0x9260e482310f5e 0x16743458a6b0991 0x16dc64285df046a) (w 0x13b421289970c36 0x70c185895484c3 0x24f4028826114be 0x1ddc48884ed0a42)))) (q (q (q (w 0x1f8c3ca84250fbe 0x18543f587e90fc2 0x18b44cb81c908c6 0x30ba0e1c2490026) (w 0x31ec51f8c8b0afa 0x1a2c2ce848b0bbe 0x18341a582dd047e 0x13b426986f10692)) (q (w 0x11bc30d89110ab2 0x1094009862d0c6a 0x18543d08045047f 0x54c30a823e84c3) (w 0xe7448c8abc847f 0x194540429786e2 0x98411f87b8858f 0x186c34681c30492))) (q (q (w 0x1edc3d889970392 0x1c9455741c38f5e 0x926251896a847f 0x4c30d81c30d1a) (w 0x9864c8878e8387 0x9d43cc42d58026 0xb540e142758f42 0x43441d812e85db)) (q (w 0x18540098b25094e 0xbb429082750617 0x70c185879f0386 0x23d421281fe84eb) (w 0x4c23787b11222 0x18b431a899702a6 0x9d40e187b902fe 0xcc20bfc61b0d1a))))))) (q (q (q (q (q (q (w 0x5fc3dc81530a42 0x5fe3d787b704ea 0x9240e1c61b0d19 0x1eb20bfc01302fe) (w 0x85472086c7062a 0x37441a4810f0f62 0x26620ffc2e711f6 0xfb43de81ff1316)) (q (w 0x3274083838f001e 0x39cc24c8b75008e 0x4c2318615094e 0x1e940228212808f) (w 0x5fc32e80470f2a 0x4fc41f8132808f 0x2dd45958f03001e 0x118c30a84a71112))) (q (q (w 0x4c023878f027f 0x7fe1b6847a808f 0x3c42d831300e6 0x12645ba80ef020e) (w 0x1f843cb84a7027e 0x1ce00984630c2a 0x11e03980470f6d 0xd3443d81ef0c7d)) (q (w 0x36c34e8dc11c1a 0x257c13e80e115ee 0x1ce0a987ed1016 0x374405380e10421) (w 0x191c0a980731a62 0x5fc32e87b70ba6 0x6bc0bf4073808e 0x33b4024849e827f)))) (q (q (q (w 0x1d44ca83048423 0x9a41e384c909a2 0x2b644078d1b0b5a 0x4c3d8858f0c8e) (w 0xf1c28680990422 0x16b423186150902 0x132203acad90026 0x127c0248099807a)) (q (w 0xa5c36e42138716 0x11bc091893d1532 0x92600984630c2a 0x304062813d053d) (w 0x8b421e81e50b96 0x13243bd81b51dda 0x84c124805100ca 0x2b6468d826900ea))) (q (q (w 0x1ec4720858f12be 0x4c08c84630c2a 0x5fc09f87ad02a6 0x11e3db8073008e) (w 0x1e544f68c6d001d 0x196250846311de 0xc4c52f861f1389 0x118c173806510b6)) (q (w 0x102c4e980ef0942 0x1ef400986150a32 0x19600982610cbe 0x216c18981ff14bd) (w 0x2c944f6800f0fc2 0x3bc47780650f2e 0x118c47c840b13a6 0x185400985190942))))) (q (q (q (q (w 0x1e8416e817080cb 0xdb400789ed054a 0x11e427689a715b2 0x1ce23184a111de) (w 0x3c1d189ed0f31 0x269c1a9836d00e6 0x4c23184a111de 0x197c03287bd132e)) (q (w 0x18540bf851906e2 0x20c45440658026 0x22a2039c4a710ba 0x118c03940758cae) (w 0x196032878f0026 0x2f417b81ab1d35 0xaf41c8847a80e7 0x24e452f83530c0a))) (q (q (w 0x2f630a83710816 0x99412d832b1d81 0x33b402084c88183 0x84404c4041871e) (w 0x23c204cc041093e 0x8d41388c8508a2 0x124021803d0992 0x118c30a838b093e)) (q (w 0x5fa01ec9970026 0x3c52021c0131afa 0x6cc0d3887b1b7e 0x242410c827d084a) (w 0x4741d34049932e 0x1854077849f06e2 0x316212801308c6 0x191c062804910b5)))) (q (q (q (w 0x10c4cb80650676 0x1ec43dc87ad0f6e 0x1ca024c0430cda 0x29343bd8a550102) (w 0x3bc3db842516f6 0x186c11480c1112e 0xcbc03281190c2a 0x10c02486610d56)) (q (w 0x20404b816480e7 0x3bc5bd877b04e2 0x2f43e5849f001e 0x19400984630c2a) (w 0x10c355832f132e 0x1ee43db80730092 0x126021866d0f62 0x30402080991a8d))) (q (q (w 0x10600984630c2a 0x102c17f832b14bd 0x61424f82a704da 0x10401e800f0226) (w 0x46423186151656 0x10c024866d00ca 0x10c33687b70026 0x10c02482270f72)) (q (w 0xd7c1e3403d8f62 0x4c75f84a30272 0x6240ed403d807a 0x10e64d87388083) (w 0x1562024c40f0749 0x34ec4ca40659e3e 0x11e02387ae80e7 0x128c09c835f15b9)))))) (q (q (q (q (q (w 0xf403b80468103 0x19ac01e40478026 0x4a023c0470133 0x6bc01e40bd80ee) (w 0xd4c54d878e8183 0x44e38384ed151e 0x95c08980a70f31 0x4c32386330dfa)) (q (w 0xb9c1a68349042a 0xf42e980451ba2 0x30400989910552 0x24ac69040c1808e) (w 0x3042f3411383be 0x1252060c7b7007a 0x304040c4a30102 0x30600984630c2a))) (q (q (w 0x2641cd80a70acd 0x191c44f8793017a 0x264401e865d0ba6 0x30402382a90026) (w 0xa8c0c289b68133 0x26433582891292 0x19a401e8615008e 0x2dfc3de403d807a)) (q (w 0x26631a81c2808f 0x41c0078a091151 0x118c2538b750932 0x30600981c90c2a) (w 0x18547168ad708cd 0x118c31682310273 0x30401e85910026 0x18b409c413d8386)))) (q (q (q (w 0x240a09cc8270fd2 0x20b44058e2d15ae 0x4f433087a50fda 0x4c23186150272) (w 0x4e601e85910182 0x277406d84ed03f1 0x39c472881bf01c2 0x1f8c3ca8143084a)) (q (w 0xa1209ec4630fd6 0x1e64105813f833a 0x3143d841658f42 0x31601e85911c5a) (w 0x3bf20b8c4ed1df9 0x30c457d875d1eae 0x1a40e380f104d6 0x314403819d1c5a))) (q (q (w 0x9f405c816501c2 0x18540098481027a 0x4e43db803d0b22 0x118c30a80810182) (w 0x54c72840c18026 0x1e546c484250fc2 0x118c30a87eb0fc6 0x3c60be81b8818b)) (q (w 0x297c18980450695 0x10941278b9d0b6e 0x1e943cc87970c5a 0x4e601e80131322) (w 0x4f6212894f1ca1 0x118c30a81390f62 0xf450880130182 0x3814547413984ce))))) (q (q (q (q (w 0x54c7288be1052e 0x201c3d086610ff2 0x26442318615105a 0x4e401e8a110026) (w 0x185404041398182 0x33c20b2c01308c6 0x1fdc127804500d2 0x2014413879f0cc2)) (q (w 0x59450881391046 0x4c0608991007a 0x3a3c0b886f68273 0x50c0df80db0d3a) (w 0xdc424f89b701c2 0x118c2128e711206 0x4e416a86150f62 0x1ee401e80130182))) (q (q (w 0x4c23186150102 0x3060d780818f6e 0x4c23186151171 0x397409f80b08273) (w 0x1a5405c801308de 0x20401e81390f2a 0x235c4b740b18182 0xa5c720810f082a)) (q (w 0xb9c0a980e11ca2 0x4c231846f0c2a 0x4e63d7803d0b36 0x4e43f180f10fe1) (w 0x304058866b007a 0x4c04080770102 0x30409c878e8163 0x1ec400980b11322)))) (q (q (q (w 0x20403b80810cd6 0x1faa040c7b70026 0xdc41a98939006a 0x4c2538e73142a) (w 0x1e3c01e859b0c2a 0x26a01ac7bd0c5a 0x166c058ca49033a 0x1ff2078c03d0183)) (q (w 0x314078815313de 0x20400980350232 0x92201ac03d0b36 0x6bc01a40c5953a) (w 0x22642fc40358f62 0x48c14b80ef1d3a 0x2a9400485631ca2 0x1a409e882d0ff2))) (q (q (w 0x264423186150f1e 0xf42cd82890026 0xbc440340f1835e 0x1fc4316865d0012) (w 0xf401a80f11016 0x4c5fc82670102 0x49404cc099006b 0x297452b40f18102)) (q (w 0x13b46a88a6f14b2 0x127c0778a8f0036 0x286c738837106a6 0x185432384251206) (w 0xf4034801308c6 0xf403480c48273 0xe7c09c87b8818b 0xf4508803501e2))))))))) (q (q (q (q (q (q (q (q (w 0x1ec404080990676 0x3c642098e6a806b 0x41c00783a30f02 0x2dd41b883530e0e) (w 0x39cc50a89690932 0x118c3ca822b094e 0xdc40778d228133 0x18542538e730932)) (q (w 0x1e3c01e801308c6 0x20400986150132 0x1c9a04cc03d0b36 0x3a2c07680f18d7e) (w 0x92406582970002 0x1f7c09cce511492 0x118c23786150fc2 0x166c03481190026))) (q (q (w 0x253c062413d807a 0x19ac01e859b027a 0x1ec401a80810132 0x4c5fc8261006b) (w 0x185400481388133 0x166c009846308de 0x33c3d7803d00d2 0x2fe401a82890132)) (q (w 0x2fe43d880810026 0x4c6be87b70026 0xf64578a8e806b 0x20623184a707c1) (w 0x150400988930079 0x1efc01ac0350a86 0xe9c1b887ca807b 0x366a04cc0510cae)))) (q (q (q (w 0x244427a84f709a6 0x244429584250ab2 0x1ec43dc87b3007a 0x28dc1a783be818b) (w 0x1ef2067c5590b0e 0x33a09cc7af0cee 0x43409440cf8a56 0x4fe18d8a28827b)) (q (w 0x596120813d0f59 0x5940b8c0890ef5 0x33c2138481027e 0x11b404b827682cb) (w 0x5c412081290ef6 0x109c20981650f5e 0xf4062878f019e 0x34fc531834a819f))) (q (q (w 0x30da0b2c72f157e 0x7bc14e85f306f6 0xb941a68bdd08e2 0x10541df855502ca) (w 0x5962c38a370aae 0x25e04b846d0251 0x19dc3c5808904ee 0x104c3d7817182c2)) (q (w 0x19dc3d2417d8aae 0x9c0b2817d0f2e 0x155c2aa8427082a 0xf406285d3019e) (w 0x3160658696804f 0x1ec475580270f65 0x33e044813c804f 0x1eb20bec31b0b5d))))) (q (q (q (q (w 0x120409f877b019e 0x15240228155029a 0x178a067c027007a 0xb443de415593a2) (w 0x2acc2df83130bc6 0x30940a687af0f72 0x33c2a884f7069e 0x4e20bfc027007a)) (q (w 0x5fc067818589ee 0x1eb404c813c82ff 0x2660a685210a9e 0x1e243fc808912a1) (w 0x9cc50f8170827b 0x109c212813d0f5e 0x53404c85530826 0xd5450d4099807a))) (q (q (w 0x178c5328bd3015a 0x1ee418f83211a5e 0x153c2928a290c96 0x31a056ce7f0902) (w 0x1fe40448271012e 0x154c20984250f12 0xf404c814d015a 0x4e4190845a8113)) (q (w 0x25e2e984811452 0x1ebc36d8ab502e1 0x104c2138a2902ae 0x120404480970aa6) (w 0x9c0bf8099007a 0x9e3d8878f019e 0x226189864b02a9 0x76a013c0e5004d)))) (q (q (q (w 0x9c3d940978306 0x2662dc8d1c804f 0x11ca013c483004d 0x18450c83bf069e) (w 0xe8c1d483c906ea 0xa41a9836f146a 0x137a014c56b0ad2 0x2ab4167852509de)) (q (w 0x2f345178a190c52 0x6f41d4835506b2 0xa42b18b270b02 0x379c23b8d2f0b3a) (w 0x10940a185b9037e 0x1ec401e87b9004e 0x10947af84648053 0x23b473f87b90c42))) (q (q (w 0xa43d884f70376 0x391c6054029807a 0x192c1cb40ad973a 0x382a063c77f16da) (w 0x3092067c99d0536 0x4f6295854d071a 0x50e2e1834f1849 0xcfc2f7815f1a89)) (q (w 0x15440a186530c9a 0x2d9a09ec13d02ca 0x1441d483a706f6 0xefa094c0df0252) (w 0x149420e854f071a 0xe8c6eb83a68287 0x57e5b38ac682ab 0x39fc29281430251)))))) (q (q (q (q (q (w 0x50e1298cc08253 0x5c63978733156e 0x4d41298cc10d99 0x189c45284df0682) (w 0x154c20e817108b2 0x39fc09481651516 0x33c120813d01be 0x1eb4086803d004e)) (q (w 0xdd42f58510819f 0x712094cd070b86 0x50a0b2c059033e 0x50e0ef81e104b2) (w 0x5c606781850051 0xdc41bd815f093d 0x7bc10b825882bf 0x1c0c660825302ca))) (q (q (w 0x5545678ad1084e 0x1484292815f0c02 0xc8a0aac0df0252 0x22940a1837b178e) (w 0x1bd438987011982 0x1b5436986d90dae 0x1554213841d02ae 0x4a40b881550aa6)) (q (w 0xf401485d3004e 0x1eb408681190c32 0xa63d8877d019e 0x33e013813d0079) (w 0xd3c3b18da91849 0x13d427b84251272 0x4f601384710f72 0xd8a0a1c5d31519)))) (q (q (q (w 0x30940ba86a10336 0x55627a84ef17a6 0x55c02c8cc10dad 0x55420a8aeb0752) (w 0x37c2d78471131a 0x4f40a180e701ca 0x9c24084f7019e 0x4fc01e40cf8052)) (q (w 0x82a09ec48101ca 0x12043dc80df01ca 0x8bc72d8654827f 0x22ec1fc83c11562) (w 0x389c06f80e70272 0x4f409f85d3007a 0x1ec40148027019e 0x1c941ae83f68053))) (q (q (w 0x340c3b081771256 0x18840ef8d211eae 0xafa067c4f109f2 0xaf415c81ed051e) (w 0x4f6727858281bf 0x37e18980df1a7d 0x1ff209fc4ab18f1 0x1fcc0a1c7f709ee)) (q (w 0x20b427b881282ab 0x596717881882bf 0x5c61ba837b1a01 0x1eea0bfc0e106b9) (w 0x8243d7418398fa 0xb8c17586f28313 0x69e53381c68337 0x6be254849d1e19))))) (q (q (q (q (w 0x64a0d9c5b91bcd 0x64e2e88c15010a 0x6d658c846b0611 0xc3a0ddc4ad16ed) (w 0x129449641bd895a 0x149451741c38f76 0x66410b81c68393 0x70c63c87ba8333)) (q (w 0x42c5b541838306 0x28841f341c3801e 0x76a0f0c525159e 0x2c320f2c1d31db6) (w 0x28e1bb85b90146 0x14b441e8cb312c5 0x2bb47228d0083f3 0xefc02b8ba883ff))) (q (q (w 0x54c5a98e45074e 0x149c680420b86ee 0x2d1a108c15316a6 0x13e41df81ff01c2) (w 0x54c31089871a0e 0x304c20e8d0083ff 0x3a542948aed0aae 0x54c524421382a6)) (q (w 0x22ec655863a8433 0x164c4de42278c42 0x8ae3ed8d508453 0x39c173816b1289) (w 0x41432b416b89ee 0x8b62c98cba820b 0x2c4568f350611 0x353c25c8163078a)))) (q (q (q (w 0x1fe45fb87f08017 0x8c62c588c4845f 0x1e9a11ac1830f69 0x1e52124c7ff0412) (w 0xf743d2426185b6 0x99e5e087a684cb 0x1872136c2090f1d 0x9c63dd8613096e)) (q (w 0x9d62dc88531711 0x1eba13bc7530491 0x21845df426d84da 0xa8e2608bbe852f) (w 0x2594131c2630f6d 0x1ef43dd81830f6a 0x1efc4828b38854b 0x1ed43db865b11fa))) (q (q (w 0x22f215fc7bb0306 0xd941db8dc30c0e 0xafc3de42cf8976 0x2fdc4b242a5854a) (w 0x223c2fe8988857f 0xf9415f885f0f1e 0xa943db87bb0f6a 0x1132152c7bd0306)) (q (w 0x260413742bf96ba 0x3ec0308e2084df 0xb4612780fd045a 0x232132c2651015) (w 0x399c3dc82a50306 0x1c8c79e42a58f76 0x149456881711496 0x2764212858b07ce))))))) (q (q (q (q (q (q (w 0x162c1bb827485ab 0x98e131823484eb 0xd946e1851b11b1 0x18742fd85fd0c6a) (w 0x1eec15282630976 0x98c33387be84c7 0x199c40642638f76 0x98e13187ae85b7)) (q (w 0xecc62d83871125 0xd945c7874b059e 0x3dc10842cf8976 0x162c2128b550416) (w 0x8d43d88153054a 0x191c344420b84c6 0xcc2176c33b0c6a 0x82e13181530416))) (q (q (w 0x18d43dd8183059e 0x1bca131c7b7054a 0x36c34b8211097a 0x257c57b8e1d01c2) (w 0x8460a982e704fa 0x5c2131c2630f71 0x199c3f742f18a4a 0x242c3d784bb177e)) (q (w 0x1eec11a852905ef 0xbfc4ec82f685ff 0xa9413182350416 0x98c152844f0f76) (w 0x1eea105c7b90f6e 0x3c4c3dd426384da 0x1d4c40642f78416 0xb9c6dd8acc85ff)))) (q (q (q (w 0x11bc29482ff084a 0x1eec17b87b10b16 0x60c3da87b704c6 0x21ea131c2a50416) (w 0x2fdc13b430582f6 0x1e6410487f084ef 0x1aa13bc2770413 0xe9c39380170d5a)) (q (w 0x3c0168939155e 0x2e34212846f1302 0x162c27684f90886 0xb6173899f06ee) (w 0x9dc01682ed05fd 0x1edc15287b50f76 0xbdc13181830416 0xa9431a87bb059e))) (q (q (w 0xb446c1402d8306 0x167c6d6406b84fa 0x98e1bb84251696 0x1eec0c4820b0f1d) (w 0x11e413787ac8313 0x1ac131899f09da 0x1ed471c82f70f1e 0xb40c487bb054a)) (q (w 0x11bc10581830f6e 0x146c0d8406b8f62 0x1ac25d8635057e 0x1ee415287bb005a) (w 0x9d433287fe805b 0x60c33f87f50fe2 0x1f8401687bb054a 0x1eec016867f04e2))))) (q (q (q (q (w 0x62633287be80d7 0x1ac3dd802d19ee 0x2efc3f341b1854a 0x89a105c7bb0306) (w 0x390c131c52f0a5a 0x2efc3f7426f8a92 0xb9c105826f0cca 0x12dc0d8846f00d6)) (q (w 0x1ae15287bb005a 0x6c40358bbf0fc5 0x1ae3dd802d096e 0xb3a0d8c96d0f1d) (w 0x1eec15286350306 0x12dc03582bf00d6 0x1ee401685130f76 0x1ae26587e4805b))) (q (q (w 0x3102105c02d0f65 0x9be27c854d0e6a 0x9b4016c02d1d55 0x35dc10542718f76) (w 0x9d615282710f6e 0x1eb20b5c27d02d5 0x28e67b858b0146 0x33dc05182970fc5)) (q (w 0x9c411a802d0a92 0x28e3dd82a504ea 0x13140b1899b0259 0x82c1bb84570f1e) (w 0x1eec13a8235005a 0x82c43082fe8417 0x15243dd802d0146 0xa8c79b402d84ea)))) (q (q (q (w 0x9d43dd802d0312 0xb63dc82a504e2 0xefa051c90d0f6d 0x1dc3f8420b9c82) (w 0xb449a87ba84e3 0xb433e87ba84eb 0xddc108890684ef 0x1dc3f142119052)) (q (w 0xa5c5a981fe852f 0x39479c87e50fd2 0xb4337867b0f7a 0x7fe13a87bb046a) (w 0x7fc0a98b970fd1 0x8d4016867b04ea 0x84420441ff8f76 0x7fc4a388190fde))) (q (q (w 0x198c13a85d301ca 0x8d401687bb0cf6 0x84633787bc83ff 0x12d214bc7bb005a) (w 0xaf434e86050022 0x14a442642a381be 0x60401181da854b 0x12d423e826903d6)) (q (w 0x1814305828f0356 0xa9407782bd0572 0x261c69884ed0626 0xb40ff82970c26) (w 0x1edc11a87bb04ea 0x6063dd802d0cf6 0xe540c080e500d5 0xb433d81190306)))))) (q (q (q (q (q (w 0x6063dd81ff0552 0x38406d8c410921 0x14a44c384f91d8a 0x3cc07b82a2851f) (w 0x7fc309828f01de 0xa5c69883130f76 0x3a151c23504ea 0xaf434e82910022)) (q (w 0x3cc07b81d901be 0xa8c035828f01de 0x60c0728d310626 0x8d430982a90232) (w 0xb433d81ff052e 0x3bba008c7bb04ea 0x604008880511fa 0x7fc01687bb0cf6))) (q (q (w 0x19ec13a8119008a 0x198c3df87bb005a 0xb2008c02d0f76 0x24c2035c7bb0cde) (w 0x37e52480f301ee 0x37c131811b1099 0x11bc03587bd05ce 0x8d400882750426)) (q (w 0x37c64f827081bf 0x3ce3dd802d0ba6 0x2d1c1df85c31805 0x261c76280e109f2) (w 0x14a40a9880b051e 0x37c016806b00ee 0x2012035c0f3046a 0x37c03580770cf6)))) (q (q (q (w 0x1fca035c7bb005a 0x37e035827701ca 0x54c6ca80db1261 0x37e11a801101be) (w 0x1eec016867b1021 0x1ae07280df00d6 0x38474a8b470415 0xa5c0a98b530432)) (q (w 0x4611a801104ea 0x1eda06fc67b1051 0xb403580df0cd2 0x160a008c7bb0022) (w 0x102440c40df843a 0x198c016806b0022 0x4607287bb005a 0x1ae0c182a50f69))) (q (q (w 0x4b2079c0110f1d 0x12fc03580ef0482 0x14a43d9839301e6 0x60c3da82750f76) (w 0x198c016406b8f7e 0x822035c7bb00d6 0x1eec016801100ee 0xb4294840881e7)) (q (w 0x3de0c187b500d6 0xb4008866f04c9 0x23f43ca41818f76 0x21d43df41d98f32) (w 0x1ac07b818101e6 0x7645dc87ac81e7 0x4403587bb01e6 0xb43dd86630f66))))) (q (q (q (q (w 0x1edc33d802c80d7 0x922035c06b0f76 0xb43dd866311ca 0x1ac0c180110f6a) (w 0x3ce0c187b506ee 0x1ac079818300dd 0x1be01687bb199a 0x22ec40682670fdd)) (q (w 0x13dc173806f0f76 0x60c00887b507ca 0xb42e9816b00d6 0x60c3da83e500de) (w 0x1eec13a866300d6 0xb2008c02d0f6e 0x2bea008c01111b6 0x109404c85b91a5e))) (q (q (w 0x21ec00c858f1dee 0xb6008827d01b6 0x216c09b826b0d99 0x2a2418f82d30a4a) (w 0x36c43d80190c52 0xb43dc406b84fa 0x2644b0870c805b 0x163c77b82d5084a)) (q (w 0x2b3a037c01104fa 0x1bc3dc4099890a 0x1ed2016c02d08de 0xe541b3802d004e) (w 0x30c4642402d8022 0x1be008858f0442 0x20ba016c02d0f7d 0x1a746e0824b1616)))) (q (q (q (w 0x54c07080db12be 0xb613e802d15ee 0x36c57d81fb0911 0x4413e887b0032) (w 0x3bdc3a786f281e7 0x34742c78d0b04fa 0x380207bc0110b72 0x347407980f703e2)) (q (w 0x208c41485b91dee 0x442c7827d005a 0x3ce0f089d8805b 0x1b8c05b870d0609) (w 0x34742128d2f0de6 0x5ac062890e82d7 0x1bcc37b86f901e6 0x1bc6978d0b1a3a))) (q (q (w 0x1e9c21280b70b72 0x163c01687a10f3e 0x1d02016c01104fa 0x343c50d815104aa) (w 0x2acc39780db081e 0x1a6c4b186fb114a 0x1be37986f70df2 0x3162df852b0c99)) (q (w 0x17e02f801d1435 0x3ce1bd8057074d 0x34bc2f48f4700dd 0x163c21280f30b72) (w 0x258c5c4406f8022 0x34bc03783390e1a 0x163c21285b90bd2 0x357a037c7b90022)))))))) (q (q (q (q (q (q (w 0x1ddc488847707ae 0x1ee40a980110b72 0x1edc01687bf00de 0x1ac798402d8f1e) (w 0xa601487b280df 0x267c072862718f5 0xf4c4818375135e 0x166c50d85b908ee)) (q (w 0xf4c0e4801100d2 0x286c2dc84771a5e 0xdd42cd8069084a 0x5ae3df80111206) (w 0x240c4ec83e705e1 0x1efc00884250b36 0x1edc3dc802d02d6 0xd43da402d8f1e))) (q (q (w 0x83c645806482d7 0x23d4212858f06ee 0xac23787b50022 0x606008802d006a) (w 0x25c440f86610fe9 0xd4015818102a6 0x20b20c0c011005a 0xac0c0881d000a)) (q (w 0x606008802d006a 0x1fc06a811f1bf9 0x2f641d38523112a 0xddc008858f084a) (w 0x356293876680ff 0x6043da807f0f71 0x1edc008802d006a 0x1fe48f815c805b)))) (q (q (q (w 0x3592016c02d0f1d 0x4405b80a90622 0x47e2788de08153 0x1fd200bc01711ad) (w 0x2f444e3415d8cf2 0xffc2eb86f912ce 0x2a5c16c88bb0e4a 0xb9c6278b0311f6)) (q (w 0x1ef20c0c6211326 0xb43da8eab183a 0x72647088168307 0x1a740ecc37b1d15) (w 0x38406d812103c3 0x165437b872501ca 0x7ee2dc80111a22 0xe9a0aec15d103d))) (q (q (w 0x218c0b88a710b92 0x16e43108d3713b2 0x36c07280110b2a 0xe74515812283ff) (w 0x258c2f48bc706f6 0x3dc0ff850105c6 0x39407080db0302 0x264c4ec8b890b2a)) (q (w 0x7ea0c0c0110c42 0x60431089930f92 0x10a41bd807e83f7 0xb8c4b185e9178e) (w 0x38406d81ff0a02 0x264c0c081fb01ee 0x16545c489d90c42 0x60c2a487bf0022))))) (q (q (q (q (w 0x30740e4407f805a 0x5ac03f40f782ba 0x6dc3df407f8022 0x57603f83950022) (w 0x235c399875b0749 0x6063e28e8a82d7 0x1fc0ae89710055 0x2f5c64d402b8022)) (q (w 0x37f428089430b76 0xc42689e3135a 0x57600883770b2a 0x10a08ec11d0301) (w 0x16ec2de8bd705c6 0x37f40ae85f508ba 0x165400189e3135a 0x472021c01106ee))) (q (q (w 0xc2a4804301c2 0xb41bb80110b2a 0xae3dc802b00fe 0x1ccc070889502d5) (w 0x163c1998c13090a 0xb60088c2d06ee 0x42015c02b0f1d 0x1fe3da8043807a)) (q (w 0xe920aec03d0f69 0x71a0b5c1231296 0x2563108a61012a 0x1fd20c0c1f50f6d) (w 0x20a20c1c7ff006a 0xaa0dbc81b006a 0xb8c03541398272 0x7ee13e8cfe80d7)))) (q (q (q (w 0xfe413e858f1dee 0x135a0ffc01100d6 0x347477083d70b86 0x7ec1718d211dfa) (w 0x3bdc1fc81ff01ca 0x7fe008858f04fa 0x1a7441e837b0131 0x2662c786f712c6)) (q (w 0x107472083d11c21 0x271c1788bc68417 0x188410585c5141a 0x44a109c0110b1e) (w 0x12210ccefd09e2 0x13c40b8873311ae 0x3840728d0717ca 0x163c310820b01b6))) (q (q (w 0x84c10c80990022 0x82c06d80e11a0e 0x126008858f0c42 0xac2e9813903fe) (w 0x1ebc01586810f6e 0xc7466d409980fe 0x257c6ed4139842e 0x54c06d80e11616)) (q (w 0x7fe008858f0272 0x343c0b5872506b9 0x28c470682c71a7e 0x54c06d80e101ca) (w 0x440ff858f0272 0x1a7420781d88417 0x3704109c6f30e4a 0x384072820b05be)))))) (w 0x442c7813901b6 0x16041ce8a248417 0x389437581a917aa 0x15e008858f00ae))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,139102516093015),(3,220453289377796),(4,100609676443681),(5,68010194880095855645499537),(8,983093),(9,17114497145),(11,3320792278522472734729),(15,66498889919009148279898245),(16,139103322169428),(18,12953264180),(19,64987585124560023427915816),(20,64987585124560023898038325),(21,131951596478517),(22,38388006850642255653806105),(24,20937876534428526660670805463234060313),(26,17114521721),(28,28412966872745219692101636),(29,140201960611880),(30,14429438073),(32,96766151139368),(33,14429438005),(34,123155503390753),(35,118211795427452),(36,2576175538527085435267903033614361),(37,12953108532),(38,16174981192),(39,136354542051413),(41,123154966519841),(43,1416230726912897798155134688143664483611648009),(47,34155991763769904284770309),(49,563012082338471968),(50,37480279454750158468251680),(53,38388006895664506824204313),(54,571992890830880815),(55,2576175533992248471580747978055705),(56,11006746723),(57,487786460479108347909240356937),(58,972883632652959784),(59,16174981321),(60,84121834545192),(62,110510113611816),(63,8456421429),(64,118211795853465),(65,84121834528808),(67,1967616586453945731687391428812817),(68,3914970567321262461349009656774719),(69,990904630581076113),(70,14363033724),(71,110511187370024),(72,7379346223155702169641),(73,1139528365683712054),(74,4686036001853406519304),(75,96768634191912),(76,5608197548112127369241),(77,31434100686038189755015191),(78,31435687259158061925941252),(79,309521886191296826383117172780),(80,563000536124137532),(81,1008876141358276633),(82,77077212224096680593768593),(83,2555893128923433728809661138010137),(84,170159960915520479113023116270035808886808),(86,171523084407756925817779771394780966518825),(87,74355948493304302285168775),(88,31434764782341689696321561),(90,237713202851774116047855476780),(91,508963939007668229),(92,562980193548214313),(93,38388006891176302305943612),(94,140203907424377),(95,38386936975519726260879436),(96,36572699515703863688822809),(97,15101075582),(98,572024230469443663),(99,38387564205352826578477073),(102,76773504597268781186072601),(103,172884213855158275206949467534898590294057),(105,309519165554809381203885752345),(106,11510574386814631040220793107667329253878427492370),(107,2535600816101699329332411036409881),(108,118209782169747),(111,499956739820011567),(116,16979255381),(120,2662677),(121,468418346610794503),(123,9335065879388684451904),(127,38085000673021548472754201),(130,824242854582886440),(132,9408708772935536533544),(135,563003285842657312),(136,6752071343057886617641),(137,37783064338996525166714933),(138,468400752277372933),(139,544997683157966889),(142,257517825407317521004155297796),(143,4612194978517702336585),(146,12952436760),(147,64987142326163054724718632),(148,4686017983608754085929),(152,53332153114692),(156,4685941422414149050393),(157,9372062992111659311189),(158,31435687200620063467184135),(159,16711950551),(160,257513593392104541819395899417),(161,9298167925025503092800),(163,572010484829167648),(164,55312968442330208312623145),(170,9298167936027263213632),(172,1144049557564473396),(173,17174629176483862739471568387110743772682787323945),(174,8456708182),(175,9298239993615932465245),(178,9372081013107238641757),(179,37783064370525570110726185),(180,1135039612349022272),(181,17281708413189619858397408972308021252),(182,391853303916847126),(184,3320756246976339025945),(190,4685860351023786680373),(191,11953868503918561370137),(192,8264713370898394423321),(193,864760405808562240),(194,1085420842752057408),(195,123703179010133),(196,16711950462),(197,67076048461901),(198,11611185204),(199,1017921279536201861),(200,11074052148),(201,628946385707521749333855084585),(204,572014330435149832),(205,1783494176009527342),(208,158475065629483205501621837831),(211,18611301470061458144589112375601397768),(213,100617059360808),(214,96218475716648),(215,9076811512392449597590),(216,15101239320),(217,4685981954811332263977),(218,609131789255667044817583653009),(219,1008875593884500054),(220,4611978786491718869033),(221,1013428127551135879),(222,123709488275609),(223,62127776063529),(224,68727664771117),(225,609131789255712106652380577924),(228,1013426472713093184),(229,15089828494601804316697),(230,8855337975369738035254),(231,139650661326940),(232,869299194304798760),(233,96768164659240),(234,16174268480),(235,91270472073256),(236,97926828689894796148400132),(237,96768030212136),(240,1002829358649847917465110118404),(241,220455974060076),(242,819751900882960424),(250,4686035998006323879961),(252,314474552268048816757071593516),(253,2140070039669958869017),(254,4021678473083544305710),(255,38386973769913286567305241),(256,309519165554809374606010613785),(258,130303738839080),(259,90167268843572),(260,1121506263210393624),(261,21103766303147510689438304909165658137),(262,16711688288),(263,508963939007782991),(264,16712081532),(265,67294276865206137475660678430418157572),(267,69825968087087),(269,30239925592079),(271,900767757921230873),(272,61026586763311),(275,38388006891177951573426236),(276,423386198627917862),(277,119989097609474187471429636),(278,328793012589371400),(279,72542928739268188256788544),(280,4685981949313774182425),(281,16711688316),(284,16980385904),(286,132501419229224),(287,122407576537094889790840902),(288,10805780496),(290,139104395755684),(296,508963937396793361),(297,544975690307805191),(301,106114751782952),(302,2398351479399638253593),(303,132503030849576),(304,959366781020323864),(308,132503634845736),(310,16710631448),(311,2535541388934926278592335330877444),(313,132504104607784),(316,8892312547007516442757),(322,3691298835),(323,129754989887540),(324,12282388532),(325,12550823988),(326,19647369106217581253271556),(329,4686035998007196393489),(330,391853304319385625),(332,2662693),(335,103366039732276),(336,12617924660),(339,12617809972),(346,504453191883726920),(347,562985691710447648),(352,423386198628032553),(354,38388006967750691788636218),(355,2271810629665761341916591599796233),(356,34088551882759),(358,499938595462111254),(363,623988277988792413892524507189),(365,1121506271331074120),(375,138544975421525),(378,106115557187636),(380,12685107252),(381,7896161332229927927872),(382,16980091054),(384,12953559092),(385,14295441480),(387,1080947481573662744),(390,16980090932),(403,378322711275036678),(404,7121267467952397320345),(406,106115691372596),(409,69827377684559),(411,5841574154027289832424932825563145),(418,10268180532),(427,314474553374961560216091942956),(435,4686017978110793146393),(444,215419098289421144135301373970),(470,76171514195253017483747380),(472,11007057972),(477,6752080354658409496663),(478,85233956170207278378991634),(479,224306412503116),(488,68727664648261),(490,12281348136),(492,314455812589526081664652034054),(494,14295834777),(495,9076662876009137332276),(497,16711950400),(498,8322211925),(499,4686036006805034369101),(503,57180443779151),(506,47834259382294),(508,572025875844210733),(510,968384434159108228),(512,4685968447860204036134),(514,1842040971433844782),(516,1144046810798473288),(518,3837170492802037260324),(520,2398355982997856133142),(534,25389729855899471699968023),(535,314473646348316744244521140240),(539,4169459613796336648237),(541,21103948817592915165494936686861557784),(543,118757523587081),(546,38388006927186405009727496),(549,139646366220380),(553,68725181653069),(554,1085473624209555496),(560,14757823148216879308818),(566,118207768879236),(577,13422764137),(578,4686036001855420047430),(587,999917878962077846),(599,16711868617),(601,864775246732394560),(609,563017030140862524),(620,563017029805154349),(626,628947897159993720095716720790),(628,309514329482587034013875380249),(633,38388006891179600975142974),(639,1567320846489067604),(640,68725852823612),(642,13154680884),(643,123709756711065),(647,123709353992393),(654,139102651064521),(667,9076811514592278274198),(669,68010194893611054184792209),(677,21104030014091880470053096371689832492),(691,900825486711398464),(695,1062970472634286244),(697,1144024264971591785),(698,15089819488501457166344),(700,572024230267854903),(721,609134509375722241865087606921),(722,968384433085423656),(727,387356301359243317),(742,1013427577325887670),(749,8301994206005082398760),(756,572019282062999599),(774,35738289020960),(776,2576138397907649428783172820516908),(789,4685909891718528049174),(791,1139540462862188716),(799,1819489987813892140),(801,1013427027100229785),(811,84122438541352),(825,972895729965523097),(840,213856219611140),(841,216055242866692),(843,218254266122244),(844,563000534983155748),(845,213858904293420),(848,224851335888900),(849,5608368711287790272536),(850,29319845718424221232062489),(852,76471974546469242857127960),(860,3252501),(862,215426956676192526798804000792),(865,3252503),(866,3837314620635906121735),(867,3320765255823988736044),(868,15089679859869974413318),(869,3219739),(872,3318043),(877,3318049),(886,743151116342337544),(887,216057927548972),(889,217707194990636),(890,216060075294796),(891,222105241501740),(892,224854020571180),(895,17114341488),(898,3350833),(907,4648863265240792809516),(909,572010484828676103),(910,7969952814326302613564),(914,3318085),(918,8265109729449125257241),(919,222657145061452),(920,563017027993190445),(921,217709342736460),(922,51682885181459),(923,972878135094739076),(925,33853465129440271045066768),(929,1002769818758124531896023425049),(936,192965498683396),(937,17114800344),(938,1148518522240204950),(947,171520924371698959144977193805692927156242),(948,28412966845735168343711769),(950,3837359658831538847752),(951,824242854582960260),(952,972861642218971176),(953,118211795427461),(954,544757996422807953489852440646),(955,4169401060404647960601),(956,8855337958878606925848),(969,1008923422640382048),(980,76775054691295452928295118),(981,65289927034751441219420222),(993,4686036002406316826706),(995,495453139454074887),(996,69827377504303),(999,819745301262811176),(1000,4381532826993512702689191240474662),(1005,1787976884513071108),(1006,508942495712141344),(1007,5608247083309310836769),(1040,1144053407936053374),(1049,9150598488138068787264),(1050,51682885648457),(1052,1080963974248079414),(1054,69827377741886),(1056,1148518521837371432),(1058,110511187443849),(1062,51682885574678),(1063,33853465129440271045009424),(1064,69827176570942),(1065,4058752118410801831991),(1066,314474553374930035018700349484),(1067,572017630178107414),(1068,51682885394454),(1069,34088551882774),(1071,977347095474798616),(1074,869296994543566888),(1076,977365238222078024),(1077,554003234286133321),(1078,563001636575420442),(1079,1148524020133732499),(1080,106115557081140),(1081,1013428127148482695),(1082,572025878461554743),(1083,2875675),(1085,32989040255012),(1086,14905261975772955222054),(1088,4132561616001506328620),(1090,37782363308648837968609284),(1092,120960709206169),(1100,140200551833772),(1101,563017579560869933),(1102,6862981519123384008744),(1104,10805780576),(1106,69825498669118),(1107,572019282063114310),(1109,7896161326732369788982),(1110,100615582834820),(1111,119861063303365),(1114,508942496181854240),(1117,69827377725500),(1119,571992890495336480),(1120,571992890495352870),(1121,738659064540209212),(1123,139100905013300),(1124,4685909891720541642807),(1126,4685909891719199383577),(1127,16980295801),(1130,2576175530365655480172649411510297),(1131,3320792278522472734724),(1133,16175079544),(1134,12282265652),(1135,572010484829143110),(1137,34088551882790),(1140,1013416029232005144),(1141,16979886132),(1142,69827377856604),(1151,4169292959168036388872),(1153,4169401049959085973529),(1159,571992890495352854),(1160,508960090515644448),(1162,4169292949822187552793),(1163,4686036006802416959543),(1166,130300517498972),(1168,47833654935571),(1170,119988027666791615414214681),(1171,572017630178107433),(1172,4132561606655657492524),(1173,4132561614353581309996),(1178,16712081472),(1179,14295834736),(1183,495453140192845903),(1184,12685000756),(1185,68725651431484),(1188,1107991073731559476),(1190,18135842874295424141901830),(1195,1825632291588037682010163356295174),(1196,571992889958408224),(1197,553996086185402441),(1201,2361467000100808409132),(1202,16980582526),(1203,69827377619015),(1206,15101239449),(1208,117106310848599),(1209,14295277620),(1211,391851654649405462),(1212,391853303446970393),(1213,16711868629),(1215,4686017978109585072153),(1217,123709756711113),(1223,1135039063399170237),(1224,999917329071923353),(1225,563017031214342189),(1226,4649007398023202455628),(1227,131954818097257),(1230,436884902009708561),(1231,508960090515800137),(1233,11946467380),(1234,136905708282009),(1235,118761685950660),(1236,136905708282057),(1237,4686036006805034426433),(1238,495453139454443542),(1239,69827176570974),(1240,12617965620),(1241,18611301549299293467516058235602255888),(1242,972895730301067411),(1243,118209782145156),(1245,4685972943763988234284),(1246,468426044132106278),(1247,495453138313469993),(1251,69827377872990),(1254,1107986125592780823),(1259,132506251657280),(1260,69827377897566),(1263,15235055668),(1265,47834259333142),(1267,495453139454468134),(1271,16980287540),(1277,69822679752751),(1278,4685981949313774182441),(1281,1121500773101920308),(1286,69827377872958),(1288,1080973869852729385),(1289,1121500773102043188),(1293,4169432588350818648072),(1294,2140020493476518051844),(1296,1837530776884428881),(1299,508942496047636512),(1301,3173083187703512612868),(1302,279253416822448153),(1304,436884902009765913),(1305,34088551653395),(1307,572010485097603104),(1308,106115690905654),(1310,16979533911),(1311,4575067281746565644332),(1312,378330957209452548),(1313,468428242014363689),(1314,391843407506776071),(1316,328785314934104086),(1323,4648867771589467684908),(1330,2292184663456304618860934349520912),(1331,33852284393686771224117264),(1332,2576143337577404545406726624821264),(1334,468412848314703913),(1338,68725651284027),(1339,2662705),(1341,468428243692281929),(1346,572019282062852134),(1347,787368252881775604444546121774),(1348,69825297080375),(1349,69825297129531),(1351,120960709206212),(1353,4464472393944773500953),(1354,572024229395554336),(1355,572025876515348512),(1357,3837359656632179695633),(1358,247720521641435143),(1359,57177356419077),(1361,122604070346814),(1364,972895723387936791),(1365,572024229395554366),(1366,69826370846779),(1367,97926828689898649003040838),(1368,2576175538527343797788370534998086),(1369,572019281593229374),(1370,14905541237433698803765),(1373,9298113876332685008950),(1376,2576175541549215593437579004493896),(1377,12953509940),(1380,549710667369640007403244544041),(1383,1824027674583752780),(1384,1783495277937418316),(1388,11073388584),(1389,12953354292),(1391,562985690569449504),(1392,508954592017981508),(1393,468404601037856804),(1394,8191327264457543311495),(1399,11678285876),(1401,4132561604457372418052),(1403,35737819299887),(1404,468428241007689735),(1406,17593863946245),(1412,4612122903328390979609),(1415,314474552415622775944287592494),(1421,562979093835259945),(1424,8191327264458147291289),(1425,136903627317393),(1428,69826572435518),(1429,9865429032),(1430,118757994471559),(1431,37783101318059662709833774),(1432,16577495204),(1433,968380035038740532),(1434,6752080345311486861385),(1435,55313042283380487353983049),(1438,123709823819977),(1439,2535603291679103700820683603165228),(1441,314474552378742799696000426028),(1442,3468379745206075965444),(1443,1842020078028251140),(1444,572019280922140745),(1446,123709823836373),(1448,12282339380),(1449,563003285842878496),(1453,968384431541919879),(1455,257517825259743560169148317712),(1457,12616892456),(1460,129756667912356),(1461,9076770979996205965462),(1464,572024230469181495),(1465,123709555384525),(1468,139104396001444),(1469,436889297707253777),(1470,4686035998007800373303),(1471,139102651064473),(1473,15101239497),(1474,8302034751047589240992),(1476,69827377897534),(1477,16577232948),(1480,972865490711134217),(1482,571992890495377430),(1484,15053106167432971141196),(1485,9076798003793396162695),(1490,37782363340203724858834988),(1492,224853684854790),(1493,224855832338438),(1495,292764215503224854),(1496,91816201044038),(1499,999917878962077875),(1500,136903493345433),(1505,76171182090801048517583012),(1506,572025878663061566),(1507,57179302780975),(1511,4685909891720541560857),(1513,38386715538020300621275180),(1514,88859885105833825941127174),(1515,37783433377475084505653318),(1522,563017029805056045),(1525,563017027187785773),(1529,563000534513369133),(1530,572019279445549097),(1532,14430150857),(1536,572025879736885335),(1537,572025879535558743),(1541,4612194960923569856553),(1542,468428242013986823),(1545,69825095983177),(1548,1139533859148005463),(1549,562985691106394148),(1554,1837521980522930254),(1555,468396903651024903),(1558,47833654960147),(1560,57178296033327),(1561,495453140192780361),(1562,222656809082886),(1565,10846928735012546469897),(1568,3320805788221507256324),(1570,83568722632727),(1572,47832447107091),(1573,563017029335531597),(1576,106113677393944),(1583,7969898751338826875013),(1585,307043285955930541509908742220),(1592,123709689569425),(1594,53332622811168),(1595,212949263467218826628199448582),(1598,16711868569),(1601,51133398310982),(1603,14905261978522136944672),(1604,3837359664329499680836),(1605,468425493705203782),(1606,38083524775852071021019158),(1612,8191327264454791602311),(1613,3542193746401240399948),(1615,16711688304),(1616,4686036006805437251688),(1620,572024230469156911),(1622,391847256133115929),(1626,572010484829167689),(1627,34088551882793),(1628,819724955532304406),(1634,391843405828792327),(1635,51682885427219),(1636,7969961814378463568008),(1638,16712081504),(1639,391851654649405465),(1640,4685941416916590977065),(1641,16712081534),(1643,15053106176229332672544),(1644,38386973868998523199995908),(1645,436884902143983641),(1646,4685941407570742140969),(1648,309519165997400627436425879556),(1650,135802303840308),(1652,3837251556495415607321),(1653,69826572410967),(1657,69827377856572),(1659,572025879736623159),(1660,38388006958735794878496812),(1661,495453139924344905),(1664,3320765255823653019654),(1665,68723436593188),(1666,34088820334630),(1667,69827176439887),(1668,378340305340129286),(1669,495453138514796551),(1671,3837359658831538552840),(1672,69826370871355),(1673,3837283095438514528281),(1674,468412847844827158),(1675,38386973868998526354579500),(1677,12550701108),(1678,69826370822199),(1679,572025878663061551),(1680,68726724976693),(1683,2576175538829759688598221079699511),(1688,4612122903329531928601),(1690,572025328839942191),(1691,4612235519711716900941),(1694,1010196855158192875277879296077),(1695,1819524072808636460),(1696,572019282062917694),(1698,67627347935270),(1700,47832447131667),(1703,123709353918617),(1704,2287643987311497232388),(1706,57180443566087),(1713,319784162456428548),(1715,468412297619251205),(1717,4685909891718528180249),(1720,88255421988844984502124548),(1721,15089828510543649062916),(1723,563003285440045109),(1724,88859885087828774354337832),(1725,572025877991931983),(1726,15101255893),(1727,3837206520499544596516),(1728,68725584339004),(1731,16980582512),(1736,572019281391706153),(1738,391835709717291015),(1743,124807321936022),(1750,4169450606598088564777),(1753,16980123760),(1754,57177826205701),(1760,1819489987679658030),(1764,1639378441399410732),(1765,563009333156831302),(1766,66526292647977),(1767,243207575561093124),(1768,562985691106353184),(1769,66528037494869),(1772,436900846203306001),(1773,19647295310230786880356356),(1775,571992890495377449),(1778,84122707042440),(1782,122608030015634),(1784,53332421566486),(1785,12282011700),(1786,544965794703155208),(1787,16979746868),(1790,67625804152854),(1793,508942495712092196),(1798,436884902144081945),(1799,50583374045252),(1801,4612122914325856264217),(1802,14905541204447678767136),(1804,4686036006805034360880),(1806,562985691509088288),(1807,69825095983126),(1809,25389656068923175989297158),(1810,216057591832582),(1811,571987392802971689),(1812,16980385856),(1814,30240126869526),(1817,1013427024415604872),(1818,51682885574707),(1819,391851654179528729),(1820,131954817966121),(1823,4612194978517299568672),(1824,563003284903239712),(1825,572019281391968329),(1826,436896997912944662),(1828,572019278774345750),(1829,14905478154053365456928),(1830,328793012119568409),(1833,59927746158624),(1838,562985691240636452),(1842,14698610901),(1847,4685756755037546512428),(1848,4612194969170645196841),(1853,37783101264013718066831385),(1856,27808430148951558582378502),(1858,38388006895683750760710169),(1861,97926828689894800309157892),(1865,8302034751048126169233),(1866,436896997912944672),(1867,14942425702990713929806),(1869,9408911456361728368806),(1871,1139528367697231896),(1876,116556353568855),(1877,14227513369),(1878,1967626491485306554723745220673542),(1881,309514329667076999896604573728),(1882,38388006873149258003284014),(1884,292768064666279959),(1886,900819989153259574),(1891,15053011587992103034956),(1893,563017030140936269),(1894,2109610787862814789968349610188870),(1896,31435650361178962618818585),(1900,2576175538829759720132764454305838),(1903,31435170597194464908951558),(1904,571990141984759834),(1906,14362312789),(1907,2535578531971291479010751478612009),(1909,314466089934835922396606816260),(1912,1144030862040801305),(1913,4685941399323599511577),(1914,314474552489441285133971152949),(1915,572014330972094511),(1916,69822679760943),(1917,1139542655241158743),(1918,68725651234869),(1922,123709286195287),(1923,9371959417022582866041),(1924,123709421158521),(1925,15101075568),(1934,38388006891177951707627582),(1936,1139528367697559616),(1937,9187455935386055524416),(1938,16711139392),(1941,1121506265894813760),(1943,17531453764976303055118361),(1946,123709555384467),(1952,508960090381541455),(1953,563017029201076269),(1954,4686022496006152257583),(1957,544997682218082321),(1960,123709488275657),(1963,13429792697192867651637),(1968,11006279731),(1971,16980000820),(1973,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc02b809d0245 0x183451881ef053a 0x3840ff820b05ca 0x163c09c815301b6) (w 0x376c75c40578022 0x3bdc18d890f0592 0x27606d80e104fa 0xb1c09cc72503c1)) (q (w 0xd241a68d351a7e 0x137409b41a98b1e 0x9fc545862905a6 0x95c37e86cb0dde) (w 0xd1c10b81e1868e 0x53c09081391a7e 0x394008858f0352 0x1bda0ffc0db01c2))) (q (q (w 0xd2a105c58f0426 0x163c10582171a6a 0x1d4429842138022 0x189c6a28a7b034a) (w 0x1714329864f0bd6 0x48419f81391b82 0x163c0ff82df0426 0x36c07080e50022)) (q (w 0xb7c10941a580ae 0xf6c26f817083ff 0x16041cc839d0c96 0x13fc61d8bd5026a) (w 0x1d3437586cd0246 0x2ea471286971456 0x38407280110b1e 0xdec09e417181b6)))) (q (q (q (w 0x17bc2f985f502e2 0x394c0f781f3053a 0x163c04e860d069a 0x4417281dd03be) (w 0x1ef40108044813b 0x3940d2809d0f6a 0xac2e9809900ae 0x1f2454b820a8043)) (q (w 0x78409c8d3e80af 0x163c02b814f0242 0x38417380e50f92 0x1eca02bc01101b6) (w 0x37443da8045169a 0x22ec27680e500ae 0x174c04c802105ce 0x209a010c07f0056))) (q (q (w 0x140b440579832 0x3ab204cc0570392 0x1c6c67d884d0b86 0x304c616858f0a52) (w 0x264008409d8022 0x163c001809d005a 0x24c3f640998022 0x440ff81a8827b)) (q (w 0x17d408e89e282d3 0xb941a681ef053a 0xb40708c2d02d2 0xddc2c78003013a) (w 0x14bc42741698022 0x48442683a5074e 0x2740b4814f0236 0x163c2e98c130132))))) (q (q (q (q (w 0x1d9a04cc01106ee 0x17c422e83fb01be 0x163c42689e3135a 0x4740088c2d06ee) (w 0x174c04c809d81c2 0x442c7800306ee 0x962010c02b0042 0x109c129817f14ee)) (q (w 0x343c0328a2b02d6 0x3bcc03481991492 0x19600881290b1e 0x17da04cca1d034d) (w 0x15f42bd864d08c2 0x1c37e8259038e 0x9fc072837b1c4a 0x36c0cc80990c52))) (q (q (w 0x442c7806901c2 0x1c1412c8252800f 0x3a2c38f87270d22 0x1240328151000e) (w 0x66406d80e101ca 0x442c78ef300d2 0x163c09c86f6800f 0x38407280690022)) (q (w 0x3dc3db404981b6 0x174c00380e50f7a 0x1a4439281d8800f 0x3bf47ab87590ec2) (w 0x3942e98049000e 0x1a40cc80db01c2 0x2a1a003c0110b1e 0x1c542f78e8b0afa)))) (q (q (q (w 0x2ea4712829d0e4e 0x33a461381c503e2 0x39400381df02ea 0x1a40cc8ef301c2) (w 0x4da003c0110b1e 0x170c26e853110ee 0x18a46888e0d05a6 0xb7c13f8a8b062e)) (q (w 0x5d41218ce880cb 0x66400380650092 0x36c03480110b1e 0x84015801102ba) (w 0x15c0a789d6800f 0xefc016873b0396 0xc2e98c130a52 0xfbc14a83cb0ed2))) (q (q (w 0x441bb858f1526 0x1c1bb8003013a 0x174c008858f0042 0xaba003c78f0056) (w 0x9f418f8d03085a 0xb240be83268043 0xb9c18d8b9510f6 0x442c788548057)) (q (w 0x30cc1fd8834805b 0x5e42f585ed110a 0x21ec07d8bf317d6 0x442c7827d1aaa) (w 0x322c766404985d6 0xddc42689e31286 0x15e008858f0006 0x1a64032cecd1c69)))))) (q (q (q (q (q (w 0xc1bb8327129a 0x15c06580110b1e 0x13e405083a28133 0x3d0c46f409d883a) (w 0xc05d40a18c42 0x2ee17380110b1e 0x9f40248dfd17d5 0x33c77e404986ee)) (q (w 0x1bdc067c0110b36 0x442cd80031a3e 0x19c0cc86c681bf 0x166c24289b30226) (w 0x121439780df0022 0x166c0018c130666 0x3b1a06fc3770022 0xc4948aaf1b96))) (q (q (w 0x1be439383770022 0xe8c19b83a681ef 0x1b6c07b841d09f2 0xddc008859b0dee) (w 0xc9c0cf89bc81f7 0x3bf468184f91d9a 0xddc008859b0006 0x1d841f7823e8273)) (q (w 0x322c6418f571256 0x166c0018efd1a42 0x26ca0a7c3770022 0x37c22280a100ce) (w 0xc6098333090a 0x2861bb80110b36 0x37e11b8bc7068d 0x1dac31e85c710d5)))) (q (q (q (w 0x3dc37c83b91916 0xddc008859b029e 0x28842f240a18142 0x53e0e4881081ef) (w 0x37043638acf1bb1 0x207401a882e82d3 0x1c28e87b082d7 0x4451e87b51d56)) (q (w 0x5e613e825c82e3 0x21ec0f7831503f5 0x54c0bc834d0692 0x24fa0bcc27d15ee) (w 0x15e430886530bd6 0x1cb4402417d8636 0x67e7a887b282ff 0x23b20b8c1710f79))) (q (q (w 0x20f445282c50a96 0xd440641a5941a 0x4c40c41a79006 0x29e06980a68353) (w 0xfe413e8ef903f5 0x34e008815d00d6 0x1ed20e5c59d16d1 0xcc09141d997f2)) (q (w 0x17a45e3854f006e 0x1a5c0bd8d0312c6 0x34dc5678ad10dce 0x16e45c489af1326) (w 0x24dc31080110b12 0x1ec406980e101b6 0x574755800702e2 0x5cc0e540338022))))) (q (q (q (q (w 0x440d48d031a42 0x8540fa81a70e2e 0x34c45188dd102f2 0xcc173815301ca) (w 0xce0088171000e 0xefc0cd84f11175 0x3b2c0708ba90d2e 0x341c68f85290e6a)) (q (w 0x2e62069c6210e36 0x1cd409a417b89f2 0x148c22e862309be 0x72c59780f68397) (w 0x1b4437d825502f6 0x3de37c86f70d36 0x48c1c085f11819 0x335c5a38ba91ae6))) (q (q (w 0x36c07080110b12 0x153413784908397 0x34f462041dd9be2 0x16243e389ad1752) (w 0x46c6f880db01c2 0x19020efc0110396 0x16f407b8b2f05d6 0x37c40ee8efd03be)) (q (w 0x3840e581510236 0xcc2c4820f02e2 0xfbc2ab40f78022 0x1343dc41518a4e) (w 0x34c02681a88397 0x7863dc801101ca 0x7820f9c89b17c9 0xcc003817101ee)))) (q (q (q (w 0x3dc0bc80a681ef 0xce0b8803301a6 0x1ec43db819f0f69 0x29e0728033000e) (w 0x1eba072cf5102fd 0x3c2c3f840f78186 0x34dc3e38d0082f3 0x18842c48ceb0b72)) (q (w 0x1fca0bfc0110666 0x61c0bc80771e16 0x5fc3dc80110f6e 0x5e407b87b682f3) (w 0xcc0b88007014e 0x442c489aa81ef 0x1edc5c187b082f3 0x446e981790352))) (q (q (w 0x22ec2768b3c82f3 0x2f4411417f85ce 0x34fa05ec8051052 0x387c41e811b1ba2) (w 0xccc11387430a5a 0xb9c45d8cf307ae 0x67e3db8011030e 0x440c381cb0351)) (q (w 0x1c0bc819f017a 0x5c407b80330022 0x2f67a887b48067 0x1efa019c033014d) (w 0x2f43d840a78026 0x24940cd40bd800e 0x2f605e8eaa81ef 0x15ba0bcc9630349))))))) (q (q (q (q (q (q (w 0x348427681730b3a 0x33620cfcefd1a06 0x170402a89c71a6e 0xd940cf8179012a) (w 0x444c985971036 0x36c49b8bf90c42 0x3da04ac18101c2 0x206a035c06f00d6)) (q (w 0xfe4713806b01ca 0x1c0198eab012a 0x1c3d880bd02e2 0x8ec6bf8ca880d7) (w 0x22ec4768b2f0536 0xf1c27681f907da 0xd944c18b3d033e 0x165c4c9850f02fe))) (q (q (w 0x1be0088621126e 0x389c1fc831f1e5d 0x42037c06f195a 0x1ac3d8806f1e0a) (w 0x1be00381710066 0x1ac03780d30f6d 0x440ae806b82e2 0x2c6c2f7899280df)) (q (w 0x61c5c181a8812b 0x1ec4008806b00de 0x4c77840bd800e 0x1c0e540d38022) (w 0x2162072c06b01a6 0xa7434c811b0a9a 0x7742eb864081ef 0x3dc0bb811b03be)))) (q (q (q (w 0x28740e3411b8402 0x5dc04a85970236 0x67c008820101ee 0x8041b280db0242) (w 0x2f406980e50f6e 0x5c4019806f00d6 0x48450e81c480d7 0x80407080db0536)) (q (w 0x1ac04a82e30b2e 0x2f407280110f6e 0x1ec40b8803300de 0x21b44dd4007800e) (w 0xce37b8acf138e 0x1f0a003c0070f1d 0x1be001806b88ae 0xf9435140bd87ca))) (q (q (w 0x38b455489be81a7 0x41c03a40db9b22 0x1eba03ac007025a 0x3863d680070bb6) (w 0xa72072c12d000d 0x3de0038119064e 0xe207ec27d01fa 0xa7400c80070232)) (q (w 0x1741d4401984fa 0x9cc3414039884e 0x58418982dd06a2 0x152430d883d0032) (w 0x1c00885290c8e 0x1d60b08074820f 0x30c41108bc70445 0x46e13e81a30436))))) (q (q (q (q (w 0x1c08c80490d79 0x1ebc3d88e5d08de 0x48600880050f7a 0x46407e89211c45) (w 0x442c78d55000e 0x1f6c05b86fe82e3 0x66c19d827d191a 0x46c02481710f7e)) (q (w 0x1c08c858f06ee 0x1ef43d8801108de 0x2de0908011000a 0x48405b85cd0f6d) (w 0x1c1ee87b50552 0x4cc08280e4816f 0x3c40754105800e 0x32c000802f1d16))) (q (q (w 0x3dc03281f2805f 0x15c04e802f0132 0x196003811906ee 0x120c173846f0f62) (w 0x41204cc7af0022 0x12e43d680eb82c6 0x2dc04c87b7000e 0xf7400880050f7a)) (q (w 0x2dc3d64099800e 0x26433587be816f 0x16dc5d88e9a81e3 0x278c4d685210be2) (w 0x1ec4082c377109a 0x63a08dc32f01de 0x46c4208d9f06da 0x21bc1978657001e)))) (q (q (q (w 0x3c434180070212 0x2dc2ed80050c36 0x3c600880070132 0x21bc32b8041001d) (w 0x265c2b982730212 0x26400880b701e2 0x1ed400383dd000e 0x1fc41fc83568083)) (q (w 0x2660088c030fc2 0xb9c75e80650fc5 0x44237809916fa 0x12401640658082) (w 0x4643f087f10093 0xf5c05f4099800e 0xb9c67988bb107a 0x2de04c846f0636))) (q (q (w 0x26405b80bb0fc5 0x143de804100ca 0x304c37a40658022 0x170c2428d790dd6) (w 0x3af43f189c706ee 0x2660088529020e 0x1c08c80490f61 0x11bc04c87b701c2)) (q (w 0xcec00880050082 0x4400287bd00ca 0x2d0c36883bc8093 0x2a2455a8d0719f2) (w 0x300c1fc8cc70032 0x19629486210ca2 0x12600383dd0091 0x2660088b370f61)))))) (q (q (q (q (q (w 0x1edc00384b901d5 0xf7402480410132 0x4400287bd000e 0x4ec40c40418f6a) (w 0x10401d87be8093 0x1943f240998022 0x1042948ecb017a 0x19604c86210022)) (q (w 0x19404ccf050f6d 0x10404680110082 0x6ac04b832880cb 0x1ffc22a8273012f) (w 0x1edc047882f1aee 0x3c1c02483e51ba6 0x10401d861b1032 0xee00380650022))) (q (q (w 0x443f9806b05f5 0x130c3d940498a52 0x1884020804905ce 0x10400880990076) (w 0x1ae2c78b348093 0x12602080490119 0x2004047809708a9 0xeec3dc82730082)) (q (w 0x1c0328b370a52 0x1bc024803b0022 0x26401d80110a52 0x36ca037c0410022) (w 0xf940a785290776 0x12419d806f0f7a 0x4402080650076 0x4401e803b8f6a)))) (q (q (q (w 0x1261ee880c8083 0x1c08c802b0f59 0xec24080410f5e 0xec02380068083) (w 0x16bc3d940418082 0x10401d831b0902 0xec240815d0f5a 0x1d2020c7af0022)) (q (w 0x11e01d80070962 0x19601d8075000d 0x440238027094e 0x11e02080070076) (w 0x194037c4ad0f6d 0x104023803b000e 0xec00385a50083 0x1dc40938736808f))) (q (q (w 0x4401384a701ca 0xec0038041021a 0x18642d18656804f 0xec0038041021a) (w 0x11c01387b680cb 0x1944508cc880eb 0xec003804100ea 0x9c0378047004e)) (q (w 0x9e01d8007008e 0x5743d787ad1bbe 0xa201dc0110902 0x151a020c4a70962) (w 0x2dac00880351cca 0x264430c810d08c6 0xed2023c03b000e 0x2b941c484e50806))))) (q (q (q (q (w 0x1864008803500f6 0x5a2032c007021a 0x1dec4ce8c7505ca 0x902037c02712b2) (w 0x53403780758156 0x36400780850256 0x151c54584d109ce 0xd45908b6b0a42)) (q (w 0x44003810d0c32 0x1ee2037c03b00ca 0x9c3bd80c704f2 0x2114007812b00ea) (w 0x194037846908d6 0x1ebc01d8007021a 0x1edc00880470052 0x9c11b806c8077))) (q (q (w 0xee01d8042808f 0x4401d8041000d 0x2e9470c809e8077 0xf5c78e83170682) (w 0x18846c08cf31176 0xec3db4041808e 0x3bc65c815c8077 0x12b40088481025a)) (q (w 0x11e003803b02c6 0xf1a032c1bd000d 0x58c256853b0116 0xfa4317406d800e) (w 0x37b41e381e703d2 0x24400681bb1932 0x7c0a5814500da 0x64c342400d8a2e)))) (q (q (q (w 0x9c008861b000e 0x19d445387b8803f 0x14844da8371003e 0x1ec62f8b85001e) (w 0x12b40958035035e 0x1c086801102c6 0x7e01d80470c32 0xb7400682e70f79)) (q (w 0x4ac30c8537004e 0x1c0b184ad021a 0x38544b3872e801b 0xf5c2388041074a) (w 0x360467988bb088a 0x15243d887b30f7a 0x9c00680510902 0x4340958065003e))) (q (q (w 0x11c0038163095a 0x3d2c11c400d8076 0x1dea020c011004e 0x343d88041036a) (w 0x11c0868619003e 0x1c01d8163095a 0x42006c7af0086 0x3600680270b22)) (q (w 0x1c006816116b5 0x154c2298032803f 0x2de43258c250f7a 0x158c4df81351a0e) (w 0x2be401b86cf0bd6 0xf640f186f90f66 0x71418f817302ea 0x9f4716819d196e)))))))) (q (q (q (q (q (q (q (w 0x3245c880270332 0x38b40778c5f001e 0x12c400681610f5a 0xce00383dd004e) (w 0xee2dc80db004d 0x12c401987b90f5a 0x44240815d000e 0x3434087b7003e)) (q (w 0x1ee4258803a803f 0x5743d68007003e 0x19ca00fc0110902 0x7c003800d0962) (w 0x7e00880270b22 0xce00f80290021 0x1ef433c87b716fe 0x24a2020c00d000e))) (q (q (w 0x23b402883530eda 0x3bc0bd812b134e 0x4a40678e2d0df2 0x3400381610f62) (w 0x9c71380b9003e 0x1eda021c46f0022 0x3402180478d02 0x11a020c0410ba6)) (q (w 0x102021c00d0066 0x5740038043094e 0x1ee2020c0110902 0x1eda01dc0410076) (w 0xec25384ad0066 0x44240815d000e 0x2dac3d440338f5a 0x186425384631322)))) (q (q (q (w 0x1c2a48029021a 0xcc00f8011006a 0x12b409640298f6e 0x434006802902de) (w 0x1ec2006c0070066 0x9c006859b003e 0x25c43da400d8022 0x1eba00fc00d0022)) (q (w 0x1fd2014c7b516fa 0x3400381190056 0x7c00680288057 0x306c1938e2c8053) (w 0x9f452280070232 0xa403f87af004e 0x5ea014c46f003e 0x237c6bd80370d92))) (q (q (w 0x3b9c2fa828110b2 0x3b2c18b84f1058a 0x300c29488bb19e6 0x46468f8621178a) (w 0xce1738027000e 0x572014c0290f59 0x1c72015c0110056 0x2cb4099800f0046)) (q (w 0x5cc1bc80c91142 0xb9c18c831510f6 0x1edc25c80270372 0x7c01587af000e) (w 0x82011c7ad0052 0x3da010c0070232 0xa613e885b0592 0x3bd2015c00d0f69))))) (q (q (q (q (w 0xaac6f8849112ce 0x331c3798697153e 0x389c5e285290042 0x9c13e8a450172) (w 0xee18180068043 0x6c6da803914cd 0xb8c0cd8c8d0fb6 0xe601380b904fa)) (q (w 0x149c77e84f90225 0xa400c8df114ae 0x9c05c803901fa 0x2d4c1df40198042) (w 0x19c0ab8e411d2a 0x1a4410a86d3038e 0x312447181770d42 0x46400c8197081a))) (q (q (w 0x9c13e8a45000e 0x11bc19d802b0076 0x6405483028033 0xac0038119004e) (w 0x2e4016401988de 0x30c015803b004e 0x7c01180190f6e 0x2c6c07d40198f5a)) (q (w 0x8a410e81390bea 0x1b5410786f48043 0x267c48884f902ae 0x8e08f80070232) (w 0xaa006c00d0119 0x6600880191d52 0x2a014ce65115d 0xbc6e7400b8a26)))) (q (q (q (w 0x37c05082431b6a 0x64154837700ae 0x1c08c82e70006 0xec00880270056) (w 0x2d12016c7b7003e 0x36d42a683530d8a 0x10940568a75033e 0xcc00181190076)) (q (w 0x25412780190552 0x1c3db802d144e 0xb9c01380110056 0x2843c2402d803e) (w 0xc4c1a3824d046e 0xb5c01f81ed0586 0x2c2fe860b1c66 0x22bc23c88ad001e))) (q (q (w 0x144c79a8e6506da 0xcec00c81631a9e 0x440158005004e 0xb425c801f05ce) (w 0x38ca017c00707ba 0x3c2fe860b015e 0xdb479a8479115a 0x144c0038d4f0972)) (q (w 0xc4c01680190067 0x9c00f802f1816 0x20d40108cfa805b 0x9c0038119109a) (w 0x7543dc40218056 0x7c01d80210a52 0x863db802d0056 0x9c01d82510ef5)))))) (q (q (q (q (q (w 0x2940778104805f 0x14843df87af1472 0xec00f8c010046 0xaa4010802f0156) (w 0xac3db802d0032 0xc259401f800e 0x7c00c80070c86 0x86008802b005a)) (q (w 0x10e43ff8aa30ac1 0xcc01483130cd2 0x144c6a781630972 0x6400386430ffa) (w 0xac002802d003e 0x3d2c3c140058022 0xa4002800b0ff2 0x9c6a786430042))) (q (q (w 0x7c25c80110032 0xc3d9802d000e 0xc0a001c0110056 0x4400380058b36) (w 0x34003c003004e 0x3600387b28017 0x7cc0738af30895 0xac00684f70262)) (q (w 0x9c00185970b36 0x2c00880070026 0x1edc782802a8007 0xe00880070006) (w 0x1e18d819d0fa1 0x2b645958b8b0385 0xc3b98463094e 0x3608681588017)))) (q (q (q (w 0x1b0412181150d25 0xa0c06881011ed6 0x171446082b306f6 0x166c493819d19ba) (w 0x37c43b340118636 0x333c18c8853185a 0x3e4722858f06ee 0x3e42dc88568033)) (q (w 0x48c00d811c803f 0x6e034829506ee 0xfc010c3b1001d 0x9cc4b981d303b6) (w 0x3bc3d5402395b2 0x9e2dc831b10ae 0xae00189ef0f79 0x3642016c00307a9))) (q (q (w 0x2e6a017ce491dd6 0xec41e3800f09c2 0x2224019c7731716 0xca01cc00b094e) (w 0x2c25388890102 0x2e0018ad90f1e 0x2040018ad90071 0x2e00587b48067)) (q (w 0x8ba01cc0030479 0xac1ee803916fa 0xec5be87968077 0x1eda005c00b0056) (w 0x492005c00b0362 0x2e005803b8006 0xc6c41e85211591 0x1ed401584a70f76))))) (q (q (q (q (w 0x334201fc7af0016 0xfc3d787bb000a 0x1601d878f0016 0x1ee2005c0030045) (w 0x17446b40238072 0x2b845af809d074e 0x47c2128377041e 0x11bc4cb83030046)) (q (w 0x1edc16e87b507ba 0xac01c803312da 0x1eec0018ad9054e 0x33841468d048047) (w 0x380c0df8df5002a 0x56001824f033a 0x1dac37a84050139 0x29b418c85c70eca))) (q (q (w 0xddc4f385270a46 0x5742cd819d0582 0x18e201dc5d30056 0x1bd427c809d03fa) (w 0x2f1c2f585c70eca 0x149c2918a6d1486 0x674160837713ce 0x174c01d80030b36)) (q (w 0x8aa01dc02b02ba 0x1ccc39780610c7e 0x1dd201fcc891436 0x149c7a0837309da) (w 0x167c01f8d6711ae 0x109408f8e711b5a 0xec23787b9049e 0x8c0ae83030b36)))) (q (q (q (w 0xd1201dc02b000a 0xee01d803f8006 0x3a4a020c6690f7d 0x1ee4128877b18e2) (w 0x2dcc1e387bf0a7e 0x1042cd85070972 0x8c01d87b70606 0x9341164005800a)) (q (w 0x143dd402380ce 0xadc21740058f1e 0x336c0a987310526 0x201a01dc6210636) (w 0x134020c81d17f2 0x32840628ed88087 0x3282023c621100a 0xc840238b690b3a))) (q (q (w 0x2e242dc89d9063e 0x10c0018ad90056 0x10e0ae80430b12 0x14015803b0f5d) (w 0x7940d680208077 0xec139897303a6 0x1ee40018ad90552 0x1edc01586211a0e)) (q (w 0x34245bd402182ba 0xc7c53280031536 0x2e242dc80f30636 0x18842ca84251e8a) (w 0x10c3db802b08de 0x2a3a01dc0050042 0x390427684f100e6 0x16540a987771222))))))) (q (q (q (q (q (q (w 0x15e0018ada808f 0x11fc4ca83ed0051 0x390427684f1099a 0x54c3bb80471222) (w 0xec0db80570306 0x46402183950042 0xc015800515b2 0x214c5e380d48043)) (q (w 0xddc616816d109a 0xe5407c8df10ace 0xac200cc0a30032 0x9cc0e981951ec2) (w 0x1ee400180f915b2 0x1401081cb0032 0x20143c980fe8033 0x28c00c882300ee))) (q (q (w 0x392a00cc021000a 0xfd466b872f080a 0x2bf46628a4108be 0x54c3ee80630246) (w 0xa600180f91be2 0x11bc01480570f5d 0x14010802b15b2 0x663db80030032)) (q (w 0x1ed2010cd7d1005 0x25da014c0191afa 0x188418d8579059a 0x2e0c403403b81f2) (w 0x163c07f4043809a 0x15240218367008f 0xa600c80050052 0x10e0ae8cf70055)))) (q (q (q (w 0x10c6be80570fe9 0x1ec202ec00315b2 0xac5c1803b008e 0x1fc201dc54900ba) (w 0x326c0e0404780ae 0x2f5c22e85bb016a 0x5b44f188531bfa 0x11bc2ca8377109a)) (q (w 0x17407c803b008e 0x642a480291706 0xc56c80050056 0xc1d840198f76) (w 0x2a5c4b38c768053 0x16440d38cdd12b2 0x164454e8adf0162 0xac03b803b8006))) (q (q (w 0x20745fc803a808f 0x18ea01dc02b008e 0x17bc141863d1102 0x8dc1a08343055a) (w 0x6747268df503de 0xac03b87b100d2 0x20746be8822808f 0xee01d8153008e)) (q (w 0xea010c0211009 0xee00280190086 0x2b7c3798d490d2d 0x2ebc70e8afd1b2a) (w 0xc2021c02b01f2 0xac02687b9003e 0xec4bc804302a6 0x24aa00fc019000a))))) (q (q (q (q (w 0xc0604031879e 0x6640f78a688077 0x166c0ce8e4d1bea 0xa641ae404380d2) (w 0x344c00e83d11ae2 0x39346fa80430166 0x1884034859b033a 0xac0e5803b0006)) (q (w 0x1ec200ec15d08de 0xba01dc7b517f2 0xbe2cb8e4d00be 0x5cc65080710b01) (w 0x165c0ce8e4d0b72 0x7c01d802b003a 0x760ae80050032 0x1400e897f0031))) (q (q (w 0x102433587f08077 0xec4bc87b900ee 0x1400e8019003e 0x31240018ede800b) (w 0x11bc2cb819d1aaa 0x1eec00c8005003a 0xb40198794800b 0xc1ea82608033)) (q (w 0x2b8404e8016803b 0x83c08f8377074e 0xe43f581cd084a 0x237415387b705ba) (w 0x2b64015846f12da 0x743c78003072a 0x3200bc0190f6a 0x1eb43c780030c32)))) (q (q (q (w 0x3600287b5006a 0x3aca00cc0050f59 0xd240248d3f1d2e 0xb7456f8151021e) (w 0x16440c680090eaa 0x12cc6f988ad1362 0xa24237802511ba 0x5c3c780030056)) (q (w 0x1d541ef876e802f 0x63403587bf0c2e 0xa2401288dd1be6 0x1edc00b878f0006) (w 0x6c400680050032 0x4440318d16801b 0x1fd43ef8b8913b2 0xac5c18bf91036))) (q (q (w 0x2b3a00bc0031586 0x27640888d3f1a6e 0x843f88b890b72 0x2b0c0158621002e) (w 0x7640d340178006 0x4640268041002e 0x40814017805a 0x32c35c86c301da)) (q (w 0x256454b81230de6 0xc034800915be 0x2b0c015846f0f5e 0x5740018017005a) (w 0x600680050032 0xac02680d70f71 0x3400c802d0002 0x26ac3dc40178006)))))) (q (q (q (q (q (w 0x201c5c18822803b 0x52416e815a803f 0x7400f824f144e 0x2456f8017009a) (w 0x1400c802d0512 0x1ebc001802b0002 0x1600180191586 0x5e00180090035)) (q (w 0x5c0018ac30f5d 0xb4000800508de 0xb42c8800d0032 0x9b4000c7bb0032) (w 0x364bd8000800b 0x456c8b8b0c39 0x343da40178006 0xdac4c7856a801b))) (q (q (w 0xac31a850513be 0x96c44e40198006 0x227200dc2f510e2 0xc4a082f904be) (w 0x2b64014800f054e 0xa9c00c800312e6 0x333200ec00315b2 0x34015800116fa)) (q (w 0x18845b887b8803f 0x200fc01f0056 0x18d41d6402199a6 0xce00180010056) (w 0x23fa01ac3030f31 0x8c0ce87b9087e 0xee1bb8d148047 0xd401d80231889)))) (q (q (q (w 0x7c01080331c72 0xea00fc00d003a 0x12fc42f8593188a 0x3430d846f003e) (w 0x87a00fc01d0002 0x3400e801f00ee 0x5ec202834c8043 0x15642028a208047)) (q (w 0xc6459780230c82 0x8401987b08047 0x74006801f12f2 0x22d45a980228067) (w 0x93c0a9837d1c3a 0x12ec40388051c6e 0xac4bc8033096e 0x3400f801d0002))) (q (q (w 0x34fa00ec7ad0042 0xefc20283491612 0x2d4c72085c50e5e 0x18840a98c031a0e) (w 0x8600e8004803f 0x2c331862b0ffd 0x3401080f9003a 0x25e4795400b8002)) (q (w 0x42e980770016 0x2e0068021003a 0x2c56c8019054d 0x12ec1d640198006) (w 0xc000802b0c6a 0x25e4019c7b10047 0x2c0068021006b 0x3334000400b8032))))) (q (q (q (q (w 0x3c00d87f68033 0xa41538973096e 0xc0008ad9002e 0x1400c8034802f) (w 0x740058017001a 0x2ee43c740058f5a 0x36002800b8002 0x1ed4026801f0f7d)) (q (w 0x198c4bd802d001a 0x1ebc0158001000a 0x237200bc0010cfa 0x5c019401b8dda) (w 0x6e001801a803b 0x3403487b9049e 0x8c0168e39003a 0x712006c005002e))) (q (q (w 0xaec46e819502e6 0x2c03487af065a 0x8c71c800d0066 0x41448613002e) (w 0x2e0018005005a 0x1a400d400d8032 0x93c71c87b10f1e 0x2ee400680230f72)) (q (w 0x1ebc002802d0002 0x6000800b041a 0x16ac1868003050d 0x81c47640058006) (w 0x1f3a006c8c30017 0x318a00bc00f0106 0x2acc2dc885112b6 0x23ac3de4019884a)))) (q (q (q (w 0x3200dc00315b2 0x6b4577400d8006 0xec400b807903ae 0x57a00ec00315b2) (w 0x18d445d8abb122e 0x8600e878e803f 0x2b8a011c00d02b9 0x44400402b8b22)) (q (w 0x13647b540339032 0x57453a86210f92 0x43de803309ee 0xd66b18d508067) (w 0xaa020c0130f75 0x13dc0b3802302e6 0x43d985d30f7a 0xff4085849a8047))) (q (q (w 0x17ec3038369001e 0x12c41d88b79048a 0x14409740438006 0x16440ce81c508da) (w 0x10c0b981910962 0x8e3d680030046 0x401180130065 0xce00188ea8047)) (q (w 0x23040858de50f19 0x3d9c6fb827b001e 0x71412680510006 0x1644009819d0056) (w 0x8c01981730322 0x1eec3d680030002 0x8e3c787b50042 0x1e3c0ae84b1000d))))))))) (q (q (q (q (q (q (q (w 0x2ac2015c7b50042 0x59c4038db5006a 0x1cc417081a51026 0xc6c3108875003e) (w 0xc0008a110f7a 0x36b47388014803f 0x7c41781a7084a 0x450880130f7a)) (q (w 0x7e00087b2802b 0x22943d880190f71 0x7c50886350636 0x84011802b002a) (w 0x563dd87ad02ba 0x1fcc0aa800b0985 0xc31085490002 0x5600a803e8017))) (q (q (w 0x1e3a00cc1ad03ad 0xa143494015802a 0xdc1c18729153e 0x364472489bf0a56) (w 0x862cb85b9033a 0x8e3d180250ff5 0x2b02015c59119a1 0x115c310859b056a)) (q (w 0x4f404988ab1576 0x1204000802b0fca 0x373440c402b8ba6 0x400980390056) (w 0x20e4455402b802a 0x1204000801b16fa 0x20646e9882e8067 0xce00080130066)))) (q (q (q (w 0x1ef477d859719a1 0x45c3f5403596fa 0x45c41740378fca 0xcc01b80351032) (w 0x400980150056 0x1e9c5be80d28057 0x4009802b0f2a 0x814143402b802a)) (q (w 0xc56c81db0406 0x148c02c89568067 0x8b401d8e0f0a4e 0xf9427b8457106a) (w 0xac3dd40358b32 0x3c8456c800a8057 0xf9400987ff0902 0xc00080250fe6))) (q (q (w 0x120401282fb0b22 0x543c780030002 0xc01580230056 0x152400286868017) (w 0x456c833b0026 0x233440c40058006 0x2f3c0b240158026 0x4c00a80e90d4a)) (q (w 0x5406687e4802b 0x67443e40158026 0x574011c153117e 0x54c00f8a9d186a) (w 0x2c0008015000a 0x16e412b40058f5a 0x1a5c381857500b6 0x2a545688acf184a))))) (q (q (q (q (w 0x28fc1658a891a3a 0xc0f884f709ea 0x288438182568057 0x15640438bab186a) (w 0x27ec0f880f50056 0x28dc20883491466 0x5740a9831b117e 0x7dc701402b803e)) (q (w 0x20bc1278cdb0c7e 0x2a7461a8c870046 0x4009801f0056 0x5400287ad02a6) (w 0xc2002c0010016 0x2a542aa85590a4a 0x140c2801e802b 0x312c2fa8a2c8047))) (q (q (w 0x544528aab1256 0x130c0e088ed1cde 0x7c2e987bd0c42 0x5600180230016) (w 0x5433b80050f5d 0x8e0018b62802b 0x54015c001014d 0x39bc5c440158f5a)) (q (w 0x1fe445d88ed0b42 0x15243ff81430ffa 0xc600180010026 0xc400183010045) (w 0xc60028015003e 0x1a5c2eb8d671d01 0x2b445198a0d0342 0x7042cf8e851cde)))) (q (q (q (w 0x22ec4768597018a 0xc3de87b90c42 0x5400f803105de 0x4c3df800b000a) (w 0x231c15340318002 0x8201bc00315b2 0x1ee42cb80e91da2 0x5400f8031006e)) (q (w 0x8201cc00b000a 0x7c018803701d2 0x1ee401c802f000a 0x1400a8031006e) (w 0x400987bf0016 0x76c0198864800b 0x12c14f807d0516 0x2e0018ad90602))) (q (q (w 0xa1a002c0050f59 0x22ec16e8003123a 0x22ec17488d4802b 0x143dd402182a6) (w 0x146c387bc800b 0xc0e782a0805f 0x198c30e85ff09ee 0x14017801f098e)) (q (w 0x1d4c34440318f1e 0xc43d08037898e 0x18d40028549193e 0x2324104402f805e) (w 0x7c33187bf196a 0x1463e87b5005e 0x1f8c65a87ee8063 0x1ed4331801f0062)))))) (q (q (q (q (q (w 0x1e3c002802f18fa 0x844002402f8f72 0xe60018d1a8063 0x863df84f70041) (w 0x198c3df86210029 0xc00f84f715b2 0x543318020802b 0x24d40024015803e)) (q (w 0x140178031002a 0xa9a00ac7b90f5a 0x22d400d40218006 0x1ef44b280150636) (w 0xeac282402f800a 0x1e3a018c00315b2 0xcec2e98549006e 0x1400a802f0c6a))) (q (q (w 0x1ed401a87b08077 0xec71f87b0806b 0xbe00f8015005e 0xf9401dc4af0f69) (w 0x18d401b80448087 0x174c00285490086 0xbc19d801f002a 0x15245918052806f)) (q (w 0x1400e824f006a 0x7c01b802f002a 0x762a4802f008a 0x1eb400e826d0009) (w 0xbe5e787b4803b 0x152400088210d11 0x8940f540358676 0xc40ed803303ae)))) (q (q (q (w 0x18740018ad90072 0x7c01780350c1e 0x5400e84af0ba6 0x13a43da402f800a) (w 0x12bc017801f1dca 0x1ec2017c005003a 0x7400a801b1cf6 0x22d2018c01f005e)) (q (w 0x1ec412781530282 0x542e980311c72 0xbe3d6801d005e 0xc01183010f5d) (w 0x35ac01d4023805e 0x2ab436340319e4a 0xce27784f517a6 0x1b3417981371dc1))) (q (q (w 0x30d434b870f0dee 0x154c29280e301ba 0xdd41bd82470066 0x109448181bf0366) (w 0x8cc00185b90fe2 0x349a019c01f0062 0x27641f385df0a4a 0x18842dc84251a0e)) (q (w 0xcc310864f0f62 0x174c0188e390b72 0x38c3738d708067 0x674481837b186a) (w 0x1ebc16d800300d2 0x174c0188e39003e 0x5400280230066 0x163d6802f003a))))) (q (q (q (q (w 0x284a00ac0030511 0xc4d1401d8006 0xbe0018a028047 0x3392018c00316a1) (w 0xc6f940338006 0xde0018b8a806b 0x39ba01dc0030d51 0xc19640438006)) (q (w 0x11e0018948808b 0xc02024c0031d69 0xc56c404d8006 0x96001802480a3) (w 0x2cca004c0030011 0xc02540538006 0xe001809a8097 0x1440148873002d))) (q (q (w 0xbf403c801880af 0x1440148021002e 0x19d400388248033 0x201202cc66f0962) (w 0x1eea02dc8250022 0x16402d84ad000e 0x7c1f287b50cde 0x1ebc00d87bd000a)) (q (w 0x443cc4059804a 0x1e5c3d180070952 0x1e7c74f88e90cf6 0x1ef4002800100b2) (w 0x4600d801f07ca 0x1fe400386711055 0x1e8440e8679095a 0x1400d80111046)))) (q (q (q (w 0x4600f83e50f7a 0x19bc32e815d1061 0x4400f87bd07ca 0x20bc332882a8037) (w 0x4400d882302d6 0x4600f800507ca 0x1e40ed803904d1 0x1e3c0288029002e)) (q (w 0x6e00287b6802f 0xfc25680070079 0x10ea003c67b0f76 0x249c2e288c10e62) (w 0x3c1c41986210636 0x67430d8013030e 0x1c000802511b6 0x7c00880170036))) (q (q (w 0x17d41418b3e800f 0x23043e489670e62 0x18840ce8cdd0636 0x1c3c740118b22) (w 0xcc5e18b30800f 0x1e00387b8802f 0x1ef201cc0030565 0x16e00d80598cea)) (q (w 0x43d984f30019 0x16c006c31b000a 0x1eea02dc48100a2 0x6c33d805b007a) (w 0x400887b280b7 0x236c00d805b00b2 0x19ec3dd803d0036 0x164401c40118036))))))) (q (q (q (q (q (q (w 0x34028831b033a 0x233c3de87b3030e 0x6c00080131e0e 0x6c46d8011000e) (w 0x3671487bc800f 0x1c00d86810f5d 0x46006801a800f 0x1ee2009c0011e11)) (q (w 0x3922003c7ad000e 0x9a001c19d0006 0x12b42e98057132e 0x31f440a80070036) (w 0x43cd81c90002 0xc1c01340398036 0x174c01d80570952 0xee00d8679000e))) (q (q (w 0x1e643f88869004d 0x3724239403d8902 0x107c1aa87590bbe 0xdd40d186c70d36) (w 0x350454285ed0c4e 0x347418d843710a2 0xf400680598b72 0xec4cb801b0cf2)) (q (w 0xe400385d30f7a 0x8c0074039800a 0xdc424b8bb70216 0x193c29085eb0afe) (w 0x1e8a007c5b91652 0x1ef401c86710032 0x15c3c740198036 0xb7401040398036)))) (q (q (q (w 0x1ebc0288007122e 0x1de40444021804a 0xc4c2e9804d03a2 0x271c3cb8b8918a2) (w 0x265c01085b919ee 0x1c00c85d3000a 0x162c00740198072 0xa43fd88090636)) (q (w 0x14401284ad18fa 0x1c01c80190f46 0x9a007c01b027e 0x6c00684a90b12) (w 0x191c342400d800e 0x1c2e9800b0c6a 0x2e006801b027e 0x3600d813f0f75))) (q (q (w 0x1640be400b8016 0x2a1421b87b30346 0x16e4000831b19ee 0x265c0088019800e) (w 0x120400580070ba6 0x1d1428084fc8023 0x168434d80430092 0x271c68e80051942)) (q (w 0xc842dc86211a6e 0x30d2010c0071712 0x16843d886f71a16 0xc842dc8d1d1942) (w 0x6400880211712 0x1c2e989970902 0x2e006800f0016 0x360058bf5000d))))) (q (q (q (q (w 0xfc3c785970005 0x1eec003800b001a 0xe00d800d07c6 0x2e00180130035) (w 0x2cc401986711785 0x2054260861d0bf6 0x3602880011002 0x14430e85fb002d)) (q (w 0x4600587ba801f 0x1fc2007c4c1001d 0x44007867f19ee 0x2c0068ee50c6a) (w 0xc00d80070ba6 0x3e20081c8801b 0x18845b8867f0fe5 0x6742dc858d001e))) (q (q (w 0x3b92007c001102a 0x6c006800f19ee 0x2e001800b000e 0x2c00d83e30021) (w 0x3667b87968017 0x341188cf71e45 0x2694338867f0f7a 0x14400880370c3a)) (q (w 0x2c00d8007000a 0x144fe87b4800b 0xe00380030016 0xaa002c1a91029) (w 0x6a003c7bb0006 0x1eb400180070312 0x18ec0c58b0e8007 0x2e2418e8317165e)))) (q (q (q (w 0x18847218b490a5a 0x2e0168002800f 0x11a006c3130039 0x186400a8023136e) (w 0x20c2007c33b0006 0x4002800b1b9a 0x3e00787b4800b 0x240a3804f0f6d)) (q (w 0x10400240118006 0x3c000801f0022 0x19ec0a387b68003 0x7c00180010012) (w 0x2002c7b9001e 0x163dc800519a6 0xd4456800d0695 0x14000824f0f1e))) (q (q (w 0x3600580030012 0x1edc4d480070f61 0xf9400081470c26 0x3c00f80030012) (w 0x1545d54007800a 0x2d4c0ca8a21038e 0x384c01888990576 0x184c1278009002a)) (q (w 0x7c00683e50002 0x142c680070f7e 0x1e00780030016 0xddc24789cd1229) (w 0x1c3db89a90f62 0x184c002824f002a 0x2c22b80030002 0x1ebc007801f001a)))))) (q (w 0x401180528003 0x1600180150f6a 0x1eec0058dcd003d 0xbc0254005800a) (w 0xc0028001008a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z459 10)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨Z179,(R u57 Z1245 57),Z2170,(R u128 Z3310 128)⟩,⟨(R Z534 u15 15),(R u78 Z1538 78),(R Z2353 u14 14),Z3548⟩,⟨Z921,(R u51 Z1785 51),(R (R (R u51 Z2616 51) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),Z2025,(R u57 Z3106 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2250,Z3327⟩,⟨(R u10 Z576 10),Z1571,Z2382,Z3633⟩,⟨Z953,Z1831,Z2768,Z3936⟩⟩,⟨⟨(R u65 Z118 65),Z1192,Z2049,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z402,(R Z1392 u92 92),Z2266,Z3424⟩,⟨(R u78 (R Z718 u74 74) 78),Z1614,Z2420,Z3696⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),Z2815,Z4017⟩⟩,⟨⟨Z157,Z1216,(R Z2086 u33 33),(R u128 Z3294 128)⟩,⟨(R u10 Z473 10),Z1504,(R u101 Z2304 101),Z3489⟩,⟨(R u78 Z815 78),(R u114 Z1750 114),Z2483,Z3816⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨Z184,(R u121 Z1265 121),Z2188,(R u128 Z3314 128)⟩,⟨Z546,(R u78 Z1543 78),(R u78 Z2359 78),Z3598⟩,⟨(R u114 Z925 114),Z1800,(R u51 Z2652 51),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),Z2030,(R u57 Z3118 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1341,Z2254,Z3353⟩,⟨(R (R Z612 u74 74) u92 92),Z1580,Z2388,Z3644⟩,⟨(R Z957 u17 17),(R (R Z1844 u44 44) u164 164),(R (R Z2778 u50 50) u53 53),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2055,Z3227⟩,⟨Z406,(R u21 Z1452 21),Z2270,Z3430⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2435,Z3746⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,Z2840,Z4024⟩⟩,⟨⟨Z161,Z1221,(R u121 Z2102 121),(R u128 Z3298 128)⟩,⟨(R (R u10 Z480 10) u14 14),Z1515,(R u101 Z2322 101),Z3496⟩,⟨(R u78 Z819 78),(R u114 Z1754 114),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3823⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),(R Z2908 u116 116),Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,Z1128,Z2009,(R u121 Z3028 121)⟩,⟨Z190,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨Z558,Z1548,Z2367,Z3604⟩,⟨(R u114 Z929 114),(R (R Z1815 u97 97) u115 115),(R u51 Z2656 51),Z3922⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4166,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1169 85),Z2034,(R u121 Z3143 121)⟩,⟨Z372,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2258,Z3384⟩,⟨(R Z616 u92 92),Z1588,(R Z2404 u15 15),Z3663⟩,⟨Z979,(R Z1867 u116 116),(R u114 Z2796 114),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1201,Z2062,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),Z2276,Z3447⟩,⟨Z795,(R Z1653 u92 92),Z2450,Z3753⟩,⟨(R Z1036 u92 92),(R u37 Z1910 37),(R (R Z2858 u115 115) u117 117),Z4033⟩⟩,⟨⟨Z165,Z1225,(R u10 Z2135 10),(R u128 Z3302 128)⟩,⟨Z515,(R Z1525 u14 14),Z2332,Z3519⟩,⟨(R Z828 u79 79),Z1765,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3868⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R u57 Z2926 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4123,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1140 21),Z2019,(R u121 Z3041 121)⟩,⟨(R u78 Z287 78),(R u10 Z1296 10),Z2219,Z3322⟩,⟨Z565,Z1558,Z2372,Z3611⟩,⟨(R u51 Z943 51),Z1822,Z2666,Z3928⟩⟩,⟨⟨(R u1 Z104 1),Z1188,Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),(R Z1388 u92 92),Z2262,Z3415⟩,⟨(R u78 Z651 78),(R Z1605 u79 79),Z2411,Z3670⟩,⟨Z990,(R u37 Z1873 37),(R u51 Z2811 51),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1206,(R u57 Z2070 57),Z3263⟩,⟨(R Z455 u74 74),(R u85 Z1487 85),(R u37 Z2287 37),Z3472⟩,⟨(R (R Z799 u14 14) u15 15),Z1727,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1914 37),Z2869,Z4041⟩⟩,⟨⟨Z175,Z1230,(R (R Z2166 u74 74) u122 122),(R u128 Z3306 128)⟩,⟨Z522,(R u78 Z1532 78),Z2343,Z3525⟩,⟨Z900,Z1774,(R u51 Z2607 51),Z3895⟩,⟨(R u21 Z1082 21),(R u37 Z1971 37),(R u121 Z2935 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨Z181,(R u57 Z1248 57),Z2181,(R u128 Z3311 128)⟩,⟨(R Z538 u15 15),Z1539,(R Z2354 u14 14),Z3550⟩,⟨(R u114 Z922 114),(R Z1787 u33 33),(R (R (R u51 Z2618 51) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4137,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1154 u151 151),Z2026,(R u57 Z3111 57)⟩,⟨Z332,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2251,Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2383,Z3635⟩,⟨(R u51 Z954 51),(R (R Z1839 u44 44) u164 164),Z2769,Z3937⟩⟩,⟨⟨(R u65 Z125 65),Z1193,Z2050,(R u128 Z3199 128)⟩,⟨Z403,Z1393,Z2267,Z3425⟩,⟨(R u78 (R Z719 u74 74) 78),Z1620,Z2425,Z3703⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R u51 Z2823 51),Z4018⟩⟩,⟨⟨Z158,Z1217,(R u121 Z2093 121),(R u128 Z3295 128)⟩,⟨(R u10 Z474 10),Z1507,(R u101 Z2311 101),Z3491⟩,⟨(R u78 Z816 78),Z1751,Z2488,Z3817⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨Z185,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3315 128)⟩,⟨Z547,Z1544,Z2361,Z3601⟩,⟨Z926,Z1809,(R u51 Z2653 51),Z3916⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4162,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1166 85),Z2031,(R Z3129 u53 53)⟩,⟨Z353,Z1358,Z2255,Z3357⟩,⟨(R Z613 u74 74),Z1583,Z2390,Z3645⟩,⟨Z967,Z1859,(R u114 Z2790 114),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1197,Z2056,Z3231⟩,⟨(R u10 (R u1 Z408 1) 10),(R u21 Z1456 21),Z2271,Z3443⟩,⟨(R u78 (R Z723 u74 74) 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3747⟩,⟨Z1016,(R u37 Z1906 37),Z2841,Z4025⟩⟩,⟨⟨Z162,Z1222,(R u121 Z2106 121),(R u128 Z3299 128)⟩,⟨(R (R u10 Z481 10) u14 14),Z1518,Z2325,Z3500⟩,⟨Z820,(R u114 Z1755 114),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3825⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,(R u57 Z2923 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4120,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1130 21),Z2011,(R u121 Z3029 121)⟩,⟨Z191,Z1288,Z2205,Z3319⟩,⟨(R Z559 u79 79),Z1553,(R u78 Z2368 78),Z3606⟩,⟨(R Z930 u81 81),(R (R Z1817 u97 97) u115 115),(R u51 Z2657 51),Z3923⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),Z2035,(R u121 Z3144 121)⟩,⟨Z373,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2259,Z3385⟩,⟨(R (R Z617 u74 74) u92 92),Z1592,(R Z2406 u15 15),Z3665⟩,⟨(R (R Z985 u81 81) u115 115),(R Z1868 u116 116),(R u114 Z2797 114),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z148,Z1202,Z2063,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u37 Z2278 37),Z3469⟩,⟨Z796,Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3755⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1911 37),Z2859,Z4034⟩⟩,⟨⟨Z172,Z1226,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3303 128)⟩,⟨Z516,(R Z1526 u14 14),Z2335,Z3521⟩,⟨Z883,Z1770,(R u51 Z2600 51),Z3870⟩,⟨(R u21 Z1079 21),(R u37 Z1961 37),(R u57 Z2927 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4124,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1141 21),Z2020,Z3052⟩,⟨(R u78 Z288 78),(R u10 Z1305 10),Z2220,Z3323⟩,⟨(R u10 Z566 10),Z1560,(R u78 Z2373 78),Z3612⟩,⟨Z944,Z1824,Z2667,Z3929⟩⟩,⟨⟨(R u65 Z115 65),Z1189,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z395,(R Z1389 u92 92),Z2263,Z3417⟩,⟨(R (R Z670 u69 69) u79 79),Z1606,Z2413,Z3689⟩,⟨Z992,(R u37 Z1875 37),(R u51 Z2812 51),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z152,Z1213,(R u57 Z2074 57),(R u128 Z3291 128)⟩,⟨(R u10 Z462 10),Z1496,(R u37 Z2290 37),Z3473⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1735 u33 33) u50 50),(R u128 Z2467 128),Z3811⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z1931 u166 166),Z2872,Z4046⟩⟩,⟨⟨Z176,Z1235,(R (R Z2167 u74 74) u122 122),(R u128 Z3307 128)⟩,⟨Z528,Z1533,Z2346,Z3545⟩,⟨(R (R Z906 u17 17) u50 50),(R u51 Z1775 51),(R u51 Z2610 51),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),(R u121 Z2936 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4105,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨Z182,(R u57 Z1251 57),Z2183,(R u128 Z3312 128)⟩,⟨Z541,(R u78 Z1540 78),(R Z2355 u14 14),Z3551⟩,⟨Z923,Z1796,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z2028,(R u57 Z3112 57)⟩,⟨Z333,(R (R Z1339 u74 74) u122 122),Z2252,Z3351⟩,⟨Z600,(R Z1577 u15 15),Z2385,Z3639⟩,⟨(R u51 Z955 51),(R (R Z1842 u44 44) u164 164),Z2773,Z3938⟩⟩,⟨⟨(R u65 Z126 65),Z1194,Z2052,(R Z3209 u122 122)⟩,⟨Z404,Z1447,Z2268,Z3427⟩,⟨(R u78 (R Z720 u74 74) 78),(R (R Z1627 u28 28) u160 160),(R Z2430 u79 79),Z3742⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R u51 Z2824 51),Z4019⟩⟩,⟨⟨Z159,Z1219,(R u121 Z2096 121),(R u128 Z3296 128)⟩,⟨(R u10 Z475 10),Z1511,(R u101 Z2313 101),Z3493⟩,⟨(R u78 Z817 78),(R u114 Z1752 114),(R u114 Z2574 114),Z3820⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z186,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3316 128)⟩,⟨Z548,(R u78 Z1545 78),(R u78 Z2362 78),Z3602⟩,⟨(R u114 Z927 114),(R (R Z1812 u97 97) u115 115),(R u51 Z2654 51),Z3917⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u85 Z1167 85),Z2032,(R u121 Z3132 121)⟩,⟨Z370,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2256,Z3359⟩,⟨(R (R Z614 u74 74) u92 92),Z1584,Z2394,Z3651⟩,⟨Z968,(R Z1865 u116 116),(R u114 Z2791 114),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2057,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u21 Z1458 21),Z2274,Z3445⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,Z3749⟩,⟨Z1018,(R u37 Z1907 37),Z2852,Z4030⟩⟩,⟨⟨Z163,Z1223,(R u121 Z2109 121),(R u128 Z3300 128)⟩,⟨(R (R u10 Z484 10) u14 14),(R Z1521 u14 14),Z2329,Z3501⟩,⟨Z821,(R u114 Z1758 114),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3854⟩,⟨Z1076,Z1958,(R u57 Z2924 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4121,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),Z2016,(R u121 Z3037 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1293,Z2217,Z3320⟩,⟨(R Z560 u79 79),Z1554,(R u78 Z2370 78),Z3608⟩,⟨Z936,Z1818,Z2664,Z3924⟩⟩,⟨⟨(R u1 Z102 1),Z1182,Z2042,Z3158⟩,⟨(R Z375 u136 136),Z1381,Z2260,Z3412⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1597,(R Z2408 u15 15),Z3666⟩,⟨(R (R Z988 u81 81) u115 115),(R Z1869 u116 116),(R Z2803 u117 117),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z149,Z1203,Z2064,(R u128 Z3246 128)⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R u37 Z2284 37),Z3470⟩,⟨Z797,Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R Z1038 u116 116),(R u37 Z1912 37),Z2862,Z4035⟩⟩,⟨⟨Z173,Z1227,Z2144,(R u128 Z3304 128)⟩,⟨Z520,Z1527,Z2340,Z3522⟩,⟨Z894,(R u51 Z1771 51),(R u51 Z2604 51),Z3871⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u57 Z2928 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),Z2022,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R u78 Z291 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3325⟩,⟨(R u10 Z567 10),Z1562,(R u78 Z2374 78),Z3613⟩,⟨(R u51 Z945 51),Z1825,Z2753,Z3930⟩⟩,⟨⟨(R u65 Z116 65),Z1190,Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z400,(R Z1390 u92 92),Z2264,Z3418⟩,⟨(R u78 Z711 78),Z1608,Z2414,Z3690⟩,⟨Z995,(R u37 Z1879 37),(R u51 Z2813 51),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z154,Z1214,(R u57 Z2076 57),(R u128 Z3292 128)⟩,⟨(R u10 Z463 10),Z1500,(R u37 Z2291 37),Z3475⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1737 u33 33) u50 50),(R u128 Z2475 128),Z3813⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),Z2875,Z4048⟩⟩,⟨⟨Z177,(R u57 Z1239 57),(R (R Z2168 u74 74) u122 122),(R u128 Z3308 128)⟩,⟨Z532,(R u78 Z1536 78),(R Z2351 u14 14),Z3546⟩,⟨(R (R Z908 u17 17) u50 50),(R u51 Z1782 51),(R u51 Z2613 51),Z3900⟩,⟨(R u21 Z1084 21),(R u37 Z1974 37),(R u121 Z2937 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨Z183,(R Z1256 u17 17),Z2185,(R u128 Z3313 128)⟩,⟨Z542,(R u78 Z1542 78),Z2356,Z3560⟩,⟨(R u114 Z924 114),Z1798,(R (R (R u51 Z2620 51) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2029,(R u57 Z3117 57)⟩,⟨Z336,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2253,Z3352⟩,⟨Z609,(R Z1579 u15 15),Z2387,Z3641⟩,⟨(R u51 Z956 51),(R (R Z1843 u44 44) u164 164),(R (R Z2776 u50 50) u53 53),Z3939⟩⟩,⟨⟨(R u65 Z127 65),Z1195,Z2054,Z3211⟩,⟨Z405,(R u21 Z1449 21),Z2269,Z3428⟩,⟨(R u78 Z721 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3743⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2830 u53 53),Z4022⟩⟩,⟨⟨Z160,Z1220,(R u121 Z2100 121),(R u128 Z3297 128)⟩,⟨(R u10 Z479 10),Z1513,(R u101 Z2317 101),Z3495⟩,⟨(R u78 Z818 78),Z1753,(R u114 Z2586 114),Z3821⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),(R u128 Z2900 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u121 Z3026 121)⟩,⟨Z187,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨Z554,(R u78 Z1546 78),Z2366,Z3603⟩,⟨(R u114 Z928 114),(R (R Z1814 u97 97) u115 115),(R u51 Z2655 51),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),Z2033,(R u121 Z3138 121)⟩,⟨Z371,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2257,Z3375⟩,⟨(R (R Z615 u74 74) u92 92),Z1586,Z2399,Z3661⟩,⟨Z970,Z1866,(R u114 Z2792 114),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1200,Z2058,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u21 Z1461 21),Z2275,Z3446⟩,⟨Z794,(R u128 Z1636 128),Z2444,Z3752⟩,⟨Z1027,(R u37 Z1908 37),(R (R Z2855 u115 115) u117 117),Z4032⟩⟩,⟨⟨Z164,Z1224,Z2117,(R u128 Z3301 128)⟩,⟨Z512,(R Z1524 u14 14),Z2330,Z3517⟩,⟨Z822,(R Z1760 u97 97),(R (R u114 Z2592 114) u122 122),Z3866⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),(R u57 Z2925 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),Z2017,(R u121 Z3038 121)⟩,⟨(R u78 Z284 78),(R u10 Z1294 10),Z2218,Z3321⟩,⟨(R Z564 u79 79),Z1557,(R u78 Z2371 78),Z3610⟩,⟨Z941,Z1819,Z2665,Z3925⟩⟩,⟨⟨(R u1 Z103 1),Z1187,Z2043,Z3178⟩,⟨(R Z376 u136 136),Z1384,Z2261,Z3413⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1603 u79 79),Z2409,Z3668⟩,⟨Z989,(R Z1870 u116 116),Z2806,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1205,(R u57 Z2067 57),(R u128 Z3247 128)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R u37 Z2285 37),Z3471⟩,⟨(R (R Z798 u14 14) u15 15),Z1725,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1913 37),Z2863,Z4038⟩⟩,⟨⟨Z174,Z1228,(R Z2164 u122 122),(R u128 Z3305 128)⟩,⟨Z521,(R u78 Z1529 78),Z2341,Z3524⟩,⟨Z897,(R u51 Z1773 51),(R u51 Z2606 51),Z3872⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1143 21),Z2023,Z3105⟩,⟨(R Z296 u69 69),(R (R Z1336 u92 92) u122 122),Z2222,Z3326⟩,⟨Z570,Z1566,(R u78 Z2375 78),Z3632⟩,⟨(R u51 Z946 51),Z1830,Z2767,Z3931⟩⟩,⟨⟨(R u65 Z117 65),Z1191,Z2048,(R (R Z3183 u58 58) u190 190)⟩,⟨Z401,(R Z1391 u92 92),Z2265,Z3420⟩,⟨(R u78 Z713 78),Z1609,Z2416,Z3694⟩,⟨Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z156,Z1215,(R u57 Z2080 57),(R u128 Z3293 128)⟩,⟨(R u10 Z469 10),Z1501,(R Z2299 u173 173),Z3488⟩,⟨(R u78 Z814 78),Z1749,(R u128 Z2478 128),Z3814⟩,⟨(R u21 Z1046 21),(R u101 Z1935 101),(R (R Z2880 u64 64) u184 184),Z4049⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R (R Z2169 u74 74) u122 122),(R u128 Z3309 128)⟩,⟨(R Z533 u15 15),Z1537,(R Z2352 u14 14),Z3547⟩,⟨Z920,(R u51 Z1784 51),(R (R (R u51 Z2615 51) u59 59) u179 179),Z3901⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),(R u121 Z2938 121),Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

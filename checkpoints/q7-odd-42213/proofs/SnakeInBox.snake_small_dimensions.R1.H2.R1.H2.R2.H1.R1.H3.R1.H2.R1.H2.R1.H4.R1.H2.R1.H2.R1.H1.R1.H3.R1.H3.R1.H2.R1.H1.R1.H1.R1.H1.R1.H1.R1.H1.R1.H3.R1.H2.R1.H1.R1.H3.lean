import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2613732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 3020201997) (lf 14631420108) (lf 1639378441399271468)) (node (node (lf 110512261111943) (lf 123158724870216) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 8855446076609906966672) (lf 137454121795762)) (node (lf 47832446984199) (lf 68723839311917) (lf 123709622493337) (lf 16175079617)) (node (lf 99517145063557) (lf 117111747322053) (lf 123710025162959) (lf 3293509))) (node (node (node (lf 11074084997) (lf 1835104) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 15906480269) (lf 13503521126143398363182)) (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (lf 4026966052) (lf 981902380739747986) (lf 1144052860663316666)) (node (lf 17593863946248) (lf 1135012671898681516) (lf 6376087635) (lf 3326211)) (node (lf 56628540137479) (lf 56630687948871) (lf 53332622835744) (lf 3227987))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 16040714439) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34088551759894) (lf 990909030104334484) (lf 69827243532351)) (node (lf 1270064576834265106) (lf 106115691372719) (lf 53332555767885) (lf 3178789)) (node (lf 1035927981531652230) (lf 963883583378350214) (lf 1892455) (lf 3309933))) (node (node (node (lf 40133315338245) (lf 123157516910646) (lf 40133315338245) (lf 40133315338245)) (lf 132503030849705) (lf 62127843385361) (lf 16175177905)) (node (lf 117108257235091) (lf 16845873339) (lf 999917878962176150) (lf 17114833089)) (node (lf 53328528744465) (lf 35738289045536) (lf 139103322218701) (lf 3326251)) (node (lf 92919873962120) (lf 119310502125705) (lf 66528037642343) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 7315529805) (lf 16980484301)) (node (node (lf 92919001325701) (lf 138551887888456) (lf 92919001325701) (lf 92919001325701)) (lf 11289668611578937106450) (lf 5839167571) (lf 8523849851)) (node (lf 100615582834835) (lf 8389107765) (lf 136904298930377) (lf 1144052859925168320)) (node (lf 12148121765) (lf 117111478853765) (lf 140202699579599) (lf 3227975))) (node (node (node (lf 13221601413) (lf 2064508) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 7449747535) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 103366241173668) (lf 5704925252) (lf 68727664902204)) (node (lf 2147688456) (lf 35738356211759) (lf 14832853147) (lf 3293449)) (node (lf 100617059377319) (lf 12027736550504854511622) (lf 15101304993) (lf 3277151))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 35737416605737) (lf 8781650092566125265038) (lf 62129856716849)) (node (lf 3422740499) (lf 104465887019158) (lf 52232641372183) (lf 69827176415294)) (node (lf 6241624091) (lf 140200551833775) (lf 6510321741) (lf 3326245)) (node (lf 57727112241189) (lf 44535120453701) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 139650191573046) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 101553901350691461298487312) (lf 1007699)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 123709622509781) (lf 17114734817)) (node (lf 106113677861009) (lf 12953575585) (lf 1826911) (lf 3309873)) (node (lf 483373) (lf 7969930299079227113608) (lf 66527500754985) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 14027432133) (lf 1957999)) (node (node (lf 110511187435657) (lf 126458065109076) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 5839151123) (lf 8523833403)) (node (lf 118209782161559) (lf 139100906021045) (lf 9150593986187843240136) (lf 3187075)) (node (lf 1368103) (lf 14295801989) (lf 1843297) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 105564391079976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 7449862223) (lf 140203773452495)) (node (node (lf 26940249612297) (lf 131956831289446) (lf 26940249612297) (lf 26940249612297)) (lf 103366241058964) (lf 119311307530389) (lf 16980598973)) (node (lf 119307280490633) (lf 69823216672815) (lf 9224371956933029675162) (lf 3162391)) (node (lf 127005875314855) (lf 127008023060679) (lf 1892579) (lf 3162467))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 62128917192783) (lf 508967238281003056)) (node (lf 10403094675) (lf 1531963) (lf 51682885550102) (lf 17114718399)) (node (lf 1318945) (lf 35738356260913) (lf 8389369941) (lf 3260711)) (node (lf 468400752277372964) (lf 44535120437257) (lf 495453140528185382) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 123158187999296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751733905) (lf 123709085573265) (lf 679987)) (node (lf 954862087049461892) (lf 68723839311931) (lf 123709622509769) (lf 16980582625)) (node (lf 1351717) (lf 869299194305052832) (lf 69825498701911) (lf 3162431)) (node (lf 1532077) (lf 972891882211803272) (lf 62129453998121) (lf 131951059927056)))) (node (node (node (node (lf 4630618117) (lf 1572928) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 14832738501) (lf 69826572574799)) (node (node (lf 7379382255801213173892) (lf 139652204838996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1482805) (lf 14295916691) (lf 16980598971)) (node (lf 963853893275631750) (lf 139100905971885) (lf 1794139) (lf 3252619)) (node (lf 30239321546759) (lf 56630151028807) (lf 53332555735073) (lf 3342667))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 14027448519) (lf 1144046262788341966)) (node (node (lf 2951623176328392572936) (lf 136355548954736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 34638307581975) (lf 121510330671253) (lf 16980353213)) (node (lf 972865490711134356) (lf 11732696719620923899950) (lf 6510321755) (lf 3293463)) (node (lf 127005875298439) (lf 118211393151111) (lf 15839543460) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 105565330604086) (lf 22541666164743) (lf 22541666164743)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 16175194349)) (node (lf 14161207443) (lf 4228341811) (lf 122610110881943) (lf 1148555359906676926)) (node (lf 4362346513) (lf 292768064666468384) (lf 139103322218715) (lf 3195179)) (node (lf 92919941079177) (lf 468418346611146760) (lf 130857387704486) (lf 3277179))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827497320616) (lf 123709085556881) (lf 2056371)) (node (lf 30238247673863) (lf 35738221977645) (lf 119311441666201) (lf 16980385985)) (node (lf 1315075283132653572) (lf 46734143692805) (lf 12913153249393756520526) (lf 3326271)) (node (lf 3288703013) (lf 181425459019852) (lf 68727060930637) (lf 1245208))))) (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 7315234853) (lf 1679437) (lf 16980517101)) (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 8855446076609906933904) (lf 2039929)) (node (lf 10256632912558071889926) (lf 8389140541) (lf 136903762026697) (lf 1144052860462170336)) (node (lf 12148088997) (lf 13758963909) (lf 140202833862871) (lf 3342661))) (node (node (node (lf 13221568645) (lf 1884262) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 1695823) (lf 13503584177088541343790)) (node (node (lf 112161729937549) (lf 138552827412566) (lf 112161729937549) (lf 112161729937549)) (lf 103915996995749) (lf 1744981) (lf 2072701)) (node (lf 2147688470) (lf 1564735) (lf 4501428942933745877018) (lf 3350935)) (node (lf 10846928735012546469894) (lf 56630687883271) (lf 53332488618016) (lf 3277139))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 13893165199) (lf 62129856946281)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642841255) (lf 990910679573102740) (lf 69826438225983)) (node (lf 14631002258) (lf 140200686117047) (lf 68725987057749) (lf 3195173)) (node (lf 1384489) (lf 1035941177416278150) (lf 61029942616135) (lf 3342701))) (node (node (node (lf 22541666164741) (lf 126456051843126) (lf 22541666164741) (lf 22541666164741)) (lf 106114751783057) (lf 62128917192721) (lf 132507057660081)) (node (lf 117110136283283) (lf 16845889723) (lf 972895731106496662) (lf 17114800369)) (node (lf 53330676293657) (lf 35738154827808) (lf 139103053717709) (lf 3178801)) (node (lf 96768366002312) (lf 119310502109321) (lf 62129454243913) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 131951596797976) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 6241755205) (lf 16980484269)) (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 12282405043) (lf 6107603027) (lf 8389615707)) (node (lf 118207768879251) (lf 8389107757) (lf 123709622395033) (lf 1144050660901912768)) (node (lf 11611185285) (lf 13490495621) (lf 1144037465621479638) (lf 3293511))) (node (node (node (lf 11074183301) (lf 2080894) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 6375989319) (lf 132507192058031)) (node (node (lf 113811198713999) (lf 136354475212896) (lf 113811198713999) (lf 113811198713999)) (lf 103366241173652) (lf 6174711876) (lf 68727664771132)) (node (lf 88520954929301) (lf 69823350956087) (lf 14967070931) (lf 3326217)) (node (lf 96218610196615) (lf 118211393167559) (lf 8302034753247350751392) (lf 3293535))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 62125695672361) (lf 1712209) (lf 62129722695761)) (node (lf 5570224147) (lf 100617260679318) (lf 51682885648454) (lf 69826371108926)) (node (lf 6241624097) (lf 1144019871287689390) (lf 8389402717) (lf 3162407)) (node (lf 26940786663433) (lf 40136939708425) (lf 495453140528414790) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833321) (lf 123709085573321) (lf 1007667)) (node (lf 117110136283269) (lf 1548349) (lf 119311441764553) (lf 17114734785)) (node (lf 123705863905425) (lf 12953559217) (lf 53332690034775) (lf 3326257)) (node (lf 483375) (lf 936859236700815496) (lf 57731273269289) (lf 117657408552976)))) (node (node (node (node (lf 872488965) (lf 1376296) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 14832771277) (lf 69826572574823)) (node (node (lf 110512261177481) (lf 131955623329876) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 12470404365078758055954) (lf 13946306041455445753914)) (node (lf 118209782145171) (lf 106115557138605) (lf 8265118743802991411352) (lf 3195139)) (node (lf 30239724216359) (lf 954875284611965060) (lf 53332690051153) (lf 3244363))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 6375989263) (lf 140203773452463)) (node (node (lf 44532435656713) (lf 136354877866086) (lf 44532435656713) (lf 44532435656713)) (lf 1499191) (lf 117112149942421) (lf 139105067180221)) (node (lf 119307817394313) (lf 11732417495893935570990) (lf 1810525) (lf 3211543)) (node (lf 127004935774343) (lf 118210990497927) (lf 15906660517) (lf 3195235))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 62127843434513) (lf 4169459615997977296944)) (node (lf 12013707411) (lf 4228358203) (lf 119311441748167) (lf 17114587327)) (node (lf 2214797329) (lf 35738356260897) (lf 8389369933) (lf 3309863)) (node (lf 468396903785332744) (lf 468418346611163204) (lf 127008828350631) (lf 3162491))) (node (node (node (lf 79791760533807327459983364) (lf 126456722931776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607913) (lf 123709085556937) (lf 67076786634802)) (node (lf 1237015) (lf 4094124085) (lf 136904298930391) (lf 16980582593)) (node (lf 29140078370853) (lf 1613893) (lf 69825498701903) (lf 3211583)) (node (lf 1532079) (lf 647245) (lf 66527500509225) (lf 136349106503696)))) (node (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 15906480325) (lf 69826572574767)) (node (node (lf 7379454313395251101828) (lf 123159664394326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32988906012708) (lf 14698602707) (lf 17114816731)) (node (lf 963870385950048390) (lf 864795044787683500) (lf 6376104027) (lf 3260675)) (node (lf 56628540153895) (lf 56630687899719) (lf 53332622934096) (lf 3178833))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 14966989007) (lf 1080995317645164718)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34088551858214) (lf 990910679573217476) (lf 1139548160517701820)) (node (lf 972861642219094152) (lf 11732696719070832541742) (lf 68725718605909) (lf 3326231)) (node (lf 819750800968704134) (lf 127007486173319) (lf 15168209060) (lf 3211625))) (node (node (node (lf 40133852209159) (lf 109963377180726) (lf 40133852209159) (lf 40133852209159)) (lf 91882494582086001678942224) (lf 53331750395921) (lf 16175194321)) (node (lf 12013756563) (lf 4228341787) (lf 119311441649815) (lf 17114833145)) (node (lf 6509830161) (lf 35738289143856) (lf 139103053766869) (lf 3244331)) (node (lf 792726454291169416) (lf 114912455614661) (lf 127008761233574) (lf 3309947))) (node (node (node (lf 110510650499207) (lf 139650862661696) (lf 110510650499207) (lf 110510650499207)) (lf 8855301943827497320592) (lf 132506252353737) (lf 1859795)) (node (lf 47830433718279) (lf 4362575925) (lf 136903762043033) (lf 16712081633)) (node (lf 1315079681447600132) (lf 46734412128261) (lf 12913288357932669026382) (lf 3350935)) (node (lf 4094042157) (lf 1695949) (lf 68727060930605) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 7315365933) (lf 5436448837) (lf 16175177933)) (node (node (lf 92918464454789) (lf 131954818023496) (lf 92918464454789) (lf 92918464454789)) (lf 3959873587) (lf 8855446076609772716176) (lf 2040024)) (node (lf 10256777027746147745798) (lf 4094074925) (lf 119311307448473) (lf 1144052860462170304)) (node (lf 11342749829) (lf 112713432342661) (lf 140202833862863) (lf 3162439))) (node (node (node (lf 10000375941) (lf 1966192) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 5436465223) (lf 13503584176538181550126)) (node (node (lf 112161729912964) (lf 139652339056726) (lf 112161729912964) (lf 112161729912964)) (lf 99517816152213) (lf 50583239802948) (lf 68726792364093)) (node (lf 1677901832) (lf 35738356244535) (lf 14967087323) (lf 3178761)) (node (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 123710025179297) (lf 3277149))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 16040845519) (lf 62129856946257)) (node (lf 1204243) (lf 100617327796375) (lf 1761367) (lf 69827176546398)) (node (lf 14631256219) (lf 140200686117039) (lf 6510321749) (lf 3227941)) (node (lf 26940786663461) (lf 1035945575865442438) (lf 61029808365639) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 131953610063926) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607919) (lf 101553310987325458780586000) (lf 1085498367919390896)) (node (lf 99516071190661) (lf 12550824091) (lf 999917878962077846) (lf 17114800353)) (node (lf 53330676293649) (lf 12953575613) (lf 1008927827197329612) (lf 3211569)) (node (lf 96768365985928) (lf 119311039013001) (lf 62129454243881) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 7315497029) (lf 15906480301)) (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 5704933395) (lf 8389615675)) (node (lf 100615582834823) (lf 106115557187765) (lf 136904298930329) (lf 1135043461647171776)) (node (lf 12148056197) (lf 14295867589) (lf 1144037465621479630) (lf 3342663))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 7449731143) (lf 140203907735759)) (node (node (lf 113261375774854) (lf 138553498501216) (lf 113261375774854) (lf 113261375774854)) (lf 99517749035156) (lf 121510599237843) (lf 68726725247036)) (node (lf 88520954929289) (lf 69823350956079) (lf 16846151899) (lf 3178765)) (node (lf 127005338443943) (lf 127007486189767) (lf 1859683) (lf 3318163))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 53331750412361) (lf 62129722499121)) (node (lf 369322658980085779) (lf 104465886920854) (lf 51682885648406) (lf 17114816751)) (node (lf 32987496529932) (lf 1144019321196298414) (lf 68725718556749) (lf 3211559)) (node (lf 26940786647049) (lf 57729796874311) (lf 495453140528414758) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 116561118134336) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766673) (lf 132505178595529) (lf 811091)) (node (lf 810731505810817156) (lf 35738222026805) (lf 136903762043093) (lf 17114603713)) (node (lf 123708011454617) (lf 12953559201) (lf 69825498701915) (lf 3227955)) (node (lf 163831125229612) (lf 972888033719779464) (lf 66528037642313) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 1474612) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 15906513101) (lf 62129856897103)) (node (node (lf 110512261243017) (lf 136353669906516) (lf 110512261243017) (lf 110512261243017)) (lf 12550824083) (lf 14430150867) (lf 17114833147)) (node (lf 118209782145159) (lf 139101174472885) (lf 9150593986187843240088) (lf 3219847)) (node (lf 25841275035655) (lf 1630279) (lf 53332690051105) (lf 3260747))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 7449731087) (lf 131407143362735)) (node (node (lf 44533509398537) (lf 138553901154406) (lf 44533509398537) (lf 44533509398537)) (lf 34638307680279) (lf 121510599237781) (lf 16980484317)) (node (lf 720660063086346376) (lf 11732696719620923932726) (lf 53332555817045) (lf 3227927)) (node (lf 127005875364007) (lf 127007083520135) (lf 15906414757) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695639569) (lf 53331750395977) (lf 508967238012370992)) (node (lf 14161191059) (lf 4094124083) (lf 119311441748119) (lf 140204578824415)) (node (lf 4362346521) (lf 35738356162593) (lf 105181121531399715726983244) (lf 3326247)) (node (lf 468400752277372936) (lf 468414498119122952) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 131954281152576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 132505178579145) (lf 2056419)) (node (lf 30238247673875) (lf 68723570860085) (lf 123709622509721) (lf 16980517089)) (node (lf 24741763391493) (lf 46734412161093) (lf 69825364451415) (lf 3277119)) (node (lf 12483674284) (lf 745549) (lf 13282196226605860044840) (lf 138548129792016)))) (node (node (node (node (lf 9463472261) (lf 1736788) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 13758931085) (lf 69826438291535)) (node (node (lf 7379454317793297612932) (lf 126458199326806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4026966066) (lf 14430134419) (lf 17114816699)) (node (lf 1253401) (lf 1135012671898730676) (lf 6241869907) (lf 3293443)) (node (lf 56627600613383) (lf 47833655336967) (lf 53332622934048) (lf 3211601))) (node (node (node (lf 4764917767) (lf 131952670539816) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 16040730831) (lf 1144046262788145326)) (node (node (lf 7674638247921714299016) (lf 139654083887216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34088551858198) (lf 990910679573217428) (lf 2089087)) (node (lf 972865490711134344) (lf 106115691405495) (lf 6241869909) (lf 3277083)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 129757540286628) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 116560447045686) (lf 40134925950983) (lf 40134925950983)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 16175194289)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 118211661586583) (lf 17114833137)) (node (lf 6510092321) (lf 35738289143840) (lf 123709890928845) (lf 3260715)) (node (lf 96768366002340) (lf 119310502125765) (lf 130857387475110) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 116561655005256) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 132505178546321) (lf 1859763)) (node (lf 47832447000599) (lf 68723839311925) (lf 123709622493385) (lf 16712081601)) (node (lf 99517413531813) (lf 1459208065542299652) (lf 12913288357382577635406) (lf 3178821)) (node (lf 7315267629) (lf 1794253) (lf 62129722466349) (lf 100065759117336))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 7315234829) (lf 6241787981) (lf 16175177901)) (node (node (lf 110510650499205) (lf 136352864600136) (lf 110510650499205) (lf 110510650499205)) (lf 3691405331) (lf 1728595) (lf 2056315)) (node (lf 10256777044238822162438) (lf 68723570810925) (lf 136903762026649) (lf 1144052860462039232)) (node (lf 99517413499013) (lf 14295834821) (lf 140202699612375) (lf 3211591))) (node (node (node (lf 11074117765) (lf 2031736) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 6376005711) (lf 140203907735783)) (node (node (lf 1216014783430647814) (lf 126458870415456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103915996881045) (lf 6174711890) (lf 68727664902236)) (node (lf 17593863946248) (lf 69823350956091) (lf 16846135515) (lf 3211529)) (node (lf 10847144912193109417990) (lf 12027736546106405347334) (lf 15101305041) (lf 3211615))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 16040714383) (lf 62129856946225)) (node (lf 1812127763) (lf 104465887019174) (lf 52232641470487) (lf 69827176546366)) (node (lf 4093911067) (lf 140200551866551) (lf 68725987057741) (lf 3309861)) (node (lf 22542605918217) (lf 1646665) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766697) (lf 101553901283135817486237712) (lf 1007715)) (node (lf 117108257235077) (lf 16845856923) (lf 999917328870719638) (lf 17114800321)) (node (lf 10625756967207516176400) (lf 12953575601) (lf 1135030266232520908) (lf 3244337)) (node (lf 385069) (lf 972891882211819716) (lf 66527500755017) (lf 109960827043856)))) (node (node (node (node (lf 9798992004) (lf 138548666662936) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 7315628109) (lf 1135039063399170220)) (node (node (lf 92919001391241) (lf 123159530176596) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 6107619411) (lf 8523833435)) (node (lf 118207768879239) (lf 139101174472891) (lf 136903761928345) (lf 3162371)) (node (lf 810742502202318980) (lf 13758931077) (lf 1144037465621446862) (lf 3162443))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 5302181903) (lf 140203907735727)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 119311307530437) (lf 16980599021)) (node (lf 119307280507017) (lf 69823216705591) (lf 16846119067) (lf 3211535)) (node (lf 100616656707719) (lf 113812943986823) (lf 23757373539) (lf 3342687))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 62127843434569) (lf 508967238281003088)) (node (lf 10134659219) (lf 855784546461073558) (lf 47834259308566) (lf 17114816703)) (node (lf 50581561622540) (lf 1581121) (lf 6241820749) (lf 3227943)) (node (lf 216195324652584968) (lf 44535120453641) (lf 468430992672604198) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 114912858284177) (lf 811059)) (node (lf 954846693886673028) (lf 4362575931) (lf 119311441764505) (lf 16980582641)) (node (lf 123158188531856) (lf 12953460897) (lf 53332690001999) (lf 3309875)) (node (lf 1433773) (lf 972891882211819656) (lf 66528037642281) (lf 126453501706256)))) (node (node (node (node (lf 4630585349) (lf 1490998) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14027432077) (lf 62129856897071)) (node (node (lf 6198790635083801870468) (lf 138552693194836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837769598330101906) (lf 14698586323) (lf 16980599003)) (node (lf 819738705199775878) (lf 139101174472877) (lf 9150593986187708924056) (lf 3227907)) (node (lf 56628003282983) (lf 47834058006599) (lf 53332689952801) (lf 3293515))) (node (node (node (lf 2617319431) (lf 117659019165736) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 4058707078566841466894) (lf 140203773255855)) (node (node (lf 44533509529617) (lf 139653412798566) (lf 44533509529617) (lf 44533509529617)) (lf 30239992635415) (lf 119311307415701) (lf 16980484285)) (node (lf 7969714099905612644488) (lf 11732696719620923932718) (lf 68725987057755) (lf 3277079)) (node (lf 127005338427527) (lf 127008023109831) (lf 15839543492) (lf 3309923))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 62127843418185) (lf 508966138500743216)) (node (lf 12013723795) (lf 8254890043) (lf 122610110881991) (lf 140204578824383)) (node (lf 6509830169) (lf 35738221944865) (lf 123709890978005) (lf 3162411)) (node (lf 468400752277356552) (lf 468418346611163144) (lf 130857387704518) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 136352327729216) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 114912724066449) (lf 2056403)) (node (lf 47830433718291) (lf 8389107771) (lf 136903762043081) (lf 16980517057)) (node (lf 29139809902597) (lf 42336097181701) (lf 69825364418639) (lf 3309887)) (node (lf 1417261) (lf 745551) (lf 1941613) (lf 139647641436176)))) (node (node (node (node (lf 10000343173) (lf 1753174) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 15906611405) (lf 69826438291503)) (node (node (lf 9887797121270329483268) (lf 131955757547606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557179428) (lf 14698569875) (lf 16846119099)) (node (lf 18143619768329) (lf 1135012671898730668) (lf 8255152219) (lf 3318163)) (node (lf 56628540203047) (lf 56629748359175) (lf 436900847076114464) (lf 3293521))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 14966972615) (lf 1144045712428351662)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239925518358) (lf 972894631594852500) (lf 69827243663455)) (node (lf 972865490711117960) (lf 140200686117051) (lf 8389369947) (lf 3211553)) (node (lf 1035927981128999046) (lf 1035945575865450695) (lf 15839297700) (lf 3244397))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 106114751783081) (lf 53331750363153) (lf 16175177937)) (node (lf 99516071190675) (lf 12819341499) (lf 999917878962176198) (lf 17114833121)) (node (lf 35736342700049) (lf 292768064666468384) (lf 139103322218709) (lf 3309867)) (node (lf 792726454291169416) (lf 110514274869385) (lf 1071983720075411622) (lf 1179664))) (node (node (node (lf 110511187370119) (lf 117661166649416) (lf 110511187370119) (lf 110511187370119)) (lf 3691421747) (lf 8855446076609906966728) (lf 1728691)) (node (lf 47832446984211) (lf 4362575917) (lf 136904298930389) (lf 16711950529)) (node (lf 11611218085) (lf 1459212463857246212) (lf 123710025195735) (lf 3227973)) (node (lf 4094009381) (lf 1794255) (lf 1639371844329504812) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a462c39b0995 0x2192463c3a10ade 0x3a464c8630bc2 0xa2c16448cb8106) (w 0x233e34486c8919b 0x1292468c4890999 0x7d2469c6a70cd2 0x1b2219fc33f068a)) (q (w 0x22c00743458cd2 0x9fc14e48d580fe 0x23662c484de91af 0x236e2e7866f057d) (w 0xaea46ec39b09a1 0x5e40f683310326 0x1c4438c87410eb6 0x237e003870f0e2e))) (q (q (w 0x48a470c67d0bb1 0x184c36348e381fa 0x12cc0c182ae91cb 0x19ac15e48e78cfe) (w 0x23ae33884cc91d3 0x129a476c27f0579 0x39400748ef8912 0xeac27248f181be)) (q (w 0xe2425f48f38b02 0xbec14e48f581d6 0x1d4247cc67111ef 0x140c43647518f96) (w 0x21f247dc87710d6 0x225247ec5070a1e 0x23f647e88870a0a 0x203440085031005)))) (q (q (q (w 0x3a425e48fd91fa 0x1b9c36d887891ff 0x230c379887a9203 0x1f5c3c849019202) (w 0x29c1fc872f1207 0x5b441040a78002 0x223a482c13d0e5f 0x21f2483c8810a0a)) (q (w 0x241e483850b0a02 0x226a484c5e10ca9 0x21fa485c88109f2 0x242e48584f50a16) (w 0x2062486c90510e1 0x243609e890d02da 0x22fc46086e110ed 0x1414436490f9202))) (q (q (w 0x6c42ed491190d6 0x21cc42c83b11227 0x2456437883110d6 0x1b1248bc3b109c5) (w 0x246e26589198cd2 0x21c21c0c3810975 0x22ba48ec86b0a16 0x208248fc88b0a16)) (q (w 0x1392490c81b0a16 0xcac36449238766 0x249e3998102924b 0x412494c17d03e9) (w 0x99c0fa492b8e66 0x89c11182ba925b 0x89e13f829e8447 0x24be29985f70d75))))) (q (q (q (q (w 0x19ac14086c50675 0x21f407488489263 0x1c7e38f87389267 0x1ce642b80e91131) (w 0x24d642980e91125 0xfe43af87ad0f2d 0x34c007493783da 0x24ee31781f49273)) (q (w 0xaaa49ec1af0595 0x3a49fc0e3051e 0x10d448d494181c6 0xecc007442f885e) (w 0x250e19182c8886b 0x1d860f687230ec1 0x132a4a2c4950979 0x6bc1664947868a))) (q (q (w 0x252e19183609293 0xfba39ac7d10e69 0x1cea4a6c3ed0822 0x8240fa473b8e46) (w 0x13e428788a0929f 0x221c27d887e92a3 0xa4c007495192a2 0x25560d482cc92a7)) (q (w 0x203a4abc34703e9 0x9cc0f249598a86 0x257624484a892b7 0x1b22491c57f1245) (w 0x19fc165495f8d1e 0x258e34b853092c3 0x7b24b2c6710951 0x254c165475f8ebe)))) (q (q (q (w 0x13324b3c1b1076a 0x42c0074969868a 0x3a4b6c10f12d7 0x3a4b7c10d0212) (w 0xc2435549718722 0x3ac4a049738a96 0x25d61c684009283 0x12fa4bbc54b0d55)) (q (w 0x3840074979870e 0x94c1b0497b81ce 0x227c4bfc32b12fb 0x260636d86ef114a) (w 0xfc24c1c5f70b71 0x4f24c2c44b00ae 0xe4425f49878122 0x262e34486aa9313))) (q (q (w 0x10444c6c4150b6d 0xcac1b0498f88fe 0x10041c684ba9323 0x265619582ba9327) (w 0x265e119822d06e1 0x22624ccc2fd1315 0x106c307499b8dc6 0x267e1c385ba933b)) (q (w 0x1a024d0c4970801 0x140c342469f8d3e 0x2696338829c9347 0x1f1a4d3c1f30d41) (w 0x18844d4c3f91206 0x26b633589249357 0x26c62b889af932a 0x1c5a4d9c06d0fb9)))))) (q (q (q (q (q (w 0x1c3ad89b58fa2 0x26e61b985b6936f 0x1e3c388877d06fd 0x84c30749bb87f2) (w 0x7924dec5b70b76 0x26fe307820d0426 0x16ec35b84b70561 0x7d24e0c1830b72)) (q (w 0xaac4e1c3110632 0x1c4da8792938b 0x17dc35449b587f2 0x272600d81d2938f) (w 0x1c3898715124d 0xb2417186a08e2b 0xb224e5c2930d02 0x1b3e14986810d9e))) (q (q (w 0x26f24e6c9290559 0x9fc14d49cf8722 0x274e14582ac93a3 0x16da4eac5710995) (w 0xa340fa49d78bee 0x276e30485b693b3 0x1a024eec6090b71 0x7d44efc2950d32)) (q (w 0x16e41c7817f001e 0xaea4f0c6090b6e 0x62415449e384fe 0x279e11a80ac93cb) (w 0x2672390c7230e41 0x7942dd820d0cc2 0x1a9a391c1830b72 0xa4434049839306)))) (q (q (q (w 0x26e64dc84a4933b 0x27a6388877d06f9 0x7d24f5c3f90f1e 0x122426549ed8522) (w 0x27c634486a693df 0x1a024f9c32b13c5 0x151425349f58d2e 0x275e4eb86a693ef)) (q (w 0x10024fcc3730b75 0x19c414f49fb8c12 0x27fe4f7886e93fb 0x168a500c2fd0d55) (w 0xbf41ae4a0388ba 0x281e34e81f4940b 0x28260b182fd06c5 0x282e2f8825303a9))) (q (q (w 0x11741eb4a0d80de 0x28460378a0f8be2 0x1342509c0fd102d 0x9fc15f4a1581fa) (w 0x28562b88a14942f 0x17ec3544a1990ca 0x287622e85a09437 0x75250fc24106c5)) (q (w 0x191c3544a218be2 0x289607981269447 0x1a513c2fd11ad 0x260a38bc7190e2e) (w 0xa74150866b02e2 0x129a38cc54305fa 0x5c42df4a298ce2 0x28a414f4a2b8bee))))) (q (q (q (q (w 0x28b61b984aa9453 0xdcc4694a2f8b76 0x28c62dc85bb0bee 0x2214519c16312fd) (w 0x28d6419886b10b6 0x27fe437857113fd 0x207a51bc0fd099d 0x10441c94a398ae2)) (q (w 0x28f624d869e9477 0x1f3a51fc02f031d 0x3cc0914a418ec2 0x291620686a69487) (w 0x1c44523c7bd0bfd 0xb22524c3f90f1e 0x272a525c1b513da 0xbc007839307fa))) (q (q (w 0xaa24e5c5b70b72 0xb8c3404a4d8516 0x6d40fa8a4b0522 0x2946147800e949f) (w 0x272a529c1ad03e9 0x272e34284db09a6 0x191c1b883230d8d 0x1a244eb4a558482)) (q (w 0x150c25549d78a86 0x7b24ebc9d706e6 0x174c4eb49b7936e 0xaac0c68a5093af) (w 0x6245264a578562 0x296e20d839294b3 0x1c8c2dc85bb0046 0x272c0dd4a5d8306)))) (q (q (q (w 0xff434086a103e6 0x3c1c9849d051e 0x14c2db85b9005e 0x297e37e88189397) (w 0x1f9422e81610b45 0x73a530c86b10ea 0x1bc50587f104a2 0x94c03481ce94c7)) (q (w 0x298e53188850fce 0x20cc532ca031079 0x2f4530816314c6 0x1b8c0fa8235045a) (w 0x1a044e5869d0dce 0x12741478411083a 0x6240078393013a 0x16e401781710306))) (q (q (w 0x27602981910b6e 0xa3c34086870d4d 0x14c0c6800f093a 0x117c2d149cb8bee) (w 0x2f40b187f714c3 0x1b8c32f887b1116 0x8d4116860f0dfa 0xa44e981bb03de)) (q (w 0x106c1c98023005a 0x27452e89cb0b76 0x22f204ec6a300a6 0x1c6443d86fd141e) (w 0x222c421885700de 0x211c5058852846b 0x5c44fc471980de 0x27e651484ab1397))))))) (q (q (q (q (q (q (w 0xa7238cc5430e32 0x280417e8a638cd6 0x299e418882d1403 0x1c644248a0110d5) (w 0x8d437386e314ce 0xa5434042358a86 0x7d424e87198d3a 0x28bc0c2817f001e)) (q (w 0x28be02985910e12 0x280451786e310f5 0x214a517c5430d46 0x215c0b186e31406) (w 0x150c5178849108e 0x28be1ca8191046a 0x28bc37389f910ad 0x275c04e8235035a))) (q (q (w 0x1fe42e98191072a 0x2762a183b10946 0x7b211ac45d07a5 0x19bc15d475b8eb6) (w 0x129c33486a693af 0x28be03783d493f3 0x7d23c9c79307f1 0x6045284a67861a)) (q (w 0x2732528c2b10556 0x1fda4e6c67905c2 0x19a43554a6988be 0x22ea536c4a514d7) (w 0x22f2537c6db0dc6 0x29be53788c30dde 0x26fa538c60d0b71 0x106c1c989bf8046)))) (q (q (q (w 0x7d2539c5b90b76 0x6140bf800f0e32 0x6b434284d314e6 0x29bc3718a0d1082) (w 0x64444488c31202 0x1c661d885d300a6 0x3c0fa849d13bd 0x12aa539c18502fe)) (q (w 0x29de1b98a758a8a 0x210c0d68a730b76 0x29bc36d888b141a 0x174c02981911202) (w 0x1c6625187190762 0x21d2537c02f0725 0x29e643588311422 0x3a53dc06f0251))) (q (q (w 0x28d452782930316 0x6d41a582c894fb 0x29f43408699146a 0x28d637786f30d7a) (w 0x29e453eca0d1025 0x1bbc3798191072a 0x1a1426d84d3146a 0x1fe41d8809d0e32)) (q (w 0xaaa51ac0530ba6 0x58c53d4a7f841e 0x21d4541c83d1503 0xec43fc8a35110a) (w 0x29ca51ac6ef0de6 0x28d40d685d300a6 0x1c443a08178946b 0x1a02539c0070e1e))))) (q (q (q (q (w 0x2062358c2a90d62 0x36c14b4a8582c6 0x1a0417281f481b7 0x1ad4357860b0a62) (w 0x14c4f085b90802 0x135c26985d3035a 0x10024f0c3b70d0a 0x1f9a543c49b13ba)) (q (w 0x2782544c45d08c6 0x182c35d49e1946a 0xe5450888129517 0x27864f087f9151b) (w 0xd8a547c60b0b71 0x278440d4a9185f6 0x9f44ca49e18762 0x174c5478a4e9527))) (q (q (w 0x174c543868509b6 0x2a4c3584a95876e 0x219419589e310a6 0x64437986ef10ea) (w 0x1c6451a89e1152a 0x1ac62e987f9013a 0x1ac238cc66b0d91 0xedc2e98a35150e)) (q (w 0x278652e81ba8d63 0x1c46388870f000d 0x1ac44144a3581f2 0x27a4387409d813a) (w 0x15142ce46b1800e 0x27a60ab859c8e1f 0x1342543c57113dd 0x150c4774a9381e6)))) (q (q (q (w 0x2a5e2b4859c952b 0x3c06a80cf0d9d 0xa2c52682ab0056 0x2a662a184a68d9f) (w 0x207a54dc6e71031 0x2a5604e8829152a 0x1aac2fb86691371 0x3e409349b98d5a)) (q (w 0x2a7e3798818953b 0x20aa550c7730665 0x12244ea8aa38db6 0xa441744aa5872a) (w 0x2a96552881e954f 0x2a52554c9b1102d 0x133a04ec09d154a 0x3f440f4a958912))) (q (q (w 0x2aae50a881e954b 0x8a431083271481 0x206a556c6c50d92 0x1940944aaf875a) (w 0x2ace276881e9563 0x100255ac09d1039 0x12f420c8ab78ab6 0x158c55b4ab9897e)) (q (w 0x3c01684bb156f 0x12542708ab9019e 0x28e402983b709da 0x283443f4a398ad2) (w 0x2836437889f106e 0x6c40c88a7d155d 0x267253ec0530782 0x29e2557c1f50d5e)))))) (q (q (q (q (q (w 0x29e628186ef0de6 0x140c53c8a7d1049 0x2ad4377839509da 0x29e634281b10ff2) (w 0x64451c89af102d 0x29e455a86f31032 0x270c5284a399546 0xa2c4e24a79835a)) (q (w 0x15c42d049c58376 0x1304011800e94fb 0xab40f2867f051e 0x2504528817d0416) (w 0x2aee24c800e9573 0x250415686810302 0xffc2b38ab913b2 0x13b428183c107f6))) (q (q (w 0x6b45288685139a 0x273602989410ba6 0x1264528c18d001d 0x19c415f4ab98d02) (w 0xe442dd4abd899e 0xa3c560c00f157f 0x2ae2561c941055a 0x14c2e98ac30546)) (q (w 0x2b1633884ce9587 0x2834563c0fd1579 0x2b0c35086e70dc6 0x27343fc8191072a) (w 0xffc0f985911472 0x205c02989a30782 0x13b43424a0d836a 0x3a506ca0d1587)))) (q (q (q (w 0x250452b4ac9805e 0x2ae2506c053141a 0xaac10781f505c2 0x28340dd828b13a6) (w 0x14c2c88941139a 0x27440e8a390ba6 0x27365618ab4813b 0x205c1ca87f91556)) (q (w 0x2aae33586aa941b 0x289c40b4ab9853a 0x2b3651c8acb9052 0x21e4567c3090539) (w 0x205c13f8a39159a 0x2b4613f8ace959b 0x205c566834f1202 0x15c42cd4a0d941a))) (q (q (w 0x2094546881a959b 0x2b4e22e881a951b 0x1bf434285031519 0x28340d88ab50ff2) (w 0x28e44144a8d9032 0x2b5e1c383f095ab 0x204a56cc3870975 0x2b4c4124adb80de)) (q (w 0x1a0425789bc95a7 0x1c2436c82c30d0a 0x1992161c34f0b22 0xbf41b18241138e) (w 0x1c24415868902c6 0x10e42c88a39069e 0x12be56a85d50ff2 0x1b8c161868712ed))))) (q (q (q (q (w 0x28e42ea85d3095e 0x283421f83fb156a 0x210a161cad505fa 0x1a02257c8370ae2) (w 0x16724bbc4990526 0xb0c40a49c78ae2 0x2a3440a42c3813a 0x20c204ec09d0586)) (q (w 0xf02161c8590362 0x268c029809d139a 0x141c342409d956a 0x215a506c09d139b) (w 0x213436d848913aa 0x28341ca884b10aa 0x212e04e868509f6 0x20ac4d88a8710b9))) (q (q (w 0x3040a8898090ab 0x282c02b806d0fd6 0x254441b889f10be 0x1bbc27d868310aa) (w 0x27fc48048558db6 0x8b40da885510da 0x6443798a79138a 0xf042218439072a)) (q (w 0x23c4342850f09f6 0x240242ac09d00a6 0x295a480c897150e 0x6ec0f781f3063e) (w 0x240452e834f11e2 0x2742e98053072a 0x1a0408484a09203 0x7d416f82e1119a)))) (q (q (q (w 0x6d44e982ab041e 0x215445189010516 0xf041ff884b11e2 0x14c34284fb0a1e) (w 0x212e506809d0ba6 0x1a1242ac54511dd 0x254604e890189f6 0x16e454784a1155d)) (q (w 0x26061c9802f0016 0xa4400584a10d01 0x1abc30581f5031e 0x20a44c085b70b76) (w 0xffc1fd81b50532 0x174c4a880530782 0x1a12425c84b0362 0x212c04e89818a1e))) (q (q (w 0x16da425c09d139a 0x64455449b1947e 0x2a7c4a8884b103e 0x854307484b9546) (w 0x212e4258828938b 0x27fe34284fb103d 0x27fa505ca410c41 0x283604e8395150e)) (q (w 0x27451cc9cd1039 0x1382506ca0d1483 0xb943404a5d892a 0xc1c35442e785ce) (w 0x28344154a798bf6 0xfe448187a6941b 0x26e22bec57d1207 0x26e62a1886f05fa)))))))) (q (q (q (q (q (q (q (w 0x1a740dd83470db1 0x5943ef4a8d83e6 0x1b9c42a89b89553 0x26e642585d3141a) (w 0x1f7a557c25106c5 0x283255ac5a308c6 0x26e45204a0d9536 0x290622e88249373)) (q (w 0x26e256ac45d0b35 0x26e640a809d1202 0x27bc56ec5711055 0x299e1898a6695bf) (w 0x2a34570c20f063d 0x14c0d889d30d9e 0x1b3e37385d50ba6 0xc7a546c18d0559))) (q (q (w 0xd3c571c1ef03e6 0x1c2436789e095cb 0x23c42c885d30c82 0x1a8c572834f087e) (w 0x1a1428783c11096 0x27344dc805312a2 0x266a367ca0d013a 0x5743678893138e)) (q (w 0x2234506884b0a96 0x1b3e04e89cd12a2 0x19944cdc5f70d59 0x1a8c33c86d90e12) (w 0xab2572c2eb069e 0x207a573c8f114a2 0xe4c4de86e315be 0x8cc5728ae70016)))) (q (q (q (w 0x27342e98395045a 0x283452b86cf0a86 0xf041fd843f0872 0x23c44a886850a1e) (w 0x164435189b9013a 0x1b3e42580530baa 0x292c506c0d90941 0x7d417082df0d02)) (q (w 0x174c14589d3041e 0xffc52b86cf13c2 0x23c4342850f0782 0x14c4a889cd1372) (w 0x212c351809d0ba6 0xc740f88320813b 0xc8630d86c4863b 0xa822e9ca6f0b71))) (q (q (w 0x63a367c5bb02e2 0x106c2dc484b8c1a 0x26f451f85b892a3 0x143434249b98c1e) (w 0x28fe1b984c293c3 0x208256fc5f70ca1 0x2b9641586e5013a 0xd8a573c495097d)) (q (w 0x15444774ae982aa 0x28860378a2095d7 0x2bb61db83ad0a25 0x172a577c06f03a9) (w 0x2bce2678af18cda 0x1b1257ac551094d 0x7c41a54af78c26 0x16c42ed4af983de))))) (q (q (q (q (w 0xcf41a081f495f7 0x2c0048118867b 0x2bfe31981f495fb 0x137a580c58109bd) (w 0x138a581c49b0afe 0x3a582c113093a 0x16942714b078226 0x1a43f345a589ce)) (q (w 0x14c1654b0980de 0x110431e4b0b80a2 0x187430f8936961b 0x2c4633685ce961f) (w 0x6f2589c5b10bb1 0x66c2e84b158466 0x2c66022813c962f 0xb2c1648b0b1629))) (q (q (w 0xab258ac11109c6 0x2c6e072813f0042 0x1aaa58ec6670b95 0x1a243624b1f8aa2) (w 0x2c8e1ca85de9643 0x3cc1654b258c22 0x4f400f8138964f 0xaac16f8ae09653)) (q (w 0x11841ec4ae1855a 0x6d41634b2b80da 0x2cbe58884ce965b 0xb1a598c5511315) (w 0x13a452e4b338686 0x7c01082b0966b 0x17cc2f48882966f 0x2cee2fb85bc9673)))) (q (q (q (w 0x2cf644884891139 0x176a4a7c22f129d 0x3a425f4b3f808e 0x2d0e3098b209683) (w 0xab25a2c67d0551 0x12545a04b478cfa 0x2d2e21080a49693 0x1392390c721000d)) (q (w 0x1b41ec4b4d8b06 0x22f412a87f6969f 0x2d4e1cd84ce96a3 0xd2a5aac39b0ba1) (w 0xd244ab434b85be 0x255e11b82c68693 0xa2c46682330595 0x2d661ca84ca96af))) (q (q (w 0xd2e4668b570695 0xab25adc3b507dd 0x160c2704a7f94fe 0x64419182cc96bb) (w 0x2d86309865096bf 0x1fc25b1c6110db1 0x23325b2c25304a2 0x1a1c35d4b678692)) (q (w 0x2dae104827896d3 0xd2e145834b0555 0x2332598c2eb1661 0x11ec1f74b6d8686) (w 0x11402580ba96df 0x221412a87e696e3 0x3400480ee96e7 0x2dde02782c696eb)))))) (q (q (q (q (q (w 0x12f25bcc4610fb9 0xc3c0fa4b7b8abe 0x16c42eb430f862e 0x2df601184be862f) (w 0x2dba5bfc6890d8d 0xc0c45a4b6f876a 0x17cc2f788849703 0x2e1633a85bc9707)) (q (w 0x2e1e145828f0235 0x23ca025c04b13cd 0xb9406d48f389e2 0xb962778b4881b7) (w 0x24c2217c577085d 0x1c74003493184fe 0x1c4e38980068e3b 0x7b2003c71b000d))) (q (q (w 0x1d640f6471b8eae 0x7b63ae81ec8eaf 0xa223acc76d0511 0x1e3c1fc42898ede) (w 0x1db63c883f88ebb 0xfe23b7c79507f1 0x1e641fc478f8f2e 0x1e463d0849287f3)) (q (w 0x16ba249c7a30925 0x1ee42d747958f6a 0x1e663d985ae8f2f 0x16ba3d0c7b70b5d) (w 0x1f6434945af8f62 0x1ec63ed86928f47 0x1dc2349c7d30d25 0x1f5439847718faa)))) (q (q (q (w 0x1d2e3ea874a8e63 0x1f123c2c7d50f09 0x1f5438d47b38faa 0x1d763ea875c8e37) (w 0x1a4a2d7c7d50b5d 0x1f5c3a146938faa 0x1c4e3eb87128e87 0x1db23abc7d70ead)) (q (w 0x1f5c3cc476d8fae 0x1d163e887448f33 0x1dfa3a7c7d10e9d 0x1f443c4477f8fa2) (w 0x1d663e887588f13 0x1e523c8c7d10f21 0x1f2c00347958fa2 0x7b63e581ec800f))) (q (q (w 0x1ca23b7c7cb0edd 0x1eb43c047298f5a 0x1e2e3d6878a8f03 0x1eaa3cfc7ad0f3d) (w 0x1eb438e47ab8f5a 0x1e3e3d6878e8e3b 0x1d223bcc77b0ef1 0x1dec3aa47498ef6)) (q (w 0x1cae3bd872a8eab 0xb323b5c77b0ed5 0x17c4595477b9496 0x1ed6337829e8f5b) (w 0x2dba3dbcb3b0d59 0xa044db47b980fe 0xa740bb87c58506 0x11ec56b47cb8542))))) (q (q (q (q (w 0x11ec1c583f08fa3 0xa34303831e8fa7 0x2d1c15882ad0b72 0x8bc13d47d58306) (w 0x29fc18f82aa84f7 0xab234ec6790d3a 0xb223ebc183051e 0x39c00747d98692)) (q (w 0x12441ce87168fb7 0xd824f3c4cd09a2 0x4340074a4b84ae 0xa2c0c082ac95af) (w 0x2aee55d88fe9657 0x280a59dc3730981 0x8e405d4b4982c6 0xac15440bb845e))) (q (q (w 0x123424589b496df 0x2e2e22e83d89713 0xa725c6c56909cd 0x6744db496592ca) (w 0x98c0fa4b8f832e 0x3d438b4b9184da 0x2e5619183709727 0xfe25cbc56d12bd)) (q (w 0x195a5ccc45108b2 0x752497c5a3125e 0xd8a5cdc1270572 0x1c39b4b9d84a6) (w 0x1f043004b9f820e 0x10342554ba18f1e 0x2e9624584a69747 0x3d45d3c2870579)))) (q (q (q (w 0x2eae29a84a49753 0x14d45d6c56d0b39 0x2ec60d381d0975f 0xcd619a81eb0671) (w 0xce640b83431055 0xaf25d9c5870801 0x8c45b54bb58ce2 0x2eb629c8bac976f)) (q (w 0xfa25dcc19b0b9d 0xeac46c4bbb875e 0xe062b18380977b 0xafa5dfc66b0575) (w 0x11642d14bc18332 0x2e4e07c8b929787 0x168a5e2c06f024d 0x7b43ba4bc78a86))) (q (q (w 0x1aaa19bc2d3066e 0x2f2e17b8bc98d1a 0x1b1a583c115160d 0x1b2a5e6c21d043e) (w 0x2f325e7c21d043e 0x2efe10e821b177e 0x9745e8c71b0ec5 0x2f563ae879a97a7)) (q (w 0xec426f4bd788ce 0x2f6e14582aa97b3 0x2f7624a84eb09c1 0x173a5efc2371385) (w 0x87415d4be18cde 0x2f960fd86ac97c7 0x173a5f3c2f11791 0x18c0944be9807a))))))) (q (q (q (q (q (q (w 0x10ac21885ca97d7 0x2fbe18a8bda97db 0x1d9a5f4c03b17d1 0xc8c15d47678e2e) (w 0x2fce226879297e3 0x21925fac3151499 0x2fde43388590dee 0x1b225fcc3330d8d)) (q (w 0x2ff61938bfb8d22 0x2ffe36e86e110e9 0x21ec600c6f71179 0x1bac4614c0397fe) (w 0x300e60188bb10f2 0x189c602c3b10bad 0x3026175835c980f 0x1b12605c06f07ad))) (q (q (w 0x30362b985a10852 0x2a72607c32706b9 0x32c2534c1180b2 0x2f960fe8be49827) (w 0x305624a84eb122d 0x233a60bc1c7057d 0xc8c3644c198ad2 0x307602984e69837)) (q (w 0x307e1ca856909c9 0x1a443634c2181e6 0x12fc20c85669847 0x101420488d2984b) (w 0x30a61028a48984f 0x303a615c68b0d55 0x9243af4c0f85e2 0xcb41b04c2d8486)))) (q (q (q (w 0x18ac0da85d8985f 0x30ce3ba833a9863 0x25e261ac6750db1 0x4542714c3781c6) (w 0x12542734c398766 0x30f65fe89369877 0xaf261fc6990d75 0x66c0e949ad935a)) (q (w 0x13ac24a8bd89883 0x310e1ca84e497b3 0xec41f74c4581e6 0x312618186aa988f) (w 0x312e2b9856d0f1d 0x31362b9856d0f25 0x12f25d5c48b1755 0x1b2a627c49509da))) (q (q (w 0x110436c4c518c22 0x31562a1859c98a7 0x167222dc45b0b45 0x9940fa4c578a96) (w 0x19e4156426584de 0x3cc1ca84e684df 0x139c33d85da98b3 0x31762a1886698b7)) (q (w 0x23d262fc3ab0801 0xc041b14c61892a 0x31961d884e498c7 0x6ea4d6c32b1359) (w 0x319e2ed85d7046e 0x31a603d847d07dd 0x31ae1f7802307cd 0xaaa636c0e3097d))))) (q (q (q (q (w 0x66c0e84b6f96de 0xe1423b83e898df 0x184c4114087810e 0xecc08a84e4870b) (w 0x31ce24e800e98e3 0x18f263ac4230801 0x2fb42d04c77887a 0x31e601f83a497db)) (q (w 0x17fc1be87810f81 0x31f602b81de98f7 0x31fe194819f0575 0x2e4c640c1a1057d) (w 0x320e3af875b0e3a 0x321621484250b95 0x2140074bed97da 0x9341b1408580f2))) (q (q (w 0x321e0d482c6849b 0x1732644c58709bd 0x1a1c33386d90c22 0x2b942ec4c8b8d56) (w 0x323635e8ae58bae 0xf0a647c2fd0d51 0x155c2004c918882 0x1c6c5234c938aba)) (q (w 0x325622f85a0948f 0x4040d24c9782c2 0x30400e80a49933 0x574387401d817e) (w 0x3276195835c9937 0x64464fc0f30599 0x328e21f83c49943 0x2c12652c07f001d)))) (q (q (q (w 0x39409f4ca78762 0x15a42654ca98116 0x32b62af84c29957 0xf0a657cb5f0d8d) (w 0x13842718581008e 0x32ce2fb85be9963 0x4ea59fc045167d 0x138265ac2cb008a)) (q (w 0x17540de4cb78222 0x4fa65cc053046e 0x25842714cbb8106 0x10fc1e14cbd8222) (w 0x138c660c4e1197f 0x172a662c49d1987 0x1b2a663c6150732 0x43c09e4cc98c26))) (q (q (w 0x179c41d4ccb80ee 0x10c09f4ccd9066 0xdb41584ccf8272 0x3346011802f027e) (w 0x24da669c42d074d 0x1b24216861b0d22 0x231266ac4cb0d96 0xb340c88b119622)) (q (w 0x335e46e832301e6 0x336630381890b71 0x176266dc5ed1079 0x16e266ec5d7013a) (w 0x16c42db4cdf8b62 0x255e11d895699c3 0x138a671c0eb1519 0xe1c2614ce5892a)))))) (q (q (q (q (q (w 0x2bea674c50319cf 0x2ddc4664ceb8372 0x13c0de4b778516 0x33c027800e99db) (w 0x3372677c2c9058e 0x18643624cf18b62 0x3dc07d872099e7 0x1e4c1fc89e719eb)) (q (w 0x10be217843699ef 0x1e4a21bc619072e 0xdcc25d4cf98e8a 0x33f624a84ba99f7) (w 0x279267fc4f70d09 0x13f456c49e58626 0x340627e8ce695b3 0x3392681c22d0379))) (q (q (w 0x15ac2ce4d05822a 0x2f941b14d078a6e 0x14842534d098602 0x16c43404d0b8a36) (w 0x12ec01684bc9a1b 0x34460ab85a29a1f 0xac4155828f1591 0x34560ab81229a27)) (q (w 0x130268bc1630245 0x288c3634d199a26 0x346e2b88c9a9447 0x175a47fc50111fd) (w 0x347e3188d1d875a 0x63a690c1830561 0x25409d4d238426 0x349e1d883ec9a4b)))) (q (q (q (w 0x267a694c74502f1 0xe1c2df4d2b8b62 0x34be30486ba9a5b 0x34c6270843f09c5) (w 0x34ce25e8419097d 0x2362612cc250979 0x9441b048d9876e 0x34de34489249a6b)) (q (w 0x130a69cc27f0ce5 0x1442704d3b8aba 0xee42724d3d89be 0x350630185b89a7f) (w 0x16da6a1c04f09c5 0x15c469b4d45870e 0x352613f88f69a8f 0x352e24a84eb0701))) (q (q (w 0x34f26a6c3b31299 0x5541ae4d4f8cee 0x11cc1c183e89aa3 0x35563098b7e9aa7) (w 0x372673c0e919cd 0x42c06f828f093a 0x23cc491840081bb 0x34fe0878d3e9247)) (q (w 0x22c3e94d578b02 0xecc6a989228fa7 0x25e2491c07f021e 0x16c42dd4d538932) (w 0x356e195835a9ab3 0xf9a6aecd3d001d 0x22c1f44d5f870e 0x286e1808a1a9ac3))))) (q (q (q (q (w 0x9fc6b1c32b0579 0x95c23086549acb 0x35a624d8d3c9acf 0x245a6b5c2530ca9) (w 0xb41584d6d893a 0x16e44ee83930d6e 0x35be0c18ac30b76 0x357a6b8c38719c1)) (q (w 0xd726afc3ab08da 0x39c4c44d7382ba 0x35d61e184de9313 0x339a6bbc1b303c1) (w 0x13bc4a24ce78a0a 0xe1c67e494581d2 0x35e624d84e099fb 0x19ec2db4d7b8ad2))) (q (q (w 0x16ec69185b69afb 0x11ec1f84d7f8cf6 0x360e0d881e09b03 0x4f26c2c0e11aa5) (w 0x36260868d8780fe 0xd6a65ac10d1969 0x6442e74d8b8646 0x363e1a182cc9b1b)) (q (w 0x12ea6c8c09507e1 0x6c41654d938abe 0x365e07482ac9b2b 0x3666011802d0275) (w 0x366e02280471979 0x16aa6cec3fd0b19 0x37c1564d9f8ad2 0x25409e4da18306)))) (q (q (q (w 0x69a6d2c50b1b47 0x8440c74da78e9e 0x36ae0c189d29b53 0x301a25bc4b70b75) (w 0x23ac15f4c078b62 0x13841de8c729b5b 0x8c431e4c7389ca 0x60c14682a89b5f)) (q (w 0x24b612f892c9b63 0xfc422080470789 0x189c2ee4db387ce 0xcbc19889369b6b) (w 0x173c11281a29b6f 0x16c44894db98b96 0x1a9c20583d29b77 0x331a6dec5f908ae))) (q (q (w 0x58c3fc4cc78bc6 0x37062a18a6c9b7f 0x10026e1c2fd0c01 0x22c26e2c46b08e6) (w 0xaf26e3c5e70bda 0xa726e4c0fd11d6 0x126c64447c58f8a 0x372e34489729913)) (q (w 0x4fa6e6c3070d55 0x1c526e7c0950a0a 0xa8413f82830036 0xec457d4dd1853a) (w 0x2e0c2f488b11ba7 0x44427a84e49bab 0x4045e081789baf 0x1d7c3ad871d0e8a))))))))) (q (q (q (q (q (q (q (q (w 0xa6c10186ac9bb3 0xfc2674ddb860e 0xe9a6eec101057e 0x15c44b44ddf884a) (w 0x1db449349698656 0x37861a08c86924f 0x24f26f1c3730b7d 0x13ac630493d822a)) (q (w 0x37960c18bf498c3 0x1f22589c1b51625 0x24642664de78f12 0x37a603481289233) (w 0xab26f5cd9b0279 0x6245474ded8cfe 0x125427589789bdf 0x37ce0748d209be3))) (q (q (w 0x17dc6fac2eb0d75 0x168c32b83630a66 0x37de12b846302ca 0xf4a602c5b11809) (w 0x15a457b4df9881a 0x1a242b88af69bf7 0x1a242b886c49bfb 0x38062a585a29bff)) (q (w 0x36c261bc499186d 0x54c0944e03861a 0x381e22083c09c0b 0x1f409a4e098bb2) (w 0x38361c384c09c17 0x3232707c0fd1b59 0xa441634e118c4e 0x4d404a85109c27)))) (q (q (q (w 0x15045e14e158272 0x38661ca89d49c2f 0x275270dc68f0ce5 0x387660684250cd2) (w 0x246270fc44b0b41 0x3cc33e84d1164a 0x38862b882cd058e 0x35b2711c089027d)) (q (w 0x13a45bd4d6d8216 0xda41664e25892a 0x13ac67e4e27827a 0x36162828d8499fb) (w 0x1f426b6c4f91ad9 0x142c3dc47d189fa 0x1f4e28587d28f73 0x1a726afc4eb1abd))) (q (q (w 0x34662469d8d2a 0x248e27c8922998b 0x33426eac5ef1ba9 0x7fc6e14cd1805a) (w 0x38a61278c629b87 0x120a21bc577086d 0x163a241c48507f6 0x3682242c58b07fe)) (q (w 0x1534613458b851e 0x10de22784368b1f 0xfe2613c17d17e9 0x33326d0c5350a82) (w 0x26cc4004ccd9672 0x1e5c33949b39612 0x3fc15a87211613 0x1334467839d0736))))) (q (q (q (q (w 0x129424483790996 0x1640e942b58912 0x3f44684e2b833a 0x38be3cf87c09c5b) (w 0x492718c0e30fad 0x38d607e8e3380de 0x133a537c41914dd 0xe6c71bc49101ee)) (q (w 0x1d9e3b3825a9c73 0x38ee16982d50575 0x87c10e89d70b99 0x38f61cd85ca93af) (w 0x132c1e984871675 0x38fe07e81249677 0x129a720c6950d01 0xdc0d14e438cda))) (q (q (w 0x391e07b84cc9c8b 0x392603e81af03c1 0x392e006800901e1 0x15ea726c3a11369) (w 0x12f2727c76d0f4e 0xf764a084c107ba 0xafa728c49b09cd 0x1292729c0ff050e)) (q (w 0x189272ac54d148a 0x7e40bd4e57844a 0x32ee0728cba9cb3 0x396e08580df0271) (w 0x3976280816d027d 0x2afa72fc23703b5 0x3a40c08e61968e 0x399656e881e9cc7)))) (q (q (q (w 0x76a366c6cd0d01 0x162c0074e678306 0x39a2735c07d1cd3 0x398c7358e670356) (w 0x37cc186892d14ce 0x398e0ad87de9be7 0x2212733caff0bbd 0x2e22734c46308be)) (q (w 0x17e425384ab06f2 0x89432a4e6b8d4a 0x19a46794e6d8436 0x39c62748d929cdf) (w 0x193c32a81fd1741 0x124e29084929ce7 0x412126c15f0499 0x148615e82bb0076))) (q (q (w 0x39d6027805309c9 0x39de021804709c9 0x1b12581c3b11605 0x1b1a73cc68f0aea) (w 0x1e341d34e7b91d2 0x15d42bb89369cfb 0x3a06140829c9cff 0x11c623c84710801)) (q (w 0x1672741c67b0981 0x2282742c5a1080e 0x2012450c80d09de 0x228645084ed0a0e) (w 0x3a1e03e81af03c5 0x3a2644684fb1005 0x3a2e38e87530349 0x2272746c5250b19)))))) (q (q (q (q (q (w 0x3a22747c87f1a56 0xb2a450c6831142 0x6c42ec4e8991c2 0x8243324e918b62) (w 0x1c4439242098426 0x1d6c3a781a28e4b 0x3a562bb86ca9d27 0x30b274bc45d0ca9)) (q (w 0x3a661ae8363064a 0x3a6e226839707a5 0x173274ec15d18ad 0x66c74fc2bf0cde) (w 0x67c19889e29d43 0x127408984e09d47 0x3a9e046800e9d4b 0x2de64058b791001))) (q (q (w 0x3aa633f81110591 0x16fa755c11114b9 0x109c3274ead8316 0x132a757c6190d8a) (w 0x30ca758c577072e 0xef42ed4c3383da 0x15bc2b587929d67 0x3ade10f86209d6b)) (q (w 0xb2475cc1a913d9 0x3ae43ec4ebb859a 0x154455c4eb9859a 0x3afe0728a8c9d7b) (w 0x28a760c3490db1 0xdd44da4ec3842e 0x39c28284c29d8b 0x6445914ec78712)))) (q (q (q (w 0x9fc07e82bc9d93 0x3b3673288ce9d97 0x2d02767c0470781 0x14c2eb4ed18cfe) (w 0x1e241d34ed38bb2 0x1e543c94ed58f26 0x3b6608882ca9daf 0xad634485710569)) (q (w 0x3b6e09e80cf027d 0x168a76ec19b13c5 0x3b860ad8edf8a8a 0x1192771c15b0b45) (w 0x310c2e84ee597aa 0x3b9e2fd89369887 0xb22774c19b03a9 0xb02676c2c719da))) (q (q (w 0x39c72e4eeb8d86 0x3bbe073813e9ddb 0xa82778c39b07a5 0x1772779c9eb0036) (w 0x5c46f14ef5872a 0x39f63908e7c9bc7 0x2a4e16783951525 0x3bde15f8671146d)) (q (w 0x19ca4d8c9b10b71 0x1e543394ef98922 0x3bf607f84cc9df7 0x4ea58cc04f1631) (w 0x4f277fc10b01c2 0x3440074f018222 0x3f44d640d1805a 0x109c4da49ad8ae2))))) (q (q (q (q (w 0x3c1638c82ba9e07 0x3c1e07e8bb5146d 0x343a738c4951ce1 0x1382784c55f092a) (w 0x7fc3ab4f0b92c2 0x13241604f0d8e9a 0x3c461a288c49e1f 0x3c4e1408283171d)) (q (w 0xd8278ac5431401 0x2f844ca4f1782c6 0x1c4c4954f198336 0x3c6e0bb81d69257) (w 0x3c7619180f3059d 0x1ca588c39b1621 0x40459747258e4a 0x14ec3534b2f8746))) (q (q (w 0x2f8415d4f1f8d16 0x4441664be18336 0x3c8e2b48f049e43 0x327a792c06f03ad) (w 0x3c3c7824c9f8646 0x3c3e0cd832b1e32 0xf0a6a1c0531a85 0x185c49b4f2780a6)) (q (w 0x3cae34486a89e53 0x3552796c5711439 0x1c743a94f2f8656 0x3cce29b8b0e9e63) (w 0x4f279ac45d1599 0x5c42de4f3780ee 0x3cee5c9875a9e73 0x48a79ec02b031d)))) (q (q (q (w 0xa0414d4f3f81ea 0x3d0e14282ba9e83 0x3d162b9861d0d89 0x3d1e390878306fd) (w 0x2e7a7a4c5751369 0x2f542344f4b8506 0xf6420585a297ab 0xc9c6114f4d88aa)) (q (w 0x109473784ca9e9f 0x304e6098b9e9ea3 0x11927a9c4f10b55 0x1bc1ec4f5580d2) (w 0x3d6611081d49eaf 0x3d6e3ad81990e2d 0xc8c7aec25306b5 0x1a2c28d86a69ebf))) (q (q (w 0x168429b8b989ec3 0xbd43544f638b3a 0x186c3ad4f658d1a 0x3da60fd89369ecf) (w 0x193a7b5c0510781 0x3dbe32a8f6d83fa 0x28127b8c37312b9 0x152c4f44a0582c6)) (q (w 0x3ec00b87209ee7 0x1d7a7bac12901ee 0x15042d14f77848e 0xe401b8ef69ef3) (w 0x1d5c3a64f7b81fa 0x3dfe191835c9efb 0x193a7c0c24d00e9 0x3e0e2fc86a7080e))))))) (q (q (q (q (q (q (w 0x1d7a7becf7d0349 0x23927c2c32d064e 0x122472a4f87963a 0x3e2e01184c29f13) (w 0x16fa7c6c42d07f1 0x64416043df87be 0x3e460fc829a9f1f 0x17327c9c2511521)) (q (w 0x184c57b8f958cce 0x2c460cd8b109f2f 0x1c5a22dc54708b5 0x34a43ad4f998202) (w 0x2cbe0d08b2e9a53 0x3e6e11082290b99 0xa6a7cec0e70275 0x7161ad89e3038a))) (q (q (w 0x12aa692c4f91a49 0x112c1f44f9f86f2 0x3e8e10286569f43 0x34d27d2c4f91b45) (w 0x19c44fb4d3582ca 0x5e41134fa791ee 0x16407d81249f53 0xe401f81d49f57)) (q (w 0x14f43b64fad874e 0x10c421386549f5f 0xd8c17f8f849f63 0x3ed600d81d69f67) (w 0x19ca7dbc1010e41 0x10b45904fb98a3e 0x3ef62bb84cb1f77 0xfb41f5847b0a29)))) (q (q (q (w 0x3efe0aa81288a2b 0x308a7e0cddf0995 0x3f0e7c285771d6e 0xce437088cd10d1) (w 0xb641444fc59032 0x75c10d81a69f8f 0x1a40eb4fc983a6 0x3f3602c81249f97)) (q (w 0x15dc26780f31f89 0xfc0e94fc58856 0x5ec0f482889f9f 0x147c7e486731fa3) (w 0xe5c67b874d0e8e 0x1c4c38e879700de 0x3dc07e8cf50d62 0x3f4e20584cb01f6))) (q (q (w 0x2faa7eac6df1041 0xe6c3588fd782aa 0x3f647eb8fd29fb3 0x3dc24484cb0532) (w 0x1aa27e9c40b01f6 0x3f4c40c4fd78d1a 0x234424484a70952 0x7540f381a69fa7)) (q (w 0x3f667e48e5902f6 0x79c0ff833b06b1 0xcee72c817b03d2 0x15141acc6f91041) (w 0x20a27edc489094e 0x3f6e7ed8fdd95d6 0x109c1fc4fd39fa6 0x3dc67a86b11816))))) (q (q (q (q (w 0x55440c4fdf8992 0x3eac2058fdf17d6 0x122425384a91a16 0xd644144fe19fa6) (w 0x16547f08af51fc7 0x3f4c6858fdf17d6 0x129c254840b1f56 0x18c4f54fe18912)) (q (w 0x133c092842b00de 0x12a4685840b1fc2 0x3f4e7e98489094e 0x3f8634885c90d8d) (w 0x19ca7f2c32b0d8d 0x1d1c7ec47b18f62 0x3f9e389871d0e9a 0x39660e98e5903a9))) (q (q (w 0x3fa600b83cb0d61 0x10ac00b83cb13d5 0x204a7f5c4cf024a 0x342c7f54fd39fa6) (w 0x129c254840b11a2 0x17241604fed8912 0x3ecc1b04fef9cf6 0xa827d9cbfd185a)) (q (w 0x14f467b4ff185f6 0x1ac424484cb072e 0x102c46880fb01ee 0x3fce24484a70952) (w 0xcca7fac14b0541 0x3fd440a4ff78452 0x3fee2e48fc89ff3 0x3ff6590842d126d)))) (q (q (q (w 0x3fe27ffc3a1126d 0x2fac25384a90036 0x3fce7e984891fe6 0x342c7d58fdf1fd5) (w 0x122425384a90816 0x1c741444fdf9fe6 0x3f4e7e988149ff3 0x10c43a685cb1f91)) (q (w 0x75c10d89370eae 0x19bc14081fb03a6 0x75c7e9829f0542 0x494205801b0992) (w 0x129c2548d0b1c7e 0x3fcc7ef800100c6 0x1d547fd4fd38912 0x3f7e0e983f91ce6))) (q (q (w 0x33d4358839707f1 0x3e327f9c0fb01ee 0x3e1436486cb0a3e 0x8a47fe4f8d8e3a) (w 0x204a7fdcb21119e 0x11ec1f34fd39fa6 0x400637a88bc9ffb 0x3a801c50b1ff9)) (q (w 0x22f2802c1b901be 0x2dbc80250079ffa 0x40161458bdb0596 0x39e41d385c50ce5) (w 0x1ca804c3f70a3e 0xe847d98fd902b2 0x1d24395900913d6 0x1e0c3c0874b0f0a)))))) (q (q (q (q (q (w 0x1ac41be80c90efa 0x3ece265803d0816 0x1e4c3a0874f1fb1 0x3fc7ec500b8eba) (w 0xfe43a487550e42 0x40361cb83cb0736 0x403e33982b71cb1 0x1e5c3a087551fb1)) (q (w 0xe6c33985af8b5e 0x1c547d980c90796 0x4046265803d124a 0x102c35880ff1f65) (w 0x147c80684cb007a 0x132c01e840b2022 0x3ece24488d11032 0x644806c28b0595))) (q (q (w 0x314662885dca023 0x216415c819b10e6 0xe5407988472022 0x40460c884890996) (w 0x1d640d390091ffd 0x1d663ab874d0eb6 0xcac7878cd30d95 0x924616878b0eb2)) (q (w 0x74c10d901117fa 0xde400b801b03ae 0xf42058fb30006 0x1d6646884890996) (w 0x102c1d0853d13d5 0xcec0f58bb099a7 0x19cc12881590d26 0x3f643d083f700e6)))) (q (q (q (w 0x3242448cd3074e 0xf435880ff0f02 0x1df43c2874b0ee2 0xdf43c1872b0e92) (w 0x147c80540738816 0x3f9c06485af0ce6 0x1d1c28f900e8677 0x1c741fc85af8f2e)) (q (w 0xe6c19d80ff0e42 0x206403983970796 0x1ce01e840b0912 0x3f243a9871f0205) (w 0xf429e89270742 0x19cc3c587a08677 0x1cae1fb851f074e 0x1dc6445891f200d))) (q (q (w 0x1b7c44490031175 0x22a23b8c2530ee2 0x1dc445788a71b6a 0x2064129833b0336) (w 0x6c0eb81d30322 0x1cc0018379002e 0xe54205837311a2 0x1ce3ac84890996)) (q (w 0x1ac219dc2f11fad 0x3fa41cd819b1392 0xde41cb89b48eb3 0x12a457580728ee3) (w 0x3f4c3fc8489094e 0x1d242e38e5880e7 0x32428f87830ce6 0x102c35889eb06fa))))) (q (q (q (q (w 0x1c0445d491f807a 0x1bdc45449278df2 0x1192493c927115a 0x27260eb8fdf04aa) (w 0x39e43ae879b124e 0x247c00d81d30b92 0xe6c468803d0816 0x1e6e24484cb0742)) (q (w 0x147c33985c51cf1 0x5c7f489eb0192 0x102c1cd83a10f36 0x234424484cb007a) (w 0x218480288a68a3f 0x205441486f9062a 0x147e46880f30a3e 0x1cac76a842d1d29))) (q (q (w 0x6c0e982b9056e 0x3fc3ac8fe90d62 0x16ba395c40b007a 0xde43b887210e3a) (w 0x3fc3ac8fe90912 0x33522d7c40b007a 0x16bc39547598496 0x234424484cb0a3e)) (q (w 0x16be37c88288a3f 0x16bc45686e1115d 0x1fe40398aeb0a3e 0x122425384a91fa6) (w 0x147e3908f8c80e7 0x1cae1d08197126d 0x19ca3cdcda70eb5 0xc08142d785ae)))) (q (q (q (w 0x102c6d089eb0e76 0x5c7da491f8a6a 0x2ec62168ed4924f 0x1ca669c3430591) (w 0x1ce24484a70a8a 0x33567cb8b5f1991 0xb226d0c1b90bb5 0x5ac3ef4da7867a)) (q (w 0x399e2d88e669b6b 0x3a56212842d0c9d 0x1224265803d0e29 0x1be44304f8d91a2) (w 0x5cc17c82a09f67 0x75c1a887189f6b 0x5c00d829f0542 0x12a47da840b0a3e))) (q (q (w 0x5cc0fd82a09fbf 0x10b434783f89fcf 0x75a7ffc6cb0d92 0x39e44f5500583fa) (w 0x401e1cd83a10c26 0x3e3414188f71031 0x1dc4197895ea013 0x89c0b986b111be)) (q (w 0x132c01e827f01fe 0x129c254840b11a2 0x4026804895f8912 0x21d43a78af71f91) (w 0x7ec10d86f50eb6 0x74c438866b0502 0x89c14f82a103ae 0xc0bb80171fbe)))))))) (q (q (q (q (q (q (q (w 0xf425384a92012 0x1cc46884890996 0x5dc4af4fdf9fa6 0xe6c7e4495f844e) (w 0x5cc46f50098796 0x1be47ef500b84fe 0xbd47fd4fdf9042 0xa0c14e88290a76)) (q (w 0x129c254840b0996 0x14f43954ffb8912 0x3f9c3ad874f1f92 0x75c140872b8436) (w 0x5dc00b829f03a6 0x102c46884cb007a 0x3f9e24484a70952 0xa0c14f81731ff5))) (q (q (w 0x1cc4af8fe71f1a 0x1e3a4afcfd31fbe 0x1c643628fc7085a 0xb4c3644f8d8cd6) (w 0x21544af4fdf8d22 0x754112865292bf 0x189c18b4653848a 0x3fee80486b09fcf)) (q (w 0x5dc358853d0ee1 0x1d347fd50098816 0x129c254840b0e26 0x234424484cb007a) (w 0x74c39581d69ff7 0xa7c1408ffb002e 0x129c254840b2012 0x234424484cb007a)))) (q (q (q (w 0xe5c1cd8ed68e57 0x3fec3c787b09ff7 0x1e8433947b1872e 0x1e041d086932013) (w 0x1ec41be89eb0efa 0xa7457a853d05e6 0x102c39580030506 0x122426584a70952)) (q (w 0x1d6a349c95f00e6 0x1802395c24b048a 0x14ec3c9495f881e 0x180c2df500f8a9a) (w 0x3d0617a8f40a023 0x1ffc43a900310d5 0xbbc1ae500390e2 0x1dc43d08fb8a027))) (q (q (w 0x9fc25384a90816 0x1ac27dcc39b0912 0x405625384a90816 0x405280bc177044d) (w 0x405c38e84891f72 0x1ab280cc0ff0202 0xd64456501b881a 0x16bc40c501d90e2)) (q (w 0x1a9a80ed01d203f 0x406403950218cd6 0x122434988d10996 0x1ec416b829c80e7) (w 0x12247fd87710506 0x1ac47f48f1a85af 0x1b7c36e88a88d27 0x3c6e1408c2c8f63))))) (q (q (q (q (w 0x209216bc39d05ad 0x40664148ffb8dba 0x5dc3498f1b053d 0xb5c4f580030002) (w 0xa7c33a8f3885af 0x40c17582830d76 0x1a4e1b985331ba2 0x401a83d706f9)) (q (w 0x1a4e20584c90d26 0x1dfc34982d7099d 0x164c75a878f0e6a 0x180c37a88af0ade) (w 0x102c80c88c3117a 0x122425384a91a16 0xdd41ce877085af 0x1cc7e982d68d27))) (q (q (w 0x1dc601c8fce85af 0x133c01d803503a5 0x3c6c1ad47718ee2 0x1e3c7c282fb11ee) (w 0x12a47da840b1e37 0x1cc2ba8577094e 0x21c216bc48905ae 0x209479cc6f50dee)) (q (w 0x300c2b888291f9f 0x15ea16bc07305ae 0x195c3d385931e36 0x3ed42058ba10eda) (w 0x3ec425384a91a16 0x9c6d44f1b84a6 0x1cc2448f1a804f 0x1b8441542d785ae)))) (q (q (q (w 0x3c6e41488191b53 0x1b84811c6f9115d 0x1b8440c50259032 0x3c6a814ce65204f) (w 0x1741eb4f1b85ae 0x37d66fa829ca057 0x40b60b983050541 0xb5c817c3591031)) (q (w 0x20a478d80730ae2 0x33607f80cc85af 0x19cc21885d10f41 0x1e8c7dc83f90326) (w 0x4054390900b1bb2 0x52406680070e3a 0x342c6ee901705e6 0x12a4205827f053a))) (q (q (w 0x89c0b98489094e 0x376607f84ce8f47 0x66c584c6c11611 0x1ca78dc2bf057a) (w 0x174216bc2d70f46 0x189c2ec47a3832e 0x1741ea4fb98b62 0x2bd416b5031873a)) (q (w 0xf2c7ec42d78912 0x1c8406484cf16a6 0x3f8426743cb86fa 0x1e9c39981030af6) (w 0x1e3c3a98fc90eda 0x39cc12e4fe183a6 0x133c1ae80b90b92 0x247c2c98595014e)))))) (q (q (q (q (q (w 0x7a40f582d51fc2 0x3f1c0e981d71f92 0xde400b80190512 0x1df41e580030036) (w 0xfe43a387530ed2 0x102c685878f0eba 0x6624484a70952 0x6c00b87511f91)) (q (w 0x32408187150e6e 0x10ac21884cf0b96 0x1224254866f0032 0x29e3a38fd08033) (w 0xdf421584272055 0x1dc405387810f1e 0x102c00c80050002 0x122425384a91a16))) (q (q (w 0x1616b80731fa6 0x22ba00cc40b1c9d 0x20a46b587b12002 0x6600c84270862) (w 0x308a053c6f51049 0x92461685c91f0a 0x3f240eb81d3099e 0xc00d80170206)) (q (w 0x29c41040b98ea6 0x1afc3099008814f 0x2e8410181d68513 0xa246b5865107a2) (w 0x20a21e5c78f04a6 0x2e44f583cb014e 0x15dc3c7876d0e66 0x342c0028fd30032)))) (q (q (q (w 0x129c254840b00e6 0x1e043a340198912 0x396405cc37d014f 0x133c01a803b07ae) (w 0xf2e000842b084e 0x17472c803b099d 0x1e3c4f58747073a 0x5321e5c0010796)) (q (w 0xccc0f482d3013e 0x65c06386670d8e 0x396426785cb02ce 0xf441e484611fb2) (w 0x27ac7e782891ce6 0x1ddc3a987470e42 0x1d74396873f0f1e 0xfe43b687a70af6))) (q (q (w 0x342c253840b0796 0x400a04fc4890952 0x133c1ca89c906b2 0x6c1bc80170206) (w 0x1ccc1b9809f0006 0x102c1e5876d0f3a 0x12242548d0b094e 0x102c1e580191052)) (q (w 0x142548d0b094e 0x12247e9807305ae 0x20547e28828800b 0x102c1e58019000a) (w 0x122425384a91a16 0x1642a82d700e6 0x168a00ccfd51055 0x1514252409f82ba))))) (q (q (q (q (w 0xd66360867282cf 0x22f42d886030b6d 0x3ec21e4c7b1116e 0x10c458b83c904a6) (w 0x2e9a1e4ce4f0856 0x3f0c61646bf81fe 0x5c0eb824904a6 0xfe43e687210036)) (q (w 0x1afc2bb83cb0f1e 0xdcc1e4832b1e1e 0x1cb636f882a8793 0xd6614383590d7d) (w 0x74c1d382b7099d 0x1c8400d8379002e 0x12243d083590ce6 0x5c0e942b78aee))) (q (q (w 0x1cfe72987210036 0x5c0eb824b1f9d 0x1a443908e7f0036 0x66c3d082b706b2) (w 0xfe43c3873f0326 0x12241e5878f0eda 0x342c1e490250aee 0x122425384a90816)) (q (w 0x182c0c742b79052 0xf26129865686b3 0xf2e2b085590801 0x1cc16b82b70009) (w 0x1642a81c30d46 0x193c31282450cad 0xade4f8882880e7 0xdc216bc72f0ff1)))) (q (q (q (w 0x147ee47698482 0x1dc6194875e800b 0x1ec6112822116fd 0x393a4e4c9571d81) (w 0x9fc6ee4ba79b6e 0x360604a8d809cb3 0x3f0e0bf86070b71 0x16fa7e2c0051025)) (q (w 0x24b27e3c17f0c0e 0x24ec36c4fd19c06 0x36e27eac679051a 0xbf43564fd997d2) (w 0x4006335829a9fc3 0x1d7a801c5c70349 0x3602804c2ed05f2 0x1a544e44d818a16))) (q (q (w 0x168c23187dc9393 0x40ce2028ba0a057 0x20a281ac1831499 0x154441090378dbe) (w 0xd7281cc85511de 0x60c6ac503b85e2 0x2a560798a94a07b 0x4ea643c349190d)) (q (w 0x252281fc0950a16 0x36ec4534949821a 0x98413581f4a083 0x411607e8feca087) (w 0x21aa823cdbb10e5 0x21e26d1c91d1b46 0x1b8443350498dbe 0x400e8018672a097))))))) (q (q (q (q (q (q (w 0x3e8281cd0391055 0x38b43fc4fa180ae 0x3ae61a48eb89c5b 0xdf2826c01b2029) (w 0x36ac42743f387e6 0x122434984a8a09f 0x215441050518a7a 0x12a4826829ea0a7)) (q (w 0x206419c82c8a09b 0x36ec45a505581e6 0xe6c6dd8822a0af 0x416e1498d94a0b3) (w 0x219a6d2cda51111 0xa2c6ca5057a0ae 0xca41238360a0bb 0x365433e8912a0bf))) (q (q (w 0x418e12b8a90a0c3 0x203a832c2210349 0x2fbc45650678df2 0x3f6c40c506990c2) (w 0x1b0419890029fb7 0x1e82801c2bd057e 0x1b1416c86730b8a 0x410c0f147a18d12)) (q (w 0x380c49681e4a0d7 0x1f40ed506d8306 0x4144252506f8356 0x1c4c3c5837b074e) (w 0x6943a687530eda 0xb042e48225007e 0x414624484cf1cf6 0x3b12838c3790951)))) (q (q (q (w 0xdec2544ec586f2 0x6943a6876d0e26 0x1a3c21685c9044a 0x249407f86cb1e0a) (w 0x132c01e80050656 0x249681c88d10912 0x41ce7e28dab102d 0x15dc2ba800520a1)) (q (w 0x414681c832b0d7e 0x48a83ac0fd0ff1 0xfe43fc81551eea 0x15dc2ba88ef0816) (w 0x3f6c81c84890952 0x41de30d86c69eeb 0x6bc4e1822f03b5 0x60c81a807d1292))) (q (q (w 0x39406f8829001e 0x239419681a2a0f3 0x36e430986670ba2 0x21946bb88630736) (w 0x60c019807d2022 0x1483c8867001e 0x12a41b980e501be 0xbfc3004d778912)) (q (w 0x95c411835f16c2 0x36d4412832320ba 0x36044a4810d02a2 0x206c490800f1b12) (w 0x35dc40b835f9042 0x1e3c3a987c115d6 0x23bc25483730816 0x122483980df01ca))))) (q (q (q (q (w 0x15dc2ba85711fb6 0x36e67ba8fc52072 0x1afc2448ec50951 0x4047ed90390656) (w 0x5445258db4a0f3 0x360404a813d104a 0xdcc410881b1242 0x414407990790952)) (q (w 0x15dc7ba8db90656 0x3f6c24485710aea 0x2182490cfc52072 0x3ebc3a64d81a09e) (w 0x102c7588aeb1aee 0x40e424484a911de 0x35de7e28fdb20e6 0x36046d5903f10b5))) (q (q (w 0x109448f4d8181e6 0x164470a81510b42 0x128c47784a91b02 0xf40798683098a) (w 0x248446884890996 0x247e6bb8fc5023a 0x1ef441183a10eb9 0x14f440b905d06be)) (q (w 0x132c07990390aa2 0x102c1b988d10912 0x39447784a91a36 0x3f146bb891f01be) (w 0x40e47ed84891242 0x1ff482e880886bf 0x3fe43cb8e1a923f 0x3dc1bc869319ea)))) (q (q (q (w 0x3f141cd891f12ba 0x132c01e80f317fa 0x3f6c49088d10912 0x3e326bbc35f2072) (w 0x3b542e286730192 0x3e2421688ef0a76 0x132c01e86891642 0x360681c88d10912)) (q (w 0x1fe26dcc9551385 0x3efa70ac0171f7e 0x1c5439382ff1f02 0x132c01e87130a3e) (w 0xd7c70a451f8912 0x35dc477840b0a3e 0x40e47ed892111a2 0x404228fc95d000a))) (q (q (w 0x247c803880b0306 0x147c00180f7101e 0x122426580f31f8a 0x36041b9835f11a2) (w 0x23bc20589211aee 0x2484492895d2072 0x3a421afc8151fb6 0x41aa28fcdbb161a)) (q (w 0x41846ca83e10522 0x191c1ad47158362 0x1aa453c8f850d8e 0xd6a48fc68905fa) (w 0x11a2490c6c71d6e 0x56436183d70ca2 0x133c0a6835b006a 0x50410181f90402)))))) (q (q (q (q (q (w 0xa040bc8ec50d26 0xbec47b82a10506 0x15c41af80050912 0x1dbc39e876d0f3a) (w 0x15d420583f90e92 0x5061bc90390aee 0x2062100c2fb1de5 0x20a40a084698df2)) (q (w 0x2f341ad41418aa2 0x1be410088188d27 0x102c2a888290282 0x40e42bb857506be) (w 0x15c441088ef12ba 0x6c0bc4141a072 0xbf435482a10406 0x1cf630d86508403))) (q (q (w 0x5c00d8ff50251 0xfe41af8fed19ea 0x40e42bb85750816 0xcca492c95d0ff2) (w 0x1d143b987a10402 0x14ec807876d0f1e 0x12a411486891f12 0x12242658b21085a)) (q (w 0x1424488cf094e 0x8060a0835f2072 0x4743d0c2fb1ba1 0x35de24484cb007a) (w 0xe541cd846920ad 0x369437c8da29b03 0x2541f64da38b22 0x368c0b6886b123a)))) (q (q (q (w 0x132c1ca8d771b02 0xd7c24488d101e6 0x25741b982010282 0x3fcc3d0491d8b22) (w 0xde401e840b0a7a 0x50446884890996 0xd4c1504d7786be 0x3fa480a81290036)) (q (w 0xf4205848901ee 0xf447b87a10e32 0x132c1af90391aee 0x35de0a088d10912) (w 0xe6c82b86f9208d 0x360624484cb072a 0x24c09481530fc9 0x21d4435851500ae))) (q (q (w 0x1a0c26284a30ffe 0x1224265839506e6 0x1d5c55045158b5e 0x2f3c0fe86911543) (w 0x3a5432a86c50d96 0x335476a8425085a 0x35dc6c0853d0a2a 0x234407984cb007a)) (q (w 0x8040a090390912 0x80648e895d0816 0xa7a28ac96720c1 0x1f4007469182f2) (w 0x8042a28820923b 0x2102100c8ef102e 0x1e8425449678df2 0x132c01e8fd306be))))) (q (q (q (q (w 0x8040a088d10912 0x20c457a89668283 0x1410084890282 0x1e860ff81788283) (w 0x27dc41c4967853a 0x1410084890282 0xaf43aa8b088283 0x1224264839b2006)) (q (w 0x101c1e9420184fe 0x1c8476283f91613 0x804267907101fe 0x5042448e59000a) (w 0x40e42bb857506be 0x19cc2e383a68403 0xaf43a986c10f16 0x15dc2649003057e))) (q (q (w 0x102c00d89b48d83 0x133c07f84a9053e 0x15d42bb82010d82 0x122472c827f000a) (w 0x160a0835f2072 0x1c5c3ad83311ffd 0x3f7c00d81ff0e42 0x12a42058dd1053e)) (q (w 0x144f788d101fe 0x122472c827f023a 0x160a0835f2072 0x50400289251c59) (w 0x176a002c489094e 0x2c342ec41419c12 0xd7e6d588148403 0x2384166823b1619)))) (q (q (q (w 0x6c4360d0611b2a 0x29fc6d3834a924b 0x378453349ef8516 0x360600288269aef) (w 0x3ba4e3c543138d 0x3be0678009021a 0x29326bbc28b1aed 0x3b3c0f14da382fa)) (q (w 0x7d413587151b4b 0x1a1411d8b0d0882 0x19f416688e11226 0x2a3a38ac2cb0522) (w 0x15c44684dd182fe 0x382631585d89bc3 0x7d270ac16514c1 0x270c6d88b45151e))) (q (q (w 0x36c60f081e5045a 0x48a70dc183012a 0x150c15a4e2d82aa 0x3966044891c856b) (w 0x36c274aca5b0b71 0x162c72c8db18306 0x3ac65e6873c9cb3 0x16ec2dc802d14b5)) (q (w 0x3bce3098e3c94b7 0x24a27bac21903e9 0x24a615582b1051a 0x3e0643986e7116d) (w 0x1c8a7c4c571119d 0x67c2e64f8d87c6 0x17e47734faf8c2e 0x1aac7e2c68b1dcf)))))))))) (q (q (q (q (q (q (w 0x3f6e07e8d169fa7 0x1b1a6f0c0fd1bc1 0x39b47454ff3844a 0x195c21486509ff3) (w 0x400e1c989bc9fff 0x401e30283830b7d 0x296a807c5b11a81 0x100281ccd21168a)) (q (w 0x410c6d2503f875e 0x418414888e10882 0x1a4a823c1b11b2a 0x298c6474693865a) (w 0x91c39e504f85fa 0x415e02d8124a0a3 0xf02830c6110bb9 0x6c40a0506b8c62))) (q (q (w 0x41c600d89648283 0x2382839c5431331 0x365483cc2cd0da2 0x2c2c007507b8362) (w 0x41fe11681c0a0fb 0x20aa840c1e503c2 0xe6c54350839a8e 0x184c1cd8af2a10b)) (q (w 0x153429d8936a10f 0x2e561758b94a113 0x168a845c221066d 0x384a846c16108c6) (w 0x166a709c92d06ce 0xe541f54fc19f82 0xf840f1508f80ae 0x39321f0c1b11226)))) (q (q (q (w 0x6844db4e4d8746 0x41861ca9060a123 0x424e2ba868f15ed 0x3a1e4a483671d0d) (w 0xb1c1488aff11c1 0x292e0b28a4a95ff 0xa7414f82f902f1 0x425e38e8f84a12b)) (q (w 0x1dc284cc43d0801 0x541504771864a 0x42763788820a137 0x206468d8d811fba) (w 0x20ac7ee8d810de6 0x3f766c08fdd0db6 0x69284fc6ff1041 0x5dc8054f0d9e1a))) (q (q (w 0x13340798cd4a017 0x428e18a8814a143 0x37a2703ce0718cd 0x66c6d650a582c2) (w 0x42a60c88afaa14f 0x1d3c39550ab872a 0xa82856cfc903ae 0x40b43e550af85d6)) (q (w 0x360654f8d80a163 0x209a859c1b9001d 0xd642dd50b5953e 0x6342dd43598b6e) (w 0x2e0c41950b78716 0x20942f78812a173 0x1b3e1b986cea177 0x22f285ec92d03c5))))) (q (q (q (q (w 0x176285fc8430bde 0x17bc40550c18c66 0x17bc41650c38ff6 0x60c80750c590a6) (w 0x24b452981dca18f 0x16c470181831ba2 0xcf4084877aa193 0x1be442a88a8a197)) (q (w 0x215441c50cd8dee 0x433c2f790cca19f 0x17bc45850cd8df2 0x43346c0483b9076) (w 0x6146ac50cda16a 0x432c00750cf8716 0x5240664e879d0e 0x1224253904d053a))) (q (q (w 0x122413f8ddd04fe 0x21547438860819b 0x374437c90cf019a 0x215444040cd8b62) (w 0x432440a86f9019a 0x33641190cd0ff2 0x17b40a4c6f71049 0x3366c090b5019a)) (q (w 0x42d400285e10291 0x8c458940cd819a 0x80610085da9b03 0x309c743c33d058d) (w 0x2bda613c28b0362 0xa0c80a50cb8cce 0x14d45d886c4a19b 0x129c33589d506f6)))) (q (q (q (w 0x12244ae904d202a 0x3dc00886b086f7 0x23441ac840b01f6 0x16c44ae8373094e) (w 0x1ac600284891076 0x33ba868c54f094d 0xa2c85b8def067a 0x20ec41785b117de)) (q (w 0x43244644bef9066 0x1e8446b4cefa06a 0x3dc1bd47a1844e 0x22a42b888d11f56) (w 0x70c2f785e9218a 0x15c435850c5800a 0x1441e88390bc2 0xa4c16346b1a18a))) (q (q (w 0x6c41a083b5001e 0x2144867851f1b76 0x410443050c58bc2 0x19ac36285c306f6) (w 0x3ec07b8395209a 0x1424488d10996 0x3cc49288a686f7 0x21844548feb0bc2)) (q (w 0x102c1bd85710aea 0x14244895d094e 0x2114862885286f7 0x1ac4002837b1092) (w 0x1bdc85a80cd208a 0x20921bdc6e10df2 0x2fba2e1c0050bde 0x4114677883d0bc2)))))) (q (q (q (w 0x14066837b0b86 0x3fb22e1c6f7216a 0x4114434892501e6 0x300c85f85e1116e) (w 0x42d400280cd0d46 0x170a358c6e10dee 0xdee358837b062a 0x6c46c086351b49)) (q (w 0x2fdc489851f1d22 0x371c822883d0b62 0x42d400285f30bda 0x33435184c50dee) (w 0x33635e837b078e 0x300a2e1c1832071 0x33485a80050bda 0x33640c86a306f6))) (q (q (w 0xdee0fa8a532181 0x1ffa358c38313b5 0x3472468c8311c36 0x64483049258c52) (w 0x1a40af812893b7 0x33be38e900897df 0x1fe268ec9811021 0x17945b04da59302)) (q (w 0x3fb62288ba09fd7 0xa6a81cc32d0f95 0x402c14d50419262 0x42d62b486caa09b) (w 0x49a85fc4091741 0x18446b550c180b2 0x431622e85f119e2 0x7dfc06f1f7d))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(12,16979574880),(14,62871669684270893737582734),(19,98967322140813),(37,13825794191),(57,7423673909982550660257605707481129),(66,92918531629193),(67,7969916788280344584325),(78,1121523314164293729),(79,53332488618049),(83,2662693),(92,1319596477093814276),(93,7047444454062500708488),(102,139094060081216),(104,108312298430598),(109,100067639189659),(110,968373436022988947),(119,954863736451145863),(160,69823804974946435258982534),(164,16980123760),(179,53332018872388),(226,19647332235249081842548777),(246,220455974060076),(256,9372026980363782176934),(260,1085498366040055973),(273,30239925592079),(275,3691421732),(282,4169432588350818664516),(294,292766964148019217),(306,132504104681649),(311,138000857333908),(317,8855301951524280041616),(324,122106193763040056035655730),(346,38388006895679902000422967),(347,138546988810332),(353,8523260544995784310824),(363,106113677393944),(370,968391031027835033),(371,124258908332187),(391,139101174472878),(395,15973802182),(398,138551351550132),(400,572024230469419055),(410,1432213955031851062),(411,4648867771589669011500),(412,106115690905654),(413,68726725025851),(414,106115691372716),(415,140200686117036),(418,69825297276990),(420,140200551833772),(421,9371810781190369230996),(428,9335070422577039343748),(431,100616656551988),(445,9408879933363091505321),(448,9335025395928628043977),(450,126452360945775),(484,4169450606598088564777),(485,139103322218702),(494,66498779337646440900370566),(495,1062960026334036105),(496,69823804988457783896965289),(505,1459209714809741316),(508,224306412503116),(535,38387453479846891496267846),(538,968384434159108228),(539,572019280922140745),(557,563003284902903825),(564,16980385856),(568,123709689569425),(577,1080987069898621072),(578,139653010940118),(585,14757823148216879308818),(599,9371909852130196578344),(603,1017932827092877461),(650,8523301086195570884740),(655,9372026980360896495785),(656,84023517582450822507331602),(702,4649007398023202455628),(709,99517144965267),(711,68725181653069),(722,8302003222551192674454),(727,15101075580),(737,954873084783272105),(745,8707881132868618485957),(809,34156139369251540314693640),(840,10773137257317372592132),(841,572024227247915055),(846,1148555906575147156),(847,1017933926403367090),(856,139103389196489),(863,47832917008403),(864,76775645023116463757901974),(870,1148549311787319474),(871,124249444941877),(903,53332622876704),(904,213856219611140),(905,216055242866692),(906,628948804112603823305607397526),(907,218254266122244),(908,69825297104947),(909,213858904293420),(910,222652312633348),(911,3318039),(912,224851335888900),(913,1135031363059392648),(914,21761550277852453192908804),(916,3318025),(917,1783487578738401321),(918,16980385918),(919,106113677860960),(920,3186967),(922,3252503),(924,9371635122109512581172),(925,3350807),(926,4685981960860726591535),(927,1012666387416795292665098059782),(929,3219749),(930,3252517),(932,3350821),(933,3186983),(935,3252519),(936,3285287),(938,3350823),(939,216057927548972),(940,21103786578130683547801469739321401385),(941,217707194990636),(942,213861052039244),(943,222105241501740),(944,224854020571180),(947,2271751207637107473949635981131780),(948,869299194304921649),(949,3350833),(950,216060075294796),(951,220458121805900),(952,1819489987813892140),(956,3350847),(957,1040435979809554582),(959,3252549),(960,3318085),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14647120165776485146642),(969,217709342736460),(970,26643054691),(971,27381252195),(972,26374619235),(973,30829748465705265861550086),(975,3318097),(976,1315081331319046148),(977,4058752127206894723113),(981,3318111),(982,508946894631018513),(984,69827377356839),(985,3187055),(986,6644211748),(987,8338811117012024787004),(988,8892371098750474723463),(994,2213848004917117108228),(997,2213848004917117394950),(1000,1085491219550249096),(1001,1085491218744549509),(1002,9298244486225074659476),(1003,99517144924307),(1004,1148518522240204950),(1005,959350843269857414),(1053,8855473075661977755750),(1061,8744680027829260558468),(1066,6510272597),(1104,1121515609998917656),(1122,463922444504809545),(1123,463924093772251215),(1124,8855473083358559150134),(1125,689131017068421254),(1126,104465887043734),(1127,69827377741886),(1128,76471974546533565092659224),(1129,563009333223923780),(1130,110511187443849),(1131,4026982453),(1132,9408879927867479834831),(1133,3837386676579804168214),(1134,463922444504735766),(1135,2576009637332894140240437096529924),(1136,130857387319462),(1137,47832447057945),(1138,572024230469492798),(1139,7859263343236157448361),(1140,67624126308374),(1141,51682885394454),(1142,34088551882774),(1143,6174728277),(1144,99516071190662),(1145,1013428127551529110),(1146,7969952822025367494789),(1147,4362510386),(1148,5570568245),(1149,8006751685094735937600),(1150,977347095474798616),(1151,8302025742199402438809),(1152,16711868569),(1153,192970331111500),(1154,7969862718693315772512),(1155,977365238222061640),(1156,4464621033075656753200),(1157,977365238222078024),(1158,7969682573058013659200),(1159,69277555032128),(1160,8006751703236677795904),(1161,1040455772025577641),(1162,559606929959856526646206447656),(1163,8523368657784919367830),(1164,572017632124526614),(1165,572017632124526662),(1166,761192459464155268),(1167,14905541237437054328885),(1168,7423676388582859890083266424193084),(1169,1013428127148482695),(1170,1085494518957596873),(1171,468412297619251205),(1172,846776247426293908),(1173,3172948079714691497988),(1174,106115355779241),(1175,5132068656567198261872026636910624),(1176,96113661366432238636785710),(1177,7379386762146062336052),(1178,8855126288044705611828),(1179,3320765255823988736044),(1180,98416291004548),(1181,1148550412171165868),(1182,968374537145360519),(1183,117110606307475),(1184,117110136283270),(1185,100617260548159),(1186,990910129817165977),(1187,572008835561603134),(1188,855784545856987271),(1189,105007722922016),(1190,972890232944377992),(1191,105015844151461),(1192,124258572869796),(1193,100617327526020),(1194,855784546259771542),(1195,131403921899695),(1196,9297843613625530097688),(1197,1085473624411111560),(1198,5839167556),(1199,1639378441399410732),(1200,116010759012502),(1201,9335052421375286984858),(1202,46733808074805),(1203,10773137257317104132100),(1204,4685909891719199383574),(1205,968358042658717828),(1206,118207768879236),(1207,100615582834820),(1208,117111210000518),(1209,68727664812085),(1210,119861063303365),(1211,1126024165952250003),(1212,972894631594893460),(1213,117108257235078),(1214,508942496181854240),(1215,4685981937217938202656),(1216,16711753881),(1217,1017903684128817244),(1218,972888033584619529),(1219,7969898751338826875025),(1220,972894631594500229),(1221,69827377725500),(1222,124258841370820),(1223,8855455092055700259016),(1224,571992890495336480),(1225,8117549295912521187534),(1226,571992890495352870),(1227,869298093920936096),(1228,572025878327337013),(1229,130300517253180),(1230,1126024165750956215),(1231,124259109773476),(1232,117112150016204),(1233,16711852233),(1234,5570527285),(1235,1144052860663316655),(1236,201766424133708),(1237,33854018585810625662386222),(1238,4685909891719199383577),(1239,572008834085085222),(1240,1062973768954380456),(1241,900803498021822473),(1242,3320765255821304053764),(1243,2140029502323630850052),(1244,76171182090802696644034728),(1245,3320792278522472734724),(1246,1135039062660972740),(1247,76171182140342293685936261),(1248,9335070434124126134441),(1249,139100905971886),(1250,1135039063399170237),(1251,4686035998007800537120),(1252,77078356052833641457639596),(1253,15167168549),(1254,16711852185),(1255,9298240001319292731525),(1256,32989040255012),(1257,100617461989524),(1258,572010484829143110),(1259,3837386668333064380454),(1260,99517816225964),(1261,127001042673703),(1262,139103389196452),(1263,1139534964633067667),(1264,16711950489),(1265,34088551882790),(1266,106115020243117),(1267,14647138180724011745284),(1268,53332622934041),(1269,3320765255824928448516),(1270,100617327853740),(1271,1144014922813980820),(1272,69827377856604),(1273,571992890495377446),(1274,1139534965237235890),(1275,6510256210),(1276,68726725247061),(1277,139104127500494),(1278,5570469924),(1279,16711360598),(1280,68725651284021),(1281,508960090381426720),(1282,4612122903329531928601),(1283,140204578291884),(1284,4612122903328927907865),(1285,33854018585804027250196524),(1286,981902380739747991),(1287,4169401049959085973512),(1288,4169401049959085973529),(1289,100061396803607),(1290,4685909891719534927897),(1291,30240126844950),(1292,594266229667752448791673356313),(1293,563017031214440493),(1294,508960090515644448),(1295,97311141625888),(1296,4169292949822187552793),(1297,38388007008284184792236081),(1298,83015275585544),(1299,68723839262773),(1300,50583239565348),(1301,13154230309),(1302,13221199957),(1303,3837251568591855493145),(1304,1017903684128571477),(1305,38387564173810036329750553),(1306,14351814601070975533060),(1307,391858252256043033),(1308,16711360596),(1309,954878033391034500),(1310,1017933926738911410),(1311,990910679572709445),(1312,131947905556553),(1313,10133700633),(1314,563017029805252677),(1315,4132561606655657492524),(1316,4132561614353581309996),(1317,508960088569397265),(1318,103366375415972),(1319,69823804956922690162450582),(1320,99516876472454),(1321,1040433780048076967),(1322,477901680581208801499799199793),(1323,103366240927878),(1324,103366375415981),(1325,1017930077441392789),(1326,999917878962200726),(1327,16712081472),(1328,436899746289025041),(1329,8254881845),(1330,72541747719786263180804128),(1331,106115557138606),(1332,9371594577066536345673),(1333,68725651431484),(1334,563000536661000252),(1335,995412079304810661),(1336,124258572673188),(1337,1623493642813708484612),(1338,6510256196),(1339,13221240917),(1340,563017031214342189),(1341,40134926139417),(1342,572010484829126688),(1343,99517749108884),(1344,436889300391763993),(1345,72541747787343006370635801),(1346,105559626096665),(1347,572010484829167686),(1348,900799097895395409),(1349,1139548159443697837),(1350,99517748904069),(1351,139103388934308),(1352,35737685065760),(1353,60151070112832410555760727),(1354,83018967064646),(1355,122602056810528),(1356,68725986992210),(1357,17114800192),(1358,247715573369208839),(1359,16980582464),(1360,2361467000100808409132),(1361,16980582526),(1362,117651435364375),(1363,9224227824150620070042),(1364,79171347292193),(1365,68725651243059),(1366,314473646348514927369418973228),(1367,292766963879641105),(1368,40134322102277),(1369,136903762026582),(1370,648580475258634272),(1371,139103053717710),(1372,68725651243061),(1373,66498890031610683836121220),(1374,391851654179504150),(1375,124259109470341),(1376,1017930624781140102),(1377,16711868629),(1378,47833453846550),(1379,391851654179504153),(1380,108312969494662),(1381,138550679445557),(1382,572010485164728400),(1383,8389042226),(1384,8389058613),(1385,131954817900625),(1386,508960090515800137),(1387,824242854582960260),(1388,1013430876733325513),(1389,92363875885065),(1390,139644487065687),(1391,1067415241476603952),(1392,9298023809293577765012),(1393,138551351550127),(1394,1121527164602957950),(1395,972895731307806868),(1396,35738154827801),(1397,8389320789),(1398,69823731201487537983512728),(1399,3837251556495415623705),(1400,495453140528291910),(1401,4058752127208035762198),(1402,8389304402),(1403,572024230469492830),(1404,139650863194285),(1405,15503769766),(1406,117657945956485),(1407,9408879913571680878758),(1408,8302007728900404797638),(1409,8523409192380991725769),(1410,972895730301067411),(1411,118209782145156),(1412,3837341644433029382212),(1413,109413689344135),(1414,1144046262788087982),(1415,38387490413869084560539692),(1416,31435871762645741338026025),(1417,130857387352239),(1418,569517707998579924663146971289),(1419,4058752127206894788649),(1420,972869339471618183),(1421,7969808689242353901701),(1422,554003234286264390),(1423,68727664713788),(1424,69827377872990),(1425,1071983720075149383),(1426,1040455769877504071),(1427,100617260679191),(1428,972865490711134341),(1429,824258248953725061),(1430,1040435979809603759),(1431,468430991934283783),(1432,103912372674645),(1433,1148524020133937318),(1434,1013431976379195542),(1435,103366240837765),(1436,1035937873579024425),(1437,4462657519994195737160312458649670),(1438,1035945576267300947),(1439,127008760733831),(1440,7969952822025031950489),(1441,572025879736934494),(1442,124807187701924),(1443,124806717800596),(1444,4169401060404647960601),(1445,130303671771268),(1446,9408852906269715513494),(1447,3837283095438514528273),(1448,9372026932528314458153),(1449,463918595878494230),(1450,4058752127208035786790),(1451,100617462079638),(1452,109407715909714),(1453,8523368653936024158343),(1454,9408852906269715611798),(1455,100615380787239),(1456,4685981960860727042096),(1457,1148555358832672879),(1458,1080943079768596521),(1459,1148518522441531542),(1460,1139540462862303355),(1461,8855301943827497287845),(1462,1148524020133961878),(1463,103366241173637),(1464,6494006103054195196039),(1465,8855337954475728314409),(1466,116558434312327),(1467,104465887043719),(1468,8855337958878606925848),(1469,9335065929974743187604),(1470,7969952822021810364549),(1471,69827377872958),(1472,1135033556780195901),(1473,1080973869852729385),(1474,138004548583588),(1475,963869838073323654),(1476,3136320334185749331972),(1477,4169432588350818648072),(1478,968389381894357087),(1479,31131979875570177766735876),(1480,106115355779217),(1481,1787959290313760772),(1482,869291495843684413),(1483,69825498669118),(1484,1837530776884428881),(1485,257510570782376071020819980296),(1486,508942496047636512),(1487,3173083187703512612868),(1488,4575283472122610548780),(1489,59929558425677),(1490,6174761045),(1491,237713202851774116047855476780),(1492,34088551653395),(1493,53332421550148),(1494,69825498669088),(1495,572010485097603104),(1496,33551455035462749084246022),(1497,1148540514956067020),(1498,45633893752854),(1499,8855513621256522236069),(1500,3837386691973973729321),(1501,65289669037080275546341511),(1502,9408812373322977894601),(1503,69822679752751),(1504,247725470047715335),(1505,508960090381459488),(1506,328785314934104086),(1507,563003285440167968),(1508,68725651243067),(1509,8389361723),(1510,69827176046639),(1511,69825296998447),(1512,167679415926828),(1513,33852284393686771224117264),(1514,33853465129440271045066768),(1515,33853243727977340482420752),(1516,1040453574143418569),(1517,103366375415956),(1518,999917329072070806),(1519,1139542110049312935),(1520,3837386676580274069545),(1521,247725470584791078),(1522,68725651152941),(1523,68725651284027),(1524,468430992672219143),(1525,22542136057861),(1526,3837386691975785865248),(1527,35736879570961),(1528,105007051849766),(1529,14610258205025279508553),(1530,1139516820879220900),(1531,819723309419069494),(1532,787368252881775604444546121774),(1533,69825297104955),(1534,69825297129531),(1535,140204712001600),(1536,1144053406526062704),(1537,69277554966592),(1538,130857387614409),(1539,1148550411634532553),(1540,103908211408928),(1541,3837283095438648746009),(1542,572024229395554336),(1543,572025876515348512),(1544,247720521641435143),(1545,27808467073952805745115140),(1546,1040449725718405270),(1547,2029367050631890780169),(1548,122604070346814),(1549,105011884277854),(1550,8191322758106854899847),(1551,972895727079120967),(1552,972895723387936791),(1553,69826370846779),(1554,76170591758970140204089492),(1555,9335092938926110187689),(1556,4132561614353581310013),(1557,68725651497020),(1558,1819489987478298665),(1559,571992890025566240),(1560,1085494518957400239),(1561,4648863265240792809516),(1562,1148548762098712766),(1563,972894630990749843),(1564,7969961829224622252167),(1565,999917329072046230),(1566,314465183056012789434441646124),(1567,1139540462862303419),(1568,3837386668332527419400),(1569,549710667369743584149977751590),(1570,999917878961037335),(1571,8523368657784785150088),(1572,68727664771137),(1573,1824027674583752780),(1574,1783495277937418316),(1575,1121517267924459668),(1576,8523287566048020906046),(1577,9408965499558397796542),(1578,563003286044188704),(1579,68725987065888),(1580,999917328869679127),(1581,8523395679381877997718),(1582,9297978721614351212598),(1583,981902929958609095),(1584,968391031363379333),(1585,562985690770808864),(1586,8523395679932774949014),(1587,8523413684433464918150),(1588,8892303531561723240583),(1589,972891882211819653),(1590,7969952822025031950483),(1591,3837386668332997222436),(1592,8191327264457543311495),(1593,8523395679932774531204),(1594,14631403599),(1595,1144046262788169902),(1596,12027664488512367419431),(1597,33853944681730844303654916),(1598,792726454291169289),(1599,463906499438460975),(1600,463901001544548359),(1601,2089231806845254059076751080964100),(1602,468430992672694351),(1603,9408663734191960457385),(1604,1148538315999994054),(1605,5172564151737207253092909745405990),(1606,1148554810150936802),(1607,563017030878896181),(1608,1076486768202145926),(1609,123709890928846),(1610,436900845800652817),(1611,436900845800595473),(1612,727939573918184966781059522583),(1613,53332622876737),(1614,571992890830938144),(1615,100616454529047),(1616,104465885880343),(1617,1035950524204638342),(1618,905307647540011140),(1619,8523368657784315240595),(1620,7969898762884168753285),(1621,122601385640006),(1622,9335065929974743072916),(1623,6752183940748978012199),(1624,569520428118590078569229238409),(1625,13154680941),(1626,7969817696441138839687),(1627,8191327264458147291289),(1628,131404995559591),(1629,7969808679346279424133),(1630,7969961822626344386713),(1631,1035950523265114246),(1632,569517707998579934010404946054),(1633,69521204589670402100478086),(1634,8486475169636828758163),(1635,508963389319012425),(1636,572019281996005438),(1637,7969961801733610020999),(1638,1035937876733272169),(1639,972865490711117959),(1640,7969880755084138324101),(1641,1148524020133937302),(1642,55313890842610679671480414),(1643,453117490250211826354417614911),(1644,132506319233197),(1645,8855193826645483528232),(1646,1121527164602957921),(1647,15839584420),(1648,15839584452),(1649,117110136520837),(1650,972895731307823254),(1651,990909029500231833),(1652,1121517267790143636),(1653,127006882062471),(1654,8486358058452854882472),(1655,19647295310230786880356356),(1656,136905171460193),(1657,572024230469419087),(1658,1842020078028251140),(1659,232759931426677612220204130308),(1660,161084493905996),(1661,990910679573217349),(1662,120960709206217),(1663,16711868617),(1664,1013430876733251732),(1665,1035925232349929606),(1666,7969961830873688367239),(1667,563003285842878496),(1668,563000535318634528),(1669,6376087637),(1670,137454457340082),(1671,990910679573217413),(1672,53332488618009),(1673,887312492832915590),(1674,6509764630),(1675,53330676228118),(1676,66498779337639292866560134),(1677,572010484829167681),(1678,1144051208039677976),(1679,1148544913740783817),(1680,103366241099924),(1681,1067452079008948356),(1682,7933005268139210096788),(1683,8523368657784315347080),(1684,2140029502325107499012),(1685,127007888842916),(1686,129756667912356),(1687,1139548159443837116),(1688,972895731106570390),(1689,972894631594926228),(1690,436884902143926289),(1691,572025878461554743),(1692,549493036112338997),(1693,8302007727800557535380),(1694,999917878962176135),(1695,8191327264457945718919),(1696,139104396001444),(1697,972895731106242695),(1698,129757540425929),(1699,4686035998007800373303),(1700,4362526773),(1701,1139528917520589001),(1702,7969961826475842797703),(1703,1130525566757953671),(1704,35738289143833),(1705,972894630990479507),(1706,572025879736934462),(1707,8302007728900203028615),(1708,15503753380),(1709,571992890830938160),(1710,8191327264458146988164),(1711,1085485721992159433),(1712,65289669010057028514816133),(1713,571992890495352854),(1714,571992890495377430),(1715,4169459613796873543697),(1716,999919528296767623),(1717,4169459613797343305769),(1718,1040449724912705683),(1719,76473745587105729365844137),(1720,129757875970249),(1721,53330676531260),(1722,569519521424225367597751271558),(1723,869298644213735593),(1724,999919528296767638),(1725,986407080079573087),(1726,15839420612),(1727,950367285595668612),(1728,127005875380399),(1729,1040432130579267720),(1730,117111478493331),(1731,7969898751338826875015),(1732,7969898763983680381063),(1733,105007723020336),(1734,752158319288533062),(1735,1148524020133838998),(1736,7969930299079092674713),(1737,9335065929974743187652),(1738,1040432131183288470),(1739,959366238378950809),(1740,972885831676248197),(1741,7969961814377993674887),(1742,1144037465621381325),(1743,8302025743848535490655),(1744,1040455772025577607),(1745,846777347407716521),(1746,16711753752),(1747,869295345343234198),(1748,16980123774),(1749,100617462030484),(1750,423386197419933718),(1751,1144046262788145329),(1752,139100369002632),(1753,72241804197143180798927044),(1754,123705863905296),(1755,38386715538020300621275180),(1756,76471568704654251964833942),(1757,127006882062505),(1758,37783433377475084505653318),(1759,83569393803297),(1760,563003285440069692),(1761,110016271317448633482649637),(1762,123709689569481),(1763,1080990362527146057),(1764,423386197889835033),(1765,69827377766453),(1766,563017029805056045),(1767,7859218291844841676948),(1768,139103388934313),(1769,127008023060646),(1770,8855405520568055570473),(1771,8302034750497363517593),(1772,391858252256043027),(1773,563000534513369133),(1774,391858251249369095),(1775,12027736547755672788998),(1776,4685909891720541560857),(1777,15838257189),(1778,1139516820879220905),(1779,3006791),(1780,22542136057873),(1781,65289927183388373549236359),(1782,116010624778388),(1783,139103388999853),(1784,118211795820692),(1785,959372835650085017),(1786,9335178530961012203570),(1787,76473781971626089083576337),(1788,4021858626415561875526),(1789,1004372544080191591),(1790,4686036006804967399511),(1791,572025879535558743),(1792,68725986951200),(1793,106115422920873),(1794,1677860872),(1795,591805162583386717836973244550),(1796,1085494518957334694),(1797,6235720156976914792583),(1798,990909030104375444),(1799,423386197419933721),(1800,1148554810352263394),(1801,869295345276100774),(1802,436899746289295377),(1803,508960089911697440),(1804,896286151345365074),(1805,1139521218791415961),(1806,4685909891720273322016),(1807,114905475432480),(1808,69822476669742844266422359),(1809,7969754636150751002757),(1810,1139534415213011092),(1811,65289115526652428863848584),(1812,563012080190726176),(1813,3837386660635610390535),(1814,4362280982),(1815,2990417),(1816,117110136447123),(1817,40134926082070),(1818,391853303446970393),(1819,47833453633555),(1820,463918595274121235),(1821,33539064520742),(1822,4058752127208774099017),(1823,47832447000584),(1824,1148557008368713906),(1825,6644531285),(1826,10846928735012546469897),(1827,423386199231766547),(1828,824251651548455047),(1829,116560313360519),(1830,31133160660864922755940356),(1831,4649011904371877331020),(1832,999919528229519510),(1833,47832447107091),(1834,563017029335531597),(1835,13503584176538181550119),(1836,139100369002649),(1837,7969961813278951940243),(1838,8301994206003069091976),(1839,8818336396986193051784),(1840,959366237439295621),(1841,9664471073),(1842,139652338819167),(1843,9408879917969928716454),(1844,1080973868241920017),(1845,309519165997522238921828179974),(1846,508963937866604583),(1847,572019281391935567),(1848,1139534415213011140),(1849,307043285955930541509908742220),(1850,999917878961823879),(1851,999917878961578119),(1852,69826371084375),(1853,572017629976780822),(1854,30830486416546749686530052),(1855,38386900045993434027507756),(1856,4027015221),(1857,1022438075987951764),(1858,53332622811168),(1859,869295345343234214),(1860,1071983717189468310),(1861,30829305680793252013326340),(1862,1144037465621504206),(1863,7896165820435117293640),(1864,130857387352233),(1865,17531416839961858464342022),(1866,8338883194402104443012),(1867,4169459613798484222000),(1868,14905261978522136944672),(1869,3837359664329499680836),(1870,68725987065921),(1871,4058752127205888016406),(1872,4058752127205888040982),(1873,572013781216305199),(1874,999917878961954963),(1875,905316443633033350),(1876,968389931113570457),(1877,8191327264458348617881),(1878,129755526832261),(1879,4686022496006420889679),(1880,4686022496006420889647),(1881,1040455773166289031),(1882,1783478785128718412),(1883,13503521126143398363185),(1884,1148518521837527190),(1885,855784546058444950),(1886,68725181481013),(1887,99517748945029),(1888,9408965508355497320620),(1889,130305819279501),(1890,27203967239142594794635270),(1891,990909029500002437),(1892,1071983720074371111),(1893,391847256133115929),(1894,9371909829592087273534),(1895,963883583378350217),(1896,7969952814327443906713),(1897,130857387704455),(1898,30830929165428868883472390),(1899,459421593857802316),(1900,968374537145335961),(1901,972865490711109768),(1902,463904850171043881),(1903,53332018855968),(1904,53332018855953),(1905,53332488618001),(1906,29017540449518823783596048),(1907,37783101318059662709833774),(1908,3837386668332997222408),(1909,4685972946511357853718),(1910,8301994206003068993669),(1911,7969952794534355206277),(1912,3837386685927331012676),(1913,38387564205356127328329801),(1914,130857387212871),(1915,3210048751038498021398),(1916,549493036447842323),(1917,1787996129121157170),(1918,423386199232012307),(1919,7969961830870668173448),(1920,7969961814378463568008),(1921,28715308994614063085436932),(1922,572008833883758630),(1923,391851654649405465),(1924,9335065929974877429893),(1925,8191327264456335212694),(1926,252558206272996199300352745478),(1927,38387232159450402621153321),(1928,4685936917166730846270),(1929,31131795439656287464644612),(1930,563003285440045109),(1931,436884902143983641),(1932,38387232159441056772317225),(1933,1010197458956893768208167018518),(1934,824256599484260375),(1935,68726725238869),(1936,968378385771577497),(1937,1004372540053184550),(1938,3837251556495415607321),(1939,1035941177416278183),(1940,279808000370424894123485380652),(1941,69827377856572),(1942,4685981954812271992864),(1943,4686036006804967137335),(1944,162179173105668),(1945,2576175538225075449395465706487852),(1946,4685981954812607651913),(1947,7969714099905612619911),(1948,139104394936384),(1949,17531453733450004876681220),(1950,810742502202318997),(1951,30238717452307),(1952,68723436593188),(1953,34088820334630),(1954,572024229798355023),(1955,3099395315889243996164),(1956,314465485176787228646323568644),(1957,25993897608793307228454916),(1958,3837359658831538552840),(1959,69826370871355),(1960,4685981953163004616783),(1961,68010268698601747599925408),(1962,6815127335798129937043953392230409),(1963,3837283095438514528281),(1964,3837206520499544596488),(1965,143617668984422448746939432964),(1966,508942496182009897),(1967,860249655597301801),(1968,68726725271643),(1969,15053106176229332729888),(1970,68726724976693),(1971,14610393325660497461292),(1972,27203708975711765798461486),(1973,963883583378350231),(1974,4169459613797343174701),(1975,508967238012370989),(1976,13221158997),(1977,68725987065881),(1978,12483657775),(1979,14905478154053231190060),(1980,436895898468458528),(1981,391843405828792327),(1982,30829748429675369062522886),(1983,105007723020320),(1984,1121522759509000256),(1985,4612235519711716900941),(1986,1819524072808636460),(1987,38387564232378275183771710),(1988,572025878663061566),(1989,8117540287059636330629),(1990,76170665541434588003737769),(1991,91813382119446),(1992,270245118056210477),(1993,292763115588943889),(1994,554003234286264358),(1995,4685981958661636603942),(1996,14647106637931078631428),(1997,468430992672546863),(1998,7969952790685863182469),(1999,50583239729157),(2000,7969898772232432918537),(2001,4169432579004164341805),(2002,7933005268139679883414),(2003,53332018733109),(2004,10773146266165894774788),(2005,47831507476487),(2006,807168341448865030987638505513),(2007,4169432591651031146543),(2008,508963938873499696),(2009,1139516820811415606),(2010,35737685041193),(2011,15089828495700107870212),(2012,140203907670182),(2013,572025878461669447),(2014,572025877991931983),(2015,40136536825881),(2016,6612318099878378303702498200322054),(2017,132506319167657),(2018,37783470270965980770811950),(2019,132504305901737),(2020,727940178934492589958258294790),(2021,3837138962656105013265),(2022,22541666271239),(2023,139095737892928),(2024,106115020234921),(2025,309519165997553764118347333678),(2026,77077913330979720920457388),(2027,68726724984891),(2028,727940178971584252433408524311),(2029,436896996973273113),(2030,6980034645),(2031,69825297096763),(2032,563009333223759925),(2033,12953026656),(2034,572024230267854903),(2035,140203907670214),(2036,2804224892711754342406),(2037,4685981960860659482665),(2038,307043285919005528165165137964),(2039,4685936904520669257750),(2040,4362510372),(2041,572024227046481959),(2042,51130847756321),(2043,11732629165626513375286),(2044,2292169807571370176393482675994628),(2045,17114833008),(2046,8892344072204908544196),(2047,508966138500735024),(2048,67623992074276),(2049,76171182090807096301387908),(2050,4021858607171692167176),(2051,132504910110884),(2052,1819489987679658030),(2053,314454301432251563378183651334),(2054,100617462005910),(2055,139104396042404),(2056,139104395755684),(2057,35738289135648),(2058,3136315827283694764036),(2059,30240126869509),(2060,17113776240),(2061,563000536124137532),(2062,8322285632),(2063,15100510272),(2064,68726725247027),(2065,1144053406526062688),(2066,139096677417024),(2067,17114832960),(2068,1139528359979245632),(2069,45944494316609227370790936),(2070,3557138473),(2071,16979329088),(2072,3837314620635906121735),(2073,37480722203630075017469996),(2074,103366375415977),(2075,17114603644),(2076,314456417347615325953523523590),(2077,562985691710447648),(2078,127006747828393),(2079,981896882443313287),(2080,787363113913812902760973451300),(2081,132503634845865),(2082,47834460512281),(2083,72846303991423745291264150),(2084,1148541612923519040),(2085,1148524020066385974),(2086,2576014589999930154452790685089798),(2087,68726725025845),(2088,4685981960860726730799),(2089,15033098325),(2090,6752310040984895799319),(2091,40133852315655),(2092,7305734904835362857031),(2093,1040432130579153043),(2094,1040432131384615062),(2095,508942495712141344),(2096,127004733988935),(2097,508942495577800721),(2098,10847144917140509089798),(2099,1013416029232005144),(2100,67706967156864590407270454),(2101,77077839584549018143350918),(2102,106115020169352),(2103,6494042136800291659911),(2104,382838957232398341),(2105,4686035998007666155573),(2106,83568722632727),(2107,572024230469156911),(2108,9408879909723121696918),(2109,1148544910854791318),(2110,896316943107244164),(2111,1035927981732978822),(2112,8486322021958314688646),(2113,9371508992730026483767),(2114,4685936918815998386249),(2115,38387564205356126590017558),(2116,37782363340203724858834988),(2117,4648867771589668995111),(2118,508960090381033489),(2119,936859236565573641),(2120,255033179546521786635035754500),(2121,572019281995980887),(2122,10773191302162571132932),(2123,38385793133245025526792196),(2124,131406270963916),(2125,32988905676805),(2126,16980582496),(2127,16711688288),(2128,453124441942654536740139360338),(2129,139101174472756),(2130,53329065615377),(2131,3800452665381587591190),(2132,15503769639),(2133,15502729255),(2134,2292169807570558582705734958514182),(2135,12684009508),(2136,270245117787709446),(2137,1040432130444902532),(2138,122604070223934),(2139,124258304303237),(2140,8855337967673156640840),(2141,131952670613609),(2142,869296994006646920),(2143,4575283472122811891756),(2144,184665178586136583),(2145,8855193843688987762712),(2146,75264155175732809044598825),(2147,1139543212379513001),(2148,1139537712271237289),(2149,572019281996046430),(2150,25692699257127271980384260),(2151,127007083274373),(2152,5704925261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613732,get4 s2613732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1952869c39306b1 0x17450750d58d86 0x43662f88e96a1af 0x115c1e950db84a6) (w 0x437e1239008a1bb 0x3ca2870c6331625 0x5941b14f298c2a 0x43960b9829aa1c7)) (q (w 0x176a873c05d03a9 0x108476150e98776 0x2c0e2788b029d87 0x3aaa728c5871ca1) (w 0xa2c75f4eab89de 0x3c262748f089d7f 0x2d8277fc4ef1dfd 0x17a47744b618bc2))) (q (q (w 0x27260f789c89dd3 0x41524ebc19f13ad 0x109c7a850558566 0x3fa601c8fe89ea3) (w 0x415275ec3091d79 0x2c2c67550558d7a 0x43b60aa88e2a1d7 0x26d2877c3830801)) (q (w 0x43c622b89b580ce 0x1952879c14b0955 0x94c41250bfa17e 0x17c42f588b0a1eb) (w 0x208468d80cca1ef 0xfaa87ccaa30de2 0x60c6a050fb875e 0x43fe0358128a1fb)))) (q (q (q (w 0x3daa880c6750d75 0x3a446dd90470882 0x3ae60288eb89ed7 0x39f2823d0f9104d) (w 0x194287cc6190c26 0x379c3105103840a 0xf4c87883d49bcf 0x17940e850f18be2)) (q (w 0x368e4e18da2a20b 0x4f2883c177053d 0x57464e510992de 0x44360cd82bea217) (w 0x443e093805707d5 0x444638b8eb50b39 0x32362d886311919 0x24a2889c19b1045))) (q (q (w 0x17a445349299386 0x17a440451159072 0x17a441e51178ff6 0x17a445b51198bc2) (w 0x336c85c511b9086 0xd4c5314cdb9706 0x3c144ed86caa173 0x100288ec57113aa)) (q (w 0xf6c51d511f924a 0xbec367895c87b7 0x28ee85d80048d9f 0xdcc0b386dd115d) (w 0x180c24485b10b6e 0x59c36e911a82cf 0x16da0b3d047000a 0x448630185b11ee2))))) (q (q (q (q (w 0x4452891c67d0591 0x59c00291211a36 0x28ec37a9047019a 0x2a543bd4167a08e) (w 0x2c4c2ed823b072a 0x3a51dc5b1036a 0xc8c3654a95876a 0x177433e8611059e)) (q (w 0x13341ca80f30bb6 0x3daa68dc57113aa 0x414a28ac96f0a2a 0xa441bd50538dea) (w 0x6c41a482c70cfa 0x448611d851ea22b 0x208a892d0531049 0x2142892d1250bc2))) (q (q (w 0x147a893c8530bc2 0x16c46e88a3b222a 0x14892816720a6 0xbb414e451fa08e) (w 0x3342d886ce9477 0x178441246cf902a 0x449c6a488c8a24b 0x147c82980050d9e)) (q (w 0x40f2066d047019a 0x1b3e0b380cd1ee2 0x3dc640580951109 0x22148228e1b1015) (w 0x44a6066905302ce 0x220c8228e1b1011 0x147c46491290bc2 0x1b3c6e38167019a)))) (q (q (q (w 0x3368239053000a 0x59e44285e11105 0x48a28fc283053d 0x3ec09146cf81ee) (w 0x377c28e84ca9c37 0x43e228ec78b0f1e 0x1bc441c4ddf8922 0xdc0d35045907e)) (q (w 0x1ad40158ce8a08f 0xe1c4cf85b706b2 0x414e066881c99d3 0x2882894c5b119d2) (w 0x206c1298a112156 0x427489486ef104a 0xd640158caca253 0x16c41c3899f09fa))) (q (q (w 0x44a68948826a257 0x58c26284af0b41 0x1bbc41e845d0db6 0x20d48228ce91066) (w 0x16c40669129107e 0x1b842574ce98ff2 0x209c6748a9ea08b 0x2afc01584c2953f)) (q (w 0x7341504ce98722 0x44a617d81cd86c6 0x2e62888c4592221 0x132c896c48f0e42) (w 0x44be2d084511cfa 0x114473e912d13a9 0x275273ec5710b42 0x11341e78cf7091e)))))) (q (q (q (q (q (w 0x44a440a512d80ca 0x44a640981291032 0x168c2b891111805 0x3ad489751118b3a) (w 0x38742d0512f8e2e 0x1c842b883f92263 0x44ce60185390a92 0x44448998549225d)) (q (w 0x4a4091806301ee 0x17043518a7b1f56 0x3fdc3625111869e 0xa7c7ef866b0e32) (w 0x147400a87770542 0x168401a84511cfa 0x4a4091859d1d0a 0x20f442186cf143a))) (q (q (w 0x1b84888882d208a 0x1314894834f0dee 0x3f7c85647778b82 0x102c1bf482d8542) (w 0x2e6273ecf351716 0x3f062cd8fc1091e 0x194c3958fdf0f95 0x3f042cc895f0cae)) (q (w 0x1c8438b87870f7a 0x194e2b887130e22 0x33d432987831cf9 0x47c416817302ee) (w 0x15c406686a301ee 0x1bc0318dde8ca7 0x49426684d11232 0x20944158e650ca6)))) (q (q (q (w 0x1b847d588152176 0x17042628a850dee 0x1fe44098777153e 0x3e1461683608ca7) (w 0x3ed40e6871d05da 0x425c1b041cd9e72 0x1dde7da882504a6 0x1c2c3bb912b10d5)) (q (w 0x207400c86bd039a 0x29ec0318683019a 0x6609480fb01ee 0x7361ae90df06c1) (w 0x6440947779f0a 0x48c40a8a9f0ca6 0x1f2c19190768033 0xa447ba81a68f07))) (q (q (w 0xb34165874d15f2 0x7540bb81910e26 0x42ec412825303ae 0x170441086df0dea) (w 0x377e0bb8fc8905b 0x3eac329882d1031 0x3cc00c811f01ee 0x206a416c815153e)) (q (w 0x414c03788212256 0x204c41681250ca6 0x2a7e0aa8858905b 0x208200cc019105a) (w 0x7e432b46538ca6 0x1a43ef482d8406 0x194a73ec1291026 0x663fc80190df2))))) (q (q (q (q (w 0x194e0d8907b0e29 0x1c560a080511225 0x7d27e0cdaf03bd 0x113467b4ff7845e) (w 0x38b478e835ca08b 0xa7413e8f1d82aa 0x90463e505385f6 0x3e1263ec3630252)) (q (w 0x6c48295097849e 0x16c40c28abea15b 0x42b68568814a1bf 0x18442ee88e11525) (w 0x19a41a286c50646 0x3f02549c5711a36 0xa7c48981710882 0x6c413e867d11c2))) (q (q (w 0x2cfc75381409a37 0x346e33e82931a36 0x20627e0d1211d21 0xd82856c019215a) (w 0xc8c17782ff1eee 0x3cc0aa82cf1e3a 0xbfc3af4f1d9c5a 0x425c1b14f7785de)) (q (w 0x1a3c291509786ba 0x1d7a291c575091e 0x492888c2f3060a 0x78c02b8d1b164e) (w 0x6c437b86e11c26 0x213c5498856964f 0x1be40d884c5164e 0x6600c90ad0dc2)))) (q (q (q (w 0x1ddc84b81e72011 0x1fe400c88168eef 0x177c33e82c68033 0xd141ca86110646) (w 0x213e26684d11232 0xd143088b230995 0x3bd47834b238d96 0x3e3c07e8e7b0c22)) (q (w 0xb4c7be4b2781fa 0x235c1108f7b03fe 0x89c76582bf1c7e 0x246268dc0fd04fe) (w 0x28546d689db93b6 0x89c60b8d1a9c27 0x38fc40a80fd04fe 0xd8a00cc0190b82))) (q (q (w 0x305e17c82a103f2 0x384e2b880fd1c25 0x8aa00cc0190ff1 0xd1488e4e7b9cda) (w 0xfc2684ef58ae2 0x193a7bdc101057e 0x11042004f8f8bda 0x294c1c685db0bb2)) (q (w 0x19dc34c86970982 0x184448d46998b62 0x246e6dd8e91072a 0xd72856cb651025) (w 0x144166511d82c6 0x430607d90c0a243 0x3a894c32b1de9 0x3684007512b967e))))))) (q (q (q (q (q (q (w 0x2b7e1148adea25f 0x1332899c67b0d61 0x44de2ba9135891e 0x195c32a85fd1ecd) (w 0x1cae3c9872b08ae 0x2fca77ec4911df9 0x2fce74285a1175a 0x1b2c0c8906113a9)) (q (w 0xcac2b88995068a 0xcc40c989e29ecf 0x3ed481c835aa0c3 0x6c44b786c0a073) (w 0x209412988128d83 0x6e4167832306b6 0xa7413e800f021a 0x39c360913985f6))) (q (q (w 0x16aa360c01901c2 0x177c2258975088a 0x4dc02b804707b2 0x130c1b9810d0372) (w 0x224007513b8a02 0xd740a8813f227b 0x6c41638cb50646 0x94c12b87e0a27f)) (q (w 0x5ac8568a9084af 0x44ec4b847e182a2 0x125c2618cdb0fc2 0x19ec24c82fb227e) (w 0x25c61e385010cfe 0x3c0dc8d8b059d 0x22e441f825312de 0xbec89f89710722)))) (q (q (q (w 0x12f4261867f0932 0x416a4b8c55f0a02 0x25c44104d8b8212 0x206a4b8c6c10032) (w 0x416e086800f1d8e 0x4da856c4992271 0x44fc85680230fc2 0x32b42af801920b6)) (q (w 0xbec5bd84990cfe 0x3344b889070d82 0x208423488210032 0x2be413d4137902a) (w 0x1b067e082c684f7 0x1b2438c86871be9 0x25c66a48816920f 0x54441290631b69))) (q (q (w 0x4de09b897095f3 0x11a2208c4112131 0x1d8209bc815026e 0x1afc77e8f1b0442) (w 0x402c24880ff1ca6 0x89c46b81ff04fe 0x2f060808bc09beb 0xa226fac27f1bea)) (q (w 0x1afc0cc84c70e3a 0x38ec6118fdf057a 0x89c0bb8df5065e 0x4dc41044c784fe) (w 0x4de84e88210dea 0x25e26fad12910c9 0x35f630183871afa 0x3c6e2ad84970975))))) (q (q (q (q (w 0x443282dc305066d 0x19b4265506384fe 0x1f7c22f881aa133 0x42b60be82a8a13b) (w 0x44360f781f10699 0x275289cc2fb10b1 0x3a4155513b8ce2 0x1f263a787c8a27f)) (q (w 0x2b1a1c0c5050701 0xe6c56351418336 0xeec2ef51438336 0x59a1ddc635036e) (w 0x33c07641679b8e 0x451e03687eca28b 0x43dc44285e51105 0x4526197875ea1ef))) (q (q (w 0x3a628a5c1571011 0x15242d14e999eee 0xd828a7c455229b 0x3a6419491518486) (w 0x1a3c4628aac9d33 0xc9c8094aad891e 0x2f5c02f8720a027 0x4a43678e1b07f2)) (q (w 0x15c42d08e85175a 0x454e0ab87f89c37 0x34d41b18f9b1eed 0x5743c78bd704a2) (w 0x10b46f383a69a6b 0xaec4ea85c9044a 0x4041a286cb0e32 0x379e2b889690656)))) (q (q (q (w 0x2f5c49b82ff0499 0x3a145d68e1d049b 0x45562b88bfd0b42 0x41328a8c32d22a1) (w 0x9fc5e08efd065e 0x2f045fd900aa09b 0x9fc77e904d0536 0x2fee82381d09783)) (q (w 0x1f72823c15711c5 0x2d641f4504d82b6 0x1414048848716b3 0x39e43c751578702) (w 0x45661b190970c92 0x3a8adc2290ca1 0x14140b4915d9b12 0x132a8afcd851d8e))) (q (q (w 0x19c447587cb007a 0x195c14e902d043e 0xfa22ccc5990c9e 0x457c3fc51618122) (w 0x457e40b881b0fbe 0x332457b82dd0665 0x38860da8e2085bb 0xa745d0866b19e5)) (q (w 0x15242cc8539205a 0x40fc00745998ae2 0x455c7638f1b07d2 0x2444048c0911b0a) (w 0x33ce4358387019a 0x428657b86692141 0x455e57b86691189 0x3b4689f85051da1)))))) (q (q (q (q (q (w 0x458e1c385050975 0xcf407190b3058d 0x15c42638bc0a167 0x2f060cd8f96898f) (w 0x1e7c3c78aad08cd 0x16847428f851c3a 0xd8c124825106ba 0x38743c74aad8ae2)) (q (w 0x3e142d08e85175a 0x15c41b1835d0492 0x40fe81f83e8a2cb 0x2461c385050121) (w 0xc3a8b3c2291865 0x1dc21b2c3651c42 0x38861b1835d049e 0x3c5a896d12d0251))) (q (q (w 0x45568aa832d179e 0x45a674285a1225a 0x190436e8843095e 0x1aea8b5c15d098a) (w 0x3c5c1758f7715be 0x53256fc15d06c6 0x24ba009c1290026 0x2b7c175878f08b2)) (q (w 0xb220a6c15d06c6 0x45328b6c27d01e6 0x42945eb514d88b2 0x3a142d08e1d225a) (w 0x38762b88157175a 0x1314896c6e11cc9 0x45c603b8134a2df 0x38766018e1d1015)))) (q (q (q (w 0x3dea7dbcefd1f6d 0x3bf43908fb711d6 0x11642a4859a9f6f 0x2fac67a8122a2e7) (w 0x45348bbc3f922eb 0x45ee408917982ae 0x45ec37091790ffd 0x30f28bcc6a31806)) (q (w 0x44c417f9151175a 0x30f60ae857122ca 0x2ab60ae82fb1559 0xd84193832d0499) (w 0x2eb42d08bd704a2 0x44c2126c1630ae2 0x9241b151658ae2 0x574742517b85fe))) (q (q (w 0x14e40a6517d8ae2 0x88416e517f8a66 0xd6216ecf971992 0xd661c38ce71d8e) (w 0x18828c0c6f71031 0xd148c1c6c50452 0x1fc5ac51858cd2 0x2d6625d800f090e)) (q (w 0x24644580910fed 0xb72679ccf30fc9 0x11443b787751782 0x461e2ce85390b42) (w 0xdc45c882d10665 0x19a41a283210646 0x133401e8ed485a3 0xd9416843218996))))) (q (q (q (q (w 0x220c0b484c710b6 0x118c50e87e71092 0x45c468c42d18b42 0xb440b4831501d2) (w 0x134407991630fce 0x121c36286491f5a 0x1e1c8c383210cd2 0x2443b7876d0eea)) (q (w 0x118c2288cf30dc2 0x14e42258825143a 0x2462ce85a10a66 0x283c1e9806706fd) (w 0x79c5d042d188ba 0xb441cd80730c4a 0x1d743b6877d0f8e 0x1c2a039c45d1ce6))) (q (q (w 0x1644341916f204e 0x14e48bc40918122 0xae43fe43338b3a 0x640b888cd03a2) (w 0x45dc40088091a56 0x19247d684d101e6 0x19a41a286c50646 0x461c3b683210f0e)) (q (w 0x14e422e84510666 0x1a8c2ce85a11c3a 0x15ac8bc43218122 0x24419085710ade) (w 0xc8652085a08123 0x24640991810121 0x3a14199c4c52051 0x1ad41ac40918122)))) (q (q (q (w 0x20ec1c385b10b6e 0x35c4439435999b6 0xd9637b860310d6 0x131e5ed828b2165) (w 0x37bc2638e1310c9 0x648618315216e 0x21d441d83590b62 0x17cc601836519b6)) (q (w 0x204c04885ef0bd2 0xa7439c40918d46 0xe5c2658b3b0ce2 0x45cc29c814b00e6) (w 0x1a8c22e859b0a66 0x92c6db44c7819a 0x2e2c00d81d71f92 0x12441a2872100ce))) (q (q (w 0x1e3c3a983f922ae 0x75c15c87588c4b 0x19c5c5801b0e7e 0x189426683f91f6e) (w 0x52c2cc473f886e 0x1d6607488148b33 0x2e2c02b8599026a 0x1cfc081800306fe)) (q (w 0xe7431284cd01e6 0x1dbc3be873705a2 0x1a8c8b985390eba 0x166c08e8151019a) (w 0x28aa168c43708ba 0x195c0eb859986e6 0x189612a806d169e 0x2440a482d1098d)))))))) (q (q (q (q (q (q (q (w 0x1b8473286e11026 0x1f348c242d1898a 0xb4440c44c78f1e 0x121c67d83d485a3) (w 0x24239fc8c50736 0x2062168c2d122a6 0x444414e4a2b8292 0x2d043c78229102a)) (q (w 0x123c73783450d8a 0x45cc3388669090e 0x35fa520c505070e 0xe1c763916319ce) (w 0x112c8b087de969f 0xe545a785330b36 0xe1c2828a410996 0xb445158da91036))) (q (q (w 0x1314896809102b6 0x24604891531032 0x21d2168c6f72175 0x17bc2f485f306ca) (w 0x24604882d11062 0x3fea168c1970c45 0x3f642684365943a 0x2906462839b0cda)) (q (w 0xd944098c3d1055 0x20921b2d14f0122 0x1a8c36e881300e6 0x15bc2b8914f019a) (w 0xd9473283650ad6 0x14e42ce4073898a 0x2e848ad43658ad6 0xbfc1778761169f)))) (q (q (q (w 0x2e745cc845106c2 0x33ce74285a104a6 0x221461e86dd1115 0xd943518e8519e6) (w 0x1ce039881a99f7 0x2d6268ccca507d1 0x1684299844b1d8e 0x361428283870b3a)) (q (w 0x305c12187ca96b3 0x214c01982fb1522 0x36147638ce7001e 0x5c47f8873899cf) (w 0xd3c38590111afa 0x3dda6b8c505070e 0x1e3c1b082ff169e 0x2d3e4098253173a))) (q (q (w 0x15bc6b88ffb229a 0xd940398b590ae2 0x164434180cd0d46 0x2fac67b40738122) (w 0x221441e880b089a 0x36a68b587fa9ae3 0x20445f5904519f5 0x35c436e8da9187a)) (q (w 0x33ee74285a106ca 0x16c445b8bed1a69 0x36a42db8c3d0b5a 0xe1c41286dd0c06) (w 0x16847428cfb078e 0x30f6048836500e6 0x2fac1fc8cf5024d 0x204467dd14f00de))))) (q (q (q (q (w 0xd9436e8da91116 0x202a69ac56f0ae2 0x34d4442883d19f6 0x45da67dc56f06ca) (w 0x13248874d358ade 0xb442e74d71872a 0x45d43e78d710b96 0x34d42a485a30896)) (q (w 0x16dc2d685b1116e 0x1b743018da91022 0x33ec2b7857106ca 0x30f467d8387104a) (w 0x38b2168c09100e6 0x447416d801319ea 0x91c1278f77126e 0x1fec5cc878f15be))) (q (q (w 0x1674299914d06ca 0x1a8c67985a108a2 0x15bc5a7401386ca 0x453438586950026) (w 0x1a8c1b282d10c82 0x2441a785910d06 0x574048401380e6 0x25bc1a540138026)) (q (w 0x24cc424885b0722 0x16c45568de70b6e 0x17cc1a78ccd1116 0x190404880cd16b2) (w 0x4c40986030dba 0x206a039c09102ba 0x44641ac42d18be6 0x242039c01300e6)))) (q (q (q (w 0x93216dc0731b52 0x222c126d17d22ca 0x93440443599002 0xe1c2db85b12236) (w 0x5742f985e906b2 0x1cc009809105b6 0x93630186dd0c82 0x268434082a51c19)) (q (w 0x1ac42db8d1f0d6a 0x1a542d88d2b0032 0x336c385883b070e 0x1a0c039824d2232) (w 0x4c048834f0b22 0x16c46a2888a80e7 0x180c257911b0be6 0x1cc2b890bb0dba))) (q (q (w 0x235a009c4c50026 0x11742cd80738296 0x14e45cc4091943a 0x40a126c5a10b3a) (w 0x23ac39b84cb007a 0xa743b786710506 0xb6e8b9814b0a72 0x1e4a1acc48f098d)) (q (w 0x19a4247874f1e8a 0x1f6a257c8c51482 0x2546e78d891db6 0x131e435891110b2) (w 0x1e3c710905f1eed 0x2b7e0ae8818955b 0x235c48383312221 0x1e3c37b8c03108e)))))) (q (q (q (q (q (w 0x3a1435186031cb2 0x14cc2d0844d143a 0x2094483c59d0a72 0x20525a7c013143a) (w 0x4c5a78e591a92 0x39e41828db6969f 0x300c30888d70d96 0x112c22a844d0cca)) (q (w 0x211c13a80730b36 0x180c72c86f70fca 0x57400986a30c82 0x20923f2cb4f02b6) (w 0x4c6f988150122 0x2d3c0ae88190fca 0x1f9669088148123 0x2fdc601891b10e5))) (q (q (w 0x21147b58850969f 0x96c4988f9096b3 0x2a441ae821d1d6e 0x29045a78b5905f6) (w 0x1de43aa876b0f8e 0x14e437b83f90eda 0x1674742844d08be 0x70c26286a30b42)) (q (w 0x1dae3208e59078e 0x4c3b5815d2301 0x3ae445e476b8122 0x246c6dd81411ba2) (w 0x1d5452088b10b62 0x113429c886507f2 0x16842ce8e85143a 0x5061e381c3098a)))) (q (q (q (w 0x19c4265839705b5 0x11742cd814b053a 0x14e66f9881485b7 0x3a46d5491b8026) (w 0xb6c48d8859108e 0x1dac0a0815d104a 0x246048811d0026 0x21ac48883871b21)) (q (w 0x14141f841418dee 0x3dc444282db870e 0x24440d476b823a 0xe1c2828d909237) (w 0x1684225891b1483 0x379c445491b8026 0x20525a7c6410dba 0x290440d4b5980e6))) (q (q (w 0x2d6461ec59b0896 0x4c48d8adf1be6 0x2d3c0a04b598122 0x2d3e0098a41019a) (w 0x334263811d22bd 0x131c2998c3c898f 0x246c0ae815102b6 0x246009809116b2)) (q (w 0x219442989351b55 0x39c8ae8816898f 0x141404a8dcf1db6 0x3fc7cc491b82a2) (w 0x2054074892881ff 0x1e3c7bb8e209253 0x24a410c914f16b3 0x1b747324c3d904a))))) (q (q (q (q (w 0xdfa666c091098a 0x33ce1eb83d3002e 0x13241cd8e57057d 0x1dfc3e38e7319e6) (w 0x15bc2b88eb50eda 0x208a67dc45d0ad6 0x13241cd82bf2152 0x168c20583d3072a)) (q (w 0x1a8c4128cfb08ba 0x24413f8ccd019a 0x396436e885699f7 0x348461e88189a43) (w 0x15c40098cfb0a72 0x30f6048856b0ade 0x2054494828b1391 0x1dfc75a49c9902e))) (q (q (w 0x33ee1e9840b19e6 0x168c67d839520b1 0x205c36e882508ba 0x30f40488013019a) (w 0x409a61ec09115ba 0x12446ec4cfb82ba 0x30f667d8c3c9a43 0x1c43938d210e25)) (q (w 0x2cbc1e983d7002e 0x19d42ef40718736 0x24461e8adc9a43 0x2346468884695bb) (w 0xbec2a4878f1c41 0x1b7422588250b46 0x15bc009881b1482 0x409c56e80910ad6)))) (q (q (q (w 0x1e3c8048e20987b 0x409c0ae8c3c9a6b 0x8648a68b58987b 0x2ab2494c929104a) (w 0x1b744944b59a29a 0x2442b5856f0026 0x399467d8c3d204e 0xd72494c091098a)) (q (w 0x24da61ec32305f6 0x4534123824f1d02 0x15ac2b78a9105f6 0x2448138ccd104a) (w 0x246e48d881a999b 0x4c48d8ccd1391 0x24a456e80910ad2 0x24626280911cca))) (q (q (w 0xe6c74580651c7d 0x2443fc491b807e 0x27268138fdb1253 0x20aa56ec5c91a35) (w 0x4c0e18add1232 0x69256ec0fd09a2 0x10b42e491850f92 0x4c0e1882b1232)) (q (w 0x3f4268803f099a 0xe9c3c587528f93 0x20ac7378af7034a 0xfc334891b0f92) (w 0x3bf426884cd0442 0x4c0e18dc91b5a 0x399449480fd1392 0xfaa3e4c9c9098a))))))) (q (q (q (q (q (q (w 0x321c4e1491b870e 0x40d44e4c28b0632 0x1b060d886c0990f 0x184c3b98e790ed9) (w 0x28ac228882b05ba 0x409c3e485a11d0a 0x24400c882305bb 0x33ee47c88c4999b)) (q (w 0x4a45eb805f1c99 0x3a9a5ebc3a106ca 0x24c48d4d458102 0x21a48b28e1a9b13) (w 0x48c07b8bd69b23 0x24a467d85a11d0a 0xa743bc893097af 0x9343248247223a))) (q (q (w 0x2f5c2d08a9105f6 0x205449488f90996 0x24400c8823199a 0x543da8fd891f3) (w 0x48c09484c919ea 0x15bc75a83f90e9e 0x24c68a687b58ad6 0x1ed2199c33311f1)) (q (w 0x1f2400981c30a92 0x1d9a3dac92911f2 0xa0c07d80b5002a 0x48c0948c17043a) (w 0xbec88e82a1053a 0x70c3da85a31522 0x24c449483330026 0x70c3e4892911f2)))) (q (q (q (w 0x6441188150026 0x1b8442c40918122 0x321c42c40b5990e 0x68c1ca85d08667) (w 0x1d5432482471236 0x16740e1824d22fe 0x24c2d084510896 0x287442d8df70fc6)) (q (w 0x48c07d8ffb0d2a 0x2443e486e10666 0x2d9a199c9290026 0x3cc1998b571b46) (w 0x24a400980910246 0x21a425791548667 0xccc16e8e850f92 0x12be49480130386))) (q (q (w 0x4474324c3231b71 0x5323aad03505d6 0x332473c83510d0e 0x4594309915915ee) (w 0x3cc3aa8869095e 0x167474281230a66 0x4c19982dd0b42 0x53604889290f92)) (q (w 0x1f6216ec7c9102d 0x2724526817d1486 0x24416e83338516 0x53473289290026) (w 0x1bdc458414d898a 0x3cc40c905d095f 0x12be25788728eab 0x6c4613884f10f5))))) (q (q (q (q (w 0x1f2405a8755095e 0x2d60488013029a 0xb0c0be8349058d 0x27243708a4d10e6) (w 0x21ca161c28b0386 0x4c048814d1bca 0x2d432082c30d82 0xa2c009814d0f92)) (q (w 0x290c82e40b58122 0x45a445b42c39162 0x1b7409180f320ba 0xccc38542c38586) (w 0x2d41a782c30c82 0x53449485910d06 0x2d6009809105ba 0xb7405a83331cc9))) (q (q (w 0x2444948013098a 0x2ffa048c92902ae 0x300205ac0910bc2 0x1daa0a6c0910bc2) (w 0x179c2f0880b1c3e 0xb7678d84008587 0x5041c3846d08ea 0x1bdc3ff891110d6)) (q (w 0x179c00980cd0586 0x2d40a641418122 0x21d436e887a816b 0x17840a08571016a) (w 0x6440440b58122 0xe1c54a83ec8283 0x437c28280951b0a 0x17b4009881b029b)))) (q (q (q (w 0x5040a488230122 0x17b44454333816a 0x17b40a6886a895f 0x15c448380128d83) (w 0xfbc8c28e188eab 0x21ac28e80950f9a 0x3a1422587551222 0x44c47bd85a10b3a)) (q (w 0x21d436e887b0ae2 0x21cc42c827f0d82 0x2d40a08333108e 0x2d60488013019a) (w 0x15c407e8add1b59 0x1bdc45e91271192 0x47400c80910bc2 0x2142199c6e1016a))) (q (q (w 0xccc28ec8631a36 0x47400c80130386 0x3fea05ac819016a 0x34d2199c0910bc2) (w 0x10042b7856b0806 0xfb478d84390b42 0x29041c3905f0896 0x59c4588505012a)) (q (w 0x244009886310a2 0x17b442d46c1816a 0x17b440d475590ca 0x53441280910ecf) (w 0x17b4424476b8026 0x1b023dac853029a 0xccc0a086dd0ed6 0x29045a7885a8667)))))) (q (q (q (q (q (w 0x1dae00985a10896 0x1dac2b88d4910d1 0x1dae04885e7016a 0x1dac4228de710ad) (w 0x2442f385e1016a 0x1ff46f388108ed7 0x22f42b882c28f93 0x17842f387c90ed6)) (q (w 0xccc05a80910026 0x16841e689468587 0x22dc2b88de70656 0xbec14d476b90c6) (w 0xd6426547c984fe 0x45942d08e85079a 0x1f24434885b0ae2 0x1dac0a68cdf02e2))) (q (q (w 0x2d404880130c06 0x190416181410666 0x215c894885086b3 0xccc05a8359108a) (w 0x37d445e43598586 0x3d9c0a6888a879b 0x216a3b5c01304fe 0xf342f6876b029a)) (q (w 0xccc05a80910026 0xb0c0a083590d82 0x5041ac86c10f6a 0x50604880130586) (w 0x19040a088e31b21 0xb0e36e80910bce 0x17841618fdb10c9 0x50408e80190a3a)))) (q (q (q (w 0x24400981c3016a 0x1ffc18a8b44816b 0x50672c818321fa 0x2004161c3872021) (w 0x179c0098e590306 0x1bdc43543338122 0x60c808838706b3 0xf3604885e70026)) (q (w 0x40441c389691115 0x179c00980fd0306 0x1b7419983cd0122 0x60c1614333816a) (w 0x4c2f3833310b6 0x4a161c0b50122 0x21ea199c0b50282 0xf364118e130dee))) (q (q (w 0xf3428ec6f710b1 0xcce16186dd0666 0x4c8638e591011 0x22da1e6c2c3016a) (w 0x431c07e86dd12d2 0x431c43146c18026 0xb0c19983cd0d82 0x267a161c0b50026)) (q (w 0xcce0c18315168a 0x17042f0816710ea 0x21cc1998166879b 0x432443a4333879a) (w 0x17b4864886a879b 0xccc0c18d2b079a 0x20242f0880a8667 0x208c8928090879b))))) (q (q (q (q (w 0x162c48e8db08d83 0x20023b5c80b0b17 0x162e3b585ed0b16 0xc4414688e70d01) (w 0x22f43dac69506f6 0x17b43da888a8f93 0x37bc2c58e130f92 0x40f42d890df1a56)) (q (w 0x24400981830d82 0x17b41c3885a8f93 0x1f244648865207a 0x24400980b50586) (w 0x2442f3881a816b 0x3c6c23684008587 0xe1c2828a410702 0x1f3637b87fe8f93))) (q (q (w 0xe1c2db867b0f92 0x4c30188230586 0x211a161c0b502ae 0x337c0b886f7044e) (w 0xb0c00981410c06 0x431c00c41418a3a 0x4c1618141023a 0x5040ae80b48283)) (q (w 0x100489983808283 0x290478d83ed0872 0xb0e1c38505012a 0x59c16181570799) (w 0x50405a80910026 0x12be25788bc8703 0x53428ec7671049 0xe0419980190ecf)))) (q (q (q (w 0xcce0a080910026 0xe060b382c30799 0x2d419981630ece 0x1d9e00980910282) (w 0x60c86f8d2b0b15 0x58c1c087670032 0x4c05a81410666 0x145400c40b58122)) (q (w 0x222a0a0d0df218e 0x2122199c8b70bce 0x410228ac8510bce 0x1de433281f90c22) (w 0x112c1208bcf1f0a 0xd8c1ae83f90f1e 0xd948b285a11d0a 0xd962b8815d05f6))) (q (q (w 0x1d9e40485e71001 0x145436e83650665 0x24630191810122 0x205228acff110ad) (w 0xd960b8851506ca 0x145633a90af0d75 0xe1c80886dd06c9 0x24630191810122)) (q (w 0x270c82181a903b9 0x2440c190350622 0x13140a080b50026 0x29ca048c0b50026) (w 0x305c150828301f6 0x50617d829d0246 0x5041b2d09b0251 0x244360414185f6))))))))) (q (q (q (q (q (q (q (q (w 0x1de61a48fc08d83 0x34ac0a681830031 0x643bc8948829b 0x5341e0805120ba) (w 0x36ec2d884411ba2 0x2d404886c11d22 0x208a009c4c50026 0xe6c5174091a286)) (q (w 0x5360098820816b 0x199c65746c18dea 0x2bcc71e85d101e6 0x184c1cd8b1710b2) (w 0x20c4439887510d6 0x336c00986f9204a 0x1db23bcc14d0d82 0x1d345b086550812))) (q (q (w 0xcac74981a3049e 0xec4728327065a 0x2bcc2e88e790cce 0x210c21b86131c7a) (w 0x23123e4c39b107a 0x19b4225816b1b3e 0x359c71e8d6b0fee 0x16dc33d8d929087)) (q (w 0xf241e985f706e6 0x12445f489b4908b 0x237439f866d091e 0x5ac2d58569118a) (w 0x112c22b84610fee 0x14044218615108a 0x3d1a39fc39b0abe 0x75c22b819d0036)))) (q (q (q (w 0x1bc05a8c0b1442 0x16aa421c39b1c72 0x1cfc408484582d6 0x33445e82531086) (w 0x1554063814e8e7f 0x1e9410282070206 0xfe43b78ba10e76 0x39e46b58409033a)) (q (w 0x2d844218af30ba2 0x209412984370c26 0xe6c3e4873f1e1e 0x336c00980cd0d46) (w 0x2cc0eb40c78dbe 0x814101846506c6 0x3d443b68ba10f3a 0x39e45b08d6b0812))) (q (q (w 0x222c059c61304a6 0x1b7c0638833110a 0x1b0466d80130d46 0x31e4118779029a) (w 0x75a081c66f1f35 0x1db4101879d1eaa 0x19542048f511742 0x53e3098e7916c2)) (q (w 0x81e1f8804707cd 0xa7481c83550e31 0x1f842d5856919ce 0x3c0198dc505f6) (w 0x202c49a88bd1d8e 0x340456c849909fa 0xa7408187ca86ab 0x3c17d803306b6))))) (q (q (q (q (w 0x40e7da88111d8e 0x16f435d820f1e79 0xa640818b610bee 0x40e12983872232) (w 0x2cc107c7391021 0x33435183550206 0x340488c83c70026 0x19dc27e83871e36)) (q (w 0x157c56c84990cf6 0x53c41540b388d2 0x1b7c059882504a6 0x4464409814d08d2) (w 0xf1c36080130d46 0x2d4a059c823018e 0x13242e540c7976a 0x3fbc78341038cce))) (q (q (w 0x391a0a7c0fd0656 0x5540a043558922 0x3ec1d18af28283 0x1196396814c8747) (w 0x155657982b90ba1 0x184c36386671c79 0x1cb6234814c8d83 0x39fc1e983770e39)) (q (w 0x15a42d5844b2012 0x9fc63f839b1e22 0xbe419586bf165e 0x23940818cc88d7f) (w 0x28ec35f88850c26 0x359413f8af9053a 0x93c32a41038656 0xec2d58e930896)))) (q (q (q (w 0x455c57985d10ad2 0xcb419388650c26 0x32842e846bf8736 0x1afc412861315e6) (w 0xc8c28081c30736 0x3cc09e46bf9036 0xdcc6c9848716a6 0x112c1eb83d300ae)) (q (w 0xe6c78885690b56 0x1afc40d85010abe 0x14042af810315f2 0x1bd439684650586) (w 0x2d82081c0b3029a 0x1d34127876d0bfa 0xec0d1c1a31d26 0xe6c21b8af30ba2))) (q (q (w 0xcb419386131cf2 0x40e08187f888cb 0x1bd444082c3100d 0x37b21c0c3810bce) (w 0x83c42b8b7b0306 0x1b0441245fd8a02 0x37b447f46bf8656 0x1ce642489330306)) (q (w 0x1afc26384650d81 0x1cb436f85fd0e72 0x40c0e180cd0586 0x1bd42af80130702) (w 0x267a081c0b3029a 0x1fe2161cad90cf6 0x1b0c26841038206 0xe0607e8f0715e6)))))) (q (q (q (q (q (w 0x22f2161c1830585 0x1d4472244658dbe 0x15ec22b87a907ae 0x19b424785cf1c9e) (w 0x131e1cd88dd16a6 0xdde1bb806507a9 0x79c12390bf20a1 0x5060e181408bfb)) (q (w 0x2ca35fc32d0345 0x506081872d0282 0x393c3d383770e25 0x134424784310af6) (w 0x3f45978a3715e6 0x131a1bbce390736 0xe6c57986170c2a 0xbac324835c898f))) (q (q (w 0x3cc0aa8a13206a 0xddc2328815098e 0x53437a81c30026 0x11960c1881486ef) (w 0xddc40a82c31035 0x68a161c14d0abe 0x13242fe8f9717fa 0x68e3098e790742)) (q (w 0x23942bb83270d7d 0x17442e586672196 0xe8c73c8e2d0346 0xb0c0a788250c26) (w 0x1bd40e186a30282 0x40c39680b3029a 0x5066e283f08207 0x2b6478d84991a8a)))) (q (q (q (w 0x40c0b384fd070e 0x2cc0a6855f0dea 0x9547e540b39046 0x265464c82bc8207) (w 0x68e1958b26829f 0xd8a161c32d06b5 0xdde175815521ea 0x3c721d1cab10e39)) (q (w 0x20bc1d1828b0372 0x55471688e301ee 0x2504419883d0066 0x53e195814e898f) (w 0x38b47bb80f70745 0x216c1d1875e8bfb 0x3dc17f824720ba 0xd741b080f301f6))) (q (q (w 0x19260aa8e2d2026 0x1afe35d85b5055d 0x2cc00986df026d 0x3c1dd89c28027) (w 0x125c1c889750d7e 0x32b433b867f0932 0x16c428080e911fe 0x4c3fc81378abe)) (q (w 0x1fe21ddc0b3029a 0x4dc37a881306ee 0x2cc0a6872d0026 0x1bc87a81d686ef) (w 0x336c0b888130ff2 0x4dc1bb86f50562 0x2cc0a6872d0026 0xeec7df84c6826f))))) (q (q (q (q (w 0x1cb400981370dea 0x4de40d80b3029a 0x43a2009c0130299 0x125c00789750366) (w 0x16c45bd8cad0932 0xdde28080e921be 0x2cfc470823103bd 0xa340078a5303ea)) (q (w 0x43b43fc43bb851e 0x1ff40aa8c7c898f 0xbac1888a53098e 0x1afc0c185b11ba2) (w 0xddc2af8dab0d32 0x40f41dd814d0e5a 0x437c6e880130306 0x131e05985b1026e))) (q (q (w 0xeec2dc86b30d01 0xeee2d88dd10306 0x9043ee807903bd 0x1e61ae835b02b2) (w 0xb0426490dd1cfd 0x1d340a781a50e32 0x1e417f82ef0eae 0x1dac107832b20a2)) (q (w 0xa640e180cd0b16 0x170487680330306 0x1e60d9903d06e6 0x192419685fd18f9) (w 0x1ff4432886902aa 0x6cc1dd903500f2 0x38c259800f0066 0x437c37a87b5098e)))) (q (q (q (w 0x16e42fb903d1ba2 0x4c1bb85b10306 0x1cb4059814d026e 0xed41f340799036) (w 0x3c6c071800f1b8a 0x5342af84fd1a02 0x34ac1c38013031a 0x96a009c0b300f2)) (q (w 0x72c1ec407997a2 0x160c27884de8167 0xb320a6c677026f 0x22c7ce414f9e4e) (w 0x72e2f485ca834b 0x83e24a84e909bd 0xb3478583232169 0xeee24e8cb086ef))) (q (q (w 0x139c263c0f30249 0xc5e31483168b17 0x129a2fecc6b001d 0x18fc1044649934a) (w 0x18fe0f783fb08ea 0x3d6a34cc01503a1 0x17dc64746bf8326 0x152c4c5882a8d83)) (q (w 0x1ce620685fe8e5b 0x1cfe64284272131 0x18a426d8b0b0781 0x1d362ec85db0596) (w 0x17642eb80530375 0x1dae066881e8ea3 0x1dbe436801310dd 0x1de60938c5907ad))))))) (q (q (q (q (q (q (w 0xd4032827f1e95 0x1e760918129053a 0x3e4a3d2c0131039 0x1a470247a782b2) (w 0x20640af87de8f53 0x1ed602982ce82bf 0x137a3e4c0cd0f49 0x105420047e18756)) (q (w 0x3e54363482f8872 0x13c43f048438c26 0x2f340ea47e18b02 0x3a942fe4195832a) (w 0x13c423583ab18e2 0xc140bc48478b02 0x21460b881d69093 0xcda429c2f311bd))) (q (q (w 0x163242bc3030616 0x14ae27284e30a56 0x16362b986190d95 0x175a464c5e31de1) (w 0x318a46fc631076e 0x23e60b188e78492 0x241e35d86950e15 0x24467f380531f71)) (q (w 0x398248ec30721c9 0x14dc1fc4929831a 0xd400b8b889263 0x48c09484ab094e) (w 0x24d633f84de9267 0x251e42f80cd10b9 0x18924a4c00510dd 0x1f0c300446188c2)))) (q (q (q (w 0x15c48ab46018ec2 0x1dec11d8e888c4b 0x3f4a4b4c1ef036a 0x3f124d2c54b1796) (w 0xbf41ad49b58d1a 0x28ee794864e945f 0x2312520c0cf0231 0x16fa548c48f0aea)) (q (w 0xa740b8866b0d82 0x44f2360c2fd0542 0x362c0d881e11c92 0x334009888e952b) (w 0xa6e17e829a9563 0xa2c6bb90ad0679 0x3f440ed4add919a 0x2cbe2c48bb295f3))) (q (q (w 0x2d3e1d287890eb5 0x15e2584c40b1611 0x32fc27149039206 0x13bc24a81111d56) (w 0x6841cf85d096cf 0x2ece24684a69713 0x184c6aa8c9f15e5 0x2f5e53584a6976b)) (q (w 0x173421586670d89 0x2f465e8825897ff 0x234a600c32f1845 0x139a469c3750bf2) (w 0x14cc67e4c27822e 0x31e42e54c638b3a 0x160c59a4c718b9a 0x31f62a88bd698f3))))) (q (q (q (q (w 0x1a241958a231ab5 0x321e1458e409447 0x12fa469c54d11a5 0x8dc31e4c9989d2) (w 0x2f0264fc5db0bae 0x13a425d4bc18bca 0x32b62a1859a9943 0x130629989410981)) (q (w 0x12ea657c28b0d01 0xc2455c4cb18a06 0x123c7b084ca997f 0x11742b5859a999b) (w 0x33ee33484ce99cf 0x26f269ac5f11171 0x841f5498d931a 0x84c20a818f1a8b))) (q (q (w 0x2c8220ac9bd0b6e 0x1aa26b3cfb10c32 0x362e3b08ee70616 0x3a6c8c0e7097d) (w 0x138469e810b1312 0x13c599498989de 0x2aba5b6c28b16da 0x154c49b4aaf82ca)) (q (w 0x364e17b830b0a7e 0x168a6cfc65919c1 0x36a622a8da38a8e 0x35fa18bc3b7062d) (w 0x18142db4dab870e 0x36ae6d589789b73 0x28ba6e7c2532209 0x7bc31e4a2f84a6)))) (q (q (q (w 0x27b64f68da69bb3 0x138c292843f12e9 0x137a6f2c49518e6 0x1de26f3c5d7088a) (w 0x37d62b48df380de 0xd8a580c3b71601 0x2a7270cc20503fa 0xc8c4764a9d80b6)) (q (w 0x387618482a09c37 0xfaa636c49918d9 0x3b5270fc3b500f6 0x17ec3564e418856) (w 0x9fc14d4e458616 0x39262f98f249c8f 0x168c2ce842708cd 0x56c2a58a609caf))) (q (q (w 0x3966202837e94c3 0x1682730c57f1af1 0x9cc0ee4e8582ae 0x3ade1d88ffc9d4f) (w 0x27126c8c3891b21 0x7e41504315862a 0x16c45724eb983f6 0x24e6015893895cb)) (q (w 0x168a763c3031939 0x138a76ac5430b1e 0xffc2b34edb8216 0x33c6f84ef187f6) (w 0x34ee1c68d3a9e17 0x3a22056c23d0159 0x3c7626d8969161a 0x3b2745ce8b1c75)))))) (q (q (q (q (q (w 0x106c4df4f4b8012 0x26fe0c285b90b76 0x1afa7a8c3bd1a09 0x92c32b4f55850a) (w 0x14bc3504f5b8be2 0x1a02173c2e70d02 0x33c06984e10a5a 0x379406b86808a5b)) (q (w 0x14b425e84bf0a4e 0x338206bc5b1092a 0x2c06b452d8c0a 0x14be4ba84be81af) (w 0x37966448d690785 0x1c5a056c4470159 0x137a7b3c06500b6 0x32da7b5c49509de))) (q (q (w 0x24441e04f7189f2 0x1afc15f4f7b9fce 0x33827c8c671091a 0x184c7c34f938c0e) (w 0x27e22e809e9f0f 0x3a640cbe91901 0xb142734f97a19e 0x2ef455b4f998cfe)) (q (w 0x172a5dec49519fa 0x121c33684df072a 0x16c411b85da9f3b 0x3eb631c863d0762) (w 0x3672474c8e91fc9 0x460c3644d9d87f6 0x1b1421683d29f6f 0xea2216c573089a)))) (q (q (q (w 0xea61e983d90072 0x3f162b9844d0b35 0x32727e5c3bd09c5 0x44c1654c9d82c6) (w 0xebc48d4fd18526 0x39c5be491b8102 0x3e2e0738f8a96fb 0x3d2a7e9c55d0801)) (q (w 0x3442984f4b801a 0x1dfc1bf40d18976 0x3f660fd83608a63 0xf525f9cc4d17e5) (w 0x3b0272cc3d71cb2 0xcac421493b9276 0x3fee05280bc9fdf 0xe261c48b071829))) (q (q (w 0xe4a6e8c5b11ba1 0xb1a7fec029083a 0x1cfa809c6d90cf2 0x82c7fb473f884a) (w 0x40960ed8ff785be 0x40a6247849121e1 0x40e650d866b1239 0x4a4820c015044d)) (q (w 0xf0421f8c52a087 0x41161da8da098a7 0x6242dc82151499 0x127c34f50598b62) (w 0x2c4c11d82ce8d3f 0xb7c5ed4b13836a 0xb7c06c88cc85bf 0x33c46640d581aa))))) (q (q (q (q (w 0x1a0417082e317b6 0x35614585b101aa 0x3540da905903e9 0xa2c06782ca85bf) (w 0x85415742e185be 0x7d210ac1890b72 0x1764170821512ae 0xa2c2d880d505be)) (q (w 0x42dc52d8a8c81ab 0x41f489742df831a 0x35414585b105be 0x296c822800e85bf) (w 0x62410a85bb005a 0xb8606a828b0b62 0x125c4ba8db90801 0x14416782e30d02))) (q (q (w 0x7d414585d50782 0xb7c2d88c3119b2 0x294456045d58c52 0x176c5edc1b91583) (w 0xb7c2d880d50baa 0x16c45ed85d88bab 0x16ea5edc2df01aa 0x1a040c482150966)) (q (w 0xb3c58686d70692 0x6e42ed80511626 0x35414585b11582 0x3a16fcbdb05be) (w 0xb7c2ea9045216e 0xb7e06a85b117b6 0x12ce2d880d51581 0x175603785f307a9)))) (q (q (q (w 0x183a5edc3bd1b41 0x16e420083110c52 0xb4564838f055e 0x16ea6d0c5b1001e) (w 0x7d451e8da114a2 0x176c2eb81b505c2 0x2f6c25980d50516 0x183a528c5b105be)) (q (w 0x1a040da8e090d66 0x100451e849b03ea 0x16e452d838f055e 0xb84007818d0b76) (w 0x2f6c25980d50516 0x29441db83b10b62 0x126c4fa40d585be 0xb867e8800e85bf))) (q (q (w 0x12ce0c6838f0b79 0x207a4fac25315d1 0xffc31e4a51800a 0x158c35d4ae98d42) (w 0xcf45338a589b43 0x29fc3ec834a94b3 0x3344024a7f8516 0x33441b50599006)) (q (w 0x1dac40e5099906a 0x42be1818b9ca137 0x1b5e34086d7059d 0x16da859ce631041) (w 0x2b3c45150b592ea 0x2b3c444484d909a 0x35646918ce0a177 0x41e45854d2392ea)))))))) (q (q (q (q (q (q (q (w 0x221a585c0510372 0x20fe66d883f1a6a 0x3a66dc0051039 0x3d2c25f4b0b9616) (w 0x212c6ac4d35892e 0x212e2d88975216a 0x1086210841d19c1 0x200440589b3141d)) (q (w 0x26cc5db80bc9367 0x269c58649b38ff6 0x10c428d89aa934f 0x1b24363821f0c8e) (w 0x1a24647840f06b6 0x253a5dbc2fd1316 0x14140d2494f8522 0x3e4e1c38f92834b))) (q (q (w 0x24da83cc47507e1 0xd74356821d0812 0x42fe6848be706c6 0x2af601c80371579) (w 0x180c6708a6f201d 0x430e335899494df 0x16c40c18a5b0fa9 0x248420789a88fab)) (q (w 0x146c344898b0d52 0x233c21886890d56 0x419415f492196fe 0x180432749a9857a) (w 0xd6c0fe86a8a18f 0x10dc2ff50c98602 0x10246fc50cb8f1e 0x432a584cb0913e2)))) (q (q (q (w 0x39fc3e184cb091e 0x2c826fcc75f0ec2 0x437646790cb8452 0x437e195830306b5) (w 0x42b241dd1191075 0x3ac49450ad8626 0x3b6e24e8eda9253 0x326275bc4f11d6d)) (q (w 0xd0452c4c99892a 0x379e1db8de694b3 0x3bca05ac5eb0169 0x4346f54ef38bc6) (w 0x416e17d905a9bd7 0x1caa872c5e9162d 0x5745ac472b8be2 0x22242f388b4a1d3))) (q (q (w 0x43d61c183f0a1e3 0x208a836c09520d9 0x33441450fda24a 0x3e5a887caeb220b) (w 0x294c7534f978526 0x16c466c81831c06 0x316062800e9d4f 0x14b288cc5f719c1)) (q (w 0x8b43a8452d8706 0x20aa88dc6650bb2 0x17a441151258dd2 0x1762894c813224f) (w 0x44b633a8a07045a 0x44be44485ed1175 0x19ca898c5ed1049 0x60c74a4ed79dae))))) (q (q (q (q (w 0x1274ac5b1207a 0x3a9c3ea51338a3a 0x3cac10189d08fab 0x1a246c54ea7860e) (w 0x150c3554d8b87f2 0xc5c58190eea27b 0x146c3554eb79d6e 0x11547bc50ef8d16)) (q (w 0x21b4887886e9ef3 0x2f8e5f181d0a2ab 0x8a432284291415 0x233c590859b161e) (w 0x456e1c585baa2b3 0xaf28aec10f001d 0xac216ac2d505a6 0x160c69e515f81ca))) (q (q (w 0x60c1ed911aa2c3 0x337c2d885d7031a 0x390426643db99c2 0x2242720c0fd146e) (w 0x240a88dc0cd0026 0x10ac7dd51659a16 0x10a42138b209f77 0x3f0e7e181f4a2d3)) (q (w 0x3f0a4aad12312aa 0x25527e1c67d0522 0x17424aac2c90522 0x3fba8b5c2210452) (w 0x327a7f7c5e50336 0x2dd40de516f8782 0x32661c88c98a2e3 0x17a446dc19b11b5)))) (q (q (q (w 0x125c2ab8ad8a2e7 0x45e60b087f4a2ef 0x1d32632c4f918c9 0x3b3a3a6c1b107c2) (w 0x42f422083e11e3a 0x23843428913125a 0x6c4373867d0522 0xfec004900287c3)) (q (w 0x244e2d88c9f18ce 0x429a85ec3c118cd 0x1c82853c0fd0ae2 0x35440a472182ee) (w 0x2af601a8abca2fb 0xf7670683dd1e79 0x23fa75aceb50499 0x37b247fc4970aae))) (q (q (w 0x3a60748b7d0042 0xe6c2b88cd71e21 0x39406f907c96fb 0x12347624cd78516) (w 0x3c4625584a70916 0x361e08784f91b0d 0x32a46c38e5b001d 0x12745ae4f3d89f2)) (q (w 0x1c728bfc4f50216 0x5545f58e991e7e 0x96c2c690e8a307 0x1c743b1812900be) (w 0x2e5c5df8f770e36 0xbfc07c80f51322 0x58c64e8d1705de 0x345c07c91830656)))))) (q (q (q (q (q (w 0x96e2a386a680bf 0xfe46db873b0a41 0x43a6338848b091a 0x15ac1fc8b991b45) (w 0x262a6d1cf630ade 0x14dc291859d028e 0x15c486e41478ae2 0x261e0b489868a47)) (q (w 0x185e30b81970b99 0xaf27b1c2471e2d 0x844cf4ac5958a 0x280a8c1c67b1afe) (w 0x151c3c751878a86 0x462e0ae8e00a313 0x46367678b3f18cd 0x36ea8c7cc8d1ef5))) (q (q (w 0x168226dd07b09b6 0x281c36c507b889a 0x17fc78f51918c76 0x3caa8c9c7c307f2) (w 0x17cc60551959c32 0x3e2e7c58eec9817 0x3ab254ac17f1529 0x8341ef80990046)) (q (w 0x2a540ee8d8304d2 0x36ec028911502fe 0x32ac36c40998362 0x3442134c677090e) (w 0x2a5622e83df8a96 0x26760fa8a071339 0x168a503c6950e19 0x87c2e84caba17e)))) (q (q (q (w 0x34468b583610436 0x151c2cd84090d4d 0x362623e8d889b07 0x173a756c7612325) (w 0x121c33682bf18b2 0xca438d50bf8ce2 0x19c42468520a22b 0x46662fd8f5aa32f)) (q (w 0x2d2a8cdc56d1dcd 0x31141604b4b842e 0xcac0cd85e91e32 0x70602281c0988b) (w 0x415a8cec06507b1 0xa1c4d4505781f2 0x19540fe8bd0a33f 0x3bac7074bd18c9e))) (q (q (w 0x10a46db4eeb81fa 0x235c1a286c5060a 0x12ac334848b080a 0x10a62a2859b13ee) (w 0x468614780df0555 0x2ec06084170149 0xfb2052c1ef04c6 0x2f8a05dc5b7105e)) (q (w 0x16c43a844178326 0x299c40a482f8c4e 0x2f8e21585ca94cf 0x2912701ce031029) (w 0x430c3634a458816 0x20a2861c32b0336 0x3d464151a38026 0x469e38b872aa34b))))) (q (q (q (q (w 0x29ea8d4c5b119b1 0x12dc15851ab82ae 0x151444b44b7968a 0x24dc83b8a48a35b) (w 0x46be46786c70862 0x46c61a28e6f1b6d 0x2c961e98b250ca9 0xb1c6ca80991f81)) (q (w 0xe241f640998362 0x36567e5800e8713 0x20527e0c10f1f95 0xa1c7aa469d8d3a) (w 0x46ce1458d969eab 0x10028dac5c91429 0x399436551b7a2ee 0x12aa8dcc3230d7a))) (q (q (w 0x1dac41451bb8e72 0x2b963138ae4a37b 0x20928dfc5091041 0x1bcc41451c18dfa) (w 0x3e48058226a387 0x278c831832f01ea 0x5c4113500b8336 0x67c4eb822aa38b)) (q (w 0x471e19882230c3e 0x187c0cf8bbf0455 0x2f22111c3310446 0x103463d422b85ea) (w 0x348669086d89793 0x27e4255801b18f5 0xec468c51c9844e 0x424268cc4f91ada)))) (q (q (q (w 0x9fc47682bf0442 0x472e1d783e6a123 0x3e860948fa10b45 0x5c20280f91e05) (w 0x168c094848d0916 0x27dc53a870f0246 0x168a781c1570a8a 0x344c57351cd884e)) (q (w 0xc242a58aaaa39f 0x127458a4aab959e 0x2ca400782931ada 0x44427c8d871f4a) (w 0x3e9641d8004962b 0x12ac0bb8a4518f5 0x19a46ed86a71452 0x31ee54c85430ce2))) (q (q (w 0xfa277cc2831df1 0xfa28e8c053008a 0x4744166804300a2 0x474e1d88c6aa3a3) (w 0x20728eac3091e55 0x5c470e51d7a21e 0x22628edd00723b3 0x207a8eec8a5221e)) (q (w 0x3af440e51dfa3ae 0x11402182cca3c3 0x47967308400a3c7 0xa828f3c7011049) (w 0xc1c79591e98406 0x35de6bb9034a3d7 0x10242338e2f0bfd 0xc2c4f885a3214a))))))) (q (q (q (q (q (w 0x15cc6bb88130d56 0x1a2440a815713d2 0x4562233c8290a96 0xbdc0a389f11b06) (w 0x152c344898b0616 0x35de6b681bc828f 0x23320c3c18722bd 0x315a717c11114b2)) (q (w 0x2e544c551599cc6 0x398c13b8b95919e 0x39942a5859d02a2 0x20543fc8e2f0d7a) (w 0x119e2338829104a 0x20826bbcd77001d 0x20aa233d1e708ce 0x20942338e2f8dd6))) (q (q (w 0x3a233c8250dee 0x446c44e515f803e 0x47be558889aa3db 0x233a799c5471e65) (w 0x1b9c31e51f19542 0xe3430751f38dfa 0x47d62d88d590b72 0x47d24fdc9fb2169)) (q (w 0x266c4d850b5831e 0x26c24cdc81505fa 0x26c28fac63d03de 0x183c1c985b9031a) (w 0x6dc1e083fb137a 0x1d442ec85d703de 0xdcc6e051f78b62 0x40f47c68e94a3f3)))) (q (q (q (w 0xbb47404f8d8b62 0x329e27b8ca6a3f7 0x30c432e8fc30e99 0x4484675465d8b62) (w 0x9f414d474d8372 0x30c60b880d5102a 0x3f0e0898e651d39 0x3f0c16483231409)) (q (w 0xbc61890eb001e 0x384432c85b70b72 0x35440a85b119ba 0x1a7e34f8400805f) (w 0x1fe2618cdff103d 0x16da7e1c81d0a0e 0x16c466e865923f2 0x3f0c06a881505fa))) (q (q (w 0xbe3428829005e 0x206a7e1d0c5106d 0x43ae4128813218a 0x348e34d8c8d1a45) (w 0x2ba2329c7150ca5 0x7bc2d889771a46 0x1c5606a90b503e2 0xbc2d8865321d5)) (q (w 0x1a6c24f8d0c9a47 0x63c06c8eba893f 0x35643068349133a 0x127c200838319c2) (w 0x3542d88c8d21c2 0x36fc62b449f8526 0x1a14414850f1cca 0x348c822800f093e))))) (q (q (q (q (w 0x274273449f8b62 0xfec31e86d70daa 0x127458986812006 0x2f6c583800f0526) (w 0x337424f84f709da 0x276342802f0b62 0xd2433f84d50591 0x127e2d890e1133a)) (q (w 0x1b5645d8f151125 0x282442090c51111 0x26cc36a82570daf 0x36bc11e8395017a) (w 0x13b424f863d193e 0x1a141a78cdd09f6 0x16441fd898f0842 0x3384306802f0b62))) (q (q (w 0xe3c6ac81850042 0x127e06a8815013a 0x20a43ee82fd21c5 0x35640c282570dae) (w 0x128428380d5102a 0x33843068c9f133a 0xf042ed81b5071e 0xbc2d8800907f6)) (q (w 0x274005849f07fa 0xbf4557460d8d0a 0x183445d883d0fe2 0x35440a8d59030a) (w 0x183604e802f071e 0x2dac306804b0179 0x127c1e085db036a 0x263c6ac81850042)))) (q (q (q (w 0x16c41fd8421071e 0x24017834f0b22 0x2b466e4421813a 0x11fa056c0090b62) (w 0x2b405e447f887a 0x16442d88cdd08fe 0x207417e8dc0815b 0x26f44e783731052)) (q (w 0x16c406a88150842 0x266a210c09d005e 0x43844ce449f8a86 0x20d41298a088c1b) (w 0x20a40c5849f1006 0x140c867915b0daa 0x1a1404e84210a1e 0x35440a85b1005e))) (w 0x207c27b8d26805f 0x641c5915b0042 0x27606a85b1005e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(9,139102516093015),(12,1139537711398584407),(14,62871669684270893737582734),(19,98967322140813),(23,9298280536462703992897),(37,13825794191),(47,572010483352526873),(56,2109625640724954896890133483814928),(57,51130982113313),(60,33852062992223840661471248),(66,92918531629193),(67,7969916788280344584325),(72,8485894127209840713753),(76,1080990916444307625),(78,616563962446617481669461680193),(79,508960090381426753),(82,477902587829124466117000102020),(83,2662693),(86,338961118978870015518057414042148846739553),(89,31435023117832311552679975),(90,3800421132488487018521),(92,1319596477093814276),(93,68312352561535117703020680),(98,8993669139),(99,3800421132488084480022),(102,16979255381),(104,5071152112789361040432389019574406),(106,15503646901),(107,8523382169133892935827),(109,100067639189659),(110,968373436022988947),(116,7969952806079227306117),(119,954863736451145863),(127,1787976884513071108),(129,4169432557562009690129),(155,9408852905719624179910),(160,8302016736648811282568),(163,572025878663118935),(164,16980123760),(166,9408970004807829496006),(167,69520835587228885514117270),(175,105562780213273),(179,1080990367828877417),(195,846776247359053957),(202,38387896246718663948828679),(209,8522967767039607234585),(210,959377231817392261),(224,1035927981531652233),(226,19647332235249081842548777),(229,4464607518428148318249),(230,14905478154053499658272),(246,220455974060076),(256,9372026980363782176934),(259,972891882211803271),(260,1085498366040055973),(263,1013431976379195590),(266,1017913033534840980),(273,572013781216280623),(275,3691421732),(277,68725651234869),(282,4169432588350818664516),(294,1837530776884461600),(299,756683909819277361),(301,563017030879158349),(306,132504104681649),(308,9408911450314413629510),(311,138000857333908),(317,9372026958920956649616),(324,122106193763040056035655730),(333,562985691106394148),(346,38388006895679902000422967),(347,138546988810332),(353,571992890830880815),(360,109959283810345),(362,33539064520726),(363,106113677393944),(365,959381083329339528),(366,9335025395928359600324),(367,1139534965237276850),(368,968374536339767428),(370,968391031027835033),(371,9372081020809457844379),(391,139101174472878),(394,8855504620655411175605),(395,132506655056079),(398,138551351550132),(400,1080917243191697440),(409,9371981927318366920809),(410,1432213955031851062),(411,4648867771589669011500),(412,106115690905654),(413,68726725025851),(414,106115691372716),(415,140200686117036),(418,69825297276990),(420,140200551833772),(421,9371810781190369230996),(426,51682885181459),(428,1139543210298245184),(431,100616656551988),(434,270245116848054277),(443,65289927183391671882604654),(445,9408879933363091505321),(448,38387232159450402956697625),(450,126452360945775),(452,571993588077164205908774281352),(465,14942191480071398768646),(468,807168341448901064183173947460),(477,569520428118590073068315631753),(484,4169450606598088564777),(485,139103322218702),(486,8855473066865884733464),(493,72846562344937013403631797),(494,4462657538736125082462060344025222),(495,68725986951193),(496,75264487748603675787288745),(505,1459209714809741316),(508,224306412503116),(520,131406270963909),(522,5111761499650803220531328954204325),(523,3837170492802037260324),(532,4685909895568832258101),(534,38387896246746154290192452),(535,38387453479846891496267846),(538,968384434159108228),(539,572019280922140745),(557,563003284902903825),(560,508963937396793361),(562,11342749748),(563,869295340913229876),(564,16980385856),(568,123709689569425),(575,8855513638850856059080),(577,1080987069898621072),(578,139653010940118),(585,14757823148216879308818),(599,9372026963314640625769),(601,1062973770632175749),(603,977398229745705124),(608,7859258839086304116829),(611,10133643272),(621,9408879928417235427497),(650,9335115475618426691620),(654,131954818097257),(655,3557064723),(656,84023517582450822507331602),(657,572025878663061551),(661,76775054659769705311027350),(662,132506654974153),(663,8043753310768959438996),(664,1787975236655292420),(668,959372834844647476),(682,33249297426088228964261943),(702,4649007398023202455628),(709,8191322758108934250504),(710,572019281593229374),(711,68725181653069),(716,7315431461),(722,8302003222551192674454),(727,15101075580),(737,954873084783272105),(745,8707881132868618485957),(746,4464440867097980248089),(766,7969930299079226704006),(768,4575283464424686731308),(774,9408879933364702208172),(779,4169432591651031081001),(786,4685981958111478079561),(799,76775681912113108325081253),(804,50583239622709),(809,75264155684703896891482281),(814,8892407130847102558377),(840,10773137257317372592132),(841,572024227247915055),(844,3837138962656239099909),(846,1148555906574876724),(847,8338856175002692501651),(856,139103389196489),(863,17531453724441157293981700),(864,107760528662581),(870,1148549311787319474),(871,47830903496723),(903,53332622876704),(904,213856219611140),(905,216055242866692),(906,41875732781499619960465120700201590916),(907,218254266122244),(908,69825297104947),(909,213858904293420),(910,222652312633348),(911,3318039),(912,15089675365617135403014),(913,1135031363059392648),(914,21761550277852453192908804),(916,3318025),(917,980486898678163469707078221865),(918,139646366130236),(919,106113677860960),(920,3186967),(922,3252503),(924,1639371844329447468),(925,3350807),(926,4685981960860726591535),(927,468430991934496847),(929,3219749),(930,3252517),(932,3350821),(933,3186983),(934,127006345191559),(935,3252519),(936,8781690634856698331304),(938,8855337975369738035254),(939,216057927548972),(940,117108257234996),(941,217707194990636),(942,213861052039244),(943,222105241501740),(944,224854020571180),(947,8486403077402872586264),(948,869299194304921649),(949,16980295765),(950,216060075294796),(951,9335016377178527531072),(952,1819489987813892140),(955,14905541230836763238432),(956,4503227309700006360497964179464200),(957,1040435979809554582),(959,3252549),(960,3318085),(961,3874254707943854270215715213877254),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14647120165776485146642),(969,217709342736460),(970,26643054691),(971,27381252195),(972,26374619235),(973,30829748465705265861550086),(974,3173168776439746789401),(975,3318097),(976,1315081331319046148),(977,4058752127206894723113),(978,139096341798996),(979,35737685008401),(980,2751668241),(981,3318111),(982,508946894631018513),(984,69827377356839),(985,3187055),(986,7342659925882862485639),(987,8338811117012024787004),(988,8892371098750474723463),(994,2213848004917117108228),(996,16979533911),(997,2213848004917117394950),(998,1139543207076954136),(1000,1085491219550249096),(1001,1085491218744549509),(1002,76171219006813241588752553),(1003,99517144924307),(1004,1148518522240204950),(1005,959350843269857414),(1008,1013428127752904905),(1010,103365435621428),(1046,508963937866588197),(1047,9408924972107875860648),(1053,1080990365681393769),(1055,1117024662406365289),(1057,4685981958661636341798),(1058,68010268698602297355346065),(1059,1013428127551529143),(1060,10773173287763390537732),(1061,571994192466255513928947007620),(1062,1135024765921837106),(1063,69822218338743175975985174),(1064,743151116342337544),(1065,21102731796260786667618108036480024580),(1066,6510272597),(1067,567522276753776686),(1104,1121515609998917656),(1122,463922444504809545),(1123,463924093772251215),(1124,4169428079254102941764),(1125,689131017068421254),(1126,104465887043734),(1127,69827377741886),(1128,76471974546469242857127960),(1129,563012081533165641),(1130,110511187443849),(1131,4026982453),(1132,9408879927867479834831),(1133,3837386676579804192790),(1134,463922444504735766),(1135,1148544913740849359),(1136,130857387319462),(1137,47832447057945),(1138,572024230469492798),(1139,562985690569449504),(1140,4685968426419525967894),(1141,51682885394454),(1142,34088551882774),(1143,6174728277),(1144,99516071190662),(1145,1013428127551529110),(1146,7969952822025367494789),(1147,4362510386),(1148,4612122903328390979609),(1149,8006751685094735937600),(1150,977347095474798616),(1151,1013430326977274009),(1152,16711868569),(1153,3542202753600629358668),(1154,7969862718693315772512),(1155,626472622134718654160500687036),(1156,4464621033075656753200),(1157,977365238222078024),(1158,7969682573058013659200),(1159,69277555032128),(1160,140203907670151),(1161,5152356033651396646854040734843048),(1162,559606929959856526646206447656),(1163,8523368657784919367830),(1164,572017632124526614),(1165,7859249837935705792647),(1166,562979093835259945),(1167,14905541237437054328885),(1168,38388006963242141405921340),(1169,1013428127148482695),(1170,1085494518957596873),(1171,468412297619251205),(1172,14295670917),(1173,3172948079714691497988),(1174,106115355779241),(1175,5132068656567198261872026636910624),(1176,15053106167432971141196),(1177,3394583758416938008601),(1178,999917878962077875),(1179,3320765255823988736044),(1180,98417364869254),(1181,77078245457959033134047404),(1182,968374537145360519),(1183,117110606307475),(1184,117110136283270),(1185,100617260548159),(1186,990910129817165977),(1187,1139528367697477686),(1188,7896071221203576725568),(1189,105007722922016),(1190,972890232944377992),(1191,860288146155643045),(1192,124258572869796),(1193,100617327526020),(1194,1085471976083234966),(1195,131403921899695),(1196,9297843613625530097688),(1197,1085473624411111560),(1198,5839167556),(1199,1639378441399410732),(1200,116010759012502),(1201,9335052421375286984858),(1202,46733808074805),(1203,10773137257317104132100),(1204,127005875363990),(1205,968358042658717828),(1206,118207768879236),(1207,100615582834820),(1208,12214345781),(1209,68727664812085),(1210,119861063303365),(1211,1126024165952250003),(1212,972894631594893460),(1213,117108257235078),(1214,508942496181854240),(1215,4685981937217938202656),(1216,16711753881),(1217,1017903684128817244),(1218,972888033584619529),(1219,7969898769480768733329),(1220,999917329072144537),(1221,69827377725500),(1222,1135039062661013700),(1224,571992890495336480),(1225,8117549295912521187534),(1226,571992890495352870),(1227,869298093920936096),(1228,572025878327337013),(1230,9408857406568660320428),(1231,124259109773476),(1232,117112150016204),(1233,16711852233),(1234,37783101318063511000547374),(1235,76776087835077566113988807),(1236,88859811125191751070040070),(1237,33854018585810625662386222),(1238,4685909891719199383577),(1239,572008834085085222),(1240,1062973768954380456),(1242,4612240023311276949550),(1243,2140029502323630850052),(1244,76171182090802696644034728),(1245,3320792278522472734724),(1246,1135039062660972740),(1247,1135039062660685957),(1248,9335070434124126134441),(1249,139100905971886),(1250,1135039063399170237),(1251,4686035998007800537120),(1252,9408978992213727289513),(1253,15167168549),(1254,16711852185),(1255,9298240001319292731525),(1256,32989040255012),(1257,100617461989524),(1258,572010484829143110),(1259,468430989786751023),(1260,99517816225964),(1261,69820151979125755559075862),(1262,139103389196452),(1263,1139534964633067667),(1264,16711950489),(1265,34088551882790),(1266,106115020243117),(1267,14647138180724011745284),(1268,53332622934041),(1269,3320765255824928448516),(1270,869295345074798742),(1271,1144014922813980820),(1272,69827377856604),(1273,571992890495377446),(1274,508942496047636505),(1275,6510256210),(1276,68726725247061),(1277,1139534965170151630),(1278,5570469924),(1279,16711360598),(1280,68725651284021),(1281,508960090381426720),(1282,4612122903329531928601),(1283,9408970017453891125440),(1285,33854018585804027250196524),(1286,981902380739747991),(1287,4169401049959085973512),(1288,4169401049959085973529),(1289,100061396803607),(1290,4685909891719534927897),(1291,30240126844950),(1292,594266229667752448791673356313),(1293,563017031214440493),(1294,508960090515644448),(1295,97311141625888),(1296,4169292949822187552793),(1297,4686036006802416959543),(1298,83015275585544),(1299,68723839262773),(1300,50583239565348),(1301,16979460160),(1302,13221199957),(1303,4612194960923569856553),(1304,1017903684128571477),(1305,38387564173810036329750553),(1306,14351814601070975533060),(1307,391858252256043033),(1308,16711360596),(1309,2292179711696996144672912345350188),(1310,1017933926738911410),(1311,990910679572709445),(1312,963853893275656326),(1313,10133700633),(1314,68727664648261),(1315,4132561606655657492524),(1316,4132561614353581309996),(1317,508960088569397265),(1318,103366375415972),(1319,69823804956922690162450582),(1320,117655865196629),(1321,1040433780048076967),(1322,477901680581208801499799199793),(1323,103366240927878),(1324,106115691372725),(1325,1017930077441392789),(1326,999917878962200726),(1327,16712081472),(1328,68725986893841),(1329,8254881845),(1330,72541747719786263180804128),(1331,106115557081140),(1332,9371594577066536345673),(1333,68725651431484),(1334,563000536661000252),(1335,9335137995815655211208),(1336,124258572673188),(1337,1623493642813708484612),(1338,6510256196),(1339,13221240917),(1340,563017031214342189),(1341,40134926139417),(1342,572010484829126688),(1343,864791745917010068),(1344,436889300391763993),(1345,72541747787343006370635801),(1346,105559626096665),(1347,572010484829167686),(1348,900799097895395409),(1349,1139548159443697837),(1350,99517748904069),(1351,139103388934308),(1352,572013783632502857),(1353,8523220012053610373207),(1354,563012082338439193),(1355,122602056810528),(1356,68725986992210),(1357,17114800192),(1358,328793011515498503),(1359,864791187637411865),(1360,2361467000100808409132),(1361,16980582526),(1362,117651435364375),(1363,9224227824150620070042),(1364,79171347292193),(1365,8389402677),(1366,34155475169369098644021280),(1368,1139533859148005463),(1369,136903762026582),(1370,648580475258634272),(1371,139103053717710),(1372,68725651243061),(1373,66498890031610683836121220),(1374,47832446869511),(1375,124259109470341),(1376,1017930625921990790),(1377,16711868629),(1378,391851654649405462),(1379,391851654179504153),(1380,108312969494662),(1381,138550679445557),(1382,572010485164728400),(1383,8389042226),(1384,8389058613),(1385,131954817900625),(1386,508960090515800137),(1387,824242854582960260),(1388,1013430876733325513),(1389,92363875885065),(1390,869295345544536214),(1391,12885696545),(1392,9298023809293577765012),(1393,138551351550127),(1394,1148554810352263294),(1395,972895731307806868),(1396,76776087835077566113726638),(1397,8389320789),(1398,69823731201487537983512728),(1399,3837251556495415623705),(1400,495453140528291910),(1401,4058752127208035762198),(1402,8389304402),(1403,572024230469492830),(1404,7121258456904314945672),(1405,15503769766),(1406,117657945956485),(1407,9408879913571680878758),(1408,8523409190731657134287),(1409,1040455223679312073),(1410,972895730301067411),(1411,118209782145156),(1412,4686036001855420047430),(1413,9408879918519482990724),(1414,1144046262788087982),(1415,38387490413869084560539692),(1416,31435871762645741338026025),(1418,968384433085481113),(1419,4058752127206894788649),(1420,972869339471618183),(1421,7969808689242353901701),(1422,554003234286264390),(1423,68727664713788),(1424,69827377872990),(1425,69823804758733514997424190),(1426,4685796217515883806402185171337264),(1427,8522967767039405907993),(1428,972865490711134341),(1429,824258248953725061),(1430,1040435979809603759),(1431,140202699579596),(1432,103912372674645),(1433,1148524020133937318),(1434,1013431976379195542),(1435,103366240837765),(1436,1035937873579024425),(1437,4462657519994195737160312458649670),(1438,1035945576267300947),(1439,127008760733831),(1440,7969952822025031950489),(1441,572025879736934494),(1442,124807187701924),(1443,124806717800596),(1444,4169401060404647960601),(1445,15905955972),(1446,9408852906269715513494),(1447,212949263467218826628199448582),(1448,9372026932528314458153),(1449,463918595878494230),(1450,4058752127208035786790),(1451,100617462079638),(1452,34155733477830425617817632),(1453,8523368653936024158343),(1454,9408852906269715611798),(1455,100615380787239),(1456,4686017992406793510960),(1457,1148555358832672879),(1458,1080943079768596521),(1459,69521167687169556727668870),(1460,1139540462862303355),(1461,8855301943827497287845),(1462,1148524020133961863),(1463,103366241173637),(1464,6494006103054195196039),(1465,8855337954475728314409),(1466,116558434312327),(1467,104465887043719),(1468,8855337958878606925848),(1469,9335065929974743187604),(1470,55313042188794999574552649),(1471,69827377872958),(1472,1135033556780195901),(1473,1080973869852729385),(1474,138004548583588),(1475,963869838073323654),(1476,4058752127207096115207),(1477,4169432588350818648072),(1478,968389381894357087),(1479,31131979875570177766735876),(1480,106115355779217),(1481,1787959290313760772),(1482,58337164770965571198763100),(1483,69825498669118),(1484,1837530776884428881),(1485,257510570782376071020819980296),(1486,508942496047636512),(1487,3173083187703512612868),(1488,4575283472122610548780),(1489,59929558425677),(1490,6174761045),(1491,237713202851774116047855476780),(1492,34088551653395),(1493,53332421550148),(1494,69825498669088),(1495,572010485097603104),(1496,33551455035462749084246022),(1497,6174711827),(1498,3712091991949305401580456589844550),(1499,4686036000755103023157),(1500,3837386691973973729321),(1501,65289669037080275546341511),(1502,9408979007059282010313),(1503,69822679752751),(1504,4685981958111276490793),(1505,508960090381459488),(1506,328785314934104086),(1507,563003285440167968),(1508,4132561604457372418052),(1509,8389361723),(1510,69827176046639),(1511,69825296998447),(1512,2292184663456304618860934349520912),(1513,33852284393686771224117264),(1514,33853465129440271045066768),(1515,68725651447868),(1516,1040453574143418569),(1517,1040455773166428295),(1518,999917329072070806),(1519,1139542110049312935),(1520,3837386676580274069545),(1521,4058752127208774164559),(1522,68725651152941),(1523,68725651284027),(1524,468430992672219143),(1525,22542136057861),(1526,3837386691975785865248),(1527,35736879570961),(1528,105007051849766),(1529,14610393316862055751712),(1530,1139516820879220900),(1531,819723309419069494),(1532,787368252881775604444546121774),(1533,5963285945831363328468749115490313),(1534,69825297129531),(1535,38387453524891683795820582),(1536,69826370822199),(1537,69277554966592),(1538,130857387614409),(1539,1148550411634532553),(1540,103908211408928),(1541,4464472393944773500953),(1542,572024229395554336),(1543,572025876515348512),(1544,247720521641435143),(1545,27808467073952805745115140),(1546,1040449725718405270),(1547,35737685041184),(1548,122604070346814),(1549,105011884277854),(1550,8191322758106854899847),(1551,972895727079120967),(1552,972895723387936791),(1553,69826370846779),(1554,76170591758970140204089492),(1555,549710364954037452123342520454),(1556,4132561614353581310013),(1557,68725651497020),(1558,1819489987478298665),(1559,571992890025566240),(1560,963840147635159137),(1561,4648863265240792809516),(1562,1148548762098712766),(1563,972894630990749843),(1564,7969961829224622252167),(1565,999917329072046230),(1566,105007722962976),(1567,1139540462862303419),(1568,3837386668332527419400),(1569,549710667369743584149977751590),(1570,4503229787092090940668270696914985),(1571,8523368657784785150088),(1572,68727664771137),(1573,1824027674583752780),(1574,1783495277937418316),(1575,1121517267924459668),(1576,8523287566048020906046),(1577,77078245336349749439611014),(1578,563003286044188704),(1579,68725987065888),(1580,999917328869679127),(1581,8523395679381877997718),(1582,9297978721614351212598),(1583,981902929958609095),(1584,968391031363379333),(1585,7933059328923166031904),(1586,8523395679382079217814),(1587,8523413684433464918150),(1588,8892303531561723240583),(1589,972891882211819653),(1590,972894630655205523),(1591,3837386668332997222436),(1592,807170154911494033511581073480),(1593,8523395679932774531204),(1594,14631403599),(1595,1144046262788169902),(1596,1148541614467752086),(1597,37783064370525570580521001),(1598,8389304380),(1599,463906499438460975),(1600,3837386691972967055367),(1601,2089231806845254059076751080964100),(1602,468430992672694351),(1603,9408979012556504359093),(1604,1148538315999994054),(1605,5172564151737207253092909745405990),(1606,140204444541135),(1607,563017030878896181),(1608,1076486768202145926),(1609,123709890928846),(1610,436900845800652817),(1611,436900845800595473),(1612,1013428127953748101),(1613,53332622876737),(1614,4685909879624235933721),(1615,9372026980363782439110),(1616,8302025743299115630788),(1617,1035950524204638342),(1618,905307647540011140),(1619,9187518998432269656211),(1620,7969898762884168753285),(1621,309514329667076999896604573728),(1622,563003286044188752),(1623,1126024165750923445),(1624,9187469457737461080260),(1625,13154680941),(1626,7969817696441138839687),(1627,8191327264458147291289),(1628,131404995559591),(1629,7969808679346279424133),(1630,7969961822626344386713),(1631,8389361717),(1632,569517707998579934010404946054),(1633,69521204589670402100478086),(1634,8486475169636828758163),(1635,508963389319012425),(1636,572019281996005438),(1637,7969961801733610020999),(1638,563009333156831302),(1639,972865490711117959),(1640,7969880755084138324101),(1641,1148524020133937302),(1642,55313890842610679671480414),(1643,896316943308628117),(1644,132506319233197),(1645,116556353568855),(1646,1121527164602957921),(1647,15839584420),(1648,15839584452),(1649,117110136520837),(1650,972895731307823254),(1651,4169401060405856100425),(1652,1017934476562047109),(1653,127006882062471),(1654,8486358058452854882472),(1655,19647295310230786880356356),(1656,136905171460193),(1657,97926828689898649003040838),(1658,1842020078028251140),(1659,232759931426677612220204130308),(1660,161084493905996),(1661,67625804152854),(1662,120960709206217),(1663,16711868617),(1664,1013430876733251732),(1665,1035925232349929606),(1666,7969961830873688367239),(1667,563003285842878496),(1668,563000535318634528),(1669,6376087637),(1670,137454457340082),(1671,990910679573217413),(1672,3837386676580475330592),(1673,887312492832915590),(1674,6509764630),(1675,53330676228118),(1676,69823399119555766512722052),(1677,3763527634444456624153),(1678,1144051208039677976),(1679,1148544913740783817),(1680,77077802691065268636467366),(1682,7933005268139210096788),(1683,8523368657784315347080),(1684,2140029502325107499012),(1685,127007888842916),(1686,129756667912356),(1687,1139548159443837116),(1688,972895731106570390),(1689,972894631594926228),(1690,66196658576715274691739783),(1691,572025878461554743),(1692,549493036112338997),(1693,1013428677710028948),(1694,999917878962176135),(1695,8191327264457945718919),(1696,139104396001444),(1697,972895731106242695),(1698,7674750867053080780933),(1699,4686035998007800373303),(1700,4362526773),(1701,1139528917520589001),(1702,7969961826475842797703),(1703,1130525566757953671),(1704,35738289143833),(1705,972894630990479507),(1706,572025879736934462),(1707,8302007728900203028615),(1708,15503753380),(1709,571992890830938160),(1710,8191327264458146988164),(1711,1085485721992159433),(1712,65289669010057028514816133),(1713,571992890495352854),(1714,571992890495377430),(1715,4686036006805034360880),(1716,999919528296767623),(1717,4169459613797343305769),(1718,1040449724912705683),(1719,76473745587105729365844137),(1720,515043812096705396166329892889),(1721,53330676531260),(1722,569519521424225367597751271558),(1723,532374971835372787530464280708),(1724,999919528296767638),(1725,986407080079573087),(1726,9335137987568781041812),(1727,950367285595668612),(1728,127005875380399),(1729,563017030140936269),(1730,117111478493331),(1731,968384431541919879),(1732,8892290020762841325713),(1733,314474553079719074496963362862),(1734,752158319288533062),(1735,1148524020133838998),(1736,7969952822025367265413),(1737,563001085946994734),(1738,69823436044574056038678660),(1739,959366238378950809),(1740,972885831676248197),(1741,7969961814377993674887),(1742,139653010940109),(1743,132507192058052),(1744,9335178530960543686844),(1745,15053106176229332672544),(1746,16711753752),(1747,869295345343234198),(1748,563003284903239712),(1749,65289853477487868126593156),(1750,423386197419933718),(1751,1144046262788145329),(1752,139100369002632),(1753,72241804197143180798927044),(1754,123705863905296),(1755,38386715538020300621275180),(1756,132506319429828),(1757,127006882062505),(1758,37783433377475084505653318),(1759,83569393803297),(1760,563003285440069692),(1761,110016271317448633482649637),(1762,123709689569481),(1763,1080990362527146057),(1764,423386197889835033),(1765,69827377766453),(1766,563017029805056045),(1767,4169428067156857503780),(1768,139103724478633),(1769,127008023060646),(1770,8855405520568055570473),(1771,8302034750497363517593),(1772,1144046262788145325),(1773,563000534513369133),(1774,391858251249369095),(1775,5963285945831363350983996258435077),(1776,4685909891720541560857),(1777,15838257189),(1778,631418941461512557183219908808),(1779,8523413694331284504783),(1780,22542136057873),(1781,7969961814378463568007),(1782,116010624778388),(1783,139103388999853),(1784,118211795820692),(1785,4503227309700006360497964783501337),(1786,4361238031037185552546585131614233),(1787,76473781971626089083576337),(1788,2576135916889267167259876921819180),(1789,1004372544080191591),(1790,4686036006804967399511),(1791,572025879535558743),(1792,68725986951200),(1793,106115422822452),(1794,1677860872),(1795,591805162583386717836973244550),(1796,1085494518957334694),(1797,6235720156976914792583),(1798,990909030104375444),(1799,423386197419933721),(1800,1148554810352263394),(1801,8522967772538641768473),(1802,436899746289295377),(1803,508960089911697440),(1804,59927746158624),(1805,105007051874326),(1806,8389042212),(1807,8523332621290379026567),(1808,14905478154053365456928),(1809,7969754636150751002757),(1810,1139534415213011092),(1811,65289115526652428863848584),(1812,563012080190726176),(1813,3837386660635610390535),(1814,4362280982),(1815,16174817406),(1816,117110136447123),(1817,40134926082070),(1818,391853303446970393),(1819,47833453633555),(1820,463918595274121235),(1821,33539064520742),(1822,4058752127208774099017),(1823,47832447000584),(1824,2069028635076703936651532179808262),(1825,6644531285),(1826,68727060791341),(1827,562985691240636452),(1828,4464440855001540362265),(1829,116560313360519),(1830,31133160660864922755940356),(1831,4649011904371877331020),(1832,1148538315932745878),(1833,47832447107091),(1834,563017029335531597),(1835,831929559901807477600748306448),(1836,97926828689894800309157892),(1837,7969961813278951940243),(1838,8301994206003069091976),(1839,8818336396986193051784),(1840,1013430327178879126),(1841,9664471073),(1842,139652338819167),(1843,9408879917969928716454),(1844,1080973868241920017),(1845,309519165997522238921828179974),(1846,508963937866604583),(1847,572019281391935567),(1848,1139534415213011140),(1849,307043285955930541509908742220),(1850,999917878961823879),(1851,999917878961578119),(1852,69826371084375),(1853,279807698175818433819364941838),(1854,92368640671769),(1855,38386900045993434027507756),(1856,4027015221),(1857,1022438075987951764),(1858,53332622835737),(1859,869295345343234214),(1860,1071983717189468310),(1861,2068956826090948387987620001529860),(1862,1144037465621504206),(1863,7896165820435117293640),(1864,130857387352233),(1865,17531416839961858464342022),(1866,8523350635138126258308),(1867,4169459613798484222000),(1868,1819489987276906528),(1869,3837359664329499680836),(1870,68725987065921),(1871,4058752127205888016406),(1872,4058752127205888040982),(1873,572013781216305199),(1874,999917878961954963),(1875,572025875844210733),(1876,968389931113570457),(1877,999917329071923353),(1878,309518862880592093428566048812),(1879,4686022496006420889679),(1880,4686022496006420889647),(1881,1040455773166289031),(1882,123325043930958643830816800),(1883,1085494518890553545),(1884,3557171245),(1886,8389304373),(1887,100617461899397),(1888,9408965508355497320620),(1889,15905980557),(1890,27203967239142594794635270),(1891,572025876515315744),(1892,1071983720074371111),(1893,391847256133115929),(1894,9371909829592087273534),(1895,963883583378350217),(1896,7859218306690127929497),(1897,130857387704455),(1898,563003285440143392),(1899,36876001039406278252265522),(1900,968374537145335961),(1901,972895730300821651),(1902,463904850171043881),(1903,53332018855968),(1904,53332018855953),(1905,53332488618001),(1906,29017540449518823783596048),(1907,37783101318059662709833774),(1908,4464575966839121977352),(1909,4685972942113311342617),(1910,8301994206003068993669),(1911,7969952794534355206277),(1912,138553499295951),(1913,4685981958111545188425),(1914,8522967772538641825847),(1915,3210048751038498021398),(1916,549493036447866899),(1917,1787996129121157170),(1918,51682885427219),(1919,968391028141875336),(1920,7969961814378463568008),(1921,53332018651161),(1922,572008833883758630),(1923,391851654649405465),(1924,1139534415213011077),(1925,968391031363133587),(1926,252558206272996199300352745478),(1927,38387232159450402621153321),(1928,414377900197355526),(1929,31131795439656287464644612),(1930,563003285440045109),(1931,436884902143983641),(1932,38387232159441056772317225),(1933,1139531116745236676),(1934,628946084029523218783045869734),(1935,68726725238869),(1936,968378385771577497),(1937,1004372540053184550),(1938,3837251556495415607321),(1939,1035941177416278183),(1940,34156250045217882449068076),(1941,69827377856572),(1942,4685981954812271992864),(1943,4686036006804967137335),(1944,162179173105668),(1945,314474553005990655443782287404),(1946,4685981954812607651913),(1947,7969714099905612619911),(1948,139104394936384),(1949,17531453733450004876681220),(1950,968384432951263385),(1951,30238717452307),(1952,68723436593188),(1953,34088820334630),(1954,572024229798355023),(1955,3099395315889243996164),(1956,314465485176787228646323568644),(1957,98966248267911),(1958,3837359658831538552840),(1959,69826370871355),(1960,8523368657785120546951),(1961,68010268698601747599925408),(1962,2029371555881054167044),(1963,3837283095438514528281),(1964,3837206520499544596488),(1965,4169450593403479105577),(1966,508942496182009897),(1967,860249655597301801),(1968,68726725271643),(1969,4169401045560502640665),(1970,68726724976693),(1971,1787969185918369801),(1972,27203708975711765798461486),(1973,999917329072046233),(1974,4169459613797343174701),(1975,508967238012370989),(1976,8191322758109136871577),(1977,68725987065881),(1978,12483657775),(1979,222105711386670),(1980,436895898267099168),(1981,9408924972110023606472),(1982,30829748429675369062522886),(1983,105007723020320),(1984,1121522759509000256),(1985,4612235519711716900941),(1986,1819524072808636460),(1987,4685981958661636407358),(1988,572025878663061566),(1989,68010194893609953733582981),(1990,76170850008881371339366532),(1991,4464621033075992297545),(1992,210474894029341685010047090692),(1993,1085494518085132461),(1994,554003234286264358),(1995,8523301086196242129030),(1996,8191322751510859112615),(1997,468430992672546863),(1998,67103352950386161726840915),(1999,50583239729157),(2000,534850852799513325920885932057),(2001,4169432579004164341805),(2002,8855473075661977608277),(2003,53332018733109),(2004,10773146266165894774788),(2005,47831507476487),(2006,9372026984761090752713),(2007,4169432591651031146543),(2008,508963938873499696),(2009,1139516820811415606),(2010,35737685041193),(2011,110621398517234025747955790),(2012,140203907670182),(2013,69827377619015),(2014,572025877991931983),(2015,40136536825881),(2016,8523368657784918974599),(2017,5050891984291145745601386200506433),(2018,572010485164662857),(2019,132504305901737),(2020,727940178934492589958258294790),(2021,8523368657784918950023),(2022,22541666271239),(2023,139095737892928),(2024,118209782268051),(2025,1013431426824708302),(2026,77077913330979720920457388),(2027,68726724984891),(2028,292768064733552672),(2029,436896996973273113),(2030,6980034645),(2031,69825297096763),(2032,563009333223759925),(2033,12953026656),(2034,572024230267854903),(2035,140203907670214),(2036,342312608973602825),(2037,4685981960860659482665),(2038,307043285919005528165165137964),(2039,4685981958109330333737),(2040,4362510372),(2041,572024227046481959),(2042,51130847756321),(2043,12819341489),(2044,2292169807571370176393482675994628),(2045,515044718053547153251739172996),(2046,116561655931021),(2047,508966138500735024),(2048,67623992074276),(2049,76171182090807096301387908),(2050,4021858607171692167176),(2051,132504910110884),(2052,1819489987679658030),(2053,4685936895723972141081),(2054,100617462005910),(2055,139104396042404),(2056,139104395755684),(2057,9408911456361728368806),(2058,3136315827283694764036),(2059,30240126869509),(2060,17113776240),(2061,563000536124137532),(2062,8322285632),(2063,15100510272),(2064,68726725247027),(2065,1144053406526062688),(2066,7047507509406495703176),(2067,17114832960),(2068,2292127711867563191954186176897030),(2069,45944494316609227370790936),(2070,3557138473),(2071,16979329088),(2072,3837314620635906121735),(2073,37480722203630075017469996),(2074,103366375415977),(2075,17114603644),(2076,4612194960922965811241),(2077,562985691710447648),(2078,127006747828393),(2079,539807146797449369332682391687),(2080,30240126607365),(2081,247727118711201797),(2082,1040455772226904199),(2083,53332152868889),(2084,1148541612923519040),(2085,1148524020066385974),(2086,684626314707345432),(2087,68726725025845),(2088,4685981960860726730799),(2089,824249995636416537),(2090,1148518522239320087),(2091,40135865606151),(2092,1139528367697231896),(2093,567488191759032366),(2094,1040432131384615062),(2095,508942495712141344),(2096,571987392802971689),(2097,463901001746030614),(2098,10847144917140509089798),(2099,1013416029232005144),(2100,67706967156864590407270454),(2101,77077839584549018143350918),(2102,905329640121639065),(2103,6494042136800291659911),(2104,382838957232398341),(2105,4686035998007666155573),(2106,83568722632727),(2107,572024230469156911),(2108,8892303533760948240520),(2109,436900846203641888),(2110,896316943107244164),(2111,1035927981732978822),(2112,8486322021958314688646),(2113,9371508992730026483767),(2114,4685936918815998386249),(2115,38387564205356126590017558),(2116,37782363340203724858834988),(2117,4648867771589668995111),(2118,508960090381033489),(2119,936859236565573641),(2120,255033179546553311831286497284),(2121,572019281995980887),(2122,10773191302162571132932),(2123,14905541230836763295776),(2124,1139528367697362984),(2125,16980295892),(2126,109960827248721),(2127,16711688288),(2128,55313042229327946379411543),(2129,139101174472756),(2130,53329065615377),(2131,38387195238940656766623769),(2132,15503769639),(2133,15502729255),(2134,869294245831614633),(2135,563012080190693408),(2136,270245117787709446),(2137,15033565217),(2139,124258304303237),(2140,553978492522766369),(2141,1135017062092415026),(2142,571996610354788228586070671494),(2143,67103315556994605969236006),(2144,391835709717291015),(2145,4685968447310448222249),(2146,75264155175732809044598825),(2147,2515298598550982951010975776882732),(2148,563017027993190445),(2149,572025878461538351),(2150,25692699257127271980384260),(2152,5704925261),(2153,626465972009548977187404972164),(2154,38387564205351728073662512),(2155,4169401049959085973511),(2156,4169459609948582707241),(2157,4169459609948582846505),(2158,69827377741871),(2159,572025876515315760),(2160,140203236188335),(2162,4464607518426269147177),(2163,3837251556495415623687),(2164,2576078971043255406898245378867224),(2166,47833118335001),(2167,68725852823612),(2168,9298194951023394496617),(2169,46733808082977),(2170,972891882480279688),(2171,1080990367828746281),(2172,314470926228392185669124931588),(2173,7674777890300112208007),(2174,131956831363177),(2175,40134322102289),(2176,1139540463332327612),(2177,4169459613796068098093),(2178,8322211925),(2179,29140413915141),(2180,7969817686545534091396),(2181,572010483352567863),(2182,139650796011693),(2183,712789),(2184,222105442885678),(2185,126447528517671),(2186,14351859657960319279148),(2187,8486258962214796730392),(2188,15503753325),(2189,1139537157682937943),(2190,436884902144081945),(2191,8892371099301371805897),(2193,124807321936022),(2194,16175079550),(2195,126451958226985),(2196,126455112474729),(2197,1040455768535539844),(2198,9408970011955728621740),(2199,9298239987019668201577),(2200,131949516365897),(2201,1080973869852581973),(2202,51683154124822),(2203,69825095983126),(2204,864791188107345973),(2205,572010484829044787),(2206,563017030140862524),(2207,959370086871089305),(2208,3800421130838347161625),(2209,3800421132487614603289),(2210,810731505945059460),(2211,8264789916149677891593),(2212,14905541203348301398060),(2213,1035911484024823841),(2214,62128917159968),(2215,53331481927712),(2216,571992889958408224),(2217,10201341985),(2218,117661972824128),(2219,4685981958111276752969),(2220,79173226602590),(2221,124258304163973),(2222,968358042658816132),(2223,81923415285894),(2224,9408852906269715611783),(2225,990909030104375449),(2226,3542202751401538994252),(2227,4649079440771954163756),(2228,69827377635407),(2229,468430990793498671),(2230,104465885978647),(2231,628946084029563750630406291590),(2232,69521056831047135743115413),(2233,4464575975085928947734),(2234,1842020079102066713),(2235,123709756711113),(2236,9297807599672186118169),(2237,35737148137504),(2238,15503646772),(2239,1148541614467260563),(2240,16980516928),(2241,64383085325809398305849481),(2242,110621398472192531379150926),(2243,4612194978517299568672),(2244,14942425702990713929806),(2245,68725986951233),(2246,571996610354788228586070671497),(2247,9408961006405741625544),(2248,631421964071223004235155488940),(2249,123315045791160495952724012),(2250,4686035980413802225696),(2251,84023517686049007905202200),(2252,4612194969170645196841),(2253,2576175538829759720132764454305838),(2254,3837283095438514397189),(2255,88859811125186252303917062),(2256,103366240968851),(2257,117106310848599),(2258,2089231806845254059076751081005060),(2259,21103786568223535939442643953273323524),(2260,132506654777517),(2261,53331213230105),(2262,1135023662652203101),(2263,2576175541549842782730036271595564),(2264,314470925601283958557255327788),(2265,959367338091905177),(2266,314470321470447071964445335577),(2267,1013427027972817097),(2268,963875332141465697),(2269,13429734148748377497644),(2270,14362312789),(2271,136903761928288),(2272,16711688304),(2273,16711688316),(2274,11073413173),(2275,4685941425712012869679),(2276,2535578526833688868117143246774316),(2277,7969930302377963323527),(2278,436901396831920160),(2279,65289927318511757412171910),(2280,65289669010055928600780935),(2281,8523368657784785150085),(2282,69827377856565),(2283,1736791),(2284,11073986613),(2285,1085480223628042293),(2286,139652339761278),(2287,1753300),(2288,14228103221),(2289,104465886683271),(2290,8302007728900136337558),(2291,15101075568),(2292,59927410679853),(2293,69827377405997),(2294,1139537163924217958),(2295,1139533865389334624),(2296,314474552378625695109095997484),(2297,1121527712680779950),(2298,628946084324756698403102425256),(2299,5111761503278687556086030524661928),(2301,4362559541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354210c019103d 0xbc04e800f194e 0x3c7204ec5b1208a 0x1a146dd865309b6) (w 0x3c7224fc5b10362 0x36fc4a544db9972 0x2b426a82570ef6 0x1abc13c82579a1a)) (q (w 0x8c01485b9151e 0x144c5ed834f1592 0x434c00585910d0a 0x16c4017849f01aa) (w 0x845b582568053 0x356430586af004e 0x434c7cc802919c2 0x327c0da83fb088a))) (q (q (w 0x1a1428984db0bb6 0xd3c2d88cdd0b22 0x1b6c06a849f005e 0x2212013c02f013a) (w 0x202c67f849f1506 0x35400c8027113e 0x426a013c817005e 0xbc013868509f6)) (q (w 0x3f0c43f4027902e 0x33a40074029893e 0x26c435786b512ee 0x12546f3863d03de) (w 0x268c24f84ed17b6 0x227a04ec5b101aa 0x35401780190052 0xa436d809c8053)))) (q (q (q (w 0x337401389cd1346 0x1bbc40b802f0b62 0x3432013c817005e 0x2f6c5648293093a) (w 0x197434240298b62 0x9e0138818805f 0x1c54007409d8dfa 0x2c341fd8ceb139e)) (q (w 0x1b9c37985b123e6 0x2bec3a683c084af 0x95c0da86350476 0x6d634284ed1346) (w 0x106c6ac8171053d 0x255c4d889b904fa 0x35440a86f303de 0x456212bc5b119ba))) (q (q (w 0xda41b38e650182 0xa4c34080d90592 0x20a41c583e3001e 0x1bcc34285910a26) (w 0x3374223811d0dce 0x1eb443e40d98b62 0x12a441a88930fd2 0x8c243820d015a)) (q (w 0x400c7fe86810b72 0x36467f8f990052 0x26f40f8837315d2 0x11142ed8ceb1372) (w 0x47cc5868c7707f6 0x337406a81b504ae 0x1b9c379809d0b62 0x262014c027102e))))) (q (q (q (q (w 0x24043fc40ad87c2 0x201473189c681b3 0xf8c06088fd1022 0xda41b383c71302) (w 0x283400582c92006 0x2ba434080d90942 0x111c4dc89bd03e2 0x47cc63b83fb07fe)) (q (w 0x1a1406a868312ae 0x337405681b50dce 0x30637988290b62 0xe2c8ad83950829) (w 0x2044402800f150e 0x3542d88981208a 0xfec004916e84af 0x35644de8213031e))) (q (q (w 0x315213cc5b119c2 0xb1409a81511cca 0x26e40f78b0d0bb6 0x3541c7802d0046) (w 0x1b9c37985b119ba 0x25a431e438f815a 0xe3c801896f07f6 0x35412b851304f2)) (q (w 0x6d437386850b22 0x20a42d88cdd015a 0x95e06082930de6 0x176c64f84451f31) (w 0x30440e825709b6 0x1b9c05681b50052 0x337404e80270d0a 0x2082013c8170b62)))) (q (q (q (w 0x276342802989e6 0x257440e40ad804e 0x13fc284827906e6 0x306342882101aa) (w 0x2b406086e51041 0x2b440f8817004e 0x2074066889a8183 0x25920dac50d139a)) (q (w 0x95e446837305f6 0x17c412b88511ab1 0x13fc284887f00de 0x20dc402889b04a6) (w 0x6d400c886f113e 0x205405686850182 0x205c013909f01aa 0x30627f8820815b))) (q (q (w 0x2b406ac6fb1041 0x41147cb4027804e 0x3a44017849f0132 0x9e2d88817004e) (w 0x1d82017cc4b0eed 0x2c1c6ca40998602 0x6d68ba8da2815b 0x2b400781b912c1)) (q (w 0x333c08488ca815b 0x31da0dcc139027e 0x8dc02283ef0cb6 0x9c1598afb18ce) (w 0x163c49b42578b62 0x35bc011872284f3 0xe3e2d88e95207a 0xf8614780e3055d)))))) (q (q (q (q (q (w 0x205220ac56b2269 0x19642dc444799a2 0x13560aa90ae893f 0x35641c689c5096d) (w 0x60c26dc5b10b72 0x1d841948f628a13 0x2092286c1631b46 0x93c1b1458f8dc6)) (q (w 0x17c60b183010b1e 0x1434329c3252075 0x163c01385f102c6 0x20ac40c86db1052) (w 0x3e32286c82b0dce 0x13422f8c5b1137e 0xfba080c101073a 0x10461f685dd0822))) (q (q (w 0x1fe232cc19113e5 0x192c566465b9472 0x20ac34486a71fba 0x207c32d85430dce) (w 0x427c8e086f31052 0x197637d88248c97 0x17d43dd87991a71 0x70c2e086831fba)) (q (w 0x20ac3448489004e 0x1f522fac8a90dc6 0x226c2fa88151302 0x128c32e88071152) (w 0x9a2fac6a30cb6 0x197640a82fd11ae 0x1974357c5f10d09 0x1904351865b0946)))) (q (q (q (w 0x27843ff45f58bea 0x17d632588210bea 0x33482c89e11135 0x196c25185f51052) (w 0x197678a865a8beb 0xad441586e30be1 0x196c35184a3004e 0x143c32e88151036)) (q (w 0x192c40c85f50d0a 0x205413f884c8dab 0x17c236bc6a3004e 0x1b5c3ea86a30946) (w 0x196c25186a30daa 0x196c8de86850a1e 0x163c32086ae8dab 0x192c3ff8d471056))) (q (q (w 0x128c82c880f004e 0x1b5440285f50cb6 0x163c32e88148b1f 0x4164407864b0ffe) (w 0x17d432d84a30daa 0x3cc0c88c5a8b1f 0x163a2facd6513e6 0x3d54160458f81b2)) (q (w 0x9fc0e2464b857a 0x1976665800e838b 0x208236ad15d18e5 0x205236bc7f913c2) (w 0x42c6394715a39e 0x62453846d58daa 0x1d368e188188e47 0x18443738dff1055))))) (q (q (q (q (w 0x206436b89ff19e2 0x462a3a6c7f90e9a 0x367c801479988ba 0x16c435189cd0726) (w 0x1b323d6c6d719e2 0x3562366c63313b2 0x2cfc5ad47bb92a2 0xaae15588148fab)) (q (w 0x163c4258aeb1039 0x1b323eec3fb07fa 0x273438484a10e46 0x243d683fd0fba) (w 0xacc6d28e07001a 0xd3c2c8858f004e 0x16c43fc86a30e9a 0x420a250c6d719e2))) (q (q (w 0x1b5c3a685b11c22 0x240440f84a1004e 0x2b9441544a18ff2 0x128436d88288d9b) (w 0x3fec1088a8e8e47 0x8461208b65017a 0x1eb64d886ef1bb1 0x21fc37790db113d)) (q (w 0x163c4149099019a 0x33c4308874d0942 0x36432d84a30dae 0x1ac429687088cb7) (w 0x33c412b84410802 0x1b5c2c8858f0b62 0x196c287874d069e 0xd8212bc7f90e46)))) (q (q (q (w 0x1347fd82111552 0x180c64f8daf08fe 0xe4c8698ce11bde 0x1a1428388292132) (w 0x369485e918d0012 0x12842c785910566 0x9c391882b0656 0xff41ff87f90e9a)) (q (w 0x1b5c67885b104ae 0x4162108c7f91202 0x31aa12bc50f09ee 0x1ec240447f9b8a) (w 0x12861f383ed0826 0x1046021804f0821 0x143e3448fe510dd 0x1d422c7c25503ad))) (q (q (w 0x34344d386a103e6 0x3c801828f07fa 0x9c15989130b62 0x1a861298f168cb7) (w 0x20cc4428a331101 0x1b5e013821110d6 0x9a391c68f1205 0x1bec289474d9fca)) (q (w 0x1d463428211023a 0x21ba3ddc5b10f75 0x20623eec86d019a 0x1a248fb86110e9a) (w 0x1bc441588290be2 0xacc28987510dca 0x2054108811d004e 0x46fc342474d8d0a))))))) (q (q (q (q (q (q (w 0x26da04ec09d0e9a 0x45445d48c1117d6 0x2723a6c32b181e 0x270204ec6850182) (w 0x142434240c18b62 0xac2284c8150dfa 0x296c3dd85b9138a 0x134c1de865b031a)) (q (w 0x427c04e465b9226 0xacc32d8512813b 0x1a14108811d004e 0x16c437e809d0b22) (w 0x196e40a86f30dce 0xf1c34281c31566 0x20dc276865a8ea3 0x1d463a883c70d0a))) (q (q (w 0x205437986fd0d5d 0x14263a886f30a12 0x14243738e131055 0x14260138211013a) (w 0x49a357ce690fe1 0x84401380fd15b6 0x1424108809d150a 0x60c24f8cf08ea3)) (q (w 0x127e40a809d0b62 0x1bbc415850f1145 0x4314308889f231e 0x1d44437883719e2) (w 0x14241e3809d004e 0x1d463448fe48a1f 0x1eee04e91ab0421 0x21043a8c7511055)))) (q (q (q (w 0x33c43778e110c22 0x142441880270b62 0x55c53287bb013a 0x20d4108809d0a8a) (w 0x1a1428784ed0f76 0xe8a24fc49f0a1f 0x144a3ddcf7701f2 0x1c242d880c11ade)) (q (w 0x16443428211023a 0x205428483c7013a 0x17c2060c49f0a1e 0x2054342818309b6) (w 0x127c06086db0307 0x140c44940c18a1e 0x351c43f449f910a 0x9c28184ed1112))) (q (q (w 0x136e060809d0d0a 0x225c67f8d471119 0x1bbc41584db10fa 0x30404e80270dc6) (w 0x3048e088fb093e 0x227a24fc6850d06 0x1bbc26dc88509ee 0x127c0608685019a)) (q (w 0x384430887508a13 0x20a401385b119e2 0x30426d809d0a12 0x378428644db8d0a) (w 0x27424f8211004e 0x384c366449f89b6 0x21d443584f710de 0x84401391c1093e))))) (q (q (q (q (w 0x127e060809d0d0a 0x3f6c26dca9b1055 0x384c0138211013a 0x14260138211013a) (w 0x21fa286c6191dcd 0x60a287c50309da 0x60e24f86a30c82 0x20cc32d84d510d5)) (q (w 0x143c0c18211093e 0x144e34280c10a12 0x31542b9914d1265 0x135443786e71056) (w 0x13dc446883702ae 0x143c24f854b0a26 0x60c10886850182 0x20da0c1c09d0a12))) (q (q (w 0x2a8a284c83309ee 0x2742c8865b0dae 0x128c414849f0c82 0x1a1427b80c10306) (w 0x13dc2518815071e 0x25fc284438f8d0a 0xe3c379886f02c6 0x3040c18829019a)) (q (w 0x844342809d093e 0x24c6d84509804e 0xcac52587eb0a12 0x127c43f86db1056) (w 0x2054379886f004e 0x3040c18829019a 0x207204ec09d071e 0x206c342809d0a06)))) (q (q (q (w 0x13dc40d409d8182 0xa64108811d0842 0xa6421040c1813a 0x84408e809d0307) (w 0x16c42e98ce0871f 0x182c5298afa8843 0x258c21090d309ae 0x13b406083c707fa)) (q (w 0x36c33f85b1071e 0x27414c82970016 0xc6a14bc0270566 0x1eb435d86f31ba2) (w 0xa5c20086090db6 0x16c404e82990cf2 0x3f9440c429799e2 0x1bcc2698d0d0d0e))) (q (q (w 0xa5c36d882b193e 0x16c46788611004e 0x55c5014297871e 0xff629988750637) (w 0x58c09180f91e21 0x10845a488928843 0xff40b1859d0ae6 0x1bcc6e8837b1056)) (q (w 0x14cc2d880c1004e 0xe3c2768211052e 0x1b6c35a91f48183 0x3042d8809d0532) (w 0x1bbc4108cf1052e 0x21c2060c38f09e6 0x1b6c31e8cf11a92 0x7cc279809d004e)))))) (q (q (q (q (q (w 0xe3c37780c10de6 0x20ac32c8afa8183 0x4742798aed004e 0x2741c784ed0422) (w 0x1bcc40c80c1191a 0x86410040c18d0a 0x7ce2e081911efa 0x1a7a108cc890801)) (q (w 0x47044354295852a 0xdee1ba8db6852f 0x20a404e8ad1004d 0x1b9441540278182) (w 0x3060138822813b 0x5061c391770281 0x44521c7c19b1b9d 0x34425e43fd864a))) (q (q (w 0x33ca068c6970ab6 0x15c44f444218bf2 0x134e1c88ae6893f 0x135e228856f0b35) (w 0x2052260c4c11029 0x19dc25f44f796de 0x14260328124897f 0x11ae239846b236d)) (q (w 0x3e0c2bb83311b15 0x39e45908b7f1802 0x2c0c23f44738d12 0x186c5e786548a27) (w 0x44f461489f08ba7 0x15b434485431612 0x46547c245f18ae6 0x15ee877857a8cb3)))) (q (q (q (w 0x23a232dc72900e9 0x233440a46978656 0xffc2c38de48d3f 0xa3e14788148d6b) (w 0x3d22366c5370b39 0x1b5e58484d11c6e 0x1c2630d8bcd0ca9 0x2b3a394c2f51d01)) (q (w 0x1ca43ad87170506 0x29e436b83cf0e12 0x17b421b805b0d12 0x1d4686a83608daf) (w 0xe061cd85e70701 0x305a3d6c20316c1 0x7e480047e982aa 0xbe470c8363191e))) (q (q (w 0x291422b83d88fe3 0x3b5c06484ce9063 0xf4438b916b2052 0x1c243958f83079e) (w 0x1a242f9861b20ee 0x1cae033805d086e 0x27c4419c5531b15 0x1cae21b872b1dce)) (q (w 0x1d6c38e80c91df5 0x13341e791990ebe 0x15d4265915721ba 0x174344872b091e) (w 0x5f440a472b80ce 0xaa6154881482fb 0x2052156c2ad1029 0xc4c40a430d861a))))) (q (q (q (q (w 0xabe15788148627 0x3b2158c2b11029 0xa6407840ed8532 0x37e06f881481e3) (w 0x2052071c0e31029 0x3ac40a40e581ca 0x6060c0881481d7 0x2052145c28b1029)) (q (w 0xa9440a42a38546 0xa361468814854b 0x2052188c3111029 0x63440a41898312) (w 0x63e14c818e831b 0x205218ec2990639 0xc6440a42a7854e 0x20d652688148633))) (q (q (w 0x36a41ec9d31029 0x2cdc40a40db8532 0x21365a088149097 0x2052172c2e51029) (w 0x270c40a485195c2 0xd2e1a588149197 0x2052466cb571029 0x2a3440a48e99636)) (q (w 0x244e5a2881491f7 0x20524a8cb471029 0x2aec40a49579656 0x25865c3881492bb) (w 0x20523ebc7d71029 0x30dc40a496997ea 0x23d647a881492ef 0x20524bfcbdf1029)))) (q (q (q (w 0x2ddc40a49419282 0x266e6898814931f 0x205206ec0dd1029 0x365c40a48f191e2) (w 0x26c614c8d7e934f 0x20524d9cc611029 0x396c40a4945928a 0x26fe65d88149373)) (q (w 0x392a4e0ce311029 0x32a440a49c38532 0x274e75f8814939f 0x20524ecd00d1029) (w 0x41a440a49e193de 0x28267ea881493df 0x2052506d05d1029 0x42dc40a4a33a06a))) (q (q (w 0x293689f88149473 0x2052529d0ad1029 0x36c440a49c99392 0x29c6768881494cb) (w 0x2052494c9291029 0x2b7440a4a8395f2 0x6614c8018951b 0x2052547c2992289)) (q (w 0xc5440a4a9b995e 0x2aa66368814862b 0x205249fc93f1029 0x321c40a4aaf96da) (w 0x296652c88149567 0x205253fca7f1029 0x2b0440a44b38966 0x85610a88149577)))))))) (q (q (q (q (q (q (q (w 0x34d2560ccd91029 0xa647a54ac98532 0x295e52b8814959b 0x205256dcce31029) (w 0xf6c40a48ff91fe 0x9be137881487b7 0x205256ec2992305 0x335c40a4ae19bda)) (q (w 0x3a6074881495cb 0x2052574d1b31029 0x12dc40a4aed9e7a 0xf861f08814896f) (w 0x20520c3c1871029 0xa646d54af9a342 0x2c3683688148533 0x2052589d1a91029))) (q (q (w 0x170c40a49e593ca 0x20564fe84a88b87 0x22424fec017002a 0x163a58dc895004e) (w 0x3e47e6458f8bde 0x2cde2d8915a9657 0x1b1c46784311205 0x380c4964b418d12)) (q (w 0xf5a5a2c371125b 0x4925a3d1691f76 0x41c41504b579726 0x75476483d696b7) (w 0x27c46e68a4896cb 0x2db60358e0496d7 0x9fc15f90611e75 0x5dc0b989e3065e)))) (q (q (q (w 0xb4c5e68f6896df 0x3cac75786511ec2 0x1a247c18b2116fe 0x281e50386d896ef) (w 0x2c6e58d80cd1139 0x5125c3c4f1188d 0x12544c941458a52 0x19ec4bc499389d2)) (q (w 0xfc402389411576 0x16ea5e7caa907ce 0xa340fa4bdf92a2 0x2dec0678d5c97eb) (w 0x31e42c184951e12 0xbc404c4c2989d2 0xec46b08d188133 0x137c33d8d1e986f))) (q (q (w 0x439c38e4c5b8762 0x5b44e74c618d7e 0x35cc8bd8f8498cf 0x1c5a635c15d0f1e) (w 0xc9c3ad90c10d9e 0x35cc8bd915117d6 0x2b348af46cf82ba 0x2b640a08d010932)) (q (w 0x100478588f28283 0x2b6667e855d0aae 0x25e41f48e7722bd 0x317c2c08495070e) (w 0x155c27884011b8a 0x2b6656c8cfd0aba 0x276e6d689db09a1 0x276a636ceeb1d3d))))) (q (q (q (q (w 0x276e07e8b270d86 0xc4c76184b30145 0xac4018895102d2 0x6344e7808b0716) (w 0x12ce196901c8147 0x39c46988e6112e9 0x30124e7c49509d2 0xc2458f4b279f5a)) (q (w 0x27e45d191c8963f 0xafc640892a9747 0x401263bc671091a 0xe0c6dc4c8782e6) (w 0x12ac20690e8991b 0x103c2ff4c9f894e 0x32a66068936994f 0x16fa657c05903ad))) (q (q (w 0x5a41b84cb988ca 0x1514501426384c6 0x31de3368c769977 0x332e112822913c5) (w 0x33462f782450caa 0xb0401e82870209 0x66c2f48be1132a 0xcac3ad8a0b0e6a)) (q (w 0x7a46538f6499af 0x16f410b8030994f 0xbec43740318316 0x85e33586a88317) (w 0xb6a66cc54b0d59 0x159a16dcd8511aa 0xe1c05d4cdd8826 0x235424b867b0a0a)))) (q (q (q (w 0x3b8a05dc2db1b0a 0x371481f42db88c6 0x458c1c391770aba 0x36446c2800f00fe) (w 0x2eea46ac5050176 0x261c386446f88de 0x14455b84810d0a 0x361400788d50872)) (q (w 0x458c20985051b22 0x3c03f83ed0176 0x2ec2828d911b0a 0x3c03f83f1070e) (w 0x14146c883871b0a 0x32941f844818176 0x2eee73185a291ab 0x11ec22585331042))) (q (q (w 0x36146c888d508fa 0x141424080bb22c6 0x2aac45140bb870e 0x1fd4702880e8903) (w 0x23564c588ae8a0b 0x32963f68e05100d 0x1412671d04d0b45 0x329402b80bb1556)) (q (w 0x11f423684010ab6 0xf9c02b841308f6 0x104e05d838707da 0x149c4bc89391a19) (w 0x34ac2968567092e 0x13140098ef1078a 0x219a282c5910826 0x2614094455b844e)))))) (q (q (q (q (q (w 0x352c16e49858b46 0x261216ecd5f070e 0xb74407898582ae 0x14cc05d83871556) (w 0x32944c28804994b 0x14cc05d83870a0a 0x26162af91ee8a0b 0x3bc41e291d91a55)) (q (w 0x14144c28413115a 0x32960af8128930b 0x4a2675c5b1223d 0x7641658227153e) (w 0x15c0b88209031e 0x15c0498ca483b3 0x19842d480be953f 0x16fc5a58a9f012e))) (q (q (w 0x354c06780d303b2 0x11ec6d980bb001e 0xf142218701070e 0x1f448bb855d19d6) (w 0x25e204bc413130a 0xe1c046801f15ba 0x34c04b87f881a7 0x25e05d89850fa2)) (q (w 0x76629291db0acd 0x37c40698a8f17ba 0x2b6405d82dd115a 0x2f72069c505012e) (w 0x16fa067cdf1019e 0x3c01584438cbe 0xfc466e8525019e 0x37c456c82dd01a6)))) (q (q (q (w 0xfc204bc387012e 0xe1c00f802b0886 0x2a3c27040cf9be2 0x12546f880bb019e) (w 0x2b6416e81d8819f 0xb740678685117e 0x14b41e240cf812e 0x25c41340d387f6)) (q (w 0x1bec3778ef0812f 0x33c04b8027078a 0x1f442b340978826 0xa6433d8081191a) (w 0x2b3456489791afa 0x2ec1c380970012 0x126467480ec812f 0x25c25d84c30cf6))) (q (q (w 0x246a04bc0bb070e 0x10044d8800f08da 0x472a067c3870932 0x3a076c40108da) (w 0x7661c380971552 0x3b60768475040d 0xa6651c867b11e9 0xa641c380ed03b1)) (q (w 0x338c40340ed812e 0x1fb43d4883883b3 0x2ec22581d91776 0x81c23e853322ee) (w 0x12ec5548299001e 0x3b424b8387012e 0x284c552885e85bb 0x32e433181e28827))))) (q (q (q (q (w 0x81c023805305ba 0x25c5548299001e 0x398c3f642dd870e 0x112c0ec812902a6) (w 0x2ec16e83ed00ae 0x125c25d853322ee 0x3b4007820708fa 0xe1c04b8aa90532)) (q (w 0x1fe40b087de812f 0x1fe2076c47d0176 0x2ec23e80ed1cfa 0x3b46e5846481db) (w 0x81e1c386c083b3 0x81c14cc6eb1031 0x76441580ed08ca 0x16fc33181e483b3))) (q (q (w 0xe1c07683e503b2 0x45e440741d9812e 0x20140b087ea85bb 0x145216ec2dd0026) (w 0x404465c85b702e2 0x14cc41483870c06 0xb74076844b0b46 0x25c275847d03b2)) (q (w 0x25c27e88210176 0x25c27e882081db 0xb7604090fa83b3 0xfac21f8ec12101) (w 0xb3a16ec62d05ba 0xf961f580450086 0x16fa221c0510f69 0x26aa23ac6070312)))) (q (q (q (w 0x285448c8fbb0b92 0xcc42a385371c1e 0x3f42b88f8913e2 0x180c2fb86411052) (w 0x14162a589f08987 0x17dc0ec84c3101e 0x228a261c0bb0c06 0x25c27584c30a0a)) (q (w 0x130e30185f703b2 0x62e45186f70315 0x16fc0b882271971 0x203a2b3c3870986) (w 0x423c2e745a9828e 0x17a42e4c19b03a6 0x31b232fc837113a 0x198607e85e90336))) (q (q (w 0x105448c81991761 0x1a246d68d83142a 0x3f42b88661116a 0x16a400983c71026) (w 0x159c32f80130ae2 0x33842df85ad02e2 0x2ec1c384c30b6e 0x764076809709d6)) (q (w 0xe1c2e488228987 0x159e894881301da 0x171c720825b1169 0x3f451b82bf082a) (w 0x96e33686670cde 0x151c29b8e3b1ed1 0x105c35386a903a2 0x445c407819b118e))))))) (q (q (q (q (q (q (w 0x17dc12d87fb1012 0x19b42d68ddd0b6e 0xf1c2b3866f0cce 0x4c05d81d9070e) (w 0x1ffc19d875684b7 0x7e431186eb0f8e 0xfac02b81d513ae 0x2ee42e683950742)) (q (w 0x202488b880f0336 0x105e32087fb1022 0x408451b85951ae1 0x3f470782bf0ce2) (w 0x159c88988128acf 0x17dc20b88290bee 0x5c44cf85bf0b5a 0x3b405d838704b6))) (q (q (w 0x96e00984c303b2 0x1a1c2928a090d01 0x1a9c3ff84010536 0x14cc37585672042) (w 0x26841ee81910466 0x24447f3882f1f72 0x5c441585f71a3e 0x14b46708f931052)) (q (w 0xe1c12d85b11a56 0xacc26181d901da 0x13ac40f80130176 0x391c232425b812e) (w 0x13ac40f429b82e2 0x2a943fc43dd812e 0x15c13981de882f 0x6440928d171032)))) (q (q (q (w 0x105c3fc88290ace 0x4c07685bf0bee 0x13ac0ec825b07ba 0x77e1c380bb012e) (w 0x77c414829b0531 0x77e1ee801304b6 0x77e0ef84c31055 0x2a9a067c497019d)) (q (w 0x14a4375893b063a 0x96e1a4869b0a4a 0x30c214dc0bb0ff1 0x27c42fb86650c22) (w 0x13ac415882904e6 0x1bac0ec80ed012e 0xa8218ec6f70a66 0x404400981710316))) (q (q (w 0x25c27583870d46 0x219c10388588317 0xf760798d14840f 0x1c1c10383492246) (w 0x3f1c0ef84fd0b6e 0x7640c5829b070e 0x81e04b8503063a 0x105e34386a71051)) (q (w 0x9f414f44978a66 0x5c424b85b30d02 0x62c10385f7095a 0x57c2ce4497812e) (w 0x18b40498ec10ad2 0x14cc12d840105ba 0x2a142ce415f8cea 0x14cc275815f1cca))))) (q (q (q (q (w 0x219c7f0885882bf 0x125c695899f02be 0x62c10385f70c0a 0xe1c7e3829b063a) (w 0x77c0ec80ed012e 0xa64415415f8a66 0x14cc4f88fe10317 0x40442df85f71052)) (q (w 0x3a1c3834207870e 0x16dc332867d1a06 0xa642fb82b68533 0xfac00483ad0882) (w 0x3b41c3818f0042 0x20ac299850302be 0xa6604b84fd040e 0x2a4c68682c5149d))) (q (q (w 0xf1429384810b62 0x76441582990802 0x841f580d3095a 0x25c27580ed070e) (w 0x57c103818f0012 0x19e457e82c88533 0x1004220843f0db2 0x34c14c834904b6)) (q (w 0x63c004802107d6 0x2ec07684eb070e 0x34e0af8207012e 0x33b212dc6d119d9) (w 0x19f412d882b2372 0x181c10485b70c22 0xe1c06981ef1f26 0x25c0ec80ed09d6)))) (q (q (q (w 0x1dba069c15f040e 0x128c06981491fe2 0x5c404b84eb0c82 0x34e0ef8817040e) (w 0x217c3fe849f10d1 0x77c0ec84eb0176 0x207a0afc0970a66 0x119c38382078026)) (q (w 0x13ac32083c702be 0x34c04b84fd0a06 0x14cc20b8a9a82bf 0x1b740698097095a) (w 0x20a214cc5f702be 0x16cc15882eb0d5a 0x57c36e84b50532 0x17dc04b853301a6))) (q (q (w 0x1ab418188188533 0x15ac52442b78a66 0x16746848bed0812 0x208c6df85e90b46) (w 0x206429985ad1026 0x16dc4148641056e 0x45f41c3881f0532 0x2ec25a835f09d6)) (q (w 0x34c1e3864108ce 0x25c0af86dd03b2 0x205a069c1df102e 0x18b461a415f83be) (w 0x96c10441df9946 0x181c2db85bf0cfa 0xe1c0f78fc71f26 0xf92104c15f01da)))))) (q (q (q (q (q (w 0x1341f5425b8886 0x9840d48081047e 0x267c0fa818f0c5e 0xe1c12d867d0522) (w 0x57c104834901da 0xd244aa818e8533 0xa64520815f0412 0xade05d809709d6)) (q (w 0x267a0efc1df0789 0xa6452082b72246 0xd2404b84eb0176 0xfaa14cc15f0412) (w 0xac00f899f03be 0x13ac1c382990012 0x8241a480ed012e 0x16c430641df82be))) (q (q (w 0x12c40af820903be 0x315c40741df812e 0xe5489d829e8413 0x4a410442998902) (w 0xfac6c480571cc6 0x2ec24085710532 0x5c404b84eb01da 0x7640ef882b0c06)) (q (w 0xe1c2db8607031e 0x1202015c99f0056 0x25c27581d90a2a 0xac2d980d302e2) (w 0xc8c07991228413 0x8242b886c911d6 0xac0af829f0cd6 0x7640ef882b02e2)))) (q (q (q (w 0x404455588288057 0xae0ec83870056 0xfe479987a30ec1 0x17a429b8547060e) (w 0x20dc7b289f11e56 0x20ac4ea88a3113a 0xe5465184411d82 0x2494004802107d6)) (q (w 0x17dc30186070846 0x121c4d080cf030a 0x267c2db8c8d0cee 0xe1c0158e831c1a) (w 0x764076809709d6 0x1fd2015c15f01a6 0x203c420887917de 0x104224861116fe))) (q (q (w 0xfac415848500f6 0x96c1d783230692 0x12644d08603001e 0xd7c2db8c8d1472) (w 0x13f405d8e831c1a 0xe1c23a80d301da 0xa2c1e3864108ce 0x25c275815f0056)) (q (w 0x16dc15391008083 0x34c1c386032022 0x20aa067c0410056 0x34e19183491d9a) (w 0x25020efc5f70a09 0x11d407680d304b6 0x104275828b070e 0x25c0af802b03b2))))) (q (q (q (q (w 0x209c015c0cf1052 0x3a020c0970a06 0x1ec237409781c6 0x33e583869e80f7) (w 0x25e6f889b3012d 0x1ab435586451639 0xe8457884ca81a7 0x2462076c56f0c2a)) (q (w 0x3c4c14f415f8ae2 0x15c40a341d9838e 0x82632c835c828f 0x14dc0fe8c0f1951) (w 0x58c34983630a8e 0x1a2417e898b191e 0x96e2b686cc83fb 0x1c6c62590cb172d))) (q (q (w 0x3f143de87c11492 0xa6610286a50bfe 0x3a4a15bcdc5179d 0x8141ad42c5807e) (w 0xa62127c24f0ca2 0x150c4f88d8305a6 0xa6634488cf227a 0x30aa16ec5511891)) (q (w 0x17ec18ec9372112 0x1174656435b9e56 0x7e60fc89d086bf 0x3e3a1d6c4272325) (w 0x113c32743af88ba 0xdcc0b88814878b 0x21121f2c5b70b72 0x39b47ca43eb89ea)))) (q (q (q (w 0xd7220bc6130e12 0xe7c788446f9fb2 0x15cc2a185f108eb 0x1e1c63844818bce) (w 0x308c36387570cce 0x2f3410d8f94890b 0x109c7b68fb0892f 0x12b630f8b7e893f)) (q (w 0x12c624e811309cd 0x5e4245837519f1 0x28a425384ab0036 0x278c01d88ec896b) (w 0x132e1ba84aa8987 0x1ccc7818db7232d 0x24ca282c48b0eda 0x441228ac4ab080a))) (q (q (w 0x11e41f545279a8e 0x156463a8f1087d7 0x439a23cc5330ac2 0x1dac3d245298be6) (w 0x1bc44064559903e 0x159e24e87e08ac3 0x209a2d4c0c1104d 0x1d6440e45b38df6)) (q (w 0x17c685182aa8b93 0x6041584607851e 0x112630884488c1b 0x7d2316c6ff104d) (w 0x761fd801d0156 0x421a055cc610ebd 0x3fcc4f1462f81fa 0xad488246598662))))))))) (q (q (q (q (q (q (q (q (w 0x2160428812856b 0x13dc0be8b070fb1 0x197e14589c9106a 0xb1a331c8cb1465) (w 0x15dc21746c1a04a 0x204a217d1690c3a 0x28cc40946d19d22 0x1dae2a189f88e0f)) (q (w 0xb3a3b7c32b176d 0x3d451a44dd89ba 0x49401b89a88f47 0x1d043a587a3142e) (w 0x3a9c8a4474b8f42 0x317442e47a98662 0x1f462a591ac8f6b 0x1f8644c80cd1149))) (q (q (w 0x1fd62ec906b0bb5 0x217a3fdc38b1a4d 0x4da40ac85d221e 0x9fc3a541378762) (w 0x1945c98bf28e97 0x20be0948123229e 0x159241bc4651025 0x1a7a2b2c3fb07fe)) (q (w 0x30ba41cc98f1482 0xfe41048099179a 0x59422d825b0f1e 0x51406e41658d12) (w 0x25144cd800f061a 0x33920a2c75905ca 0x43c09d8209808e 0x51212dc4ef0eb2)))) (q (q (q (w 0x116e172825b0722 0x7944094841903e 0x3940c682b083cb 0x15444a887b6908b) (w 0x212c17580230f6f 0x4fc414881d0042 0x20840b686f909ea 0x231e420881f01ca)) (q (w 0x13d40b689b9001d 0x24663eb881291d7 0x231c48dcaf9001d 0x24ee1758c7c924b) (w 0xa3c2f88829124a 0x23ac447800f01be 0x231e420881f118e 0x4f473b85691641))) (q (q (w 0x22a4309872f021e 0x1b9c45386fd115e 0x9c27d86f31052 0x249652c80ce91d7) (w 0x25561de83170a55 0x29924bcce551d59 0x179c5f0498580fe 0x267e2e188129337)) (q (w 0x296443049a18be6 0x26c633e82aa9353 0x15444c58e67115d 0x428c189830d1052) (w 0x5c415449b385d6 0x204c7e581d70cfe 0x43c02b807d0262 0x27464898eb29393))))) (q (q (q (q (w 0xa340ea8b91228d 0x22044e882a90322 0x7424e8c8130482 0x204c4e881712152) (w 0xdc42e18241077a 0x361c45588811342 0x6dc4d945c391d6 0x223c1de85c314ce)) (q (w 0x428c63e8828836f 0xa3415445c385d6 0x1b40b887ed1722 0x9040cd8ee903a2) (w 0x24b440949b38bce 0x229c2e183711366 0x43c34f8861036e 0x23ac4558d871102))) (q (q (w 0x1b4c88641b7911e 0x2a0c33f805309ce 0x380c0fa817d14a6 0x170e159810f00fa) (w 0x12a40e9854f1fd1 0x19c415481711e22 0xb0415d80c904fa 0x204c0cd899b0732)) (q (w 0x361c44080330b86 0x170e47588ab0646 0x43c09a89b1167d 0xef485481d2925b) (w 0x2dc42ed49b382e2 0x20a435d8b4b06ce 0x121c2538af50a66 0xb8c03686810fda)))) (q (q (q (w 0x16c40c481f51366 0xef4004892d054a 0x296a152cd871102 0xa94171c2b11226) (w 0x22044d085c3114e 0x6dc47588ab1b0e 0xa966c3899f111e 0x19ec4d8813109c5)) (q (w 0x43c1de85df00aa 0x1f462088128b87 0x266c41b45df80ae 0x5c42ef8055072a) (w 0xaec13e82a88d03 0x1a0483788130336 0x8e411785c3114e 0x43c15289970476))) (q (q (w 0x22044d081b70646 0x26a447588ab1b0e 0x2104463872f036e 0x154446a422f903e) (w 0x428c1898829067e 0x1cbc0db822f05d6 0x231c420881f111e 0xbac63e881c836f)) (q (w 0x8e657d8b38845f 0x21a412a8d671e21 0x8ee42d88650fc6 0x15c4e48ee91045) (w 0x2d4212ac07d1026 0x8ec12a8241172a 0x1c0441f881d0aa2 0x160c409822f0c5a)))))) (q (q (q (q (q (w 0x39dc03b807d0ad2 0x20a4667813d1bd6 0x5b437c84f51b0e 0xcc08781b70dfe) (w 0x6de40f8841118e 0x166c5ca80b70fed 0x90403b854b0b3a 0x3c04187f6845f)) (q (w 0x16742cd8b95016e 0x150c40e40b78482 0x51205bc0b70477 0x8bc05b825581d2) (w 0x1edc44c40b79372 0x8c175854b1316 0x3c07280211096 0x2dc2b48e7704aa))) (q (q (w 0x29843fb40b79372 0x152c4c5822f9116 0x956425808305d6 0x2264147893b0555) (w 0x1ecc31042a5801e 0x74c12e819b0ec6 0x1c0c0b886c70c82 0xbac1b882b10646)) (q (w 0xd3c5f2898b1f8a 0x90435186830b22 0x8ec40d8bbf0d12 0x15c04d80af054a) (w 0x2dc27782550262 0x19fc15542559026 0x2e54175856909ce 0x11c117823b1316)))) (q (q (q (w 0x4c4097825500ee 0x2de12080b709de 0x5a43ef8a611035 0xbac5eb40b7816e) (w 0x51406f887d14ae 0x2dcc03b8083001e 0x2e32097c6eb0a96 0x166c1ca810b093a)) (q (w 0x8be22e8a0f001e 0x19ac35582eb0551 0x74c15d817104fa 0x86e02b821b043a) (w 0x20c1178bcb17a5 0x15c1a780af00ee 0x29845e940af97ca 0x8ee5f2834f1796))) (q (q (w 0x2bc11d8a891775 0x1f42057c12f0436 0x1a8c0578533128a 0x4be0c4833e815f) (w 0x2be40980af016d 0x3c24e8a9709c1 0x152c5768151025a 0x2bc03f84f90116)) (q (w 0x208a057c1b7103e 0x1fc05bc00f1ada 0x86e14782ac825b 0x9560b8823b81be) (w 0x109c204831d1039 0x16742d1868d0406 0x152c73186ab0d5a 0x8c04182eb05ca))))) (q (q (q (q (w 0x954007425d9096 0x75c0ea819304ba 0x2b8212ac81300ae 0x15a473b84e70262) (w 0x398c023810f0b3a 0x5c412a80770a96 0x2bc02b881303ae 0xe4a057c1b7103e)) (q (w 0x16ec3028023028a 0x2ce42d88b3f19be 0x3a098c5ef104a 0x8ec00742559ada) (w 0x204c098808b00fe 0x204c2f4812c8263 0x372096c1310042 0x1bac147849d05ce))) (q (q (w 0x2ce42d88b3f001e 0x20940988021025a 0x204c40f80af0bde 0x119c42d40af8d46) (w 0xaaa06ec5ef0be6 0xa3c434898b05d6 0x3c3da86eb01be 0x1f8a096c6a3028a)) (q (w 0x976041813194c2 0x4b43da822f10c9 0x1a8c42d825d028a 0x1a7a096c81300ae) (w 0x4b4088822f94b2 0x2764098885a825b 0x4b40878077008a 0x1a7c1a08d76825b)))) (q (q (q (w 0x1fc40b811113b2 0x207c057812d0116 0xc4c0c340af836e 0x13e407280a2825b) (w 0x28e40f896d103e 0x152c21a8a9709c9 0x4ec73180e501be 0x207c27c80a3130e)) (q (w 0x2922051c0af036e 0x122c40d835f089a 0x27e42048205094e 0x17245eb85690b36) (w 0x4c60db854b0146 0x2b9427384871531 0x91473d4187821e 0x10cc2188739066a))) (q (q (w 0x166c3de87750ebe 0x1c44003871d0d4e 0x19a42468fc5089a 0x12ac2538f1106f2) (w 0xcc5eb830b05ee 0x216c0db854b069e 0x207c06e88f1030e 0x2ee444140dd836e)) (q (w 0x61e2738395077a 0x1cdc08282d51f21 0x43c0c38379000e 0x121c255811d0066) (w 0x814253848d0cda 0x19a4355881f001e 0x2ce2003c9f9094e 0x12ac1b9800719c2))))))) (q (q (q (q (q (q (w 0x39406e89f90bee 0x17240db854b01be 0x1e05188130262 0x32ca06ec45b1039) (w 0x4c653686ad06e6 0x150c0c682b105d6 0x4d4085810f001e 0x2a24357418781ba)) (q (w 0x5a484e85a284bb 0x3742a1818702a2 0x207c05780a3000e 0x3b843f34007836e) (w 0x15a42a2859a8147 0x43c09a804709ce 0x19fc147818d001e 0x97485185f10562))) (q (q (w 0x56c7e287f6815f 0x28c2a285a31e22 0x37c007803304ba 0x3b7a051c1b701ca) (w 0x97405180af02a2 0x207c0db80071052 0x28e00388290dee 0x141415d83750165)) (q (w 0xebc32b8f5b0d86 0x2c92057c6710ae6 0x6440cc85b11d8a 0x1b0c30982bb1046) (w 0x12340578a5521b2 0x15cc2b686710cd2 0x206c4128817094e 0x204c569859b1056)))) (q (q (q (w 0x28c0b486f72146 0x28e0db80071052 0x28a057c0df0c0d 0x43c11781b70a8a) (w 0x428c40f8845001e 0x28e0038829015e 0x1dc1a680a90149 0x1c52052c1690012)) (q (w 0x1d6427780a984b6 0x20a440f90a3103a 0x151455a40b3800e 0x5a437b882501bb) (w 0x2e0a0c3caed02a2 0x2cc0c380a30dee 0x1c4148813036e 0x1c41486e1103e))) (q (q (w 0xdac72f86d8800f 0xcfc13784d914ce 0x6040448e230c1a 0x42c087800f025a) (w 0x2ce731859c8147 0x1f404487d7001d 0x2792051c0a3026a 0x76c02984e70cfe)) (q (w 0xcfc369836702fa 0xa9c1b5906e830f 0x1f40c38b4514ce 0x39406f800f021e) (w 0x9742d140a38146 0x5a45868151030f 0x1b84414854b0146 0x207c00381b70dd6))))) (q (q (q (q (w 0x11944ad80068147 0x37c3eb42a5800e 0xa94044807d001e 0x43c70542a5800e) (w 0x2bc851860d001e 0xb9e2a2881c854f 0xb9a18ec54510f9 0x457469243358a72)) (q (w 0x2614007434d8c1a 0x2bc851834d01ca 0x5440b48186869b 0x61a1b3c34d066a) (w 0x380c05241879cc6 0x428c0c3827106e2 0x2a3405780e5001e 0xa9c072800f021e))) (q (q (w 0xcd4057834d06ce 0x1a0c2c88702814b 0x1c05182a5014a 0x209c003c1b7103e) (w 0x29612d81448147 0x138a057c1111199 0x26fc32e4145886a 0x61e27d81691372)) (q (w 0x15a4059c7d10165 0x3c087813d1cee 0xba212dc0a51372 0x1f442cf42a5851a) (w 0x27940fa425d84ba 0x19fc152804d047e 0x353c27286390286 0x34fc6b48d3d1cea)))) (q (q (q (w 0x9c67f825d0ad2 0x54405281870de6 0x43c1b4836f09f6 0xdb437e8af9001e) (w 0x61c37984fb04b6 0x36741e18934809b 0xa8c2de860f07f6 0xdb457688e90cfa)) (q (w 0x240968447108a 0x13ec37986fd009a 0x164440f80a3004e 0x324436c404d836e) (w 0x29637388268147 0x3cda003c007009a 0x19e4155404d82d2 0x22041c38a70825b))) (q (q (w 0x142c7888f00da 0x1b600381710bde 0x2ce35180b3111d 0x28740a1c0bb1035) (w 0x17bc00280b31cc6 0x2cc03687ec8167 0x62419f81f504c6 0xaac14680070dda)) (q (w 0x1f9440982b1014a 0xcfc36c8569104a 0x1bac158812d0312 0x1fba036c6e11052) (w 0x2ce02b85df0b1e 0x1540799113057d 0x2ec1df88170166 0x5c441d8813098a)))))) (q (q (q (q (q (w 0x3e94412881d14ae 0x8dc11e86370fca 0xac40fa82630c66 0xa2c146827d000e) (w 0x1b437580a50556 0xac409782b10312 0x1b63e4800680ab 0x20a403686f3104d)) (q (w 0x1c31285a880db 0x209c4c0881a814b 0x20944158821014a 0x1a0c38140a580aa) (w 0x15403686a3014a 0x2968eb800680db 0x333c09c89610555 0x1b40b68007098a))) (q (q (w 0x2cc28080a48167 0x1314766406d80da 0x9941b883231042 0x1444526882b051a) (w 0x20a402a84c50167 0x4b6003806d0dee 0x840968ccf1235 0x2cc09f412d8562)) (q (w 0x1bdc41486fd025a 0x1b402a8007098a 0x20847328c568167 0x1540598151098a) (w 0x1bdc41440b3800e 0x2ce03680b3025b 0x398a097c15118a9 0x306c1b8418784ee)))) (q (q (q (w 0x1c09789c7030e 0x2ec40e412f8d12 0x2cc4108e65025e 0x1c262805500da) (w 0x1b409680551056 0x29202ac06d0e02 0x333c633800f12ee 0x26a036c50b02da)) (q (w 0x397428080e9199e 0x1b603680a502da 0x34ec2d3801d0801 0x23fc041807712ba) (w 0x443c40e8e5d0a02 0xc4c003836b00da 0x760b68055061a 0x131408d89c123ad))) (q (q (w 0x5b46678139000e 0x14048eb401d803a 0x209200ec007003a 0x135c4d2406d9406) (w 0x12052c54b0d5a 0x7441040b38bde 0xbac0528824803b 0x1c00e90a31052)) (q (w 0x1543758a670432 0x20a4175801d0e5a 0x2cea00ec0552146 0x3a052c57722d2) (w 0x1a7c4c7810913a6 0x7402a8313067a 0x17a4002401d8b92 0x3a62f0800480ab))))) (q (q (q (q (w 0x1e003910f0039 0x1a00ec07d1025 0x1a2458f407d9d7a 0x4b6312881a8237) (w 0x2d0c84f857113fd 0x2ec42d412fa386 0x470409780c0830f 0x6de1848cd8825f)) (q (w 0x4be373812f1055 0x43c6a18e27102d 0x204a11eceff001e 0x43c27041e183c2) (w 0x206c64a87de847f 0x4f40a8804d0ad2 0x2412026c23f021e 0x13605d804d021e))) (q (q (w 0x17641ca81911ded 0x308a11fc0fd0bae 0x2534200425b85a6 0x352c0688c5e84bb) (w 0x282a068c3b3092a 0x9967f282638862 0x180213bc4b320ed 0x2fec0eb42a38812)) (q (w 0x1fa410e87c4854b 0x48c1b1803506ba 0x22ca153c2fb0252 0x1b02155c5e30bda) (w 0x13dc00f88cb0352 0xba60c0828b12ae 0xcd629d854d1681 0xd3608480df14fd)))) (q (q (q (w 0x1fe21b3c1590fbd 0x36fc410436b82aa 0x140427a91de86db 0x56404187de86df) (w 0x333c09f8109001e 0xd9a041c1510272 0x23c4077813d00ee 0x5441b780830eb2)) (q (w 0x20e1b5815d1042 0x229a052c3970149 0x45f441140efa2fa 0xdbe40985e906cf) (w 0x204a1dfcd0b0af1 0xd844118253141a 0x1a7c0c883231086 0x20ac0418a4313b2))) (q (q (w 0x3eb474844338dbe 0xdbc28e88471046 0x209c36f84330bc2 0xdbe32088290de2) (w 0x210a219c5e106cd 0x276434f81910646 0x197c174882b160e 0x13dc19180ce888f)) (q (w 0x2e7412982eb1e2e 0x45f441184471026 0x10ce041828b0866 0x184c67f90db1035) (w 0x111e01388231056 0x206c2768cbb1039 0x3c67f8b07198a 0x111c409893d05d2)))))))) (q (q (q (q (q (q (q (w 0x10cc41380270db6 0xdbc41080830516 0x268c40d436f9052 0x1bc441588211e5a) (w 0x426c3e488270db6 0x20a4041836f103e 0xd2c623917086df 0x3cc02b89d9119a)) (q (w 0x13c456c81230252 0x1b7c53d881b08f6 0x207c08e8083069e 0x1bbc41388130f92) (w 0xd2e414836f104a 0x2e7c40e848d13ed 0x206c02c80630056 0xacc53d81290246))) (q (q (w 0x20843e488130106 0x209437788270696 0x206a015c82906de 0x2334331434b8082) (w 0x24f4174800f0226 0x209c3e4881f0056 0x20a41b788250dde 0x3c24440402b8516)) (q (w 0x34f426f800f01a2 0x4c4a340d1892a 0x19436b42e990be 0x3d9c5f4812486df) (w 0x12341ba87931e22 0x129c2558d0b198e 0x431a219c5ed1c86 0xbb47d88431048e)))) (q (q (q (w 0x305c3ce802f0afa 0x1422e81630b42 0x2e1435d44478bda 0x11962618f1088b7) (w 0x1fe226cd0ef0d99 0x9c7c044df800e 0x95e281825689f7 0x316a285d1ed1635)) (q (w 0xa2c74345118b12 0x16262f286168a73 0x209a2c7c4f9186d 0x17ac588459f804e) (w 0x125e10f84968b4f 0x14322d4c027140d 0x2c1c056450d8c36 0x16f63448692815b))) (q (q (w 0x502217c3a1085d 0x99c409414189fa 0x9ae135881284cf 0x204a0bec17d1025) (w 0x9c4409425f84be 0x9ce139881284e3 0x204a13ac2751025 0x23c409426184c2)) (q (w 0x24e0498812811f 0x204a04ac0951025 0x20440940898112 0x6060c088128103) (w 0x204a0d4c1a91025 0x6b440941ab8356 0x6ce0d98812835b 0x204a0d8c1b11025))))) (q (q (q (q (w 0x614409417f82fe 0x2360468812830b 0x204a0d7c1af1025 0x76c40941dd83ba) (w 0x78e0f1881283b7 0x6ea0dfc1c3037d 0x70c0de41bb8386 0x63e0e1818e837b)) (q (w 0x335a04dc1c30135 0x321c79541c3850a 0x37141f345c3860e 0x20dc2dd43e789e2) (w 0x177e13981e28b93 0xfb22edc1b10bb5 0x21b22f8c4f9012a 0x3a303c86b0176))) (q (q (w 0x8cc0dd460d835e 0x18861458a4c8c2f 0x2a82316c1b10599 0x2f3403c4633a3d6) (w 0x109c8778caa80f3 0x92c7db46378b46 0x36dc83281751c92 0x37244f386690736)) (q (w 0x13340808dad09a2 0x1db43e387930e9e 0x492080c0fd226e 0x44dc3c984911ece) (w 0x5414f417581fa 0x6c40ed4491824a 0x8417044d184ea 0xb8604482e08c73)))) (q (q (q (w 0xdf232ec6712199 0x425232fc4a90816 0x198e3a187130506 0x48c33cc14b1765) (w 0x1a0682b87a30e22 0xa9e17d8365054d 0x2ecc38e436582aa 0x1abe38489368d27)) (q (w 0x1a242a385730b26 0x202409788728d83 0x9840fa46cd804e 0xc0bc426b84d6) (w 0x1c7c38d81050e82 0xa7c80482ed05f2 0xaec15e81a1053a 0x2541f741a184fe))) (q (q (w 0x18263048906857b 0x328236bc1b11665 0x15741c6881f092a 0xf04028877a871b) (w 0xf1219ec5db067a 0x171c50b43c58c2a 0x157633680fd146e 0xbdc30d8e7f0201)) (q (w 0x27c423985f90bf6 0x20a4412881b1316 0x20aa2e3c8170a3a 0xa1414447038dda) (w 0x4040ba8d8b0f1e 0x186440d85c70aa6 0x209441484730c36 0x1c0c40b851d226e)))))) (q (q (q (q (q (w 0x104c40f86f90e02 0x20a20bac6ff104e 0x1fe4003828995a2 0x3b9a0bac1750df2) (w 0x5d440b44138a7e 0x262c29f883282eb 0x38607081388b8f 0x478a38ac0891dd9)) (q (w 0x1cb6019801d0f06 0x3a070c10901c1 0x3847c591090e5a 0xa72396c16d0a02) (w 0x3e0c6fc866f05ea 0xe6c7798a7916ee 0x209440d86890c26 0x1cde2e081671052))) (q (q (w 0x1dd6163867d0401 0x1dee5bf83851049 0x2dfc40d839b22d5 0x1e0e37c87010e6e) (w 0x20a40b38613103e 0x208c38086f90e06 0x1cdc30f87828f67 0x20a43d9889f1162)) (q (w 0x1c0c37c870102ce 0x233c3948aa08e6f 0x1e0e3448a7921ba 0x2c2441884c906dd) (w 0x1ca473f436f8d12 0x20a41b7868914f2 0x190428e87f90f92 0x6c43ba47b39036)))) (q (q (q (w 0xc8c1108a210e6e 0x19645e69077102e 0x247c40c87b30432 0x39941b788210f1e) (w 0x147435e84c50aea 0x20a434487f90c82 0xdbe40d84370f92 0x1a2453c8729126d)) (q (w 0x1cdc2fc91d48e6f 0xf6239bd0dd086e 0x323c15086450036 0x2a847b3871705fa) (w 0x1e0a1ecca790eb6 0x40407d83d917fa 0xd5439b83f5226e 0xdbc59090dd119e))) (q (q (w 0x20a440d8689086e 0x19043e4851d0ff2 0x203c009880281f7 0x64009850a8203) (w 0x19f45914019898a 0x3cc16682cb0646 0x3a1b7c1b1109e 0x1c540709109003a)) (q (w 0xf66280872f01c3 0x2edc2de83270b8d 0x20841ec881905fa 0x39943e48829103a) (w 0x10dc26286bd06de 0x7541ce879a87b3 0x94c2fc8df90e56 0x323c2de9039064e))))) (q (q (q (q (w 0x206434482fd176e 0xfd62f687c91052 0x14cc3968dcb1041 0x20a43448a791316) (w 0x1f24414881d0612 0xf6615983d907ea 0xf643e48289102d 0x206c320913301f6)) (q (w 0x3cc5af40fb9046 0xe6c57985d10ef6 0x19043e488291036 0x3ec2f086130b82) (w 0x20a4239881687b3 0x3ec2f086130f92 0x1ca43ab40fb87b2 0xfd60c281dc87b3))) (q (q (w 0xb347548d431985 0x7402644378222 0x3394698814e8a17 0x23c09e414f892a) (w 0x10f43ea85fc8b8f 0xec460285b11f5a 0xe401e81248bfb 0x1444644825c807b)) (q (w 0x234040800e84bb 0x53e088814e8e2b 0x214457181bd058d 0x1c1458621196a) (w 0x2fc436c472d8eb2 0x2c5c5dc86110cde 0x6cc2ee472f8336 0xe4417243b5876a)))) (q (q (q (w 0x12c20e80bc8bbb 0xfec13a81e307e2 0x9f447b40bd88ee 0xd7419182c907e3) (w 0x4ac33f814487f7 0x2be415882a901ca 0x4340d78d8e8257 0x10766608ce4828b)) (q (w 0x11de2d88185157d 0x33a1c4c3b10711 0x35b42fe40cf8686 0x15a40c88c428e6f) (w 0xdde3098cd506ee 0x13624a8d9b0099 0x142a3bace8d0979 0x18fc0c7450b892a))) (q (q (w 0x78c148826a831f 0xe0c83c463f9db2 0x332460f8f868ef7 0x1ece1128f7c8f07) (w 0x23ea3dbcf231889 0x3bbc88447c581ca 0x1f5e22b86008fab 0x3a3f2c43f1e4d)) (q (w 0x25a3f4d07d1a0a 0x10723f7c4951872 0x10c104441d892a 0x204e0d882e08413) (w 0x3f4416482330379 0x25ea419c2930226 0x4e609c813d003a 0x20ee0f2907f03c1))))))) (q (q (w 0xb34165894f03c5 0xb340d481f4907f 0xa463ec83490522 0x20f2203c4071c9d) (w 0x6c40f14841906e 0x211e1498cd2908b 0x1332425c01b044d 0xfe2267c4cf0856)) (w 0x3b9c2fc8f410e42 0xe43 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,12953264180),(9,139102516093015),(12,9334737114967692730421),(14,84121834545192),(19,2040039),(20,136903762042976),(21,824226905892225049),(23,314470925711986937148620578848),(24,8338811121961370976389),(30,4764934151),(32,16174981321),(37,13825794191),(38,65289927318514506325500039),(42,544992185599828009),(47,572010483352526873),(54,1080917243057479712),(56,2109625640724954896890133483814928),(57,51130982113313),(60,314473646348316744244521140240),(61,7969925795479465107591),(62,106113140760661),(64,110510113611816),(65,100609676443681),(66,80274080735272),(67,7969916788280344584325),(68,84121834528808),(70,110510113595432),(71,84122371432488),(72,8485894127209840713753),(73,110510650499112),(74,110511187370024),(75,968391031362994228),(76,1842040971433844782),(77,7379346223155702169641),(78,16711950462),(79,508960090381426753),(81,631424986385772037510161481862),(82,4462657519995044427008637865156681),(83,2662693),(84,65289927318511755533123636),(85,17281444704722641977908873823422398468),(86,8523368657783106977924),(87,968374536943902772),(89,544997683157966889),(90,3800421132488487018521),(91,7933005259341841858662),(92,1319596477093814276),(93,14295834777),(94,72845750548569684563787816),(96,2039910),(98,8993669139),(99,3800421132488084480022),(102,16979255381),(103,9408807857626910064692),(104,626464763231352861888351043656),(105,309519165813135870675143671868),(106,16712081504),(107,8523382169133892935827),(108,16711868440),(109,100067571884085),(110,648580475258576928),(111,84122639949876),(112,557138307531862584424444141608),(113,117107988783156),(114,84122639835188),(116,544997684231725141),(117,117107988668468),(118,4169432591650964299855),(119,1008906928690823220),(120,954845044417790005),(125,7379269653164534194229),(127,1787976884513071108),(128,5608368711287790272536),(129,4169432557562009690129),(141,69827377668149),(149,534855084150526449606506782772),(150,7379269648765816676439),(151,16711688345),(152,738659064540209212),(155,9408879932815282159817),(156,7969952794534355320872),(160,8302025742198798221365),(161,14295441480),(162,9408708772935536533544),(163,69827377766487),(164,16980123760),(166,9408970004807829496006),(167,569517707998593444808683348121),(175,572017632325853206),(178,4686035998007196393489),(179,1080990367828877417),(186,1013427577325887670),(190,95118829191208),(191,11611185192),(192,90718635196456),(193,1139537713680285749),(194,11074052136),(195,959366786456289334),(196,11611185204),(197,16174268480),(198,11074052148),(199,5152328795947258539200745335857193),(202,38387896246718663948828679),(208,2089301134510211351803833256050712),(209,8522967767039607234585),(210,959377231817392261),(212,100617059360808),(213,96218475716648),(214,127005338427432),(215,100616522227752),(216,127005875298344),(217,127004801294376),(218,37783101264014815430705177),(219,68726725287989),(220,7969817686545534189713),(221,819750800901324841),(222,1035923583015108649),(223,1035927981061619753),(224,1035927981531652233),(225,11602018593863498179444122817215472223836354977816),(226,2398355985748178935849),(229,4464607518428148318249),(230,14905478154053499658272),(236,31131795408129440671145988),(237,792724804889280552),(238,96768164659240),(239,130300651741281),(240,91270472073256),(241,96768164429864),(242,96768030212136),(246,220455974060076),(249,5152326320370185542513675290861574),(252,270246217769164845),(254,4686035998006323879961),(256,9372026980363782176934),(259,139102583955577),(260,972895731307323527),(263,1013431976379195590),(264,9408812373322709434566),(266,1017911383931650100),(267,68726724984883),(269,90169886793780),(273,572013781216280623),(275,3691421732),(277,68725651234869),(279,106115154231348),(282,4169432588350818664516),(284,7379589433477626142761),(285,90170222338100),(286,4381532852988701921359624315895862),(287,8781690634850322014233),(294,1837530776884461600),(295,4169459613796336648237),(298,8523364146484884848772),(299,1139547609486663704),(301,69826370838587),(302,77077544369090394202882184),(303,106114751782952),(304,132503030849576),(305,33854018585813373099032620),(306,21103969164386584899639153138088656940),(307,106114751766568),(308,9408911450314413629510),(309,132503634845736),(311,137999716352052),(312,106114751537192),(313,132504104607784),(314,132503030603816),(315,4686031508153813434415),(316,309512213788597724866498904108),(317,9372026958920956649616),(324,16911884341),(325,12282388532),(326,12550823988),(327,12013690932),(328,1148518521837371432),(330,1017926779175133331),(331,1121506265894813760),(332,38388006963239394573197385),(333,14295834648),(337,4575283467173465800748),(338,727940178934492593807220351012),(339,35737684934681),(340,103366039732276),(341,1117019159009239113),(342,97867541938228),(343,846774597487591476),(344,103365100077108),(346,4685909891720541708343),(347,68010121106633659432599604),(350,7969930299079226761256),(353,571992890830880815),(354,21460573363691889757585447),(360,109959283810345),(362,33539064520726),(363,106113677393944),(365,62128917282833),(366,68727664713793),(367,1139534965237276850),(368,64986515060298955814387752),(369,954873084783132724),(370,968391031027605556),(371,14227873885),(372,1139528365683712054),(390,106115557187636),(391,139101174472878),(392,139100906020916),(393,106115557072948),(394,8855504620655411175476),(395,132506655056079),(396,139100905906228),(397,508960090381426713),(398,954873078675644488),(400,1080917243191697440),(409,9371981927318366920809),(410,38388006891179600975142974),(411,4648867771589669011500),(412,106115690905654),(413,68726725025851),(414,4685796232026425168583139261775912),(415,140200686117036),(418,69825297276990),(420,140200551833772),(421,16174981192),(422,864791744037937204),(426,51682885181459),(428,1139543210298245184),(429,2576175538828874190838386907365422),(431,4612194978517903646793),(434,4362510361),(435,12281757748),(437,10201079841),(438,123155503390753),(439,8523219990610918957096),(443,534855083486272505822936105063),(445,2576088874563385199977861585756204),(448,38387859348748909282779161),(450,126452360945775),(452,69823436044575708728975496),(454,123709353992278),(455,4169428067157797052452),(465,14942191480071398768646),(468,807168341448901064183173947460),(470,1010196855121231822689615314988),(471,4464621033075992436809),(474,1071983718397173800),(477,569520428118590073068315631753),(479,12913153249393488076878),(482,4169450606599632183369),(484,4169450606598088564777),(485,139103322218702),(486,8855473066865884733464),(492,1769983376590487596),(493,72846562344937013403631668),(494,10134233113),(495,68725986951193),(496,959370085729984564),(498,129757539377205),(499,8302016736099055485124),(501,68010268698601747398205585),(504,12013019189),(505,1459209714809741316),(506,96768164405288),(508,224306412503116),(509,6752183906659956334624),(510,1751935993403334700),(515,38084705520616069168504910),(520,69823509836049005923197063),(521,37783101318061311977275438),(522,53332421566486),(523,4685981958661636489263),(526,69521204589672051367919750),(528,6571810230749138825169523169632326),(532,4685909895568832258101),(534,38387896246746154290192452),(535,572025879065714767),(537,299615645461923311531781070873),(538,968384434159108228),(539,69521204589664903871520921),(545,896320791733747847),(547,168800160858374197514638827182708870258713),(548,8191291231262276173935),(557,9335115471768526487716),(560,508963937396793361),(562,27808430148949908912529461),(563,869295340913229876),(564,16980385856),(565,123709354025161),(567,35738289020960),(568,123709689569425),(569,38388006967750141697253431),(570,3800443657084364988487),(571,127007888285736),(572,9335065932714931200006),(575,8302016736648811298949),(576,2576175541247722066849163477950537),(577,1080987069898621072),(578,21103725755664602350500046195415957548),(584,238718269719232517),(585,14757823148216879308818),(587,572014334193311791),(591,4169459613798350053421),(592,4868332968815122207110636991185031),(598,572025879065509935),(599,9372026963314640625769),(600,999917328065290387),(601,572025328839942191),(602,27808430148949908308459560),(603,977398229745565748),(607,1130522268021588116),(608,7859258839083149664308),(609,34088551882759),(611,10133643272),(613,50583239761993),(615,47834259382294),(616,72846303851792363083071528),(617,972895731307413637),(618,563012080190693401),(619,508960090381541455),(620,563003285842657312),(621,16711139392),(622,64987548226606215304986790),(623,12952436760),(635,103366039478324),(637,136897654210624),(642,2576106206026424949663344349339692),(644,40133852315653),(645,65289927318514504312086568),(646,38388006967750691788636218),(647,1121515618521759816),(648,9408879927867479810249),(649,69823768090473734640025733),(650,3394583760066339667993),(654,131954818097257),(655,3557064723),(656,84023517582450822507331602),(657,572025878663061551),(659,4685909891720541642807),(660,4464440855001540378631),(661,76775054659769705311027350),(662,132506654974153),(663,8043753310768959438996),(664,1787975236655292420),(668,869295344940531764),(682,33249297426088228964261943),(684,16980295801),(685,1135007169977425956),(686,3800475183379724541977),(688,1139534410984390680),(690,123160135106767),(691,1013428127551529107),(701,105785658358789363949223996),(702,4649007398023202455628),(708,508963389318750249),(709,8191322758108934250504),(710,572019281593229374),(711,8523364150336397279385),(716,7315431461),(719,1892472),(722,8302003222551192674454),(723,3800452665382795665449),(724,631421964366411451708906930366),(727,15101075580),(729,16175079544),(734,572025876515356719),(737,38388006927186405009727496),(739,7969714099905612619816),(740,124257967702056),(745,4685981958661032509487),(746,4464440867097980248089),(749,1040455772025577512),(750,968391028141760564),(751,1085473624209555496),(760,7933005284085014405160),(762,571995401465826033167269027893),(766,76775645023134608787054738),(768,4575283464424686731308),(771,864775246732394560),(772,626472622134664608764942352572),(774,824250550828695592),(779,860287595594170409),(784,959370087005102132),(786,4685981958111478079561),(790,1040435979809374248),(791,314470925970277389025424105497),(793,314474551271816547086895587374),(795,37782510959200007860224032),(796,7932924201697455186054),(799,72845713555983104425918504),(804,50583239622709),(805,2287643987311497232388),(809,562985691509088288),(812,572024226576769071),(813,122406395747280599906304004),(814,3136270780844275187716),(815,11953909041263882600452),(816,38387859348748908074704921),(817,14499433605051229192196),(828,46733338091539),(832,117571172232811529457836036),(840,10773137257317372592132),(841,1824008432324231172),(843,572017630178107414),(844,3837138962656239099909),(846,1148555906574876724),(847,104465886789684),(848,4169401045560502591513),(855,21103969166863069256719845256314961964),(856,139103389196489),(858,9408875425917187055816),(863,17531453724441157293981700),(864,21104030014091880470053096371689832492),(870,136896043286552),(871,38386973832963681685938201),(872,130857387352104),(874,8523395679932774555780),(875,9408879915220948369448),(897,15101075582),(899,103366374359080),(900,4686022496006152257583),(903,53332622876704),(904,213856219611140),(905,216055242866692),(906,110510717607976),(907,218254266122244),(908,69825297104947),(909,213858904293420),(910,222652312633348),(911,3318039),(912,20771479616322655425964912011175411718),(913,38387933104204405648506956),(914,21761550277852453192908804),(916,8389091381),(917,2576175541247758888266520236204041),(918,623991301004412306905442451497),(919,631424986090092654239806840873),(920,3186967),(922,3252503),(923,76775645023134608787054745),(924,1639371844329447468),(925,3350807),(926,4685981960860726591535),(927,468430991934496847),(929,3219749),(930,3252517),(932,3350821),(933,3763383518155996602372),(934,314474551308673998739841744921),(935,3252519),(936,314470925970241356379577516064),(938,8855337975369738035254),(939,216057927548972),(940,117108257234996),(941,217707194990636),(942,213861052039244),(943,222105241501740),(944,224854020571180),(947,8486403077402872586264),(948,869299194304921649),(949,68726725288021),(950,216060075294796),(951,4686036000755102965813),(952,1819489987813892140),(954,628941248031092350388593606804),(955,14905541230836763238432),(956,4503227309700006360497964179464200),(957,1085486271211053192),(959,3252549),(960,3318085),(961,534855082268683806469490794558),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14647120165776485146642),(969,217709342736460),(970,26643054691),(971,27381252195),(972,563012082338439233),(973,30829748465705265861550086),(974,3173168776439746789401),(975,3318097),(976,1315081331319046148),(977,1751930493294796804),(978,139096341798996),(979,35737685008401),(980,14905541237433698803765),(981,3318111),(982,38387859393793699971702821),(984,69827377356839),(985,33551454891329966674599942),(986,9298113876332685008950),(987,35893516918730857462395918892006711334),(988,8892371098750474723463),(989,1480776851709827138538265917972498),(994,97866803617844),(996,16979533911),(997,2213848004917117394950),(998,1139543207076954136),(1000,138552692973661),(1001,1085491218744549509),(1002,7969952807179208827016),(1003,307043285918933461223734624300),(1004,1148518522240204950),(1005,959350843269857414),(1006,1139528367697559616),(1008,1144053407936053374),(1010,1035950523265114279),(1012,65289927318509008431759492),(1015,7969961830873889693748),(1016,562985691106353184),(1018,77077544414125840653402246),(1021,8523368657784314855557),(1033,69823399006939383589814312),(1034,117661972742198),(1046,508963937866588197),(1047,4685909884021946712089),(1048,37783433377475084505653256),(1049,8486470648441458442281),(1050,103366375276596),(1051,11073388584),(1052,7896062248092404195380),(1053,8486322019207656554536),(1054,100616321007668),(1055,6752256019235616129064),(1056,100615246479400),(1057,4685981958661636341798),(1058,1040432131048800296),(1059,1148524020133707923),(1060,10773173287763390537732),(1061,37936842579973),(1062,7969952822025031721012),(1065,21102731796260786667618108036480024580),(1066,6510272597),(1067,567522276753776686),(1104,1121515609998917656),(1122,463922444504809545),(1124,4169428079254102941764),(1125,139100905914420),(1127,69827377741886),(1128,76471974546469242857127960),(1129,563012081533165641),(1131,4026982453),(1132,9408879927867479834831),(1133,3837386676579804192790),(1134,463922444504735766),(1135,1148544913740849359),(1136,130857387319462),(1137,47832447057945),(1138,572024230469492798),(1139,562985690569449504),(1142,34088551882774),(1143,6174728277),(1145,1013428127551529110),(1146,7969952822025367101492),(1147,4362510386),(1148,4612122903328390979609),(1150,977347095474798616),(1151,1013430326977044532),(1152,16711868569),(1153,3542202753600629358668),(1155,626472622134718654160500687036),(1156,4464621033075656753200),(1157,977365238222078024),(1158,7969682573058013659200),(1159,69277555032128),(1160,140203907670151),(1161,124807187562548),(1162,559606929959856526646206447656),(1163,8523368657784919367830),(1164,81373725884456),(1166,562979093835259945),(1168,38388006963242141405921340),(1169,1013428127148482695),(1170,968380035038740532),(1171,468412297619251205),(1172,14295277620),(1173,3172948079714691497988),(1175,5132068656567198261872026636910624),(1176,15053106167432971141196),(1177,3394583758416938008601),(1178,999917878962077875),(1179,3320765255823988736044),(1180,98417364869254),(1183,117110606028852),(1184,117107988676660),(1185,100617260548159),(1186,990910129816936500),(1188,7896071221203576725568),(1189,105007722922016),(1192,124805576818740),(1193,100617327526020),(1194,628946386261009648188560425095),(1196,9297843613625530097688),(1199,1639378441399410732),(1201,9335052421375286984858),(1202,46733808074805),(1203,10773137257317104132100),(1204,1139516820879081524),(1205,968358042658717828),(1206,118207768879236),(1207,100615582834820),(1208,12214345781),(1209,68727664812085),(1210,119861063303365),(1212,2535603291679103700820683603165228),(1213,117108257235078),(1214,508942496181854240),(1215,1139542110049198132),(1217,1017903684128817244),(1219,7969898769480768733329),(1220,999917329072144537),(1221,69827377725500),(1222,1135039062661013700),(1224,571992890495336480),(1225,8302025744948517314766),(1226,571992890495352870),(1228,572025878327337013),(1230,9408857406568660320428),(1233,16711852233),(1235,959364588171894836),(1237,33854018585810625662386222),(1238,4685909891719199383577),(1239,572008834085085222),(1242,4612240023311276949550),(1243,2140029502323630850052),(1245,3320792278522472734724),(1246,1135039062660972740),(1249,116558232870965),(1250,1135039063399170237),(1253,15167168549),(1254,16711852185),(1255,1139534415213011094),(1257,100615582687284),(1259,468430989786751023),(1260,100616455241780),(1261,8522967780235223162905),(1262,139103389196452),(1263,1139534964633067667),(1264,1144014920733589556),(1265,34088551882790),(1266,106114818875444),(1268,53332622934041),(1269,3320765255824928448516),(1270,869295345074798742),(1271,67706967008232606685118516),(1272,69827377856604),(1273,571992890495377446),(1274,508942496047636505),(1275,6510256210),(1276,68726725247061),(1277,1139534965170151630),(1278,46732801024005),(1280,68725651284021),(1281,508960090381426720),(1282,4612122903329531928601),(1284,77077913330979720786182196),(1285,33854018585804027250196524),(1288,4169401049959085973529),(1290,4685909891719534927897),(1291,30240126844950),(1292,594266229667752448791673356313),(1293,563017031214440493),(1294,508960090515644448),(1295,97311141625888),(1296,4169292949822187552793),(1297,4686036006802416959543),(1298,83015275585544),(1299,68723839262773),(1300,50583239565348),(1301,16979460160),(1302,13221199957),(1303,4612194960923569856553),(1304,1017903684128571477),(1309,2292179711696996144672912345350188),(1310,1017933926738911410),(1311,990910679572709445),(1313,10133700633),(1314,68727664648261),(1315,4132561606655657492524),(1316,4132561614353581309996),(1317,508960088569397265),(1320,117655865196629),(1324,106115691372596),(1325,1017930077441392789),(1326,999917878962200726),(1327,16712081472),(1329,8254881845),(1331,106115557081140),(1332,9371594577066536345673),(1333,68725651431484),(1335,9335137995815655211208),(1337,1623493642813708484612),(1338,6510256196),(1339,13221240917),(1340,563017031214342189),(1341,40134926139417),(1342,572010484829126688),(1343,864791743836618804),(1344,436889300391763993),(1346,105559626096665),(1347,572010484829167686),(1349,1139548159443697837),(1351,684630166488514613),(1352,572013783632502857),(1353,8523220012053610373207),(1354,563012082338439193),(1355,122602056810528),(1356,68725986992210),(1358,328793011515498503),(1360,2361467000100808409132),(1361,16980582526),(1364,972894630654926900),(1365,8389402677),(1366,34155475169369098644021280),(1367,1148524020133584948),(1368,1139533859148005463),(1369,9408979012556504358964),(1371,139103053717710),(1372,68725651243061),(1373,1017930623573082164),(1374,47832446869511),(1376,132506319167540),(1377,16711868629),(1378,391851654649405462),(1379,391851654179504153),(1381,138550679445557),(1382,83572884037685),(1383,8389042226),(1384,8389058613),(1385,131954817900625),(1386,508960090515800137),(1387,824242854582960260),(1388,123709488275657),(1389,117109934825524),(1391,12885696545),(1392,116009483796532),(1393,138551351550127),(1395,972895731307806868),(1396,959367336950964276),(1397,8389320789),(1398,968384431541919796),(1399,3837251556495415623705),(1401,4058752127208035762198),(1402,8389304402),(1403,572024230469492830),(1405,15503769766),(1407,9408879913571680878758),(1408,8523409190731657134287),(1409,1040455223679312073),(1410,972895730301067411),(1411,118209782145156),(1412,4686036001855420047430),(1413,9408879918519482990724),(1415,38387490413869084560539692),(1417,132506654711860),(1418,968384433085481113),(1419,4058752127206894788649),(1420,972869339471618183),(1424,69827377872990),(1427,9372026980363044241609),(1428,972865490711134341),(1429,30239321432071),(1430,1040435979809603759),(1431,140202699579596),(1432,103912372674645),(1433,1148524020133937318),(1434,1013431976379195542),(1435,127007083233413),(1436,1035937873579024425),(1437,4462657519994195737160312458649670),(1438,1035945576267300947),(1439,127008760733831),(1440,38388006891177951707627582),(1441,572025879736934494),(1443,4686036001855554265096),(1444,4169401060404647960601),(1446,9408852906269715513494),(1447,212949263467218826628199448582),(1449,463918595878494230),(1450,4058752127208035786790),(1451,1787959290313637892),(1452,34155733477830425617817632),(1453,46733271146501),(1454,9408852906269715611798),(1456,4686017992406793510960),(1457,1148555358832672879),(1458,4827785482275393497908434744713224),(1459,69521167687169556727668870),(1460,1139540462862303355),(1461,2576175541549953472209375438929973),(1462,4899151889),(1463,38385424153325907137044505),(1466,116558434312327),(1467,4686036006805437251688),(1468,8855337958878606925848),(1469,9335065929974743187604),(1470,55313042188794999574552649),(1471,69827377872958),(1472,1135033556780195901),(1473,1080973869852729385),(1475,8523409190181431484552),(1476,4058752127207096115207),(1477,4169432588350818648072),(1479,31131979875570177766735876),(1481,1787959290313760772),(1483,69825498669118),(1484,1837530776884428881),(1485,257510570782376071020819980296),(1486,508942496047636512),(1487,3173083187703512612868),(1488,4575283472122610548780),(1489,309518863138878033458666840108),(1490,6174761045),(1491,237713202851774116047855476780),(1492,34088551653395),(1493,53332421550148),(1494,69825498669088),(1495,572010485097603104),(1497,6174711827),(1498,3712091991949305401580456589844550),(1499,4686036000755103023157),(1502,9408979007059282010313),(1503,69822679752751),(1504,4685981958111276490793),(1505,508960090381459488),(1506,328785314934104086),(1507,563003285440167968),(1508,4132561604457372418052),(1509,8389361723),(1510,69827176046639),(1511,7969952820925855989812),(1512,2292184663456304618860934349520912),(1514,33853465129440271045066768),(1516,1040453574143418569),(1517,1040455773166428295),(1518,999917329072070806),(1519,107763146588212),(1520,3837386676580274069545),(1521,4058752127208774164559),(1522,68725651152941),(1523,68725651284027),(1524,468430992672219143),(1525,22542136057861),(1530,98417969037364),(1531,819723309419069494),(1532,787368252881775604444546121774),(1534,69825297129531),(1535,38387453524891683795820582),(1536,69826370822199),(1537,69277554966592),(1538,130857387614409),(1539,1148550411634532553),(1540,103908211408928),(1541,4464472393944773500953),(1542,572024229395554336),(1543,572025876515348512),(1544,247720521641435143),(1545,27808467073952805745115140),(1546,1040449725718405270),(1547,35737685041184),(1548,122604070346814),(1550,8191322758106854899847),(1552,972895723387936791),(1554,76170591758970140204089492),(1555,549710364954037452123342520454),(1556,1148557008301646037),(1558,1819489987478298665),(1561,4648863265240792809516),(1565,999917329072046230),(1566,105007722962976),(1567,1139540462862303419),(1570,4503229787092090940668270696914985),(1573,1824027674583752780),(1574,1783495277937418316),(1575,1121517267924459668),(1576,8523287566048020906046),(1577,77078245336349749439611014),(1578,563003286044188704),(1579,68725987065888),(1580,999917328869679127),(1583,981902929958609095),(1585,7933059328923166031904),(1586,8523395679382079217814),(1588,8892303531561723240583),(1589,314466089750377500406322790441),(1591,3837386668332997222436),(1593,8523395679932774531204),(1595,2109625640422907954463209425141764),(1596,1148541614467752086),(1597,37783064370525570580521001),(1598,8389304380),(1599,463906499438460975),(1600,3837386691972967055367),(1601,2089231806845254059076751080964100),(1602,468430992672694351),(1604,1148538315999994054),(1605,5172564151737207253092909745405990),(1607,563017030878896181),(1609,123709890928846),(1611,436900845800595473),(1612,1013428127953748101),(1613,53332622876737),(1614,4685909879624235933721),(1615,2576135918400793430707230954848280),(1619,13429792697192867651637),(1621,309514329667076999896604573728),(1623,3837138962656105013255),(1624,9187469457737461080260),(1627,8191327264458147291289),(1629,508960089911664672),(1630,7969961822626344386713),(1631,8389361717),(1635,508963389319012425),(1636,572019281996005438),(1637,61026586763311),(1638,563009333156831302),(1640,36574175367821401210085417),(1643,11602018593863498179444122817326170702677121769496),(1645,116556353568855),(1647,15839584420),(1648,15839584452),(1650,972895731307823254),(1651,4169401060405856100425),(1655,19647295310230786880356356),(1658,1842020078028251140),(1659,232759931426677612220204130308),(1661,67625804152854),(1662,120960709206217),(1663,16711868617),(1667,563003285842878496),(1668,563000535318634528),(1669,6376087637),(1670,137454457340082),(1671,990910679573217413),(1672,3837386676580475330592),(1674,6509764630),(1675,53330676228118),(1677,3763527634444456624153),(1678,1144051208039677976),(1679,1148544913740783817),(1680,77077802691065268636467366),(1684,2140029502325107499012),(1685,127007888842916),(1686,129756667912356),(1687,1139548159443837116),(1688,972895731106570390),(1689,972894631594926228),(1691,572025878461554743),(1693,1013428677710028948),(1694,999917878962176135),(1696,139104396001444),(1698,7674750867053080780933),(1699,4686035998007800373303),(1700,4362526773),(1701,1139528917520589001),(1702,7969961826475842797703),(1704,35738289143833),(1706,572025879736934462),(1707,8302007728900203028615),(1708,15503753380),(1709,571992890830938160),(1713,571992890495352854),(1714,571992890495377430),(1715,4686036006805034360880),(1716,999919528296767623),(1717,4169459613797343305769),(1718,1040449724912705683),(1721,53330676531260),(1722,569519521424225367597751271558),(1724,999919528296767638),(1725,986407080079573087),(1728,127005875380399),(1729,563017030140936269),(1731,968384431541919879),(1733,314474553079719074496963362862),(1734,752158319288533062),(1737,563001085946994734),(1740,972885831676248197),(1741,7969961814377993674887),(1744,9335178530960543686844),(1746,16711753752),(1747,869295345343234198),(1748,563003284903239712),(1750,423386197419933718),(1751,1144046262788145329),(1754,123705863905296),(1755,38386715538020300621275180),(1758,37783433377475084505653318),(1759,83569393803297),(1760,563003285440069692),(1761,110016271317448633482649637),(1762,123709689569481),(1763,1080990362527146057),(1765,69827377766453),(1769,127008023060646),(1770,8855405520568055570473),(1771,8302034750497363517593),(1773,563000534513369133),(1775,5963285945831363350983996258435077),(1777,15838257189),(1779,8523413694331284504783),(1780,22542136057873),(1781,7969961814378463568007),(1785,4503227309700006360497964783501337),(1786,4361238031037185552546585131614233),(1787,76473781971626089083576337),(1789,1004372544080191591),(1790,4686036006804967399511),(1791,572025879535558743),(1792,68725986951200),(1794,1677860872),(1796,1085494518957334694),(1798,990909030104375444),(1802,436899746289295377),(1803,508960089911697440),(1805,105007051874326),(1806,8389042212),(1807,8523332621290379026567),(1808,14905478154053365456928),(1810,1139534415213011092),(1812,563012080190726176),(1813,3837386660635610390535),(1814,4362280982),(1815,16174817406),(1817,40134926082070),(1818,391853303446970393),(1819,47833453633555),(1820,463918595274121235),(1822,4058752127208774099017),(1823,47832447000584),(1825,6644531285),(1826,68727060791341),(1828,4464440855001540362265),(1830,31133160660864922755940356),(1831,4649011904371877331020),(1832,1148538315932745878),(1833,47832447107091),(1835,831929559901807477600748306448),(1836,97926828689894800309157892),(1840,1013430327178879126),(1841,9664471073),(1845,309519165997522238921828179974),(1847,572019281391935567),(1848,1139534415213011140),(1849,307043285955930541509908742220),(1855,38386900045993434027507756),(1856,4027015221),(1858,53332622835737),(1859,869295345343234214),(1860,1071983717189468310),(1861,2068956826090948387987620001529860),(1863,7896165820435117293640),(1865,17531416839961858464342022),(1867,4169459613798484222000),(1868,1819489987276906528),(1869,3837359664329499680836),(1870,68725987065921),(1872,4058752127205888040982),(1873,572013781216305199),(1874,999917878961954963),(1875,572025875844210733),(1877,999917329071923353),(1879,4686022496006420889679),(1880,4686022496006420889647),(1881,1040455773166289031),(1882,123325043930958643830816800),(1883,1085494518890553545),(1884,3557171245),(1886,8389304373),(1891,572025876515315744),(1893,391847256133115929),(1895,963883583378350217),(1897,130857387704455),(1898,563003285440143392),(1899,36876001039406278252265522),(1900,968374537145335961),(1901,972895730300821651),(1902,463904850171043881),(1903,53332018855968),(1906,29017540449518823783596048),(1907,37783101318059662709833774),(1908,4464575966839121977352),(1912,138553499295951),(1914,8522967772538641825847),(1916,549493036447866899),(1918,51682885427219),(1919,968391028141875336),(1920,7969961814378463568008),(1921,53332018651161),(1922,572008833883758630),(1923,391851654649405465),(1924,1139534415213011077),(1926,252558206272996199300352745478),(1927,38387232159450402621153321),(1928,414377900197355526),(1930,563003285440045109),(1931,436884902143983641),(1932,38387232159441056772317225),(1933,1139531116745236676),(1935,68726725238869),(1936,968378385771577497),(1938,3837251556495415607321),(1939,1035941177416278183),(1940,34156250045217882449068076),(1941,69827377856572),(1943,4686036006804967137335),(1944,162179173105668),(1946,4685981954812607651913),(1948,139104394936384),(1949,17531453733450004876681220),(1951,30238717452307),(1952,68723436593188),(1953,34088820334630),(1954,572024229798355023),(1955,3099395315889243996164),(1958,3837359658831538552840),(1959,69826370871355),(1960,8523368657785120546951),(1961,68010268698601747599925408),(1963,3837283095438514528281),(1964,3837206520499544596488),(1966,508942496182009897),(1967,860249655597301801),(1968,68726725271643),(1970,68726724976693),(1971,1787969185918369801),(1973,999917329072046233),(1975,508967238012370989),(1976,8191322758109136871577),(1977,68725987065881),(1978,12483657775),(1979,222105711386670),(1980,436895898267099168),(1981,9408924972110023606472),(1982,30829748429675369062522886),(1983,105007723020320),(1985,4612235519711716900941),(1986,1819524072808636460),(1987,4685981958661636407358),(1988,572025878663061566),(1994,554003234286264358),(1997,468430992672546863),(1998,67103352950386161726840915),(1999,50583239729157),(2000,534850852799513325920885932057),(2001,4169432579004164341805),(2003,53332018733109),(2004,10773146266165894774788),(2005,47831507476487),(2007,4169432591651031146543),(2008,508963938873499696),(2009,1139516820811415606),(2010,35737685041193),(2012,140203907670182),(2013,69827377619015),(2014,572025877991931983),(2015,40136536825881),(2016,8523368657784918974599),(2018,572010485164662857),(2020,727940178934492589958258294790),(2021,8523368657784918950023),(2023,139095737892928),(2024,118209782268051),(2025,1013431426824708302),(2027,68726724984891),(2029,436896996973273113),(2031,69825297096763),(2033,12953026656),(2034,572024230267854903),(2035,140203907670214),(2037,4685981960860659482665),(2038,307043285919005528165165137964),(2039,4685981958109330333737),(2042,51130847756321),(2043,12819341489),(2044,2292169807571370176393482675994628),(2045,515044718053547153251739172996),(2047,508966138500735024),(2051,132504910110884),(2053,4685936895723972141081),(2055,139104396042404),(2056,139104395755684),(2057,9408911456361728368806),(2058,3136315827283694764036),(2059,30240126869509),(2060,17113776240),(2061,563000536124137532),(2063,15100510272),(2065,1144053406526062688),(2067,17114832960),(2069,45944494316609227370790936),(2070,3557138473),(2071,16979329088),(2072,3837314620635906121735),(2073,37480722203630075017469996),(2075,17114603644),(2077,562985691710447648),(2080,30240126607365),(2081,247727118711201797),(2082,1040455772226904199),(2083,53332152868889),(2084,1148541612923519040),(2085,1148524020066385974),(2086,684626314707345432),(2087,68726725025845),(2088,4685981960860726730799),(2089,824249995636416537),(2090,1148518522239320087),(2091,40135865606151),(2092,1139528367697231896),(2093,567488191759032366),(2095,508942495712141344),(2096,571987392802971689),(2097,463901001746030614),(2099,1013416029232005144),(2105,4686035998007666155573),(2106,83568722632727),(2107,572024230469156911),(2109,436900846203641888),(2110,896316943107244164),(2114,4685936918815998386249),(2116,37782363340203724858834988),(2117,4648867771589668995111),(2118,508960090381033489),(2120,255033179546553311831286497284),(2121,572019281995980887),(2122,10773191302162571132932),(2123,14905541230836763295776),(2125,16980295892),(2127,16711688288),(2128,55313042229327946379411543),(2129,139101174472756),(2130,53329065615377),(2131,38387195238940656766623769),(2133,15502729255),(2135,563012080190693408),(2136,270245117787709446),(2137,15033565217),(2140,553978492522766369),(2141,1135017062092415026),(2143,67103315556994605969236006),(2145,4685968447310448222249),(2148,563017027993190445),(2152,5704925261),(2155,4169401049959085973511),(2157,4169459609948582846505),(2158,69827377741871),(2159,572025876515315760),(2160,140203236188335),(2162,4464607518426269147177),(2166,47833118335001),(2167,68725852823612),(2168,9298194951023394496617),(2169,46733808082977),(2170,972891882480279688),(2171,1080990367828746281),(2172,314470926228392185669124931588),(2174,131956831363177),(2175,40134322102289),(2177,4169459613796068098093),(2178,8322211925),(2179,29140413915141),(2181,572010483352567863),(2183,712789),(2184,222105442885678),(2188,15503753325),(2189,1139537157682937943),(2190,436884902144081945),(2193,124807321936022),(2194,16175079550),(2195,126451958226985),(2197,1040455768535539844),(2198,9408970011955728621740),(2199,9298239987019668201577),(2200,131949516365897),(2203,69825095983126),(2204,864791188107345973),(2206,563017030140862524),(2208,3800421130838347161625),(2209,3800421132487614603289),(2213,1035911484024823841),(2214,62128917159968),(2215,53331481927712),(2216,571992889958408224),(2217,10201341985),(2218,117661972824128),(2219,4685981958111276752969),(2224,9408852906269715611783),(2226,3542202751401538994252),(2227,4649079440771954163756),(2229,468430990793498671),(2230,104465885978647),(2233,4464575975085928947734),(2235,123709756711113),(2237,35737148137504),(2238,15503646772),(2239,1148541614467260563),(2240,16980516928),(2242,110621398472192531379150926),(2243,4612194978517299568672),(2244,14942425702990713929806),(2245,68725986951233),(2248,631421964071223004235155488940),(2249,123315045791160495952724012),(2252,4612194969170645196841),(2253,2576175538829759720132764454305838),(2254,3837283095438514397189),(2255,88859811125186252303917062),(2257,117106310848599),(2258,2089231806845254059076751081005060),(2259,21103786568223535939442643953273323524),(2261,53331213230105),(2263,2576175541549842782730036271595564),(2264,314470925601283958557255327788),(2266,314470321470447071964445335577),(2269,13429734148748377497644),(2270,14362312789),(2272,16711688304),(2274,11073413173),(2275,4685941425712012869679),(2278,436901396831920160),(2280,65289669010055928600780935),(2281,8523368657784785150085),(2282,69827377856565),(2283,1736791),(2286,139652339761278),(2287,1753300),(2288,14228103221),(2290,8302007728900136337558),(2291,15101075568),(2292,59927410679853),(2293,69827377405997),(2294,1139537163924217958),(2295,1139533865389334624),(2296,314474552378625695109095997484),(2301,4362559541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c00085312061 0x211a298c5f90e42 0x1dc47a147218212 0x2bea423c249185a) (w 0x20c857484f8362 0x20fe41f81e090a3 0x231e1638ff703b9 0x14e2196c32d0959)) (q (w 0x12b61898a670352 0x177a29cc37914e5 0xed2466c081035e 0x5f40f243b58c4e) (w 0x23560d5804503ea 0x1f9658287e51d49 0x22409982e1001e 0x1044454133803a))) (q (q (w 0x23ae0d68e0891d3 0xf6a478c6f910d9 0x16fa47dc60322fa 0x45846ba4905906e) (w 0x248c007491b8b06 0x2b4445a491f8fa6 0x235646a81dc925b 0x386280816d01c1)) (q (w 0x19c4247910719ed 0x12b438348c5918a 0x24f656d8b069277 0x173a4a3c0411049) (w 0x1b4c0c884e7072a 0x19ec2d691231db2 0x16e2369c1110cfa 0x3a305c60b02fe)))) (q (q (q (w 0x7924a6c01d0112 0xa42109c20d0426 0x59c36981110c16 0x208c40b86830e1a) (w 0x253e149894c8da7 0x1a0c38686d32135 0x5f60be88348da7 0x29fc4ec80e50c19)) (q (w 0x1c740e640e5869a 0x36fc09187f88c1b 0x2874685844692af 0x1d2223cf79104a) (w 0x1c9c22388851bee 0x4a44fe80350cc6 0x1a5435189570ff2 0x20640b3881d1b7e))) (q (q (w 0x1b4c341870d1042 0x6bc08a89d880eb 0x5f618c817c822b 0xb1c0d488cb0e0d) (w 0x1d4145817d0692 0x1d6341870d102e 0x21b2223cf151051 0x44407246639292)) (q (w 0x9fc63f81a081cb 0x1b4e0fd8fa28343 0x3022393c83703b5 0x17dc3008907064a) (w 0x15f4218849f0c9e 0x417c2d1851b0a66 0x143418f79143a 0x1af424fc15d08ba))))) (q (q (q (q (w 0x209441481671293 0x20942a1809e92af 0x1d440e881b12ae 0x183203ac8211032) (w 0x1a043a0409f9752 0x103c300460d8f42 0x1b64308864f1ede 0x15a419183250652)) (q (w 0x167418186368d03 0x1b7441485430f43 0x469203ac15d00ea 0x20c3fe4957982e) (w 0x1d440e495b82c6 0x166425540759032 0x16662a18a290ed6 0x30f203ac0751041))) (q (q (w 0x443c40f495d82a2 0xf143528e4292c3 0x40dc03a4977998e 0x26061818c7c80eb) (w 0x25dc788407580ea 0x20624bbc55120ae 0x3dfc164407580ea 0x1d603a881c930b)) (q (w 0x3a4a4c7c19116a9 0x1b844144997844a 0x1f44cfc0751337 0x10cc1af407d80ea) (w 0x208440d88250a86 0x267c03e88230ff2 0xd7e4bb8c7c80fb 0x1f603a86eb00f9)))) (q (q (q (w 0x12aa219c60d11ad 0x1bb403e460d80e6 0x2e2a03ac81d00ea 0x28ea03ec84b2082) (w 0x25de29b85470d4a 0x3dc24cfc5e71101 0x27dc38784870ad2 0xfea4d0c15110e2)) (q (w 0x4444d089a585f6 0x13e404a8f0102a2 0x3a4d0c81700ea 0x32044db49a99db6) (w 0xc14179884b1f5e 0x235c5d984ab0cda 0x21cc43a854513ee 0x20844d08d4904fe))) (q (q (w 0x9fc6ed8ba29363 0x352475e8c029367 0x26c432089a10d7a 0x21e42a189b29363) (w 0x1b7432083c7088e 0x1d44d089b121fa 0x10944f549a19042 0x30cc1a88d110caa)) (q (w 0x292c32d81cc884b 0x12a429a8f29084a 0xa0c2468bb3053a 0x385c4fe8035173e) (w 0x47ec0918129182e 0xdb441187f9104a 0x206426283c70d7a 0x73641089a100ea)))))) (q (q (q (q (q (w 0x12a42a080b92129 0x2e7c141848d1766 0x300a212c9fd006a 0x166429ac6410d7a) (w 0x7360e688211f4e 0x196e78a86dd101d 0x196c4d8c163054d 0x1664601465ba1fa)) (q (w 0x1af432d88730bc2 0x7364d081cd1042 0x1e8c3a0827f2129 0x1fe40b190430246) (w 0x26840e688211032 0xdf40538178839b 0xa844b2854d0406 0xbf4500904f16b6))) (q (q (w 0x1b7c1e38829014f 0x196e75e880e8407 0x206403a82030399 0x291c82741cd903a) (w 0x1b7441442038e52 0x20740e689609343 0x78411688ca839b 0x25441b81e50256)) (q (w 0x232a095caed09f2 0x2c1c16384f70352 0xa2c0be87d90692 0x20a40e6881702fb) (w 0x31542138514845b 0x8b228ac163178e 0x604007422d9302 0x26de087810b1076)))) (q (q (q (w 0x20a2116c22d1031 0x4ae0e680750256 0x8b40958f030ff1 0x5443d0412b9042) (w 0x24da3d0c54315da 0x38a42d184271a16 0x2f9c82f8e170b3a 0x20843d0836d0a86)) (q (w 0x8b40e680750256 0x109c6858a488257 0x16742d18d090ed6 0x26dc09e81511daa) (w 0x150c159809509f2 0x40642a185150ff2 0x73403a812b1042 0x2944095c819045a))) (q (q (w 0x3ffc13c8656839b 0x28b42df422d9e3e 0x260441442798bee 0x7360e685158dbe) (w 0x2f2c7228a451e51 0x12ac334848b1f3a 0x20623d0caf50aa2 0x84c30741cd839a)) (q (w 0x17242dc838307c6 0x29ac54c49b7906e 0x1ba487e49b98a86 0x4c2095c12b039a) (w 0x9840f241318606 0x20740958960839b 0x784029883a8257 0x17dc3b5882880a7))))) (q (q (q (q (w 0x5c425583730b7e 0x22b24dfc7d11452 0x4ac37089bf1d7a 0x22724dfc12b0dda) (w 0x24c0f249c190aa 0x4134815409384e2 0x423478187e2938f 0x27e23f1c7d1138e)) (q (w 0x1f8c456855104f2 0x209441b86e10126 0x4ac4df800700ea 0x1bb409589bf1276) (w 0x48a03ac81d0256 0x34a23f1c29d22da 0x235c1138729060e 0x271e0ab914c937f))) (q (q (w 0x1d609586eb00e9 0x4ae40b8d491031 0x20fa4e4cf152379 0x2f6c0d881111026) (w 0x1d43fc89d18b62 0x6c482949d58256 0x19fc26e49d980ea 0x16c43058349133a)) (q (w 0x13760d88afb21c2 0x4ac4ea89d91031 0x2cfc028883e8cff 0x6c42d88afb0fea) (w 0x1d4095867f00a3 0x3cc15f87fc8cff 0xb7c72884f904fa 0xb7e35884011912)))) (q (q (q (w 0xec42f8838b04a9 0x203a2f8cdd30366 0xb7e4038f1505be 0x277c0078185166d) (w 0x182c20081f50936 0x6b40d985b10d62 0x54094449b9ba6 0x22b42ad874b02c6)) (q (w 0xb7c24d80a710ce 0x374c68f81910be2 0xec41e385c10b62 0x25427c825c814f) (w 0x6c46e9425d8762 0x126c43c40a7814e 0x21c42d885991a3e 0x29e03a867f014e))) (q (q (w 0xb7e05389c91041 0x21e22adc34915fd 0xb7c43887dd0b32 0x104400740a7814e) (w 0x4dc5a6847f093a 0xb7e2788b030762 0x19fc053807512c2 0x25341358844814f)) (q (w 0x3a241638109068e 0xd1e31381b111c2 0x104603e845d1ff1 0x29e75e899b014d) (w 0x10cc00d860d2085 0x10ce40782271112 0x11fe40585ed1001 0x16e452d86b70561))))))) (q (q (q (q (q (q (w 0x126a2ccc5b1106e 0xac224dc5b11a3e 0x16ec52d841b138a 0x18362d888370b72) (w 0x29c03a917d102d 0x16c441b8a308cff 0x7d414682ac8d63 0x2c4c41b88eb14b6)) (q (w 0x166441448458b62 0x976053807504ba 0x35a46bc800b022d 0x277420083930b0e) (w 0x16c441b85bb11be 0x97434185170566 0x20a403a80a70cfe 0x326c8e68aac8017))) (q (q (w 0x2a12ece170a8a 0x2e41480750936 0x1c3224dc5430d61 0x145e341800b0d46) (w 0x145c053849b1341 0x126c8de882100ea 0x126e41080a700ea 0x3a28bd09b1051)) (q (w 0x23ac68f81f5052a 0x2c4c41b852d166e 0x218214ac3b50b62 0x8fe2d8917d047e) (w 0xac21dac28b0dad 0x16ec52d841b062a 0xc562d888370b72 0x14b603a80a70936)))) (q (q (q (w 0x26dc68f841b0421 0x16c441b85b90b76 0x14b400586a30762 0x1d4053849b0dd6) (w 0x137c78182e88017 0xa3c38a42119052 0x106c30789e50426 0x16c441b85b90b76)) (q (w 0x14b410886a30b0f 0x1d4053849b076a 0x161c18a42118016 0x29c03a821123de) (w 0x126c375800b0936 0x1b7c16f860c8017 0x258403a80a70016 0x2c14a88448017))) (q (q (w 0x2e40e80a700ea 0x194203ac41b1389 0x3e9c41040a78fae 0xa7c6f184aa8423) (w 0xed61cf90d6852b 0x20a2108c211204d 0x1cba108c2111d7a 0x13842728677072a)) (q (w 0x84681b82108937 0x1b6416782370379 0x3cc24d41bd8886 0x89a221d063046f) (w 0x416c4f1452d838e 0xbcc22e86bf19a2 0xcde36983368b0f 0x166617a868d2279))))) (q (q (q (q (w 0x1afa33fc36d1439 0x1a365778e3301ea 0x207a108cebd0421 0x252c16446b18166) (w 0x1b5e14580830222 0x17bc35e849f1035 0x94c36b8817000e 0x127e10888290016)) (q (w 0xe415f82870e49 0x66c24d872f01e6 0x1c562b48c9a8073 0xe3c77480150072) (w 0x94c34a85ef1046 0x47424f84f9078e 0x37dc12986d7102e 0x20a434a800b0bde))) (q (q (w 0x205a01cc8210422 0x84400582530dae 0x17bc0038948871f 0x1c5436a449f9052) (w 0x14446448401010e 0x127c40d83b109f2 0x17bc34a8df70fbe 0xe41c7800b1052)) (q (w 0x2d8a01cc8210422 0x66c1608ea10646 0x1c01c8818810f 0x86430040398422) (w 0x17dc35d85650c76 0xc8c36c86110ca2 0x45ec1b082eb05de 0x94c0ae914d173a)))) (q (q (q (w 0xe3e34a800b0bde 0x129c5c790bf173d 0x17dc35d85331766 0x16436c86110ca2) (w 0x4a417582ef0646 0x2fac5ce917b06c2 0x229c40381551c5a 0x94c01c84c5071e)) (q (w 0xe3e34a800b0bde 0x127e2ce85330c11 0x2e74175834f0d06 0x15a4597836d1042) (w 0x20a40058039071e 0x15f21c7c829204e 0x1aec299859d1a16 0x114430886510bee))) (q (q (w 0xbac191892f0b52 0x1af45ce8e1706c2 0x94c1a7838f098a 0xdb434a800b0bde) (w 0x127a1c7d0270072 0x1a0c1b68b9d05d6 0x15a459786e11032 0x208401c800b071e)) (q (w 0xd3c38640399052 0xe3e01c86a30d06 0x84424fc0071031 0x24cc3fc438f871e) (w 0x150c2d1845908a2 0xe601c838f22a6 0x20821c7c3732231 0x1a9434940398072)))))) (q (q (q (q (q (w 0xc041788771045a 0x94c82f8b9d06c2 0x11462f78beb1822 0x45cc04383950299) (w 0x160c24d80f30b06 0x11664c08818829b 0xe400386df1052 0x1e84439449b8422)) (q (w 0x1fe44c0802a8acb 0xe410886ed1032 0x1fe22d4c8170936 0x1bc77446098936) (w 0x1ffa31dc8b51112 0x260431d45158a2a 0xd7c435463b84a6 0x1b7c31d887910e6))) (q (q (w 0x2bd21afc5ef0a2a 0x208c2c1819b217e 0x126c1af86f91052 0x2c01c85ef0b52) (w 0x22d44c0887286bf 0x13c436f86ed029a 0xe42f785a906be 0xa3451e435f8016)) (q (w 0x11647df88788a2b 0x126c01c87f90dbe 0x260443544598016 0xe436f84591112) (w 0x2b8222cc0390dda 0x10c007801f0042 0x10042d5841907d2 0x1444272849d1b8a)))) (q (q (q (w 0x13c41d881371606 0x160c108835f08b2 0x19dc0de401f8072 0x3cc2c18b5d169a) (w 0x1b7c433828b1c5a 0x412412983610646 0x116430484f102a2 0x2c1088039003e)) (q (w 0x844c085648043 0x17bc22c84f10b06 0x1392010c00b0072 0x160c01083b11486) (w 0x1164278801f02a2 0x22d2010c0390c12 0x54436f887308a2 0x1164278814d003e))) (q (q (w 0x2c2f780390c12 0xe422c82df0042 0x7e41280390dda 0x862f48237010d) (w 0xe6005801f0d61 0x7c01c910f113d 0x151c5e1401f903a 0x1ab420384cc8073)) (q (w 0x19a434583c91ffe 0x94c1808a1b0bf6 0x4de34c81d4810f 0x38fa0a6cfb10af5) (w 0x1bc5cd41bd80c6 0x5341d383530423 0x1afc77e8e371f62 0xc94129819b0332))))) (q (q (q (q (w 0x21c3b887ab0f16 0x2af438e414d81fa 0x1dc40a68e5303aa 0x94c0de80fd010e) (w 0x21c0de864b0bde 0xd82043c0fd0bde 0x12a20a6ca2f0106 0x268400f419986fa)) (q (w 0xb7e29a801e846f 0xd7e4108f15046d 0xdf642d8c0710c5 0x3c7c00a83d11791) (w 0x15f40e881d51756 0x167461984270442 0x20c2d18d091daa 0x190435e8be7102e))) (q (q (w 0x13142a1800b003e 0xdf21d3c23706be 0xe9c2f485f306ce 0xd9e1af800b003e) (w 0x29448be91270015 0xd7e1af8367102e 0x2082077c5e901dd 0x1bac00f435f86be)) (q (w 0xdf6088869e86cf 0xd7c1d3c3671031 0x370439c86ac86bf 0xeb42d143d18a86) (w 0xf441a98ed50b3a 0xc941fe87610f7a 0x34221d6c5430652 0x8dc2a183ad02ba)))) (q (q (q (w 0xeb61af801f0c82 0x1bc4d942df85be 0x2ecc80b80351256 0x7542f989b287d3) (w 0x247435f8a1707d2 0x405c13f85991766 0x46ec3b543e98a86 0x1d243e183fd8a86)) (q (w 0x26e484581d102f6 0x106649384aa880f 0x150c20c83e9080d 0xc2e18589b887d3) (w 0x2f2425543e987d2 0xfa42f985430ed6 0x1c6c3de83fc87d3 0x6c00b81ce87fb))) (q (q (w 0xfa41fe81930956 0xc2c2a189b905a6 0x7c32086bd098a 0xb7c1d6835f0016) (w 0xb7e42a881e839f 0x153452341cf839e 0x2082185c6ab0d52 0x73e00f86e9039e)) (q (w 0x73c410815d06c1 0x205a0e7c3671032 0x244430b43498692 0x9fc48e435f9f72) (w 0x1aac10286a686cf 0x7c37481ce840b 0x395c2269192839f 0xf441ab8ed50b46)))))))) (q (q (q (q (q (q (q (w 0x1c6c3b0879f0f7a 0xd5e2a18be70ebe 0x190412182491042 0x73c0058251003e) (w 0xd5a005c3a7046e 0x150c5f282510486 0x8de5ab875a839f 0x207400f86e90015)) (q (w 0x1d6435c80a88017 0x25aa054c4ef128a 0x14cc2708d3d1a1e 0x117450e85a30ad2) (w 0x218442c885b02ba 0xd5e277849510ca 0x12547b58d3d0145 0xbac6d040a389de))) (q (q (w 0x158c25d841b11ae 0x28c0798e1a874f 0x12541d38b2f09c2 0xe9e34a800b09de) (w 0x1a0c38683570152 0xd5e00580bb0016 0x218442c89b10ff9 0x2a74340809e875b)) (q (w 0x1f422e8a1d1692 0x1a8c6df88250ff2 0x255c68b43d18d2a 0xfa60b1827f18fe) (w 0xf46410816707a1 0x58c176904307d1 0x220c40083e991ae 0xeb440c83d11102)))) (q (q (q (w 0x25fc39343d186ae 0x193c12085f7120e 0x59c34186111d2e 0x2a2a1fec53308ba) (w 0xff436c83490632 0x14cc2b4877900ae 0x11744ad8b49143a 0x218442c885b0ffa)) (q (w 0x59c1ab849510ca 0xc661e8800b0d2a 0x241c2fb83c516b1 0x146c340835d05d6) (w 0x1a0c50e85a30a66 0xd2622e86950d46 0xf16405880906da 0x1c743a78b93233d))) (q (q (w 0x18447b787710eb6 0xc8c19283290db2 0x91c745875e864b 0x447478b846f0e3a) (w 0x16c03283251752 0x125422e83490ef2 0xc960b186950016 0xe541e78a251875)) (q (w 0xf1419288248693 0xd5c341870d0632 0x168218cc81b02ce 0xc642b4836d15a6) (w 0xc6640c882106ae 0x2ef2192c9d71eed 0xc64386835789d6 0x1fe218cc00b0d06))))) (q (q (q (q (w 0xf4600583c59d56 0x20020a7c4ef029d 0xc621fec80b0cfe 0x257409e440787a2) (w 0x4440a780e50412 0x3960058b6709de 0xc64203856907fa 0x39618c80e5100e)) (q (w 0x39418c89b102f9 0x206441086830e1a 0x138c77f843481cb 0x12540888095034a) (w 0x1a0c386414f89d6 0x2c072835702fb 0x3a742a5863681cb 0xe4425f42098606))) (q (q (w 0x3c9c02784e68633 0x25ec64c800e87fb 0x12548b087fd22fe 0xbf446b840789d2) (w 0xf1436f88290016 0xc6436c44198016 0x3c42c88ed0646 0x1ffc5b3917f12f6)) (q (w 0x31e407991610832 0x13a424a891b0882 0x34a18cc00b041e 0x45fc1f0880b05d6) (w 0x2b9c41b8391001e 0x45844a084bd0a66 0x2002069c49509d2 0x34c00783d322fe)))) (q (q (q (w 0x250457383730722 0x2c24a84e922c2 0x34e41481671046 0x34a20cc5dd001d) (w 0x83c1ca86df0632 0xf0a069c00b01ca 0xc662778f6b0a16 0x28fa213c6e1101e)) (q (w 0xe544bd82351de2 0x203c2778f6b0a16 0x1b8445688bb1112 0x59c069800b084e) (w 0x235c3948976884f 0x2c18c87f8889b 0x25ec612431981a6 0x2c24a84ef0a16))) (q (q (w 0x1a8c18c87f907fe 0x34c37680d3084e 0x97c19f919081a7 0x11c393431984ce) (w 0x1c9a1e1c3c31e4e 0xf0c27383fd0086 0x3a5c241844887fb 0x10c393824104e2)) (q (w 0xee4273804f0092 0x10e0b3800b092a 0x34c0798e2d1031 0x126072800b18f2) (w 0x280a072caab10c1 0x195c08f8eb9089a 0x1df41ca842107ae 0x128c07987a309ce)))))) (q (q (q (q (q (w 0x1f422e800b092a 0xee65558820823f 0x12437680491336 0x1086071891887ff) (w 0xc641e183fd184d 0x1b6218cc00b092a 0x9bc2208313067e 0x3ac0c084e70562)) (q (w 0xc64021800f022e 0x34c08e84950842 0x2c02483ff0dda 0x209402486ed1042) (w 0x206c02483ff1276 0x10c1ab88288087 0x2ec3fe40498016 0x12468a8ad10016))) (q (q (w 0x10c0058bdd01e6 0x218456888ac8093 0x2c56c83570092 0x345440740498086) (w 0x3cc1ab8aab01a7 0x12456c8eab1042 0x25c005804317ba 0x125402184eb1a7a)) (q (w 0x6140f240438016 0x343a046c08d0093 0x13bc36a88d9156e 0x11dc36a4117892a) (w 0x606005804309de 0x10420c2c15d0411 0x8265d489e30986 0x343406d896313f5)))) (q (q (q (w 0x1c342d88695156e 0x125434185b111be 0x16ea06dc00b0086 0x19d434d8975238a) (w 0xc8c0c88d2084df 0x139c07988ed142e 0x2c24a8631076e 0x87419b829c8627)) (q (w 0x1af436c86110caa 0xc8c22e827f069e 0xc4c005826f0412 0x2f6440d80430b82) (w 0x1fe441280430016 0x20840c080db102e 0x87627786d48303 0x36c3708ad1225d))) (q (q (w 0x10c5ec81810eaa 0x35c00740db8016 0x2c041c684770802 0x131406d84e922c2) (w 0x36e0058043092a 0x139c16783bd12a5 0x36a0c0c1b1160e 0x36a137c00b078a)) (q (w 0xf52189c04309ba 0xc4c41443199ece 0x60623b81808627 0x10c24a8a050646) (w 0x206406d800b04de 0x602137c3131042 0x10c24a826f0686 0x2c1a0c0c00b01b6))))) (q (q (q (q (w 0x10c0c08c7908ee 0x1fe206dc00b01b6 0x6cc7594117822e 0x3434147800f0303) (w 0x237c2dd89750d36 0x36c23b88370b62 0x10e00584950086 0x206206dcb93142d)) (q (w 0x1bac41481b3830a 0x9be41080430dba 0x22b2189cf3f0745 0x1ba413740d381a6) (w 0x3d7c42c40438086 0xe9c051913910ca 0x10c00588290d2a 0x412c83188b48147))) (q (q (w 0x138407980a30dc2 0x2c24a84ef0086 0x3c0738c248147 0x34f435a84e10216) (w 0x1a8c005849509de 0x28e00580bb0146 0x9be8318c590e5d 0x22c444190db10e5)) (q (w 0xeb436c861104de 0x2ce400584950d2a 0x202219fc0a30086 0xc8c45888730d42) (w 0x1a541d6833f04de 0x28c005849502fa 0x9ba19fc0431672 0x22b443088a70d2a)))) (q (q (q (w 0x418c62c8a1084df 0x219c45a88bb1112 0x9bc19f86e1101e 0x2ce4051800b092a) (w 0x1a8c0be426f8086 0xe542c5417d84de 0x1ff419fca1100de 0xe3624a886510b6)) (q (w 0x117466883370f95 0x20244008edd076a 0xcde59c83671016 0x2ce4831811f1035) (w 0xcfc441411f8086 0x10c0058495023e 0x1efc653822a823f 0x3d45c989d71906))) (q (q (w 0x66c831806f03aa 0x441c08f88b1110a 0xe3413f8367066e 0x10c59c800b0d7a) (w 0x9bc0be8821069e 0x110c496411f8146 0x6fc6ea80d301ca 0xd5c5ee8d3d01e6)) (q (w 0x1254051811f09d6 0x134a051c0430016 0x13bc36a80e781ce 0xcfc3fc80a30016) (w 0x206c021800b092a 0x2094051800b17b2 0xdb41b040a39042 0x35ac30886d90646))))))) (q (q (q (q (q (q (w 0x1ffc34a845d04a6 0x2c755880f1002 0x2a146f9411f8086 0x47c40d817d88ba) (w 0x2e0c00580a3092a 0x21d208fc99b0086 0x221440586e11502 0x10c0058eab1176)) (q (w 0x34a08fc0a3023e 0x3aac1ab8bdd01e6 0x29ea069c00b0146 0x201c370887106da) (w 0x34c08f8881115a 0x2c0518eab0086 0x28e4d088211556 0x34e08580e7001d))) (q (q (w 0x39e00584951311 0x28e4108aab0145 0x8d443280211161 0x3dac172839506e6) (w 0x10c2f9800b09de 0x28c41486950ff2 0x55c53d80428043 0x45c41440218042)) (q (w 0x2a0402141178016 0x11740ab8df2823f 0x8408b811f10ea 0x10c2f9800b092a) (w 0x29ea010c81b1342 0x5f443a81178106 0x2c75584950ff2 0x47e4d080430be6)))) (q (q (q (w 0x1624169917b1865 0x220c5ce82531e2e 0x45f404188850b5a 0x21ac40086dd1566) (w 0xacc755811f1112 0x2c24a86bd0042 0x864cd80a30086 0x47e2758d3d012d)) (q (w 0x28c00584950042 0x5f654a88648043 0x3d42ea8beb1e8d 0x2f147a68c110692) (w 0x2c24a84a31be6 0x820dfc04300de 0x9be05184df0366 0x9bc40b8157037d))) (q (q (w 0x10620dfc0430be6 0x13bc2708d3d0216 0x206a085c00b092a 0x125408f41bf837e) (w 0x6cc56d80ce823f 0x8408f81bf0516 0x8641080a30016 0x1fba051ca9d0625)) (q (w 0x40dc01040cf89d6 0x2c2038020823f 0x39c51387fe837f 0x8408f81bf0dda) (w 0x31e407980431c66 0x1cba073c00b0042 0x101c08588090d3a 0x2b9c1b985d51602))))) (q (q (q (q (w 0x155c6998401072a 0x83c8b08941097a 0x17cc073849509d2 0x1bb400580430042) (w 0x1ba45c140e78042 0x2c0108ad90086 0x2c0446d88828217 0x2b444a084bd1926)) (q (w 0x10c073885b1112 0x13a424a916115b2 0x83c1ca8c7901e6 0x42c00580211852) (w 0x3cc0218e3307a2 0x206c010800b18f2 0x86005802115b2 0x23c77f87db027d))) (q (q (w 0x10e27781511cc6 0x125427787591a65 0x15a456f832081cf 0x2092085c99b0042) (w 0x15a4085854b15aa 0x47e4d0810b8042 0x47c010856918ad 0x2b7c375810a823f)) (q (w 0x842c18821023e 0x2c14d881a8217 0x42c40d411f8216 0x42c2b48c628217) (w 0x47c0ab800b0042 0x8601085831042 0x20aa085cc4b1439 0x3e9c44c411f8042)))) (q (q (q (w 0x151444c413f90f6 0x83e45e8a03037f 0x6c431f8fd11299 0x4d6088813484df) (w 0xa6e51488490c91 0x2daa169cdcb1051 0xc862b685730d12 0x164c78880010535)) (q (w 0x3de43c787471dbe 0x1c3c08f856d0ae6 0x235a14dc81b103a 0x1b2c0d08ccb1e1a) (w 0x89c4f9832b0076 0x6865fe827f1ac6 0x2e2a19bc7690ca9 0x2f446db80b106ea))) (q (q (w 0xcbc1988f6f0caa 0xdd43c583a88163 0x3f1419087a90902 0xc8c36183368643) (w 0x12ac4258712866f 0x9fc26185210e66 0x3f7c740433f9766 0x2ecc29c84aa8693)) (q (w 0xd9e0bf81e486af 0x300419786130411 0xdc40d4830e871b 0x1fdc19c82711e42) (w 0x56c461881110f6 0x21a475e815702ba 0x1b2a187c1510042 0xe1219cc6c52172)))))) (q (q (q (q (q (w 0x20941ba8e7313a2 0x206475e86f70956 0x15b42b987f905a6 0x5742ca8597102e) (w 0xe1640d829b061e 0x3c41a282931285 0x4d40618025094e 0x202a012c111011e)) (q (w 0x9c4012865b0dee 0x112c0a88e6315be 0x15142cd845d0b36 0xa6c1878385102e) (w 0x1f9c1388024811f 0x23c400886b02b6 0x205c2a2859b0896 0x5741878151070a))) (q (q (w 0x9614d81570536 0xcac0d08595067d 0x13141a78163027e 0x23e012829b0042) (w 0xbac191827106e1 0x56c46b833f0fee 0x8426281bf027e 0x1cc01240c382a2)) (q (w 0xc141bd40738536 0x235c23284ab0916 0x3c64358fc513ee 0x141209ac1491051) (w 0xc8409a413f86ea 0x15cc2cb84c50162 0xcfc40d86c30ada 0x23c061807301e2)))) (q (q (q (w 0x10a4262829b004a 0x55c14d80250186 0x208a012c81d0536 0x206c2f3881713a2) (w 0x23e3fc802500e7 0x177c5ed863903b9 0xd9a058c5b104e6 0x6a40b389ed04e6)) (q (w 0x15c40c883f0362 0x30e091812901e6 0x216c07285ed17ed 0x3940ab80c281cb) (w 0x942c88fa7011e 0x12ac4e58226811f 0x30e0b385b10a8a 0x3af414a860321e1))) (q (q (w 0x471480740e58a8a 0x30c07280f19052 0x23c08f8dcb04fe 0x28ba012c81d004a) (w 0x1aba047cd6b22ce 0x19a424584cb05e6 0x40b44fb8fc50c92 0x94415845d0a8a)) (q (w 0x30e40d88250042 0x18741cc86670395 0x6740e940e59e8a 0x3e9c601413580ba) (w 0x24da0d0c6411d7a 0xdd4179805d032a 0x12ac3248f110cd2 0x1762b6902d13ee))))) (q (q (q (q (w 0xbcc36282291541 0x27dc3248669068a 0x3e9c7e2805d205a 0x9406181a10a8a) (w 0x6561ac888880bb 0x30c02e8ebd1f4e 0x7142618cee80bb 0x22f2061d0610656)) (q (w 0x68481688d70b0e 0x4fc25541a1a02e 0x6847e2902d13ee 0x8426285451766) (w 0x221209fc02500ba 0x327c20286f70c9e 0xcfc2b986c31896 0x10a488884ab10d6))) (q (q (w 0x40b46a48f0311ae 0x222c18e90bb20c2 0x131402e827f027e 0x10b202ec0250042) (w 0x5dc524878106fe 0x3d946538f410f82 0x14dc2a3868903d2 0x68610f8a0a827f)) (q (w 0x2a3c5668cfd0839 0x313c6878901038b 0x9c173849509da 0x206a0e5c533104e) (w 0x180c1f241e99502 0x72c410421f8b62 0x9c00688328397 0xa6e7d88902852b)))) (q (q (q (w 0x72c173c4f30d09 0xec458285fc8397 0x72e0e58826860b 0x21e20b5c16b0b8d) (w 0x21b4187c8710a86 0xc864ac8802863b 0x264a19fc01b06fd 0xfd21a2c57f0b02)) (q (w 0x17641db800f1b5e 0x6c42ed8bdb1fa2 0xde48ce43598b62 0xdfe1cc857886f7) (w 0x200a1c2c5511039 0x240441343a38aa2 0xbd4183875a874f 0x359407c809e875b))) (q (q (w 0x27f4609409f8656 0x13c447991e4876b 0xf161d885128787 0x14ac6cc843b0b1d) (w 0x13e408880ad18ca 0x76a056cd6d0762 0x9ec1de813b1272 0x22c0c7427b929a)) (q (w 0x3a0c7c77b200e 0xaf21e8c7b923a6 0xaf627c846d0756 0x1fe21d5c4f51aad) (w 0x7521f2c81b0636 0x20921fac197092e 0x209c0e5802907ca 0xa434288268053))))))))) (q (q (q (q (q (q (q (q (w 0x16047e983448053 0xa61d3802887cb 0xe9e007810f1a61 0x442a1fec3e51d55) (w 0x33fc01443ff85f6 0x3e41d24029904e 0x104656c8820880f 0x10664138a5f0051)) (q (w 0x7060ee81c103c9 0x1bbc41489991055 0x106401488270396 0xa641380290dc6) (w 0xe6c309898f1769 0xa0c19f83188397 0x1e4c3bf8acf1c3a 0x18d419e43198aa6))) (q (q (w 0x6c410085d903de 0x5dc70e433d8b62 0xfe420cce3319ea 0x254a210c53f0aa6) (w 0xd0412f8b2d011a 0x6c42d890450402 0x233c86e8aa0811b 0x17dc66f43418aea)) (q (w 0x3d9c67a8eb4884f 0x152407b812900ca 0x320a07bc1631c5a 0x253c41f44299df2) (w 0x192a165c1b10596 0x4244a640ff81fe 0x16e4133860e8213 0x4b4412442d83ca)))) (q (q (q (w 0x207c410882b0182 0x21aa096c8270052 0x110e43a88730c4a 0x2092224c5e30c5d) (w 0x2d22226c0c10c4a 0x1b6c41340f781ee 0xa440f4451825a 0x3dc54a887888b3)) (q (w 0x380440740f78dce 0x1ffa07bc45d01ee 0x3dc0ab815d0dce 0x3dc55588ba81ef) (w 0x114422c8827025a 0x3804228882881ef 0x3dc0978adf08ba 0x208440d8825104e))) (q (q (w 0x21ec097881081ef 0x61e0c387fc825b 0x11465d082450e79 0xa44d1909b112d) (w 0x2022232c827220a 0x119407b446d8176 0x1fe207bcaab08b2 0x3dc4104465825e)) (q (w 0x11be27f868481ef 0x475a232c4651031 0xa440f882708de 0x1de03b897a88df) (w 0x2ae207bc46f01ed 0x50608e81410a66 0x1ee78d807b0801 0x120622e816314f9))))) (q (q (q (q (w 0x285424884151c99 0x15c41aa827f01fa 0x105637388bc86ab 0x4be400812f10d5) (w 0x15c40af91b51b59 0x3dc52f882682bf 0x120c87684588907 0x1bbc4144459902e)) (q (w 0x126e41380f70917 0xbf450283230fc5 0x208424184590936 0xdb441380f70df6) (w 0x3dc37d8483023a 0x1b8c4744459904e 0x12761938a468937 0x1b3a25dc5bd0f95))) (q (q (w 0x27343fc44bf85f6 0x207441384590997 0x1b8c543812c89bb 0x116440f80f7104e) (w 0x1b341cd84dd0052 0xa422c881f104e 0x4b401489c8825b 0x3dc41380d509ba)) (q (w 0x262c68e888a825b 0x150c17e812d104e 0xa422c881f220a 0x209c24186e309ba) (w 0xa623780f71042 0x34a207bc4271e55 0x82403e838d0662 0x55c417412d904a)))) (q (q (q (w 0x7fc28e812c8413 0xa413f83c7053e 0x36a096c8211056 0x42a06dc75b1efa) (w 0x4b43fc410ba29e 0x130c7be412d91ae 0xcac4f98991177e 0x2db45e8442782c6)) (q (w 0x471c22e838d0c26 0x2094014827f0bce 0x332c4eb8e96871b 0x20aa22cc0290bce) (w 0x29a1c6c3e9071a 0x1d8c5b68bd104b2 0x9fc2f391c70e36 0x2b4401486131802))) (q (q (w 0x7ee0fd9102814f 0x235c0fd8d49014d 0xe3445488af0c26 0xe36014812d0bce) (w 0x1d6c3a2807d1f51 0x1164600845d1ede 0x202c40388110c26 0xa409685e7071a)) (q (w 0xf5c01e810680fb 0x1c647b38571024a 0x1cd422e829d0506 0x22d2096c75b1542) (w 0x642b8886706de 0x3a04096438d8052 0x18642b986c4825b 0x4b4531870887d3)))))) (q (q (q (q (q (w 0x20b4150445988ba 0x42a22cc45d08b2 0x2e2a085c75f02ae 0xf5a237c0650036) (w 0x42a241c05b007a 0x117422c86d305e6 0x1e141d444dd8c36 0x2e840bc840d0e82)) (q (w 0x15cc335829f08de 0x42c2e987090ada 0xebc22e86d3071a 0x2a821c6c02904b6) (w 0xe343448b7f0e12 0x116436984dd04b6 0xe3603e882508ba 0x21d419ec3590679))) (q (q (w 0xf1c2f681670eaa 0xd66014807d071a 0x15cc3c5840b0751 0x120450e8777005e) (w 0xe360b1845d1692 0x102e64b85690ef1 0xd64898838d1049 0x4b21acc82b0052)) (q (w 0x11743098f6f082e 0x42a096c0290bce 0x105c7b7812d04b6 0xa42f3845d0c26) (w 0x103c017410b904a 0x184c5a48a1d075e 0x42c41281630052 0x208403e83591056)))) (q (q (q (w 0x37d450e402f8ff2 0x207203ec45d0be6 0x46ac017405d80ba 0x3e48838852805f) (w 0x9fc46b822701ea 0x19e45cf40f9a05a 0x120c2e9837b0f96 0x1bc09280f9205a)) (q (w 0x259207cc0290be6 0xbc410410ba1e6 0x2a841228f58805f 0x1ca44fa853f235e) (w 0xc245688cbf23aa 0x1bc344883114f2 0x41da096c0290be6 0x1fe21acc2451eb2))) (q (q (w 0x84103402f805e 0xbc4148029003e 0xdee010881e805f 0x22d2017caab005d) (w 0xbc410438da3da 0xe5c2278c0a805f 0x10362108cbe875f 0xc6665f853f0631)) (q (w 0x26ea210c53719cd 0x11661eb8017802e 0x11be2748a4319c9 0x2064821809f1055) (w 0x2e7c1de80c4813f 0x48c02d80651046 0x11bc4148f090252 0x219a04fc5af013e))))) (q (q (q (q (w 0x1be4062c8b5067a 0xbc1b5901e88df 0x1d2a04fc02f013e 0x1be4017436ba086) (w 0xf1c1b58819018a 0x212c08540c5854e 0x225a1b5c8f10e96 0xbc1e3836b0866)) (q (w 0xdac237881886d7 0x3140aa802f078e 0xba04fc81f013e 0x1be443740c588d2) (w 0x3cc1ca8ce486d7 0x39c41b981250baa 0x116a219c06f09d2 0x12a42fb82eb06e6))) (q (q (w 0x88424686511eba 0x11e43cd8b9f044a 0x38cc8fd803b0d1a 0x5cc0b88aef103a) (w 0x17b41298e4902ee 0x3d406142258052 0x10cc40f40c39aca 0xbc04f80c5044a)) (q (w 0x10ac8b2409f8052 0x42c1ba8c0b01f2 0x24da062c02914f6 0x14f45d240f588a2) (w 0x113c8b2834901ea 0x40b40858375018a 0x3160148a7b0bda 0x1e7204fc09f1051)))) (q (q (q (w 0x2f3414d40f58612 0x2d042868aa11642 0x32fc39485f90a7e 0x29e407cc68923aa) (w 0x2b4401485ed0d12 0x36a112c82b0b22 0xa6e46b9057060e 0xbc07a81550449)) (q (w 0x1ca411b409f813e 0x89613f910701eb 0x113c22b87231991 0x17b420b84b304ee) (w 0x3a4c1e785d0846f 0x4444153831317a2 0x1e7487f861305e6 0xa4094805b0bda))) (q (q (w 0x164411b879d03f6 0xa9e30980290bda 0xa475c87ad0541 0xa42f6834983f6) (w 0xa9c01744518c26 0x3c240e242a7813e 0x12544148b7b0abe 0x23c444b41c589d2)) (q (w 0x3a0469482a088b7 0x12d42278bd088d3 0xde4234814b04b6 0x5540e2845b0216) (w 0x184c2e085ed16da 0x11a60148591046e 0x3f947c3868f06fd 0x17321bfc6130656))))))) (q (q (q (q (q (q (w 0x2392162c5cb058a 0x19bc333829d06a6 0x11a2162c37f058a 0xb1419c435388a2) (w 0x3d3c3af87ab0bda 0x207a162c6130052 0xa9c04f802f06a6 0xce61b588a2854f)) (q (w 0x45aa153c2a71055 0x29c5508417079e 0x1ca4094879d05fa 0x1a2453c8d550bda) (w 0x29c07c43538052 0xa42f6868914f2 0x29e419682c4814f 0x20ac05383530d12))) (q (q (w 0x27c01782a70b22 0xe7c0ce85d0814f 0x714062845a833b 0xd22062c3390b22) (w 0x170406241c58c26 0x2d8422b8dc2818b 0x147c06282531ad6 0x1d8438f87c3020e)) (q (w 0x7143e5825b0ebe 0x674805806f024a 0x164411b85ed0c26 0x27c017882b0052) (w 0x4b4415402f814e 0xa41bd80a7005e 0x1d3c6ef8716805f 0x6600c8828813f)))) (q (q (q (w 0xf1c01480fb1055 0xa41d7840c814f 0x47ac8b58aa0818b 0xba096c7291aaa) (w 0x468c00f40a7814e 0x676014802f014e 0x213c3fa800d1615 0x360d885b108ee)) (q (w 0x205a10bc2170539 0x3441142379a36 0x7c26283c7046e 0x314014802f014e) (w 0xc62006c19d005e 0x14567866f198e 0xbc014839b0bda 0x36412800d033a))) (q (q (w 0x2dfa017d0610449 0x29e55088cf04c6 0x2c3c49b916b16fd 0x10bc5488b0923d6) (w 0xa4394839b0bce 0x3600687f8818b 0x6767848b07139d 0x20c41ac8e7f23e1)) (q (w 0xa43448a790e56 0x58422f840a844b 0x340788822846f 0x229c012889c81e3) (w 0x94446425b8052 0x4a2153c029111e 0x205a0b0c06b02c2 0x47c01440f181e2))))) (q (q (q (q (w 0x207a18cc81f058b 0x844344349823e 0x6c4058435390be 0x1f7a1b5c8190163) (w 0x2e7c28f817109a2 0x48c02b805b00ca 0x58c15981610252 0x34411836b1042)) (q (w 0x9441040f181e2 0x3c6078881e82c3 0x3c441486f50019 0x22dc010889c81e3) (w 0xdfe37a882886f7 0xf3e46180211145 0x3c2205c1b11525 0x1752078c0290032))) (q (q (w 0x5c41b981d32156 0x17cc301900f19c2 0x34411802900de 0x4612078c82901e2) (w 0xfde3c8849307ee 0x19cc1fb80030535 0xbd41d681ed0f2a 0x9fc1ec87c711ae)) (q (w 0x128c34486591d4e 0x150c82b835683db 0xf1c0f682a7044e 0x190407888211d4e) (w 0x207a0f6c817001a 0x20840fe882306d6 0x7b6078800d03da 0x17cc03785c3005d)))) (q (q (q (w 0x7b407888170052 0x2f343d881d4805f 0x166409f41d58d12 0x170c0fe80a70456) (w 0xa42f9806f03aa 0x190407882b31042 0xbe0f6802f001a 0x4fe40b8ad101e1)) (q (w 0x340f6c7011031 0x3d9c263402f805e 0x1d6c13e8283059e 0xc8c19391eb053a) (w 0x16f441181b1176e 0x3c409f802f05fa 0x262c207849c8457 0xbc17e8c8f176e))) (q (q (w 0x17cc03785c303aa 0x1a2400686410456 0x29a017c02901e2 0x208a053d1eb0e52) (w 0x4fc01788210816 0x29a09fc00d03da 0x38d42f9806f03aa 0xbc078813f0052)) (q (w 0x2082017c00d0c82 0xd9401740f183fa 0x21ec010886e805f 0x1ae0358236827f) (w 0x8ae44d8021115d 0xd94006802f0315 0x348c08828805f 0x3438088211b96)))))) (q (q (q (q (q (w 0x1eac30e83be8317 0x2a843af8b7f119e 0xc640c58818846f 0x2ac4456418b86ca) (w 0xa9e3d288288537 0x1c443c0805b1cb1 0x265a02dc7410e8e 0x38f42e78b530076)) (q (w 0x5e414f866f0ce2 0xee014839b0bce 0x235c28481ff2121 0x1ca471c80fd044e) (w 0x38f44cb85ce859f 0xa8414f83070cde 0x403283d50036 0xa4394839b0bce))) (q (q (w 0xc1c8f4821680cb 0x19402d803b05eb 0x141cd8729059e 0xa9c0148e390bce) (w 0x62c01485e7000a 0x3ae4792403b805e 0x38145ea405b82e6 0x1bc3208a910ae2)) (q (w 0x1cfc05a8405118a 0xa41cd85e71816 0xa6c8d1845a80cb 0x1ce420c87c28537) (w 0x14320829b199a 0x393c1b2805b0052 0x10144628a7b0b2e 0x179c605873f016a)))) (q (q (q (w 0x62c01480650736 0x36006802f0076 0x2eb4625907b0f1d 0x7fc113402fa29e) (w 0x343fc403b91ae 0x16e0ae802e801b 0x19617c81f91ab5 0x2d608982931b4d)) (q (w 0x11542a3901b07a5 0x218c602885e8227 0x41c092418b90b6 0x5e41418001002a) (w 0x208a0fcc2a1053a 0x2fe20c5c18b0da2 0x96422989370d1e 0x1d94300864f0ca2))) (q (q (w 0x205a149c7570ee6 0x41c248429b909e 0xa04179829c820f 0x1d7c625824c8503) (w 0x55c4e382810ec2 0x48c01a8128849b 0xb3e19c889a854f 0x408a17cc45b111d)) (q (w 0xc1e1e782cf0042 0x206a001c003020d 0x2c442d410795b2 0x2c4430431990d6) (w 0x290c60a40b190e2 0x227c01088bc8673 0x221456c889286af 0x15042ca91b086d7))))) (q (q (q (q (w 0x410c5d584a90956 0x30521dfc74b1096 0xefc40e43d587ba 0xec414d43bf87aa) (w 0x21b214dc81b077e 0x21b21dfc6f7043e 0x15141da43d98292 0x55c68a8129006a)) (q (w 0x20941ea83be876b 0xa6c41281951052 0x235a0cac823001a 0x4a214dc42705da) (w 0x20740b18123084a 0x58c14d881b0672 0x656411800d032a 0x220437c836510d5))) (q (q (w 0x43cc821429b9112 0x235c3a582ed9096 0x2e219cc41105f2 0x2ecc0bc84a90a9e) (w 0x27f45cf851f0196 0x2e60918129006a 0x16c44278fb31229 0xce614d83b10672)) (q (w 0x121c09280f3122d 0xdcc5c384a900ae 0x2c0c17c83e71b8a 0xce445684f115b2) (w 0x314214dc29b0762 0x27cc2fa81910ad2 0xd9414d43398656 0xd240068823032a)))) (q (q (q (w 0xa400c881f0052 0x656006881a8033 0x205a14dc03b0031 0x13ac09280570712) (w 0x20621c4cc1501e6 0x6c42ed867d1d0e 0x208c1d881f7102e 0xa6c00c819506ca)) (q (w 0x60e0c1838c8033 0x156a00cc0290032 0x64414429b8362 0x4a40ab88a68033) (w 0x2dbc43981c70df2 0xdec11381770186 0x2dba061c029098a 0x30c1138dd30322))) (q (q (w 0x30e16281950032 0x186c39e8fed0ca9 0x9348a68bad048a 0xe3601485ef02ae) (w 0xf621dfc3d50821 0xe3626283b5071a 0x2cda1dacfb310b1 0x12c4007838b1a8a)) (q (w 0x2c9c822843d088a 0x52432085b1180a 0x20641d880290042 0xd941df838d076a) (w 0x30c41181950032 0x18c798438d858a 0x17bc0eb82a5195e 0x5cc0f380290496)))))))) (q (q (q (q (q (q (w 0x209410f83d883af 0x5cc28f83bf03ae 0x64411819506ca 0x60c414838d0186) (w 0x38fa00cc8290052 0x30e07e8a170a5a 0x105c24b8fed0e79 0x45345d681c5049a)) (q (w 0x6401485e102ae 0x1f2401483491456 0x1f820b9c3650052 0x1be444041838016) (w 0x5e20cac41110d6 0xa043ad874505da 0xec111822711ae 0x75e0ca82f904fe))) (q (q (w 0x147c14e81ff0171 0xa9c0918b9f0506 0xa7a05cc12913fa 0x28a20f3c65d12ce) (w 0x6e5ad801b0296 0x714149840517a1 0x321481941ff8c26 0x105c39e86670d1e)) (q (w 0x7140ff849704ee 0x2e408581531456 0xbe414081d7098a 0x17847e740b9832a) (w 0x32c32f41c58052 0x1d1c38887810d26 0x2e20ebc1e70e82 0x4c22d40b9838a)))) (q (q (q (w 0x7168f782cf221e 0x174205cc0290172 0x153c58789eb17fe 0x32c5d984a90a7a) (w 0x1d7c30f85cc83cf 0x79c80a871d0cda 0x4a41538beb03b2 0x17a4140902d0246)) (q (w 0xfcc24241d98052 0x79e3af8aa10f02 0x79c0cb8f9504ed 0x42c515801b0c26) (w 0x40b480584c503b2 0x7140ca82f90502 0x6e01480b90bd2 0x6c05cc307027d))) (q (q (w 0x6e01481c5098a 0x1214365866717c5 0x6a085c32b1fca 0x64006817306ca) (w 0x27f401a81d68033 0x226200dc1230252 0x8444588af15b2 0x6600c8828806b)) (q (w 0x3d45c98037142d 0x235c1d6872901b6 0x36e1c4881e806f 0x2e5c28686c113e1) (w 0x18ca094cb7f119e 0x8444541738e52 0x5fc695419590fe 0x2aac00c417f8536))))) (q (q (q (q (w 0x7160058898832f 0x75e0b885f71a59 0x233c6c1835502e5 0x1a24291857103fa) (w 0x79e2a3893083b3 0x7fe2b7873f0b41 0x3e210fc34b1049 0x196401b40f995a2)) (q (w 0x208c06d881a806f 0x410c01b40db801a 0x207201bc2f50d12 0x6401b80db0036) (w 0x6e014800d0692 0x864211863d0315 0x2dfc59081731206 0x262c32185f90a7e))) (q (q (w 0xc2456880f91e56 0xa41a482f50d7a 0x340cb80190c82 0x1cc43a481f8806f) (w 0x36e2ff87bd0f86 0x3e643f83191105 0x3e4058847b1ea5 0x2d041148b210ad2)) (q (w 0x29c20785330a7e 0xc245688f2b1316 0x207c41288230692 0x6c0a880370052) (w 0x6e00681970032 0xae42e88fbb0749 0x1ea400084910f16 0x613f8223137e)))) (q (q (q (w 0x1d0c39d800302f1 0x19bc3c3878d053e 0x3eec01e8f9b074a 0xbd4000812d02e6) (w 0xa42f086131aaa 0x36a000c0290692 0x2b444c58f2b0aa6 0xd2400082f50612)) (q (w 0x6c00680190052 0x21ac19e885a8003 0xe35e86411106 0x34b4448862d1029) (w 0x5e400a812501e6 0x46bc3c983230e8a 0x3ef42fb81710d12 0x262c79586710aa6))) (q (q (w 0x13141848acf1c3a 0xbd43948d1b0682 0xe68d8003221e 0x22bc430817f0015) (w 0x5601488a71102 0x6e43586ed1115 0xc2470e81d7042d 0x5488781c50036)) (q (w 0xe0148d1b0006 0x206200ad1e710d5 0xf64108037a3ce 0x1040e240038006) (w 0x6400680028163 0x10a2001c001032e 0x3a8c753832f0922 0x9fc76580fd0aba)))))) (q (q (q (q (q (w 0x124434840db8d12 0x4b47cd84c90cde 0xfe439487450ec2 0x2d0c53c8f830f26) (w 0x17846aa90930c26 0x36c014842f0d12 0x1048f3886c81b7 0x2094410910f002a)) (q (w 0x393c26640db81b6 0x14fc2a99055099e 0x2b3c65f827d0ce2 0x17dc696888b10b6) (w 0xc2470e821702e2 0x2b4401480e9038a 0x5444040e981b6 0x5488780b0802b))) (q (q (w 0x36c07488250052 0x6400680010006 0x207a000c365032e 0x2c415400395b2) (w 0x34001881a8163 0x17bc1298d668007 0x47ec2de82032112 0xa4500854d05ea)) (q (w 0x3a640e80db85fa 0x3e0c8b282451f61 0x1a243098b43046e 0xa42f7872905ea) (w 0x1af4182882281f3 0x3e440b864109e2 0x3a440f8591006e 0x640008003103a)))) (q (q (q (w 0x3d40e38b6e806f 0x405c32c80e9844e 0x434482f5006e 0x18642bc40378032) (w 0x233c5bf87ab1a16 0x459207acaa10ebe 0x186c6b38b211f06 0x542f780f5048a)) (q (w 0xa439482f50d12 0x405c83080e8802b 0x36c00a80e985ea 0x1644001803710fa) (w 0xe00c8001001a 0xa0c065812d1dad 0x1e2438b8123074a 0x3e0c2b68c4d0b2e))) (q (q (w 0x1c2403180591642 0x4a455081d50c36 0xfa42f7872905ea 0x208400ac0290d12) (w 0xde07480f1128e 0x7f400a8c7b1039 0x3400080371042 0x407480030032)) (q (w 0xe006881b0032 0x80a00ac2fd0975 0x18c04f403785ea 0x35543cb8ef90e3a) (w 0x5cc3af87610eb6 0x3eac00a87290bde 0x166014868914f2 0x15dc0348f831dc9))))) (q (q (q (w 0x43741ac861b0e12 0x1ca400a834100b2 0xa453c85ef1f56 0x16444a380598d12) (w 0xbd400a40638186 0x39bc7de40159f56 0x18c8eb40698aee 0x166061805880c7)) (q (w 0x400180631035 0x29a031c00d0032 0x54410852303b2 0x3e2200ac0590186) (w 0x148c25f80e902e6 0x340018063002a 0xd24000c0010032 0x19ac53c40038052))) (q (q (w 0x5040e24015923a 0x641848029221e 0x3440d80010006 0xd9a000c0190772) (w 0x43fc400384ce 0x3688281008003 0x13c459385670bf9 0x418c6108b168033)) (q (w 0x1f4c1e040599782 0x227c165896f021a 0x213c4e884411042 0x43d2031c0010da2) (w 0x206204fc3c31b8a 0x53c7010ede 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,106114483028008),(2,66527433515093),(3,12953264180),(5,17114497145),(6,684615321202122776),(9,139102516093015),(10,563012079385419817),(11,3320792278522472734729),(12,9372026980363715403977),(13,1013419875777445952),(14,84121834545192),(15,140203840405625),(16,17114521721),(18,64987585124560023427915816),(19,2040039),(20,983093),(21,824226905892225049),(23,1824027674583572512),(24,8338811121961370976389),(26,7932667471775052496968),(27,4612190463371457765422),(28,563012082338471968),(29,3691421741),(30,7516979264),(32,16174981321),(33,64987621806386135186079777),(36,96766151139368),(37,13825794191),(38,65289927318514506325500039),(40,9408879926766961352744),(41,8486398590298805567528),(42,544992185599828009),(44,35893516918728439869186769591046938665),(45,1824027674583572545),(46,64987585124560023898038325),(47,572010483352526873),(49,69822218095531753130598440),(50,571992890495377453),(52,572025879736803407),(53,64987510905224968611766289),(54,1080917243057479712),(56,2109625640724954896890133483814928),(57,64987142191033072449142824),(58,1135039063399112893),(59,959350843269849225),(60,314473646348316744244521140240),(61,626462949731893429312716677255),(62,4361238036175784445256606333272089),(64,110510113611816),(65,100609676443681),(66,80274080735272),(67,20937876534428526660670805463234060313),(68,84121834528808),(70,76775645023126360973303848),(71,171523084407756925817779771394780966518825),(72,8485894127209840713753),(73,905329638980591656),(74,110511187370024),(75,968391031362994228),(76,1842040971433844782),(77,7379346223155702169641),(78,16711950462),(79,68010121106634758943850632),(81,1823997984950714393),(82,4462657519995044427008637865156681),(83,72846082238640456072618037),(84,1139528917520162868),(85,17281444704722641977908873823422398468),(86,76775312950215533928046745),(87,968374536943902772),(88,14228111481),(89,544997683157966889),(90,968380035039068307),(91,7933005259341841858662),(92,4649138019455497584704),(93,14295834777),(94,72845750548569684563787816),(96,2039910),(98,4686036001306335322165),(99,3800421132488084480022),(102,16979255381),(103,968391031363395636),(104,626464763231352861888351043656),(105,7969961830870668206214),(106,16712081504),(107,8523382169133892935827),(108,16711868440),(110,648580475258576928),(111,84122639949876),(112,8301994206005082398760),(113,117107988783156),(114,38387859348754407243718697),(115,968391031631585332),(117,117107988668468),(118,4169432591650964299855),(119,67706597951743497194602537),(123,1040421682399911996),(125,7379269653164534194229),(127,119989097609474187471429636),(129,4169432557562009690129),(131,123709488275528),(132,824242854582886440),(133,21103725755664602350473020748891275308),(137,37782769222615993248432188),(138,968374534258720808),(139,6751837129488111837209),(141,69827377668149),(143,14429438073),(149,12886392885),(151,1121506263210393624),(152,738659064540209217),(153,569517405213601089508321861672),(154,3837386678228132069383),(155,468400752277372933),(156,7969952794534355320872),(159,864760405808562240),(161,14295441480),(162,9408708772935536533544),(163,69827377766487),(164,16980123760),(166,55312968442330208312623145),(167,7933059328928937877544),(175,38387195238940656766492694),(176,67707778953244009176670248),(178,4686035998007196393489),(179,1080990367828877417),(181,8302007694811517296680),(186,1013427577325887670),(190,72542264354723865393807385),(192,1040455773166034984),(193,1139528367697019001),(194,8389402689),(195,959366781020323864),(196,11611185204),(198,11074052148),(199,5152328795947664385604558074060841),(202,900789202827526216),(204,11953873010817193541636),(206,1139534415213011127),(208,33854018585804027250221100),(209,8522967767039607234585),(210,959377231817392261),(212,100617059360808),(213,96218475716648),(214,127005338427432),(215,100616522227752),(216,127005875298344),(217,12885925985),(218,37783101264014815430705177),(219,68726725287989),(220,7969817686545534189713),(221,819750800901324841),(222,391843406902665221),(223,1144030862041161821),(224,8486322025807276703784),(225,11602018593863498179444122817215472223836354977816),(226,116556689252436),(229,453124442385416927456174727241),(230,1085463728470687784),(231,37783064370525570110726185),(237,792724804889280552),(238,96768164659240),(239,130300651741281),(240,91270472073256),(241,96768164429864),(242,96768030212136),(243,1837537373954220110),(244,900773256150458393),(246,16175079488),(249,5152326320370185542513675290861574),(253,508967238012215341),(255,3837386691425358962720),(256,9372026980363782176934),(258,68727664771117),(259,139102583955577),(260,572010483889397785),(263,76775644937516729923870752),(264,257513593392104541819395899417),(265,130303738839080),(266,1017911383931650100),(269,90169886793780),(270,8523395679382884524164),(271,14295105608),(274,172884213875440681787548629079085302587433),(275,3691421732),(277,1008875593884500054),(278,2535581007550171734135710301929516),(279,106115154231348),(282,4169432588350818664516),(284,7379589433477626142761),(285,90170222338100),(286,4381532852988701921359624315895862),(287,71939609671691588635885593),(295,4169459613796336648237),(298,8523364146484884848772),(299,1139547609486663704),(301,569520125739493608946569486376),(302,34155733477834273908514848),(303,106114751782952),(304,132503030849576),(305,33854018585813373099032620),(306,21103969164386584899639153138088656940),(307,106114751766568),(308,9408911450314413629510),(309,132503634845736),(311,8892371093251708624936),(312,106114751537192),(313,132504104607784),(314,132503030603816),(315,4686031508153813434415),(316,90167269097557),(317,1557195079943776963564925630339763399852693563626738548776),(324,16911884341),(325,12282388532),(326,12550823988),(327,12013690932),(328,1148518521837371432),(330,1121514516997365801),(331,1121506265894813760),(332,38388006963239394573197385),(337,4575283467173465800748),(340,103366039732276),(341,1117019159009239113),(342,97867541938228),(343,846774597487591476),(344,103365100077108),(346,4685909891720541708343),(347,68010121106633659432599604),(350,8892299031260832145448),(353,571992890830880815),(354,14429438005),(357,1040432129505411112),(360,109959283810345),(361,138546988720181),(362,33539064520726),(363,106113677393944),(365,62128917282833),(366,68727664713793),(367,14362091605),(368,64986515060298955814387752),(369,954873084783132724),(370,968391031027605556),(371,16711950551),(372,1139528365683712054),(389,309521886191296826383117172780),(390,106115557187636),(391,9298167925025503092800),(392,139100906020916),(393,14942191492716252307462),(394,72544072527512889412976680),(395,132506655056079),(397,508960090381426713),(398,9298167936027263213632),(400,9298113859840010592280),(402,122105345167751378073215025),(406,572025879065534511),(409,9371981927318366920809),(410,38388006891179600975142974),(411,3914970567321262461349009656774719),(412,69823399074479079516725301),(413,68726725025851),(415,1459212463857246245),(416,314474552268048816757071593516),(418,1013432526470570197),(419,9408924972107942797352),(420,8456708182),(421,16174981192),(422,864791744037937204),(425,819724409534857270),(427,1080933187922559062),(428,38387896287282397079478280),(429,2576175538828874190838386907365422),(431,9408924972108479905833),(435,96768634191912),(437,8855450583501760004168),(438,123155503390753),(439,8523219990610918957096),(443,534855083486272505822936105063),(445,1035897191648772182),(446,968378385771470900),(447,16175079548),(448,38387859348748909282779161),(450,14228103261),(455,15503040581),(465,954846692275626008),(467,65289927305011402011459716),(468,807168341448901064183173947460),(469,1013428127551135879),(471,36574175399359794083340313),(477,569520428118590073068315631753),(481,1013428127350202518),(482,8523409190731657060485),(484,4169450606598088564777),(485,139103322218702),(486,8855473066865884733464),(487,1134976383652405334),(488,4888632710788249733009307142922386),(493,72846562344937013403631668),(495,68725986951193),(496,959370085729984564),(498,1013432526336352469),(500,572024230469443663),(501,68010268698601747398205585),(504,12013019189),(506,4685941425711475925000),(508,224306412503116),(509,6752183906659956334624),(510,8302016736099860668569),(511,572010483352526901),(515,807162900397206027469699883031),(517,8523219990611120283688),(521,37783101318061311977275438),(522,1121528261563629680),(523,4685981958661636489263),(526,69521204589672051367919750),(528,4612194978517702336585),(534,623994323687855698054220939304),(537,626465669888815026931123953689),(538,968384434159108228),(539,69521204589664903871520921),(545,594280739471172763566899650624),(547,1134960438116098101),(548,38387564200843729929953305),(550,9187559482443424260169),(556,2109593453377239134821559449468997),(557,1013426472713093184),(560,508963937396793361),(562,16710631448),(563,869295340913229876),(565,123709354025161),(566,1035945025773289496),(568,123709689569425),(569,38388006967750141697253431),(570,3800443657084364988487),(571,127007888285736),(575,8855337958877063618584),(581,16712081532),(589,1121528812661620808),(591,10268180532),(592,4868332968815122207110636991185031),(598,869298644212678696),(599,9372026963314640625769),(603,977398229745565748),(608,7859258839083149664308),(609,34088551882759),(613,16711852056),(617,972895731307413637),(618,563012080190693401),(619,508960090381541455),(620,563003285842657312),(621,16711139392),(623,12952436760),(635,103366039478324),(637,136897654210624),(645,65289927318514504312086568),(647,1121515618521759816),(650,1017933926738911284),(651,14363033724),(654,131954818097257),(657,572025878663061551),(659,4685909891720541642807),(660,4464440855001540378631),(661,76775054659769705311027350),(663,8043753310768959438996),(664,11419241682131789795780449785863671153231011323922),(682,33249297426088228964261943),(684,16980295801),(688,1139534410984390680),(710,572019281593229374),(719,1892472),(722,8302003222551192674454),(723,3800452665382795665449),(727,15101075580),(729,16175079544),(734,572025876515356719),(740,124257967702056),(750,968391028141760564),(751,1085473624209555496),(760,1040449724912705576),(771,864775246732394560),(773,139103388934184),(774,76171182113325094168592424),(784,959370087005102132),(804,50583239622709),(809,562985691509088288),(816,38387859348748908074704921),(817,7896161332229927927872),(841,1824008432324231172),(843,572017630178107414),(872,130857387352104),(897,15101075582),(899,103366374359080),(903,53332622876704),(905,216055242866692),(907,218254266122244),(909,213858904293420),(910,222652312633348),(912,1148524020133732499),(918,623991301004412306905442451497),(923,76775645023134608787054745),(925,3350807),(930,3252517),(934,314474551308673998739841744921),(936,314470925970241356379577516064),(938,8855337975369738035254),(939,216057927548972),(940,117108257234996),(941,217707194990636),(942,213861052039244),(943,222105241501740),(947,8486403077402872586264),(950,216060075294796),(951,4686036000755102965813),(952,1819489987813892140),(954,628941248031092350388593606804),(959,3252549),(960,3318085),(961,534855082268683806469490794558),(965,3318087),(967,222657145061452),(969,217709342736460),(970,26643054691),(972,563012082338439233),(979,35737685008401),(985,33551454891329966674599942),(986,9298113876332685008950),(987,35893516918730857462395918892006711334),(989,1480776851709827138538265917972498),(994,97866803617844),(998,1139543207076954136),(1000,138552692973661),(1002,7969952807179208827016),(1004,1148518522240204950),(1006,1139528367697559616),(1008,1144053407936053374),(1010,69521204589664903401627795),(1012,65289927318509008431759492),(1016,562985691106353184),(1021,8523368657784314855557),(1033,69823399006939383589814312),(1048,37783433377475084505653256),(1049,8486470648441458442281),(1050,103366375276596),(1051,11073388584),(1052,7896062248092404195380),(1053,8486322019207656554536),(1054,100616321007668),(1055,824250001341349928),(1056,100615246479400),(1057,4685981958661636341798),(1058,8892371091603581206568),(1059,14905261975772955222054),(1061,37936842579973),(1062,7969952822025031721012),(1063,127006882062376),(1064,6752071343057886674985),(1066,6510272597),(1067,567522276753776686),(1104,1121515609998917656),(1123,6973693516461695598632),(1124,4169428079254102941764),(1125,139100905914420),(1126,8892235973168259457064),(1127,69827377741886),(1128,76471974546469242857127960),(1129,563012081533165641),(1130,6862981519123384008744),(1131,4026982453),(1133,3837386676579804192790),(1134,463922444504735766),(1137,47832447057945),(1138,572024230469492798),(1139,562985690569449504),(1141,1085494518957334568),(1143,6174728277),(1145,1013428127551529110),(1146,7969952822025367101492),(1147,4362510386),(1148,4612122903328390979609),(1149,9335137999664616996916),(1150,977347095474798616),(1151,1013430326977044532),(1152,16711868569),(1153,3542202753600629358668),(1154,129755525840936),(1156,4464621033075656753200),(1157,977365238222078024),(1158,7969682573058013659200),(1159,69277555032128),(1160,140203907670151),(1161,124807187562548),(1164,81373725884456),(1167,8892344071655152361618),(1168,38388006963242141405921340),(1169,1013428127148482695),(1170,968380035038740532),(1171,468412297619251205),(1172,14295277620),(1178,999917878962077875),(1179,3320765255823988736044),(1180,98417364869254),(1182,7933059319032997666868),(1183,117110606028852),(1184,117107988676660),(1186,990910129816936500),(1190,84122438541352),(1192,124805576818740),(1194,628946386261009648188560425095),(1197,5608247083309310836769),(1199,1639378441399410732),(1200,1753173),(1202,46733808074805),(1204,1139516820879081524),(1206,118207768879236),(1207,100615582834820),(1208,12214345781),(1209,68727664812085),(1210,119861063303365),(1212,2535603291679103700820683603165228),(1213,117108257235078),(1214,508942496181854240),(1215,1139542110049198132),(1217,1017903684128817244),(1218,6752310054179102490656),(1219,7969898769480768733329),(1221,69827377725500),(1222,1135039062661013700),(1224,571992890495336480),(1226,571992890495352870),(1231,8265042131474853978208),(1233,16711852233),(1234,824241199543394336),(1235,959364588171894836),(1236,7969961822624330858628),(1237,33854018585810625662386222),(1238,4685909891719199383577),(1239,572008834085085222),(1242,4612240023311276949550),(1245,3320792278522472734724),(1246,1135039062660972740),(1248,1035945568885284949),(1249,116558232870965),(1250,1135039063399170237),(1254,16711852185),(1257,100615582687284),(1261,8522967780235223162905),(1264,1144014920733589556),(1266,106114818875444),(1268,53332622934041),(1270,869295345074798742),(1271,67706967008232606685118516),(1272,69827377856604),(1273,571992890495377446),(1275,6510256210),(1276,68726725247061),(1281,508960090381426720),(1284,77077913330979720786182196),(1285,33854018585804027250196524),(1288,4169401049959085973529),(1292,594266229667752448791673356313),(1294,508960090515644448),(1295,97311141625888),(1296,4169292949822187552793),(1297,4686036006802416959543),(1299,68723839262773),(1303,4612194960923569856553),(1304,1017903684128571477),(1314,68727664648261),(1315,4132561606655657492524),(1316,4132561614353581309996),(1324,106115691372596),(1325,1017930077441392789),(1326,999917878962200726),(1327,16712081472),(1331,106115557081140),(1332,9371594577066536345673),(1335,9335137995815655211208),(1338,6510256196),(1339,13221240917),(1341,40134926139417),(1344,436889300391763993),(1354,563012082338439193),(1355,122602056810528),(1360,2361467000100808409132),(1361,16980582526),(1364,972894630654926900),(1365,8389402677),(1366,34155475169369098644021280),(1367,1148524020133584948),(1373,1017930623573082164),(1376,132506319167540),(1377,16711868629),(1378,391851654649405462),(1379,391851654179504153),(1381,138550679445557),(1384,8389058613),(1387,824242854582960260),(1388,123709488275657),(1389,117109934825524),(1391,12885696545),(1392,116009483796532),(1393,138551351550127),(1396,959367336950964276),(1397,8389320789),(1401,4058752127208035762198),(1402,8389304402),(1403,572024230469492830),(1409,1040455223679312073),(1410,972895730301067411),(1411,118209782145156),(1417,132506654711860),(1418,968384433085481113),(1420,972869339471618183),(1424,69827377872990),(1428,972865490711134341),(1429,30239321432071),(1432,103912372674645),(1433,1148524020133937318),(1434,1013431976379195542),(1436,1035937873579024425),(1437,4462657519994195737160312458649670),(1438,1035945576267300947),(1440,38388006891177951707627582),(1441,572025879736934494),(1443,4686036001855554265096),(1447,212949263467218826628199448582),(1449,463918595878494230),(1450,4058752127208035786790),(1458,4827785482275393497908434744713224),(1459,69521167687169556727668870),(1460,1139540462862303355),(1466,116558434312327),(1467,4686036006805437251688),(1468,8855337958878606925848),(1470,55313042188794999574552649),(1471,69827377872958),(1472,1135033556780195901),(1473,1080973869852729385),(1476,4058752127207096115207),(1477,4169432588350818648072),(1483,69825498669118),(1484,1837530776884428881),(1486,508942496047636512),(1491,237713202851774116047855476780),(1492,34088551653395),(1494,69825498669088),(1495,572010485097603104),(1497,6174711827),(1503,69822679752751),(1504,4685981958111276490793),(1506,328785314934104086),(1509,8389361723),(1511,7969952820925855989812),(1512,2292184663456304618860934349520912),(1519,107763146588212),(1520,3837386676580274069545),(1524,468430992672219143),(1525,22542136057861),(1530,98417969037364),(1536,69826370822199),(1538,130857387614409),(1542,572024229395554336),(1543,572025876515348512),(1544,247720521641435143),(1548,122604070346814),(1550,8191322758106854899847),(1561,4648863265240792809516),(1567,1139540462862303419),(1570,4503229787092090940668270696914985),(1573,1824027674583752780),(1577,77078245336349749439611014),(1578,563003286044188704),(1583,981902929958609095),(1586,8523395679382079217814),(1588,8892303531561723240583),(1589,314466089750377500406322790441),(1591,3837386668332997222436),(1593,8523395679932774531204),(1595,2109625640422907954463209425141764),(1600,3837386691972967055367),(1601,2089231806845254059076751080964100),(1605,5172564151737207253092909745405990),(1614,4685909879624235933721),(1621,309514329667076999896604573728),(1623,3837138962656105013255),(1624,9187469457737461080260),(1627,8191327264458147291289),(1629,508960089911664672),(1630,7969961822626344386713),(1631,8389361717),(1636,572019281996005438),(1643,11602018593863498179444122817326170702677121769496),(1645,116556353568855),(1647,15839584420),(1648,15839584452),(1661,67625804152854),(1662,120960709206217),(1663,16711868617),(1667,563003285842878496),(1669,6376087637),(1670,137454457340082),(1672,3837386676580475330592),(1685,127007888842916),(1686,129756667912356),(1687,1139548159443837116),(1688,972895731106570390),(1691,572025878461554743),(1693,1013428677710028948),(1694,999917878962176135),(1696,139104396001444),(1699,4686035998007800373303),(1700,4362526773),(1701,1139528917520589001),(1702,7969961826475842797703),(1704,35738289143833),(1706,572025879736934462),(1708,15503753380),(1709,571992890830938160),(1713,571992890495352854),(1715,4686036006805034360880),(1716,999919528296767623),(1718,1040449724912705683),(1721,53330676531260),(1725,986407080079573087),(1728,127005875380399),(1729,563017030140936269),(1731,968384431541919879),(1733,314474553079719074496963362862),(1734,752158319288533062),(1737,563001085946994734),(1741,7969961814377993674887),(1746,16711753752),(1748,563003284903239712),(1754,123705863905296),(1755,38386715538020300621275180),(1758,37783433377475084505653318),(1762,123709689569481),(1763,1080990362527146057),(1765,69827377766453),(1771,8302034750497363517593),(1779,8523413694331284504783),(1780,22542136057873),(1781,7969961814378463568007),(1789,1004372544080191591),(1790,4686036006804967399511),(1791,572025879535558743),(1798,990909030104375444),(1802,436899746289295377),(1807,8523332621290379026567),(1808,14905478154053365456928),(1810,1139534415213011092),(1813,3837386660635610390535),(1815,16174817406),(1818,391853303446970393),(1823,47832447000584),(1826,68727060791341),(1831,4649011904371877331020),(1840,1013430327178879126),(1841,9664471073),(1845,309519165997522238921828179974),(1858,53332622835737),(1863,7896165820435117293640),(1868,1819489987276906528),(1869,3837359664329499680836),(1870,68725987065921),(1877,999917329071923353),(1879,4686022496006420889679),(1880,4686022496006420889647),(1883,1085494518890553545),(1886,8389304373),(1891,572025876515315744),(1895,963883583378350217),(1897,130857387704455),(1898,563003285440143392),(1900,968374537145335961),(1907,37783101318059662709833774),(1912,138553499295951),(1914,8522967772538641825847),(1916,549493036447866899),(1920,7969961814378463568008),(1921,53332018651161),(1922,572008833883758630),(1923,391851654649405465),(1927,38387232159450402621153321),(1931,436884902143983641),(1932,38387232159441056772317225),(1935,68726725238869),(1941,69827377856572),(1943,4686036006804967137335),(1946,4685981954812607651913),(1948,139104394936384),(1949,17531453733450004876681220),(1954,572024229798355023),(1959,69826370871355),(1960,8523368657785120546951),(1963,3837283095438514528281),(1966,508942496182009897),(1968,68726725271643),(1975,508967238012370989),(1977,68725987065881),(1978,12483657775),(1979,222105711386670),(1981,9408924972110023606472),(1985,4612235519711716900941),(1986,1819524072808636460),(1987,4685981958661636407358),(1999,50583239729157),(2000,534850852799513325920885932057),(2003,53332018733109),(2005,47831507476487),(2010,35737685041193),(2012,140203907670182),(2013,69827377619015),(2016,8523368657784918974599),(2020,727940178934492589958258294790),(2021,8523368657784918950023),(2024,118209782268051),(2027,68726724984891),(2029,436896996973273113),(2033,12953026656),(2034,572024230267854903),(2035,140203907670214),(2037,4685981960860659482665),(2039,4685981958109330333737),(2042,51130847756321),(2045,515044718053547153251739172996),(2051,132504910110884),(2055,139104396042404),(2056,139104395755684),(2057,9408911456361728368806),(2059,30240126869509),(2063,15100510272),(2071,16979329088),(2077,562985691710447648),(2083,53332152868889),(2088,4685981960860726730799),(2092,1139528367697231896),(2099,1013416029232005144),(2105,4686035998007666155573),(2106,83568722632727),(2107,572024230469156911),(2110,896316943107244164),(2114,4685936918815998386249),(2123,14905541230836763295776),(2127,16711688288),(2128,55313042229327946379411543),(2129,139101174472756),(2130,53329065615377),(2131,38387195238940656766623769),(2136,270245117787709446),(2137,15033565217),(2145,4685968447310448222249),(2148,563017027993190445),(2152,5704925261),(2159,572025876515315760),(2162,4464607518426269147177),(2167,68725852823612),(2171,1080990367828746281),(2172,314470926228392185669124931588),(2174,131956831363177),(2178,8322211925),(2181,572010483352567863),(2183,712789),(2189,1139537157682937943),(2193,124807321936022),(2194,16175079550),(2195,126451958226985),(2197,1040455768535539844),(2198,9408970011955728621740),(2203,69825095983126),(2208,3800421130838347161625),(2209,3800421132487614603289),(2213,1035911484024823841),(2215,53331481927712),(2216,571992889958408224),(2218,117661972824128),(2219,4685981958111276752969),(2226,3542202751401538994252),(2229,468430990793498671),(2235,123709756711113),(2238,15503646772),(2243,4612194978517299568672),(2244,14942425702990713929806),(2245,68725986951233),(2252,4612194969170645196841),(2253,2576175538829759720132764454305838),(2257,117106310848599),(2259,21103786568223535939442643953273323524),(2261,53331213230105),(2263,2576175541549842782730036271595564),(2270,14362312789),(2272,16711688304),(2275,4685941425712012869679),(2280,65289669010055928600780935),(2282,69827377856565),(2283,1736791),(2286,139652339761278),(2287,1753300),(2288,14228103221),(2291,15101075568),(2301,4362559541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc10e857f07c9 0x21e46a488668187 0x3002065c7010dea 0x6440f985d90c22) (w 0xcac03289f30986 0x22ec37c887500cb 0x16c4065835710ca 0x205a065c0290042)) (q (w 0x36e000826f0ede 0x3a66f588131e01 0x3b6465e827b0599 0x6c40888fd102d6) (w 0x427a80290042 0x3c40b680e881e3 0x9da074c00109ea 0x36c41240f18cd2))) (q (q (w 0x21d4053885881b7 0x18c06580db23ce 0x84411882b103e 0x205a031c029103e) (w 0xa4010806501d2 0x46c40e40658b62 0x207c0328818814f 0x29c2d780630c82)) (q (w 0x208c000881f0186 0x18e410881f058a 0x196000896f0595 0x29e00083471055) (w 0x20a2032c47700c9 0x4c03288170ede 0x78a032c02900c6 0x8042208ecf1b02)))) (q (q (q (w 0x16c40d886d1109e 0x32e0f688208187 0x3ec412406580ca 0x18c05d802900ca) (w 0x14406140658002 0x194892881700a3 0x18c26280bb1042 0x20a451380c38002)) (q (w 0x36e03180290026 0x3a6374870110f5 0x21e207ac1390001 0x144061817515a2) (w 0x2ec03280db01d2 0x441084c50026 0x443c40e802900c6 0x14ba032c82300c6))) (q (q (w 0x3f04007897b01ae 0x207c27784951bce 0x30e00084770b62 0x131440b80a700a1) (w 0x102c40b40518186 0x30c2e0806500a2 0xa24028c0010176 0xd24053c0290026)) (q (w 0x13bc52e40c38052 0x17041ff806481b7 0x2028c0c300a2 0x14440c40e98176) (w 0x17044b9806480a3 0x207a061c0c30d12 0x1bdc02840a7814e 0x1b2061c0c31052))))) (q (q (q (q (w 0x1b640d84bd0a66 0x1254285897b0086 0x19406180a709de 0x2ec00080510b82) (w 0x17c401240518002 0x1445688516814f 0x17040328001014e 0x21ea061c02900a2)) (q (w 0x2c44c87e1088e 0x41cc42e40f98052 0x144061836f10b2 0x3e42e080650ae2) (w 0x207c2e0806500a2 0x3b3a07cc0510a2e 0x213c36885df0c52 0x232080c1b1095e))) (q (q (w 0x40404a808d8bbe 0x229443480050362 0xa4028800b1132 0x40600080f90186) (w 0x216c3da8f350531 0x15c4061836f10ba 0x20a42e080650202 0x4242ef410d80a2)) (q (w 0x6c407d88930596 0x30c028802910ba 0x3ee080800101f2 0x33607d80cd0219) (w 0x14400581b10119 0x23600080950052 0x334046885510b9 0x30c02885c100ca)))) (q (q (q (w 0x144053881f01f2 0x401485c100ca 0xa4009828880a3 0x42407a4065903e) (w 0x208a046c0010faa 0xb6414e40a780a2 0x1fc41ae8d111866 0xe6c40b808d02a2)) (q (w 0x206c000850105fa 0x59c3748332811b 0x29c0d98821011a 0x19401480511032) (w 0x2ec01480131052 0x19440b408d8002 0x30e717808c80cb 0x19b43088d8d2025))) (q (q (w 0x23745a98af30ad2 0xd0c079881b0736 0xe4401840cd814e 0x3c06682912246) (w 0x1c841a1897b129a 0x6da018c001028a 0x3b411a84590bf2 0x22f41cd842108ba)) (q (w 0x30c01888b71116 0x38441084a300a2 0xc6000808d00ca 0x1c844a68049001d) (w 0x59c1998273028a 0x14401480650062 0x4c4148001011a 0x207c00080bb0052)))))) (q (q (q (q (q (w 0x29c062881a8063 0x20a400080bb0062 0xba018c0290026 0xc440f402f82b6) (w 0x179c5be4031a3ae 0xc6018881e80cb 0x1c5a046c0bb1115 0x12ac3ad8c811096)) (q (w 0xec1798bb30cda 0x207446b854513ee 0x208c13f91c701d2 0x1bdc036403b80a2) (w 0x142c4bd88290086 0xec01284ef092a 0xa4000812b0062 0x20a437b90fc8077))) (q (q (w 0x4ac01d802900a2 0xa4018811f1b96 0x10e27a88208077 0x4ac01d8ad11fc5) (w 0x35ec62f403b902e 0x5bc295870f017a 0xa401082bd103a 0x3c040a8814f0222)) (q (w 0xec00084f9012a 0x224a036c5910062 0x444028889106ee 0xc401d814f09f2) (w 0x121c4fb40a78002 0x29c3878569196e 0x254780815100da 0x4018803b09f2)))) (q (q (q (w 0x1b44d2890c80db 0x13e404a8f0102a2 0xc4000803b0222 0x4cc0d7883e80db) (w 0x9427780f516ce 0xec088802900a2 0x2532053c0310002 0xec08880510776)) (q (w 0xfea061c0310002 0xec0888f0102a2 0x2082066c0310002 0x332070c06d014e) (w 0x384061890d05f6 0xc4000803b0222 0x29c021806d014e 0x10e018800100da))) (q (q (w 0x8ac3fb84f502d5 0xc8c1ae8d7302b2 0x4fc17d83f10592 0xa401084c50086) (w 0xc4000803b0222 0x1241b38ffa8087 0x5bc13a847d017a 0x20fc78082bd0096)) (q (w 0xc40008111012a 0x29c87e80498076 0x1b602180510052 0x178444080491151) (w 0xa403680630bce 0x1260218031098a 0x4447308095013d 0x1cc018803b0002))))) (q (q (q (q (w 0xec15980290092 0x12602180310002 0x13e412d80a7133d 0x401484f509de) (w 0x10c01884c500a2 0xda416440438092 0x3c0413981e51272 0x12608880950276)) (q (w 0x12441280dd1039 0x261c09d8e631386 0x40888095029e 0x1b602180310076) (w 0x94039c50b16cd 0x4014806d80da 0x10c01d803100a2 0x1264668048813f))) (q (q (w 0x12421b83691e01 0xc400080511152 0xb82053c0430076 0x29c6cd894d0fca) (w 0x18c1bb88a90092 0x44402884c5013e 0x10c01880010076 0x3c0404a80c28093)) (q (w 0xec018800102da 0x1b445740638086 0x14400080630092 0xec01480310042) (w 0x13e40b040498086 0x12427a802909de 0x27b2024c0010062 0x25441f81a90006)))) (q (q (q (w 0xc4000803b0222 0x13bc03940038086 0x96c012899e80db 0x4014800300da) (w 0xec01884c500a2 0x18a001c0490086 0x4018800309ea 0x454417d90b08007)) (q (w 0x13e402e40258006 0x574012403189de 0x4088841d0066 0x25ec3ba402581d2) (w 0x840128f510067 0x12546988eab0052 0x206409580010222 0x947d3881c804b))) (q (q (w 0xb0a012c8211032 0xb1201dc0030486 0xc40004025804a 0x964108029004a) (w 0x20740888e6107f9 0x13d456588291d7a 0xa018c001004a 0x37ec41240438f4e)) (q (w 0x401c1e583eb1046 0x23cc1e183831ab2 0x3abc41240498002 0x14f44af86f5126e) (w 0x206c4b2864906ea 0x6743de881d0092 0xa8438d866b02e2 0x1f7c8fd8fb511ee))))))) (q (q (q (q (q (q (w 0x44417d803b0086 0xc01886a312e2 0x13141a48001004a 0x20ca012c8190052) (w 0x4045800f1ada 0x11411c40318006 0x4014804700fe 0xef419c403b8006)) (q (w 0x13e459c819510b6 0xc2f984c50002 0x10ec29540438052 0xecc272804787de) (w 0x408780290042 0x255459c40498076 0x8400180491706 0x126000810f0052))) (q (q (w 0x12547e5846d1671 0xc01485e9023a 0x4ec4e18001021e 0x4087803b0086) (w 0x17a43fd88228087 0x206c01280030052 0xa400180250be6 0x404580b680a3)) (q (w 0x18e00180290bd2 0xc01485f31036 0x1ce045825480db 0x208c02882551035) (w 0x10c2f485f300da 0x401280030052 0x1461e282548087 0x1b600191270051)))) (q (q (q (w 0x216c11381c913e5 0x402184f9032a 0xc01285f3098a 0x11c63240438052) (w 0x124031806d0762 0x11e01480210002 0x22c201dc03b1a99 0xf0c01d8051031e)) (q (w 0xa42f485ef0042 0x11c00081110006 0xa416880010222 0xee02180250006) (w 0x401d84f91035 0xa400180250be6 0x31dc4fb40259032 0x4740cd881d202e))) (q (q (w 0x2ec40b80030002 0xa01dc4c50002 0x208a021c61300b2 0x301201dc8210076) (w 0x43c639852b088a 0x261d884f90012 0x1cc6b687fb001d 0x11e27c80098012)) (q (w 0xec00080290042 0x12601287010077 0x209427c80431045 0xd2440b80010092) (w 0xf42024c029098a 0x37140008d6d09f2 0x8427c87371606 0xec02480010052))))) (q (q (q (q (w 0x694018823c8077 0xacc27c8495009a 0xc60008111004a 0x208a024c2d31041) (w 0x13e4024814906ee 0xec0008111004a 0x40b68b148093 0x5241e74051804a)) (q (w 0x6fc3fb8aab05b6 0x842628049115e 0x9427c89870052 0x14401880010222) (w 0xec02880ad0076 0xc601480210002 0x240148003224e 0xa400084f90042))) (q (q (w 0xc42f788250e02 0x2601280290006 0xa2018c6f70049 0x20a201dc00900ba) (w 0x1c0441040318062 0xd2401880251b96 0x2092018c029098a 0xc601888230086)) (q (w 0x13bc27a803b1041 0x13141a480010062 0x36a018c8170052 0x3f044bd8d310eea) (w 0x34a021c4ef092a 0x10a024c00109de 0x401880290042 0xc424a8fc10092)))) (q (q (q (w 0x10e2c8800109de 0x2084024ce6107c9 0x10c00084ef01b6 0xc424a8fc101a6) (w 0xec018c00109de 0xc48f080251fc6 0x13469880328063 0x44427784951d56)) (q (w 0x84000859100ba 0xc400480250052 0x28405f40339042 0xedc136804b0802) (w 0x2c1441980b51fa2 0x37ac04d800f08e2 0x13d47308b29027a 0x24001803302da))) (q (q (w 0x40188111004a 0x17cc004881a804b 0x260148003004a 0xa4012d1a3103d) (w 0x2440f40318012 0xce0a180008013 0xee40b8ad10061 0xa401d8cdb0011)) (q (w 0x10e0b481b88077 0x12e4108aab0061 0x262c2de8553006d 0xc9c20940378612) (w 0x47544c585bd1ace 0xc1298a2f0612 0xc401b882a809b 0x12a01bc04b0dd2)))))) (q (q (q (q (q (w 0xde412803703da 0x1c5a028ccbf0061 0x113c11087930a52 0x23dc0478c330506) (w 0x154c7fa817723f6 0x2e7402680510a7e 0xec1598a2f04a6 0xc2401b80150066)) (q (w 0x5601480030062 0x5b402180770fa9 0x10e280887b0fee 0x1e540f58ef90a61) (w 0x17e429f8793044a 0x47544c58069018a 0x1401d82b30d12 0xc418480370066))) (q (q (w 0x5401480090006 0x10c37688188063 0xcc00184610062 0xec01b8001002a) (w 0x24002881d0096 0x17cc0a140158052 0xc01480010063 0x475c0044001802a)) (q (w 0x66c3db40018002 0x3ddc63540038656 0x1d6448c83a68013 0x42ee849509de) (w 0x3f041db89a8802b 0xce08889e08053 0xde00080a91051 0x1ccc12481370e25)))) (q (q (q (w 0xa14064810519ae 0x187c4ca82c1073e 0x430c30e819b1e32 0x9201dc32b0be6) (w 0x27344134037806e 0x428a4037806e 0x25d4025c1f50087 0x2c4c18b88eb0b92)) (q (w 0x1eea026c0010b62 0x26445df81231752 0x146195815506ba 0xb5401f91a721f1) (w 0x3c1c5d482c10c32 0xcac34b8d5b226e 0xfe12981bd01fa 0x1664a0821b001d))) (q (q (w 0x24a40ee81e5008a 0x44aa022c83704e6 0x106c4e2842d127e 0x16c466f84770b92) (w 0x8ba02ec001106e 0x2041f64063927a 0xe1c04b84eb0766 0xc941b040698002)) (q (w 0xcac1b6805b2216 0x201c3b388090f9a 0x8440886f5009a 0x4c40280691002) (w 0x1a5c079878280db 0x2ab2039c6130656 0x16345cb836d229e 0x1ffc195880b100e))))) (q (q (q (q (w 0x4c40280211022 0x25041a28d3c80ef 0x1fe712855f09d2 0x4c402849500ee) (w 0xbc5e840778002 0x105c6008f6f0ebe 0x2022017c45d0c26 0x244c4a0802f0302)) (q (w 0x419c85188070562 0x202c23f8077069e 0x84408883700da 0x4c40280691002) (w 0xbe00080371052 0x1b608a89411081 0xdc402802f0ffa 0xbe00088290026))) (q (q (w 0x343203bc4b9055d 0x20614783e10d66 0x1aea045c0691035 0xd7203bc00100ee) (w 0x1bd440c832b06da 0x19f403b90a305d6 0x180c4828d410cea 0x4c1a48001106e)) (q (w 0x206000808080ef 0x337c04081811575 0x125441b8dc70b62 0x1441a440818002) (w 0xbc04588290026 0x20a4104902e811f 0x26e047802f0116 0x15a40798c1d03b5)))) (q (q (q (w 0x28740918271010a 0x3ac0ab87f7001e 0x428c1f082b100d6 0x26c09f83570172) (w 0x22c03b8081011e 0x20dc4148013006e 0x40108495005e 0x1ae000806c805f)) (q (w 0x91c02d8f77212d 0x11744ad85a10ea2 0x240a036c00110ca 0x218203bc4570a32) (w 0xd4c24a806d00fe 0x205a036c0010026 0x20a4103802f00d6 0xa2c41b88c6805f))) (q (q (w 0x1fe203fc0010e0e 0x42943ef4081806e 0xe1c04b84eb00f6 0x21640d80011a96) (w 0x1ec3f690b31bd1 0x352c1c3809709d6 0x34203dc00115b2 0x157c27480e3068a)) (q (w 0x21403d88811c4a 0x401788290102 0x216075892480f7 0xbc03d91ab0101) (w 0x1f60ab807c8117 0x45a047c0511e71 0x218479c809b8002 0x22c37a88af011e)))))))) (q (q (q (q (q (q (q (w 0x84017807b0102 0x144817408f9052 0x22c03d80811052 0x17cc08b806c813f) (w 0x674438406d8002 0x27ba036c06d10b2 0x1be40008861010a 0x22c01b809f00da)) (q (w 0x20a4017807b0102 0x10cc115406d811e 0x1ec040808b00da 0x9401788290026) (w 0x9614a87e88027 0x209a017c0eb09a5 0x209a036c0131586 0x63449240138026))) (q (q (w 0x78203dc00112d2 0x2b1c1eb819100ae 0x232c11988c6810b 0xa2c38388411072) (w 0x21aa045c001106e 0x220442d89ad0de6 0x455c1cd8a18811f 0x2874458409f8ae2)) (q (w 0x27e2b88157013e 0x22a4453844910c1 0x268c045808f013e 0x20401380370dde) (w 0x4c378806d103e 0x112c74240379052 0x216c2818387179e 0x4284442408b8002)))) (q (q (q (w 0x9c04589a321ee 0x220a045d0a70ae2 0x22e013808b1346 0x1bc404589a31101) (w 0x22c22688208117 0x207c04080370dde 0x20a400986f100da 0x178c22e8084806f)) (q (w 0x20a401b8aa280db 0x14946b440138026 0x177411d8401001e 0x542778945006f) (w 0x251407380368103 0x20dc3fc801509de 0x20dc04040158002 0xde00080e70002))) (q (q (w 0xc7a00ac015103d 0x110a040c0011582 0xa340408d4701ee 0x254415882ad05d6) (w 0x4c35187590176 0x1ffa042c001106e 0x5400980851a8e 0x76c027813a802b)) (q (w 0xe44105800f003a 0x8ec426828d063e 0x14041588ae1055a 0x20dc00986a30eb2) (w 0x20843fc80858002 0x426f4015802a 0x45dc27e82b68117 0x52047c001070e))))) (q (q (q (q (w 0x31145c040158116 0x1a8c467898b0ad2 0xa44ba40a18656 0x12547e0800f01ae) (w 0x42ee82e509de 0xa405088268053 0x4c27789450a66 0x206400a881f0002)) (q (w 0x2860a380128053 0x74413e8171055d 0x6845058193132a 0x248486482eb05e2) (w 0xcac3448b7f1e1e 0x108c32080310002 0x1d6469d88ff0802 0x1c1400080130a02))) (q (q (w 0x28441086bd0d46 0xa440c88270026 0x26aa00ac7f9002a 0x22c00a4029814a) (w 0x337c03a85ba802b 0x441b80130d46 0x11600080448063 0x269c14680811049)) (q (w 0x20dc4a882b10d46 0x400980070eb2 0xf5c03089ba80eb 0x3b446480710226) (w 0x1084411845d0736 0x128c0b3814300ea 0x2084175881f0176 0x2040188037010a)))) (q (q (q (w 0x1a8c00389a7051a 0x20dc4a882b10026 0x18641380010eb2 0x1c635683291369) (w 0x1f3c3b680990225 0x2f8419486230f8e 0xe6c5aa856f0ad6 0x1d62f9819b0b4e)) (q (w 0x1aa4353809903cd 0x44b410c86650bee 0x10e462981bb0d0e 0x24441af86270846) (w 0x2c4c7bd8fe71f72 0x1d4411882b0002 0xd2426280bb0566 0x44a03ac6410026))) (q (q (w 0x188c3e3876d10ae 0x15bc2b58be122d6 0x66c2d3839b16aa 0x16d4157408b8be6) (w 0x1aa435382eb0982 0x1a1c89686650bee 0x10e462982691412 0xd7c3138395087e)) (q (w 0x2c4c7bd8fe71222 0x1d443d808b10e6 0x1c3ac82b30c82 0x4c1a484c50176) (w 0x1dc407f40758002 0x2e2c3c9878f00ce 0x14cc59d408b9d36 0x26ec2b784d7072e)))))) (q (q (q (q (q (w 0xf242fc808b124e 0x94c22e84212332 0x1d43ac84a3104a 0x1841a481430be6) (w 0x1d60008013002a 0x1d4045c001093d 0x286374887a80eb 0xc0c7ae80710d55)) (q (w 0x1f7c23885ab0a66 0x161441284611b6a 0x34ec20084231056 0x17cc47f87590a02) (w 0x20840a191250026 0x400a806100ea 0x209c00080071032 0x40ec03c40158ff2))) (q (q (w 0x3c5c0b190c902ca 0x2212030c6890656 0x1c61a5889f00d2 0x22045bb83e92335) (w 0x17dc5bb40758d12 0xcbc19880751a5a 0x4c6aa86131686 0x21aa03ac001106e)) (q (w 0x2204441805f00ba 0x3a3c00986a300d2 0x1c4320883700ea 0x1a428e40758002) (w 0x20dc03a85e11d1e 0xd2400080710c82 0x4c030881880d3 0x38c1564061802a)))) (q (q (q (w 0x6ac02c4071851e 0x9cc49481dd0382 0x441b82b300c2 0x1a247a2882500b3) (w 0x18641085c10026 0x13402c914b1819 0x4c3448015023a 0x17443a405980c2)) (q (w 0x1a8c02c88b100be 0x16603080150026 0x164453804d1151 0x77c66f404d80c2) (w 0x184026889b113a 0xd240008013106e 0x208454a8012809b 0x13600a804d00d2))) (q (q (w 0x9cc0f280571c7d 0x13202cc001106e 0x1364108015208e 0xd2202ec36b113d) (w 0x4c1818d510656 0xba02fc0151032 0x479c02f402f8002 0x23c442405f809a)) (q (w 0xe743d940618696 0x2b1486482c1050a 0xe041958fe51ac6 0x18489280fd0d12) (w 0x52c47140698026 0x337c2fb89f11e56 0x20dc009838110e6 0x16403480a10002))))) (q (q (q (q (w 0x5402f882500c2 0x23c40d4059809a 0x17dc66f8b8080bf 0x18643d785791ec2) (w 0x3f946aa90770132 0x1a241958a231a6e 0x400988370d46 0x1a60518e2080c3)) (q (w 0x1862c880610691 0xaa412f826717e9 0x2e9c87782eb06e2 0x5440a982591ace) (w 0x1d7c3ab83130eca 0xcbc1918b770bf6 0x17b43448f830662 0x2e2440c80758002))) (q (q (w 0x20dc6aa86131686 0x17c2f685910026 0x364a030c00100c2 0x27c47958eb11d5e) (w 0x1844118cdf0bee 0x17c2f680130d12 0x1861a48001106e 0x206c181815500d1)) (q (w 0x11ca034c013011e 0xe0403cc82313b6 0x4c030805f0bda 0x7c410688d480bf) (w 0x106c1f0860f1576 0x16c466f80310b92 0x190441b80130d46 0x185472740a18002)))) (q (q (q (w 0x155467d8dbd091e 0xe6c46e80c716a6 0x21ca051c5ed01fa 0x28405188b70dda) (w 0x184034805f0036 0x1342c88059011e 0x6e41380150026 0x2d3a026c00100e1)) (q (w 0x3c648a88c0f1f76 0x29ec59c81951106 0x34da02ccc1111ce 0x1a248a88c0f04ca) (w 0x17c53d819480bf 0x10402c85c111ce 0x3b1c1ab40598026 0x13540aa801300b2))) (q (q (w 0x16600a801b0026 0x209401fc03f010d 0x238c0b180130696 0x22bc313823e80bf) (w 0x2440d191250002 0x209402f88e302c6 0x1644718163007e 0xfe00d80150026)) (q (w 0x32a02cca7b043d 0x166412805902ae 0x8145e58db7235d 0xe42a58bad13e2) (w 0x1640098689181a 0x17e08388208073 0x1e1c20340398072 0x3eec3378757057e))))))) (q (q (q (q (q (q (w 0x2ddc2e885cd0bf6 0x3554309832f0662 0x1862f7889d0336 0xe601c815700bd) (w 0x17e009805900c2 0x13ac29983b31f41 0x128c01a8cfd012e 0xd2201ac001070e)) (q (w 0xe440f405f80be 0xe600a801b007e 0x2aec24c80e31c19 0x8420f87eb1c3e) (w 0x26f42db898d0206 0xe1c69581711056 0x17c2d88039032a 0x1642f786410d46))) (q (q (w 0x6c0098015007e 0x12459a40398002 0x3cc410804989d2 0x1bc24a807d024a) (w 0xfc01c881f00b2 0x3d5a01cc0150036 0x8145248409148a 0x1662f9868913e2)) (q (w 0x1e202fce35043d 0x4c330805f0bde 0x17e42a989f080bf 0xe402f801a80c3) (w 0x55c093401b802a 0x411c410405f80de 0x206200ac0150072 0x6c00a80398e06)))) (q (q (q (w 0x3d5a00ac827007e 0xdc3fe401b8c9a 0x6bc03f403780d6 0x61c01fc8411282) (w 0x44c00b40698002 0x10841cd83d71192 0x1d54431845d01da 0xbac040803110ca)) (q (w 0xac44a88821051a 0x1c0428ae9134e 0x4c35184a30eb2 0x1fe400083c7106e) (w 0x5e01b881f00d2 0x1fe400087590065 0x5440f8021102e 0xc600a88168043))) (q (q (w 0x2347c291891955 0x239c0ff84d906ba 0x62404187d905d6 0x25bc31088831672) (w 0x2ec574860713a6 0xa2c8be84a3000e 0x5c3fc80010026 0x14dc42880288067)) (q (w 0x262c6c188730a66 0x37fc291857100ca 0x1c3ac85f30d12 0xa6000862105d6) (w 0x20ac3ec834d15ad 0x2ba44e981890052 0xa2c8be8013000e 0x208401987f90002))))) (q (q (q (q (w 0x8400a8031002e 0x1a8c280872c8043 0x45f401087f90002 0x5400b80130062) (w 0x15b402c40178002 0x17cc0378b4713d2 0xa60ab81b48043 0x17ec29f8bcb1541)) (q (w 0x184c57b8b771206 0xce03086891aaa 0x3f24510833f0035 0xbdc7eb8fab034e) (w 0x1d746c587530efa 0xd6403083af0f1e 0xfa00dc06f0d12 0x249443540378002))) (q (q (w 0x207c0008ad9005e 0x128c02e801309aa 0x2214067889e807f 0x16600984d50002) (w 0x8840e881711069 0x19143268b7f1542 0x2f2c4c589f105d6 0x4009854b1c8a)) (q (w 0x24fc1758c8a80bb 0x2abc59981190322 0x29644f288a50fb2 0x1741bd813f006a) (w 0xdc145917d023a 0x15a41ef81570a96 0x206c00080131ee6 0xd2c01b8059104a)))) (q (q (q (w 0x16600080ce806b 0x16444d84fd007d 0x2204274803e80b3 0xd2c01a805910fe) (w 0x8bc09f4035806e 0x55c5e2802101e6 0x2c1a010c0010a96 0xbe2748049005e)) (q (w 0xa2c017806310e1 0x8440f802f8002 0x8201fc0130c82 0xfd40194021952a) (w 0x21bc37688a5168e 0xbc44e889f1136 0x1bc04d803f0042 0xdc8be8013006a))) (q (q (w 0x400a80170062 0xdc26a821e8043 0x119c435402f8026 0xce00086410082) (w 0x20940098029006d 0x84410802f0066 0x3a014c0170062 0xa2c52c8adb23a2)) (q (w 0x206400083871552 0xbc27e91771b8a 0x206c01480170062 0xc401b91ab0053) (w 0xce410802f802e 0x14fc5e58e450681 0xbc01e81cb0036 0x8401484a30136)))))) (q (q (q (q (q (w 0x5c0188015006e 0x26c01980390026 0x5c01880370052 0x2ce402088b0802b) (w 0xdc00a85ef0bd2 0x209c000803122fa 0x5200bc465002b 0x1a1400a401b9586)) (q (w 0x6e00d881e8043 0xc34533825f11a9 0xbe37f88188053 0x20dc25b82eb2215) (w 0x400a84ff1042 0x1b8c3cc880a8063 0x200441080311022 0x268c4e680130ffa))) (q (q (w 0xc600a802109fe 0xce00a89cd06d9 0x70413a8a692315 0x1b8c24d88af15c6) (w 0x12dc01380130d46 0x20dc1a7802109fe 0x6a01ac001002a 0x13fc019803111c6)) (q (w 0x3a72019c0150042 0xd40be40398ae2 0xcc42d88610072 0x268c01084ff0062) (w 0xc600a801b0026 0x41c3846b179d 0x41d41cd88da8067 0x141c47e88090bd6)))) (q (q (q (w 0x6c34184a30042 0xd60188015004e 0xd402091431035 0x9c411801b0062) (w 0x2641b1403d802a 0x2645cc403f83ce 0x3b9c01f86ad0b46 0xe54250403f8652)) (q (w 0x32c48a0800f1de2 0x2aa44c6867b11ea 0x1a8c1c38bcf0066 0x206c00080150026) (w 0x6c01a9143007a 0x341c01f40338062 0x58c1d0865312fa 0x2214440914104a6))) (q (q (w 0x450c01984ff0a06 0xd401880150026 0x9c411803d0036 0x3e12018c817002a) (w 0xfe404c835d11f2 0x341c6d4861f0f1e 0x1a240b18dff1e8a 0xd601880168067)) (q (w 0x1b8c439815f10f5 0x3f40188027008a 0xf600a801b006a 0x10401e8091052d) (w 0xc400a80270c82 0x222a01ec01b006a 0xc443586e702be 0x268c00d803501fa))))) (q (q (q (q (w 0x105443a403f802a 0xfc1cd809f00da 0x6c01a8031004e 0x400a8837007a) (w 0x13ec04f8882807f 0x5401389a3007e 0xf400d80350062 0xfe4d18014807b)) (q (w 0x1168a180419036 0x30401e801b006a 0x35400a4035802a 0x3c0148870807b) (w 0x13425b892909fe 0x400a88370042 0x6c02280168043 0x208c01880350042))) (q (q (w 0x5e40b8015004e 0x20aa00dc4cb0029 0x6c40f834b0066 0x5c3718ac3006e) (w 0x9c4118013002a 0x5437e8819002a 0x128c45086848043 0x9443f4029802a)) (q (w 0xc6000828b0a1e 0x96000828b0049 0x2b6c01f8a810061 0xa401b80150516) (w 0x17a019c001002e 0x94437822f01e6 0xdc01f80310052 0x5400b828b15b6)))) (q (q (q (w 0x227a012c0010066 0xc401284ed152a 0xa2c56d80130052 0x5c010803f006e) (w 0x2092012c001002a 0x8400980410f32 0x6440b881d28053 0x296441c82c7107a)) (q (w 0x10400d806f1032 0x43dc01284c50052 0x27340138021007e 0x5c01b80150516) (w 0x8601e801b8002 0x8441284d50ff1 0xdc0098015139a 0x6c84f8819002e))) (q (q (w 0x9e44f84013802a 0x37c53a8802802b 0xb413088d5001e 0x25441b988cb0622) (w 0x180c6a089051226 0x5e00088370026 0x20ec634816f1631 0x17c404a805303c2)) (q (w 0x6e27c8001106e 0x296c33d8a9709cd 0x9ac0ae828d055a 0x7408781e500a6) (w 0x6c41b88450a96 0x40098591069e 0x3c044883a8043 0xa60988898804b))))))))) (q (q (q (q (q (q (q (q (w 0x6c42280210049 0xd3c41b80130476 0x52010c0010b22 0x8440188110642) (w 0x5c41488370026 0x1fca010c001103e 0x740f282751c2a 0x6c4438845004a)) (q (w 0x225440685430476 0x5c41480210016 0x20dc1a785910026 0x97200bc001103e) (w 0x1c2a00dc88502ba 0x862c8834f002e 0x84009801f104d 0x541a44017802e))) (q (q (w 0x862f48c6e803f 0x226443e803b1121 0xc60c28828805b 0x1e32019c0031045) (w 0x2fa41d281050e76 0xb0430e85c5050e 0x430c01d8f19132a 0x3a6201ac32b0336)) (q (w 0x7d201bc15d00b6 0x4544004403d987e 0x57402d914f175a 0xfe00588268013) (w 0x7c0b880211045 0x19044148543039e 0x2c2c88047103a 0x43c271401f8026)))) (q (q (q (w 0x19ec1c5800f086a 0x13e411d8d412022 0x10d41f740418002 0x1fdc09d847d01be) (w 0x74c4b6825100ae 0x17a40cd80030042 0x634411800109f2 0x11c00f804102e2)) (q (w 0x42c880130016 0xd41a4401f902e 0x19043018cdf1672 0xdec01b88828083) (w 0x1063018cdf0082 0x65409a80670d25 0x74c4238035037e 0x2c016819b0042))) (q (q (w 0xf2010c8231672 0x29bc47d862b1196 0x1040b881890042 0x4c32080310c06) (w 0x2200fc001003e 0x7c40b400981ca 0x1fe440f8017104e 0x13e439b8032803f)) (q (w 0x1fe41a480130016 0x8640f801f002e 0x6a016c0131039 0xcac5cb802d006e) (w 0xd2400f80170042 0x5200bc827102e 0x1644009886d063a 0x5e00b808a8037))))) (q (q (q (q (w 0x1fe200fc1ab03c1 0x1c43b4017802e 0x7344654021901a 0x35040128913003a) (w 0x441b823b201e 0x1f4401c80288067 0x2c41b80331052 0xa600080170026)) (q (w 0x3c3c01acef52235 0x17a401a40378656 0x351c414832b006e 0xba43da88ee806b) (w 0x1314009803510ba 0xd40c18030806b 0x5c00984c50052 0x2c1a785910e16))) (q (q (w 0x351c00640298026 0x2c01487fd1022 0x3641380170026 0x13143ee88370035) (w 0x21b4882800b10f6 0x6e0008013000e 0x12944f8838f10e5 0x21ec331801b0bd2)) (q (w 0xc3c88284890016 0x1c3ee859110da 0x1fe40008013098a 0x34010800d002e) (w 0x12c200400d8002 0x6e00980b0802f 0x205c0068f030059 0x864898982801b)))) (q (q (q (w 0x58c4c583010e99 0x8600080208053 0xb7a018c6dd117d 0xd6006802d19fe) (w 0x20ac15a8527025d 0x207c01a802d0dc6 0x21a201bc00d1202 0xdc431885b210a)) (q (w 0x240440f86e3005a 0x1fe40068035004e 0x122c0064035904a 0xe688788a4806f) (w 0xa641585430051 0x1a244c582eb0041 0x150c41b86e31056 0xa2010c001005a))) (q (q (w 0x8601680210dc6 0xdc0108a5f0019 0x209440b800d006a 0xa612b86848043) (w 0xd6000801305c5 0xd435b8a770b7d 0x25f40008829106e 0x20a4010832b0052)) (q (w 0x20a4551800d005a 0x84c18f4029801a 0x2f7c14685b907c6 0x20dc15682b112a2) (w 0x369400640378002 0xf48c3881a807b 0xa601680210052 0x2b7a01eccff103d)))))) (q (q (q (q (q (w 0x20dc01a4041869e 0x10401440458002 0xa4232800c8053 0x3f6c40f4029902e) (w 0x106006802919fe 0x222a023c2eb1939 0x1260b18641041e 0x1b6c5718a1f0381)) (q (w 0x11417580470092 0xd3c0068027106e 0xa4020802102c6 0x25f2023c0010026) (w 0x206c12981630422 0x34013804721ee 0xa402080210c82 0x118c1ef4041902e))) (q (q (w 0x37f443780930fd6 0x467f91bd106e 0x48402b883a808f 0x55c01b80fd16ea) (w 0xe4373868510de 0x20dc08e80270026 0xb467f91bd0d46 0x400680290082)) (q (w 0x11c59e8af4806f 0x4c67f91bd006e 0x84020802d004e 0x21aa01bc00d0052) (w 0x222201cc1571976 0x1bcc3e8898b0636 0x114175802d0072 0x280c43540398026)))) (q (q (q (w 0x222a022c54302ae 0x150c02286e70636 0xb43418039121e 0x340108041006e) (w 0x429c01e40378052 0xe467f89c08073 0xe626d802d004e 0x206c508839908e9)) (q (w 0xf601680390a8a 0xf4441914b1975 0xe4016811d004e 0xa4010800d006e) (w 0x201a006c8170082 0x8600680330dea 0xaba014c0010559 0x414540338002))) (q (q (w 0xe6000828c806f 0x63201ec00102f5 0x446540418002 0x11e0008912808b) (w 0x13da024c00112fd 0x44e9404b8002 0x15e00088d0809b 0x45f202cc0010429)) (q (w 0x41ed405b8002 0x17e000846680bb 0x1722030c0011625 0x441b40638002) (w 0x1e000800680cb 0x20a015c0010055 0x405740678002 0x1ae000823a80d3))))) (q (q (q (q (w 0x1c1a036c00111f5 0x449240718002 0x1f6000834c80f3 0x12b203fc0010229) (w 0x43e240818002 0x216000860c8107 0x3ba043c0010629 0x442240898002)) (q (w 0x6000837c811b 0x19403589230049 0x11400e801e811f 0x1940358035004a) (w 0x356c0a58360803f 0x23c00f40918656 0x207c01088a91016 0x441441485c1001a))) (q (q (w 0xc4554021805a 0x24e37784f90dea 0x256455803b1101 0x25427a8003104d) (w 0x441440f86ef0126 0x84414800d005a 0x2002049c0071032 0x203400184f10076)) (q (w 0x416483386fb0ffe 0x340098093100e 0x8401691051052 0xc37888b88077) (w 0x227c37c84f510ea 0x8401d88a91016 0xb48828829001a 0x1b741a488c08043)))) (q (q (q (w 0xb441491050dde 0x1b9445c403b8042 0xec4548357117a 0xb400691050042) (w 0x296c33d85a48043 0x4c27a808f1632 0x740f0804f00a6 0x2584032806b004a)) (q (w 0x9ac01c80291042 0x1ac012801d03ca 0x1fe403285c1001a 0x34410401d805a) (w 0x13d4001811e804b 0xe37d88270116 0x18744ca90c90385 0x1a2419590c30c3e))) (q (q (w 0x2c88791dd22aa 0x4c00385b30336 0x8400e80250006 0xa144bc4003805a) (w 0xcb47dd90c90ce2 0x66c78c832b132a 0x1fe200ec5e90d12 0x2da2001c8250006)) (q (w 0x184431586c7008a 0x4c301806d14de 0xa60218f748043 0x22dc0e0824121bd) (w 0x247c01a808d15c6 0x1a8c009806500d6 0xc04131403b800e 0x24844678b7f05e2))))))) (q (q (q (q (q (q (w 0x1a8c5c089208087 0x8640dd404f8656 0x18442ec8ed30086 0xcac02785b116fe) (w 0xdfc009800b0076 0x443c1a48003004a 0x207c0038819005a 0x9201dc02d221e)) (q (w 0x24da01dc03b0b66 0xcec200854d0052 0x181421889f11e3e 0x1748648d370bee) (w 0x4c1958b7f0c22 0xc5c34480610b62 0x2dfc1988a468053 0x1741c986110806))) (q (q (w 0x8142fb804119c2 0xe8c5e589f11462 0x204440286891d6e 0x20242d886e9221e) (w 0xb4009837f0076 0xd2001c0250006 0xd60328cdf0d6e 0x1b2420086871a5d)) (q (w 0xee1e585690afe 0x4592001c0031049 0xdfc0124041a1a2 0x207419a8014809f) (w 0x56195800d0026 0x13e2628065009e 0x1bec027811f104d 0x10440e404f804a)))) (q (q (q (w 0x187478289950ce2 0x131400680132186 0x22d2020c19b0656 0x2222029ceb70dea) (w 0xcac411802100a2 0xf3a010c04100a6 0xc446040418dea 0x131401080410063)) (q (w 0x7441140218df6 0x84009881d0052 0x16cc0018025009e 0x1bec413811f004a) (w 0x5543a6401d804a 0x2074887801500ca 0x156441486892192 0x4c00591dd0656))) (q (q (w 0x942d9801d0006 0x92001c02503da 0x4c8ef400ba03e 0x205c0018824803b) (w 0x19b486889028007 0x43942e68d0b0856 0x66c2f786131782 0x27e45958e6a8043)) (q (w 0xde464140298aa2 0x12ac7228671091a 0x1ca027c55115ea 0x1904448808f02ce) (w 0x2254001802509ea 0xd2028c0131202 0x116c02880358032 0xc32080131006))))) (q (q (q (q (w 0x14e41480250d7a 0x13c440483cd00e5 0xc3208057011e 0x1ca02bc0250df2) (w 0x1314400886b1216 0x193c4af84a480bb 0x1c6c22b83750f7a 0x1a3c1cc819f126e)) (q (w 0x23947c388430cd2 0x184c600832b049e 0x1be402e901f00c3 0x20a402b8167004a) (w 0x3402980030c82 0xc32080351046 0x14e01288290d7a 0x24d40878083001d))) (q (q (w 0x199c2e5839509ca 0x184c66486c70ad2 0x7c047856080af 0x14c01a86f1101a) (w 0x1af400186411052 0x11c2dc401f804a 0x1a9c35585f705d6 0x9404787f8806b)) (q (w 0x1a2416e8050808f 0x2de2028c0071032 0xbac1b8833704e2 0xc8c16b83a31316) (w 0x3cbc59087ff1aaa 0x59c02888090c26 0x7c320800d0026 0x15a028c0470006)))) (q (q (q (w 0x22cc443832b0556 0x13d4480806b10ee 0x1444068065000e 0x941738003008e) (w 0x11c00c8084808f 0x1904009801f0d46 0x7e01286bd0006 0x13c441185e100e5)) (q (w 0x11e0018025203e 0x1a2400983850069 0x209a01ac065008e 0xd4023c02505ce) (w 0x67c030810a806b 0x3cbc421824f103a 0xc30980130656 0x19040b3800b00a3))) (q (q (w 0x14e26280350006 0x21b443e8b8900e9 0x184c5908065001a 0x15e00180131aaa) (w 0x184c600804f1035 0x14c02b8d550662 0x19040b384c500a2 0x208c00f80350006)) (q (w 0xe40194035808e 0x1dc4d7403383ea 0xedc0c883d30802 0x18642eb85d9072a) (w 0x3cea01cc4c50c22 0xe412786971802 0x17b480f832b20a2 0x17dc00f800d1036)))))) (q (q (q (q (q (w 0x106c1c9801106e6 0x6400980650b72 0xc32080250d7a 0x4601a85b100c6) (w 0x17641db81ad002d 0x6b401940178bae 0x8c40ed401f8092 0x182c00b801f0402)) (q (w 0x296c1738011117e 0x16e420d83930046 0x1af400c801300ca 0x18c0018641004a) (w 0xaea008c0350b62 0x14ec2f68eaf1b6e 0x27c4436886b0a9a 0xc3448013002a))) (q (q (w 0x544ca8876802b 0x164100827d0322 0x1a8c30781ef03ee 0x18c2fb841b0022) (w 0x6452d80870b72 0x19417380350b62 0x1af400186410026 0x2aa008c4c5004a)) (q (w 0x3e7c5d984a701e2 0xc7f78822802b 0x9480f80178022 0x6600c881a803f) (w 0xc32080250d7a 0xbbc17f80148047 0x4c40e8f5d0122 0x17bc129832b001a)))) (q (q (q (w 0x7c01180110006 0x2c00f8027104e 0x190434187048017 0x2c1a786a30d7a) (w 0x167c00b40158006 0x844114015802a 0x13140068013103a 0xd6a00bc0030022)) (q (w 0x6400b401f8052 0xc32080250d7a 0x19143238b648033 0x233c5a086111ec2) (w 0x17bc344883116fe 0x193419f83a88043 0x28840e987810f16 0x1a9c72282b90ebe))) (q (q (w 0xcbc6c5853f024a 0xd644188b470042 0x21b4003880300de 0x1a24262800d0026) (w 0x4400585ef002a 0xc00b85b10b82 0x22c3fc40078032 0xd64469801e8047)) (q (w 0x17bc0378b470d12 0x8c0378021065e 0x5c2d88019000e 0x2c00884c5001a) (w 0xbc41380150006 0xe00e8025002a 0x6a003c1c51129 0x92005c8270006))))) (q (q (q (q (w 0x205c001800b013a 0x48c07989848007 0x19c03882eb006e 0x1ac007400b8006) (w 0x1fe40018065009a 0x207a006c00300fe 0x20440c401195d6 0x3200ac00300e2)) (q (w 0xb48de800b8016 0xb40058010801b 0xa8a005c015001a 0x3d3c4848feb03f6) (w 0x94c0338b9d22a2 0x184c00580030bca 0x361c634816e801b 0x1f427c800f20fa))) (q (q (w 0x1fe40018037009a 0x206a008c825069e 0x4400588210012 0xac001805b1046) (w 0x6c004c8270006 0x5601888b88023 0xea004c0090022 0x3c0228dd70756)) (q (w 0x1f4034907d0646 0xd3c01b804d0002 0xac405400f8006 0xc1bf88bb001e) (w 0x1041ab400f8012 0x540078009098a 0x344114009801e 0x24413800300b6)))) (q (q (q (w 0xc2a004c8270036 0x303c47386890606 0xc033802d22a2 0x2ebc403400d8016) (w 0x8b41918ee70002 0x94c2f7814d1ace 0x454460788e7001a 0x2c0018067005a)) (q (w 0x12342a68198801b 0x3e38e869314f6 0x16c45380891c56 0x3152008c00b0006) (w 0xf40088ed51896 0x1d143bf800d17d6 0x303c8a8875b0ebe 0xc016806711ce))) (q (q (w 0x41f46eb400d8016 0x30640018037009a 0xc000807d0646 0x6006834f0ff2) (w 0x10a006c00f0015 0x347158caf06a2 0x1d1401e877f0ebe 0x1a241858beb0eb6)) (q (w 0x48a88c0f11ce 0x2c0018067005a 0xc005805b224e 0x17bc657800c801f) (w 0x1dfc01e800f04a6 0x2fac3ad875f0e8a 0x44738c0f22a2 0x2c001802d00ce)))))))) (q (q (q (w 0x641380090036 0x7a4410400981b2 0x467f800b0012 0x2302000c00105ce) (w 0xc02d88b700aa 0x1e00980070016 0x1a000c001103d 0x443c0164007807e)) (q (w 0x22c000c0010013 0x440c400d8ff2 0x12c5988828801f 0x207c007807b00f2) (w 0x460168003006e 0x17a42f9805f10e5 0x16c01680b3000a 0x209c000800b0006))) (q (q (w 0xd2441340018022 0x4c00080070002 0x48e0800e8003 0x207c03d8828800b) (w 0x206a001c003001e 0xe1467f81571406 0x34001881f1042 0x1bfc0008013000a)) (w 0x4800f0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3928,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z177,Z4105,Z177,Z177⟩,(R u57 Z1242 57),Z2061,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z532,Z1515,Z2262,(R u128 Z3310 128)⟩,⟨Z923,Z1749,Z2413,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3972 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R Z2829 u53 53)⟩,⟨⟨Z289,Z4130,Z289,Z289⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2112 u97 97),(R Z3155 u117 117)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1552 u78 78),(R u37 Z2287 37),Z3327⟩,⟨Z956,Z1782,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3701⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u101 Z1996 101),Z2859⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2168 u122 122),Z3227⟩,⟨(R (R Z644 u5 5) u15 15),Z1584,Z2340,Z3488⟩,⟨(R Z988 u81 81),(R Z1813 u97 97),Z2594,Z3816⟩⟩,⟨⟨⟨Z154,Z4056,Z154,Z154⟩,Z1215,Z2030,(R u128 Z2900 128)⟩,⟨Z489,(R u85 Z1482 85),(R Z2219 u123 123),(R u128 Z3294 128)⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2369,Z3525⟩,⟨(R (R Z1039 u92 92) u116 116),Z1853,Z2652,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u114 Z2796 114)⟩,⟨⟨Z181,Z4112,Z181,Z181⟩,(R Z1256 u17 17),(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨Z541,(R u14 Z1519 14),Z2266,(R u128 Z3314 128)⟩,⟨(R u114 Z927 114),Z1753,Z2425,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3979 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z2838⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,(R (R Z1336 u92 92) u122 122),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1558,(R u101 Z2311 101),Z3357⟩,⟨Z967,(R Z1791 u33 33),(R u128 Z2477 128),Z3754⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1193,Z2009,Z2869⟩,⟨(R u1 Z420 1),(R (R Z1390 u92 92) u123 123),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z681 14),Z1597,(R u14 Z2344 14),Z3496⟩,⟨Z993,Z1819,Z2613,Z3821⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,Z1220,Z2035,(R u57 Z2924 57)⟩,⟨Z501,Z1496,Z2250,(R u128 Z3298 128)⟩,⟨Z820,(R u128 Z1642 128),Z2382,Z3550⟩,⟨(R u21 Z1046 21),Z1866,Z2656,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z185,Z4117,Z185,Z185⟩,(R u121 Z1274 121),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨Z548,Z1533,Z2270,Z3318⟩,⟨Z936,(R u114 Z1758 114),Z2435,Z3663⟩⟩,⟨⟨⟨Z87,Z4019,Z87,Z87⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2849⟩,⟨⟨Z370,Z4150,Z370,Z370⟩,(R (R Z1340 u92 92) u122 122),Z2147,(R u128 Z3188 128)⟩,⟨Z606,Z1571,Z2325,Z3422⟩,⟨Z971,Z1799,(R u121 (R u114 Z2516 114) 121),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,Z2019,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u65 Z437 65),Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3246 128)⟩,⟨Z777,Z1608,(R u14 Z2348 14),Z3503⟩,⟨(R (R Z1011 u28 28) u148 148),Z1831,(R (R Z2619 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z162,Z4070,Z162,Z162⟩,Z1225,Z2046,(R u57 Z2928 57)⟩,⟨(R Z510 u78 78),Z1504,Z2254,(R u128 Z3302 128)⟩,⟨Z883,(R Z1653 u92 92),Z2388,Z3606⟩,⟨(R u85 Z1062 85),(R Z1870 u116 116),Z2666,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3966 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u101 Z1936 101),Z2814⟩,⟨⟨Z189,Z4123,Z189,Z189⟩,Z1288,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R Z560 u79 79),Z1544,Z2276,Z3322⟩,⟨Z944,Z1771,Z2450,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4025,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R Z2853 u117 117)⟩,⟨⟨(R Z375 u136 136),Z4162,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1358,Z2161,(R u128 Z3200 128)⟩,⟨(R Z614 u92 92),(R Z1578 u15 15),(R u14 Z2333 14),Z3428⟩,⟨Z982,Z1809,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3774⟩⟩,⟨⟨⟨Z149,Z4050,Z149,Z149⟩,Z1203,Z2025,(R u128 Z2887 128)⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),Z2203,(R Z3263 u123 123)⟩,⟨(R u14 Z791 14),(R (R Z1627 u28 28) u160 160),Z2358,Z3519⟩,⟨Z1018,(R (R Z1844 u44 44) u164 164),(R (R Z2642 u116 116) u123 123),Z3870⟩⟩,⟨⟨⟨Z173,Z4077,Z173,Z173⟩,Z1230,Z2052,(R u121 Z2941 121)⟩,⟨Z520,Z1511,Z2258,(R u128 Z3306 128)⟩,⟨(R (R Z906 u17 17) u50 50),Z1727,(R Z2404 u15 15),Z3612⟩,⟨(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2767,(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3929,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),Z1905,(R u114 Z2790 114)⟩,⟨⟨Z178,Z4107,Z178,Z178⟩,(R u57 Z1245 57),Z2062,Z3052⟩,⟨(R Z533 u15 15),(R u14 Z1516 14),Z2263,(R u128 Z3311 128)⟩,⟨(R u114 Z924 114),(R u114 Z1750 114),Z2414,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3974 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),Z1958,(R Z2830 u53 53)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4131,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1319,Z2117,Z3158⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1553,(R Z2299 u173 173),Z3328⟩,⟨(R Z957 u17 17),Z1785,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u101 Z1997 101),Z2860⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,Z1378,(R Z2169 u122 122),Z3231⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1586,Z2341,Z3489⟩,⟨Z989,(R Z1814 u97 97),Z2600,Z3817⟩⟩,⟨⟨⟨Z155,Z4058,Z155,Z155⟩,Z1216,Z2031,Z2901⟩,⟨Z495,(R u85 Z1488 85),(R Z2220 u123 123),(R u128 Z3295 128)⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2372,Z3545⟩,⟨(R (R Z1040 u92 92) u116 116),Z1859,Z2653,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3936,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u114 Z2797 114)⟩,⟨⟨Z182,Z4113,Z182,Z182⟩,(R u121 Z1265 121),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨Z542,(R u14 Z1520 14),Z2267,(R u128 Z3315 128)⟩,⟨(R u114 Z928 114),(R u114 Z1754 114),(R Z2431 u79 79),Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3980 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u37 Z1969 37),Z2839⟩,⟨⟨Z336,Z4138,Z336,Z336⟩,(R (R Z1337 u92 92) u122 122),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z592,Z1560,(R u101 Z2313 101),Z3359⟩,⟨Z968,Z1796,Z2483,Z3755⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1195,Z2011,Z2871⟩,⟨(R u1 Z421 1),(R (R Z1391 u92 92) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z687 14),(R Z1603 u79 79),(R u14 Z2345 14),Z3498⟩,⟨Z995,Z1822,(R (R Z2615 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,Z1221,Z2042,(R u57 Z2925 57)⟩,⟨Z505,Z1500,Z2251,(R u128 Z3299 128)⟩,⟨Z821,(R u128 Z1647 128),Z2383,Z3551⟩,⟨(R u21 Z1050 21),(R Z1867 u116 116),Z2657,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3963 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2811⟩,⟨⟨Z186,Z4120,Z186,Z186⟩,(R u121 Z1277 121),(R Z2086 u33 33),(R Z3129 u53 53)⟩,⟨Z554,Z1537,Z2271,Z3319⟩,⟨Z941,(R Z1760 u97 97),Z2437,Z3665⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u85 Z1166 85),(R u37 Z1973 37),Z2850⟩,⟨⟨Z371,Z4151,Z371,Z371⟩,Z1341,Z2152,Z3193⟩,⟨Z609,(R Z1574 u15 15),Z2329,Z3424⟩,⟨Z972,Z1800,(R u114 Z2574 114),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,Z2021,(R Z2882 u184 184)⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),Z2198,(R u128 Z3247 128)⟩,⟨(R u14 Z788 14),Z1609,(R u14 Z2349 14),Z3505⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2636,Z3865⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,Z1226,Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z512,(R u14 Z1506 14),Z2255,(R u128 Z3303 128)⟩,⟨Z894,Z1712,Z2390,Z3608⟩,⟨(R u85 Z1066 85),(R u37 Z1873 37),Z2667,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3969 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u101 Z1937 101),Z2815⟩,⟨⟨Z190,Z4124,Z190,Z190⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R Z564 u79 79),(R Z1547 u78 78),(R u37 Z2278 37),Z3323⟩,⟨Z945,Z1773,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R Z2855 u117 117)⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2164 u122 122),(R Z3209 u122 122)⟩,⟨(R Z615 u92 92),(R Z1579 u15 15),Z2335,Z3430⟩,⟨(R Z983 u81 81),Z1810,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3794⟩⟩,⟨⟨⟨Z150,Z4053,Z150,Z150⟩,Z1205,Z2026,(R u128 Z2893 128)⟩,⟨(R u65 Z449 65),(R u21 Z1461 21),Z2205,(R u128 Z3291 128)⟩,⟨(R u14 Z792 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2361,Z3521⟩,⟨(R Z1036 u92 92),Z1845,(R (R Z2644 u116 116) u123 123),Z3871⟩⟩,⟨⟨⟨Z174,Z4078,Z174,Z174⟩,Z1232,Z2054,(R u121 Z2942 121)⟩,⟨Z521,(R u14 Z1512 14),Z2259,(R u128 Z3307 128)⟩,⟨(R (R Z908 u17 17) u50 50),Z1730,(R Z2406 u15 15),Z3613⟩,⟨(R u21 Z1078 21),(R u101 Z1889 101),Z2768,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u114 Z2791 114)⟩,⟨⟨Z179,Z4110,Z179,Z179⟩,(R u57 Z1248 57),Z2063,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨(R Z534 u15 15),(R u14 Z1517 14),Z2264,(R u128 Z3312 128)⟩,⟨(R u114 Z925 114),Z1751,Z2416,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3977 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R Z2832 u53 53)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4132,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1322,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3178⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1554,(R u101 Z2304 101),Z3351⟩,⟨(R Z959 u17 17),(R Z1787 u33 33),Z2468,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u101 Z1998 101),Z2862⟩,⟨Z406,Z1381,Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1588,(R u14 Z2342 14),Z3491⟩,⟨Z990,(R Z1817 u97 97),Z2606,Z3818⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1217,Z2033,(R Z2908 u116 116)⟩,⟨Z499,(R u85 Z1490 85),(R Z2221 u123 123),(R u128 Z3296 128)⟩,⟨Z797,(R u128 Z1636 128),(R Z2377 u78 78),Z3546⟩,⟨(R (R Z1041 u92 92) u116 116),Z1862,Z2654,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u114 Z2798 114)⟩,⟨⟨Z183,Z4114,Z183,Z183⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨Z546,Z1527,Z2268,(R u128 Z3316 128)⟩,⟨(R u114 Z929 114),(R u114 Z1755 114),(R Z2432 u79 79),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u37 Z1970 37),Z2840⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4139,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1338 u92 92) u122 122),Z2144,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1562,(R u101 Z2316 101),Z3372⟩,⟨Z969,Z1797,Z2488,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,Z2016,Z2875⟩,⟨(R (R Z429 u10 10) u137 137),(R (R Z1392 u92 92) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3239 128)⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R Z1605 u79 79),Z2346,Z3500⟩,⟨Z1001,Z1824,(R (R Z2616 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z160,Z4068,Z160,Z160⟩,Z1222,Z2043,(R u57 Z2926 57)⟩,⟨(R Z506 u78 78),Z1501,Z2252,(R u128 Z3300 128)⟩,⟨Z822,(R u128 Z1648 128),Z2385,Z3557⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1868 u116 116),Z2664,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3964 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2812⟩,⟨⟨Z187,Z4121,Z187,Z187⟩,(R u121 Z1280 121),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨Z558,Z1539,Z2272,Z3320⟩,⟨Z942,Z1765,Z2439,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u37 Z1974 37),Z2851⟩,⟨⟨Z372,Z4152,Z372,Z372⟩,Z1353,Z2156,(R u128 Z3198 128)⟩,⟨(R Z612 u92 92),(R Z1576 u15 15),Z2330,Z3425⟩,⟨Z980,Z1801,(R u114 Z2586 114),Z3769⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,Z1201,Z2022,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),Z2200,Z3251⟩,⟨(R u14 Z789 14),Z1614,Z2350,Z3506⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2639,Z3866⟩⟩,⟨⟨⟨Z164,Z4075,Z164,Z164⟩,Z1227,Z2049,(R u121 Z2939 121)⟩,⟨Z515,Z1507,Z2256,(R u128 Z3304 128)⟩,⟨Z895,Z1723,Z2394,Z3610⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1875 37),(R Z2669 u50 50),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3970 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),Z2823⟩,⟨⟨Z191,Z4126,Z191,Z191⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z565,(R Z1549 u78 78),(R u37 Z2281 37),Z3325⟩,⟨Z946,Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R Z2856 u117 117)⟩,⟨⟨Z402,Z4164,Z402,Z402⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2166 u122 122),Z3211⟩,⟨(R Z616 u92 92),Z1580,(R u14 Z2336 14),Z3446⟩,⟨(R Z985 u81 81),Z1811,(R (R u114 Z2592 114) u122 122),Z3810⟩⟩,⟨⟨⟨Z151,Z4054,Z151,Z151⟩,Z1206,Z2028,(R u128 Z2894 128)⟩,⟨Z455,(R u21 Z1462 21),Z2211,(R u128 Z3292 128)⟩,⟨(R u14 Z793 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2366,Z3522⟩,⟨(R (R Z1037 u92 92) u116 116),Z1846,(R (R Z2645 u116 116) u123 123),Z3895⟩⟩,⟨⟨⟨Z175,Z4103,Z175,Z175⟩,Z1235,Z2056,(R u121 Z2943 121)⟩,⟨Z522,Z1513,Z2260,(R u128 Z3308 128)⟩,⟨Z920,(R (R Z1735 u33 33) u50 50),(R Z2408 u15 15),Z3632⟩,⟨(R u21 Z1080 21),(R u101 Z1891 101),Z2769,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1086 21),(R u37 Z1907 37),(R u114 Z2792 114)⟩,⟨⟨Z180,Z4111,Z180,Z180⟩,(R u57 Z1251 57),Z2064,Z3105⟩,⟨(R Z538 u15 15),Z1518,Z2265,(R u128 Z3313 128)⟩,⟨Z926,(R u114 Z1752 114),Z2420,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u37 Z1960 37),Z2837⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4134,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1331,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1557,(R u101 Z2310 101),Z3352⟩,⟨(R Z962 u17 17),(R Z1788 u33 33),(R u128 Z2475 128),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,(R u101 Z2000 101),Z2863⟩,⟨(R u1 Z417 1),(R (R Z1389 u92 92) u123 123),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z674 14),Z1592,Z2343,Z3495⟩,⟨Z992,Z1818,Z2610,Z3820⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,Z1219,Z2034,(R u57 Z2923 57)⟩,⟨Z500,(R u85 Z1493 85),(R Z2222 u123 123),(R u128 Z3297 128)⟩,⟨(R Z802 u15 15),(R u128 Z1641 128),(R Z2379 u78 78),Z3547⟩,⟨(R u21 Z1044 21),(R Z1865 u116 116),Z2655,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3938,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R Z2803 u117 117)⟩,⟨⟨Z184,Z4115,Z184,Z184⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z547,Z1530,Z2269,Z3317⟩,⟨(R Z930 u81 81),(R u114 Z1757 114),(R Z2433 u79 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u37 Z1971 37),Z2841⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,(R Z1339 u122 122),Z2145,(R u128 Z3186 128)⟩,⟨Z600,Z1566,(R u101 Z2322 101),Z3384⟩,⟨Z970,Z1798,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,Z2017,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3241 128)⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),Z1606,(R u14 Z2347 14),Z3501⟩,⟨(R (R Z1010 u28 28) u148 148),Z1825,(R (R Z2618 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,Z1223,Z2044,(R u57 Z2927 57)⟩,⟨(R Z507 u78 78),(R u14 Z1503 14),Z2253,(R u128 Z3301 128)⟩,⟨(R (R Z827 u78 78) u79 79),(R u128 Z1652 128),Z2387,Z3560⟩,⟨(R u85 Z1060 85),(R Z1869 u116 116),Z2665,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3965 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2813⟩,⟨⟨Z188,Z4122,Z188,Z188⟩,(R Z1282 u81 81),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R Z559 u79 79),Z1541,Z2275,Z3321⟩,⟨Z943,Z1770,Z2444,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z2852⟩,⟨⟨Z373,Z4153,Z373,Z373⟩,Z1355,Z2158,(R u128 Z3199 128)⟩,⟨Z613,(R Z1577 u15 15),Z2332,Z3427⟩,⟨Z981,Z1808,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3773⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1202,Z2023,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z446 65),(R u21 Z1456 21),Z2201,Z3252⟩,⟨(R u14 Z790 14),Z1620,Z2356,Z3517⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R (R Z2641 u116 116) u123 123),Z3868⟩⟩,⟨⟨⟨Z172,Z4076,Z172,Z172⟩,Z1228,Z2050,(R u121 Z2940 121)⟩,⟨Z516,(R u14 Z1510 14),Z2257,(R u128 Z3305 128)⟩,⟨Z897,Z1725,Z2399,Z3611⟩,⟨Z1076,(R u37 Z1879 37),Z2753,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3971 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u101 Z1939 101),Z2824⟩,⟨⟨(R Z270 u5 5),Z4129,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z570,(R Z1550 u78 78),(R u37 Z2284 37),Z3326⟩,⟨Z954,Z1775,(R (R Z2459 u64 64) u176 176),Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u101 Z1995 101),(R Z2858 u117 117)⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2167 u122 122),Z3225⟩,⟨(R Z617 u92 92),Z1583,(R u14 Z2339 14),Z3470⟩,⟨(R Z986 u81 81),(R Z1812 u97 97),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3813⟩⟩,⟨⟨⟨Z152,Z4055,Z152,Z152⟩,Z1213,Z2029,(R u128 Z2899 128)⟩,⟨Z488,(R u85 Z1475 85),(R Z2217 u123 123),(R u128 Z3293 128)⟩,⟨Z794,(R (R Z1630 u64 64) u160 160),Z2367,Z3524⟩,⟨(R Z1038 u116 116),Z1848,(R Z2646 u123 123),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,(R u57 Z1239 57),Z2058,(R u121 Z2944 121)⟩,⟨Z528,(R u14 Z1514 14),Z2261,(R u128 Z3309 128)⟩,⟨(R u114 Z922 114),(R (R Z1737 u33 33) u50 50),Z2409,Z3635⟩,⟨(R u21 Z1081 21),(R u101 Z1895 101),(R (R Z2776 u50 50) u53 53),Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

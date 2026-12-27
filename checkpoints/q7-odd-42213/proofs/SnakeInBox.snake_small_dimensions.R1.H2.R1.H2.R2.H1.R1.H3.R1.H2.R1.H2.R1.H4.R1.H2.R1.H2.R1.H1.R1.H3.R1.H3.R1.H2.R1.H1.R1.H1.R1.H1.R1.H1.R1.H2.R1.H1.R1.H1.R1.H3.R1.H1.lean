import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106115691405495) (lf 3293443) (lf 141838207991812)) (node (lf 47830433718279) (lf 14027448519) (lf 3473761) (lf 47830433718279)) (node (lf 12148056197) (lf 68725987057749) (lf 1736788) (lf 12148056197)) (node (lf 103916265447573) (lf 8523735087) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 9597689991) (lf 35738356260897) (lf 3457321) (lf 9597689991)) (node (lf 12282159239) (lf 114912791199888) (lf 3359091) (lf 12282159239)) (node (lf 12483674284) (lf 53332690001999) (lf 12483674284) (lf 12483674284)) (node (lf 855784546461073558) (lf 2105561) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 79174032212100) (lf 5704884293) (lf 3277119) (lf 79174032212100)) (node (lf 7969822190145161576596) (lf 990910679573217476) (lf 3441023) (lf 7969822190145161576596)) (node (lf 12819226791) (lf 140202699579599) (lf 12819226791) (lf 12819226791)) (node (lf 12819325083) (lf 1711436586065559612) (lf 12819325083) (lf 12819325083))) (node (node (lf 5704687637) (lf 181425459019852) (lf 3391829) (lf 5704687637)) (node (lf 53328528744465) (lf 119311441764505) (lf 139648178307096) (lf 53328528744465)) (node (lf 1466419) (lf 9445746397715736690848) (lf 1466419) (lf 1466419)) (node (lf 139100906021045) (lf 1153061709118554302) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 9798992004) (lf 12953575607) (lf 3449251) (lf 9798992004)) (node (lf 10268893331) (lf 16040714439) (lf 3228003) (lf 10268893331)) (node (lf 100617059360903) (lf 8389369933) (lf 1835104) (lf 100617059360903)) (node (lf 846777897163456660) (lf 202317522370640) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 11208351879) (lf 1441187619047604256) (lf 3309867) (lf 11208351879)) (node (lf 1253401) (lf 5704933395) (lf 3252619) (lf 1253401)) (node (lf 11879686309) (lf 69825364418639) (lf 11879686309) (lf 11879686309)) (node (lf 106115288719513) (lf 8389615707) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161240211) (lf 14295801989) (lf 3506497) (lf 14161240211)) (node (lf 119859250946194) (lf 1761367) (lf 116557896908816) (lf 119859250946194)) (node (lf 8781505959783715618958) (lf 1843297) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68723570860085) (lf 1153060609606910140) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 99516071190661) (lf 14631420108) (lf 3359063) (lf 99516071190661)) (node (lf 12953329817) (lf 15101272277) (lf 139650057355316) (lf 12953329817)) (node (lf 3959873587) (lf 1941669) (lf 3959873587) (lf 3959873587)) (node (lf 139100905971885) (lf 141304359002337) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 10000343173) (lf 17114341567) (lf 3375385) (lf 10000343173)) (node (lf 12282175639) (lf 663631) (lf 3309933) (lf 12282175639)) (node (lf 162730942447652) (lf 123709890928845) (lf 2080894) (lf 162730942447652)) (node (lf 1396149973036711974) (lf 1007699) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 13356032135) (lf 106115557105825) (lf 3424565) (lf 13356032135)) (node (lf 1261025489527685140) (lf 14698602707) (lf 3375485) (lf 1261025489527685140)) (node (lf 15906349229) (lf 123710025162959) (lf 15906349229) (lf 15906349229)) (node (lf 12953526453) (lf 16980599003) (lf 12953526453) (lf 12953526453))) (node (node (lf 5704425491) (lf 118211393151111) (lf 3424585) (lf 5704425491)) (node (lf 999887088542466190) (lf 1540278906820018198) (lf 98966247473176) (lf 999887088542466190)) (node (lf 401453) (lf 1585320401457348640) (lf 401453) (lf 401453)) (node (lf 68723839311925) (lf 69827243663455) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 810731505810817156) (lf 14832771277) (lf 3490135) (lf 810731505810817156)) (node (lf 15101075617) (lf 1008925627905638552) (lf 139650191573046) (lf 15101075617)) (node (lf 12148170899) (lf 8389501005) (lf 12148170899) (lf 12148170899)) (node (lf 35738356244535) (lf 17249050849) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 13221666949) (lf 140200551833775) (lf 3490073) (lf 13221666949)) (node (lf 118209782161559) (lf 6510223377) (lf 3375473) (lf 118209782161559)) (node (lf 163831125229612) (lf 1135030266232520908) (lf 163831125229612) (lf 163831125229612)) (node (lf 855785096552530086) (lf 2056419) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 1677860873) (lf 9445602264933595545760) (lf 3359031) (lf 1677860873)) (node (lf 101715631349911) (lf 1531274456545771588) (lf 3506557) (lf 101715631349911)) (node (lf 11879702695) (lf 17114603743) (lf 11879702695) (lf 11879702695)) (node (lf 4228358203) (lf 2072701) (lf 4228358203) (lf 4228358203))) (node (node (lf 29138736029701) (lf 180325276237892) (lf 3293515) (lf 29138736029701)) (node (lf 6509830169) (lf 999917878962077846) (lf 117657945423896) (lf 6509830169)) (node (lf 401425) (lf 141302345490593) (lf 401425) (lf 401425)) (node (lf 68723570810925) (lf 1720444884831944766) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1237015) (lf 5302181903) (lf 3318163) (lf 1237015)) (node (lf 3557072901) (lf 1810525) (lf 138551351017536) (lf 3557072901)) (node (lf 1387141674136125476) (lf 16980484269) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 69823350956079) (lf 1157564759124213952) (lf 69823350956079) (lf 69823350956079))))) (node (node (node (node (lf 1106053) (lf 12953575611) (lf 3326211) (lf 1106053)) (node (lf 47832447000599) (lf 14966989007) (lf 3490145) (lf 47832447000599)) (node (lf 1368103) (lf 6510321749) (lf 139652204838996) (lf 1368103)) (node (lf 846777897163571364) (lf 1648386740299874350) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 10134560903) (lf 11806208975238779502624) (lf 3522857) (lf 10134560903)) (node (lf 14429642887) (lf 1728595) (lf 3391859) (lf 14429642887)) (node (lf 1417261) (lf 69825498701911) (lf 1417261) (lf 1417261)) (node (lf 106115288719541) (lf 17181638840) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 11745239183) (lf 5704818693) (lf 3375425) (lf 11745239183)) (node (lf 7969822186296669536392) (lf 990910679573217428) (lf 3506559) (lf 7969822186296669536392)) (node (lf 11745419407) (lf 14967038159) (lf 11745419407) (lf 11745419407)) (node (lf 1548349) (lf 1711436585126035516) (lf 1548349) (lf 1548349))) (node (node (lf 46732801122309) (lf 1695949) (lf 3424597) (lf 46732801122309)) (node (lf 53330676293657) (lf 15101272279) (lf 100067638165556) (lf 53330676293657)) (node (lf 3691421747) (lf 9445746396616225063072) (lf 3691421747) (lf 3691421747)) (node (lf 106115557138605) (lf 1153061709118423230) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1409359877) (lf 140200686117047) (lf 3514795) (lf 1409359877)) (node (lf 100615582834835) (lf 13893165199) (lf 3309923) (lf 100615582834835)) (node (lf 11678310534) (lf 123709890978005) (lf 138553498501216) (lf 11678310534)) (node (lf 1499191) (lf 1657385143260282928) (lf 1499191) (lf 1499191))) (node (node (lf 13355835527) (lf 1441187618913386528) (lf 3326251) (lf 13355835527)) (node (lf 18143619768341) (lf 14430150867) (lf 3449251) (lf 18143619768341)) (node (lf 12685025453) (lf 123710025195735) (lf 12685025453) (lf 12685025453)) (node (lf 12953526455) (lf 8389615675) (lf 12953526455) (lf 12953526455))) (node (node (lf 1220629) (lf 1630279) (lf 3522881) (lf 1220629)) (node (lf 4093861909) (lf 52232641372183) (lf 123154966773776) (lf 4093861909)) (node (lf 401455) (lf 53332689952801) (lf 401455) (lf 401455)) (node (lf 8389107771) (lf 1153060609606779068) (lf 8389107771) (lf 8389107771))) (node (node (lf 117108257235077) (lf 6241755205) (lf 3408215) (lf 117108257235077)) (node (lf 15100813465) (lf 123709622493337) (lf 105565330604086) (lf 15100813465)) (node (lf 3691405331) (lf 1613989) (lf 3691405331) (lf 3691405331)) (node (lf 864795044787683500) (lf 141304359002305) (lf 864795044787683500) (lf 864795044787683500)))) (node (node (node (lf 11074084997) (lf 12819325111) (lf 3408153) (lf 11074084997)) (node (lf 14429659287) (lf 6510223439) (lf 3211631) (lf 14429659287)) (node (lf 162730271342600) (lf 139103322218709) (lf 139654889193596) (lf 162730271342600)) (node (lf 1396149973036711958) (lf 1007667) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 1677795335) (lf 141300197728417) (lf 3473717) (lf 1677795335)) (node (lf 1261021641035644936) (lf 14430134419) (lf 3391869) (lf 1261021641035644936)) (node (lf 1433647) (lf 140202833862871) (lf 1433647) (lf 1433647)) (node (lf 12416622745) (lf 16980598971) (lf 12416622745) (lf 12416622745))) (node (node (lf 46732801122323) (lf 13826056326) (lf 3457353) (lf 46732801122323)) (node (lf 999903581619536014) (lf 999917878962176198) (lf 100065759117336) (lf 999903581619536014)) (node (lf 4362477613) (lf 12986944728738600452128) (lf 4362477613) (lf 4362477613)) (node (lf 68723839311917) (lf 69827243532351) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 954846693886673028) (lf 15906513101) (lf 3539287) (lf 954846693886673028)) (node (lf 106113677861009) (lf 104576584825608357357961242) (lf 116561118134336) (lf 106113677861009)) (node (lf 12550856883) (lf 8389500973) (lf 12550856883) (lf 12550856883)) (node (lf 69823350956091) (lf 17249050817) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 13221798021) (lf 17114325175) (lf 3522841) (lf 13221798021)) (node (lf 12282159251) (lf 6510223377) (lf 3457393) (lf 12282159251)) (node (lf 1433773) (lf 1135028616763703500) (lf 1433773) (lf 1433773)) (node (lf 855785096552530070) (lf 2056403) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 204809) (lf 9445602264933327044768) (lf 3408183) (lf 204809)) (node (lf 101715631349909) (lf 1531274456545771540) (lf 3539325) (lf 101715631349909)) (node (lf 12819243183) (lf 140202699612375) (lf 12819243183) (lf 12819243183)) (node (lf 8254890043) (lf 68727732019261) (lf 8254890043) (lf 8254890043))) (node (node (lf 46730922074117) (lf 180324605132808) (lf 3342667) (lf 46730922074117)) (node (lf 4362346513) (lf 999917328870719638) (lf 123155503644696) (lf 4362346513)) (node (lf 106114751783057) (lf 123709890961569) (lf 106114751783057) (lf 106114751783057)) (node (lf 8389107765) (lf 1720444884026638398) (lf 8389107765) (lf 8389107765))) (node (node (lf 30238247673875) (lf 7449862223) (lf 3375457) (lf 30238247673875)) (node (lf 1315079681447600132) (lf 53332555817045) (lf 139650862661696) (lf 1315079681447600132)) (node (lf 1387141674136125460) (lf 15906480301) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 69823216705591) (lf 3195139) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 1204357) (lf 140200686117051) (lf 3350935) (lf 1204357)) (node (lf 47832446984211) (lf 16040730831) (lf 3514795) (lf 47832446984211)) (node (lf 3691372583) (lf 8389402717) (lf 123159664394326) (lf 3691372583)) (node (lf 846777897163571348) (lf 16040706222) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 11208302727) (lf 1441187619047702576) (lf 3244331) (lf 11208302727)) (node (lf 14429905047) (lf 5839167571) (lf 3424627) (lf 14429905047)) (node (lf 3288703013) (lf 69825498701903) (lf 3288703013) (lf 3288703013)) (node (lf 101717107974297) (lf 2056315) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13892706439) (lf 14295867589) (lf 3408193) (lf 13892706439)) (node (lf 7969822190145161576584) (lf 972894631594852500) (lf 3539327) (lf 7969822190145161576584)) (node (lf 16040452263) (lf 17114587351) (lf 16040452263) (lf 16040452263)) (node (lf 35738222026805) (lf 141304224522429) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 99516071190675) (lf 1794253) (lf 3490133) (lf 99516071190675)) (node (lf 53330676293649) (lf 123709622509721) (lf 123157382692916) (lf 53330676293649)) (node (lf 3959857203) (lf 2900067) (lf 3959857203) (lf 3959857203)) (node (lf 139101174472885) (lf 1153061708313116862) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 2483200005) (lf 12953575599) (lf 3547567) (lf 2483200005)) (node (lf 118207768879251) (lf 16040845519) (lf 3342691) (lf 118207768879251)) (node (lf 3288653861) (lf 139103322218715) (lf 139653010145376) (lf 3288653861)) (node (lf 34638307680279) (lf 202317522141232) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 11208417415) (lf 106115691389089) (lf 3375413) (lf 11208417415)) (node (lf 10330320810210796666888) (lf 14698586323) (lf 3187075) (lf 10330320810210796666888)) (node (lf 15906250925) (lf 140202833862875) (lf 15906250925) (lf 15906250925)) (node (lf 12416639129) (lf 8523833435) (lf 12416639129) (lf 12416639129))) (node (node (lf 46730922074131) (lf 5839118407) (lf 3547567) (lf 46730922074131)) (node (lf 6241394709) (lf 1540282755446358086) (lf 1179664) (lf 6241394709)) (node (lf 4362477615) (lf 1585320401457348688) (lf 4362477615) (lf 4362477615)) (node (lf 35738221977645) (lf 1153060608667254972) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 117110136316053) (lf 7315628109) (lf 3424599) (lf 117110136316053)) (node (lf 12953329809) (lf 14564368537) (lf 123157516910646) (lf 12953329809)) (node (lf 12282405043) (lf 129757540286628) (lf 12282405043) (lf 12282405043)) (node (lf 1135012671898730668) (lf 17249067233) (lf 1135012671898730668) (lf 1135012671898730668)))) (node (node (node (lf 13221568645) (lf 17114325179) (lf 3424537) (lf 13221568645)) (node (lf 100615582834823) (lf 6510223437) (lf 3285391) (lf 100615582834823)) (node (lf 162730942447624) (lf 139103053717709) (lf 162730942447624) (lf 162730942447624)) (node (lf 1396146124410372118) (lf 679987) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 73735) (lf 7121298999747529801888) (lf 3506485) (lf 73735)) (node (lf 1261025489527685128) (lf 1744981) (lf 3416479) (lf 1261025489527685128)) (node (lf 7449468967) (lf 15101321431) (lf 7449468967) (lf 7449468967)) (node (lf 12953526425) (lf 17114816731) (lf 12953526425) (lf 12953526425))) (node (node (lf 3556974613) (lf 5436399685) (lf 3162443) (lf 3556974613)) (node (lf 1318945) (lf 999917878962176150) (lf 105563317338136) (lf 1318945)) (node (lf 4362477585) (lf 1585320401457250336) (lf 4362477585) (lf 4362477585)) (node (lf 8389140541) (lf 1720444884832075870) (lf 8389140541) (lf 8389140541))) (node (node (lf 954862087250813074) (lf 14832738501) (lf 3440987) (lf 954862087250813074)) (node (lf 123708011454609) (lf 14967087323) (lf 123158187999296) (lf 123708011454609)) (node (lf 12282388627) (lf 1639378441399271468) (lf 12282388627) (lf 12282388627)) (node (lf 35738356211759) (lf 141304224555201) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 4764803079) (lf 17114325167) (lf 3195173) (lf 4764803079)) (node (lf 14429642899) (lf 123709085573265) (lf 3482023) (lf 14429642899)) (node (lf 1532077) (lf 1826911) (lf 1532077) (lf 1532077)) (node (lf 828762948696850582) (lf 2056371) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 84122371432583) (lf 9445602263833815416992) (lf 3506487) (lf 84122371432583)) (node (lf 119307817394325) (lf 1531270608053633044) (lf 3359103) (lf 119307817394325)) (node (lf 11879702671) (lf 14967070935) (lf 11879702671) (lf 11879702671)) (node (lf 12819341499) (lf 1711436586065690716) (lf 12819341499) (lf 12819341499))) (node (node (lf 46732801155093) (lf 180325276237832) (lf 3359055) (lf 46732801155093)) (node (lf 6509830161) (lf 123709622509781) (lf 1245208) (lf 6509830161)) (node (lf 106114751766673) (lf 9445746397716005191888) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115557187765) (lf 141304358756543) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 47830433718291) (lf 7449731087) (lf 3408225) (lf 47830433718291)) (node (lf 12148121765) (lf 8389369947) (lf 117661971955796) (lf 12148121765)) (node (lf 1387137825643986964) (lf 1957999) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69823216672815) (lf 3227907) (lf 69823216672815) (lf 69823216672815))))) (node (node (node (node (lf 1204359) (lf 106115691372719) (lf 3416479) (lf 1204359)) (node (lf 47832446984199) (lf 14966972615) (lf 3539297) (lf 47832446984199)) (node (lf 3691307015) (lf 8389369941) (lf 1753174) (lf 3691307015)) (node (lf 828761849185206420) (lf 7449976881) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 13355786375) (lf 1441187619047702560) (lf 3260715) (lf 13355786375)) (node (lf 118209782145159) (lf 6107603027) (lf 3506547) (lf 118209782145159)) (node (lf 7315365933) (lf 69825364451415) (lf 7315365933) (lf 7315365933)) (node (lf 12416639157) (lf 8523849851) (lf 12416639157) (lf 12416639157))) (node (node (lf 10134659219) (lf 13758931077) (lf 3440961) (lf 10134659219)) (node (lf 7969822190145161560200) (lf 990910679573102740) (lf 100065222246416) (lf 7969822190145161560200)) (node (lf 16040583343) (lf 17114587343) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311931) (lf 1153060609606910172) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 117108257235091) (lf 1794255) (lf 3539285) (lf 117108257235091)) (node (lf 10805780625) (lf 14564384921) (lf 1474612) (lf 10805780625)) (node (lf 3557187603) (lf 1941701) (lf 3557187603) (lf 3557187603)) (node (lf 139101174472877) (lf 17249067261) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630683653) (lf 140200686117039) (lf 3383707) (lf 4630683653)) (node (lf 10268893319) (lf 6510223439) (lf 3178861) (lf 10268893319)) (node (lf 2617548809) (lf 139103053766869) (lf 2064508) (lf 2617548809)) (node (lf 34638307581975) (lf 202317387923504) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 13355901063) (lf 106115557171361) (lf 3391797) (lf 13355901063)) (node (lf 10330320810210796666888) (lf 14295916691) (lf 3219847) (lf 10330320810210796666888)) (node (lf 12684992677) (lf 15101321435) (lf 12684992677) (lf 12684992677)) (node (lf 106115288703129) (lf 17114833147) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 3556941843) (lf 5839052807) (lf 3408201) (lf 3556941843)) (node (lf 855771900466610318) (lf 1540282755446358038) (lf 139647641436176) (lf 855771900466610318)) (node (lf 4362477613) (lf 12986944728738600452128) (lf 4362477613) (lf 4362477613)) (node (lf 4362575925) (lf 2089087) (lf 4362575925) (lf 4362575925))) (node (node (lf 117110136283269) (lf 14027432133) (lf 3473751) (lf 117110136283269)) (node (lf 15100813457) (lf 15101272217) (lf 1490998) (lf 15100813457)) (node (lf 12550840499) (lf 1941613) (lf 12550840499) (lf 12550840499)) (node (lf 1564735) (lf 17249067201) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074183301) (lf 12819292335) (lf 3473689) (lf 11074183301)) (node (lf 118207768879239) (lf 794705) (lf 3342703) (lf 118207768879239)) (node (lf 162730942431240) (lf 1008927827197329612) (lf 162730942431240) (lf 162730942431240)) (node (lf 105015777091735) (lf 1666398938913718322) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1677860873) (lf 9445602264933595545776) (lf 3522869) (lf 1677860873)) (node (lf 1261025489527668744) (lf 51132995510293) (lf 3441021) (lf 1261025489527668744)) (node (lf 7449600047) (lf 15101321423) (lf 7449600047) (lf 7449600047)) (node (lf 864792845495992472) (lf 17114816699) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 5704458261) (lf 4765294601) (lf 3244363) (lf 5704458261)) (node (lf 4362346521) (lf 972895731106496662) (lf 116558433779736) (lf 4362346521)) (node (lf 532529) (lf 1585320401323032608) (lf 532529) (lf 532529)) (node (lf 4094074925) (lf 1720444884832075838) (lf 4094074925) (lf 4094074925))) (node (node (lf 954862087250813060) (lf 15906611405) (lf 3490139) (lf 954862087250813060)) (node (lf 3557138469) (lf 14698569883) (lf 1572928) (lf 3557138469)) (node (lf 1482805) (lf 16980484301) (lf 1482805) (lf 1482805)) (node (lf 69823350956087) (lf 17248821441) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 2617434119) (lf 1581121) (lf 3375401) (lf 2617434119)) (node (lf 118209782145171) (lf 123709085556881) (lf 3539313) (lf 118209782145171)) (node (lf 1532079) (lf 69825498701915) (lf 1532079) (lf 1532079)) (node (lf 855785096552431766) (lf 1728691) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 84122371432581) (lf 1613893) (lf 3522871) (lf 84122371432581)) (node (lf 6789122479188201341064) (lf 1531274456545656852) (lf 3383707) (lf 6789122479188201341064)) (node (lf 16040468655) (lf 17114587355) (lf 16040468655) (lf 16040468655)) (node (lf 12685107355) (lf 1711436586065690684) (lf 12685107355) (lf 12685107355))) (node (node (lf 5704425477) (lf 180325276221448) (lf 3375445) (lf 5704425477)) (node (lf 6510092321) (lf 14564384981) (lf 138548666662936) (lf 6510092321)) (node (lf 97318457409680) (lf 9445746397716005191840) (lf 97318457409680) (lf 97318457409680)) (node (lf 139101174472891) (lf 1153061709118554334) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 30238247673863) (lf 100949364644900102929432590) (lf 3440993) (lf 30238247673863)) (node (lf 11611185285) (lf 53332555767885) (lf 123159530176596) (lf 11611185285)) (node (lf 1387141674136010772) (lf 8523735119) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 11732696719620923932718) (lf 3252619) (lf 11732696719620923932718) (lf 11732696719620923932718))))))
set_option maxRecDepth 65536 in
private def p2614025 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145620a84ab08fd 0xf6228bc16d0335 0xa941674519874e 0x81410781208a37) (w 0x58c02e817a840b 0x14761a082d2841f 0x10e228fc4bf08d1 0x148e2088521897e)) (q (w 0x14960b180b10326 0x11f4293c4b50965 0x7f408281908a53 0xff41ff84250232) (w 0xe6c1ef452b8002 0x14be28f84108a5b 0x10f41ec83930325 0x11c4204840b0982))) (q (q (w 0xe6c16144c188da 0xebc1e34531878e 0x14d615282ba8a67 0x12f229bc09305a9) (w 0x23c0044539897e 0xf9c29940898112 0xfcc1f884f48a67 0x142c1fb84f88a77)) (q (w 0x83409044f98a76 0x3a406242038406 0xebc1f583ca841b 0x14ee03682c28a17) (w 0x14f623484bf08bd 0x142a29fc4b50889 0x12fc23d454183ca 0x103c25083968a87)))) (q (q (q (w 0x12862558430881f 0x11822a2c21b0335 0x152623e8547896a 0x11a22a5c54509c1) (w 0x121424144698a86 0xd542a6c4490a87 0x154629f842e8a9f 0x13aa2a5c54b09a5)) (q (w 0x118a275c4fb0a8a 0xcd416a45538956 0xb341c883d48aab 0x15661d783c88aaf) (w 0x110a2adc1f707b1 0x58c0be455d8a42 0x158625f84988abf 0x984214847908b1))) (q (q (w 0x9f42ab45638232 0x7941e5427984f2 0x3a4108823a84fb 0x464202842a8aaf) (w 0x159615582c28857 0x14da2b3c1ef0451 0x15341144537868a 0x15ae09481208ad3)) (q (w 0x10d22b6c4b5085d 0xd5a2b7c465090a 0x121423245718a92 0x137e18084de8ae7) (w 0xd82214c4290231 0x12f22bac0eb0672 0x22c00444bd8ac2 0x1574113408b812a))))) (q (q (q (q (w 0xf0425084b68abb 0x158618283c08943 0x134a2bbc0dd06a5 0x138a2bcc4d1034e) (w 0x15e62bc81ad0366 0x15ee27983ef0a05 0x15760fb855d0321 0x89c29fc53f0965)) (q (w 0x15fe1ca817a8afb 0x1142236c4ab08d9 0x974228c47f0956 0xebc1ef458186aa) (w 0x161625483fc8b07 0x4822c3c001084a 0x115a0f0c1e103d2 0x161613080010b0a))) (q (q (w 0xd5c2c4c5290781 0x163619182cc8b17 0x113e23084b5089d 0x60a0c8c1630321) (w 0x1014201458f81fa 0x84c09781208807 0x5b428b8187030a 0x1016104819a825f)) (q (w 0x10f4238c48508e1 0xc0c03082ba8b23 0x16561d383c08b27 0xd42294c52906ad) (w 0xa9416645978a92 0x15f62be83c08b33 0x5ec2cdc551044d 0x167e14b83568b3b)))) (q (q (q (w 0x4822d0c58906a1 0x16440ca43b7876e 0x106e206841a8b23 0xa6c1aa45a3816e) (w 0x154e2a984b68b4b 0x11941e083910575 0x10d4204840b096e 0xff4000440b8862)) (q (w 0x118c15d43fd87fe 0x5ec25b83950812 0x8da1ffc40b0782 0xffa11bc1410272) (w 0x60a204c05d03a2 0x1034211443182da 0x10fe206843e8847 0x118e01d829704b9))) (q (q (w 0x10da232c05d0abd 0x161c08c4437881a 0x157e07e8430896f 0xe4c205c40b02f5) (w 0x10240e8805d0b0f 0x109621281188813 0x48222bc45704c1 0x14fc1e145a783ba)) (q (w 0xae41c883c08b53 0x118620384610966 0x120424dc49d0935 0x16b61ab838f0b57) (w 0x16be21784b50825 0x112c1c7840d093d 0x5e00b8184881b 0x105c229c49d08a5)))))) (q (q (q (q (q (w 0x113e22782bc8b63 0xd5a2d9c1a70861 0x145a2dac0b70a2a 0x151c20945b7834e) (w 0x108624e84208b73 0x2c224ec30306a1 0xaea2ddc2bb0b72 0x12ac20a45bd8b72)) (q (w 0x111e0588415888e 0xb0a2dfc3af07c1 0xb522e0c04b05f2 0x105405a45c38556) (w 0xe9c0fb857c8b8b 0x5ec1c983c08afb 0x101e203842f0966 0xb1a217c5b10169))) (q (q (w 0x168c24344b38492 0x10e425f841e8b47 0xc0c2b88592883f 0x1842054439854a) (w 0x166c0bc440b83b6 0x1214224822a8ae3 0x169a241c3570906 0x4040c3459b83c6)) (q (w 0x46c08f81ec8b4f 0x111e223822a83db 0x102a2d8c2ab0589 0x2440cd440b860e) (w 0x154c1e045c7835a 0x18418385350aa7 0xec08a45c983b6 0x8e40ad859a8b97)))) (q (q (q (w 0xc1c29a45cd8476 0x60a2e8c0570b9f 0x8122e9c3c906d2 0x7941e4823906f2) (w 0x57410245d5875e 0xe8a2ebc239047a 0x4a40c145d985c6 0x4a609683c9073a)) (q (w 0xc1c096c5530575 0xaea2a9c3a70307 0x12f41c645db860e 0x177617483a2897b) (w 0x8e409f812b02bd 0xfdc2ec45df8476 0x5b400b85b28bc3 0xac419582d2802f))) (q (q (w 0x146c29e82ba8bc7 0x179619c83e28a7b 0x13aa057c5bd015d 0xc40ce44eb80f2) (w 0xc6c1ae45bd805e 0x66c0a0810a8bcf 0x17ae01280c48bd3 0xb122f6c33506c1)) (q (w 0x44060436b86d6 0x4e411d4011818a 0x17be0f1859b0406 0x8e411e815d0405) (w 0x56c02181488be3 0x78c2cd85ef0406 0xe740c240438be2 0x17be10081208293))))) (q (q (q (q (w 0x15aa2e1c2dd0b85 0x6240b7856b8276 0x22f9c23d030a 0x5140cc44038806) (w 0xebc10c83e1028b 0x145c0a0819c8beb 0x113c12d414182da 0x112e226844a889f)) (q (w 0x67a226c1ef0331 0x50409745178272 0x5b42fa81e0825f 0x17e61fb83a28bef) (w 0x154a0acc1590999 0x8ea2a9c057054a 0x1ca2fdc0f10406 0x6622fec0070006))) (q (q (w 0xc4c16145ff805a 0x180e09f83b68c03 0x18160f381df0241 0x8ea303c0610bb5) (w 0x14f228bc2070a2e 0x54162453d854a 0x18260ea850e802b 0x182e0b680910a89)) (q (w 0xf8a1b6c39906d9 0xe661db8121042a 0xede0f285f30471 0x5a2f9c1a50c15) (w 0x6c42fc4017834e 0x4a60f481288c17 0x17c20f4c08309d5 0xca413c44eb81da)))) (q (q (q (w 0x10e076804284f3 0x2200c4010001 0x109c08c400187f6 0xfee22a82608233) (w 0x982213c45904c1 0x117413f426188b6 0x115623b82f284ff 0xd92179c47505e5)) (q (w 0x12341b244598912 0xd96245836488b7 0xe5a22ec4a3072d 0x129c1cb4475894a) (w 0x9fe25f827e872f 0x11d222ec4b508b9 0x121420c44758956 0x115624284548833))) (q (q (w 0x10721fdc4ad07f5 0x12bc000441d895e 0x116625484588003 0x100208cc4950231) (w 0x11e4213440188f2 0x11de1f585d4884f 0x3e40b38165096d 0x64a0b2c17f02f6)) (q (w 0xabc0044479887e 0x4ac30144858a76 0x8ec11c83e307ca 0x56c0ae85ee8257) (w 0x8ea244c23d0472 0x1224302815b040e 0xaa415385848917 0xffe2c383fe854f))))))) (q (q (q (q (q (q (w 0x442246c3af07c5 0x56c09041118206 0x1ec1fe415b82ba 0x2d40c7811482bb) (w 0x12560ab822a831f 0x63a251c2fb04c1 0xdd20c7c4230836 0x64a248c4270922)) (q (w 0x84427844a582d6 0x68c21844a78412 0x9de13b83ca8953 0x5720d1c1a30335) (w 0x464220415d80fe 0xf0208cc1b903fe 0x72e0e581ff8756 0x7fa220c21b0919))) (q (q (w 0x5b40d141c7838e 0x6e00d80088347 0x7fe16282750631 0x97a18cc5150169) (w 0x105405b425f88a2 0x12b60fe84288957 0x12be15582df0585 0x123225ac3e70ab1)) (q (w 0x63c11444b787ce 0x55c1aa84870896 0x17340a3859a831f 0x10e07684eb0086) (w 0xd5225fc39d030d 0x161e05b853b8a2a 0x64a12fc25f0699 0x8aa2eac4430a42)))) (q (q (q (w 0x74e0e983730b52 0xd442d4c5490575 0x17c60a383848bdf 0x12d2301c48d0b06) (w 0x92c169427784ee 0x183e19d82d28c1b 0x94a1dfc1d1077d 0xb9c1d146118512)) (q (w 0x185607085a48c27 0xe8a24ec0df0939 0xfb41d1461787e2 0x186e17786168c33) (w 0x102163c313058d 0x6fc064461d800e 0x187e0138252837f 0x188617280930aa9))) (q (q (w 0xe8a311c2ef0c31 0x94061462587de 0x11a41674627833a 0x26416a446986a2) (w 0x18ae1f585be8c53 0xe8a316c03f018d 0xa1c129462f87e6 0xacc16b863185aa)) (q (w 0x39c04780c48c67 0x16ac1ab4635807a 0x25c0624637871a 0x8c0634639807a) (w 0x14a41e1463b8182 0x18f61b483c88a53 0x171a21cc0df0871 0x51c0a2463f842e))))) (q (q (q (q (w 0x190603785a6828b 0x16da321c2ab05ad 0x42a2ffc16d0bfe 0x9e413f4645805a) (w 0x14e428f837f049a 0x9fe0f1858e84f3 0x163e076815b0469 0xf32323c3ef07c5)) (q (w 0x3d424543cd8626 0x122e04182d081eb 0xd7a324c16302f5 0x64161464b87ee) (w 0x84432340198582 0x6140b8801a8c9b 0x154058401b8312 0xc8c0fb84c08c9f))) (q (q (w 0x1276191849c8983 0x14da2b7c56f02f5 0x5ea29bc2ab05c2 0x3a4060465180c2) (w 0x195619c83e48ca7 0xde41d781e70791 0x11e623c84728793 0x179232bc44b0455)) (q (w 0x19661f883af043a 0xa1e16a828705ad 0x61232dc2df05a9 0x10b40bd465d8366) (w 0x6c40c2465f881e 0x155617185548cc3 0xb12331c1b50c25 0xb0a13ac2c304ea)))) (q (q (q (w 0x175411341ff83fe 0x17560aa82288587 0xe8a2adc3a70ab5 0xbc16a466585de) (w 0x94416c466785a6 0xb7c33342518146 0xd9c16346698556 0xe405a45318a62)) (q (w 0xf7c2f883e28073 0x19b6191855a8cd7 0x199a11ac2030469 0x15bc15e466f8736) (w 0x19ce1cd83c68ce3 0x9be13782730582 0xd52139c2b10ccd 0x37c1134675863a))) (q (q (w 0x19e612982d28cef 0x159603682e10ac9 0x19ee158833d05a9 0x189a33ec2b105a9) (w 0x55c32b4095812a 0x195e1f383a28c4f 0x61a33fc3130581 0x3ac060468180da)) (q (w 0x14c03184028d07 0x1186180846080a7 0x4820e0c1c10191 0xf2c1e38131037a) (w 0x6f6158860e8263 0x1582068c1c101a1 0xb620e0c3a703b6 0xb6a2b0c09905ca)))))) (q (q (q (q (q (w 0xdc05b42db814a 0x61e1cf8186806f 0x184a2c8c591059d 0xb8c30c460f8366) (w 0x1a1618283568c33 0x8d2343c3010a69 0x6b430d423581d2 0xa0e14183628d13)) (q (w 0xf02315c20b0c55 0x18ba345c3a70976 0xb74300468d836a 0x69c2ff468f8556) (w 0x196e155865a8bff 0x9ba1e4c3eb0791 0x1c319426f84e2 0x9de1d782768c67))) (q (q (w 0x74a07ac3f501e9 0xca413c415382a6 0x1d4002807683a7 0x1d61f38276800b) (w 0x63a03bc29103a5 0x128c15c418f81c6 0xa3c01a82a700a6 0x18c12c825b052a)) (q (w 0xbec17f826080c7 0x96622c842483a7 0xf5409381370372 0x117426183bd0a32) (w 0x146c23584710a4e 0x4de152816b010a 0x146409381b90959 0x11c429384c3077a)))) (q (q (q (w 0x49c212425b88d6 0x7f420784b1077a 0x115213bc18d0372 0xf6426182610196) (w 0xb34126845b04ee 0xff4200840304b6 0x32c1794277810e 0x130c1ea837f084e)) (q (w 0x146c238846d04b6 0x90c152813704ee 0x116c20740cb8482 0x2140c68403026f) (w 0xb341678519049e 0xaea12dc51f0a72 0x12c422f83c10196 0x32e152824304b6))) (q (q (w 0x7f40938259072d 0xef41e0818d0372 0x14e425c82cf0a32 0xae422f85730a3e) (w 0x160a065c2a50196 0x6cc1d1418d87d2 0x146a12cc2ed0373 0x4b2058c0b10a5e)) (q (w 0x2ca096c393072a 0x49407d425b8106 0x496034862c81f7 0x9de04680650181) (w 0x160a13cc28306bd 0x8442f2428387ce 0xb401882d88523 0xae625e83da854f))))) (q (q (q (q (w 0xf1a166c3e90881 0xbb426c42cf86f2 0xb9c26b42f385be 0x185a179c2f309fa) (w 0xa5c1c6439585c6 0x2c604180b0871b 0xe5e159809f05a9 0xe4e2e483930815)) (q (w 0x3221dec1a50281 0x7aa024c04905ee 0x169a064c11b023e 0x194217bc069034a) (w 0x9042c243d5839e 0x58c041819287b3 0xe9c19180ca87b7 0x110602e80b28197))) (q (q (w 0x158a22ac41b0165 0x19140cd445986e6 0xb42f5445d8332 0xc4c1558018805b) (w 0x7140e6842a88db 0x12b62a882248947 0x94a24bc42b092d 0xc8c1a644b18062)) (q (w 0x12ac11544bd852e 0x14662d1859e8987 0xff2015c02b04a5 0x170a297c425020e) (w 0x7cc2144551814a 0x21c1fe45c983f2 0x64408681788bcb 0x112c21f8437044a)))) (q (q (q (w 0x5e612182be821b 0xb322eac0e50ba9 0x50c08542cd8672 0x3ec08a40298052) (w 0x95c05940fb8226 0x44e15282bd05a2 0x50e121824d0b09 0x95e0f283f50479)) (q (w 0x4820ddc1bb081d 0x45a100c201040e 0x5fa005c00b001a 0x14aa08bc0f7039a) (w 0x116a295c16301ee 0xd9420745858806 0x5440a5842486cb 0x54613683748297))) (q (q (w 0x50a136c1af0311 0x5fa0a1c241049e 0x4da0bfc0f703ae 0xf8a09bc19307a6) (w 0xf441b241d78416 0x93e04284a48483 0x41c168801d01f5 0x620e8001010e)) (q (w 0xd5a00ec157071d 0x5a40dd40fb81ba 0x3a407884da82d3 0x5b404884048377) (w 0xdd60f1820486cb 0x4821c7c05709c1 0x34406943d1843a 0x1562022c08f008a)))))))) (q (q (q (q (q (q (q (w 0x734214408f86f2 0x84c09041c5838a 0xa6c26341cd842e 0xf4e02b84d286f3) (w 0x1e40f484a70335 0x7940a4827c83d3 0x9f612183d88293 0xf6604d80a10011)) (q (w 0x1a0a207c6050471 0x244097441d8122 0x127418185a8894b 0x60a253c2a5093b) (w 0x146a0c1c3a703aa 0x44a260c3230982 0x10f42a3841908e2 0xc04065443d8876))) (q (q (w 0x11c62a484bc8197 0x144428483030979 0x10ee21d8192898f 0x144222ac45508e5) (w 0x1162269c4f707de 0xc74326437186e2 0x4d609a83d688b3 0x182a0a6c14d0451)) (q (w 0xbc4312454985de 0x2ca2acc50d09ea 0x10f41ed40338066 0x15cc08943db8106) (w 0x10b421a851f0832 0x174041820f0227 0x16f62de80088b53 0xd5a253c061094d)))) (q (q (q (w 0x165a2f5c0e10536 0x165e2c9830301b2 0x89210bc2170341 0xbec0a1440d881a) (w 0x11e623c851a8c17 0xa6c072854f0ba9 0xb3e1d782ce81cb 0x8842398437041d)) (q (w 0x174058851b08f2 0x16ea107c08302c6 0x10e2110c30301b2 0xa942cb4439852e) (w 0x13bc344850888f3 0x16ee17783608b2f 0x19c432f82430b09 0xe242d583548b0b))) (q (q (w 0x14ae07c852a8713 0x16ae284861b09b9 0xeb428f81430b19 0x5ec3388585085a) (w 0x182c15e43ad854a 0x147c2b9858d0576 0x1616152842d086a 0x117c21f81690a55)) (q (w 0x100c22d859308ce 0xeb42c2817d01f2 0xa940b18085010e 0x5a4181853c82d3) (w 0x5a62d580610646 0x13dc0b481b509b9 0x100e28b840e82d3 0x103e15284710575))))) (q (q (q (q (w 0x137403085970606 0xbd4335416982d2 0x142c18bc31704ce 0x10fe15a83af00ea) (w 0xc7411d80d5069d 0xa5c1f0848d027e 0x151c23e8605040a 0xebc28485930606)) (q (w 0x186c152843f03ce 0x5a426e8511036a 0xf84146848c82d3 0x5a427b434f875e) (w 0x10fe1ce863c82d3 0xbc222fc1290405 0xedc0a4862f06b6 0x19720a4c4d10362))) (q (q (w 0x139c0c4c189087e 0x79427343b7836a 0xad40a483b7087f 0x117c11c41498592) (w 0x7940dd825784ae 0x6c41d182f10692 0x174a0ddc2c909a2 0x4a409083b302de)) (q (w 0x8e411e813b09ce 0x6d434680bd087e 0x5a415a81490376 0x1d418b83ca8253) (w 0x4a427b413b875e 0x4a41f984f68253 0xde07080368253 0x52607085a50a2a)))) (q (q (q (w 0x5a6094832308f1 0x6ac0ddc2f10745 0x139c0d881ba862f 0xd2405482c9056a) (w 0x5a6094816907e6 0x2ca0ddc05d07b5 0x11cc232841b021e 0x58c28d81130b22)) (q (w 0xece02e82a50106 0x10421dbc4550a35 0x43c21580b3026e 0x7f40ca846501ee) (w 0x6ec21e811303f6 0x174152808302c6 0x56a087c4ef0766 0x3b4244823b03be))) (q (q (w 0x3c420141378412 0x6ee1db80790412 0x5640b382410715 0xa9407a814304aa) (w 0x5fc2478151064e 0xb4413583fb084e 0x147c24d82bd0576 0x104420b856d0a8e)) (q (w 0xee415280b30826 0xc9c194805d0076 0xb2c13e844e81eb 0xc9c07a808100fa) (w 0xbc401d81bb0652 0x2a415282c9056a 0x43c0d583a300ba 0x6c4317407d87e6)))))) (q (q (q (q (q (w 0x43e27280f585e2 0x6c40f280f104ad 0xb2415a810f09ce 0x5a403e83f30152) (w 0x8dc22e407d8252 0x3dc08c410f8332 0x64c2d48465020a 0x58c21e8113032a)) (q (w 0x46602e81138106 0x1d40a8c2f504d1 0x59e1d781598796 0x119c21b817f02c9) (w 0x8842c981330102 0xd3c0b381c30c0a 0x13c41e48205091a 0x46402e83f3054a))) (q (q (w 0x2a416482b5062e 0x4a41a4807d07e6 0x13a40f286608103 0x54208cc39d075e) (w 0xf24102848d069e 0x3d427480750a16 0x1164058407587e6 0x14274811901b2)) (q (w 0xad402b807503ca 0x1f409480a90592 0x138a002c0810692 0x1403a81e5062e) (w 0x4a405482c9056a 0x2041a4807d07e6 0x17403e8112800b 0xa4427640758252)))) (q (q (q (w 0x2061d783f30356 0xebc04082910ab1 0xb2415a80750a22 0x1f41f981290152) (w 0xa442724075800a 0x11da040c3af07e6 0x15041d180f506b6 0xad428880810362)) (q (w 0xfcc09480a90592 0x13dc03a800500fa 0x7340f0855e800b 0x784047839880eb) (w 0xd7a03ec48d043a 0x41c2c8408181e2 0x8541e84087810e 0x151c2298062811f))) (q (q (w 0x9342c6846b08de 0xeb402982b703a6 0x58c04384c1010a 0x1372029c2a50646) (w 0x6b41d140638b2e 0x2c61c285be810f 0x3d60d680910189 0x41e071803b0b0d)) (q (w 0x13ba089c4390009 0x1426e820f059a 0x2c61a780b08233 0xbe421a85730a69) (w 0x165c0b1813107aa 0x1405881190253 0x142432c8509075e 0x2dc20a82228233))))) (q (q (q (q (w 0x13740e7803b01ae 0x12dc0f781470252 0x55c08c831d0506 0x144403083af000a) (w 0x45c2b141138226 0x1203bc43700ee 0x4660898509094e 0x4a601d80d70985)) (q (w 0x140ab84dd039e 0x165c0b183d482a3 0x73c0fb84ac82cb 0x5440ab859702ca) (w 0x44c00281190692 0x10e4286411380c2 0x4661f383f1000a 0x12640f981f900ed))) (q (q (w 0x1de1c682b9093e 0xc8c14b810709b9 0xc8c0ab8076820f 0x17242064077852e) (w 0x4420a8c4270922 0x734219819f0842 0x54409180f7022e 0x14c27781ad0122)) (q (w 0xe041bf8427038a 0xbfc17d810700ee 0x55c1dc8297081e 0x4641f88509000a) (w 0x14e273811300c2 0x45203bc54f0455 0x12b40bd4035806a 0xbda07bc16303ee)))) (q (q (q (w 0xb74236410782da 0x44e183812c8223 0xd92022c0070089 0x62c0f441158352) (w 0x4661f885dc822f 0x45a022c2670089 0xec12d4117879e 0x4b618183568247)) (q (w 0x1cc0e680470335 0x10c400b818501fa 0x1172039c16d034e 0x69c1f385f50436) (w 0x14c288815182da 0x59e18e807c82cb 0x1f20b4c2a50bdd 0xbe4057417f8672))) (q (q (w 0x123406b81470262 0x20c1db831d0506 0xf9c1d782a50076 0x4b2057c00509de) (w 0x37c11584490a86 0x4ec0ab82970386 0x13740d986230a12 0x2bc00283e7056a)) (q (w 0x2be02981650a22 0x2a403981c30251 0x13bc00282b502ae 0x122c0a182bc80e7) (w 0x151c290851f049e 0xedc2098411064e 0x1cc0fb80830246 0x1ce00282a50076))))))) (q (q (q (q (q (q (w 0x13742e3863f00e9 0x1cc0bb857902da 0x1d424e84ec80eb 0x18a03ac005054a) (w 0x18e03a834900e6 0x7dc26380df0ad1 0x1d60028157079e 0x1992031c0630a12)) (q (w 0x18c1f884dd0366 0x6cc30d406380e6 0x14c03180ae80e7 0x2be0e780f680c7) (w 0x7d412684970705 0xe3400e812703e2 0x126c11582290b32 0x11ec240844b0a3e))) (q (q (w 0xa5c0ab8355090e 0x3e607c817c803b 0x18c093c05709b9 0x6b402584a48277) (w 0x50e09d806300a6 0xe340fa84930705 0x147c24d82290002 0x11ec240844b0846)) (q (w 0x741ab8321090e 0x17c02880df0606 0xa94278829702ae 0x13ba000c177000a) (w 0x50c284800100ea 0x18a000c06300a6 0xf9c0b3405187a6 0x7606f801c80bf)))) (q (q (q (w 0x140a8805100be 0x14600083cf00a6 0x7202fc3e700f9 0xc742778005079e) (w 0x6cc0c485f700be 0x14c031804b00a2 0x6284800107ce 0x14c00080730275)) (q (w 0xc34197835e8003 0x76105834e800b 0x168a028c1ab0231 0x91413440538076) (w 0x2d2039c2ad00c7 0x55c03b40758a76 0x16bc3244077852e 0x4ee14c84cc80fb))) (q (q (w 0x9a20a1c2ed0d19 0x10bc12e415186ee 0x59e18a826882cb 0x21a0bec04700e1) (w 0x6ac1d1418985da 0x6a61cd867e8327 0x6ee17483130a61 0xf341e583670351)) (q (w 0x19cc33f41a98626 0x716189806302a2 0x13720d4c2e90351 0x7e40a641cd81b2) (w 0x74e0d2812e829b 0x193a042c0850bc9 0x6ac31241e98106 0x16cc1b484b483f3))))) (q (q (q (q (w 0xb9c32b41fb8bee 0x83e0d585f88417 0x18c160421585c6 0x8860d58404843b) (w 0x14ba111c57f0575 0xbf422b4105820a 0xe1c1df423787fa 0x10dc29c84bb07ae)) (q (w 0x58c0bd80f7085a 0xcd432d40f7874e 0x672120c09302f7 0x15bc303424582da) (w 0xfa4301424d80c2 0x99413382a0849f 0xc341af80ef06ba 0xc601881a081df))) (q (q (w 0x6ac08c80010a01 0x96e0d585d884ab 0x14412a83f509fa 0x956000850680a3) (w 0xfd412d405180a2 0xa04134405180a2 0x9761fa866284b7 0xc62077c32b01dd)) (q (w 0x47c0af426b8076 0xea41b8411d823a 0xc140e583c102bf 0x57e1d5815e8397) (w 0x4ba13ec1d10449 0x2d405b80790096 0xd0419d8268816b 0xa461f380b08507)))) (q (q (q (w 0xaea0c6c3330319 0xa5c34242998552 0xade18e860c855b 0x170a15cc28104a5) (w 0x3c42f642bd8666 0xb36138835e8597 0x4a2168c3b50cd5 0xc2c1af412980aa)) (q (w 0xbde17182d285eb 0x136026805b0801 0x110202dc1b10bc1 0x15ac11e42fb8076) (w 0x3ac02242398472 0xcc43334045866e 0xbf61958666847b 0xbfe03280690011))) (q (q (w 0x144a126c1db0499 0x1d2186c0010602 0xfdc2ee40758076 0xc6606c8518862b) (w 0x9f2193c1d10ae1 0xc4412d427d82ae 0xc2e1af83610616 0xa26144828d05b1)) (q (w 0x8aa146c1c90209 0x19f2194c1d501b6 0xcf403143378656 0x106401d80b680c7) (w 0x9ec1eb40b780ae 0x7c29c82370ab6 0xc24221800d009e 0x89c193859d0586)))))) (q (q (q (q (q (w 0xe9c0b1855d0afa 0x9a2006c1d503ee 0xb4200fc29f053a 0xa0416c404f84ce) (w 0xcc413c835d0172 0x9ee2ef83e0846f 0x14f2001c00300e1 0xc040b440718646)) (q (w 0xc042c4834c82d3 0x14e029859e853b 0xd0c031429f81b2 0x886052822080c7) (w 0xb462e885b90245 0x6f60de827304a5 0xa14140852d0a39 0xb7c15582d284e7))) (q (q (w 0xc9e14d85768613 0xd32127c333049d 0x672147c325051e 0x52192c175013e) (w 0xc742c0401580d6 0xcf616b82d50496 0x19a432d80470011 0xe0038002808f)) (q (w 0x160a01cc0e10071 0xebc1f18131028e 0x6402384ae81c3 0x164a0a3c2ab05be) (w 0x121c21b80610afe 0x8a21adc47d0a8e 0x24c106436583ee 0xa1c30f82d6841b)))) (q (q (q (w 0xec2e2849486cf 0x166c07e84a886d3 0x426c42018402 0x184089437189ae) (w 0xa9412641138816 0x5560aa8328849b 0x3c40f283f504ad 0x3ac17780f483cb)) (q (w 0x89429f859481eb 0x72112c1f703aa 0xfcc331401d87d6 0xca619a855084af) (w 0x6a20ddc3f10375 0xac417e41a987e2 0x9ce1a0827285fb 0x7ea100c2070401))) (q (q (w 0xb9411b41fb87ce 0x44e0ed8112840f 0x8de19a82cd0bd9 0xe6c131866f0cf1) (w 0xdfe0dc84e68683 0x51a17ac32f05e9 0x9cc1b0432f866a 0xd7c13883608703)) (q (w 0xd7e2dc82fa84e3 0x4a60ab81cf0251 0x1b400a8013030d 0x4e0098008802b) (w 0x8920a2c14508b9 0x189c2434187860e 0xc14241422586ae 0x19da1b0c0df03aa))))) (q (q (q (q (w 0x1fc019438383ee 0xae145802a8067 0x1fe09280890181 0x9a2060c59b09cd) (w 0x1a0211ec2fd047a 0x5a2145c16d034a 0x6c2d841698646 0x94011819e8037)) (q (w 0x125405b84488047 0xfc417180ee816f 0xe16000850481df 0x592107c2e9041d) (w 0xcf403c8075056e 0x143a0b2c2970076 0xb0215bc0010d0e 0xda2160c2ab05be))) (q (q (w 0x3da19ec0d703aa 0xe1427f40f783ee 0xbbc16685ba86d3 0x4360b1810c859b) (w 0x139a1c2c6390011 0x764146401b8036 0x2401080ce851b 0x441068277037e)) (q (w 0x1732008c0e90126 0xa1a1bac5d706ea 0xa5c1b0438780f2 0x1fa1c5c15706c3) (w 0xf9c070407f81ce 0x39e18e830881c3 0x562168c05705a1 0x59a0acc3af07ce)))) (q (q (q (w 0x148c17d4167861e 0x1094082815d032a 0x3c411b419582c6 0xdc28a85ea846f) (w 0x3de0e880f6806f 0xf7c13182850bcd 0x2b2131c04f0cd6 0x27416a407d80fa)) (q (w 0x28c00440ad8566 0x173c28740a3813a 0x6c427342b38002 0xb8c18583088363) (w 0x13e196804e8613 0x51a12cc25909cd 0x9242d8414780c6 0xa4c190834c8493))) (q (q (w 0xc2e04986528527 0x139a0dcc3ed0371 0xcec0de430f8b6e 0x5c427341bd84ce) (w 0x2560d6809482e3 0x139a00bc01709cd 0x6cc27341af835e 0x6160c284e68367)) (q (w 0x139a0d3c1a709cd 0x78c27341dd83ba 0x1b603684e683c7 0x139a032c06509cd) (w 0x604273406980d2 0x1be03784e68303 0x139a0d2c1a509cd 0x5dc0f5416d82da))))))))) (q (q (q (q (q (q (q (q (w 0x5be0b784e683d7 0x139a07ec0fd09cd 0x5dc0db41018202 0xcb62d984e6836f) (w 0x139a097c12f09cd 0x784273433b8be6 0x5060a084e683c3 0x139a1c6c5a709cd)) (q (w 0x68c2734399890a 0x10e02184e68347 0x139a1cec5ff09cd 0x159427343a98c1e) (w 0x9de13b84e6875b 0x139a092c12509cd 0x41c27343b3877a 0x3260bb80c8820f))) (q (q (w 0x139a08ac11509cd 0x17c273417f82fe 0x2d605a84e680bf 0x5f20fdc1fb09cd) (w 0x9b4273417d82ee 0x16e02d84e684db 0x139a100c20109cd 0x5dc00141e583ca)) (q (w 0x5de32084e68007 0x139a1dac54909cd 0x12fc2734245848a 0x5600a84e6876f) (w 0x139a145c28b09cd 0x74c27342ff85fe 0x4600884e683a7 0x139a1bac37509cd)))) (q (q (q (w 0x9fc273407f80fe 0x6e60dc84e684ff 0x42a02cc05901f1 0x1402016c19d005a) (w 0xaac10e40f984aa 0xd420042dd85ba 0x7541e04035820a 0xef603584b2820b)) (q (w 0x143a1dfc61105a5 0xccc1c043c98002 0xdd60d783748703 0x88e2b685470445) (w 0xb0e0b181cf0585 0x101a13dc3b704f5 0x3ea1dbc1db060a 0xbc01843cd8536))) (q (q (w 0xc60d381fa805f 0x78409080fd0659 0x188207ec1a70282 0xc1c08241218736) (w 0x178c17e8252820b 0xd0412d41e185c6 0x7ee1cd82d306ba 0x782129c3930791)) (q (w 0x3c413c41e184ce 0x96e17483f50626 0x96c26e825d01f1 0x1e41af82ba84bb) (w 0xbe417b82d90546 0x3c4165864b0502 0x141c02e82e30662 0x1404000825d07ea))))) (q (q (q (q (w 0x18426b425b84b6 0xba40e2425d80aa 0x71612d826507ea 0x464174822f05e9) (w 0x71413483b10796 0x716189825b07ea 0xb8c077823704d1 0x1402117c25b07ea)) (q (w 0x8bc12a4237838a 0x8de02d822f846e 0x79201ac0350851 0xd20f2c22f0362) (w 0xf2a01ac1f503e2 0x2c61d780b10192 0x148429c81350321 0x42410b40c983fa))) (q (q (w 0x17041e040a7814e 0x65c29682d48213 0xfb417186190666 0x65c14485f0826b) (w 0x4d61718619026a 0x10fc10083f3021d 0x8ea087c1a702da 0x562076c15b01da)) (q (w 0x12dc08d811f03d6 0x46e1f38291069e 0x61208fc0690615 0x8040d14159873e) (w 0x65e04c83b28323 0x3cc13b81250709 0x122079c2e7035e 0x440678235023a)))) (q (q (q (w 0xe7c158827f0406 0x25c062802106ce 0x3a40d782770012 0xb9c08f80f305ce) (w 0xb5a008c507035e 0x25c061802702b2 0x9e0d781848043 0xe8431d8013018d)) (q (w 0x9c0b781710472 0x4e13681af01d2 0x72a013c1af0aad 0x12618283c30526) (w 0x2fc067861d037d 0xf9419f81010112 0x56c09f813d04f6 0x30410280270462))) (q (q (w 0x4c0ee81e3035e 0xc8c2c48326804f 0x140c2648305074e 0x143c0e1801104b2) (w 0x96427f4089887e 0xed428440898112 0xa740658378812f 0x11a2061c3a70646)) (q (w 0x3c2128321010a 0xeac0af8373056e 0x162c294854708c2 0xf3414d80dd08fa) (w 0xc0406184f1099e 0x4404482a5012e 0xed421f850f0386 0x4c0608133004e)))))) (q (q (q (q (q (w 0x102007c1af0086 0x1fc31d80c7002a 0x8cc0d782ed002b 0xa72013c00f0026) (w 0xe9c0e18501052e 0x10fc28780110646 0x87c2698013004e 0x4541da8509001e)) (q (w 0x32c08a84ee801f 0x1b407c850f0a02 0x1424008800f0592 0x3ec2664013876a) (w 0xdfc05e83750276 0x142400984d30a22 0xacc2a3847d076a 0x3e4280850f060e))) (q (q (w 0xb24007804b00da 0x4aa007c21f0022 0x44c007401187de 0xfdc1f7850c8027) (w 0xb9c0468632804f 0x141c12b850e8083 0x832009c0130792 0xb9c0da809306ce)) (q (w 0x50c28740438556 0x1402042c0130a02 0x42432440138026 0x141a044c56d0a4e) (w 0x12e42a184bd0086 0x21400781c1060a 0xc54284400f8026 0x144400981b5001e)))) (q (q (q (w 0x6d400982ed0c4a 0x4e1db847c801f 0x8ac0f9814f0855 0x10e0a684a3044e) (w 0x69c1f681450ca9 0x37c26d821b02da 0x672042c0d70676 0x694048816d004a)) (q (w 0x24e1528182811b 0x74a046c08d01e9 0x236048808d05fe 0xfc06f80db0995) (w 0x69406a8069017e 0x74a01fc091011a 0x24c28740698122 0xb9c27f83690a0a))) (q (q (w 0x1b403280090c6a 0x36c26580690096 0x2340d280850a1a 0x137201fc0df007e) (w 0x13a01fc03f01ae 0xd0c128404f87da 0x1a60b483c880cb 0xf22042c2ef0371)) (q (w 0xfa40bf408d8aa6 0x25e16883c88127 0x100205ec1d10af9 0x13da026c04d0532) (w 0x30626e80bf801e 0x12c40cf83dd0745 0x26431481ad05ae 0xa9c08540c3850e))))) (q (q (q (q (w 0x6740cd821907ba 0x21e04c81ad010e 0xe7c15780950011 0x7b40858198812b) (w 0x31e3188642818b 0xdaa065c24b01cd 0x256036828b012a 0xc92063c2ab018d)) (q (w 0x27e0ba809f0bd2 0x13ca04ac1070129 0x91c1b640cf83ca 0xefa06ec37b01fe) (w 0xf8c1f2839b0cde 0x3a6108834501cf 0x3ce1f48381049d 0xbec2e5807b0519))) (q (q (w 0x3ec0ae814a81f7 0xe0413440fb85f6 0x2c0bc40ff84e2 0xa24127400b806a) (w 0xfc1144035831a 0x744086410184fa 0xf14010801a8213 0x6e17083ad00da)) (q (w 0x222010c09d0011 0x1ac004409d874a 0xb84036827480d7 0x10c130410d8556) (w 0x10e18f82950696 0xe22070c34501c1 0xc063411386de 0x51c160400382fa)))) (q (q (q (w 0x31c1818500818f 0xe7c061411585f2 0x21e1738099010e 0xb7c25780190005) (w 0x7ec33540038556 0x13c199835d04e6 0x1c04f401987da 0x661718018800f)) (q (w 0x4c204fc0030a01 0xe7c15c802f014e 0xd7416a82d90736 0xfc41718335014a) (w 0xbe2878395036e 0xc1c284821f05f2 0x27e08a82f9013e 0x1402053c0c709fd))) (q (q (w 0xf1a053c0a7065e 0x81c13483770242 0xe541f880c381de 0xbe428483070a1e) (w 0x45417c809f014e 0x29e08a8508813f 0xb72077c4df09ad 0x20208ac32b0662)) (q (w 0x29c17c83f705c6 0x13ca040c0a7066a 0xbc17c8003060e 0xbe4053809f0102) (w 0xc0c06384f28007 0x3c04f84f505f2 0xcbc279402f8006 0xe52040c2f9060e))))))) (q (q (q (q (q (q (w 0x20428784f90186 0xbc00782f90692 0x1922001c09f0006 0x73c05b402f8942) (w 0x76c02a807c8103 0xafc121804c80fb 0x10d406485730852 0x652026c05d085a)) (q (w 0x32402c82bb0552 0x104c208856d0a8e 0x3ea04fc16300ba 0x119402c852b083e) (w 0xbec019807b009a 0x7640e48163013e 0xce1d3805d07fe 0xb6c1cf80290341))) (q (q (w 0x59c10e40298056 0x13615582870cf6 0xd5a014c02901a5 0x344014405986b6) (w 0xe5c04c833701d6 0xcd42b0802b05ca 0xa3c22280428053 0xd6c111805906a2)) (q (w 0xae03080df039e 0xec26b825d0631 0x17414f404389ae 0x27e16f807b8086) (w 0x8840d581730b1d 0xffc27781c30412 0x13dc28784cd0066 0x27c26e40a780ba)))) (q (q (q (w 0x27e00182e30a12 0x17427b80e30a31 0x16fa05bc03b0a02 0x121c1be844b0ace) (w 0x82061c3570c6e 0x32c1a640218cd2 0x106c229848708c6 0x22064c297082e)) (q (w 0x59c03180ad00ca 0x12c12482c5095e 0x32402680790166 0x18e03d82ab0076) (w 0xc7423184510699 0xa5c321865b0496 0x97c18e802080f7 0x12c12482c5047e))) (q (q (w 0x32403d80790166 0x8615582970076 0x16d407180a70a21 0xec021805d006e) (w 0x3a201bc29700c6 0x8401b80b707de 0x8604f800309ba 0x9240ed804b005d)) (q (w 0x13ec1d385550146 0x2ac21d40378556 0x2f40fb802f0112 0x14440e88163074e) (w 0x1402017c2ab006e 0x11a01bc4f70812 0x10e0888313022a 0x17615585090c02))))) (q (q (q (q (w 0xc2403c80d500f9 0x9a2031c3f70cb6 0x1ee19881150622 0xec001802f00c6) (w 0xbc19484ee805f 0x174287850903c2 0xbe26e8021013e 0x1760c58237036d)) (q (w 0x85427b80d70101 0x185c02e850109de 0x27c010802f0a12 0x140401984ee80bb) (w 0xdc1fb81930a22 0xc284805d0a1e 0x13740178021013e 0x860108508805f))) (q (q (w 0x4d40db822d01fd 0xccc1f680e70bb2 0x27c0178021037a 0x37c1c382c28043) (w 0xaac17380c702ce 0xe9c0448444805f 0xbc287827d03a2 0xaac173851103ee)) (q (w 0x62402683f8805f 0xb9c01784ef0132 0x1402017c0bf001e 0x162015c5110056) (w 0x2fa019c0df039e 0xae284802f0056 0x7dc0e881090d15 0x140403080ae805f)))) (q (q (q (w 0x2fc0ab85110482 0xa427740378042 0xc010802b006e 0x140414b80328053) (w 0xae05f85370a12 0xce07980b90069 0xccc15e80b90611 0xe94131403587da)) (q (w 0x9f422285270782 0x143c01a84f703a2 0x39c30981ef0066 0xb9c015833307da) (w 0x840018029001e 0xe428a86148007 0xa6033806a8043 0xe9c0ed83050b15))) (q (q (w 0x13ba015c2970a1e 0x13ba019c0c10106 0x144201ac0c103d2 0x73c03b402b8056) (w 0x52426640378646 0x13dc1f981ab026e 0x106c0f484ef006e 0x13741aa8055090e)) (q (w 0xc2838323052e 0xac2848511039a 0x1da015c509039a 0x73c00185070646) (w 0x37c288800f09ee 0xac284800f09ee 0x121c33a86468057 0x154292841b03de)))))) (q (q (q (q (q (w 0xebc26e8033006a 0xce2778297043e 0x20c29281ef0235 0x13bc01984dd00aa) (w 0x14ca019c0030a0e 0xc740b3837d0226 0x75c00e862b05e2 0x761d783e703f2)) (q (w 0x86c058834f02cd 0x741f3800301f2 0xac0198003052e 0x59c0a88532803b) (w 0x1354326833f068e 0x7406c80df06e2 0x7601583af0006 0x23c06182f9059d))) (q (q (w 0x30414b811b02ae 0xac00780a907ce 0x37c27b402b803a 0x142400e800f0056) (w 0xae0018506803b 0x15418280130b3d 0x740e684dd0a1e 0xc1406f82248027)) (q (w 0x2a428780c103b6 0x142400e8013052e 0x2a40e281b68027 0xac1e480cf0232) (w 0x48a00ec0130a1e 0x13bc32484350832 0x740ed802b00aa 0x143c02884f6803b)))) (q (q (q (w 0x104c08b82fa8067 0x934111851102c2 0x1542808307011a 0xcc0d5820f03b6) (w 0x4c00e802b09ee 0xae094801d8182 0x9e4137801f0541 0x6ec05d800506c6)) (q (w 0x3e417783130232 0x143c1f8800309ba 0x3dc066800c800b 0x274222400d805e) (w 0xa140aa852d07be 0xb3400f8269099a 0xfb402783390aea 0x13bc075800d0a22))) (q (q (w 0x140417481cf09ba 0x74009800504a6 0x16001802b0a0e 0x67406d81610b39) (w 0x8c01284cd03de 0x2440258029007a 0x13740d6841d01ea 0x94c28082e9039e)) (q (w 0x4c00280030a0e 0x111a001c02b003a 0xd4a002c1c30096 0x83c277400d8a9a) (w 0x3b2009c50909ee 0x13ac0ef81e70406 0x7e11e8008803b 0x8e16380730c01))))) (q (q (q (q (w 0xc1d481b30035 0x114011401b8a1e 0x1332011c3bd0732 0xc8c0fb80e500fe) (w 0xbb404a40258006 0x9427780298006 0xc03682ed0366 0x6cc32b8510804b)) (q (w 0xc283802505da 0xbac1898022804b 0xc03680250a12 0x2a4287801b0182) (w 0xaac06c81648037 0x9603782488047 0x1372015c0430d1d 0xb7c011402f8036))) (q (q (w 0x8c01585088047 0x6a2011c50f005e 0xc0dd81190302 0x6c41f9801c8057) (w 0x63c01084f7099a 0xc14b803b0106 0xd5428a80b4803b 0x7427781a7039a)) (q (w 0xc01d8323052e 0x141c017801b0a12 0x76287802b0046 0x20c03a831d00bd) (w 0xc414b84ef039a 0xbc00e85110a12 0x8c283850f0056 0x43a00dc0030036)))) (q (q (q (w 0xc012401d8006 0x13841fc837e8043 0xa0c33440238006 0xc020810d0012) (w 0xc740068494804b 0x7fc02381d5060a 0xfe2006c2ab0772 0xdfc020810d003e)) (q (w 0x6c1dc83cf09ba 0x30410f82ab0042 0xa5c006401f8006 0x6f401284db01be) (w 0x8400d83b90046 0x3600f80c1043e 0x1ec33480ad0011 0x141c010800d03c2))) (q (q (w 0x592006c2b505e6 0xaac0548509039a 0x28c0bd401f85be 0x3416f8021003e) (w 0x18241c1400d8a0e 0xee433684c50896 0x6cc0758014803f 0x137400f806d0a12)) (q (w 0x56001800d0036 0x5600a82ed09b9 0x6c00fc0830679 0x142200ac00d002a) (w 0x6cc0ab862306c2 0x5400d84dd0a22 0x6c006801f0006 0x86060801589de)))))))) (q (q (q (q (q (q (w 0x20c0e6826b0559 0x3400d80210152 0x14240d88314801b 0xc00a800d09ee) (w 0xe74004400d89de 0x861c5801a802b 0x52011c3d90321 0x5b410d85450136)) (q (w 0x13da00ac003034e 0x5b40bb80210046 0x86001800d034e 0x172c08081030899) (w 0x105c20c84210892 0xfc26e803b016a 0xa40d3816d02ae 0x4c001800d0036))) (q (q (w 0x36006818b0042 0xa5c09640138a02 0x55c11484490a86 0x30a00dc01303ee) (w 0xa5c1f380e105f2 0x82c288402189c2 0x6c0ab80210366 0x4c28783c90a0e)) (q (w 0x116c23a401b8006 0x2c215816b0552 0x8a40e383bb03ea 0x108c2a38527092a) (w 0x121c23e847f0896 0x55c14b83570b5a 0x4c00d830102a6 0x19bc335400b81be)))) (q (q (q (w 0x30200dc34500ca 0x14a005c4ef0016 0x2a409381cd0606 0x612005c00b0026) (w 0xc0d840218006 0x96001816c8047 0x4ba014c003061d 0xc00b402b8006)) (q (w 0xbe0018140802f 0xe72018c0030719 0xc1d440338006 0xde0018106806b) (w 0x16a01cc0030125 0xc100403d8006 0x10e00182448083 0x692022c00304fd))) (q (q (w 0xc0d340478006 0x1460018084809b 0x3f2029c0030365 0xc0c840558006) (w 0xfe001803e80b3 0xe52001c003032d 0x2c284405380a6 0xd61fc803480b7)) (q (w 0x16c287805309b9 0xec255836480a7 0x55c280805701ae 0x13da01dc053001a) (w 0x16c01d850f03ca 0x340c385008077 0x13da01dc1570076 0xee01d805b007a))))) (q (q (q (q (w 0x143a01ec157030d 0x14e006803b01f2 0x14c006803d0a01 0x25c280403d8182) (w 0xec0068507007a 0x374004403b8a22 0x2b404782630636 0xccc07380390036)) (q (w 0xec1f6804f0032 0x6602d82e3001a 0x142401d805109b9 0x7c283400b8016) (w 0x2c00c80390a1e 0x42005c05b0076 0xce4011821101e2 0x16c01d800b09ee))) (q (q (w 0xe44082400b89de 0x462a385270bb6 0xdc02385bd0ac1 0xd200cc00b004a) (w 0x84c02a401b810e 0x17f200fc00b0052 0x42c00f801b001a 0x2940158043005e)) (q (w 0x6e005804d043e 0x7e01785fd0215 0x34052802b0086 0xb2011c00b009a) (w 0x22c001801906b2 0x8c0058025006e 0x1c00d82e30bb2 0x82001c00b009a)))) (q (q (q (w 0xaa003c04b0386 0x94006819d003e 0x168200cc00b009a 0xc8c0348301000e) (w 0xf241d3800b004a 0x18fc075802c800f 0x6e01b82ef0116 0xc200fc0c5002d)) (q (w 0x1e41ec8017000a 0xc28340058032 0x134012801a8007 0x142426e80198016) (w 0xc009804d000e 0x12003c00b007e 0x9400380058152 0x2c0268157007e))) (q (q (w 0xd5c008847c800f 0x22c01582970096 0x2c026803f006e 0xc00983c90602) (w 0x86c050801e8023 0x62c270854b002a 0x2c026821f004a 0x1c00180130002)) (q (w 0x6400885088003 0x55c02680050002 0x60058025007e 0x884283400389ee) (w 0x1600580250006 0x140426d80ef00e1 0x1400e8079001a 0x24018804b001e)))))) (q (q (q (w 0x10401980590136 0x2c02680250006 0x1c0468012800f 0x2400b81c3000a) (w 0x10401980590136 0x17ea003c00b0006 0x114003800987ee 0x1340cc810b0272)) (q (w 0xc0208033004a 0x3418b40078016 0xb24001800f0016 0x70c0244011800a) (w 0xf6423e84b9002e 0xe3c15d85470ae6 0xfbc2bd830d054a 0x1640008011004e))) (q (w 0x1340cc810b0266 0x143c0208033004a 0xc005800f003a 0x24003800d000a) (w 0xcc0cc810b0272 0x1340018041008a 0xb004a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2614025 : (runProg 5 (evenMask 217) (s2614025,get4 s2614025 0) p2614025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h51 h58 h59 h64 h78 h79 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3954 u51 51) u78 78) u115 115)
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u124 := (R (R (R Z4151 u51 51) u60 60) u115 115)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u20 := (R (R (R Z4027 u51 51) u84 84) u115 115)
  have u36 := (R (R (R Z4107 u51 51) u100 100) u115 115)
  have u56 := (R (R (R Z4150 u51 51) u115 115) u120 120)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1580,Z3325,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z521,(R u101 Z1985 101),Z3761,Z521⟩,⟨(R u114 Z929 114),Z2341,(R (R Z4117 u51 51) u115 115),(R u114 Z929 114)⟩,⟨Z1326,(R u56 Z2815 56),Z1326,Z1326⟩⟩,⟨⟨(R u65 Z115 65),Z1609,Z3512,(R u65 Z115 65)⟩,⟨(R u79 Z555 79),(R (R Z2060 u100 100) u120 120),Z3833,(R u79 Z555 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1393 u123 123),(R u124 (R u116 Z3095 116) 124),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u36 Z1723 36),Z3610,(R (R Z190 u84 84) u100 100)⟩,⟨Z614,(R Z2164 u122 122),Z3883,Z614⟩,⟨(R u85 Z1166 85),Z2425,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u85 Z1487 85),(R (R Z3181 u58 58) u64 64),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u14 Z478 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3708,(R u14 Z478 14)⟩,⟨Z795,Z2253,Z3939,Z795⟩,⟨Z1235,Z2486,Z1235,Z1235⟩,⟨Z1533,(R Z3259 u123 123),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1585 79),Z3333,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z539 79),(R u101 Z1996 101),Z3769,(R u79 Z539 79)⟩,⟨Z979,(R u14 Z2349 14),(R (R Z4134 u51 51) u115 115),Z979⟩,⟨(R Z1340 u122 122),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1631 u28 28) u64 64),Z3524,(R u65 Z126 65)⟩,⟨Z565,(R u57 Z2074 57),Z3854,Z565⟩,⟨(R u85 Z1103 85),Z2399,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1426,(R u57 Z3111 57),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z450 65),(R u114 Z1758 114),Z3618,(R u65 Z450 65)⟩,⟨(R (R Z669 u69 69) u78 78),Z2170,Z3907,(R (R Z669 u69 69) u78 78)⟩,⟨Z1180,Z2435,Z1180,Z1180⟩,⟨Z1507,(R Z3206 u122 122),Z1507,Z1507⟩⟩,⟨⟨Z499,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3716,Z499⟩,⟨(R u79 Z809 79),(R u124 Z2261 124),Z4049,(R u79 Z809 79)⟩,⟨(R u57 Z1248 57),(R u116 (R u114 Z2580 114) 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1544,Z3293,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u79 Z1589 79),Z3432,(R u65 Z63 65)⟩,⟨(R u79 Z544 79),(R u56 (R u36 Z2017 36) 56),Z3816,(R u79 Z544 79)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2366,(R (R Z4153 u51 51) u115 115),(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u57 Z2924 57),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1646,Z3566,(R u65 Z130 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R u121 Z2102 121),Z3873,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1111 85),Z2413,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u124 Z1433 124),(R u121 Z3137 121),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R u14 Z466 14),Z1809,Z3654,(R u14 Z466 14)⟩,⟨(R u79 Z772 79),(R (R Z2194 u44 44) u59 59),Z3923,(R u79 Z772 79)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z2458 u44 44) u64 64),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1513,Z3225,Z1513,Z1513⟩⟩,⟨⟨(R Z506 u78 78),(R u101 Z1933 101),Z3722,(R Z506 u78 78)⟩,⟨(R u79 Z813 79),(R Z2271 u100 100),Z4064,(R u79 Z813 79)⟩,⟨(R u121 Z1271 121),(R u56 Z2767 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1554,(R u124 Z3302 124),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1597,Z3437,(R u65 Z70 65)⟩,⟨Z548,(R u36 Z2029 36),Z3826,Z548⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2379 u78 78),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1389 u123 123),(R u121 Z2939 121),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u36 Z159 36),Z1655,Z3572,(R u36 Z159 36)⟩,⟨Z597,(R (R Z2138 u44 44) u58 58),Z3878,Z597⟩,⟨(R u85 Z1156 85),(R u79 Z2418 79),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u21 Z1449 21),Z3158,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z473,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3668,Z473⟩,⟨(R u14 Z790 14),(R Z2221 u123 123),Z3930,(R u14 Z790 14)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z2471,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z1518,(R (R Z3234 u59 59) u64 64),Z1518,Z1518⟩⟩,⟨⟨Z512,(R u37 Z1971 37),Z3756,Z512⟩,⟨(R u20 Z897 20),Z2329,Z4077,(R u20 Z897 20)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u114 Z2797 114),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1562,(R Z3314 u120 120),Z1562,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u79 Z1582 79),Z3327,(R u65 Z19 65)⟩,⟨Z522,(R u101 Z1986 101),Z3762,Z522⟩,⟨Z936,(R u14 Z2342 14),Z4123,Z936⟩,⟨(R Z1336 u122 122),(R (R Z2832 u51 51) u53 53),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1627 u28 28),Z3515,(R u65 Z116 65)⟩,⟨(R u79 Z556 79),Z2064,Z3835,(R u79 Z556 79)⟩,⟨Z1076,Z2388,Z1076,Z1076⟩,⟨Z1421,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z1421,Z1421⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1727 36),Z3614,(R u79 Z334 79)⟩,⟨Z615,(R Z2166 u122 122),Z3885,Z615⟩,⟨(R u85 Z1167 85),(R u79 Z2426 79),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1500,(R (R Z3184 u58 58) u64 64),Z1500,Z1500⟩⟩,⟨⟨Z479,(R u101 Z1889 101),Z3710,Z479⟩,⟨Z796,(R u124 Z2255 124),Z4034,Z796⟩,⟨(R u57 Z1239 57),Z2487,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1537,(R Z3260 u123 123),Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1586,Z3337,(R u1 Z37 1)⟩,⟨Z541,(R u101 Z1997 101),Z3773,Z541⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2356,Z4139,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨Z1341,(R u56 (R Z2882 u52 52) 56),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1632 u28 28) u64 64),Z3525,(R u65 Z127 65)⟩,⟨Z566,(R u121 Z2093 121),Z3861,Z566⟩,⟨(R u85 Z1104 85),Z2409,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u124 Z1427 124),(R u57 Z3112 57),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨Z459,Z1765,Z3619,Z459⟩,⟨(R u14 Z677 14),Z2188,Z3909,(R u14 Z677 14)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2444,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u14 Z1510 14),(R Z3207 u122 122),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨Z500,(R u37 Z1910 37),Z3718,Z500⟩,⟨(R u79 Z810 79),Z2262,Z4050,(R u79 Z810 79)⟩,⟨(R u57 Z1251 57),(R u116 (R u114 Z2583 114) 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1547 u78 78),Z3294,(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u79 Z1591 79),Z3433,(R u65 Z64 65)⟩,⟨(R u79 Z545 79),(R u56 Z2019 56),Z3820,(R u79 Z545 79)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2367,Z4167,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z2925 57),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z150 36),Z1648,Z3568,(R u36 Z150 36)⟩,⟨(R (R Z589 u28 28) u44 44),(R u121 Z2106 121),Z3874,(R (R Z589 u28 28) u44 44)⟩,⟨Z1129,Z2414,Z1129,Z1129⟩,⟨(R u124 Z1436 124),(R u121 Z3138 121),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z469,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3656,Z469⟩,⟨(R u79 Z775 79),(R Z2217 u123 123),Z3924,(R u79 Z775 79)⟩,⟨(R u56 Z1197 56),(R Z2459 u64 64),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1515,Z3227,Z1515,Z1515⟩⟩,⟨⟨(R Z507 u78 78),(R u101 Z1934 101),Z3724,(R Z507 u78 78)⟩,⟨Z820,Z2299,Z4068,Z820⟩,⟨(R u121 Z1274 121),(R u56 Z2768 56),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1557,(R u124 Z3303 124),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u79 Z1598 79),Z3439,(R u65 Z71 65)⟩,⟨(R u79 Z550 79),(R u56 Z2031 56),Z3829,(R u79 Z550 79)⟩,⟨(R u85 Z1060 85),(R Z2380 u78 78),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1390 u123 123),(R u121 Z2940 121),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1657,Z3574,(R u36 (R u20 Z161 20) 36)⟩,⟨Z603,(R (R Z2140 u44 44) u58 58),Z3879,Z603⟩,⟨(R u85 Z1157 85),Z2420,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u21 Z1456 21),Z3167,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z474,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3670,Z474⟩,⟨(R u14 Z791 14),(R Z2222 u123 123),Z3931,(R u14 Z791 14)⟩,⟨Z1216,Z2474,Z1216,Z1216⟩,⟨(R u14 Z1519 14),(R (R Z3236 u59 59) u64 64),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨Z515,(R u37 Z1972 37),Z3758,Z515⟩,⟨(R (R Z908 u17 17) u50 50),Z2330,Z4078,(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u114 Z2798 114),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1566,Z3319,Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1583,Z3328,(R u65 Z21 65)⟩,⟨Z528,(R u101 Z1987 101),Z3763,Z528⟩,⟨(R u20 Z941 20),(R u14 Z2345 14),Z4124,(R u20 Z941 20)⟩,⟨(R Z1337 u122 122),(R (R (R Z2855 u115 115) u117 117) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1628 u28 28) u64 64),Z3521,(R u65 Z117 65)⟩,⟨(R u79 Z557 79),(R u57 Z2067 57),Z3837,(R u79 Z557 79)⟩,⟨(R u21 Z1077 21),Z2390,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1423,Z3105,Z1423,Z1423⟩⟩,⟨⟨(R u79 Z344 79),(R u114 Z1755 114),Z3615,(R u79 Z344 79)⟩,⟨Z616,(R Z2167 u122 122),Z3886,Z616⟩,⟨(R u85 Z1168 85),(R u79 Z2427 79),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1501,Z3200,Z1501,Z1501⟩⟩,⟨⟨Z488,(R u101 Z1891 101),Z3713,Z488⟩,⟨Z797,Z2256,Z4041,Z797⟩,⟨(R u57 Z1242 57),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1539,(R Z3262 u123 123),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1587 79),Z3339,(R u1 Z43 1)⟩,⟨Z542,(R u101 Z1998 101),Z3774,Z542⟩,⟨(R u20 Z990 20),Z2358,Z4140,(R u20 Z990 20)⟩,⟨Z1353,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z1353,Z1353⟩⟩,⟨⟨(R u65 Z128 65),Z1638,Z3563,(R u65 Z128 65)⟩,⟨(R Z586 u28 28),(R u121 Z2096 121),Z3866,(R Z586 u28 28)⟩,⟨(R u85 Z1106 85),Z2411,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u124 Z1430 124),(R u57 Z3117 57),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z463,(R u36 Z1770 36),Z3620,Z463⟩,⟨(R u14 Z684 14),(R (R Z2191 u44 44) u59 59),(R (R Z3911 u51 51) u115 115),(R u14 Z684 14)⟩,⟨(R u56 Z1191 56),(R (R Z2456 u44 44) u64 64),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1511,(R Z3210 u122 122),Z1511,Z1511⟩⟩,⟨⟨Z501,(R u37 Z1913 37),Z3719,Z501⟩,⟨(R u79 Z811 79),(R u124 Z2265 124),Z4056,(R u79 Z811 79)⟩,⟨(R u121 Z1265 121),(R (R u114 Z2592 114) u122 122),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1550 u78 78),(R u124 Z3296 124),(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1595 79),Z3434,(R u65 Z65 65)⟩,⟨Z546,(R u36 Z2022 36),Z3823,Z546⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2372,(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z2928 57),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1653,Z3569,(R u36 (R u20 Z151 20) 36)⟩,⟨(R (R Z590 u28 28) u44 44),Z2117,Z3875,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1142 21),(R u79 Z2415 79),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u124 Z1439 124),(R u121 Z3143 121),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨(R u14 Z471 14),(R u36 Z1819 36),Z3661,(R u14 Z471 14)⟩,⟨Z777,(R Z2219 u123 123),Z3925,Z777⟩,⟨(R u20 Z1199 20),(R (R Z2460 u44 44) u64 64),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u14 Z1516 14),(R (R Z3232 u59 59) u64 64),(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R Z508 u78 78),(R u101 Z1936 101),Z3737,(R Z508 u78 78)⟩,⟨Z823,(R u101 Z2304 101),Z4070,Z823⟩,⟨(R u121 Z1277 121),(R (R Z2778 u50 50) u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1558,Z3306,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u79 Z1599 79),Z3489,(R u1 Z92 1)⟩,⟨(R u79 Z551 79),Z2046,Z3830,(R u79 Z551 79)⟩,⟨(R u85 Z1062 85),Z2382,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1391 u123 123),(R u121 Z2941 121),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z172,Z1658,Z3578,Z172⟩,⟨Z604,(R (R Z2141 u44 44) u58 58),Z3880,Z604⟩,⟨(R u85 Z1158 85),(R u79 Z2421 79),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u85 Z1475 85),(R (R Z3179 u58 58) u64 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z475,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3680,Z475⟩,⟨(R u14 Z792 14),Z2250,(R (R Z3933 u51 51) u115 115),(R u14 Z792 14)⟩,⟨Z1222,Z2482,Z1222,Z1222⟩,⟨Z1527,Z3247,Z1527,Z1527⟩⟩,⟨⟨Z516,(R u37 Z1974 37),Z3759,Z516⟩,⟨(R u114 Z927 114),(R u14 Z2339 14),Z4114,(R u114 Z927 114)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2806,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1571,Z3321,Z1571,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1584,Z3331,(R u65 Z25 65)⟩,⟨Z532,(R u101 Z1995 101),Z3764,Z532⟩,⟨(R u20 Z944 20),(R u14 Z2348 14),(R (R Z4126 u51 51) u115 115),(R u20 Z944 20)⟩,⟨(R Z1338 u122 122),(R u56 Z2863 56),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1629 u28 28) u64 64),Z3522,(R u65 Z118 65)⟩,⟨Z558,(R u57 Z2070 57),Z3840,Z558⟩,⟨(R u21 Z1085 21),Z2394,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u124 Z1424 124),(R u57 Z3106 57),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R u65 Z434 65),(R u114 Z1757 114),Z3616,(R u65 Z434 65)⟩,⟨Z617,(R Z2169 u122 122),Z3902,Z617⟩,⟨(R u85 Z1170 85),(R u79 Z2428 79),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1504,(R Z3205 u122 122),Z1504,Z1504⟩⟩,⟨⟨Z489,(R u101 Z1895 101),Z3715,Z489⟩,⟨(R u79 Z808 79),(R u124 Z2259 124),(R (R Z4043 u51 51) u115 115),(R u79 Z808 79)⟩,⟨(R u57 Z1245 57),(R u116 (R u114 Z2579 114) 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1541,(R u124 Z3291 124),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1588,Z3341,(R u1 Z44 1)⟩,⟨(R u79 Z543 79),(R u36 Z2016 36),Z3810,(R u79 Z543 79)⟩,⟨(R u20 Z992 20),Z2361,(R (R Z4152 u51 51) u115 115),(R u20 Z992 20)⟩,⟨Z1358,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z1358,Z1358⟩⟩,⟨⟨(R u65 Z129 65),Z1644,Z3564,(R u65 Z129 65)⟩,⟨(R Z587 u44 44),(R u121 Z2100 121),Z3868,(R Z587 u44 44)⟩,⟨(R u85 Z1107 85),(R u79 Z2412 79),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1432,(R u121 Z3132 121),Z1432,Z1432⟩⟩,⟨⟨(R u14 Z465 14),(R u36 Z1774 36),Z3653,(R u14 Z465 14)⟩,⟨(R u79 Z771 79),(R (R Z2193 u44 44) u59 59),Z3917,(R u79 Z771 79)⟩,⟨(R u20 Z1193 20),(R Z2457 u44 44),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u14 Z1512 14),Z3211,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨Z505,(R u101 Z1932 101),Z3721,Z505⟩,⟨(R u79 Z812 79),(R u124 Z2268 124),(R (R Z4058 u51 51) u115 115),(R u79 Z812 79)⟩,⟨(R u121 Z1268 121),Z2753,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1553,(R u124 Z3297 124),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u79 Z1596 79),Z3436,(R u65 Z69 65)⟩,⟨Z547,(R u56 (R u36 Z2028 36) 56),Z3825,Z547⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2377 u78 78),(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1373,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1373,Z1373⟩⟩,⟨⟨(R u20 Z158 20),Z1654,Z3570,(R u20 Z158 20)⟩,⟨(R (R Z591 u28 28) u44 44),Z2135,Z3876,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1144 21),(R u79 Z2417 79),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R Z1441 u84 84),(R u121 Z3144 121),(R Z1441 u84 84),(R Z1441 u84 84)⟩⟩,⟨⟨(R u14 Z472 14),(R u36 Z1822 36),Z3665,(R u14 Z472 14)⟩,⟨(R u14 Z789 14),(R Z2220 u123 123),Z3929,(R u14 Z789 14)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z2461 u44 44) u64 64),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u14 Z1517 14),(R (R Z3233 u59 59) u64 64),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R Z511 u78 78),(R u101 Z1939 101),Z3739,(R Z511 u78 78)⟩,⟨(R u20 Z894 20),(R u101 Z2320 101),(R (R Z4072 u51 51) u115 115),(R u20 Z894 20)⟩,⟨Z1288,(R u114 Z2796 114),Z1288,Z1288⟩,⟨Z1560,(R u124 Z3309 124),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1606,Z3508,(R u1 Z102 1)⟩,⟨Z554,Z2052,Z3832,Z554⟩,⟨(R u85 Z1066 85),Z2385,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1392 u123 123),(R u121 Z2944 121),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z178,Z1712,Z3579,Z178⟩,⟨Z612,(R (R Z2143 u44 44) u58 58),Z3881,Z612⟩,⟨(R u85 Z1159 85),(R u79 Z2424 79),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1481 85),(R (R Z3180 u58 58) u64 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u14 Z477 14),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3707,(R u14 Z477 14)⟩,⟨(R u14 Z793 14),(R u124 Z2252 124),Z3938,(R u14 Z793 14)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2484,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1530,(R Z3258 u123 123),Z1530,Z1530⟩⟩,⟨⟨Z520,Z1983,Z3760,Z520⟩,⟨(R u114 Z928 114),Z2340,Z4115,(R u114 Z928 114)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z2814 56),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R Z1577 u15 15),Z3322,(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2614025 ok2614025)

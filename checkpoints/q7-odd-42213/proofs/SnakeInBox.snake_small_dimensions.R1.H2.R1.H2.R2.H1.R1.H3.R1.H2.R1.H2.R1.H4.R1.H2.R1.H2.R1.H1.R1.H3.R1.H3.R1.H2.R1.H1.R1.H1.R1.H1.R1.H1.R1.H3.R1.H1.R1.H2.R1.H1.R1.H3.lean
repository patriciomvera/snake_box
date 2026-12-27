import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 828759099802173576) (lf 181425459019852) (lf 1135039063399170220)) (node (lf 110510650499205) (lf 132503030849705) (lf 114912724066449) (lf 16712130791)) (node (lf 117108525670547) (lf 16845856923) (lf 1810525) (lf 3178773)) (node (lf 237585) (lf 869299194305118384) (lf 1843297) (lf 3178861))) (node (node (node (lf 11074084997) (lf 1884262) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 15906513101) (lf 140203907735759)) (node (lf 112710479093893) (lf 1466419) (lf 12470404365078758055954) (lf 8255135803)) (node (lf 1237015) (lf 68723570745373) (lf 105181121531399715726917660) (lf 3162411)) (node (lf 6509764625) (lf 14295867589) (lf 15906414757) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 123158724870216) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 7449731087) (lf 508967238281003056)) (node (lf 936845489248256136) (lf 270245118056103956) (lf 120960574963908) (lf 68726725247036)) (node (lf 101715094462613) (lf 103915996946589) (lf 139103053652125) (lf 3350935)) (node (lf 810742502202318980) (lf 118211393167559) (lf 1108016365720846534) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 126458870415456) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622121) (lf 62127843418185) (lf 811091)) (node (lf 46731190509587) (lf 136902151184553) (lf 1108003719927611542) (lf 1148555359906676926)) (node (lf 103914386137229) (lf 8523341883) (lf 69825364451415) (lf 3342667)) (node (lf 26940786663433) (lf 40136939708425) (lf 1941613) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 483375) (lf 14631420108) (lf 62129856897071)) (node (lf 92919001391241) (lf 106114751766697) (lf 132506252353737) (lf 16577781975)) (node (lf 117108525703317) (lf 68723839311931) (lf 51133398294557) (lf 3326241)) (node (lf 532505) (lf 106115490054320) (lf 6510321745) (lf 3211631))) (node (node (node (lf 13221601413) (lf 2080894) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 13758931085) (lf 140203773452463)) (node (lf 96216999387271) (lf 12550840499) (lf 14698602707) (lf 16980598971)) (node (lf 5838675991) (lf 106115557187765) (lf 139103053766869) (lf 3309867)) (node (lf 29140078370853) (lf 954875284611965060) (lf 129757540286628) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 139651399532616) (lf 11208351879) (lf 11208351879)) (lf 4058562945784431820814) (lf 16040730831) (lf 132507192107217)) (node (lf 3422740499) (lf 846777897163571364) (lf 120960574849172) (lf 139104999932092)) (node (lf 84122707067016) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3293509)) (node (lf 56627600613383) (lf 118210990497927) (lf 1108016365720617126) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605737) (lf 62127843385361) (lf 2056439)) (node (lf 29138736029701) (lf 1116998273120764072) (lf 6241869907) (lf 3187075)) (node (lf 990895282651873428) (lf 105565935583406) (lf 6376054863) (lf 3277139)) (node (lf 468400752277372936) (lf 468418346611163144) (lf 1639378441600868428) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 7315529805) (lf 69826438291535)) (node (lf 7379382255801213173892) (lf 132504104607917) (lf 8855378520966094717072) (lf 16712122552)) (node (lf 99516339626117) (lf 35738221977645) (lf 53332555767837) (lf 3260709)) (node (lf 794689) (lf 1459208065542299652) (lf 15101313244) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 1695823) (lf 1080995317645164718)) (node (lf 1140957193) (lf 1482805) (lf 51132995624981) (lf 1144052860663316666)) (node (lf 118207768879251) (lf 139100906021045) (lf 139103322218709) (lf 3244337)) (node (lf 99517413531813) (lf 43435608825863) (lf 61029808365639) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 13893165199) (lf 132507124990128)) (node (lf 12013723795) (lf 846777897163456660) (lf 51682885648406) (lf 69827176546398)) (node (lf 101165338624136) (lf 9298010295745849426076) (lf 69825498701915) (lf 3227975)) (node (lf 127005338443943) (lf 127007486173319) (lf 62129454243881) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 35737416572945) (lf 123709085573321) (lf 2056419)) (node (lf 46732801187861) (lf 4228341787) (lf 4501428942933745877018) (lf 3260675)) (node (lf 516123) (lf 1581121) (lf 140202833862875) (lf 3277149)) (node (lf 97318121824393) (lf 936859236700815496) (lf 16175177933) (lf 139648446742556)))) (node (node (node (node (lf 4630683653) (lf 1638472) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 7315628109) (lf 13503584176538181550126)) (node (lf 86321394720901) (lf 132503030800529) (lf 6107603027) (lf 8389615707)) (node (lf 6641530511650192507012) (lf 68723839311901) (lf 51132995575837) (lf 3211559)) (node (lf 4362313745) (lf 112713432342661) (lf 1859683) (lf 3277179))) (node (node (node (lf 4764803079) (lf 138551351017536) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 6375989319) (lf 62129856946257)) (node (lf 2951695233922430500872) (lf 33538661720085) (lf 46734747664404) (lf 68727664902236)) (node (lf 1253401) (lf 139101174472885) (lf 139103322218653) (lf 3244349)) (node (lf 11342749829) (lf 56630687948871) (lf 495453140528414758) (lf 138548129792016))) (node (node (node (lf 40133852209159) (lf 131955757547606) (lf 40133852209159) (lf 40133852209159)) (lf 12819226767) (lf 53331750412361) (lf 132506990543024)) (node (lf 7748434236364146507923) (lf 101716973658265) (lf 122609976533143) (lf 140203773386943)) (node (lf 1286173) (lf 69823350956091) (lf 6510338135) (lf 3195211)) (node (lf 126455515504774) (lf 1035945575865442438) (lf 66528037642313) (lf 92369446043676))) (node (node (node (lf 110511187370119) (lf 139654889193596) (lf 110511187370119) (lf 110511187370119)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 1859763)) (node (lf 86321931657363) (lf 16845873339) (lf 14967070931) (lf 3178761)) (node (lf 778263) (lf 35738289143856) (lf 140202699612375) (lf 3162467)) (node (lf 6789194545579406164104) (lf 114362699776136) (lf 132507057627309) (lf 109962437656616))))) (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 828759099802157192) (lf 1695949) (lf 1957999)) (node (lf 92919001325701) (lf 106114751783057) (lf 132506252353741) (lf 16712130775)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 53332555817045) (lf 3277077)) (node (lf 532509) (lf 106115624304824) (lf 53332690051153) (lf 3195245))) (node (node (node (lf 13221568645) (lf 1966192) (lf 13221568645) (lf 13221568645)) (lf 3984766962290204639244) (lf 14027432077) (lf 140203907735727)) (node (lf 918828891648401540) (lf 3959857203) (lf 14430150867) (lf 13946306041455445753914)) (node (lf 1677910035) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3195179)) (node (lf 6510092313) (lf 117111747289221) (lf 15839543492) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 126457259802696) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 4058707078566841466894) (lf 4169459615997977296944)) (node (lf 936845489248239752) (lf 32988905898004) (lf 120960574963860) (lf 139104127525053)) (node (lf 101715094462601) (lf 139100905971885) (lf 8265136760400524181660) (lf 3178821)) (node (lf 1368103) (lf 127007486189767) (lf 1108016365720846502) (lf 1245208))) (node (node (node (lf 40134925950981) (lf 131956428636256) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 62128917192781) (lf 811059)) (node (lf 46732801122323) (lf 136902151184537) (lf 1108007568553853078) (lf 1148553160883421374)) (node (lf 121506572181645) (lf 8523341871) (lf 6376087639) (lf 3178833)) (node (lf 26940786647049) (lf 44535120437257) (lf 68727060930637) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 163831125229612) (lf 1679437) (lf 69826572574799)) (node (lf 110511187435657) (lf 97318390276241) (lf 123709085524113) (lf 2039929)) (node (lf 99516071190661) (lf 33539064504349) (lf 68725718605853) (lf 3178789)) (node (lf 794649) (lf 1613893) (lf 53332622934096) (lf 3244399))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 15906611405) (lf 131407143362735)) (node (lf 113809185431687) (lf 12148170899) (lf 14430134419) (lf 17114816731)) (node (lf 47830433718279) (lf 106115557187741) (lf 121510733455517) (lf 3326251)) (node (lf 29139809902597) (lf 1630279) (lf 15839297700) (lf 109960827043856))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 14027448463) (lf 132507192107185)) (node (lf 10134659219) (lf 846777897163571348) (lf 1761367) (lf 1139548160517701820)) (node (lf 101165338640532) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 3342661)) (node (lf 1324083581899038726) (lf 127007083520135) (lf 9076870067985174806694) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 26941055115281) (lf 62128917192721) (lf 2023651)) (node (lf 46730922074117) (lf 1116994424494424216) (lf 8255152219) (lf 3195139)) (node (lf 990895282651873420) (lf 139650863194298) (lf 8523604055) (lf 3178845)) (node (lf 468400752277356552) (lf 468418346611146760) (lf 1639371844329504812) (lf 131951865233436)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 12483674284) (lf 6241755205) (lf 69826438291503)) (node (lf 7379454313395251101828) (lf 132503030833297) (lf 8855446076609906966672) (lf 2039992)) (node (lf 117108525670533) (lf 35738221977629) (lf 68725987057741) (lf 3309861)) (node (lf 1946361873) (lf 1459212463857246212) (lf 123709958095056) (lf 3252619))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 5436465223) (lf 1144046262788145326)) (node (lf 3288473609) (lf 33538661834789) (lf 51132995510293) (lf 2072701)) (node (lf 118207768879239) (lf 139100906021021) (lf 123709890928797) (lf 3227955)) (node (lf 11611218085) (lf 56630687899719) (lf 56631493189671) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 139652204838996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 16040845519) (lf 1085498367919390896)) (node (lf 14161207443) (lf 106115288703145) (lf 47834259308566) (lf 69827176546366)) (node (lf 120407060603027) (lf 9298023808193998979228) (lf 6510338139) (lf 3293511)) (node (lf 127004935774343) (lf 127008023044231) (lf 66527500755017) (lf 136349643374616))) (node (node (node (lf 92918464454791) (lf 139654083887216) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 132505178595529) (lf 2056403)) (node (lf 46732801122309) (lf 4501284810151336230938) (lf 14967087323) (lf 3293443)) (node (lf 778267) (lf 35738356260913) (lf 123710025162959) (lf 3293533)) (node (lf 101716705222821) (lf 936859236700815496) (lf 16175177901) (lf 98967321215016)))) (node (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 6241755149) (lf 140203907735783)) (node (lf 95117487743109) (lf 132504104607889) (lf 5704933395) (lf 8389615675)) (node (lf 7822122132367603810436) (lf 33538661785629) (lf 68725718556701) (lf 3227943)) (node (lf 6509797393) (lf 14295834821) (lf 23757373539) (lf 3309947))) (node (node (node (lf 2617434119) (lf 139650862661696) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 7449731143) (lf 62129856946225)) (node (lf 792713258540826760) (lf 32988906012708) (lf 414377900465750036) (lf 68727664902204)) (node (lf 13745439023113) (lf 106115557073053) (lf 139103053717709) (lf 3277117)) (node (lf 99517413499013) (lf 56630687883271) (lf 468430992672604198) (lf 139647641436176))) (node (node (node (lf 40134925950983) (lf 136353804124246) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 62127843434569) (lf 1007715)) (node (lf 1220629) (lf 136901614280873) (lf 1108007568553951430) (lf 1148555360443678942)) (node (lf 4093878293) (lf 4362592303) (lf 69825498701903) (lf 3244363)) (node (lf 1384489) (lf 1646665) (lf 66528037642281) (lf 98966515908636))) (node (node (lf 110512261111943) (lf 91882494649641645491191824) (lf 132505178595473) (lf 1728691)) (node (lf 99516071190675) (lf 12819325083) (lf 16846151899) (lf 3211529)) (node (lf 778303) (lf 106115691421881) (lf 140202699579599) (lf 3228003)) (node (lf 828759099802173604) (lf 647245) (lf 16980484301) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 1474612) (lf 155655) (lf 155655)) (lf 385069) (lf 1794253) (lf 69826572574823)) (node (lf 110511187370117) (lf 132504104607919) (lf 123709085556881) (lf 17114783975)) (node (lf 86321931657349) (lf 1548349) (lf 68725987057755) (lf 3326229)) (node (lf 794653) (lf 106115624304816) (lf 6510338141) (lf 3309933))) (node (node (node (lf 10000375941) (lf 2031736) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 14832738501) (lf 132507191861423)) (node (lf 918828892453707908) (lf 3557187603) (lf 14698586323) (lf 17114833147)) (node (lf 47830433718291) (lf 95509714830349899919622172) (lf 139103322218715) (lf 3244331)) (node (lf 10625756967207180632080) (lf 13758931077) (lf 15839543460) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 14027448519) (lf 508967238012370992)) (node (lf 1543675923) (lf 103916265447573) (lf 117112082825364) (lf 139105000063196)) (node (lf 101715094446217) (lf 139100905971869) (lf 9298167940976811344028) (lf 3227973)) (node (lf 25841275035655) (lf 113812943986823) (lf 1071983720075411622) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 136354475212896) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 62128917192777) (lf 679987)) (node (lf 29139004497941) (lf 136901614182553) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 846763051944411276) (lf 140200686117051) (lf 8523604059) (lf 3211601)) (node (lf 468400752277372964) (lf 468418346611163204) (lf 68727060930605) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5436448837) (lf 69826572574767)) (node (lf 110512261177481) (lf 132503030833321) (lf 132505178546321) (lf 2040054)) (node (lf 117108257235077) (lf 68723570860085) (lf 53332555767885) (lf 3195173)) (node (lf 532497) (lf 46734412161093) (lf 123709958095056) (lf 3285391))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 14832738445) (lf 140203773255855)) (node (lf 113811198713999) (lf 12550824083) (lf 14698569875) (lf 17114816699)) (node (lf 5838659603) (lf 139101174472891) (lf 139103053766813) (lf 3178801)) (node (lf 1315075283132653572) (lf 47834058006599) (lf 1892455) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 14966972615) (lf 132507191877809)) (node (lf 12013707411) (lf 828761849185206420) (lf 52232641372183) (lf 139104060407996)) (node (lf 828746454143238280) (lf 9298023808194401697948) (lf 1826911) (lf 3162439)) (node (lf 1324114368627269638) (lf 127008023109831) (lf 66528037642343) (lf 123155503644696))) (node (node (node (lf 79790579942186610048679940) (lf 138553901154406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 2023635)) (node (lf 46732801155093) (lf 4228358203) (lf 6241869851) (lf 3227907)) (node (lf 990895282651824268) (lf 139650863194286) (lf 8523604047) (lf 3195229)) (node (lf 92919941079177) (lf 114912455614661) (lf 1639378441399271468) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 7315497029) (lf 13503521126143398363182)) (node (lf 7379454317793297612932) (lf 106114751733905) (lf 1728595) (lf 2056315)) (node (lf 117110136348821) (lf 68723839311925) (lf 68725987057693) (lf 3326245)) (node (lf 4362313753) (lf 117111747322053) (lf 15101313232) (lf 3187075))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 6376005711) (lf 1144045712428351662)) (node (lf 5435957257) (lf 33538661834773) (lf 50583239802948) (lf 68727731888189)) (node (lf 83573018345606) (lf 106115557138605) (lf 139103322218701) (lf 3309875)) (node (lf 99517145063557) (lf 47833655336967) (lf 61029808136231) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 16040714383) (lf 1085498367919390896)) (node (lf 12013756563) (lf 106115288703129) (lf 51682885550102) (lf 69827176415294)) (node (lf 119859250954395) (lf 1564735) (lf 53332690001999) (lf 3342663)) (node (lf 127005338427527) (lf 963883583378350214) (lf 66527500754985) (lf 138548666662936))) (node (node (node (lf 110510650499207) (lf 138555109113976) (lf 110510650499207) (lf 110510650499207)) (lf 62125695639569) (lf 114912858284177) (lf 2056371)) (node (lf 83417800140907063963435012) (lf 12819341499) (lf 16846135515) (lf 3326211)) (node (lf 188431) (lf 4362592317) (lf 140202833862871) (lf 3342685)) (node (lf 97318121808009) (lf 110514207752328) (lf 139104396091597) (lf 1376296)))) (node (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 14027432133) (lf 132507192058063)) (node (lf 95118293082253) (lf 8855301943827497320616) (lf 6107619411) (lf 8523833435)) (node (lf 7822230218758660702340) (lf 68723570810925) (lf 68725718491165) (lf 3309863)) (node (lf 6510092317) (lf 117111478853765) (lf 1892579) (lf 3342715))) (node (node (node (lf 4764917767) (lf 116561655005256) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 5302181903) (lf 62129856716849)) (node (lf 936828446616682632) (lf 32988906012692) (lf 50583239688212) (lf 68727664771132)) (node (lf 1677893641) (lf 139101174472877) (lf 121510330736797) (lf 3309885)) (node (lf 12148121765) (lf 12027736546106405347334) (lf 495453140528185382) (lf 85772107743256))) (node (node (node (lf 40133315338245) (lf 138552827412566) (lf 40133315338245) (lf 40133315338245)) (lf 16040452239) (lf 62128917192783) (lf 1007699)) (node (lf 29138736029715) (lf 136901614280857) (lf 999917328870719638) (lf 1148555360443678910)) (node (lf 6241361941) (lf 69823350956079) (lf 6510338127) (lf 3260747)) (node (lf 26940786663461) (lf 44535120453701) (lf 62129453998121) (lf 1277980))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 123709085556937) (lf 1126035161941164210)) (node (lf 117108257235091) (lf 16845889723) (lf 16846119067) (lf 3326217)) (node (lf 4228079639) (lf 106115557171377) (lf 1008928926708973774) (lf 3309923)) (node (lf 792726454291169416) (lf 745549) (lf 16980484269) (lf 123156577386536))))) (node (node (node (node (node (lf 141838207991812) (lf 105565196386356) (lf 141838207991812) (lf 141838207991812)) (lf 483373) (lf 1794255) (lf 62129856897103)) (node (lf 110512261111941) (lf 132503030849681) (lf 132505178579089) (lf 17114783959)) (node (lf 99516339658901) (lf 35738222026805) (lf 68725718605909) (lf 3244321)) (node (lf 204817) (lf 106115624272048) (lf 6510338129) (lf 3342701))) (node (node (node (lf 11074117765) (lf 2064508) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 15906480325) (lf 140203773452495)) (node (lf 3154255887) (lf 1378133375302656018) (lf 14295916691) (lf 16980599003)) (node (lf 1677910023) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3260715)) (node (lf 1351717) (lf 14295801989) (lf 15168209060) (lf 1179664))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 14966989007) (lf 508966138500743216)) (node (lf 3422724115) (lf 103915996881045) (lf 990909030104334484) (lf 139105000063164)) (node (lf 828746454143238280) (lf 139100905906333) (lf 9298167940976811278492) (lf 3260741)) (node (lf 56628003282983) (lf 127008023060679) (lf 1108012517094375590) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 53331750363153) (lf 67076786634802)) (node (lf 46731190542357) (lf 864792845361676440) (lf 6376104027) (lf 3162371)) (node (lf 990878240020267148) (lf 140200686117039) (lf 69825364418639) (lf 3293521)) (node (lf 468396903785332744) (lf 468414498119122952) (lf 62129722466349) (lf 123155772080156)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 1532077) (lf 6241787981) (lf 62129856700463)) (node (lf 110512261243017) (lf 106114751766673) (lf 132506252353681) (lf 16712122552)) (node (lf 117110136316053) (lf 68723570860061) (lf 68725987057749) (lf 3227941)) (node (lf 794641) (lf 46734143692805) (lf 123709958095056) (lf 3309935))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 15906480269) (lf 1144046262788341966)) (node (lf 113261375774854) (lf 102266662445202) (lf 1744981) (lf 16846119099)) (node (lf 5838659591) (lf 103916399665309) (lf 123709890928845) (lf 3211569)) (node (lf 1315079681447600132) (lf 56630151028807) (lf 61029942616135) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 16040714439) (lf 132507124990160)) (node (lf 10403111059) (lf 846776247694688404) (lf 51682885648454) (lf 2089087)) (node (lf 101165338640520) (lf 9298023808194401632412) (lf 53332690034775) (lf 3211591)) (node (lf 96218610196615) (lf 118211393151111) (lf 62129454243913) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 139653412798566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 101553901350691461298487312) (lf 2023603)) (node (lf 46731190509573) (lf 8254890043) (lf 6376087635) (lf 3252619)) (node (lf 221207) (lf 139650796044462) (lf 123710025195735) (lf 3244381)) (node (lf 101716705222823) (lf 114362699792580) (lf 16980517101) (lf 138548935098396)))) (node (node (node (node (lf 2483200005) (lf 1572928) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 5167947789) (lf 13503584177088541343790)) (node (lf 9887797121271134789636) (lf 132504104607913) (lf 5839167571) (lf 8523849851)) (node (lf 117110136283269) (lf 68723839311917) (lf 68725718556749) (lf 3162407)) (node (lf 6509797401) (lf 13758963909) (lf 15101296848) (lf 3219847))) (node (node (node (lf 2617319431) (lf 136352327729216) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 7449747535) (lf 1974385)) (node (lf 5436219409) (lf 29140480991253) (lf 50583239802900) (lf 68726792364093)) (node (lf 117657878806662) (lf 106115557138589) (lf 123709890863261) (lf 3178813)) (node (lf 12148088997) (lf 56629748359175) (lf 495453140528414790) (lf 136349106503696))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 1712209) (lf 132507124760752)) (node (lf 14161240211) (lf 136902151184565) (lf 135804653068487) (lf 69826371108926)) (node (lf 119859250946194) (lf 4362592315) (lf 69825498701911) (lf 3162443)) (node (lf 95668787273862) (lf 1035941177416278150) (lf 57731273269289) (lf 139648178307096))) (node (node (node (lf 92919001325703) (lf 139654620758136) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446929) (lf 132506252353743) (lf 1859795)) (node (lf 83418980732527781374738436) (lf 12685107355) (lf 14832853147) (lf 3350935)) (node (lf 516119) (lf 4362575921) (lf 140202833862863) (lf 3318163)) (node (lf 101716168319113) (lf 114362699792520) (lf 139104396091565) (lf 105564391079976)))) (node (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14832771277) (lf 132507192058031)) (node (lf 112710479126669) (lf 8855234388183685070992) (lf 5839151123) (lf 8523833403)) (node (lf 7822230220957683957892) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 4362280977) (lf 13490495621) (lf 15906660517) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 117661166649416) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 7449862223) (lf 508967238281003088)) (node (lf 936845489248256140) (lf 29140413874196) (lf 121510330671253) (lf 563017030879117372)) (node (lf 13745371906056) (lf 139101174472861) (lf 139103053717661) (lf 3326269)) (node (lf 12148056197) (lf 12027736550504854511622) (lf 131407143297191) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 53331750395977) (lf 1007667)) (node (lf 46730922074131) (lf 106115288604825) (lf 1108007568553951382) (lf 1148555360443547838)) (node (lf 6241624093) (lf 8523358271) (lf 8523620447) (lf 3293515)) (node (lf 22542605918217) (lf 57729259987013) (lf 66527500509225) (lf 105563585773596))) (node (node (lf 92918464454789) (lf 97318524493969) (lf 132505178579145) (lf 17114800375)) (node (lf 99516339626131) (lf 12550824091) (lf 9224371956933029675162) (lf 3244301)) (node (lf 237593) (lf 869299194305118384) (lf 1144037465621479630) (lf 3342691)) (node (lf 828755251310133384) (lf 745551) (lf 15906480301) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a43dc3b3099d 0x208a43ec3b90aaa 0x1b5243fc8210b9a 0x125c26848818d2e) (w 0x1ae432e84b49107 0xd941b38212910b 0x221e32e86d486cb 0x3a444c21102ad)) (q (w 0x28a445c079010a 0x3b415e488d8852 0x224616a82ca911f 0x15ec26d4893866e) (w 0x19e42e148958d0e 0x181436948978cde 0x19b433986da9133 0x22762f786c49137))) (q (q (w 0xbdc0ab489f8d4e 0x1342450c16702da 0x40400748a38cca 0x1304261802d114b) (w 0x22a635286c4914f 0x137a455c497096d 0x1a5c35e48ad8d0e 0x137433684e2915f)) (q (w 0x138e2b983c109bb 0x22c608b839d0989 0x204a459c0e50579 0x1b1245ac80f0bde) (w 0xb543fb48b78cd2 0x1a9436448b985b2 0x22f608784c29177 0x1d6245fc5ef1151)))) (q (q (q (w 0x12242c648c18f2e 0x231619c88ba9187 0x14a463c5cd0c89 0xb7c3fa48c98792) (w 0x1f0c466c8171197 0x23461e384e0919f 0x133c469c65d0da1 0x1efc16987c491ab)) (q (w 0xe5426048d79172 0x236e35286c691b3 0xb2a46ec3c909b9 0xa2410948df8cde) (w 0x238e1ca84c891c3 0x206a472c4890b2d 0x213a473c805021e 0x1b32408c811021e))) (q (q (w 0xb7c3f948e98bde 0x1d7a45cc8b9100e 0x82c20087290eee 0x23b6311821291d7) (w 0xb2a347c6830d1d 0x23c608188ef8556 0x2352479c103001d 0x3a21ec43d0882)) (q (w 0x188c32844418792 0x23d619c86c891ab 0x1cae10586f70e55 0x1b2247bc4a30985) (w 0x1aa410948f9868a 0x23f629f84c291f7 0x23fe295853d0811 0x240640282d90fe9))))) (q (q (q (q (w 0x240e1fa841d07ed 0x1322482c2250425 0x241e1ca853d0202 0x2372484c4970971) (w 0x1a7436a48dd8ade 0x243635384fe9217 0x1942487c5350b19 0x14b420449118bde)) (q (w 0x245633284b89227 0x23e2394c7290415 0x109420448f98a72 0x16542cb844d09e6) (w 0x12b40a984fe922f 0x2466098800e82a7 0xa5c100491b8266 0x247e19f8388923b))) (q (q (w 0x1454490c31f0d79 0x23ce08b88f29247 0x238a492c3a10811 0xe6c26248e38a7a) (w 0x43407e800e924f 0x24ae04581489253 0x1312496c08b029d 0x10842d1492f874e)) (q (w 0xb744024931883a 0x3e400749338f86 0x4140a84935820a 0x24e61cd85a6926f) (w 0xaf2357c6af0cf9 0x32c007493b8cca 0x10044608788927b 0x1b6a49fc6151183)))) (q (q (q (w 0x1e4c37649418d4a 0x251600387251287 0x75a4a3c38b0b45 0x1d0c1c9494983b6) (w 0x252e20087570dd2 0x168c2d382310c01 0x8ac1188202929b 0xd0c109494f8c02)) (q (w 0x250c3ad43318662 0x133a4a1c401000e 0x17ec2d149518aae 0x25562fd85a492a7) (w 0x84a4abc1bd0591 0x244a1a3c333068e 0x95405749138a82 0x1bd637b86f484ab))) (q (q (w 0x75a37bc0db0979 0x251c25a495980a2 0x1ba43a18390928f 0x2576200875712b7) (w 0x1b52477c0ff11dd 0x1ae24afc3550d2a 0x198425c49618d2e 0x2596353867c92c7)) (q (w 0x259e28880f1096d 0xafa4b4c5fb0811 0xe124b5c0ed0cca 0x1a04346496d860a) (w 0x25be18a86bc8d03 0x194422285f90811 0x8ac32749718cae 0x1ab410949738cae)))))) (q (q (q (q (q (w 0x25de2ee83e892eb 0x7a24bcc5e50d75 0x39c3ed497b8bba 0x25fe2f086b892fb) (w 0x1bb400349818b4a 0x199425b46ed8dde 0x260e0d385aa8ddf 0x1bbc15f49858bc2)) (q (w 0x94c1258384930f 0x17841c588849313 0x1af24c5c5a50b4e 0x10741d4498d860a) (w 0x264601781c0931f 0x20124c9c72b0f21 0x105435c42db85b6 0x1ba43c085ea932b))) (q (q (w 0x20124cbc4010eae 0xaac007499981da 0x26760e882129337 0x25da4cfc3550da5) (w 0x2514105497788ca 0xb2c0df899a928b 0x268621383a89337 0xaf24d1c0ed130d)) (q (w 0x25bc18a80ed0cbe 0x269623283e492df 0x1ae2392c7250415 0xf9a4d3c4b70cba) (w 0x1d6c20049a980d6 0x26ae19482128eb7 0x26b61a0832f0425 0x12d44d7c65d0d79)))) (q (q (q (w 0x17fe2ff85a49363 0xafa4d9c915057d 0x3b44be49b581da 0x35606a82ae92fb) (w 0xabe232846b0f55 0x16924dbc09902d9 0x65c3ef49b98bfa 0x197c36a49bb8346)) (q (w 0x26fe28684b4937b 0x1ba637486e7000d 0x1b9e003895b0dcd 0x1f724adc6a50db9) (w 0xd644c949c18a22 0x1b4436a82470c2a 0x27162ac885e9387 0x3a4e3c023001d))) (q (q (w 0x6fc00749c9894e 0x27361d385a69397 0x2fa4e7c02f001d 0x197c35e49d1813a) (w 0x2fa4eac2bd13a7 0xe9c26442938526 0x27661cd83f893af 0x22aa4edc39b0981)) (q (w 0x2f24eec0f10a22 0x26442d149df80fa 0x278e07882bc93c3 0x137a4c9c9930c29) (w 0xbfc33e49e58946 0xd7c36a49e78602 0x179418e86ba93d3 0x277e04c89de93d7))))) (q (q (q (q (w 0x5424f6c2f70695 0xcd44d549ef811e 0x27c60df82cc9357 0xd361a6820f06a5) (w 0x12e21a9c60d0da1 0x128c26249f38cba 0x27a62b589e893eb 0x19424fbc51b1155)) (q (w 0x25ea4fcc6570842 0x15ac26a497b80d6 0x19842db49fb8766 0x26aa4ffc4d313fb) (w 0x28061c383830506 0xd92501c0e70fb9 0x28161c18389051e 0x1b1c33a82250591))) (q (q (w 0x61c3d34a078456 0x282e28d84b69413 0x171a506c6050da1 0x2740b64a0f8b3a) (w 0x284e31482129423 0x136a50ac57309b5 0xb4250bc4a90ade 0x84a50cc389044a)) (q (w 0x163250dc32b0676 0x8bc0b64a1d8a92 0x184430988ea943f 0x288e33085ba9443) (w 0x16da512c285070d 0x146c35e4a278cb6 0x28ae23e85969453 0x1a5c3684a2d8a6a)))) (q (q (q (w 0x28c623b8594945f 0x28ce23b85730b29 0x28d62b785270b21 0x52a51bc3ab0b95) (w 0xb4251cc14f003e 0x92c1c34a3b820e 0x1b2433a82ca947b 0x12d425c850101b6)) (q (w 0x29061d984d4947f 0xb42521c51b115d 0x210a522c01f0042 0x16a2523c5df0baa) (w 0x17bc3634a498bc2 0x29362b588809497 0x171a482c24d1209 0xaa44824a4f808e))) (q (q (w 0x29461c482cb05a2 0x28ba529c10f0989 0x19e41644a558c0a 0x296634285c694af) (w 0xb3252dc46907d5 0x128c5294a5d8cf2 0x2986210859694bf 0x137237ac6f5000d)) (q (w 0x1a242e34a638aea 0x1a41f54a658b3a 0x29a61d985bc94cf 0x29ae02983ab099d) (w 0xfda536c5f10ca9 0x15d44564a6f8796 0x2c0048136915b 0x29ce302864094e3))))))) (q (q (q (q (q (q (w 0x290a53ac6030dc9 0x9c0b64a778632 0x29ee34a86ca94f3 0x1a5c4f44a7d8bc2) (w 0x2a064ba86dc94ff 0x130a541c48907ed 0x15342c84a858a62 0xcf41968212950f)) (q (w 0x2a2e0788a0a9513 0x2a36106821106a1 0x1312547c59d0b81 0x1a5c3694a918046) (w 0x2a561e58a829527 0x2a5e41383190fb9 0x1b8c36f862312e9 0x2a6e2f1895c9533))) (q (q (w 0x2a762ef85db1089 0x2a7e19a82910711 0x1b14550c6710b51 0xce452883829547) (w 0x1b8433486e294a3 0x1b8e014888c8dc3 0x1a32024c04904a9 0xbfc06a42558d06)) (q (w 0xbfe083889281ab 0x281a446c12913f5 0x159c21e48938686 0x1bce3798006887b) (w 0x1a375c6eb000d 0x1c8410540078de2 0x1c86391820a8de3 0xa9a105c7270415)))) (q (q (q (w 0x1cd415347238e66 0x1c9e3ab8400854f 0x1002399c7590801 0x1d7c20047358eba) (w 0x10063b084008eaf 0x166a250c7690941 0x1dfc2cd47598ef6 0x1d7e3be859a8ebb)) (q (w 0x1a8a2cdc7790b35 0x1e7435147618f32 0x1a8e3cd86a28ed3 0x1d3238bc7950e2d) (w 0x1e54378474d8f2a 0x1c9e3ca87268de3 0x1c322cdc7950b35 0x1e5c3b6470d8f2e))) (q (q (w 0x1de63cb87828edb 0x1c82375c7970dd5 0x1e5c39947218f2e 0x1c3e3c9870e8e67) (w 0x1d1238dc7930e35 0x1e4c3a847458f26 0x1c8e3c987228ea3 0x1c423acc7930eb1)) (q (w 0x1e343a347118f1a 0x1e3c680068e8f 0x1cd2105c78d0415 0x1ddc3a447358f1a) (w 0x1d4e3bb87528e93 0x1dca3b3c7770ecd 0x1ddc37947738eee 0x1d5e3bb87568de7))))) (q (q (q (q (w 0x1c7a38ac7410e29 0x1d0437e471f8e82 0x1c163a087048dfb 0x1c2239fc7410e7d) (w 0x3444447098e82 0x1dde31084088e83 0x10223bdca490d81 0x1e454a477d8aee)) (q (w 0xa9415189448eff 0xb0c15e81ab0f07 0x1e4e24489d88f1b 0x1e56244839f07f1) (w 0x1964354828d0691 0x1e5e2f786cd0d8a 0x169415485f3069d 0x6dc52e82d1059a))) (q (q (w 0x17c4241864e8f33 0x1df62b8877c8f37 0xb323cec2350d91 0x1942444c1b70556) (w 0x96c1b44a078c36 0x2a5635289410dbe 0x127c552c3b50dd9 0x1d5a553c4d109aa)) (q (w 0x20a2554c5690ac6 0x11dc2c64aab86be 0x22f2557c577155b 0x11a43234ab19392) (w 0x7444ba4ab38bb2 0x281c36e85c30be6 0x2ad62ce86850c36 0x131a55bc367070d)))) (q (q (q (w 0x96405d4ab98716 0x12644a14abb849a 0x11941f54abd8936 0x2b062a684e4957f) (w 0x23ea561c9150579 0x23ee36686c90456 0x2b160e381c91289 0x84a563c6a50dbd)) (q (w 0xdfa564c28f0506 0x15444854acb86aa 0x117423184009217 0x180c2a686da88c7) (w 0x1d5c3c285ec959b 0x2b4624c84b6959f 0x2b1a569c5030969 0x15e42044ad58d0e))) (q (q (w 0x2b6635486c895af 0xc9c105c20b0e75 0x2b6e21480a4864f 0x1b2256ec3c507e1) (w 0xf0444a4adf8856 0x236629d88d895c3 0x18fc53eca7d0da1 0x26404080c295c7)) (q (w 0x2b9e28084b695cb 0x18fa574c3610da9 0x1cdc1914aeb8c0a 0x1ae41778aed8de2) (w 0xd541c24aef8d82 0x2bce34d86bc95e3 0x1a1c3724af5861e 0x8fc12086d295ef)))))) (q (q (q (q (q (w 0x8fc12086d695f3 0x2bee378872c847f 0x1c9c3b14afd84f6 0x2c0610c86c095ff) (w 0x16ea581c30915e5 0xcdc3f74b05807a 0xec5824b078672 0x2c2630d8656960b)) (q (w 0x1b22585c331059d 0x1b52586c2cf0cea 0x1b82587c3590d3e 0xf1c2e04b118c36) (w 0x1b1258ac61b1627 0x1ac1f44b178bc2 0x2c0610d8b009633 0x2c6e411829b0f4d))) (q (q (w 0x1b4a58ec78b0c29 0x18844a04b1f8d3e 0x2c8e2fb88da9643 0x2c9620684111109) (w 0x1ca2593c221132d 0x249a594c26104d2 0x126425a4b2b8206 0x2cbe35486ca965b)) (q (w 0x2a02598c3651531 0x2a06148828506ca 0x186c540861b13f1 0x2cd600680ae9667) (w 0x2cde239847f0811 0x1d5a59cc6a90d8d 0x2b4a59dc55b0aa2 0xa141094ad38932)))) (q (q (q (w 0x143c4134b3d8522 0x2d061e08408967f 0xfda5a1c4a31161 0x95c0eb4b4588ea) (w 0xfba0ebc5c70b82 0x13125a3c3f70046 0x96c3184b498206 0x2d3656a89411697)) (q (w 0xfc256fcadf11b5 0x20604083990902 0x5b21ccc4ab001d 0x188c36e4b4f813e) (w 0x17d429d88a896a3 0x2d5633f868c96a7 0x26325abc4490c65 0x1d243c2498d8d2a))) (q (q (w 0x645acc5eb0722 0x7f25adc4b70442 0x10cc2db4b5d83b2 0x15e426d4b5f886e) (w 0x2c563438b1496c3 0x196c37286030b71 0x1aea5b1c6bd0d2a 0x11942c54b65862a)) (q (w 0x152c202854496cf 0x30400e80a48a8b 0x11c42ca401d817e 0xdac108836c8a97) (w 0x10b40b180a486d7 0x2f40608229004a 0xdb622683d882c7 0x542216c079001d))))) (q (q (q (q (w 0x28625b4c0850216 0x132250cc365066a 0x340494b6b8a62 0x28e40a5814f023e) (w 0x1a1430d8a809473 0x15cc02383d696db 0x16aa5b7c4df09c2 0x1145274b718bc2)) (q (w 0x41403e8150949f 0x2dd61d6875a96e7 0x16da5bbc38b1491 0x1b5a5bcc607075e) (w 0xd941c14b7b8c0a 0x1ffa5bfca9f16fb 0x5425c0c7f90ba6 0x169a5c1c14b0086))) (q (q (w 0x19ac2d34b8594ba 0x183434f88ea970f 0x133c36b86d50876 0x288e511887a9713) (w 0x2e2e2f981bd0b49 0x131a5c6c5d91001 0x19ec3658b8f8b42 0x16742d24b918cea)) (q (w 0x2e562ce85a29727 0x3a5cbc4a309c1 0xe6c26440ff81fe 0xcfc29f88ba9733) (w 0x49409586f49737 0x1d6c2008aa7173b 0x10f621e8442973f 0x1d6a221c60b075a)))) (q (q (q (w 0x128c2604ba18e1e 0x255e19a89569747 0x19625d2c06714b5 0x44407f4ba78912) (w 0x2ea6244859481ff 0x2eae27384ef096d 0xe241c182fb1209 0xb2c15589ce975b)) (q (w 0xe7426449cf85a2 0x123c2c94baf8226 0xf0e1e185c09763 0xb425d9c6850c4e) (w 0x1b6a5dac2d9036e 0x163a5dbc6850c36 0x2844504bb988ae 0x2eee2bb86e08143))) (q (q (w 0xe7c1f84bbd8c42 0x2f062658136977f 0x7025e1c68909c1 0xcfc3664bc58462) (w 0x2f2614b891e978f 0x23425e5c08f0299 0xcfc36448d18d12 0x2eb65d682d0979b)) (q (w 0x2f3e0db82d305a1 0x1b2a5e8c3c707e9 0xcf43634bd38a7e 0x16525eac5fd0d4a) (w 0x11342704bd788f2 0x1a0c26f4bd989be 0x2f762fd86cc97b7 0x13125efc2e30d1d)))))))) (q (q (q (q (q (q (q (w 0x1b7a5f0c4c3084a 0x1a4a180c30105f6 0x14bc2644be385c6 0xc04254815697cb) (w 0x136c02784de8603 0xf3e1e784dc97cf 0x2fa634184a317cd 0x16325f5c5ef0b49)) (q (w 0x19b43464bed8a9a 0x1b7a5f8ca8517df 0x23625a5c6db1696 0x42447e4bf38946) (w 0xfe25fbc4a317eb 0xce45e74bf988e6 0x2ff61e583f497f7 0x2e62530ca610d99))) (q (q (w 0x11f42c74bff8a66 0x11f41cb83f09803 0x30163028a929807 0x362603c2510c9d) (w 0x4c407d82ab0956 0x138c46e840881b3 0x30262ba858c91bb 0x2ce2605c4a70985)) (q (w 0x4cc1e74b398bde 0x1e52606c573079f 0x300c46e4795810a 0x237603c81330792) (w 0x1802601c0db0291 0x129c4934c0f846e 0x304e2ce85a69823 0xe22486c56f1219)))) (q (q (q (w 0x1aac27f4c15852a 0xe6c1f744ff8ae2 0x2efe0428bbe982f 0x108426086730d89) (w 0x2141f84c19883a 0x25e618b89789837 0x9de13b84690c89 0x2f9a60ec2350c01)) (q (w 0x9cc3224c1f8952 0x234625588d09843 0x23a2611c09f0185 0xd145254c25868a) (w 0x11cc32b4c278d4a 0xf042398c169853 0x30ae3128650982f 0x137403c844707e1))) (q (q (w 0x188432b4c2d8266 0x24be086892e985f 0x5a2618c3d709b5 0x74c0ff4c33820e) (w 0x30de08788f6986b 0x137a61cc39b1745 0x19dc2d14c3b8952 0x169c5e285a2987b)) (q (w 0x12241fc4bc58cee 0x304607e8c10987f 0x191a620c079029d 0x31163658c438bc2) (w 0x1302623c08f07f1 0x14c44544c498a62 0x313608782cc9897 0x1b2a627c2f50d99))))) (q (q (q (q (w 0x3ec1664c518a02 0x23c0a74c53836e 0x2c862bb8b2098ab 0x1c7262bc71b0399) (w 0x2c5262cc46f0ece 0xf4c1cc4c5b8b3a 0xe6634484dd09be 0x31760db82a90591)) (q (w 0x1942470c27d11c1 0x1b341a3861f0502 0x318624b84d298bf 0x1722631c6850b81) (w 0x2642632c61b0d0a 0x1694633c5a3045a 0x31ae1a287de98d3 0x16dc2dd82450395))) (q (q (w 0x1ae420983e498db 0x2de2637c5e308c2 0xd1c5974b798b9e 0x3cc37a4b2f8426) (w 0x143c4d84c7181c6 0x1494254890c98e7 0x31d623e8408921b 0x17644354c7788e2)) (q (w 0xbd41094c798ba6 0x31ee36486c5046a 0x31f6015801f03f1 0x2d823c1c7830579) (w 0x248a5b0c6870952 0xc7435e4c7f8d2e 0x320e09484d09903 0xf1c5074c85892e)))) (q (q (q (w 0xaec10f86c0941f 0x8441a54c87863a 0x10cc1de434b841a 0xd7c44384d09913) (w 0xe2c2d54c8b8ad6 0x323e28088ae991b 0x1342645c1291915 0x14c461b48d391a6)) (q (w 0x324e33d82cc9923 0x249a64ac1bd1371 0x1a144ad4c978946 0x326e0878bce9933) (w 0xf92589c59d1625 0xb743474c9d882a 0x1a5c2ab86d0993f 0x328e28788aa9943))) (q (q (w 0x2caa652c5eb0d75 0xca462e4b2b894e 0xf742c54ca785a6 0x26ac1b28a249953) (w 0x51a512cb7f153e 0x18846144a9f80ee 0x30a61e585c696ff 0xc941c887470e75)) (q (w 0x32b629c86c89957 0x2a22657c673098d 0x23c0a44cb18c46 0x32d622385969967) (w 0x54265bc3ab07e9 0x234265cc2df0106 0xbc1d448d18262 0x17d424186589977)))))) (q (q (q (q (q (w 0x298629a8a60997b 0x130a65fc4a31509 0x122c5724cc18a66 0x303e2178c0e95cb) (w 0x30625edc4a317b5 0xcdc6194c19883e 0x314e16c8c529867 0x2b7a44fc529113d)) (q (w 0x101c3a04adf8d4a 0x2cce3428b328e83 0xc025a6c6871699 0x159c22143018cda) (w 0x171433585c88887 0x17261558c528b8b 0x2c92180c0d70601 0x116c2214b258a2e))) (q (q (w 0x140c28684008887 0x309629c8c2498a7 0x1b345868673171d 0xd1429f8b0d8d92) (w 0x291c5c04b8f822a 0x72402b81e69703 0x331621386cc9987 0x165a444c1031111)) (q (w 0x109465d4cc78916 0x127c09284d29993 0xecc2db4ccb8766 0xf9424a8ab8999b) (w 0x9445ab4ab9899e 0x17dc1a186cc96af 0x17de33084b68687 0x333e0068009023d)))) (q (q (q (w 0x1392668c3b309a5 0x12d2669c6870952 0x12d266ac4010a0e 0x3d266bc517132a) (w 0x6ba66cc6e90e02 0x3ec0a54cdb842e 0x29744e64cdd8262 0xb5408781b519bf)) (q (w 0x27162af89c499c3 0x3a671c1b703f1 0x339e03b8ce58b92 0x3392671c2d519c5) (w 0x33846738ce3039e 0x326c19488e11356 0x6140c787a09937 0x1a1450985ca99c3))) (q (q (w 0x11ac23388449427 0x32d665a859099c7 0x1392672c50f0b15 0x164a674c6870aea) (w 0x1912675c4830a6e 0x164a676c23d048a 0x2b3a677c4710aee 0x33c631f86450436)) (q (w 0x1372250c4ef0941 0x1372277c04d00a2 0x285a679c043008e 0x1b4250bc689078e) (w 0x234a67ac69d0ac2 0x134267bc1290ad6 0xef267cc1290ac6 0xa8c4474cfb8eaa))))) (q (q (q (q (w 0x121423c8408911f 0x33fe2fe86c499fb 0x72a680c4f30afd 0x19b44ed4d038e3a) (w 0x341e63884009a0b 0x342611882250ca5 0x1c4a37cc6e90df1 0x72a685c1ad0de6)) (q (w 0x1b5a0e5c7250e36 0x11943224d0d8ace 0x1d842ab86d69a1f 0x11fc3274d118cce) (w 0x286c1c44d138bea 0x345e27984089a2b 0x196268ccbd506c9 0x331268dc4890bde))) (q (q (w 0x1a9c2a14cc5884a 0x256a68ec6c70d9a 0x19e45244cb19962 0x8dc11a816c9493) (w 0x4cc6798148846b 0x13bc67988c8846f 0x1dac28f48c98266 0x5c6854d1f8e4e)) (q (w 0x2ea685c2bb057a 0x348603e8ac90136 0x133a691c2d516d1 0x1d72692c567075a) (w 0x349e1d983b518e2 0x3362694c1270dd9 0x153c3ad4d2b818a 0x90430a4d2d8aaa)))) (q (q (q (w 0x146c07889d49a5f 0x278e18989e29a63 0x542699c38d1285 0x34d61d48023005a) (w 0x320a51bc1c3146d 0x11c1ea4c838ad6 0x170c02885c09a6f 0x1d6c3a883bc9a73)) (q (w 0x34ee3ac875a8ea3 0x34f60a780cb02a1 0x23aa69fc0ed027d 0xc3439445e58bca) (w 0x350e08681509a83 0x1b726a2c3b307c9 0x69c6464d478d0a 0x33ee37a8cfa991b))) (q (q (w 0x5324f0c9e10b49 0xde26a4c13101fa 0x24d40a44d4b86be 0x353e29985929a9b) (w 0x1d526a8c4a31891 0x6ac0f54d538dea 0x288e1d98a229aab 0x1ae237cc6f900dd)) (q (w 0x300a6abc6990a0e 0x125c44184b70242 0x356633782c89807 0x7926adc06b03d5) (w 0x1440ec4d5d958a 0x358630488ea9abf 0x28826b1c6970d75 0x69c1614d658a0a))))))) (q (q (q (q (q (q (w 0x21ec3308ccc9acf 0x11942ab858a9ad3 0x35b60768ac29ad7 0x191a6b7c1090295) (w 0x12c1eb4d7188c2 0x35d61af8c049ae7 0x2cb26bbc2a30575 0x1bc43c04d798a0e)) (q (w 0x35f62da81e69af7 0x2c7a57fcaff08dd 0xac41754d7f86b2 0x360e03583ea9b03) (w 0x7a26c2c48b0b1d 0x1a245894d878486 0x362613983789627 0x362e34c84e70d71))) (q (q (w 0x1aea6c6c1ab03cd 0x1c926c7c69b061a 0x9bc1bc4d918c1a 0x36563028cf69b27) (w 0x365e322821b0c7d 0xe2c4844d9988c6 0x367615182f29b37 0x18fa6cfc40f0c8d)) (q (w 0x36862f186b9081e 0xd661ae83590e51 0x335a6d1ca271131 0x10ec2004da5892e) (w 0x36a629c8bc69b4f 0x16e24ebc11313ad 0x18145068dab8cb6 0x36be03483e89b5b)))) (q (q (q (w 0x36c612182470b71 0x259a6d9c2210c8d 0xfc26dac9e30cca 0x3cc3764db78792) (w 0x36ee21d86449b73 0x36f602b812b027d 0xe46dfc03f03d1 0x10d43224dc1877a)) (q (w 0xf46954dc3887e 0x125c44184cf1b8b 0x37046448dba9b8f 0x133c01e86f50eaa) (w 0x32226ddc4971106 0x8743944dc99aa6 0x2c942f186469b97 0x34361ac8d0c9b9b))) (q (q (w 0x373e1c8895d0e92 0x33563a5839119a9 0x28ba6e8c4eb0ccd 0x159c2678dd38876) (w 0x1cd43b885209bab 0x37661ff85209baf 0x36fa6edcc89099d 0x2e7437a84d300ae)) (q (w 0x141c34c86bc9b7f 0x31ae19c8c6a9bbb 0x79c0f5823d0399 0x378629b84089bbf) (w 0xd545494de38a4e 0x379e01f81e69bcb 0x37a6095805709a6 0x1b426f5c76b0a41))))) (q (q (q (q (w 0x21ca6f6c6cb0d2a 0x20a26f7c869184a 0x37c63ee8823184e 0x1e046f9c69b1949) (w 0x37d6283872711d6 0x7326fbc69b0d75 0x336c0d781e9040a 0x1c7c6ef4df99bbe)) (q (w 0x16d421d84011bf7 0x2c6421a84009bfb 0x13340928b9d0dce 0x1c9c6fa8dea824b) (w 0x1ac02f895c9bd7 0x4a4269813f0872 0x12dc25c8bab0826 0x37ca6ffcc85092e))) (q (q (w 0x14e441c4df38612 0x1bd466d8de89c03 0x22ea6dfc7151b7e 0x1f7c41c883b068a) (w 0x1a8e35186669c07 0x100428b81891c05 0x3ac06f8dbf01ce 0x15ac28084970562)) (q (w 0x3214269843909ce 0x381624b8dff0252 0x1bcc38c87131bf1 0x8640f54e078dd6) (w 0x1b0434d8323043a 0x336c6e0432399ae 0x1ba438883bb1bd2 0x36fc3aa87370e76)))) (q (q (q (w 0x1f7c7008e028e77 0x10541914de99062 0xfca191c497096a 0x15403287a90916) (w 0x20ac39d8de90646 0xeac4188401071a 0xe2c1588dbf09a6 0x19624b8cf9096a)) (q (w 0xc8e43c8def0fe1 0x15642b5818900c9 0x37c07580e71c0a 0x4a426984391bfe) (w 0x20a2032cc85092e 0x145c39dc827118a 0x33e41588dbf0802 0x37c0758501092e))) (q (q (w 0x207c29c88269bd3 0x7a26f7c73b0fba 0x2bba700c1e719b6 0x2bbe32382651602) (w 0x61c58d8b7f0811 0x20a441185910a4e 0x2bbc3ee881f1032 0x10541b882b11bde)) (q (w 0x1d2c1c8840b081a 0x125c25a82b11b7e 0x2bbc1c6840095df 0x15ac67c8de9096a) (w 0x134c21c80e70a9a 0xac407580df1b7e 0x4a40328559092e 0x1b9a032cc851bfe)))))) (q (q (q (q (q (w 0x2572577c01507c2 0x4fc21c801507c2 0x220c5d58b1b89a6 0x125c25b84b90826) (w 0x283467d4dbf8252 0x19603287f49bd3 0x1b5a105c20b0649 0x16d46ef4def8b6a)) (q (w 0x28bc21d88ea9bff 0x38161dc88ea9c07 0x2eac6de81251635 0x125c25b84b90826) (w 0x14e42c84125990a 0x1944cc81249637 0x1c642db8dde824b 0x8f44758721087e))) (q (q (w 0x4fa704c1e703d6 0x494075805f02f2 0x1c7c6ff4125990a 0x33c60f3840119e2) (w 0x1b5436b84eb1b4d 0x380a6d3c6f306b2 0x37fe5178881048e 0x4943f980ed1b7d)) (q (w 0x12241f7406580ca 0xef42d886669b7f 0x380e1ff84eb19ea 0xee46fc819900dd) (w 0x1dbc701895d0a42 0x1c5c3a687150dfa 0x3243a1874b0e8a 0xf420986e70722)))) (q (q (q (w 0x1c6c6fc406f899e 0x1bf6393875b0e16 0x1d360f285b50399 0x37e23b7c12d0dcd) (w 0xecc37e4e0b8e3e 0x1022706c3ad07c2 0xecc6fc4e0f8ae2 0x1c7c38a895d07c2)) (q (w 0x35f43a84e118802 0x38441c780150036 0x35f62838a2f0876 0x166c3ae870b1c15) (w 0x13ac706806e9c17 0x133c01e841313d2 0x1be24b8883102e 0x1c8c0e68e031c09))) (q (q (w 0x1d4c39087190e4a 0x205c58782691652 0x6c0f581e7047a 0x1bc001838f002a) (w 0x125c267803d0826 0xf42098d7d1106 0x1be4418497099e 0x1c8e01e84130edd)) (q (w 0x382c33384eb0df9 0xecc37ece070192 0x1c8e39183ad07c2 0x35f601e8413092e) (w 0x203a701cdf1104d 0x38164098815117e 0x1482701c5091c05 0x1c9c3b58e0b8306))))) (q (q (q (q (w 0x16cc6fd875c9c1b 0x1db4705475d83ce 0x38341dc8ddf0e32 0x7ac139803d1c06) (w 0x218463288628edb 0x1db47024c6590d2 0x6c0f5881704e6 0x14044418d7d002a)) (q (w 0x1bc24b84cf0826 0x23ac1848dea80df 0x37cc390476d8a0e 0xee46ef87190ef2) (w 0x8f413482730eda 0x5400d81eb03ce 0x125c40b87230826 0x250a391c03d0826))) (q (q (w 0x1c8a6bec38f075a 0x12dc25c806f13ee 0x1944418497099e 0x1c542d98e0080df) (w 0x324275874b0cce 0x104c373895d0722 0xce44134723807a 0x11b26f5c2d50712)) (q (w 0x11b60f58cf104ea 0x202c40488e5101d 0x1d8c2368cf19bd6 0x97c2da8cf50e4e) (w 0x1c8c00d81eb03ce 0x220c01e84130a02 0x125c26783b90766 0x199c2d88cf488db)))) (q (q (q (w 0x2bbc4ae80c909d6 0xecc1dc846d002a 0x125c267803d0826 0x1c546fc446d9106) (w 0xe443a1874b0e2e 0x9b42f6863e8e2f 0xef4644843b19e2 0x1c6438e87790ea6)) (q (w 0x6c0f58ddf04be 0xeb437e47178e2e 0x140424b8717071e 0x2bba38bc03d0826) (w 0x104c2368717025a 0x220c24b84cf007a 0x1c5e39d880488db 0xce41c447238a02))) (q (q (w 0x11b623687228ec7 0x41c61983371759 0x1c8e40282d50fba 0x1c8a3bcc59d14b1) (w 0x1bc23689f70a02 0x12dc25c80650f86 0x1bd46d3406f892e 0xee40e388ea88db)) (q (w 0x315e62b872494b3 0x1bf2644c2ef0ccd 0x21ec1c783ad07c2 0x1bf601e8413092e) (w 0x205a3bcc77910d5 0xf43b74cf18322 0x16d43a8476f899e 0xdfc1aa86d70876))))))))) (q (q (q (q (q (q (q (q (w 0x6c0f581e704be 0x2c1c16a876f002a 0x2014267803d0f86 0x143c280873a8edf) (w 0x369e3528bcc8e77 0x1cec40988150fb6 0x19467886fd0ede 0x140424b84cf1106)) (q (w 0x144428785030826 0x125c25b84b900de 0x1bf621d8dec80df 0x1cee364895f0705) (w 0x3bc28485191285 0x4400b81ea8edf 0x377c1af8dee92bf 0x98413487250e36))) (q (q (w 0x4400b895f03ce 0x5746954deb807a 0x19440b8b0f1bd6 0x125c267803d00de) (w 0x23e43ee4def9106 0x20a46f9c6a5103e 0xeb457f83ea9bf7 0x207c41188e51032)) (q (w 0x37ec41385170a0e 0x444af827104e6 0x133c25985011b8e 0x205c701c15d092e) (w 0x37be03780651bde 0x382e41382731be1 0x1f0c3ee82d5123d 0x141c6fe8a2e9c1b)))) (q (q (q (w 0x79c01e88270a2e 0x1bc6e38011002e 0x220c24b84cf0562 0x257c12f8e0d00ca) (w 0x37bc03780651b8e 0xb5451f4dfd8562 0x125c25983390f86 0x1f5416a814a947f)) (q (w 0x4846fe851b147e 0x36c03288831bde 0x205a51fc2b100de 0x1546014def8306) (w 0x1d2c6be83909807 0x37bc6954dfd8dea 0x12d400c84cf007a 0xac40378883147e))) (q (q (w 0x1c926f7c49700ca 0x220457a8321048e 0x294257aca43145e 0x38463e18e0d85aa) (w 0x1d8a709c2630e49 0x1947084e1585aa 0x37bc158806f01b6 0x2bd657a87d49c2f)) (q (w 0x386644181210295 0xf43768af505aa 0x385c4418497099e 0x6401e8d2b1bde) (w 0x220c06284b5099e 0x1bc06d8065092e 0xb0a51fca3f0562 0x11b257ac1a90622))))) (q (q (q (q (w 0xdcc4de4def825a 0x6c15f82c303d6 0x2bd46f78e17802a 0x133c01e84b90826) (w 0x37be3e08883092e 0xc440f282450e49 0xd7c1bc86d70572 0x38c37686f31652)) (q (w 0x37bc25b4e1b81e6 0x125c267803d1c36 0x37be58787c11106 0x2bd42098e1708d9) (w 0x37bc3e2446d8972 0x34aa6f7ca3f00ca 0x2c3c01e8deb0306 0x28fc032806f100e))) (q (q (w 0x37ae4418497099e 0x385e0d482190585 0x1c92574c69f15d1 0x100270ece17047e) (w 0x1b5c36a843b0d3a 0x6a457781ea9c3f 0x387470f83630e4a 0x86c0f54e1d95d2)) (q (w 0x12e42098e1c9c43 0xf437a86ed096e 0x38764418497099e 0xee43028cf512b9) (w 0x1cac70f4e238766 0x375a1b9c26106e6 0x1b5436b869d0876 0xecc0e681e89c4b)))) (q (q (q (w 0x1d2438d839107c2 0x38941ae83590e4a 0xdce58789e306e6 0x389e441812d1c39) (w 0x20d438d8a0d1bbd 0x86411e88e90e4a 0x79c32f82a3060a 0x11b415f82c303d6)) (q (w 0x389c00181ab002a 0xf425b84b90a02 0x38a64418497099e 0x1b5c474860d1069) (w 0x1c9411d8363068e 0x26f2715c5390352 0xc9439282bb06c6 0x17bc32a4e2d8e72))) (q (q (w 0x9b43d48835091e 0x180c3a6825f04d6 0x23a441a474d840a 0x103c15d863f060a) (w 0x1b44290865f0832 0x38ac716874d19ea 0x125c267803d15d2 0x1f7c29c86b31106)) (q (w 0x239441a474d81e2 0x7ac1d9826d1056 0x2ba47158e2d1bbe 0x1f7c29c874d1806) (w 0x220c24b84cf007a 0x386a3a6c0f10d66 0x1bb43a68b0f961e 0x1bac38c8c710eea)))))) (q (q (q (q (q (w 0x125c267803d01c6 0x1d3671480f31106 0x35f4693869d0ccd 0x300e0718497071a) (w 0x38a43a68b0f1061 0x133c01e8def1bd6 0x381a3a6c883092e 0x28fc4024b0f8032)) (q (w 0x37ae03287c2947f 0x1c926f7c8e91045 0xd4c36a875905da 0x388c36486950cce) (w 0xaf40d483051bde 0x133c70e82a5057e 0x12dc25c84130a02 0x28340e64353892e))) (q (q (w 0x8f43908def0e32 0x197c15183050432 0xafc16181eb03ce 0xf41a981ab002a) (w 0x140425c8883099e 0x1faa1a9c497096e 0x37ba703c7e11b7e 0x381e703833f0a72)) (q (w 0x103420a8cfb15d6 0xe2c601839107f6 0x38c07980f10756 0x1f72575cc710e96) (w 0x1b5a6f7cdef067e 0x2ba439283630c1a 0x2bac25a85011bde 0x1bb407881a9056e)))) (q (q (q (w 0x133c01e80e301e6 0x377a70dc883092e 0x37a2711c3e10766 0x388c1c88e0707f6) (w 0xeac1c58aeb0cbe 0x1bac38c874b01e2 0xf463880e301e6 0x2bae4418497099e)) (q (w 0x29cc67a84190a41 0x9b40f281cd0b6a 0x37bc5748e2d040a 0x386c57584b50a02) (w 0x1bb407883710d66 0x1bac38c8c710eea 0x125c267803d01e6 0x1d341a980e31106))) (q (q (w 0x20e2102c81f147e 0x220c267803d06e6 0x125c25b84b90826 0xc346ff4353857a) (w 0xa9415e83530a0e 0x133c0d581a91c3a 0x125c25b84b90826 0x141c18e8dfe86a7)) (q (w 0xa94151846d1072 0xf41a982bf0586 0x12e42098883099e 0xc921a9c497096e) (w 0x16d452c8a2f0a12 0x1bc438d87371bbe 0xa8c11e8e170e4a 0xafc16181e703d6))))) (q (q (q (q (w 0x133c01e81ab002a 0x12dc25c84131106 0xdc47138373892e 0x141c278435386a6) (w 0x335c0be843b0eb6 0x209c34b8881145e 0xd4c07980e30dda 0x220c24b84cf007a)) (q (w 0x377a102c205147e 0x79c3928a590e36 0x16d40bb86d686a7 0x28fe0bb8e1e8e9b) (w 0x14343a68ddf0e3e 0x6400b81e7096a 0xf40c28dc70022 0x1bc4418497099e))) (q (q (w 0x25723a6c20500ca 0x1b5252cc87d10f6 0x1b5a575c69f05da 0xc940f48359048a) (w 0x23ac39f83e1047e 0x140c62987510eae 0x37a6575850f0a1a 0x10ec1d68dcf1955)) (q (w 0xaf452c8aeb1bd2 0x6ac0d48e1d054a 0x259c44184cf007a 0x143c28685030972) (w 0x3872655c497096e 0xafc152846d06e6 0x133c01e84b71956 0x28fa1b9c883092e)))) (q (q (q (w 0x103470f446d8a1a 0x11b425a858b02ee 0x133c01e837318e2 0x8143a68883092e) (w 0xdce45f8822840b 0x1fac236c3471175 0xe2c55185ef10e6 0x7a412286428e9b)) (q (w 0x1674631464384ca 0x388c3734a3f8c36 0x2ca41ad83789957 0x199c15182b30e4a) (w 0xecc6be875f09d6 0x6ac37686f30dce 0x373e01e8413092e 0x63471186f903d5))) (q (q (w 0x1bac37987191652 0xddc0f54de9807a 0xb0c1518de9002a 0x373e57a8dcf057e) (w 0x8ec321874d104d 0x199c2f682a30e4a 0x1d7c27585090a0e 0x1e1c1d98d7d07ba)) (q (w 0x1bb43798aef0dce 0x69c0d581a90dea 0x190e2098501092e 0x104c37587191955) (w 0x133c01e84b70972 0xc923a6c883092e 0xd4c39b85090a0e 0x7ac70b823d0de2))))))) (q (q (q (q (q (q (w 0xa8c3a6801503ce 0x373c32182bf0586 0xf425b84b90826 0x190e4418497099e) (w 0x1c9c3a383ad0721 0x104c290876b0ee2 0xeb41d98d3a8e6f 0x1d0c1dc859a8e8f)) (q (w 0x199c3a3839112ba 0x1cde20987370d6a 0xeb43a387570d45 0x220c09686428d47) (w 0x190e102806500de 0x7a43a6c18d0df1 0xbca3b5c6f31652 0x1d7c2d9876b06ae))) (q (q (w 0x13ac27686671a4e 0x3cc07186f3092e 0x1daa655c2b9056e 0x13ac3b4476b958a) (w 0x373e15d8667060e 0x37be3ee833f102d 0x37fe13682650e49 0x1d6a703c4190bd9)) (q (w 0x384a70dc5170a0e 0x17bc2d5426b84d6 0x218c29c87ea9c27 0x2ca4111876a9c3b) (w 0x389e37982a3056a 0x9ac11e86f903cd 0x35da714c6ed0e4a 0x1be46ef4d77861a)))) (q (q (q (w 0xd5c1ad87249c57 0x20646df88229c5b 0xecc1f08b0e9c5f 0x1c8e39187c2961f) (w 0xc3e34d830f0d7d 0xde420781e307d5 0xae46558e2d0a42 0x31c43ba80f10352)) (q (w 0xd6c0e641e38966 0xad459481e506f2 0x78c6e78e318546 0x349c1d98c71092e) (w 0x185c6d582f283c7 0x2ca40b78cfb1b9f 0xde41fd81dd04c2 0xae46558e2d0a42))) (q (q (w 0x1bcc37681a9056e 0x1dd43c880c501e6 0x32ae078803d18e2 0x7aa6ecc3fb1bb1) (w 0xc1c6ce474d8e9a 0x1d341348b291c5a 0x1bcc37684eb09da 0xc1c5948d5c8e9b)) (q (w 0x106471382bb0622 0x1bcc3a685210836 0x36223a6cdd919f6 0x6a415c8cab1c5a) (w 0x1bb407881e30e9a 0x1c6463887750de6 0x31401e80f30dd6 0xde46fb8b2883c7))))) (q (q (q (q (w 0xaea3a6ce2d0bd6 0x30843a681a91c62 0x1004219843b0772 0x78c18a8ddd0a2e) (w 0x31c43c386f30dda 0xf407986eb0e32 0x2ca41bc41e3818a 0x199c6be8e2d0d42)) (q (w 0x388c0d482b70572 0x1bb424b8d27071a 0x3cc37587190de6 0x9cc0b78dce8e9b) (w 0x1dac1bc820903ba 0x6a415b82b91c5a 0x37a23b5c0c50dda 0x1dac71382bb060e))) (q (q (w 0xfec20a841719f6 0x314079874d0dce 0x12d401e8c710f22 0x6920f1c49703c6) (w 0x103c1f5874d80d2 0x1dae3ba84eb0a42 0x199c15b874d1bbd 0xecc6938e1b0ed6)) (q (w 0x31c424b84cf075a 0x1bac38c86ed0e0e 0x1d3625980f101e6 0x1be405381770491) (w 0x9ac0d240a783d2 0x1c943b5c0a70493 0xbca655c6ed0e0e 0x16cc2d88cab02ee)))) (q (q (q (w 0x148427584ed0cce 0x13b601e8dd919f6 0x1c9433385b10ed5 0x1bb43838769158a) (w 0x5bc17945b1807a 0x6940ba80b88ed7 0x16e40bac1df0173 0x1bb4383876b0cb6)) (q (w 0x185c0bb803d19f6 0x6920efc2090c8e 0x8242dc861704ea 0x196c0bb876a9957) (w 0x16c40ef81dd1956 0x106c20c840f03bb 0xadc15c84ed07fa 0x1bb438387910352))) (q (q (w 0xf43ba8dd919f6 0x38a40f241df818a 0x17a411144ed958a 0x16d405a80b10c8a) (w 0x9240f581e50df2 0x1c1c15182b509da 0x792058ccfb0dda 0x1d742d986f90166)) (q (w 0x13ac05880b38cce 0x2c66ec8cfb0a42 0xad427682490445 0x2d637687070546) (w 0x86433385b303c9 0x2ca111c3250ed2 0xaec11180b385de 0xff420d8419016a)))))) (q (q (q (q (q (w 0x376467d81df0162 0x1bb439c87870eea 0x29a058c03d018a 0x924376870702ea) (w 0x25c333869b0e4a 0x1c1c37f81a9056e 0x2062053c0c50dda 0x70c632877911ca)) (q (w 0xeac13581e51b76 0x377c37c88290dda 0x133c01e86eb0e32 0x29c6bb8883092e) (w 0x10cc21d83b90ebe 0x1d3405885171c36 0x1bcc3768c710a02 0x78c01e80c501e6))) (q (q (w 0x3c44418497099e 0x1a8412480b8814f 0x6a415b80970cce 0x349c1c68e231afa) (w 0x3c424b83e107ba 0x1c6437687070dfe 0x31401e80f30dd6 0xae436081dc812f)) (q (w 0x1c1c3c881a9056e 0x31401e8cfb0dda 0x13b418e82228163 0xaec05986ed0e72) (w 0x105c67d80b1016a 0xfec1fe840d082a 0x29c25a80970dce 0x31401e80f318e2)))) (q (q (q (w 0x220c24b84cf03c6 0x190c102806501e2 0x9cc2078c58812f 0x257c1f58ddf04e2) (w 0x1dbc6e38011002e 0xeb41d98b0f096a 0x60c6e340a7892e 0x202449587a48163)) (q (w 0x12d41388e030f82 0x29c058801912be 0x48406d820500ca 0x133c01e8643018a) (w 0x29e04b8883092e 0xeb4587876f0969 0x18fc13d40b1892e 0x205c28d87168167))) (q (q (w 0x1be205acdc70a02 0x16cc0f480b98302 0x1b0467d87690cce 0x87c1fd83fd054e) (w 0x6bc3738207043a 0xf437987130dea 0x2e40f54175892e 0x336a05cc175007a)) (q (w 0x199a0bac6f30e26 0x2c0437c87690eba 0x1bd41538e2904d6 0x18fa0eec6f30dda) (w 0x1be413d8e010b6a 0x1bcc38986ed0e62 0x77410382090302 0xff4206841519f6))))) (q (q (q (q (w 0x2e40ba86e707f6 0x371c05880b5096a 0x125c267803d018a 0x1c7c0e640b19106) (w 0x2d61d683b30802 0x12d42808723102d 0x19405880ef0032 0x25c24b8643040a)) (q (w 0x104c3734097814e 0x1b02053c4b70972 0x32a425a40b1882a 0x1a8c64482bc8173) (w 0x125c3a38d7d054a 0x314c63884b902eb 0xeb424b85030a1a 0x220c267803d0172))) (q (q (w 0x143c05c4181892e 0x2e624b84cf0302 0x6063738aef1aa9 0xbbc3338a590ebd) (w 0x1d240d4873f064a 0xe4415e82bf0e96 0xd4a0eec003054a 0xafc0f382a3047a)) (q (w 0x2bbc0c081ab1c2e 0x12cc0c881dd0dce 0x125c267803d12ce 0x143428180b91106) (w 0xadc1048d108303 0x1be40f481eb039a 0x1c640038177031e 0x10ec3af80c50dd6)))) (q (q (q (w 0xf406286f310fa 0x9ac71541dd899e 0x1c6437682a3056e 0x63c05941df8dd6) (w 0x1da410382091c0e 0x1cc43c381df0cce 0x314379875f0dda 0x21f4219843b03ba)) (q (w 0x3cc638819118a6 0xf428181810972 0x2e44418497099e 0x1b9c206858a8167) (w 0x12dc25a80c501e6 0x125c267803d0166 0x81404b80b91106 0x103466a40b380ca))) (q (q (w 0x162c0798c710866 0x2cc28784b7096a 0x220c267803d0172 0x2ce04b8205092e) (w 0x7ac1398e0b1c09 0x1946e38011002e 0x14442878501040a 0x2e6059806f012e)) (q (w 0x2cc0c0c717102d 0x25c28785010172 0x6146e340b9840a 0x19424b84b50032) (w 0x2e4059806f012e 0x133c00c8dc480df 0x25e24b8883096a 0x2ce4038b0b1071)))))))) (q (q (q (q (q (q (q (w 0xdca05cc2d505a1 0x115c6d741dd8a02 0x23942c987b9108e 0x77443388711762) (w 0x77e280854d099a 0x211c0bac3b502e9 0x77443388711b7e 0x2eac0ef84d30756)) (q (w 0x12e41c584b70826 0x2a8a0efc559092e 0x17bc47483051ace 0x77c43c887303c7) (w 0x12dc25c85010716 0x69c70941df892e 0xe341da8d7c840b 0x250417a88ec843b))) (q (q (w 0x168c116866b1532 0x1a9452585ef1c26 0x38741c5854d0447 0x12d42ac80f106e6) (w 0x31c20eec49703ba 0x87420084d3025e 0x9260718497071a 0x299a135c5690ac6)) (q (w 0x2ec42c987b908ae 0x211c13584b50a02 0x9c62a684971752 0x21c4138855910cd) (w 0x77603781df03ba 0x11dc138c6a70811 0x14e467585930d8a 0xa9c4e28868854f)))) (q (q (q (w 0x21e443987f10bde 0x132c0ef80f103ba 0x23920eec06f0a9a 0xe46f341df8a72) (w 0x31c4153c12f09a6 0x125c2b485630802 0x7742b5806e85df 0x105e0bd837883bb)) (q (w 0x191c2c18dd70626 0x2eac57a8413159e 0x9cc6e184b70972 0x133620a86468837) (w 0x9ac4ae84eb881a 0x16c62b180f31b86 0x17a66eb84191b3d 0x125c2b185b1096a))) (q (q (w 0x17a22d8c0f11b86 0x10022f4cdc309ce 0x2b3a231c463099a 0x6a42c38647082a) (w 0x370c2318c71054e 0x153c24b841b04e6 0x118c2c284b488c7 0x9cc20d85b1092e)) (q (w 0x106e0ee806f092e 0x5d4231c12f09a5 0x6ac152895d0dea 0x100424b82c3057a) (w 0x794159866682eb 0x190430482450ebe 0x1cac3b08acf04ca 0x375c39a830b0636))))) (q (q (q (q (w 0x15a455481750802 0x12e45d58413092e 0x207a0bac497096e 0x37bc3ee88bb0a72) (w 0x5d407888271052 0x106c0ee806f0ab2 0x6a418d82c282eb 0x1bc2b5817483bb)) (q (w 0x106e30d8d4682eb 0x1bd4266c5690801 0x4b437a4587854a 0x1cdc26985690802) (w 0x143c5458587057a 0x12e45d584b70a2e 0x98c2374587892e 0x7141f481e904ca))) (q (q (w 0x23ac1da805b0eca 0x32920e2c95d0e66 0x1d243a287851bfe 0xec1f481e90722) (w 0x10e421a84d3006a 0x197c15182b3038a 0x1d7a159c2a70352 0xfa42de83910e92)) (q (w 0x10d421f80350076 0x1cdc0e2866709a6 0xacc15e830d0d6a 0x2a2c2c382a70352) (w 0x2eac25b85170a1e 0x38220e2c4970972 0xa8c18e823d06a6 0xb0c0f381eb0cc6)))) (q (q (q (w 0x40d58015057e 0x12e45d58517038a 0xbba0e2c497096e 0x197c25986bf082a) (w 0xbba159c2b7056a 0xacc25a82ef8a2e 0xace0e28497056e 0x1a142ce861b0b85)) (q (w 0x161e15c86c086a7 0x13b41de817909a5 0x161c15d830d063a 0x9ac1c883fb082a) (w 0x3cc638874b0eaa 0x12cc24b82b301c6 0x9ac4ae43fb838a 0x17ac36044ed81e6))) (q (q (w 0x1e14333869b1bfe 0x1d0c3a487450b36 0xfa40f485bd0722 0x10fc26980350076) (w 0x3cc2768439086a 0xa9c15c81a90966 0xae46ee80b1092e 0xacc25983fb054e)) (q (w 0x1bc0ba81c5092e 0x31c426643fb80ca 0xed402d83e6899b 0x9841398df489db) (w 0x15a42c3c4170a2e 0x23ac13181a48b37 0x7a43ac86670d36 0x134c01c803f0776)))))) (q (q (q (q (q (w 0x386c2008709025e 0x145c273850f092e 0xae4266859b0ad2 0x139c28b82ef0352) (w 0x71415983fb096a 0x5d4545806f00ca 0xf846fc4175892e 0x3240d2c4d319a2)) (q (w 0x6020e2c3910dea 0x140429081830ad6 0x2eac2ac87350ee2 0x125c25b84b90826) (w 0x6060ba806f0ad2 0x1c4a131c3b508c5 0x38041c882b38e92 0x134c01a803b07d2))) (q (q (w 0xbbe0008439086a 0x16c700803b09a5 0x1d5c4ae8713076a 0x3702177c00105de) (w 0x4bc66d84d30776 0x3bc3b782a709da 0x375c389874f01c2 0x12cc24b87570e66)) (q (w 0xc8e1b9832287c3 0x1404191851907c1 0x17a21fdc56909ce 0xfec13983e10a32) (w 0xf8640284e70ad2 0x158c2b482ef1285 0x21cc461884887f7 0xfec1c6837310d2)))) (q (q (q (w 0x6424b832301c2 0x692191c54d104e 0x257406287130e3a 0x641fd8aa905de) (w 0x208a0d2c5630ad2 0x113c32743738446 0x17bc2448dbf0812 0x21a443988490a4a)) (q (w 0x694205838d06e6 0x209c2a684970646 0x13ac0d243238716 0x12d4402832304e6) (w 0xc8e24b882707c2 0xc8c4028e11102d 0x168a191c0db104e 0x2ea440c43738ce2))) (q (q (w 0x118e070876e87c3 0x1bc032856b0645 0x1bc2ac818102ea 0x1a14314894080cb) (w 0x1f5c706883a8303 0xb5450c83828647 0x13ae2fe81c0899b 0x2052276c2730c8d)) (q (w 0x156403743238646 0xd4700451983b6 0x1f0a2cdc4d30076 0x10e42cd45b185aa) (w 0x1c0438187270e22 0x16002800101ea 0x18fc30c82650c8d 0x166e11085ea81eb))))) (q (q (q (q (w 0x13341c382511355 0xf8441144cd85aa 0x6bc15343e1903e 0x2c046ff870f0dda) (w 0x76c0ba84971b9a 0xe3420a830f07c2 0x1bc2a68175034a 0x3bc070851903b6)) (q (w 0x38624b851b096a 0x1f0c50c84cd0dc1 0x201440b85b11052 0x15340ba81250ad6) (w 0xa9e06d81db00de 0x1c8a187c1070fb9 0x125c25b89f70a02 0x205c0ed8175024a))) (q (q (w 0xa9e0ed8065054e 0x207a1f0c12f1a55 0xeac276838b1c5e 0xe3420a83e109a6) (w 0x5d403781a5081a 0x640708519024a 0x125c0ed82a7096a 0x161c1348416834b)) (q (w 0x7942d9875e87c3 0x1ad459481af0cce 0x1c3c1f08309062e 0x134c21c8e1b0eae) (w 0x125c66c8d2b018e 0x139c153812502ea 0x31e28b81db00de 0x9a413985690ed9)))) (q (q (q (w 0x31c4af81af84c2 0x6942738517000a 0x4940ba806f092e 0x38428c82a703b6) (w 0x71439b84d2800b 0x1c4c38e812d0e8a 0x2aa41fd875b0802 0xf82063c2ef0ad2)) (q (w 0x12e40ba80c70ad2 0x27dc651806f1756 0x125c00284b70a2e 0x7aa063c1db054e) (w 0x328c00d8015035e 0x12dc28b84b913ee 0x76c03782a7000a 0x76c03280c7092e))) (q (q (w 0x19623184b8800b 0x1494037c5350811 0x38607684b6818f 0xe24092c33506c9) (w 0x26ac5be4175870e 0x5d60ba827d0512 0x1b020d2c08f187d 0x6be18282cd1492)) (q (w 0xb4c0e2cbcf036e 0xbbe0db8b84854f 0x1f545e780e7160d 0x12d41c582a687c3) (w 0xf8406d8deb092e 0xa9e4558deb01b6 0xd921f0c5f306c9 0xfee1c183890512))))))) (q (q (q (q (q (q (w 0xa9c20bc9990f85 0x143fa42a79156 0x19d41b286de88c7 0x2f3c16683350cde) (w 0x36c16f854d036e 0x211413584b48a33 0xb7c24b880f13de 0x1dc0ec458781b6)) (q (w 0x17cc10181fb140e 0xa5c16f83650366 0x161c14b838706ce 0xa9c231851905be) (w 0x1b0418283fa8b0f 0x125c25a82491536 0x16c62b1856901e6 0x27bc42382490969))) (q (q (w 0x125c2b485630b62 0x14642c3880505be 0x926153846301b6 0x14660d985f30b55) (w 0x20522b4c4cb1389 0x27bc42481c504d6 0x92443c84b50716 0x118c16f849701b6)) (q (w 0xb420e2c8ab054e 0x71440b41af835e 0x6be0db81ae838b 0x3b44058b1b12f9) (w 0x12dc06d87c317f6 0x7142a684970ab2 0x23841c342499bd6 0xcf4196826b86ca)))) (q (q (q (w 0x36c45542a787f6 0xcfc29c88ba8b0f 0x13343f980f10fb2 0xd9437084b701b6) (w 0x1424b87fd17aa 0x16c616f82a6899b 0x7142a68559099a 0xbec47044cd8492)) (q (w 0x14e448f838302d2 0xc8c07887f1067e 0x21a416f813901b6 0x1d8c65388e08647) (w 0x15a419184b68bd3 0x125c12484cd1006 0x71640b81c5000a 0x31b2124c0ed0f85))) (q (q (w 0x2640184323960a 0x15a618a86c0899b 0x209a30cc805104e 0x197c15d41af835e) (w 0x1a860c487c28c87 0x36c00281af0fe9 0x125c25a838b1156 0x1a8e04487aa835f)) (q (w 0x1448086a10389 0xaea0d7c1af0562 0x178435e865f1306 0x201430c83150d7f) (w 0x7140d784b50716 0xc4439441af892e 0x6bc4134619860e 0x190e32186bc835f))))) (q (q (q (q (w 0x31ea37cc08f1505 0x2b1c314862700de 0x1be35286851282 0x68c25b80e71bf5) (w 0x6bc0e284970f86 0xbbe1c582ee838b 0x36c25a846305b2 0x7160e284971156)) (q (w 0x1bfe0908cb709a5 0x207c0788b1b0fb9 0x71425b854d100a 0x6be2ac81af092e) (w 0x5d20e2c40d159d 0x62440b470385a6 0x1c2616c89ee8e0f 0x339a388c559103d))) (q (q (w 0x304a38bc1470106 0xcec135471d836e 0x84a135c3fb0656 0x205a1fdc281051a) (w 0x23343fa87dd04d6 0x1404543426b800a 0x209a0d7c1af0e22 0x23343fa8817054e)) (q (w 0x32143e142a7800a 0x52a38fc1af0e23 0x15f2391c8ab01b6 0x15f6563895b08a6) (w 0x233c44181210e45 0xa9a391c139000a 0x6bc38f87230a1e 0x196412883308e47)))) (q (q (q (w 0x17d423f8d130d8e 0x17d60c8872284a3 0x2012391ca030f85 0x22e4231881702ea) (w 0x13c20bac71f000a 0x1a646fe47318d32 0xc6436086bd082a 0x12d4062809701de)) (q (w 0x133c01e8139096e 0x170204bc883092e 0x29744d686850c52 0xecc0db8bb51042) (w 0xeac5e588190fba 0x240418780050fea 0x133c28d8121000a 0x201404b8883092e))) (q (q (w 0x125c17784b4812f 0x118c2c380051202 0x192187c8050e3e 0x4bc26783ad05de) (w 0x2f2c4138df31032 0x220c0908463092e 0x17d40ba8097061e 0x1438f8901035e)) (q (w 0x7e41278a6a85df 0xcc40078077039e 0x42c41388bb058e 0x220c09082ef01f6) (w 0x1424b890108c6 0x1c7c04b830f0a02 0x19204bc1af02ea 0x142424b83ad043a)))))) (q (q (q (q (q (w 0x25e04b880480cb 0xa9400d821d014d 0x125c15e82c30972 0x17d440f41759bba) (w 0x25c078826a858f 0x27dc13542ef8e3e 0x1c7c15382ef0e3e 0x87470d84b484d7)) (q (w 0x1e8a153c497075a 0x2062177c7f91256 0x634177830f9966 0x1bb415380db0242) (w 0x37740ba80e301e6 0x5d601e8005062a 0x22ec2e381d1068d 0x208434285390b3a))) (q (q (w 0x1f7440c83b3054f 0x32cc07883ab104e 0x5d409080050fea 0x220c24b84cf01b6) (w 0xb1c38f826b035e 0x28b470742ef812e 0x209c40c8cef0b22 0x125c25b85010633)) (q (w 0x209c15387dc8b0f 0xa9e1d585870766 0x1424152821d0631 0x5d423182a713c6) (w 0x1c7c0d78883099e 0x12e425b8501058e 0x25c135849705de 0x182432240979052)))) (q (q (q (w 0x6be2b5809682eb 0x9ae28387470ccd 0x80a153c1af0e21 0xb1e0db8ca711c2) (w 0x3ec085800f00ee 0x22e40d78e1885df 0x118c17782a7000a 0x205c00282a71172)) (q (w 0x22d432842a7900a 0xe3c69942ef901e 0x37c07586f48633 0x161e30686d28a13) (w 0xfaa2fac9ef1031 0x48438b471f881e 0x118c16c81af1106 0x125c34b826a8e2f))) (q (q (w 0x4b40328e2484d7 0x133c01e8a7f06be 0x125c25c84131106 0x64404b80db1156) (w 0x1c5e15381af0e2e 0x118c16c8bcb1031 0x6bc44187170242 0x1c5e62a881888c7)) (q (w 0x1cde1af81831c49 0x25c24b84cf14fe 0x6743ee473f8826 0x22ac25c873f0e87) (w 0x6bc23180db020e 0x1f0a231c2a7092e 0x118c15380971916 0x87c15d42a7900a))))) (q (q (q (q (w 0x1b4c697837888c7 0x1d1e20b84b88e7f 0x9aa3a6caf906f1 0x6b210ec21d054a) (w 0x1aec161821f0036 0x1834320426b862a 0x3cc3768e1a8e9f 0x1d7625c84b501c6)) (q (w 0x4a446787170f85 0x386c10e870f04d6 0x369409084b30a0e 0x28bc21d875d0d2e) (w 0x87624b84cf007a 0x2bac07180f31289 0x87445784b71902 0x133c517803d048e))) (q (q (w 0x125c34b88811106 0x6bc1538097000a 0x51c1f586a2843b 0x63470f806d081e) (w 0x9ae5e5813906be 0x5b421782350145 0x22440b8def1b52 0x14040a3826b0106)) (q (w 0x1b438f426b8fba 0x23341af818d1c3e 0x1bec659881904d6 0x3cc01e86eb0dea) (w 0x133c06d80e301e2 0x125c44181210972 0x6bc1538097000a 0x1b610e88270272)))) (q (w 0x64406d88cf0295 0x207c44181210972 0x1424b813900da 0xac424b8747035e) (w 0x104c39b406d854e 0x22742f7837284d7 0x133c1358096885f 0x9ae0c881af092e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(3,220453289377796),(14,62871669684270893469147278),(36,13825794191),(50,230283144579932643653817876486),(54,6235467922408204836932),(55,9408979015306290381018),(64,923348437818286213),(75,69276212584533),(80,66498963782544987180384389),(83,25692699257109127823933444),(88,563000536124137532),(89,475422778704764485921533329460),(90,222855504012178968678792224774),(92,7121289988698641997972),(99,139103322218702),(106,12081062043),(108,968373436022988947),(112,414377900465627161),(122,7423673909982550660257605707481129),(127,99516339626118),(146,1148524020670898357),(169,9224371956933029240979),(177,8154397711225463095432),(186,4169432591649823129647),(192,1148557008704356527),(210,8892344063958235553945),(215,57180980699221),(226,37480722203630075017469996),(229,2140029502325107515398),(235,9076838540037124849798),(238,238715522013962260),(239,1139543211977023645),(241,9335137989766662234132),(258,139104395755557),(261,37479061866046405432672284),(270,761177063482384469),(273,1148557009375445188),(282,1067474069576982676),(283,999917325045104775),(287,69825296998447),(292,83568588398613),(296,9335178533708785852597),(298,2040023),(305,47834259333127),(309,37480537749703435808710721),(312,139105066926284),(315,4169459613796873543697),(329,8892267487367984693388),(339,57180443811892),(343,900799097895395409),(345,2662693),(355,869295895300350088),(365,136901614182452),(375,8781460923784018919476),(383,869294245831483545),(384,1148539965200294043),(391,761192459732680776),(396,27203967239142594794635270),(401,88859885128367218314510359),(403,37478951172067865758367772),(408,139100905971886),(417,1139543211641315501),(419,139100905914525),(421,1135012671898681519),(422,1135012671898681500),(425,140203907670182),(428,1819524072808636460),(434,140200686117036),(437,17047224511),(438,1035950524204638342),(441,16846258372),(460,1040453574142902404),(481,9076870067985174880457),(487,999917328669024391),(496,1148550412037005503),(509,132503634845865),(512,224306412503116),(523,98966247743509),(525,1148555360108077246),(534,905307647540011140),(535,139104395952324),(542,38387453479846891496267846),(544,968384434159108228),(545,572019280922140745),(561,490925348289396781),(566,1148557007965765789),(592,14757823148216879308818),(614,59243416400319521383055493),(622,122060220711062),(625,1013428127551529110),(629,9335119953376042066052),(630,4169450606598088564777),(631,122060220457095),(639,9408852908469007302810),(644,1842018978516606982),(652,132504305901737),(674,1135030266232471708),(677,123709957988553),(692,563009333223759925),(702,77078356160942575187574974),(707,572024230469156911),(717,1639371844329504829),(728,1148557006153785497),(738,130857387475110),(740,99517144965267),(754,309519165997544756920166334510),(756,1139516820946329769),(762,828755250437587016),(763,54432000286740),(767,124258572673188),(780,1819489987679658030),(801,563000534983155748),(832,2040039),(839,16711868600),(848,1245249),(855,9076816018191502762162),(863,7231686686777123766325),(880,140203706269886),(881,108313439240333),(883,2804229396311381688324),(884,213856219611140),(885,216055242866692),(886,218254266122244),(887,50583239548948),(888,213858904293420),(889,222652312633348),(890,224851335888900),(891,81919790981188),(892,8892344063958369771673),(894,626468994619173821207710130247),(895,7416473906180459782226),(897,140200686035113),(898,3350805),(899,1572889),(900,905323042246434964),(902,3219749),(903,3252517),(904,83569192656981),(906,3350821),(909,3252519),(910,127006747828393),(911,3837341644433029365768),(912,216057927548972),(913,85772108210197),(914,217707194990636),(915,213861052039244),(916,222105241501740),(917,224854020571180),(920,4612109407376003186714),(921,216060075294796),(922,220458121805900),(925,76472675527315822027464798),(927,7423676388582859890083266424193084),(928,113811198795911),(929,10469777473),(930,3252549),(932,3318085),(934,4686022469615054454831),(935,4685981960860726591535),(936,30830929165428868883472390),(937,3318087),(939,222657145061452),(940,26643054691),(941,217709342736460),(947,3318097),(953,3318109),(955,1148550412171428044),(957,8338811117012024787004),(958,140202833862860),(959,8892371098750474723463),(961,18135842856281024290144260),(966,18135842856281025699545094),(969,1085491219550249096),(970,1085491218744549509),(971,626470505776538447226625925276),(972,623994624664841926109983637652),(973,132507124900045),(974,1139548160584810669),(1032,9150274193224595308596),(1085,463922444504809545),(1086,463924093772251215),(1087,131956831363177),(1088,69827377741886),(1089,51682885672982),(1090,563009333223923780),(1091,69825297276990),(1092,959367887847760019),(1093,110511187443849),(1094,572013783363952665),(1095,382838957635182617),(1096,7121289988699581522068),(1097,1139511872942645421),(1098,1148536116574019782),(1099,130857387319462),(1100,572024230469492798),(1101,140203706269907),(1102,139105000104156),(1103,139104395944149),(1104,8117549263472565567628),(1105,51682885394454),(1106,959353042293014660),(1107,990909030104014982),(1108,140204713017564),(1109,50583374045204),(1110,1148541614467727510),(1111,69827377725500),(1112,959382182841196677),(1113,270245118056046617),(1114,1067452076055724084),(1115,139104798736604),(1116,833250047998459944),(1117,140204712886460),(1118,990909030104211609),(1119,140204713058524),(1120,201766424133708),(1122,1148557007965921461),(1123,4464621033075656753200),(1124,8191322753158112985223),(1125,106115288473640),(1126,101715093749800),(1127,101709120864280),(1128,1040449724912705683),(1129,572017632124526614),(1130,1148550411969757359),(1131,833265441161150488),(1132,1139527817807634633),(1133,140204713017532),(1134,1013428127148482695),(1135,1112492474403037332),(1136,106115355779241),(1137,959379434061930644),(1138,132506252443849),(1139,84122639433780),(1140,139104395952316),(1141,3320765255823988736044),(1143,846777897163399315),(1144,959370087072440467),(1145,117110136283270),(1146,1139548159443738805),(1147,120960709206164),(1148,1139548159779184797),(1149,1139531664621707438),(1150,1139527817807241364),(1151,121510330744989),(1152,101715093651496),(1153,112713432350856),(1154,105015844151461),(1155,959379434061930643),(1156,47834460618772),(1157,69825498669118),(1158,1139534415481462938),(1159,1139534415682732237),(1160,139104396099760),(1161,139103053660317),(1162,46733808001044),(1163,123709018398917),(1164,968358042658717828),(1165,118207768879236),(1166,8892199939422498898056),(1167,1139516820946288797),(1168,563017029805056029),(1169,563017030140600349),(1170,119861063303365),(1171,117112082866324),(1172,117108257235078),(1173,905307647808536721),(1174,905324690440110225),(1175,117112082473093),(1176,15168315597),(1177,136901613223960),(1178,86321931657350),(1179,828748653367722117),(1180,124259109773476),(1181,45633759518740),(1182,83023128215684),(1183,33854018585810625662386222),(1184,1148557009711120606),(1187,1062973763048087634),(1188,95668719894569),(1189,3320792278522472734724),(1190,1135039062660972740),(1191,76171182140342292813521032),(1192,572010484829143110),(1193,139103389196484),(1194,139103389196452),(1195,869295895300423853),(1196,109413085282471),(1197,1148557009711120574),(1198,3320765255824928448516),(1200,69827377856604),(1201,54431530385428),(1202,9335160511064878760114),(1203,436895898602479645),(1204,139104127500494),(1205,382851601616109593),(1206,106115624206397),(1207,4612100396326712680473),(1208,8892402620099441590445),(1209,132507124760749),(1210,140204578291884),(1211,4169401049959085973512),(1212,563017031214440493),(1213,4169292949822187552793),(1214,810733700538114069),(1215,130300517498972),(1216,1017903684128817244),(1218,13154230309),(1219,414377898519330836),(1220,106115489980583),(1221,1017903684128571477),(1222,138001393885276),(1223,954878033391034500),(1224,887308094182588581),(1225,33854018585804027250196524),(1226,563017029805252677),(1227,4132561614353581309996),(1229,6936804533563104067718),(1230,1040433780048076967),(1231,105011884277870),(1232,1067469673342738564),(1233,414377898519330841),(1234,4169432588350818664516),(1235,563009333223923732),(1236,3837251568591855493145),(1237,106115557138606),(1238,103915996954781),(1239,68725651431484),(1240,563000536661000252),(1241,382843355278901268),(1242,382835108740366361),(1243,8117414155483744444549),(1244,139103388934308),(1245,105563586043929),(1246,69825297104947),(1247,436895898602676292),(1248,85768417288277),(1249,314473646348514927369418973228),(1250,139652338819167),(1251,108311694352518),(1252,117112149426308),(1253,99516876472454),(1254,124259109470341),(1255,7268863942938726662278),(1256,7674638263315883761806),(1257,68725651243059),(1258,563000534983155732),(1259,120960574529669),(1260,117111948648584),(1261,120960574963913),(1262,436896998315434013),(1263,7674552683927042113669),(1264,1062973768954380456),(1265,382841706011574301),(1266,1108007568553975958),(1267,1108009767241474203),(1268,69827176357953),(1269,563017031214342189),(1270,9298023808193998979227),(1271,905324691513876628),(1272,828761849185075333),(1273,67625669918740),(1274,118211795779732),(1275,562997787881611284),(1276,132507124736176),(1277,572013783363952662),(1278,495453140528291910),(1279,4058752127208035762198),(1280,869299194036658321),(1282,1148524020469530769),(1283,1148550411970207920),(1284,1179673),(1285,562996688168656916),(1286,572024230469492830),(1287,1108012516356202662),(1288,8117414164280441471121),(1289,77077544414117043620905126),(1290,9076811512392852299974),(1291,1040455223679312073),(1293,106115557081245),(1294,623989790068521251448236376220),(1295,8117414164280978415764),(1296,38387490413869084560539692),(1297,3837386689776091471910),(1298,1148550409084141749),(1299,554003234286264390),(1300,563017029335351325),(1301,123709823754441),(1302,139103322087625),(1303,69827377872990),(1304,132506252460239),(1305,132506252402895),(1306,123709756727453),(1307,9076870067985173766183),(1308,4300366067607097568816763971485840),(1309,6936804533563037032601),(1310,869299194036609191),(1311,140203907670214),(1312,463922444504735766),(1313,572025877857533981),(1314,846777897163235461),(1315,1035937873579024425),(1317,139105000104124),(1318,69827377684542),(1319,1108012517093875847),(1320,1139516820946329748),(1321,959382182505652377),(1322,572025879736934494),(1323,1022420481855627428),(1325,4169432575156343152648),(1326,1022418282630906004),(1327,968391031027835033),(1328,139103322087612),(1329,1148541614467629206),(1330,127008023036070),(1331,3837283095438514528273),(1332,4058752127208035786790),(1334,1085498366040318128),(1335,1040445876621869191),(1336,14362534021),(1337,4685981960860727042096),(1338,9408965512753543889007),(1339,572025877857574941),(1340,8117414159882394960005),(1341,1139540462862303355),(1342,76472675504764283819761758),(1343,69827377684545),(1344,9408947495607329104049),(1346,1139534415078768788),(1347,15101296735),(1348,139101174472878),(1349,562996688168853533),(1350,1135011022027219100),(1351,135255904018630),(1352,959382179284066437),(1353,69827377872958),(1354,9408979023552426016954),(1355,138548934615101),(1358,1080973869852729385),(1359,6789163011584847675527),(1360,138004548583588),(1362,14647106647829904506884),(1363,14647138180724011745284),(1365,17046183999),(1366,1085491220154384591),(1367,1148550411231920335),(1368,8117526758668903694468),(1369,4464621031974131597329),(1370,9408924972108412747945),(1371,1148524020201029807),(1372,4462657519994195737160312458649670),(1373,860283745827127432),(1374,3136320334185749331972),(1375,4169432588350818648072),(1376,9076766473646993752159),(1377,382843355748802580),(1378,31131979875570177766735876),(1379,1148557009710989502),(1380,106115355779217),(1381,869298094524989503),(1382,1148555360442638431),(1383,4575283472122610548780),(1384,50583642480660),(1385,53332421550148),(1386,1148557008100319422),(1387,1148540514956067020),(1388,139102986404027),(1389,887303695062114436),(1390,7674777890300112208007),(1391,140204712763580),(1392,1148536116574019785),(1393,5131994380165357688429141639807056),(1394,8301940153461960220805),(1395,121501739794452),(1396,8523595835),(1397,69825297096763),(1398,19345063877848428137775132),(1399,2804224892711754342406),(1400,106115489988671),(1401,68725651243067),(1402,292763115857453076),(1403,9408965508355497582782),(1404,69827176046639),(1405,167679415926828),(1406,33852284393686771224117264),(1407,33853465129440271045066768),(1408,68725651152941),(1409,68725651284027),(1410,468430992672219143),(1412,1148550411634475184),(1414,9335043410325660934292),(1416,1148550411634589886),(1417,130857387614409),(1418,9408924972110828986569),(1419,139104999932013),(1420,3837283095438648746009),(1422,14610325770565971460142),(1423,69826370846779),(1424,9408979023553701355727),(1425,1148557009375166637),(1426,68725181653069),(1427,4132561614353581310013),(1429,117111478722707),(1430,50583642480708),(1431,9335115471767049961629),(1432,9408947495606255362220),(1433,1148550411634450625),(1434,113261375807631),(1435,132505782591689),(1436,139104395690171),(1437,1824027674583752780),(1438,132504104681649),(1439,138544975421525),(1440,981902929958609095),(1441,968391031363379333),(1442,932355637073027208),(1443,114362699792517),(1444,959382182505652371),(1445,77078245480486929828659406),(1446,77078356133924276226678990),(1447,8117490733720443977873),(1448,9408965512754818957487),(1449,1148557009375371469),(1450,2089209),(1451,1144046262788169905),(1452,33853944681730844303654916),(1453,2271899774345981467347977513771069),(1454,69519728665474378209755270),(1455,468430992672694351),(1456,140202431144134),(1457,42374132388109497791028127430919815206),(1458,563017030878896181),(1459,508960090515800137),(1460,905324692319182981),(1461,1139534415078654100),(1462,1148550411634352305),(1463,609136020865038158979241525385),(1464,13154680941),(1465,828748653367795845),(1466,14610226678178284904519),(1467,124255820685381),(1468,508963389319012425),(1469,572019281996005438),(1470,1148524020469530796),(1471,1148550410023805104),(1472,1035937876733272169),(1473,101165338624135),(1475,16577495204),(1476,2576145822525718206518734099038252),(1477,132506319233197),(1478,8855193826645483528232),(1479,139102516584605),(1480,76472675617387814239641748),(1481,15839584420),(1482,15839584452),(1483,1108003720128938134),(1484,120960574890132),(1485,1148557007496159389),(1486,1842020078028251140),(1487,232759931426677612220204130308),(1488,161084493905996),(1489,120960709206212),(1490,4169432575156343218193),(1491,1085497267669508272),(1492,132506252460233),(1494,7121289990349050306708),(1495,990909029500035205),(1496,1085491220154384529),(1497,1148544913740783817),(1498,846776247090618516),(1499,1148555360108077278),(1500,123709958094929),(1501,1148548761964372158),(1502,1148550411231813822),(1503,936859236700463237),(1504,83022926889047),(1505,1040449725517054102),(1506,950367285595668612),(1507,1139540462862344349),(1508,9335137974922450903197),(1510,1139548159443738781),(1511,869298094323605652),(1512,1040449724913057928),(1513,9335178530960543547549),(1514,140204712665261),(1515,123709957988497),(1516,1108003719927685270),(1517,1121518367436087446),(1518,139102986543292),(1519,136903627645081),(1520,117112082899092),(1521,16711688345),(1522,1013427027905642644),(1523,1108007568553951367),(1524,1121518367436087431),(1525,139104396001444),(1526,123709823778911),(1527,2040019),(1528,1139547610023633044),(1529,1139528917520589001),(1530,1139527817807241369),(1531,1139528917520195737),(1532,1085481323140251784),(1534,1040442027995627655),(1535,1013427027636887700),(1536,1013431976714674377),(1537,21103259213192929372145870189560504326),(1538,572025879736934462),(1539,1085497266528460975),(1540,1148541614803312848),(1541,120960574455955),(1542,1013428127551135879),(1543,138554573168781),(1544,117111478493331),(1545,15503753380),(1546,869298094524932241),(1547,1085485721992159433),(1548,139102516814029),(1549,7674750867053080682629),(1550,1135039063399170237),(1551,1108007568822427783),(1552,4169459613797343305769),(1553,7674768869354344947848),(1554,1139543211976859805),(1555,1148557009375109277),(1556,9076838540037326160007),(1557,1085497266461343919),(1558,64987400661665223802036359),(1559,1148550410090963120),(1560,609136020754357694537387278470),(1561,8117436686676624883865),(1562,8523224517304988532871),(1563,990910129817165977),(1564,120960709206217),(1565,1108007568822427798),(1566,15839420612),(1567,1085491218744901768),(1568,905324690440110215),(1569,1067415241073754160),(1570,626473225859542464713911304240),(1571,936859236566376601),(1572,1139534415078768836),(1573,1148557009039925461),(1574,7859141737249454194841),(1575,1139540462862327995),(1576,1139548160517439581),(1577,1837521980522930254),(1578,905324691513876630),(1579,3763397025106856566790),(1581,1148550411634532553),(1582,846779546632364201),(1583,76473450484245343721824413),(1584,47834460635158),(1585,1148548762367180998),(1587,8707881120222623891621),(1588,1062973769558425768),(1589,1139514621720789020),(1591,37783433377475084505653318),(1592,1842018980395655174),(1593,563003285440069692),(1594,1013429776953229513),(1595,123709689569481),(1596,1080990362527146057),(1597,1139548159443722414),(1598,6789194545579406041221),(1599,572025878662783005),(1600,563017029805056045),(1601,69824827506713),(1603,563000534513369133),(1605,69824827367449),(1606,15838257189),(1607,121504558719036),(1608,9335065929424987136153),(1609,950360688592978068),(1610,139103388999853),(1611,118211795820692),(1612,1148557009174192318),(1613,959372835650085017),(1614,4021858626415561875526),(1615,136903627546777),(1616,572025879535558743),(1619,106115422920873),(1622,1139548159779242141),(1623,1130524467044843668),(1624,77078356160951919358492861),(1625,905316444102901908),(1626,15101296847),(1627,110514073043015),(1628,869287647083921541),(1629,954875284611965093),(1630,1139543211977056432),(1631,1139534415213011092),(1632,1013427028240867476),(1633,3837386660635610390535),(1634,139101979844796),(1635,123709823721617),(1636,995412079304810661),(1637,463918595274121235),(1638,4058752127208774099017),(1639,954862087519248519),(1640,463918595878494230),(1641,9408839397120100843670),(1643,563017029335531597),(1644,15717068780756244143063044),(1646,968375087102369939),(1647,7859141737248514539653),(1648,10470162529),(1649,1080973868241920017),(1650,563003286044188752),(1652,9408852905719624155286),(1654,508963937866604583),(1656,1572961),(1657,122060220211335),(1658,69826371084375),(1659,69826371051545),(1660,50033618206745),(1662,123709689569425),(1663,139104999932077),(1664,1144037465621504206),(1665,1819479540909793286),(1666,135804451725513),(1667,27203967239144242988359686),(1668,1085498366040055973),(1669,18135842874295424141901830),(1670,122106193749516061940129836),(1671,4169459613798484222000),(1674,869295894964846749),(1675,122610379243724),(1676,140204712665279),(1677,1139543211977023664),(1678,76473265962750964663812252),(1679,29017651170518961356374044),(1680,58337533764408135539343493),(1681,905329640121507973),(1682,572004986935435337),(1684,1787942797505085444),(1686,1783478785128718412),(1688,562996686692458525),(1690,7822338331541218197657),(1691,963883583378350217),(1692,1108016365720846471),(1693,459421593857802316),(1694,101165338615944),(1695,382835107062530056),(1696,14905532195049400811564),(1697,959367885968441477),(1698,3837386685927331012676),(1700,7933059319581075726472),(1701,69823350931504),(1702,707149264204136582),(1703,1013431976244936861),(1704,1139534415213011140),(1705,179771359150084),(1707,68726725238869),(1708,1112492474403037348),(1709,3837251556495415607321),(1711,126457193283751),(1712,279808000370424894123485380652),(1713,69827377856572),(1714,2576175538225075449395465706487852),(1715,90713736257556),(1716,4058752127208505663561),(1717,4685981954812607651913),(1718,382843355748802585),(1719,959367886237016214),(1720,4169450606597887303728),(1721,1035941177416278159),(1722,572025879736934465),(1723,68723436593188),(1724,68725584339012),(1725,200664764760108),(1727,69826370871355),(1728,1116994423688986677),(1729,3837283095438514528281),(1730,1013431976714641553),(1731,3837206520499544596488),(1732,508942496182009897),(1733,68726725271643),(1734,3837161480654375944197),(1735,68726724976693),(1736,14610393325660497461292),(1737,508942496182009901),(1738,572019281995948057),(1739,508967238012370989),(1740,123314603060305974304391213),(1741,108307734503444),(1742,4501284810151336255514),(1744,4612235519711716900941),(1745,38387564232378275183771710),(1746,563017029469773901),(1747,1148557007965921437),(1749,554003234286264358),(1750,4685981958661636603942),(1752,468430992672546863),(1753,4169432579004164341805),(1754,436895897461628957),(1755,7933036810931673301127),(1756,14647097629632178044934),(1758,391835709247488007),(1759,1085491218744918212),(1761,508963938873499696),(1764,30830597097011191943839748),(1765,1819487788455018533),(1768,441403896880578610),(1769,572025878461669447),(1770,572025877991931983),(1771,37480242601799905253621788),(1772,12839492374438441771036),(1773,807167736690847856388574085126),(1774,68725584339004),(1775,88859885123832280323784710),(1776,1013431426824650909),(1777,123709890871453),(1778,105011884302446),(1779,3837242545447534395399),(1782,76473265944723366846775390),(1783,139100905013276),(1784,1139510219983683612),(1791,1783487578738401321),(1792,88255421988844984502124548),(1799,1148541615004565708),(1801,139104395755684),(1802,1139516820744962201),(1805,1783494178157273166),(1807,15053115172981817532478),(1808,4021858607171692167176),(1814,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c4228bc90fc1 0x1946f746a39056 0x133c39d812d025e 0x220c13588cd102e) (w 0x6bc04b8005092e 0x874413806d0a02 0x125c65b84ce80cb 0x23c036838b035e)) (q (w 0x6bc38880651032 0x197c0be84f080cb 0x349460183191c3e 0x31c407184b5071a) (w 0x125c25b84cf007a 0x22ac09080db061e 0x1f0c0d780971106 0x125c153806501c2))) (q (q (w 0xf92002c0050fea 0x41c4f74065881e 0x16ac607803080db 0x1f9c07387cc8063) (w 0x3861108aec812f 0x29d20d7c4131bad 0x143c25b421d8a9a 0xa9e0d989b884d7)) (q (w 0x1022187c61f0b85 0x123c2cb46fb890a 0x1c5e31286548e23 0x26c239bc077001d) (w 0x1814513473b8716 0x1d761a28a3a8e8f 0x84a3afc5fd0425 0xcc462e8a571372)))) (q (q (q (w 0x1d860ff82030496 0x1cda3b1c1b7011e 0x26842d247378106 0x41c4d682d08ecb) (w 0x1cdc0db87608ed3 0xb44d047378b92 0xb34016c5a70b4a 0x17923b0c66b0cde)) (q (w 0x9ac41345e58bc6 0x10dc320476b892e 0xe5c2d5476d8c8e 0x16745f5476f8be2) (w 0x1cde16c87368ef3 0xb23d1c4f30a85 0x1022455cbcf14ae 0x188c17748c3878a))) (q (q (w 0x1acc199834707f6 0xd743a642ef8c6e 0xfe422283d88e9b 0x189c1ea48ed87ea) (w 0x6e41cf85aa9287 0x257e00d8ac2928b 0x220a4c1c24b03b1 0x11441f849998ad6)) (q (w 0x145c28388ea9343 0x280e09489989373 0x17aa50cc3051595 0x245c0d24a279af6) (w 0x162a0d2c4890df2 0x120c2cb46f99bb6 0x28ee23f8658922f 0x205a524c2e50d25))))) (q (q (q (q (w 0x1f0a52cc82914fe 0x69c1604a499492 0xa2c13f821294d7 0x182c3b98d0c94eb) (w 0x10220d7c1af0a42 0x14e423645218892 0x2a0e1af8b7a88db 0x247c19f827d11f5)) (q (w 0x2a6e24184089533 0x1e5c3538aa388ee 0x125c6684797913a 0x2d544144aa98252) (w 0x6042928c7a9597 0x1be3528ac700de 0x205a0c0c0f10fe1 0x2c1e3e18aed97c6))) (q (q (w 0x2c2e34982e1102d 0xe241c1824d11f5 0x2c6e3408820961f 0x32b2594c06914b5) (w 0x19a440f87dd1bde 0x2eae5f187c2970b 0x2b1a5e4cd190dbd 0x2f2e35286dd08a6)) (q (w 0x201246fc8df1009 0x62c5834bcf8672 0x300e292840897f7 0x1a34583817f1709) (w 0x7743c64b8597f6 0x2b1c5e58d1697f7 0x2b7c45d8bd506ca 0xe0c115836497ab)))) (q (q (q (w 0x316619f891f11b6 0x331262ec61d0c9d 0xbc4c883a9067a 0x16742f785a30b4a) (w 0x2e165c288249323 0x13ae2d184eb0b4d 0x29c408f85391531 0x6fc2d34a719a7a)) (q (w 0x33141d44a99873e 0x236a636c1bf18cb 0x31c43aa496992d2 0x1be624b84b70df2) (w 0x10ec36886950d91 0x140428685030ea2 0x2544441803d0df2 0x196237cc4970aae))) (q (q (w 0x2cf41cb840908e6 0x31723aac5a30d4e 0x14d429284090bde 0x1be440f88e50912) (w 0x321625782b11322 0x2a24644c61f1221 0x329659c8b3c9947 0x32265448b3d1911)) (q (w 0x32166428ca9865a 0x1fd2655ca9d0ff1 0x3214656c8230bb6 0x169a642c005170a) (w 0x315265bc38b1ace 0x207c2fa8a7194e2 0x23c15884cb095e 0x321437c881905be)))))) (q (q (q (q (q (w 0x238410045f58f86 0x1be404788188df3 0x17d419e832d133a 0x17d63e18c8505be) (w 0x292c59c86710ea9 0x17d441047558bde 0x31563aa89908beb 0x321640185db10e5)) (q (w 0x32145eac68517a9 0x18a464c4c5598aa 0x321466acd191512 0x15f262acc551952) (w 0x346445d8ac709e6 0x132c2c088290d0a 0x21a453889ee8afb 0x16c4424808f05be))) (q (q (w 0xac426584af0afa 0x29c631485c28afb 0x23c2ce88490d0a 0x2a24470899d0402) (w 0xb7c2be833d065a 0x15f615884af18aa 0xcb45448b3d11a9 0x176c43585ef1496)) (q (w 0x16c43ff48d58d4a 0x17d42be886f11aa 0x15f65c280050f86 0x16942d18c6d1011) (w 0x12bc2ce85ef0eaa 0x176c3f945b18afa 0x16c465645f5901e 0x17d22d8cb85000a)))) (q (q (q (w 0x16c419683391912 0x16c62be8b85000a 0x7ea2fac1b70ef1 0x6dc15388e1133a) (w 0x235c46ac59d194e 0x16c42be81db100a 0x176c3aa886a8b63 0x31543b187fe98ab)) (q (w 0x210c40682d50672 0x2e1400285b10f9e 0xce4636457d8afa 0x17bc4c885a50b46) (w 0x2e0440085b18b3a 0x6e463285a28ec7 0x26462ce8beb0bde 0xe2262ac823095e))) (q (q (w 0x1f3c632c29705be 0x17643b18c5518f2 0x315625783db0bbe 0x208441182971945) (w 0x177c2ec876318aa 0x14257857d07b6 0xf46e4457d970a 0x220c2c580c501de)) (q (w 0x155c24b84b712a2 0x176c43540ef8a22 0x6e46094c558ffe 0x1d543e84c6d873e) (w 0x1d544004c858f8e 0x31944114c898ff2 0x17542e68c851912 0x31962be8b85000a))))) (q (q (q (q (w 0x1be637c82570ca1 0x23c5448c858bde 0x1f643f586a311c2 0x1a8e19f832d0d66) (w 0x32263fc8d1b0ff9 0x322440c808f1909 0x2a2443f8b3d13ba 0x1f0c3518005065a)) (q (w 0x175463285ad119e 0x15f45c280050b9a 0x2a2447086f88d47 0x22e440788b5011e) (w 0x1a8c40487c10fe6 0x319419c832d0d66 0x2e1400285cd0baa 0x19c44a346a38afa))) (q (q (w 0x17bc4748a4b0a02 0x2e142e980048df3 0x36022bec57d0d46 0xa9405346a383b6) (w 0x20643aa8822814f 0x20a45ea887e8fe7 0x280c00287f30c6e 0x32da3f9c57d170a)) (q (w 0x10ba45cc9090b3a 0x125c484838b15ce 0x21fa573c97d128f 0x2b9c40280051172) (w 0xce419f897d060a 0x1fce2be8b850fe6 0x2a2245cc23b17f5 0x26444bec6510c3e)))) (q (q (q (w 0x203c40688b5052e 0x251c41148b58d66 0x22d407680050bb2 0x177c2ec85d30ec6) (w 0x15f42578b85000a 0x22aa2bec7f307b6 0x12bc3b182d3036e 0x17642ef833907b6)) (q (w 0x1fcc2be8b85000a 0x1d8e30e84088afb 0x29c22bec57d102d 0x1fce3428213133a) (w 0x1024455c39712a5 0x251e28084b4916b 0x19421e1c61d0785 0x189432749538496))) (q (q (w 0x254e12b89528c4b 0x19a43358c691495 0x16924c8c68d0bde 0x2092112c9e1044a) (w 0x14b436549919322 0x111c3274a718d4e 0x14b454a86230812 0x1f741a383330a82)) (q (w 0x256a199c5ef1052 0x1aa43af452d8c62 0x17ec2a086c48ebf 0x256e70785908a83) (w 0x2782573c1890af9 0x1b5a5c2c6c50ce2 0x1b3c58d86051556 0x2644411856b0afa))))))) (q (q (q (q (q (q (w 0x104456749919596 0x1b243af86cc97ab 0x2f2c2964347868e 0x1d7e02d89768a5b) (w 0xd1a5fdc05b0631 0x181c6b04c658a72 0x32160d482ba98d3 0x7a24dbc105136d)) (q (w 0xa456d4c8980b6 0x328e2bc8cd295b7 0x33e2036c2d900d9 0x17345394ca9893a) (w 0xb1e16982c694e7 0x2ca22f4c2d30bd1 0xed405a4b298bba 0x50e0a186fe816b))) (q (q (w 0x2bba1dac34511dd 0xc7c69846ff8072 0x235616988d495df 0x1902177c34505dd) (w 0x24cc3494cd38442 0x339e1588ae719b7 0x264216ec2dd0d25 0x11142e0499199ce)) (q (w 0x26445738a4899cf 0x2b9e0db8bea9323 0x1b2a4c8c9911049 0xdce280838b06e6) (w 0x3314327861f0661 0x168c0df83a90906 0x33162f7859d1726 0x372a675c38b1b7d)))) (q (q (q (w 0x6ac15f4cef8de6 0x1b9e20686e699f3 0x1b8267dc25306a5 0x19442a1824d09e6) (w 0x309c44e85ef04a2 0x1a9452583310c46 0x194603e814884a3 0x1f72613c6690d19)) (q (w 0x60440a4d0d81e2 0x22666d588988303 0x12da688c5410ef9 0xdce24b890906e6) (w 0x344e3fe85d510c1 0x345e2e685d51001 0x349e40185d510dd 0x2e3654e8b8d1955))) (q (q (w 0x102453881811211 0x177c42483c31156 0x8b42d1838b1006 0x16744c8800513c2) (w 0x270a0c0c5ef1726 0x155c4a88ded0876 0x1b2c34a857d092e 0x16741e188b49387)) (q (w 0xf0e1e18408916b 0x1b2a538c6690d4e 0x263a4a3c5ef128e 0x188c32743ed87da) (w 0x94452584890662 0x2422128c5ef0d4a 0x188e0788313196e 0x17bc1128a070301))))) (q (q (q (q (w 0x19a44a341818b3a 0x125c4f08181045a 0x16742d1838b1726 0x19a418741818bde) (w 0xcc42808953113a 0x168c1c586f9096a 0x2102112c5ef0b3a 0x8940c049538bbe)) (q (w 0xf4373498f892e 0x1344267858b018a 0x641c582230a9a 0x22fc28084b7096a) (w 0x2e046898d2707b6 0x26440028497131e 0x1ff445a89528447 0x251c4e186690d4e))) (q (q (w 0x16b431b8215045a 0xe2c25a85011726 0x142f7859d0b46 0x1b9e4c88223092e) (w 0x1f743a883450df9 0x2b4c28684d1007a 0x16b42ab895101de 0x3be24b84b50a02)) (q (w 0x168c1c583db103e 0x167437389e10446 0x177c3fa46fd8bde 0x168c1c580ef116b) (w 0x264400285ef0b3a 0x3bc4a987fc81df 0x167437389e10dfa 0x88c2f78991000a)))) (q (q (q (w 0x20842ea87f481df 0x3be4c8800501de 0x193c29285350eed 0x2e046938489117e) (w 0x14943b142238bde 0x1224538864f0d8a 0x6042d18cc5072e 0x1425782230b3a)) (q (w 0x60607785ef1322 0x88e2ce8c671725 0x2e0468d825f1a95 0x88e18285ef0446) (w 0x2e042448c071a35 0x1be411182250662 0x125c2f780ef0302 0x3be4c880050afa))) (q (q (w 0x32b20c0c3cb001d 0x3be4c8800501de 0x88e1fd89710fe5 0x20a2112c191103d) (w 0x125c25a8501117e 0x1be6112857c8dcf 0x1bf62f7853918bd 0xea4204848918b9)) (q (w 0x1bf43cb85250a6a 0x2e4c2d181b90df2 0x15f41b884af0b3a 0x236a37ec5ef01de) (w 0x19ac41488bf0666 0x2774373838b0b46 0x207c2be85ef06e2 0xbbc0ce87da8667)))))) (q (q (q (q (q (w 0xccc40a880b11b6 0xbbe07785ef0afa 0xb0a199c1910af9 0x12e4182838b040a) (w 0x8162f7849706e6 0x1b5c1b9c5af099d 0xccc430835f0ad6 0x1bf42be8005092e)) (q (w 0x77c40c42ef85de 0x3c441087dd0ba6 0x1bf44c88005040a 0x6643ed41df85de) (w 0xa6414087a518ca 0x20342e988091a36 0x1437e82ef03be 0x66607789910afa))) (q (q (w 0x251c1a287231211 0x2fac70986710716 0x3bc24b8737036e 0x2b6410941998332) (w 0x173440641df8662 0x1d4c1de4205901e 0x133c4de803d06b2 0x6bc1ff85611106)) (q (w 0xc1418888bb1052 0x17640d382c3057e 0x208c28084131826 0x1acc48484b70716) (w 0x16040cc8005092e 0x167431185ad0df2 0x208a0d7c9910afa 0x9240d742998332)))) (q (q (q (w 0x4842b584d085df 0xbbc40c88291966 0x6bc06d80ef092e 0x264400282990bb2) (w 0x1fcc108846c835f 0x1be431181af0fba 0x3bc2ce82a70afa 0x664002887f100a)) (q (w 0x366c38e41af9322 0x30a2108c0ef035e 0xaa4155800f133a 0x20641678c6d0cde) (w 0x208c39185d9068a 0x36c2ce82a7036e 0x8440cc8991000a 0x3bc39b80ef035e))) (q (q (w 0x664002887f035e 0x173442140ef9322 0xa9415f4199908a 0x73601b81cc835f) (w 0x2daa108c6a70d89 0xe6c49c84eb0056 0x1a0441242998b3a 0x14a429d8408854b)) (q (w 0x40425388fc85df 0xd6629f8bc68667 0x195a1ffccd51175 0xac264446d8c3e) (w 0x23ea275c3a7139a 0x22a22bec3850506 0x2a222d7c6a50f3a 0x188e1828def1172))))) (q (q (q (q (w 0x1b9e176801319dd 0x20aa37cc18b0f85 0x377a37ec8310532 0x62441647638356) (w 0x62437e477781de 0x4fc03586f90eee 0x6243fb46fd8252 0x167449c46fd8dfa)) (q (w 0x2c3c1b886228eef 0x207c6de85310c47 0x1fd4402881b05d6 0xa9434580ef0dfa) (w 0x84a152c7c30df2 0x6e44e642eb849a 0x19345ab46fd8b3a 0xeac0fe85930b8a))) (q (q (w 0x228c26980550a9a 0x13c2326c665027e 0x1e5e2b0849d0d3a 0x1e76185831b0e51) (w 0xb0c4ce81a70c99 0x1936182832d057a 0xd5434a856b0da9 0xa9c32683850d92)) (q (w 0x19c3d382950b3a 0x206c29883ff1052 0x2822326c13f01de 0x20623d2c531198e) (w 0x3bc40d87a50c9a 0x91c373464d8252 0x221c01c82bd057e 0x135445188d3093e)))) (q (q (q (w 0x2e6c414855709a2 0x206c09f81970fba 0x193440f812901de 0xa9615288050e0e) (w 0x193618283771889 0x1f0a373c2a30579 0x2f3408c42a5854a 0x276c2648673094e)) (q (w 0xffa3d2c39b0a62 0x176431f47f38a62 0x170c22784089017 0x131c4ce83a10b8e) (w 0x19a433986a90d4e 0x322c40b48b98b3a 0x2a9c21d8b1c91f7 0x23f24a3c4d511a6))) (q (q (w 0x37bc29f86c90ce6 0x39447d83710fba 0x3bc40d82a501b6 0x23f620683e691f7) (w 0x234c2688247110d 0x23ec4024947928e 0x254e19f8b0e91f7 0x1fce3f887f30fcd)) (q (w 0x1c1c3f98b9b1051 0xa9615280e511f6 0x32d42cb85710df5 0x23ee0a984088fe7) (w 0x62c07782a51035 0x25c633b88aa854b 0xd224c7c2a51009 0x8c05e42f785ee)))))))) (q (q (q (q (q (q (q (w 0x127426843498052 0x1c0407b49918ac2 0x179c6c847018dd2 0x37fc23086470c8a) (w 0x4bc55345e78eb6 0x263c3e1412f8dda 0x178422b84ec9387 0x2e224eec6c50b2e)) (q (w 0x118436a88870d3a 0xc442ec864d06ea 0xd7c4f483790d2a 0x115402943758ad6) (w 0x1f72029c3d10b96 0x221e084864d8306 0x14c49249e19386 0xe9c00781d300ee))) (q (q (w 0x129c33b866d16d6 0x27844e18a85094a 0x52a029c37105d2 0x14e4e18053110e) (w 0x27864e181db1199 0x2b6c24880a90175 0x312414c8a8906fa 0x1a9c25286c919fe)) (q (w 0x165c65a8c190812 0x51400789e105d2 0x42408680fd0a62 0x188c40b41459386) (w 0xcc0a780770fea 0x14c2988145001e 0x270c08680fd01b6 0x2dac4e3814880a7)))) (q (q (q (w 0x5245278a85094e 0x14c54286770cda 0x2f02029c8051386 0x270c4438a85094e) (w 0xa6620e8520828b 0x172c14c8bed09a1 0x12940a2804f009a 0x2dac33684950cee)) (q (w 0x270c2988887150a 0x205a0a2c0530242 0x228c15e8305161e 0x14c406d8141150e) (w 0x2a1c26841418242 0x5140a08a85092a 0x14c09089c30a62 0x2a6a029c81f100a))) (q (q (w 0x14c42cb8cb5113e 0x1a0440f80530283 0xe241298a8880a7 0x30f44934145870e) (w 0x13021bec5ef0736 0x2f2a290c529094a 0x5fc3ee46239a32 0x1f7244fc7c3110f)) (q (w 0x205c5cd89c7830a 0x29c633084ce93c3 0x2a1616981b10591 0x2b6619e83651961) (w 0x1f7256dc66510f5 0x292a189c8170626 0x1a9c4924b1d8ce2 0x1302217c89d085e))))) (q (q (q (q (w 0x36c0f14b578ce6 0x2cf438b4b89898e 0x2eda196c32d1512 0x43c44847178ae2) (w 0xfec61582129123 0x17bc33886a9054e 0x2cf61b38bba87f7 0x14c444e83fb085d)) (q (w 0x17ec298895a87f7 0x2fd417b442f9896 0x22ec25284ff117a 0x18b459e42f78a62) (w 0x13fe29888bb1512 0x18ac0ea83d10b95 0x66663c819883ab 0x23d40db86750591))) (q (q (w 0x16321e8c33905a6 0x32d4204447188e2 0x170217bc2f70b97 0x309c44e462b8892) (w 0x309c364462d8a62 0x36c09f48bb8a62 0x77e1a181de92b7 0x1f721a1c5770b29)) (q (w 0xce45c24b3d832e 0x2f062f788e9067a 0x20a25e3c1850fe1 0x11ec67049e193c2) (w 0x249440b8359065a 0x1a9c33985ef1712 0x24925c4c89d11d2 0xa1c263865508f6)))) (q (q (q (w 0x66c3e287a9021e 0x2e3c0ef8c6b1376 0x180c5c48bc1100e 0x19cc34a86a70da2) (w 0x155c2f7889d11d2 0xcb420441df93c2 0x1952143c53b0a52 0x1a543688603194a)) (q (w 0xa1e2f782871496 0x7605f82330039 0x115c14381850fbd 0x77c280853f0b16) (w 0x207c0c889e10aae 0x7360e681e483bf 0x8ce3de819b0f3d 0x271a143c1851bdd))) (q (q (w 0x2d5c364432d8a7e 0x131e34a8b1688f7 0x283429dc65d10f5 0x1b5412f8af09377) (w 0x1b242f086950c8e 0x11946b585010d9a 0xcb423d46c98aae 0x176c36488190736)) (q (w 0x754204432d8fea 0xcb4411447b801e 0x205c4f0828703be 0xcb646183f083bf) (w 0x77e40f819103bd 0x131e50684c714e5 0x1b2653985e11709 0x4b6553812d025d)))))) (q (q (q (q (q (w 0x4be36882470c29 0x133c268803d0ea1 0x230e23288228ea3 0x7ac4c2c38b1309) (w 0x9d40348a670c8e 0x299e23a840893c3 0x16040ef4aa78902 0x2bc621683f083bf)) (q (w 0x206258bc5df1031 0x1b5a5abc1091732 0x9645444b8586c6 0x2240608389070e) (w 0xa1a5c4c2df052a 0x3054670428786e2 0x1d6a143c2df050e 0x247c1434bc1825a))) (q (q (w 0xa1e4668817052e 0x208c0c881df03b6 0x74c06781369797 0x2242e28147179b) (w 0x180c0c787a71042 0xcfc0b4882915c6 0xeac1d988171736 0x14043ee81091572)) (q (w 0x23345e584650b16 0x77c0c281db0996 0xe6c6234ae38322 0x162c3f084571737) (w 0x299a5e5c5010a7e 0xe6c5cd84810a42 0x63c5ab87e10f42 0x77c57181851796)))) (q (q (q (w 0xf9400a839294cf 0x1d146964ae387d2 0x15645334b5795c6 0x2f2e00b81ac94cf) (w 0x2fb607480dd0de9 0xfca533ca670f85 0x1ec16343f38736 0x299e0c58a66980f)) (q (w 0x24741fa82571abd 0x2064488839b011e 0xb7c14b85d30b5a 0x304e2908408923b) (w 0x30441cd818107e9 0x20ac0c0c6fd011e 0x176440c4c158bb2 0xce452b4c279046))) (q (q (w 0x1cdc0db8ae70f8a 0x24e239bc1db11ae 0x6dc19c82d314ae 0x17340cc883511af) (w 0x305441a4ae78b5a 0x20cc46b8198982b 0x235441a48d795ce 0x176446a882a95cf)) (q (w 0x235c0db877715ce 0x1f3c2e687d091ab 0x1f0c1ac8b3c91af 0x205c410891d0bde) (w 0x270a1acca6703be 0x77c0ed8737050e 0x17d44c7428786b2 0x77c1ac82870272))))) (q (q (q (q (w 0x25c446c42878322 0x14841fa84450812 0xd661cd808f1736 0x17d63f485cd0fd5) (w 0x1cde143887f14cd 0x23663f085d90fd5 0xa540a38bcd0401 0x2f4c2fd80a30112)) (q (w 0xcfc45c816d02d2 0x61446c853f0212 0xa9c0c08c1505be 0x23542ce86fd1386) (w 0x299c0ef84cb0e6e 0xd6446b4181850e 0x6440c041df8332 0x20d42e688328303))) (q (q (w 0xa9e0c0881e850f 0xecc4d446fd8282 0x27a42b5853a8e6f 0x22e62b589ba8a77) (w 0xde40bb817b1481 0x12742b1887a91ab 0x13b4320846118d2 0xc1c18886cb0bc2)) (q (w 0x13b613988d5060a 0x21ec1c584951891 0x164422b854d07ca 0x158e1d985310b2e) (w 0x842217c4ff085d 0x306431f84090bc2 0x181465a859708ae 0x2e342b18849108a)))) (q (q (q (w 0x208a108c42f0a62 0x17ec17b44ff9b2a 0xbde2988c4b0b5e 0x1bf44108211102d) (w 0x2a1c4dd4211854e 0x20043df82f71006 0x21ca2d7c3710a62 0x20061b882f70a76)) (q (w 0x9c2439c6a513b9 0x32d42cb89dd1832 0x8545ea42718a62 0x29cc6108cf5042b) (w 0x235630284430d92 0x13b2400c2711001 0x9cc46a87d70d4a 0x16bc40087d10f82))) (q (q (w 0x852276c5310d66 0x29cc6108cf50ace 0x212430284c70d92 0x1fe4422827310e6) (w 0x14c45c686b309da 0x1bf415382110312 0xbdc29d8802842b 0x208a17bc3710f7e)) (q (w 0x1d2a138c2f704e2 0x62413842f7973a 0x129465a892484e3 0x14c408788bd16d6) (w 0x13b65398848898f 0x1f8426381950f8d 0x2e3410a8b8f04e2 0x85610882a70dfa))))))) (q (q (q (q (q (q (w 0x130a138c53110e5 0xdd440644c78212 0x9c443782730a62 0x8443ff886b1086) (w 0xa9c10a86fd171a 0xd143a0816886eb 0x2f406080a5053a 0x1ecc055807108f2)) (q (w 0x32544928b291562 0x12941c583a1074e 0x43c45e8b6b0cee 0xdc429887cf06ea) (w 0x210c43587ff0422 0x322c37e82a7042a 0x1ffc435827110de 0x2e341538211042a))) (q (q (w 0x11c1f742118dfa 0x17ec2e5421587f2 0x19cc1cd85210d8a 0xa9c108853113b6) (w 0x4ac1dd89fe8423 0xd642b188188257 0x9c615387c30422 0xfec42083590f99)) (q (w 0x60413881df0ba6 0x19dc49c41df8422 0x10bc40b427193b6 0x2234153882906eb) (w 0x1e940dc82708a77 0xdd441d88490ac7 0x13fc15885310272 0xdd615383fb0a76)))) (q (q (q (w 0x14c421783d11029 0x77c1ba82a7102e 0x22e4407442f8422 0x22e441a44ff87a2) (w 0xa9c1fd853109fe 0x6dc13843fb86ea 0x2022138c8071056 0xfec13883d10ac6)) (q (w 0x14c409c8375085e 0x84610881df054e 0x842138c1f707f1 0xfe20efc1df0312) (w 0x77c410421198ee 0xf461ae837886eb 0xb421fdc0c50e01 0xce416a88911722))) (q (q (w 0x1b2c2d082ce885f 0xdd40c0805289ff 0x2cc2d086ca80a7 0x3c20481d50662) (w 0x129c25283a1074e 0x2dac33686730cf6 0x1acc08788bd085e 0x2ce15885310b3a)) (q (w 0x2c3419c817f0f89 0xa9c02980b30a62 0x31ac586418186ea 0xa9c02985310302) (w 0x10be094813e8303 0x17ec2fe847b0425 0x1b3433486a90d4e 0x11ee2ce833911ea))))) (q (q (q (q (w 0x11ec3e2817f0fbd 0x6040818117022a 0xa9c02980b30a62 0x75419840b386ea) (w 0xe9c49284ff001e 0x19cc33d84a7094a 0x43c45e8b6b0cda 0x14c35085310b3a)) (q (w 0x14e1ba82a70166 0x1f0c059c1950fb9 0xa9e2ba84da8303 0x2a3a1bac4a309b5) (w 0x2494260447b8c3a 0x14ee5a3800e89ff 0xc142b1c93b096d 0x18d468445af8a02))) (q (q (w 0x172e106840308fe 0x1c0230ec5e116c9 0x1bb43ad8e1b0a16 0x1aa62ee8d0e8d4f) (w 0x29c2364c4150bd5 0x1702366cb5f086a 0x28f237ec5c312b2 0x19ac4a6470184a6)) (q (w 0x1a34341881c8e83 0x1efe29285908f4b 0x1ea23d2c7a51049 0x136a3e0c189030e) (w 0x15cc23847f98782 0x1ffe6d586d288e3 0x1fe2400c44f0ca9 0xd8c2c347f98ae6)))) (q (q (q (w 0x1c3c18d81ac9007 0x199424c875b057a 0x12f425b838f071a 0x20262188807930e) (w 0x542406c5730a95 0x136a407c11f0126 0x20562d38b870cee 0x2052415c6871281)) (q (w 0x8440a48418056 0x1654222884102a2 0x4c440784090ae6 0x14d469a8a390266) (w 0x1022407c5250a72 0x9d44634815888a 0x1fd43d388230c0a 0x28cc41288291042))) (q (q (w 0x165422b82e3018e 0x1124591863085c7 0x20ac1b2836706f6 0x203c2ca82e315aa) (w 0x18c62b980c685c7 0x4cc0eb42e385c6 0xf3426d84dd0cee 0xb8c34480c70ae6)) (q (w 0x177c4f0882283af 0x20643fa87a70906 0x32d45ef8409104a 0x16442b7859708ae) (w 0x102424281d783ae 0x16442b78cb50b2e 0x11e406342e3895e 0x18c63188594901f)))))) (q (q (q (q (q (w 0xb8c257880f03ad 0x75a171c2e30c62 0x14c4063857317ae 0x50460c849083af) (w 0x32d42b786fb1036 0xb8c0eb85970b22 0x75e2b98bd68283 0x2c3c126829f018e)) (q (w 0xce44498ca50706 0x5060a08e1505aa 0x2aec2428c7d0149 0xcf45448b89028a) (w 0xe241c3891f02a2 0x51616f82950112 0x9f41c3825b1221 0x165a126c14105be))) (q (q (w 0x51412684911806 0x19c42e1424d8282 0x9f41c3825b0e02 0x22dc5b786c505be) (w 0x47c0988d3d0956 0x14d42cb8c190842 0x9f448f85e9049a 0x246208fc14105be)) (q (w 0xb7c08f814b1706 0x31f465c411f8282 0xb7c13e8701023e 0x15bc3df411f8282) (w 0x10245448a60849b 0x1b1a08fc24d023e 0x1e9c4118ab30bc2 0x5145ef88251032)))) (q (q (q (w 0x50416f838904be 0x238417e811f1466 0xb7c54483890706 0x1c040fc41458282) (w 0x20c65c802b04fa 0x4cc098800f028a 0x15cc2ca844509ba 0x47e0a082df023e)) (q (w 0x10220a0c687054d 0x47c406824d145a 0x5160048134823f 0x137427084f90afd) (w 0x156c30586d6853f 0xb8e2e78d44854f 0xcf631383cd18c5 0x13e63438575158d))) (q (q (w 0x15fe51f805106a5 0x337a2e7c31d1909 0x45447b45e9837e 0x19bc33d84da8c63) (w 0x2074077881a8d8b 0x203e002882e8df7 0x17b2234c46913c1 0x26ea2f6c72b0f0e)) (q (w 0x1a642f248418aae 0xc541bc46998d36 0x27fc56684d4908b 0x224650d838290e7) (w 0x231e24e856110f5 0x69c32f861d0b55 0x187618a82c3057a 0x212e07780531095))))) (q (q (q (q (w 0x347a032c41300c9 0x15d441548d58832 0x23663528a4a91af 0x36e247bc5371801) (w 0x126c25b491181c6 0x162a49dc0e3123b 0x11141eb495982f6 0x263e2978a2a92e3)) (q (w 0x162a4d4c9af096d 0x15d42ca49dd8aba 0x27a657d827893c3 0x22161c685e31109) (w 0x1ad632f86b50579 0x2792515c5330991 0x10740614a2d8aea 0x282a51cc3a90852))) (q (q (w 0x18c2505c51b135e 0x145c44246318a66 0x37c07586f2910b 0x170412b8632947b) (w 0x1ac69f4a678b8e 0x2a1e29984c094e3 0x16a4116c22d143d 0x362c2674a1f846a)) (q (w 0x153c2c54a8f893a 0x162a559c4650a9f 0x15bc5f34ac78ab2 0x1ab41118c62959b) (w 0x2edc30d86710d56 0x134e32e84d28447 0x28ba56ac4970969 0x1aea573cdc30c16)))) (q (q (q (w 0x2bee39585e50642 0x3a586c10d0989 0x137c5f38131125e 0x2c8e038800e925f) (w 0x24564f180f11229 0x31d2375c0dd0dd5 0x164465a85970ae2 0xb0637782c09653)) (q (w 0x11ea377cbef0985 0xe6c5e2447b879a 0x30c22580ba96d7 0x2dae5b5892696df) (w 0x1384279844d1249 0x138634484a30732 0x285634483cd1429 0x245a5c4c5230985))) (q (q (w 0x33c0b24b8d8a5e 0xc7c16140cf8196 0x13dc0ab4b9181ca 0x2d225cec16d02af) (w 0x177c6ad4b49894e 0x59c4f6816c979b 0x27b6206839282cf 0x18725e9c56f1875)) (q (w 0x2f56484861d8716 0x2f5e169829703f5 0x2c325efc3c71b7d 0x14ac261439d873a) (w 0x28ae0848a2a961b 0x25141fc847d129d 0xce460e447d873e 0x86410b82c2928b))))))))) (q (q (q (q (q (q (q (q (w 0x130c01189c8842f 0x14cc5158b8302a2 0x27262fc8a3a929f 0x28ee20184070a8d) (w 0x2f925f7c0cb192d 0x148c2044be58742 0x101429b80a09803 0x300e08281488143)) (q (w 0xdba12ec25d015d 0x182c4dc4c1585ea 0x11d44d089de9833 0x2408c49a1810a) (w 0x30a62b78aa29843 0x1ae2615c5910b2e 0xd8457d85e50a3e 0x100439a877106c6))) (q (q (w 0x1cd62b685650d2e 0x30ac5198b8d1801 0x193c14286348ee3 0x193e50d83848c6b) (w 0x196255bcab71a29 0x13f435846358c6a 0x329227ec9e70cfa 0x19f2142c2851512)) (q (w 0x32c06684df09f6 0x1384068867c8197 0x32c26184c509ea 0x32e2ce86890946) (w 0x2e52066c68908f5 0x2c06540d18be2 0x2d8460f83d68197 0x97622a825c88f7)))) (q (q (q (w 0x138603080590dd9 0xf5651f857f07a9 0x1124222889b1129 0x19f65b886c089f7) (w 0x368a358c74515c5 0x1a1c31149e78c0a 0x2a263438bc88c47 0x128c61c8ae105dd)) (q (w 0x167412b85c695f7 0x18bc3198689078e 0x18ce2ba8b4c8c5f 0x20ae310857b1055) (w 0x1b524dfc38d137d 0x10ec1f2412f825e 0x10ee2ad84590da2 0xf941f58039077d))) (q (q (w 0x156c22c858a877f 0x2dc63438b30969b 0xfca5e1c3d31785 0x2a421f9c07b078a) (w 0xa6c0614a91821a 0x300634484de9793 0x2f6a615c1131149 0x102249ecbe9127a)) (q (w 0x346104bdb8a5e 0xfa44f683e6801b 0x2fa63558b4a93db 0x1b7c63d825b1281) (w 0x9640574c218d4a 0x2c08280a09877 0xa421483a8987b 0x10a607486ea8053))))) (q (q (q (q (w 0xbaa219c4330d99 0x4d2175c2f5044e 0x15d426d8a630956 0x197c2e746cd8d0e) (w 0x198419146eb92f2 0x34a2191c4d5099e 0x12b435749798246 0x272c4e6800e895b)) (q (w 0x1ac2ef83e68d5f 0x259625489649397 0x1314260852b0019 0x141c3984c45894a) (w 0x139c49f47318932 0x1b4c120863b087e 0x2d9420c83790daa 0x24fe18a88af0d2e))) (q (q (w 0xfe2623c52317b5 0xbb40704c4988fe 0x2e54664877881c3 0x7444d64c4b8bde) (w 0x1d845da87990b86 0xb642ce81b7005a 0x1cfc20c88c08ec3 0x139c34b88af0d76)) (q (w 0x220421f86970d7a 0x266c16844e79526 0x20d411187f68e7f 0x1e663438a2c8447) (w 0x1aea3fbc5391841 0x230618b83790436 0x1944b084111939 0x28b61238a2e9337)))) (q (q (q (w 0x345c62a4bb59102 0x77e2d681de98ab 0x1efa62ec2d70d1d 0x83c69047bf8ae2) (w 0x2a1619a8a8498bf 0x2b322f4c1170bd1 0x15ec27d4acd8952 0x254e29c895289f7)) (q (w 0x1cda050c00b0141 0x4cc00747378bae 0x11f6043847c98c7 0x2ba2f3c5dd0bcd) (w 0x93e06180bd049e 0x2c22633c08f07ed 0x174c4104c6b8912 0x366c1fa4c6d9032))) (q (q (w 0x11f406d800f009e 0xb7c0a78d3d02a2 0x1223ec0ef011e 0x11f46564c75995a) (w 0x301c007447d800a 0x21b62e6886c980f 0x84c0fd81d110fd 0x6dc6538a8511c2)) (q (w 0xb4c0028c070556 0x2a1404382c6950b 0x4fc37f8c60858f 0x242424b84b70826) (w 0x301e0778826950b 0x220c001843912b9 0xf6c0948c61150a 0x301c28384b90826)))))) (q (q (q (q (q (w 0x11f43e18497096e 0x31d4163847d082e 0x12cc35f85688007 0x59a163c3150716) (w 0x59a11acc0f046a 0x21fc00244178dc6 0x11f40d98b9288fb 0x14042458235082e)) (q (w 0xe2c1d584b518ce 0x32cc090814318c2 0x3bc001849713de 0x21c220bcc7500da) (w 0x8145ea847d90da 0xe2c1fa83cb050e 0x3e40828909001e 0x14036841701b6))) (q (q (w 0x31d404780ef0006 0x81406d870880db 0x17d423e8a8b13ee 0x31d40778497000a) (w 0xe2c0a1420580da 0x36c25a89ef1966 0x31d424b89f70a36 0x2a6461a800e8287)) (q (w 0xa1e16c81b70b92 0xb662ce808f0fb6 0xb640a182871025 0x1b463a808f01de) (w 0x1f720a1c2050b3a 0x50c413820595de 0x1c1a036c06d01de 0x1b43e140038006)))) (q (q (q (w 0x26745eb40038006 0x16745c581b7194e 0x3461cb80d080db 0x2cb20a1c56b0ea1) (w 0x141c6ee8d5716b6 0x1bf2143c49707fa 0xb6632985c30496 0x1fd220bc6ab0e2d)) (q (w 0xdcc51741a5834a 0x11f60cf87a686e7 0x20822e4c18d0f3d 0xeac67545f58baa) (w 0x153428084cf096a 0xc24b8ba911ca 0x25d412585c28007 0x25ca125c6850ce2))) (q (q (w 0x1afe30d84171546 0xea4004802316b9 0x14640d986590906 0x1afc5c0828d0be6) (w 0x31b40024519841a 0x15dc1ea80030d7f 0x25d2384c0030996 0x186c5db86e119f6)) (q (w 0x12bc28c870918da 0x146138003000a 0x309c00245198006 0x1c5e69d86668e13) (w 0x167438e81b70ec9 0x1d9645a88188ea3 0x1e1c4b08c810bd5 0x3cc0718c710d4e))))) (q (q (q (q (w 0x32418c46a78d2e 0xf7c2838c610e2e 0x369424b8909096e 0x158409740c9800a) (w 0x98a1efc7910802 0x36940a14263892e 0x212414386971baa 0x18dc24b82630287)) (q (w 0x16b400185190e12 0x18dc24b814284c7 0xc2d685190e12 0x375434b80c88ac3) (w 0x14241ef40c9892e 0x125c6ea85ad0192 0x1c2431b86971b4a 0x20a42b0800304c6))) (q (q (w 0x192c10143df8a32 0x1d443b085a50046 0x14262ce871d036e 0x14222b0c5191051) (w 0x1d943e188051202 0x3bc25780c90d4e 0x142ef85ad0c6e 0x1a5c6d284971baa)) (q (w 0x1d9403688048a13 0x16b431b80c90d4e 0x369424b8dd5000a 0x98c2b085090d2e) (w 0x50c001870907be 0x14643848637092e 0x3bc41385ad0006 0xe001800518da)))) (q (q (q (w 0x1022036c50f0d79 0x2f7c0668a17072e 0x20b4001882e8193 0x10dc4c94143906e) (w 0x162c51082470c72 0x22ca131c881145e 0xe7c2d343df863e 0x14663448a0e8a13)) (q (w 0x292a2b0c10b0171 0x5aa325c5ef1542 0x15d45f3416b813a 0x40460546a78d0e) (w 0x6dc1f682d88203 0x167434485c1037e 0x213216ccb951726 0x163a1f6c0ef00a6))) (q (q (w 0x374a38ec4790ae6 0x57445744398872 0x10d4517415d82b6 0x77c3f74435886e) (w 0x91c2de41df8fc6 0x18a44ba42438486 0x10de0428c02848f 0x27d23a8c6770b49)) (q (w 0x23dc5a04761874e 0x129429189da8ecb 0x281c1f08ab48fb7 0x148c45e43e1852e) (w 0x846494813894a 0xc6241bc10f1522 0x12f425b84990936 0x21b60998c409093))))))) (q (q (q (q (q (q (w 0x21b64368cdd001d 0x22b2438c2d51a46 0xfda441c1310956 0x155c5da48ad878a) (w 0x162c10e86449167 0x138447e83e8843b 0x185c3c4878b0e66 0x18240e385b88c2f)) (q (w 0x22d61d184c88f13 0x13741e4808b1a99 0x2f14010893891fb 0x143c56a49098cee) (w 0x10042f58d569273 0x38435e499d8f0e 0x2c62070c69712c2 0x27414949ef8bbe))) (q (q (w 0x105c3cd84088527 0x16fc372479b8c36 0x41432845bf89ca 0x281e21984008ca3) (w 0x283e11e82410b79 0x1ae2542c12909a9 0x2a2e289858b0822 0x2f322c1c58316ad)) (q (w 0x6c0f54a9184be 0x144c5634aa1802a 0x96012800e9547 0x37920ecc04503b1) (w 0x8643204ab58c06 0x101c5f44ad58d76 0x191410d89e8965b 0x11446b949e98c7e)))) (q (q (q (w 0x30421180a488a3 0xa0e10682831576 0x168c1fa84211029 0x2d5e2bb8a30902b) (w 0x19525adc2d51449 0x188423b86e105d6 0x149429a84090aee 0x1a9444e85ef1496)) (q (w 0x2d6e5ad880485d7 0x1a1430d859d0df9 0x2d762b885908dfb 0x20124d5c9ab1009) (w 0x104c4ca4b81994e 0x2f5623b8408932b 0x14c4134bd78a46 0x2fa62ce8b8a97bf))) (q (q (w 0x300e34286ab0dbd 0x265a605c51110a1 0x1b4c21f88eb0b0e 0x1d1c5064c0f9102) (w 0x30d629788b48e8f 0xe225e1c1331785 0x1a4a19cc339050a 0x102216bc80505ae)) (q (w 0x14dc293877d0a96 0x31062bc8b2c8a97 0x1f72630c6fb104d 0x15d45444c678a36) (w 0x15e40a9844098eb 0xc345794c798d56 0x31ee299859095e7 0x2bc25acc41516b1))))) (q (q (q (q (w 0x522578c8d1078e 0x21b221bc437085a 0xf141f7486d96d2 0x31f64e789f496d3) (w 0xf7c18f851513a5 0x11c41ba854887bf 0xc7c6b144718ae6 0x101c1e084708a93)) (q (w 0x34fc42944718806 0xa444e449d38fae 0x165427985969393 0x1f9400187e2990b) (w 0x215c001884c9917 0x98c0b88730992b 0x157c4408aeb1516 0x143c4b082210d2e))) (q (q (w 0x98e5ce816482e3 0x358c5cec21f0585 0xd8c4754c9d863a 0x6ec2b04ca586c2) (w 0x220450c88ae8377 0x143c28a87e28ac3 0x286600f800e8fc7 0x21521f6c3ed10ad)) (q (w 0x144c6b24ca79096 0x32b621884089957 0x1022658c307111d 0xb1c4d844ad895a) (w 0xe961d28408858f 0x165a659c65f16c9 0xc5c3954cb9890a 0x32ce65982bc998b)))) (q (q (q (w 0x331e6428de10b2d 0x23aa664c9ad02d9 0x3bc3b54cdf964a 0xaac08182ce8ed7) (w 0x5243288b2299d7 0x102447f88b49647 0x171414c83f6916b 0xb1c4ea429987ea)) (q (w 0x2eea163c50f062a 0x318c1cc4bbb8c4e 0x1fce3f9859098c7 0xe6263ecc7d1009) (w 0x2802631cc630262 0x2c32092ca05024a 0x293c5374b0d894a 0x2d1e63b8b4694df))) (q (q (w 0xa66021804d0531 0x30405e82290149 0x8a62428592817b 0x33be41680ef105d) (w 0x33d6313857b1281 0x17923dacce30f69 0x31c2cb4ce38c16 0x33fe0eb8cfd19f7)) (q (w 0x12b2687cb610811 0x118c35d42ad855a 0x152c5944463863a 0x100c2248a1c895b) (w 0x152e5968b4b0db6 0x1904323840f18d1 0x28762998100881f 0x292658581891491)))))) (q (q (q (q (q (w 0x8461cd87db0421 0x22b62048c771159 0x11fc1cb82710edd 0x2c2e24c88ea84e3) (w 0x27de07789f7104d 0x1022594c53f175d 0x1a1c5964b4b8ade 0xcde19b88049a27)) (q (w 0x1a0433f85711659 0xb7616e88048cff 0x250268ac9251745 0x1a1c2bd8895089e) (w 0x11742aa858a912b 0x25062f98b7088bb 0x1b6c32a869512fd 0x341e683884892ff))) (q (q (w 0x130a68bc29b1845 0x249a68dc1090a7a 0x19cc2624d218212 0x184074813e9a4f) (w 0x10246238b5c9a53 0x143c0b888ae96bb 0x69c182864a82e3 0x934204464b8716)) (q (w 0x30b61e08c2c988f 0x1912695ca17168d 0x258211fc60d047e 0x143c4cd806d164e) (w 0x2c9e2ad85510d2e 0x2012318c6311009 0x15cc5564d2d822a 0x243e241890e955b)))) (q (q (q (w 0x11ea083c1071009 0x201223dc4070af2 0x199423142ab8556 0x45608a8cc89a5f) (w 0x191261ac10d1869 0x2012664c60d15f2 0x87c53942d585aa 0x265423083ea94e7)) (q (w 0x34ce27d89e09a63 0x20121a0c3411009 0xb2440241b18362 0xb3616688048593) (w 0x2012165c2cb1009 0xcd440243298652 0x43e0878804866b 0x2012167c2cf1009))) (q (q (w 0xac408c42d185a2 0x476158811c8233 0x2012088c1111009 0x40c40240fb81f6) (w 0x42e08588048207 0x2012162c2c51009 0xb4c4024117822e 0x6d60da880485a7)) (q (w 0x20121a8c2b106a1 0xcbc40242a98552 0x6de0db8804865f 0x20120dec1bd1009) (w 0xac417341bf837e 0xba615882e885cf 0xd320e0c2b10381 0xd14402434d8562))))) (q (q (q (q (w 0x22f645e8804868b 0x3524d6c9ad1009 0x291440240d58562 0x294e5298804948b) (w 0x201252fca5f1009 0xcc440248939126 0x27c64f888048663 0x2012500ca011009)) (q (w 0x29744024a5794ae 0x2a361588a8c94bb 0x2012528ca511009 0x2cac4024ab19562) (w 0x22c645888049657 0x2012462c8c51009 0x23e440248f391e6 0x2896512880491f3))) (q (q (w 0x201207fc0ff1009 0x2eb440249cf939e 0x23d647a8804975b 0x201206cc0d91009) (w 0x32444024c9f993e 0x313662688049923 0x20121a5c2b10695 0xac45e24c339866)) (q (w 0x2d0e5a18804978b 0x201261bcc371009 0x326c4024c25984a 0x337666e88049937) (w 0x20125c7cb8f1009 0xac466748899112 0x348e6918804999f 0x201269acd591009)))) (q (q (q (w 0xbfc4024d3b9be2 0x1c0e381880485ff 0x20123b4c7691009 0x23bc402475d8eba) (w 0xed61da880491df 0xa9254cca991009 0x94440242a58562 0x17a62f4880484a3)) (q (w 0x20124e1c2b11385 0xac40b340b98172 0x25164a2880482cf 0x201262ecc5d1009) (w 0x23c44024b499692 0x1abe357880491e3 0x31125c5cb8b1009 0xac40064c458562))) (q (q (w 0x1cfe39f8804801b 0x201211ac2b10469 0xb6440248139026 0x2426158890885b3) (w 0x2012649cc931009 0x21c44024837906e 0xce619c880490e3 0x2012436c86d1009)) (q (w 0x6ec4024ceb99d6 0xac61588b6a8377 0x20125b5cbe91009 0x255c4024125824a) (w 0x45608a880492af 0x4c402c96b0971 0x1a04426496b802a 0x9d40f54be9909e)))))))) (q (q (q (q (q (q (q (w 0x333c5c14d3f8bb6 0x14262ce8508999f 0x32962b685651949 0x1c5a470cb8111c1) (w 0x10e41f44d458962 0x257c1614d47886a 0x5e4440495f81e6 0x17642344d4b82ee)) (q (w 0x7a451b83e89a9b 0x133608284cc946f 0x16aa6aac1a90585 0x10762f88659083a) (w 0x1cd267cc0e919f1 0x27e420447359b42 0x2fa407788569ab3 0x1b3467988ac97d3))) (q (q (w 0x113c201824d0aea 0xb3a366c8d70c66 0x552197c2a9065e 0x285c689415589ee) (w 0x15d42ca8ba918ee 0x1abc33b8926915b 0xfbc1fc804711e6 0xc2466248f39692)) (q (w 0xf1c60d8af0998b 0x136c33b8bb295e3 0x2ec260dc3c70d12 0x2b822b8c5710a4e) (w 0x3450c4d138946 0x276c1088b99094e 0x10245f784e28423 0x138e61c852f0a46)))) (q (q (q (w 0x249c1f88cf31431 0x2d042b984a30736 0x14bc291840918ee 0x2d02271c4e31872) (w 0x1b6a50cc5250a6a 0x2e6634386ab0af2 0xc740f2821b1ac5 0x18bc589421b8352)) (q (w 0x30e633782cc97df 0x3882514c31f1451 0x107c2c84d5d8352 0x33ea6afc57513c2) (w 0x17c42d14cfb9466 0x8c40e04d61872e 0x2e1c2d184c50056 0x17aa6b2c66b0cda))) (q (q (w 0x1af45b28d678832 0x2cdc1fc4d6b862a 0x35ee0db875c9ae7 0xb2a160c1a70581) (w 0x363a6bec345020e 0x10226b3c2071ace 0x14c40e4d818d56 0x364632f86ba9b17)) (q (w 0x36563ee831f104d 0x2766608888b13b1 0x1e226cdc41f0a8d 0x77415e878d0cc6) (w 0x218443187e7063e 0x1e243c147fd8ffa 0xaf40d481ab0cc6 0x9940ba47898586))))) (q (q (q (q (w 0x1adc2a785e482eb 0xc7c28a89d48a9f 0x19dc1cd881490c7 0x2764608888b094a) (w 0x1ebc13a8646902b 0x222e02987fb10b2 0x191446d860510bd 0x17843c48275060a)) (q (w 0x222c3fd88590f5e 0x124c51d805307da 0x21723c4c457083e 0x1fee42a87e510c6) (w 0x9d40ba854f0c8d 0x1fac3d0845d08d6 0x218c18687e90fb2 0x66c3f7427593aa))) (q (q (w 0x219a13ac2750f72 0x1fec13a845d8ffa 0x1e241f883c505de 0xcb213ac0330a02) (w 0xe6c3ed852f18ee 0x3044007807913b6 0x2b72196c815073a 0x12c0b143c588ea)) (q (w 0x115c563416387e2 0xbbc3fd845d02c6 0x140406d8275078a 0x366a0b1c0790066) (w 0x13741f882ef09e6 0x1e409983c9185a 0x9d462a816284eb 0x9d616f892c82c7)))) (q (q (q (w 0x7f405d81b30149 0x2cb41b5830314ea 0x13d433c8275069a 0x1d044a684f309ee) (w 0x13c028804b0926 0xfd451d841f1b36 0x294c0b183591736 0xcb403c8bfd124e)) (q (w 0x276c1ce8c11001e 0x12e1cd88151a42 0x1fb443a8c7f10ed 0x1a34596805190ca) (w 0xbbc204874109e6 0x1e45fe8a53088a 0xe74608800f065a 0x107c025839b1a42))) (q (q (w 0x1e41fa881513b6 0x20541ce8c11001e 0x3c03c83f90736 0x20541ce839b1822) (w 0x29621683f88097 0x34840b1cce1103d 0xe74052848d0912 0xe6c02588151822)) (q (w 0x1ef40d087a08097 0x1ee40c987d4814b 0x1ec40c987cc84eb 0xf7c11942df8fce) (w 0x29402582750096 0x11cc204852905be 0xfbc20f8489091a 0x1f72052c04b0736)))))) (q (q (q (q (q (w 0x249c06d882710c6 0xf640688547094a 0x29426580531476 0x62c3de42758b02) (w 0x36c43142df8096 0xe6c5f98c128607 0x65c3ea434d982e 0x325c16f8303069a)) (q (w 0x65c3e542df8096 0x12c13a82df0fca 0xb7e2988ca684eb 0x1ddc181c1a71721) (w 0x1f9c3e68a3b07b2 0xb7c052804b10ce 0x113c32b42df84ea 0x8c40e0840903ea))) (q (q (w 0x19ac5c385a30042 0x14bc3ed84890736 0xdb42ca43598f26 0x16741e1436b8912) (w 0x1f6c297835906d6 0x249a16fc0a505be 0xe6c043801f1212 0xdb6271881e86b3)) (q (w 0xb7a0fac1f50381 0x14213ac27506da 0x16ac32482551732 0x7c0158d7307f2) (w 0x1462718c970736 0x325c028893d1049 0x151c181876e80a3 0xb7e271834d09e6)))) (q (q (q (w 0x1a442e582710381 0x1fb2138c76f16aa 0x9c43e9887505be 0x366c3b783f90042) (w 0x14427984d70a8e 0xe6c27183c7069a 0x14613a80a50096 0x1fb40258b910fa5)) (q (w 0x9c613a8875034e 0x23b468481f50ca5 0xa9459b802b089e 0x14841be85ef05de) (w 0x1f4c052839b04e2 0x14413a885b0096 0xf641b58a3a8057 0xe6c01587771c26))) (q (q (w 0x1a32015c051014a 0xac1cd8a491aca 0x35843c985468057 0xdf4158867700f6) (w 0x240068c45124e 0x36025839b0056 0x19dc25384eb0231 0xe6c00684c10992)) (q (w 0x2fe4204400d8096 0x2f140078d6100f6 0x275c0808677094a 0xae006839b0982) (w 0x2f14007847307e5 0x1461cd84a70812 0x296204847316d1 0x29402888a5124d))))) (q (q (q (q (w 0x34015853d0a56 0xd646b940518736 0x34015852b00a2 0x2a64007400d8736) (w 0x249c5868677014a 0x345a48d2d11c6 0x2d24007402b8736 0x852028c39b001a)) (q (w 0x22c2052c0a508fe 0x142080ca990cee 0x34080839b014a 0x29611987cc80a3) (w 0x33843f381930f61 0x4a440e40a5814a 0xac02580a48233 0x3c10a848d0fb6))) (q (q (w 0xe6c0068b490202 0x3584204400d80a2 0xcc2015c6710d56 0x1d41e240518c4a) (w 0x2d0c081800e80eb 0x27f426740a5992e 0x4062aa86070772 0x7d62ab860511a5)) (q (w 0x295210acba10359 0xe437a42718e6a 0x6f60de82ce84eb 0x1bc459d8a2d1215) (w 0x2d343c08785132e 0x2ba2152c6b70bd6 0x140426142b18abe 0xa9611082a485bf)))) (q (q (q (w 0x1632177c53d169d 0xfc0e5430398ee 0xc1e18386e6869b 0x9bc320822106f1) (w 0xd66614859084df 0x258454582ed0549 0x1a5c440806d0a1e 0x3b430e8d6c854b)) (q (w 0x4440b6436b862a 0x3343cd43798132 0xe762328ce486fb 0x18fa1e1c4651015) (w 0x69c40243c588b6 0x3b42d185a50716 0x1c4099814687b3 0x33246768daa87df))) (q (q (w 0x117c1f243f38c0a 0x350466c43f9871a 0x56c008813d0de6 0x117c66b83eb0936) (w 0x8844248997071a 0x1b45938961076e 0x174c2a8855b0a1e 0x10fc6bf413d8d2e)) (q (w 0x10020adc997144e 0x36aa216c5650ada 0x301a22ecaf9047a 0xe345d0446b94ee) (w 0x12f400d81ad0932 0x11d607689a3096e 0x354a23fc65f190d 0xefc24d803901e6))))))) (q (q (q (q (q (q (w 0x26fc1fc84bd157e 0x21221dfc465071a 0x1bdc16743f99222 0x124e5df800e891b) (w 0x129625d866513c5 0xc0e2ba87bf0605 0x14d42928cad1091 0x177c64444a78a02)) (q (w 0x2e00581448977 0x25920a2c6a518e9 0x339a06ac90d01aa 0x6d416844c98892) (w 0x96c1b744cf85a6 0x150c2cf896489af 0x1242275c5450856 0x1ac2202c407080a))) (q (q (w 0x10f2203c75b15fe 0x10f621a86110ace 0x9d227ac6051131 0x9d61f583e50022) (w 0xf94008803919b1 0x25d410e401187d6 0x13de28789a6843b 0x1e8a292cde311f5)) (q (w 0x206a294ca8918b2 0x302c3f74535967e 0x270440d45458fc6 0x153e4b088288a8f) (w 0x15562e189430b8d 0x2f422a7c54f104d 0xc40e459f873e 0x207c2f5c81b0b97)))) (q (q (q (w 0x5061e381408c3b 0x1fd2312c5011241 0x3c42524649836e 0xca40aa80d8894b) (w 0x30dc4e7800f066e 0x36608782d514be 0x55608782d51705 0x297c0aa83a701b1)) (q (w 0x80c3fa4653903a 0x19ae52e877a8407 0xcdc182802318ce 0x209c40d8021148a) (w 0xb540858a5102a2 0x337400746b18ca6 0xcdc16846f785aa 0x1d065e782ca8e6b))) (q (q (w 0x1a1c5b88c031659 0x1ac437b881c8edf 0x231421588da8d63 0x19e41654777979e) (w 0x1f74505881a8ef7 0x20a23c4c30501b6 0x1e241c183551102 0x41c679854d0aea)) (q (w 0x209c5c18133029e 0x1ac440f82d5023e 0x2b02329c81d0ca6 0x162c1d581310956) (w 0x1ac62328977001e 0x1e2608383370171 0xb323c9c8d1001d 0xb2a3d1c0fb0556))))) (q (q (q (q (w 0xaac41488af060a 0x3c29a8b5b01f6 0x1ec635982d501b2 0x8403e878919c1) (w 0x20a434386b08043 0x208c39f8305115e 0x3c3d8853501f6 0xb5440c802101b2)) (q (w 0x863fa80550d66 0x162c46f867b1581 0x66c3ee810705fe 0x1f7206cc46705aa) (w 0x1e9c06c819b066e 0x1c402388190a6a 0x1acc010813302aa 0x1e404286f68043))) (q (q (w 0x86329881d0042 0x212203cc3350375 0x2134421803308b2 0x41c4e340d9801e) (w 0xb540a841bb8ca6 0xabe15787b485ff 0xbfa358c8c31031 0x1eaa010c0210376)) (q (w 0x29420ddc7e10336 0x1faa17fc2d5020e 0x162c28887a11a9a 0x51c02384e50a9a) (w 0xaac0df800f0266 0xb4446f81bb0cf6 0xbfc5e782d50e82 0x1a469f4047855e)))) (q (q (q (w 0x1eea0dfc7a10fd6 0x1444424819b169a 0x6ee0d381bb037e 0xcc0dd8a570059) (w 0x36c08580fb001e 0x12bc5e787f505aa 0x194c010882705fe 0x8441387f5008e)) (q (w 0x29b2023c81d0ca6 0x34741c0841f09ae 0xa142f78b3911d2 0x160416a82ff008e) (w 0x844138bcf0ca6 0x13b406c4047895e 0x1a24411864708ca 0xb2436385e109d6))) (q (q (w 0x42c07d82a905fa 0x140412f8ac901b6 0x2c3c500838914a2 0xce42578bcf0b02) (w 0x84413804705aa 0x1d0206cc81d0ca6 0x6ee16a80fb0556 0x1c41b780a90505)) (q (w 0x2aec10940718012 0x291403c802706fe 0xfbc154800f1592 0x3640838d7d0eba) (w 0x2f3c40e82d5008e 0x11e01088270376 0xb54087815518f9 0x20745e7881b00f3)))))) (q (q (q (q (q (w 0x291a054c021104e 0x21c40238a9d0b62 0x2f3c03c87f50152 0x11e40e8021104e) (w 0x231435287770a51 0x209c5e78079008e 0x160440e82d50042 0x11e38180218ca6)) (q (w 0x41c19b8bad1865 0x1e628082d50a8a 0x133c0078133153d 0x2a60dd8bcf05aa) (w 0x1e416a8d7b0a8d 0x41c67040799936 0xdfc5c0807081b3 0x2f3c16a80d9052a))) (q (q (w 0x6ec085800f020e 0xb541c440718152 0xc144578bc68153 0x23840db87890152) (w 0x11c038882700f2 0x2094329881d0042 0xe0c15489048043 0x327c01040478712)) (q (w 0x24e46034021903a 0x1e62ab888080e3 0x207c054c18f0f4d 0x556029881a81b3) (w 0xb2a0dbcb1b1049 0x11e05c82d5008e 0x2e62c084cb0c39 0x6fe01081bb904a)))) (q (q (q (w 0x1e61bf835500f1 0x6fa141c04b1035 0x2e0c691800f1656 0x6fe16a869305aa) (w 0x2f8449284790039 0x209200ec813098a 0x740dd42af8006 0x26ac5648a0104b2)) (q (w 0x84265813701a6 0x2f8c0238329066e 0x7616a814b1706 0x845f180b9109d) (w 0x20dc5c1809281a7 0x34a049c2d502a2 0x24c0108be3055e 0x6ea00ec1bf003a))) (q (q (w 0x132c16a81371112 0xb545c1814b0042 0xe1a00ec01d17c6 0x11c16a833506ca) (w 0x7419b81628127 0x11c04983291592 0x34e2ed80048127 0xd544e28881178d)) (q (w 0x132c16a8a01103e 0x2f3c41383370042 0x58c049801d008e 0x760238337003a) (w 0x11e2b384351571 0x8400e810f0171 0x2e616a86928127 0x8405c82af1021))))) (q (q (q (q (w 0x72049c093003a 0x173400240b991ce 0x1dac4fb87e6826f 0x8405c810701b6) (w 0x1fd200ec01d0126 0x112c057402180ee 0x8341478c5f0186 0x2a341bf407780fa)) (q (w 0x30c2258c3b015e 0x14dc48b40938176 0x6ee02588188173 0x53a0dfc109129d) (w 0x9666a4800f0266 0x195a0ffc1ff0fe9 0xf545b6828f888a 0x3562157ca3f0c36))) (q (q (w 0x19c45db42cb819a 0xb2a16ac57b067a 0x2db4165c61b1732 0xd9c1f086fc85fb) (w 0xabc5d9802a85ff 0xbfc36e867105fa 0x2c7a17ec61b0d0a 0x240c20442ed85da)) (q (w 0x8e6148823885ff 0x7aa194c43f1325 0x39c50541cd839a 0x5e00b83fa866b) (w 0xd0404e80cf04c5 0x3fc0b640cf841e 0x6440c487cc84c7 0x1edc00187ac8673)))) (q (q (q (w 0x14c645436f8f5e 0xeb402343838fca 0xf86156800e808f 0xfbe40e80530df5) (w 0x2fa21fdc01d0f85 0x301c0ef43ed87da 0x107e3438c4083bf 0x33d2089c1131169)) (q (w 0x1a1c23d44358d0a 0x8a629b82288897 0x306a23dc4871a2d 0x1f426644c58af6) (w 0x133e1b38b50899b 0x2a22128c00d04a1 0x17440ba44d78d4a 0x1de004807682eb))) (q (q (w 0x33fa143c287180d 0x90422e44e5849a 0x13ae3068ce288bb 0x1552276c3151965) (w 0xd943b745298d0a 0x155634285be8a6f 0x1422b3c6970e99 0xee421e40518d86)) (q (w 0x10f6075896a8773 0x1a4c172c2e50fe9 0xa2614487f48b63 0x1fd2145c28b0fe9) (w 0x6c43fa428d851a 0x9f613e87f48363 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,6980034645),(3,220453289377796),(5,10201784453),(6,16174981321),(8,2109568691251464584298080327868434),(11,25388807397082652425232390),(14,12953264180),(16,84121834545192),(18,81923415318662),(20,116561655931021),(21,1148555909863686345),(22,1017930077441392789),(24,76171181955672715442585733),(35,4462657519995044427008637865156681),(36,13825794191),(37,14295834777),(40,76473450416678704055296052),(41,139102516093015),(50,468425493705203782),(54,563017030140862524),(55,9408979023553030267102),(56,53332153114692),(58,932355636938809479),(59,7121222419309793476741),(60,477901681466873196169183109207),(64,923348437818286213),(73,41874596827893487717981978983184515125),(75,8264843990133075779605),(80,1013422626637512837),(82,968391031362994228),(83,210474592314386612064247398404),(84,1179745),(88,563000536124137532),(89,10469515289),(90,27204041017111690512547879),(92,132506252320925),(94,62871669594184056575164548),(99,139103322218702),(100,1085494518890553545),(101,1040451924875976851),(102,132506655056079),(103,6383280597668063223860),(104,132506654974153),(105,544997683157966889),(106,76473634906646785942020149),(108,1835152),(112,314474552304838721562902642716),(119,16979255381),(122,7423673909982550660257605707481129),(125,84122639949876),(127,86321663098932),(128,4169432591650964299855),(129,117107988783156),(131,86321931657268),(133,84122639835188),(135,117108257234996),(136,86321663090740),(137,981901830580838533),(138,8117526754820881481780),(139,117107988668468),(140,14361501719),(142,7822104116319625445429),(143,1139534415212847257),(146,1148524020200775732),(149,4058752127208035393543),(150,1787980734951661572),(151,110621398517234025747955790),(155,544997684231725141),(158,21104030033901339171628347211370799150),(160,9408879932815282159817),(161,9150598488138068787264),(162,1148557008301646017),(169,9224371956933029240979),(170,139096341798996),(171,121508518387858),(173,2576143351179295940261280410353708),(174,69827377209365),(177,15033663632),(179,623988277804234892915739033653),(181,8117414164280441520273),(184,69827377766485),(186,508963388110790697),(192,10470228033),(204,1080990367828877417),(210,1085491218744549416),(215,29139474219027),(216,95118829191208),(218,92919806599220),(219,983142),(221,14295441480),(222,846774598091571252),(223,1013427026496037017),(224,774711505958502453),(226,37480722203630075017469996),(229,2140029502325107515398),(230,88859885123836129285840932),(234,9076838540037728886919),(235,123709488226449),(236,126455515504777),(238,238715522013962260),(239,5755942663878540451868),(241,9335137989766662234132),(250,4685981958111478079510),(255,828753601908244520),(257,828759099466383400),(258,85770296270901),(261,37479061866046405432672284),(264,68010194880092555298668597),(266,27203708975702418741567492),(267,29140346839060),(269,38388006927186405009727526),(270,347128891874316298711202260550556442034224),(273,77077544396099341609599016),(274,1835073),(276,1013431975707648145),(278,990887036851560596),(281,702645114417979416),(282,623994324093756124719643525173),(283,999917325045104775),(284,72846488364282292471103628),(287,4685981958661032509487),(289,468430990793498671),(291,1148555909729673388),(292,83568588398613),(293,9408970011955728621740),(294,139103322202327),(295,7674773355910401163398),(296,1148557009375273012),(298,2040023),(300,7933059319581075636356),(302,16040190086),(305,8117414155483207483444),(309,563003285440184340),(311,4169459613796336648237),(312,21104030036377521739939958046572838975),(314,123616502338691271628070930),(315,4169459613796873543697),(318,106114751782952),(321,13490135124),(322,139104395731121),(323,504453191883726920),(324,106114751766568),(325,97318390079528),(326,132503030833192),(327,1085498365973160112),(329,8892267487368790024334),(332,8523377657286786998407),(335,76775866352537745550262422),(338,38388006963239394573197385),(339,572019281593229374),(340,12550823988),(341,12013690932),(342,9076816011044274528403),(343,9408924972110023557313),(344,8523620411),(345,2662693),(352,6087839922223141265428),(354,103916265185332),(355,563003285440045109),(356,846777896962129972),(357,1148550411634532528),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(361,106115288604724),(362,1148550411634532559),(363,16711688244),(364,72846562344937013605204020),(365,136901614182452),(366,16711360564),(367,117112082432093),(369,4169428079254102941764),(370,136901614051368),(371,864792844556238901),(372,1116998273120665653),(373,140204713058529),(374,69826370838587),(375,7859236316688510255249),(379,1463717709329129476),(382,140203907670209),(383,981897981954932872),(384,1148539965200294043),(385,9408979012007419896009),(387,35738087759892),(391,9076883578784056729766),(393,105563585749045),(396,27203967239142594794635270),(401,88859885128365020432351272),(403,37478951172067865758367772),(404,33854018585813373099032620),(406,123709353959577),(407,842263300809064500),(408,139100905914420),(409,139102516387987),(410,562996686692261913),(411,106115556941876),(412,15033630785),(414,1148544913740849359),(416,103915459944500),(417,140202833739983),(418,139100905775156),(419,139102986289309),(420,936857034120347781),(421,1135012671898640437),(422,2619698892536864374823),(424,9298010295745312423989),(425,140203907670182),(428,1085491220020125905),(434,140200686117036),(437,562996687028002841),(438,118211795820640),(439,9150598488138068394000),(441,38388006931717495716503634),(442,1108007568553976006),(444,8117414155483543019572),(446,1148550411634614487),(449,9335065928871405625372),(460,1040453574142902404),(462,4612194978517903646793),(466,119860593467525),(474,1139511871331786804),(476,572025879065714767),(479,153824911881255357140351893032896446406709),(481,4464621033075992436809),(482,4169459615997977288777),(487,999917328669024391),(488,571992890830880815),(490,9408924972110023606472),(492,1062973762578063385),(495,563003283292266521),(496,74357276762474696936571012),(502,1139537163924963430),(503,16980295801),(505,4685981958661636489263),(508,119989282180510362326441990),(509,12952436760),(511,1148557008704340161),(512,224306412503116),(514,1080984321119551632),(515,18611301549299293467516058235602255888),(519,2292179711696996158189207577559084),(523,1148550411634614491),(525,1148555360108077246),(526,132504909906084),(527,1148549861811642583),(532,1769943792292634630),(534,224308895670348),(535,47830433693704),(537,468430991934496847),(538,1148557008704299215),(539,7416298266895443984530),(540,69827377619015),(541,38387896246746154290192452),(542,382835107062423557),(544,968384434159108228),(545,572019280922140745),(549,1148544363515273416),(552,126457260597391),(558,572014334193311791),(561,563017027187785773),(564,508963937396793361),(565,572004987136647197),(566,1085494517749383343),(568,76171403447234030657413276),(570,227806659780197648862900715545),(573,8892253987565024190600),(574,9664208921),(575,563017579560869933),(582,56826081301418733940015156),(585,7674750867050194944134),(592,14757823148216879308818),(594,3394583752918641844253),(595,76472860120800716390563846),(598,140202833682589),(605,4464440855001540378631),(610,1148544913002586313),(611,990909030104015001),(612,1108012517094465743),(614,7231862353554964619397),(615,9408965512754818982063),(617,67625804152854),(619,1148557008100319425),(622,122060220711062),(624,1787969185918369801),(625,123709488275657),(626,139103322169489),(627,38388006963242141405921340),(629,38388006967750691788636218),(630,563009331411722260),(631,122060220457095),(634,4685981958661636341798),(635,563009333559468052),(636,1148557008301646014),(637,140202162659535),(638,76776087812551869449257115),(639,990911779084845262),(644,127007083233413),(652,127008023060646),(656,139102919499972),(658,75566165760659873382768787),(660,77077544414125840653402246),(662,77078356160951372085706926),(666,138552692973661),(667,9408839397120100802732),(669,936859236700405894),(672,139104999809181),(674,1135023664799686749),(675,116558702321757),(676,572025879400980509),(677,42374254151908691105825228902404620444),(679,139654889046108),(682,5172633488774476053746941877870742),(688,58337459990928344589516892),(689,414377898989232148),(691,572025876515356719),(692,563009333223759925),(696,9408924968811823866001),(702,9335043399330678931601),(703,140203907670151),(705,2109610787862814789968349610188870),(707,572024230469156911),(717,1639371844329504829),(719,1040449724912566405),(727,995399427202392084),(728,16711360552),(738,130857387475110),(740,83572547919896),(741,123709420413013),(743,562979093835259945),(754,37783101318059662709833774),(755,980486898678163469707078221865),(756,117110337478708),(757,123709421158521),(758,4575283464424686731308),(762,126451958226985),(763,54432000286740),(767,124258572673188),(779,171520924371698959144977193805692927156242),(780,1819489987679658030),(782,117661972242528),(785,1148557007630491841),(786,995364245313331229),(789,9076838540037863366854),(790,1139547611097473237),(791,9372026984761090752713),(792,1013428127953821748),(793,77078356133924276428005582),(794,76775681939148450454683841),(801,563000534983155748),(804,11073388584),(805,1139543201506893861),(806,1278017),(807,869299193499730077),(808,707149264204210309),(821,485328112038769998349728186420),(830,882795695307456572),(831,1148554810285105371),(832,2040039),(839,16711868600),(844,4612240023311276949550),(848,1245249),(849,1116994422614433833),(851,1148541614467727495),(852,4169459609948582707241),(855,1017930623573082164),(856,131954817900625),(858,563017579627978772),(863,1035937873578877013),(866,122060220711091),(868,1639371844329447468),(870,631425893449107672498221686936),(880,140203706269886),(881,108313439240333),(883,32989308690452),(884,213856219611140),(885,4612194960922965811241),(886,218254266122244),(887,136903963353236),(888,213858904293420),(889,222652312633348),(890,224851335888900),(892,1245281),(893,16980295892),(895,342312608973602825),(896,106115221545127),(898,3350805),(899,1572889),(900,1080973869852581973),(902,3219749),(903,3252517),(904,132506252443793),(906,3350821),(907,36876001039406278252265522),(909,3252519),(910,1013430876867518609),(911,3837341644433029365768),(912,216057927548972),(913,85772108210197),(914,217707194990636),(915,213861052039244),(916,222105241501740),(917,224854020571180),(920,563001636575420442),(921,216060075294796),(922,7121271964953813876788),(923,3800421132488487018521),(925,887277852243435580),(927,846777894948618292),(929,10469777473),(930,3252549),(931,4685981958661636603974),(932,3318085),(935,4685981960860726591535),(936,15839420580),(937,3318087),(938,1139543210366345404),(939,222657145061452),(940,26643054691),(941,217709342736460),(942,9334881253798960111668),(943,4169401049959085973511),(944,118211795386501),(945,727940178934488086356751859717),(946,68010268689594547875405981),(947,3318097),(948,6789185535630768283700),(949,53332153114644),(950,508966138500735024),(952,132506252402901),(953,3318109),(956,139104396042404),(957,1022420481855356980),(958,140202833862860),(959,8892371098750474723463),(961,18135842856281024290144260),(966,18135842856281025699545094),(969,8523364146484884848772),(970,1085491218744549509),(971,572007736318550042),(972,1148541614467752086),(973,1148550411634614478),(974,1819487788119474205),(977,828752501658509364),(978,983126),(992,12886081561),(1005,123709756711113),(1017,140202833838225),(1019,9408979023552627589277),(1020,9076811512392852299977),(1023,4685968447862754230310),(1024,8892393607403165769904),(1025,69827176570927),(1027,227806659780197648862632189972),(1028,512534984694273854722420219924),(1030,123709488226505),(1031,963875880353570880),(1033,1013430326977044532),(1045,1148557009375387855),(1056,4685981958111478079561),(1058,562985691710398512),(1060,3394583758416736583686),(1061,1139533859148005463),(1078,968384433152532532),(1081,631424986975536369779006291990),(1085,463922444504809545),(1086,463924093772251215),(1087,131956831363177),(1088,69827377741886),(1089,1148541614467260563),(1090,563012081533165641),(1091,1277977),(1094,572013783363952665),(1095,382838957635182617),(1096,869299194036600989),(1097,1139511872674177076),(1098,1148557007630516431),(1099,130857387319462),(1101,140203706269907),(1102,139105000104156),(1103,1278104),(1104,8117549263472565567628),(1105,51682885394454),(1107,990909030104014982),(1108,140204713017564),(1109,139103389196489),(1110,140202833797321),(1111,69827377725500),(1113,572025878663061551),(1115,139104798736604),(1116,572019281995948105),(1117,1139547610023633084),(1118,990909030103982132),(1119,140204713058524),(1120,563017027993190445),(1123,572013783632502857),(1124,8191322753158112985223),(1125,106115288473640),(1126,101715093749800),(1127,101709120864280),(1128,1040449724912705683),(1130,32946770778245046251143196),(1131,1148557009174143191),(1132,140204713058492),(1134,1013428127148482695),(1138,132506252443849),(1140,139104395952316),(1141,3320765255823988736044),(1143,846777895552704564),(1144,959370087072161844),(1145,959381083329691700),(1146,1139548159443738676),(1147,1013431975708008605),(1148,1139548159778988084),(1149,75566055071188231870718099),(1150,67103315993873461336522897),(1151,121510330744989),(1152,101715093651496),(1155,959379434061930643),(1159,1139543211977195725),(1160,1787975784867209222),(1161,139103053660317),(1162,382843356084346909),(1164,968358042658717828),(1165,118207768879236),(1166,50583239294995),(1167,1139516820946288797),(1169,563017030140600349),(1171,117112082866324),(1172,117108257235078),(1173,905307647808536721),(1175,9076798001594171539609),(1176,15168315597),(1177,136901613223960),(1178,86321931657350),(1179,828748653367722117),(1181,50583239565331),(1183,4686036000755103023157),(1184,9408924975409095434433),(1186,8855504620655411175476),(1187,314470623664994976676645617668),(1188,95668719894569),(1189,3320792278522472734724),(1190,1135039062660972740),(1192,572010484829143110),(1193,1139534413736378525),(1194,139103389196452),(1195,869295895099056180),(1196,53332488618047),(1197,81915294171144),(1198,3320765255824928448516),(1199,46733271146501),(1200,69827377856604),(1201,54431530385428),(1203,436895898602479645),(1204,1148557007831810236),(1206,106115624206397),(1207,4612100396326712680473),(1208,1035942826683719814),(1209,132507124760749),(1210,140204578291884),(1211,4169401049959085973512),(1212,218254736023556),(1213,4169292949822187552793),(1214,76473450484245341910048944),(1215,5172623588277066647075771267391580),(1216,1017903684128817244),(1217,126455716831366),(1218,7315431461),(1219,414377898519330836),(1220,106115489980583),(1221,1017903684128571477),(1222,138001393885276),(1223,123709353992393),(1224,69825095983126),(1225,33854018585804027250196524),(1226,68727664648261),(1227,4132561614353581309996),(1228,69824827531286),(1229,4686036001855420047430),(1230,123315045791160495952724012),(1231,105011884277870),(1232,62569327638966539927036037),(1233,414377898519330841),(1234,4169432588350818664516),(1235,563009333223923732),(1236,563000536660934676),(1237,106115557081140),(1238,103915527053364),(1239,68725651431484),(1240,563000536661000252),(1241,382843355278901268),(1242,382835108740366361),(1243,8117414155484079988869),(1244,37782363340203724858834988),(1245,4685981958111276752969),(1246,69825297104947),(1247,436895898602676297),(1249,1139537709519003701),(1251,1278049),(1252,1085480223628599469),(1253,4464440867097980248089),(1254,124259109470341),(1256,7674638263315883761806),(1257,76774611649632621593542664),(1258,563000534983155732),(1259,120960574529669),(1261,120960574963913),(1262,53332488618063),(1263,7674552683927042113669),(1264,140202833797328),(1266,1108007568553975958),(1267,4685981958661636407358),(1268,2292184663456304618860934349520912),(1269,563017031214342189),(1270,97926828689894800309157892),(1271,4464472393944773500953),(1272,828760197904244788),(1273,67625669918740),(1274,118211795779732),(1276,132507124736176),(1277,572013783363952662),(1279,4058752127208035762198),(1281,69824827531289),(1282,1148524020469530769),(1283,123314270987379752888311884),(1284,1179673),(1285,562996686692261908),(1286,572024230469492830),(1287,468430990793383983),(1288,8117414164280441471121),(1289,77077544414117043620905126),(1290,1040455223410835663),(1291,1040455223679312073),(1292,9335065932723656401095),(1293,106115557081245),(1294,123709353599123),(1295,8338919220998489481364),(1296,38387490413869084560539692),(1297,3837386689776091471910),(1298,1148550409084141620),(1299,4132561606655657492524),(1300,563017029335293981),(1301,1013427027301343385),(1303,69827377872990),(1304,132506252460239),(1305,132506252402895),(1306,123709756727453),(1307,40878588655868438485289975538365308936),(1308,64080448024510723427205252),(1310,1824004580007124998),(1311,140203907670214),(1312,463922444504735766),(1313,572025877857533981),(1314,846777894210412596),(1315,1035937873579024425),(1317,139105000104124),(1318,69827377684542),(1319,1108012517093875847),(1321,959382182505422900),(1322,572025879736934494),(1323,1022420481855488052),(1324,139650862653527),(1325,4169432575156343152648),(1326,1022418281489924148),(1327,968391031027605556),(1328,139103322087612),(1329,1148541614467629206),(1330,127008023036070),(1331,76775866424604137023455430),(1332,4058752127208035786790),(1333,743126927422144532),(1335,9076838540037796208775),(1336,3136275284443231625238),(1337,38387859393793699971702821),(1340,8117414159882394960005),(1341,1139540462862303355),(1342,76472675504764283819761758),(1343,69827377684545),(1344,9408947495607329104049),(1345,572019281996005441),(1346,51682885550105),(1347,1013427028241186973),(1349,563017030140936269),(1350,1135011021691519029),(1351,563009333156831302),(1352,6530692377783019274265),(1353,69827377872958),(1354,9408979023552426016954),(1355,138548934615101),(1356,124258303909940),(1357,1085491219885859022),(1360,468412297619251205),(1361,563003285574385741),(1362,14647106647829904506884),(1363,119860794826897),(1364,463918596079820825),(1365,17046183999),(1366,1085491220020125903),(1367,1148550411231920335),(1368,8117526743274465820724),(1369,4169401060405856100425),(1370,131404458352765),(1371,1148524020201029789),(1372,4462657519994195737160312458649670),(1373,860283745827127432),(1374,3136320334185749331972),(1377,382843355748802580),(1378,31131979875570177766735876),(1379,53332488675408),(1380,106115355779217),(1381,2039934),(1382,1108009218089869447),(1383,4575283472122610548780),(1384,50583642480660),(1385,53332421550148),(1386,37783433377478385121165357),(1387,1148540514956067020),(1388,9408979023553701093565),(1389,463922444504735795),(1391,140204712763580),(1392,1148536116574019785),(1393,97926828689898649003040838),(1394,8301940153461960220805),(1395,4686036006805034360880),(1396,8523595835),(1397,69825297096763),(1398,16711360576),(1399,68725181423645),(1400,8523364150336397279385),(1401,68725651234869),(1402,292763115857453076),(1403,9408965508355497582782),(1405,1148557007630541001),(1406,33852284393686771224117264),(1407,33853465129440271045066768),(1408,68725651152941),(1409,68725651284027),(1410,468430992672219143),(1411,16710631448),(1412,1148550411634475184),(1413,25692736177649662017519660),(1414,120410818715796),(1416,1148550411634589886),(1417,130857387614409),(1418,9408924972110828986569),(1419,109959283810345),(1420,3837283095438648746009),(1421,2039910),(1422,139104396009660),(1423,69826370846779),(1424,9408979023553701355727),(1425,5792966772361092284561),(1426,68725181653069),(1428,1139527817203261573),(1431,9335115471767049961629),(1432,9408947495606255362220),(1433,1148550411634450625),(1434,113261375807631),(1438,10469777433),(1440,981902929958609095),(1442,932355637073027208),(1443,1013429776416292997),(1445,1013432526134952140),(1446,572010485164662857),(1447,8117490733720443977873),(1449,1148557009375371469),(1450,2089209),(1451,140203907621071),(1452,4132561604457372418052),(1454,1148541614333477068),(1455,468430992672694351),(1456,140202431144134),(1457,42374132388109497791028127430919815206),(1458,563017030878896181),(1459,508960090515800137),(1461,132506654711860),(1462,1148550411634352305),(1463,932341889620869256),(1464,9408924967162288283820),(1465,828748653367795845),(1466,14610226678178284904519),(1467,124255820685381),(1468,508963389319012425),(1469,572019281996005438),(1470,1148524020469530796),(1471,1148550410023805104),(1473,101165338624135),(1474,69826371108911),(1476,1013430326977511572),(1477,132506319167540),(1478,132506252386509),(1479,139102516387892),(1481,15839584420),(1482,15839584452),(1483,1108003720128938134),(1484,140203706245335),(1486,490925348289355796),(1487,232759931426677612220204130308),(1489,120960709206212),(1490,4169432575156343218193),(1491,1085497267669508272),(1492,132506252460233),(1493,16711688216),(1495,990909029500035205),(1496,1085491220154384529),(1497,1148544913740783817),(1498,69827377741871),(1499,1148555360108077278),(1500,123709958094929),(1501,1148544913673674942),(1502,1148550411231813822),(1504,28413077566733106960474116),(1505,1040449725516685447),(1507,139648446742625),(1508,8892267498363100954760),(1509,1315075283132653589),(1510,4464440855001540362265),(1511,139101174472756),(1513,1108009218089869462),(1514,1085491219885859020),(1515,8892344074954493010124),(1516,1108003719927685270),(1517,1013431426824708302),(1518,139102986543292),(1519,117106310848599),(1520,117112082899092),(1521,16711688345),(1522,123709353992340),(1523,1108007568553951367),(1525,139104396001444),(1526,1842001386330562566),(1527,9372026980363044241609),(1528,1139547610023633044),(1529,1139528917520589001),(1530,1139527817807241369),(1531,1139528917520195737),(1533,222854899623056136559195734025),(1535,1013427027636887700),(1536,1040453574143393942),(1537,1148544913472446654),(1538,572025879736934462),(1539,8322211925),(1540,1148541614803312848),(1542,1013428127551135879),(1543,2576175541549842782730036271595564),(1546,139650796069038),(1548,2576175538829833489089161882615852),(1550,1135039063399170237),(1551,1108007568822427783),(1552,1148557009710989532),(1553,7674768869354344947848),(1554,1139543211976663092),(1555,131954818097257),(1557,117108525670534),(1559,1148550410090963120),(1560,609136020754357694537387278470),(1562,1013427027905290373),(1563,990910129816936500),(1564,1112490274037334068),(1566,1013422626637553797),(1567,1085491218744901768),(1569,1067415241073754160),(1571,1139534415212953804),(1572,1085480223628624008),(1573,9335137995815655211208),(1574,7859141735599247138868),(1575,1139540462862327995),(1576,1139548160517439581),(1577,1837521980522930254),(1579,3763397025106856566790),(1581,1148550411634532553),(1582,136903627644980),(1584,14363033724),(1585,1040453574142926980),(1586,139103321833629),(1588,34156250045217882449068076),(1589,9408924972110761762992),(1590,126457259958377),(1591,37783433377475084505653318),(1592,1842018980395655174),(1593,563003285440069692),(1595,123709689569481),(1596,631415919036265033522105000068),(1597,123709958037661),(1599,572025878662783005),(1600,563017029805056045),(1601,69824827506713),(1602,15101288656),(1603,563000534513369133),(1606,15838257189),(1607,121504558719036),(1608,9335065929424986906676),(1609,950360687451996212),(1610,8486515701484524347494),(1611,118211795820692),(1612,1148557009174192318),(1614,572025875709927444),(1616,572025879535558743),(1617,1148538315932745878),(1618,572009384579162156),(1619,1139533865389334624),(1620,6107619353),(1621,314474553005990655443782287404),(1623,1130524467044843668),(1624,382841706414252057),(1626,15101296847),(1627,1017851452963856404),(1628,123709823754385),(1629,954875284611965093),(1630,1139543211977056432),(1631,1139534415213011092),(1632,1013427028240867476),(1633,3837386660635610390535),(1634,1842040971433844782),(1635,123709018456221),(1636,4686022496006152257583),(1637,463918595274121235),(1638,4058752127208774099017),(1639,7822248235356461785141),(1640,463918595878494230),(1641,4169459613796068098093),(1642,1148557008704118973),(1643,563017029335531597),(1645,16710533144),(1647,309512213788597724866498904108),(1648,10470162529),(1652,9408852905719624155286),(1653,959370085729984564),(1654,508963937866604583),(1655,1139528367697559616),(1656,1572961),(1657,122060220211335),(1659,69826371051545),(1660,238718270792998917),(1661,1139543211977138384),(1662,123709689569425),(1664,1144037465621504206),(1665,1819479540909793286),(1666,135804451725513),(1667,227808171195749114825769656326),(1669,18135842874295424141901830),(1670,85767611654165),(1671,1148536116305559750),(1672,9408979025751650853021),(1673,1148536116775346377),(1674,990911779219087566),(1676,140204712665279),(1677,959382183109435545),(1679,29017651170518961356374044),(1682,572004986935435337),(1683,138003005079700),(1684,328791911534084101),(1685,8523409190180961697925),(1686,117108525670452),(1687,563017029201076269),(1688,37783433377475084505653256),(1689,140202833797327),(1690,1112492474402897972),(1691,963883583378350217),(1692,1108016365720846471),(1693,1139479982473904156),(1694,101165338615944),(1697,959367885968441477),(1698,2474706539524364112119894490103829),(1699,4686036001855554265096),(1701,8523849751),(1702,544997682218082321),(1703,1013431976244936861),(1704,1139534415213011140),(1706,270245117720600596),(1707,68726725238869),(1709,3837251556495415607321),(1710,4021858611570007154696),(1711,140202833797325),(1713,69827377856572),(1715,13429792697192867651637),(1716,4058752127208505663561),(1717,110016861820450413839032364),(1718,382843355748802585),(1719,959367886237016214),(1720,4169450606597887303728),(1722,572025879736934465),(1723,68723436593188),(1724,68725584339012),(1726,9334881261495541506100),(1727,69826370871355),(1728,140204578554060),(1729,3837283095438514528281),(1730,1013431976714641553),(1731,3837206520499544596488),(1732,508942496182009897),(1733,139102583955577),(1734,3837161480654375944197),(1735,68726724976693),(1736,68726724984883),(1737,508942496182009901),(1738,138548934582325),(1739,508967238012370989),(1740,123314603060305974304391213),(1742,4501284810151336255514),(1744,4612235519711716900941),(1747,1148557007965921437),(1749,554003234286264358),(1750,4685981958661636603942),(1752,468430992672546863),(1753,4169432579004164341805),(1754,436895897461628957),(1755,7933036810931673301127),(1758,391835709247488007),(1768,441403896880578610),(1772,12839492374438441771036),(1774,68725584339004),(1776,1013431426824650909),(1777,123709890871453),(1779,3837242545447534395399),(1783,139100905013276),(1792,88255421988844984502124548),(1814,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd214ac2950fe9 0xb843fa4297852e 0xb4e16987f485c3 0x1fd2140c2810fe9) (w 0x7bc3fa427f84fe 0x7c60f887f483df 0x1fd2044c0890fe9 0x23c3fa408d811a)) (q (w 0x20e04187f4811f 0x1fd203fc07f0fe9 0x1ec3fa407380e6 0x6d60da87f480f7) (w 0x1fd20e7c1cf0fe9 0x74c3fa41d183a2 0x6ce0d987f483a7 0x1fd20dcc1b90fe9))) (q (q (w 0x7cc3fa4087810e 0x7b60f687f483e7 0x1fd20fbc1f70fe9 0x7ec3fa42db85b6) (w 0x7e60fc87f483f7 0x1fd2100c2010fe9 0x76c0e041fd83fa 0xa760ed829c8383)) (q (w 0xb9a04ac1db0129 0x76c17442e783b6 0xc746ae8d6283b7 0x16fe32485a685d3) (w 0x169c2d182310381 0x1b0e17286908ca7 0x1b4a37bc08f07e9 0x2ada37ec6131b62)))) (q (q (q (w 0xbd41a847039196 0x94e129894885eb 0x3a409f8013057d 0x29e33280a68027) (w 0x1bca1a8c4130721 0x23aa209ca3d123a 0x2f8c41947419992 0x84a3a6c6810f9e)) (q (w 0x15a2146c28d0502 0xe7c01845698a1e 0x23c1fb476f8372 0xe845d1881c8eef) (w 0x181c1e247898a5e 0x30c02080be878b 0x1b8412386de8083 0x127467c8bc0848f))) (q (q (w 0x208452088188c0f 0x34b439a47a1903a 0x1eae00f80948e6b 0x147c13c85e31ae1) (w 0x1cac37887750e5a 0x1dd60418d428e5b 0x1c923d6c45b0eb5 0x4b440c47af93d6)) (q (w 0x1c9409488a30026 0x2ba434b89eb176a 0x1f223d8c7c30ad6 0xfb23dac7d500a6) (w 0x209c26589c300a6 0x1ed467b860507db 0x1ec631b87090f62 0x1d8a02ec05d0e59))))) (q (q (q (q (w 0x1c6c096800100c6 0x179c34e87ae8e5b 0x1f723b1c56b0e5a 0x5f43cb850b1ade) (w 0xfbc41389910242 0x174698417d8996 0x1d5c35c85491516 0x1c94096817d0bca)) (q (w 0x29fc4f58729119a 0x29345da87630d2e 0x2ba440d83ef104e 0x132c2ec84430ad6) (w 0x206431b87090f62 0x211c029883c80bb 0x4dc3028a2f1376 0xaf202ec05d0ad6))) (q (q (w 0xc341518d771796 0x102209bc70d0e42 0x128c0868c351712 0x3f45f2840882fb) (w 0x5f4631800f0ade 0xd7c49f417d942a 0x18141388c048a17 0x8412c42718d2e)) (q (w 0x1c2606d89f48a93 0x163a188c3111b25 0x29bc29d462b8c56 0x2c4c2ce862f0892) (w 0x6ba224c3c70d12 0xf409f41af81ba 0x23fc5d740398072 0x2d842958c78807b)))) (q (q (q (w 0x20c2295cd13007a 0x2d8417f453b85fa 0x8d43a842ff898a 0x74c2e2462f8986) (w 0xe9c52f43cb8796 0x16740dc89cc8e1b 0x1d8e46884488ea3 0x15223cbcd010985)) (q (w 0x31222a4c0091196 0x42c4f847af872e 0x42c0da82d08f63 0x1ede32482cc8f6b) (w 0x1eda329c6770ca5 0x24d23dbc9010556 0x1eee0a5814f0042 0x1efe101898303fd))) (q (q (w 0x1da3e4c40d15fd 0xc3437340778136 0xd743098a928137 0x1b9e66584e086bb) (w 0x13061cd86530981 0x10d426b8adf15ad 0x2002329cca719aa 0x232c48f4445888a)) (q (w 0x1a1c56c47d3852e 0x1f8e46c88170fb3 0x1f9620485791281 0x80a1e5c61b0795) (w 0x73c02282130362 0x188427d86568fdb 0x23a43aa8c4a8feb 0x1fee14285ef12fa)))))) (q (q (q (q (q (w 0xc3a3fec67117d5 0x2324249480183a2 0x32f465d44938956 0x19c414685a317d6) (w 0x17bc474889d05f2 0x29c43308b0485f3 0xc6c23a84b71092 0x1084627431b8ac6)) (q (w 0x9342c68409152a 0x10d406384f9023e 0x124a210c5750d0e 0x31c22a889509f6) (w 0xc0c50c857511ae 0xc141c58d6c8607 0x1f0c07688e903c6 0x39c2e9831a83c7))) (q (q (w 0xc6e58e8bea81cf 0x2a6a22ac5ef05b1 0x124e2258c09155e 0x30c227cc6490b55) (w 0x13ee34385750d4e 0x1e563ca88dd001d 0x2c24125c9730495 0x357c20448058c36)) (q (w 0xb4c4ab480b883e 0x84c0d985fe9023 0x1b8435684090c52 0x17fe2ce86df1806) (w 0x102424880770a6d 0x34cc4f08d5f18c6 0x34cc40545378aea 0x202e46583888dc3)))) (q (q (q (w 0xe1a40ac1d303f5 0x112c20443879196 0x20f66af88379a66 0x1eca421c89b19d1) (w 0x7ea3d9c7cf030e 0x2e345ae47ed8fda 0x2c244fc8bd4908f 0x212630d8417052e)) (q (w 0x16422fcc5f90ca9 0x19562ca8b8d17ae 0x181e43d86650c0d 0x28cc51a80b90811) (w 0x6cc2f98b928173 0x16442918c76909f 0x16564c7877d0b2a 0x32142cb842b0811))) (q (q (w 0x27243f24855901a 0x2dfc5d3857516e2 0x1d0c40b47e5852e 0x6cc2d24743903e) (w 0x20c00745fd8bfa 0x80a431c02110b7 0x2ea118c22b0462 0x8041178b6f0092)) (q (w 0x8be044828b0406 0x207a145c6f9103d 0x203c416486599e2 0x206c002881c901f) (w 0x38c2598274905b 0x21c610c8db284eb 0x374243ac913117d 0x216c10144e989d2))))) (q (q (q (q (w 0x1da419782810fda 0x192448087a3020e 0x116622c89dc8ed3 0x268c27b89850979) (w 0x209c699863290ef 0x1a9468887f69113 0x1604444861c8fef 0x1cec266488b90ca)) (q (w 0x1c7400785010372 0x8a61148409079e 0x8a41e7c18d0f4d 0x220c2258575062a) (w 0x6644168aef0fba 0x8a640b888b10ca 0x1f0c0ca87f70fb9 0x2194266c687104e))) (q (q (w 0x14e43f9473b8452 0x222c0ca83829117 0x1f2c413819f06de 0x2194001868b0e76) (w 0x2de46b5436f8452 0x1c2c38a87270f0e 0x145c10f8663035a 0x13b435a82bd0586)) (q (w 0x257c3e180ed12de 0x19121c1c3151bba 0x1bc422d82670c1e 0x87c0d6870b0e4e) (w 0x3b465884ed0586 0x377443587cf110a 0xc544af8383062a 0x99e0cc822906de)))) (q (q (q (w 0x30821b7c6870fed 0xdbc3ef80e70a02 0x1a1c2ba86330862 0x2de410a40e79066) (w 0xb0c32f866313d6 0x22144af8ddd057a 0xf1435b85f6842b 0x258c2dc436f96f2)) (q (w 0x18fc11e8a0f07ba 0x1adc4dc8c69081e 0xc741b784750a0e 0x20e4442809b042a) (w 0x20d43e280ed01ce 0x8a413381431066 0x20640cc88650d16 0x664444882c81cf))) (q (q (w 0x216c0a8421590ca 0x8a64808107046e 0x36c324838b0cd5 0x1f7428d8a0b1362) (w 0x240411486b3152e 0x15d410a80e71106 0x2ac20440e790ca 0x33f402080c1013e)) (q (w 0x172c07386a08157 0x30640d881710ca 0x2c84225890f0811 0x3043438575104e) (w 0x2194001881d10ca 0x124c5188de081cf 0x21943ee85750896 0x18740738aef0182))))))) (q (q (q (q (q (q (w 0x282a073c8650b02 0x16fa10ac7dd152e 0x19dc2418c09084a 0x112c51884fb0812) (w 0x21942ba80e70182 0x102423b8c2e8183 0x17aa073c649083a 0x30640d88650182)) (q (w 0x2df2133c2450395 0x1c0c19f836f8512 0x271c40f43839196 0x3044138383078b) (w 0x321c186872a8707 0x198c32d86090d7a 0xfa401b85bb0b7a 0x1d6c20083f9076e))) (q (q (w 0xe7444284590aa6 0x207c411850f08ca 0x66440c8821003a 0xa2413e821c806f) (w 0xe0a10ec37f04be 0xde14580c1006e 0xe0e1c08d19104d 0x232c1c187d9104d)) (q (w 0xe0e0608037052e 0x232c55b82050039 0xe0c0608037052e 0xe2201bc81f0df2) (w 0x306169833706de 0xda102c9b908e9 0x207201bc81b107a 0xde40d80370d7e)))) (q (q (q (w 0xa2413e83651121 0x1f721c1c8cb156e 0x4143b743dd9b6a 0x23c3ee88dd001e) (w 0x220c181882715de 0xdc43285751752 0xe4415981ac881f 0xb0c5618517043e)) (q (w 0xc544b784ed12be 0x103c350421f81da 0x15d45d442b3902e 0xace159881a8723) (w 0x209c0d2821f0f95 0x20b42e6885905d6 0xf6c1128c950006 0x2b1a0d2c2b3006e))) (q (q (w 0x21f400c895d164a 0xf6c14380710ed6 0x1734413850f092e 0x203c677882f1062) (w 0x1a2c0d288330286 0x6640d82b3006e 0xdc19c890110d9 0x68c40f40718032)) (q (w 0x1efc0da800e8287 0x68e48081330262 0x36c0838a971351 0x23c48081a3029a) (w 0x1c440b41a38d66 0x1b320d2c82d00e3 0x68a0dac0370606 0x220c11487dd0a36))))) (q (q (q (q (w 0x68e41385750f86 0x36141fb85270ec9 0xda10fc48b011a 0x69431b81b50346) (w 0x337c32341a38032 0x1232114cd570eda 0x16ac2d2838b0cf2 0x87e10f847c850f)) (q (w 0x15d410f87230429 0xa1a10ac8270272 0x8540d1421f8bc2 0x69431b81b5006e) (w 0xe4441141a3902e 0x20b40d281a3006e 0x143c4d7826a8347 0x68c1c8887e834b))) (q (q (w 0x19f2038c071006e 0x68a10ac9b10716 0x1da43e141a390fe 0xa0410141438286) (w 0x68c00c8142850f 0xb2418282148287 0x80c2a2828d0552 0x209c047881f1202)) (q (w 0x50c12883390c92 0x205c00c80370346 0x6640d80710bd6 0x23c49b891b0f75) (w 0x61440f40719196 0x9f412b82008287 0x1a9468c852d0dba 0xa5401280928347)))) (q (q (q (w 0x338466781511a7a 0x1a1c03881a3103e 0xdc00c88cb011e 0x208441185cd105a) (w 0xc370881c804b 0x14d443b4025804a 0x244c6d34093904e 0x9243e180930c46)) (q (w 0x207c00c80250347 0x188c20f8968804b 0x9601283c4842b 0x94128c87f1059) (w 0xace21285a2804b 0x9400188ad1039 0xa541bf4025806e 0xc0e5e7821485d7))) (q (q (w 0xe5c2208ae11a1d 0xb242df8a990cf6 0xb4c19b8a5711de 0x23410143918c92) (w 0x6843d343f7852a 0xc1410f41a18466 0x219c28d8335134e 0x6843f387cd012e)) (q (w 0x1924181839107ee 0x94169801d006e 0x10ac15940978032 0x31dc33884090b1a) (w 0x6d420f854b08e2 0x1a1c04b80c10aea 0x94400c8025006e 0x15e459840259036)))))) (q (q (q (q (q (w 0x2dfc3d781b30812 0x23c1018687052e 0xdc1b887c3119e 0x25e00c8025052e) (w 0x80c6868d950581 0x233c29a808f0e06 0x3bc1b887c3103e 0xa5c01b8097103a)) (q (w 0x68a04bc019004a 0x6440f8b3d0272 0x62c30e40c1812e 0x172a04bc0970182) (w 0x9401b80970fca 0x289201bc81b0032 0x64012803705a6 0x171c1e9825c8033))) (q (q (w 0x20b2012c0490b86 0xd242d54037984e 0x19043d384570bc2 0x180c12f82770c8a) (w 0x6e42ce85c303fa 0x7bc01480ba8093 0x5440188409080a 0x378c0828c3d0b1e)) (q (w 0x1244138aef0fba 0x6e4012888310c6 0x167419e857518c6 0x206400c84210d0a) (w 0x208c61388650f86 0x4e41b584cc8053 0xdc40b88650052 0x1bdc1cf87928053)))) (q (q (q (w 0xc628c81d3078e 0x1261e3808f05fd 0x2d1c2558299001d 0x285c1e3814114c6) (w 0xa443285eb012f 0x312c45f40298032 0x506163881e8183 0x6401480c1104e)) (q (w 0x640148c5b102e 0x30606088268343 0x5040d9cc071039 0x172a0a0c8170342) (w 0x64014814106fa 0x180c12f86448053 0x346466a8c990702 0xa2c41384651196))) (q (q (w 0x644118819184e 0x194c43341418052 0x50601480190282 0x25d437284d9029d) (w 0x232c1bf828903e2 0xd9411780d88343 0x286c0d041b59196 0x1a142e185c103a2)) (q (w 0x18a450d821c8343 0x1f742ce81b50342 0xa2c2328aef1196 0x1a144118819184e) (w 0x50428780290032 0x244c2a14141903e 0x135c1ff8adf0af2 0x209c0d0c43519aa))))) (q (q (q (q (w 0x1f720dac0190052 0x1240148aef0346 0x207c0a081b50032 0x2a20d1c1b30283) (w 0xd92054c201052a 0x63c3d382eb045e 0x232c05481d11436 0x36540d240a9811e)) (q (w 0x207c01b80a91a1a 0x1acc0a080290032 0x24c3e140378346 0xdc40f86b30492) (w 0xb5420440378346 0xda054c61b1732 0xde014801905fa 0x12642480490a6d))) (q (q (w 0x1fc35581530239 0x27405d840902da 0x945048de3090a 0x164c1b282890676) (w 0x167419e8de30bfe 0x5144138aef0fba 0x1242ba86850f86 0x6401480370b96)) (q (w 0x84c3148d38804b 0x1dec15481b1001e 0x35f41da875d0f6a 0x24043428345020e) (w 0x9400c88270e86 0x307416840298516 0x16942d3802d084e 0x262a01bc59d0c92)))) (q (q (q (w 0x207c29a859d0c92 0x9400c80290d66 0x84c15482cc8053 0x2dac3248801005a) (w 0xaa416440498b3a 0x1ec043800e8177 0x4760e88200810f 0xfbc41341418502)) (q (w 0x2ecc1f08212828b 0x192406885091002 0xf2c342859d16d6 0x109c4a282d081a3) (w 0x19242d285a7005a 0xa40a9c2d30b3a 0x343a0d1c019004a 0x16942d38bb3084e))) (q (q (w 0x68c1e3859d0c92 0x6c614b82ca834b 0x640128029034a 0x8c41558086834b) (w 0x169c21386011022 0xb4c2ce86490b4a 0xa40d181450d66 0xbf40d28019004a)) (q (w 0x1ba014c0190052 0x1552037c5750d0a 0x7f448083690016 0x8ac11886ab0952) (w 0x8c1d2820d041e 0xcf421386010752 0x167432485a50b4e 0xa403780970aea)))))))) (q (q (q (q (q (q (q (w 0xa2005c019004a 0x122005c00b0bd6 0xd4c07380d103de 0x6400584170d0a) (w 0x54a005c029004a 0x2c2e58849012e 0x206c00c80250052 0x8e2138c1c8017)) (q (w 0x852012c1c90975 0x12f2014c8171bde 0x1d7a024c2bf191a 0x6140144087876e) (w 0xa6077881d044a 0x21c22c85531a0d 0x209c287839d110a 0xa601488190016))) (q (q (w 0x107c2048481049d 0x3c1cf89a10132 0x22c47e81310266 0x34601483c501b2) (w 0x120412783971b6d 0xf143d3808b013e 0x15ec2bc818f0812 0x94437c802901a2)) (q (w 0x1b8440f88231042 0x684432402984a2 0xc346ce408b8052 0x7a413285e50d32) (w 0x3d402d8977007e 0x1d5c3ad878f07f2 0x11644ac855302e6 0x176c232839d110a)))) (q (q (q (w 0x14d42d686cf1032 0x22c4138029103e 0x20406c40d18016 0x2d842628c630812) (w 0x20601480d1078e 0x206422b839715e1 0x15e41ce858b0812 0x14d4040854d0af6)) (q (w 0xa440f808b104e 0x22e48887828103 0x116c02d83b107d1 0x328c1e9800e80b7) (w 0x1024355840911f6 0xc3434d806c81a3 0x20604086f880db 0x2c644e5845b0631))) (q (q (w 0x20440f40d98bb6 0x22b429b40819046 0x1f745b987a681cf 0x2bbc07ac18d03b6) (w 0x20620d0c8270d16 0x6840054097812e 0x108463180e7102e 0x39e04085750052)) (q (w 0x209c040806f0051 0x361402d87c680df 0x22c2f284311bc6 0x6240c0879f0452) (w 0x37741ad83571c5a 0x1bac4af8845031a 0x15d418a82730bb6 0x1bc073800b0102))))) (q (q (q (q (w 0xeac3808a128117 0x36419d8a1b0656 0x5e43d38731140a 0x61c091812702de) (w 0x1f7404b859d14e2 0x1a2c3e186a3102e 0x204014800b15de 0x208c045806f01ce)) (q (w 0x1be2ce88aa8053 0x2c06980291039 0x7440b40299046 0x20637c81910052) (w 0x22e6bc8b771aad 0x3660888a79059d 0xa72040c081103d 0x30c06780ad815a))) (q (q (w 0x1f432889df0132 0x10246a687a708f2 0x30f400e844b1032 0x15d40838237001e) (w 0x2b412740c39106 0x277c04c8ae5019e 0x2140c687a70916 0x8dc00780c3086e)) (q (w 0x205c4418575020e 0x7440b864d003a 0x2b6014800b0102 0x189c35682fb15ed) (w 0x98c0b28de302ae 0x30e04c80090aea 0x19cc3558a150811 0x18a455d8af681cf)))) (q (q (q (w 0x1f404c80c3135a 0x39c08588830aea 0x11a404b407d987a 0x204056800b0bb6) (w 0x318c014807d0f4e 0x19340408575015a 0x1f6014801d102e 0xe1204bc3410379)) (q (w 0xb3c1b281a71522 0x202056c337012e 0x30e04088ad107a 0x12dc1b2850102d5) (w 0x19cc24a83010dbe 0xf4c0c38ce90f4e 0x15d434380db01fe 0x108c0b640e7866e))) (q (q (w 0x15d46f1859301a2 0x189c1e6884281a3 0xde4248410b8aea 0x378c06885930142) (w 0xcdc2ba80e70216 0x3461b282468143 0x1e9c035895b019d 0x61c06881211032)) (q (w 0x1a8440b87c30142 0x1f42ba800b0d0e 0xa601480810186 0x23dc50b84c50811) (w 0x2042ba80c30052 0xa403e889e8053 0x1f607f873e8053 0x1f2014c0291045)))))) (q (q (q (q (q (w 0xa440e407d866e 0x206c411800b01a6 0x3cc55089b28053 0x1f8c01440818356) (w 0x301c40e80a1904e 0x106c4c683848187 0x11644cb40cf96da 0x190c20a81a916b2)) (q (w 0x257c6398ddd0d82 0xfec40b40d18a1e 0x289a073c18b01a7 0x1b2436040ff882a) (w 0x12f2085c50f18e6 0x44628784f716b2 0x186c20d824b18d5 0xac52341238912))) (q (q (w 0x1a1c2ba837d0dbe 0xae0148bbd0016 0xac64a8123107d 0xa400585d50bbe) (w 0x265437f85ba8057 0x12dc25e865d0cc2 0x7940f48b630572 0x24ec040806d158a)) (q (w 0x2c4400588210a1e 0x1a1c40f80e70052 0x442091c2250142 0x34415c84bd07c6) (w 0x1b456281e503d2 0x2084287893b0102 0x18dc2a6850f0b16 0xa4067800b0052)))) (q (q (q (w 0x219440f80e70a1e 0x33e11280a10246 0x8e2088c2250141 0x69c3d385f3013a) (w 0x1b456281e5031e 0x143c49d88210102 0x20657787dd0676 0x154c1f28bfb146d)) (q (w 0x162c1d588190aba 0x19c422b84db162a 0x186c5db897f1136 0x205c5b882910102) (w 0x1a1c014800b1276 0x17e2040c0e70a1e 0x115c40b83651502 0x153434380290b16))) (q (q (w 0x15e42bd84090db2 0x89440f850f0102 0x94a040c0cf0222 0x2072067c3530afe) (w 0x190a040c0050102 0x6a4061850f063a 0x89440f80e70016 0x88435c40818102)) (q (w 0x22b441b40c38d7a 0x2074014837d1abe 0x20604080050223 0x3602091c5f50015) (w 0x2ccc51f841b089a 0x2c06788171622 0x55e11281230052 0x17c405441658102))))) (q (q (q (q (w 0x33c09180808153 0xc01580290016 0x21d2015c1650102 0x3fc63940819056) (w 0x209c18a806d0ad2 0x207c6da87dd0102 0x9a413080290c6e 0x34ea036c00b0056)) (q (w 0x18dc3678827033a 0x1b60368029103e 0x1bc43c083770215 0x207c040c50f1606) (w 0x2c130826900da 0x1b601580290c6e 0x18dc40b896d01a1 0x2c015825f0052))) (q (q (w 0xae437f81e681ff 0x19841358cd7096a 0x24ec2dc8dab141e 0x42e120823d0a1e) (w 0x344085818f15f9 0x2c0401486371042 0x143c0058af30056 0x207c03680a101ce)) (q (w 0x302036c123105a 0x20b4036802918b6 0x98413480808143 0x20406780fe8103) (w 0x18dc005802b0142 0xb62005c02900da 0x1b430d800b0152 0x207c0028029103a)))) (q (q (q (w 0xc088400b82ae 0x3a005c81b0016 0x3a015c07300fe 0x1f0c44189290ec2) (w 0x219400584a30d4e 0xdd42a483d680db 0x1a1c00587c300ff 0x349c36d408180da)) (q (w 0x113c49489a50716 0x1f0c1ba85490756 0x1a1c411881f1032 0x664036800b0102) (w 0x62c40f406d907a 0x207c1ef87dc8103 0x2a6040806c8143 0x2c0548c7b110d))) (q (q (w 0x2bec413406d80da 0x1f0a054c00b00da 0x1022060c00b0096 0x1c42958135120e) (w 0x302038c00b1a26 0x2f9c03880a90142 0x279427188650946 0x294036800b0d0e)) (q (w 0x128c343806d17ce 0x1d44631406d8016 0x1c6145800b00da 0x3a050c3a3195d) (w 0x1e243a884090196 0x132c03886a7142a 0x1b6005806d0946 0x14ac22089071681))))))) (q (q (q (q (q (q (w 0x1be201ecd13007a 0x1c603682970e06 0x100c04480770179 0x1fc3d3845112e2) (w 0x1be40cd83750a92 0x1c43438b310fba 0x207c006800b00da 0x1c6005806d10ca)) (q (w 0x207c03681b119e1 0x265c6c7407180e2 0xa343fa4077840e 0x13ec31086db0d5a) (w 0xdf434384e30946 0x1b6005806d00e2 0x24ba038c10d0ec1 0x1f0c00584a30d0e))) (q (q (w 0x2a640f818b00ff 0x4fa05ec7050e95 0x272c035838b0e12 0x1e64090806d00fe) (w 0x1a1c05483750756 0x2a427188190016 0x15d4432406d8016 0x15d4040407f80da)) (q (w 0x6443e240a980da 0x44c12c40c18f9a 0x6143d387dd0112 0x207c3e188cf031e) (w 0x15e42bd85750016 0x2a403f837100da 0x128c0878be080ff 0x128c47f84c68153)))) (q (q (q (w 0x32e005806d0af6 0x11942c5850109fd 0x2c25180cb0fd6 0x15340c285790af6) (w 0xbba065c7c300da 0x1e7c3de8d2d066e 0x32e0c580ca81a3 0x2543d580a1099d)) (q (w 0x25605f8041015e 0x22841068b350525 0x27c29e810902ce 0x6443d487df090e) (w 0x304204818f030a 0x128c68d89c68143 0x15ec2bc84090016 0x14f404a40bf80da))) (q (q (w 0x121c14d847b013e 0x63c0c2879f0f7a 0x15d434380a1017e 0x32c5a9807f07b6) (w 0x1b42bd85790812 0x3443e2407f8016 0x2a419c818f030a 0x10242ba800b00fe)) (q (w 0x62c036857b0af2 0x1fe0368575103e 0x2e5c1f88043001d 0x120401e89070226) (w 0x6141ca879f0f7a 0x2c05f87c7031e 0x15ec2bc84090d0e 0x207c0c5807f00da))))) (q (q (q (q (w 0x265a01ec06d0aea 0x20a2021c9611902 0x6143f5406d807a 0x2560c287e080ff) (w 0xe22050c1ad035d 0x26448d814702c2 0x1f4c3dc80891792 0x10a04cc8cb052e)) (q (w 0x10e2a8855b0d2e 0x9d42d3887114d5 0x2084629859d11d6 0x1b5c5bd82a70c1a) (w 0xbac51c8355137a 0x1e9c0448295136e 0x37bc411818f0562 0x14040ac8817104e))) (q (q (w 0x162428685030a1e 0x1b40c888cf0b0a 0x205c3e98534817f 0x26205fc0bf0322) (w 0x1ac440b82970ac2 0x157c2c5845708ce 0x64405f806d119e 0x223a04cc8190f86)) (q (w 0x62c04c40bf95d6 0x220204cc9c71036 0x286c1bf83550abe 0x1a242ce88271002) (w 0x31b440b82970fa6 0x233c3e18099184e 0x2cba060c06d0322 0x312c2f785fd1002)))) (q (q (q (w 0x31b441386890b3a 0x1acc04940cb984e 0x30407680990196 0x205c3fd88268127) (w 0x31b43ee8c7f0183 0x24c1ee806d184e 0x12e2049c81b0132 0x2af420084b504ea)) (q (w 0xfac20583af00c6 0xe2c1d48ad307ca 0xbe2d285a3005e 0xbc42a8850309e1) (w 0x2b3c55e869f163e 0xfac1c6838f0bda 0x16645bc85b903c2 0xf0c6cb85e1005e))) (q (q (w 0x21c30281750d52 0x208c049882108ca 0x1b40b8881900da 0x18e176820a805f) (w 0x732043ca7d0785 0x23ac38d826d0352 0x1434043860b0bce 0x162c11f85010a06)) (q (w 0xcfc232855f0562 0xbc2d6809319e2 0x5c4413408780da 0x208c03680870133) (w 0xc2c3a040879032 0x158c32e8499077e 0x3c40ee8967169a 0x16b43ee84650a22)))))) (q (q (q (q (q (w 0x132c0178087178e 0x21c03f803d0126 0x136a017c087012a 0x19cc2228659088e) (w 0x23a436389130cd2 0x209c19f82850bde 0x198437e407f902e 0xa94021813d137e)) (q (w 0x208403f86970a1e 0x302021c1910c6e 0xbc0c8804302e2 0x6a4192404380da) (w 0x206203fc2bd057e 0x21e2a380438086 0x261c2b1864b104d 0x1f746868aef097a))) (q (q (w 0xbe0178043010e 0x265c3a483930875 0x359c6bb87850356 0x144c34b82071b1e) (w 0x1b0c3e140438a0a 0x25612a8824810f 0x3065a08b450811 0x1f42065c37105cd)) (q (w 0xd6467d40d19aea 0x934556840881cf 0xb8434940f1921e 0x42e18e8d5481ff) (w 0x4364148da70fb9 0x3452088c01b0725 0x3062089c56f0ae6 0xc7439241238c1a)))) (q (q (q (w 0x2bf40f44135861a 0x12641c68996827b 0x51e25b84bd0d72 0x3c6298811301e1) (w 0x218a0abc3c71a55 0x218c49b40fd81fa 0x5863dd81311236 0x59623983c10eed)) (q (w 0x1a241e685730c55 0x71c22e81e882d7 0x15cc5ed811282eb 0x3c0998bd88227) (w 0x7ec0ec82028303 0x66e2b58a548333 0x6861de80571bcd 0x16a450f802702cd))) (q (q (w 0x30ac0078235074e 0x68e236864e804f 0x1a5c45788d50d75 0xbac08e8a1a834b) (w 0xa5c381411d852a 0xd941bd8a10835f 0x6d62eb8a228363 0x32e20dcc51b0949)) (q (w 0x10405741bd8a5e 0xd2c113809d13a2 0x1802020c16d02ce 0x27610185a50512) (w 0x1f0a057cd050d19 0x67458341678376 0x20920b6c825032e 0x5b43ee419796aa))))) (q (q (q (q (w 0x3fc40b416d903e 0x1ac08c813e81ff 0x3fc07280951032 0x2c1c412419d904a) (w 0x2ba0cec183033a 0x2074077881b0a62 0x5b44128827012a 0x5fc58340ef833a)) (q (w 0x14044ea41cd904a 0xc7c07281390422 0x76419687c283b3 0x3be077819d02da) (w 0x2d54414846b1035 0x73441280ef0f4a 0x1d420440ef8fba 0x19b45fa40758a42))) (q (q (w 0x3fe07f882482db 0x1a04430818b0e99 0x2104086419d904a 0x56429f8819103e) (w 0x25440e80ef104e 0x1302086c817033a 0x209c077853f1652 0x2142086c0ff021a)) (q (w 0x2074603810d0df6 0x7f2086c823012a 0x7d20cec34704fe 0x207c5aa88290252) (w 0x2c6c4128095103a 0x5b404341cd904a 0x73441280ef0f86 0x21c2d887d4810f)))) (q (q (q (w 0x1302043c825039a 0x424377416d975e 0x14fc0b6853f0f8e 0x209404381cd01de) (w 0x20a462188a8839b 0x17440e6884108ca 0x2074077853f036e 0x25440f808704e6)) (q (w 0x3182043c827021a 0x21e4118087012a 0x5644138def1175 0x436412808701de) (w 0x12442d0802b0339 0x32d42cb8541150e 0x73c334866d116e 0x14e40578c650d1a))) (q (q (w 0x2be5f88c2b0666 0x1a4c09c80cb0219 0x3bc0438827015e 0x2074603881b104a) (w 0x42417340cb812a 0x1a4c5f880af1756 0x21c065881b104e 0x209404a881d180e)) (q (w 0x62c430408781de 0x2094576828a815f 0x3fa065c81f0322 0xb940df40ff8312) (w 0x3bc41280ff0f86 0x22e458d40ff8196 0x20a43f98a08821b 0x207440c810d0a66))))))))) (q (q (q (q (q (q (q (q (w 0x209406580ef012a 0x169411681c0821b 0x14cc261867713ae 0x17220cec109046a) (w 0x14cc06887d70fe6 0x14cc0ce40d1960e 0x2c1c1b88b1b01a2 0x21c35980ff021a)) (q (w 0x34607780cb104a 0x14cc068816d01fd 0x206c41180ef0196 0x1e9458d88191552) (w 0x3464128b07104a 0x2c6c256819b1051 0x2094068808701de 0x1e92068c7a50196))) (q (q (w 0x21e04380d114fe 0x1fcc67e83431bc5 0x634414867f0f4e 0x32c0778825010e) (w 0x2272043c82301a2 0x3440c40cb8ffa 0x1e9c2998710801b 0x3460bf81870fba)) (q (w 0x207c0688a031035 0x3460c587a5010e 0x3460688acb1049 0x16ea077c5670f19) (w 0x3443e140ff848a 0x644086c82515da 0x21c316882682db 0x2962043c81f104a)))) (q (q (q (w 0x209440e80871756 0x2d5404a80d102da 0x432043c81b104a 0x20740438c0714fe) (w 0x20945aa8829012a 0x34601f89ec810f 0x179a086c21919a5 0x182c34e8cf912f2)) (q (w 0x1b5c36a89bd15d2 0x29c40b6c17702f2 0x1bcc06881e6833b 0x1af439482b90e92) (w 0x34604385df15e6 0x6de1328d870b0d 0x706043803d1039 0x7361d6845b13dd))) (q (q (w 0x252a0ecc5051565 0x7761f48015802a 0x209a0f0c6891041 0x1fba0f2c0db197e) (w 0x1e9a0f7ccbf1982 0xe2c5d241f189ca 0x209c0f8cd5103e2 0x7d614580870bb2)) (q (w 0x35449884c90811 0x201c3ee42018b3a 0x15cc2c985010a72 0x3542fd84090862) (w 0x20842ce820107b2 0x209c0f0881b01da 0x7d640e81f50516 0x206c538816d1051))))) (q (q (q (q (w 0x21c2ec828b03e2 0x7d641381f5103a 0x229c56680730155 0x14cc25187a7052a) (w 0x61c0bf81e10fba 0x1ce40e8189102e 0x1cbc13c8ae70409 0x1764076809b026e)) (q (w 0x206c043869713d6 0xa2c03981871006 0x20a40c481f50d2e 0x37416f80d080e7) (w 0x1ac694813f01b6 0x27ac0b684a3095e 0x1cc0358697036e 0x20a404385d903ea))) (q (q (w 0x79c15b84e8826f 0x1dcc4f6803f0a3e 0x1ca43a287590dda 0x1ac04385d90e4a) (w 0x5cc179420581ba 0xc341518ae906c2 0x81406841738d2e 0x17640358d3113d6)) (q (w 0x4fc0b980dd010e 0x6dc0ce816d1a52 0x1604068c69702fe 0x1ac04385d90516) (w 0x315c6c68978833b 0x1eb2093c1270e4a 0x25ec0d58ced12f2 0x1cc40938265179a)))) (q (q (q (w 0x42c04d817902de 0x214c4e980ed110a 0x7d42ec8137033a 0x42e039806b010e) (w 0x1ac08580d110bd 0x1764145858100e6 0xb0a039c1f5010e 0x346043821714e6)) (q (w 0x42e2db834d0b71 0x1bcc093c3b713d9 0x198c151810a826f 0xc92085c063057a) (w 0x1a7415e87570e7a 0x200c22d84610cbe 0x1764085820907e6 0x7ba0b7c0870c0a))) (q (q (w 0x434068419d8946 0x21c2ec816f01a3 0x67440d410d8c0a 0x207408680db01da) (w 0x1cc145818902fe 0x5ec602410d9052 0x676414816f94aa 0x1e32086c073021a)) (q (w 0x1814068406380c6 0x4fc0f2881a81a3 0x1ac0b6881d14e2 0x674086828b1052) (w 0x20a2039c1c100e6 0x1cc04383db00ba 0x1d6c55283e6821b 0xbdc4f6416d9296)))))) (q (q (q (q (q (w 0x7060c987a6833b 0x1fcc3d38067085d 0xa4145889f0a66 0x19e0438073021a) (w 0x69c039cb931041 0xc5427682c30bc2 0x364415e41e5902e 0x1f7429987f283df)) (q (w 0x39404380291412 0x19e086828b00ce 0x208a072c13b0339 0x6ac4d9406780ce) (w 0x352c09f410d871e 0x23ac1218a928277 0x231c4cd8c9d1442 0x26c1d985d30772))) (q (q (w 0x1b9c0b6419d810e 0x266c0ce875b01d2 0xecc2e983b9118e 0x23aa0b6c0871996) (w 0x28bc305812315a2 0x7d604d872b085a 0x303c2b682a30e2d 0x28ba102c6971102)) (q (w 0x8141b08ca50246 0x22bc6b18ddd0962 0x199a091c69713d6 0x24443ac805b1616) (w 0x48c1868135056a 0x1a5c4f5880303ea 0x19c3e1405b910a 0x1b6036881c80cf)))) (q (q (q (w 0x48e437803d10ad 0x4d641380f11039 0xf6c102cc4b05f1 0x20840408135104e) (w 0xf442e413580ce 0xfb409a420790f2 0xeac5324135810e 0xe2c0f389cb0386)) (q (w 0x17bc3bc8b95034e 0x19c106c06b0bbe 0x207410680868423 0x83609a80671042) (w 0x856106818b10cd 0x87642e877100cd 0x1ce405f89bd00fd 0x5fc4bc817702f2))) (q (q (w 0x214453880ed021a 0x83410a821d0312 0x844091407f826a 0x21c09a807f040e) (w 0x34a44a3407f903a 0x21c1f6807e817f 0xbe017881a80ff 0x43632b8ab50345)) (q (w 0x1f74086848f1411 0xa5c3b8881b15de 0x4342858816821b 0x1fc033881d1042) (w 0x1dc440d410d8102 0x207409d812381da 0x1ac040807f00ce 0x15ac05f410d821a))))) (q (q (q (q (w 0x19c31b810d0252 0x4360368086817f 0x14ec0574135817e 0xeb42058b9e815f) (w 0x15342bb84d50812 0x208420b88490446 0x34a4414818b015e 0x19c31b8ca90252)) (q (w 0x5de0c48135017e 0x4b4542840b16e9 0x2ec4557854d0812 0x1fa43d985330ae2) (w 0x32a44378861109a 0x102404f8040825b 0x1f04299848f155e 0xabc043800b0fbe))) (q (q (w 0x4b441480af082e 0x62c694813f01b6 0x1acc033817f0252 0xf6c26580bf00fe) (w 0x5dc2ef800500d6 0x1060c48135010e 0x14e406388090fb9 0x206c07681e30a02)) (q (w 0x207441380670ee2 0x1c3c050407f8102 0x26c39487250de6 0x4ec0308059193a) (w 0x184c1b18a92813f 0x2074091809f0143 0x1fc02080670102 0x1384093407f821a)))) (q (q (q (w 0x27e39287490de6 0x1ca2057c749026d 0x219a04fc5d3013e 0x2f7c40d40bf9096) (w 0x1644f64123810e 0x1c2c38986e90e92 0x334401d826680b3 0x198c3328ccd0b76)) (q (w 0xecc2e981ad057e 0x14091403b810e 0x16ea091c0870ba6 0xc743318ccd04ce) (w 0xf9c00d82c3057e 0xecc2e9800100c2 0x7ba00dc0870136 0xec030c31d173a))) (q (q (w 0xecc04d801b00b2 0x21c66585d3000a 0x3fc30b401b8246 0x27fc330849d087e) (w 0xecc2e98a4119a2 0x39401dc0871996 0x18dc446801b01d2 0x21c2e980050766)) (q (w 0x6e020806700fe 0x356a02cc2170415 0x2baa03fc1a9042e 0x5fc072c20b02f2) (w 0x1fc1db878d027e 0x21c2e9806b02ea 0x198c58240ff8312 0x442091c78d057a))))))) (q (q (q (q (q (q (w 0x2f340128aa10826 0x1e740af8afd0e92 0x1fc09181930616 0x10342e9806b027e) (w 0x39404389cb13de 0x4fc03f81750246 0x21c07f85d300d6 0x11bc6ec893a81cb)) (q (w 0x9455086ed13da 0x1c943a487670ee6 0x67c183861906ee 0x272c20680e5032a) (w 0x48c0c580ff13de 0x1ac09f807f02ea 0x1ac09d80870ba6 0x19c043863700da))) (q (q (w 0x27a012c01b0082 0x174c03581750562 0x2b1409e407f810e 0x1b442508666813f) (w 0x9ec0f485b50b66 0xedc21480070e5e 0x27c34f82a301da 0x1ac07480dd02ea)) (q (w 0x1fa003c0870ba6 0x1fe06e80e901da 0x21c2e980af0e51 0x37407480ed00d6) (w 0x27bc3e489ca813f 0x2ba400385650ada 0x27c31b807f030e 0x21c2e9806b02ea)))) (q (q (q (w 0x1b4c0bd86d0800f 0x1d2c32f89ed0b6a 0x79c10c8bed0576 0x1c0d48d5b1986) (w 0x174c03580e901da 0x21a2003c189010e 0xf442987710316 0x21c00380ed103a)) (q (w 0x6c0208067004a 0x206c6a781de800f 0x5b457f80bf0326 0x1431b88c70aae) (w 0x1034303854d08ae 0x174c4f784330e6e 0xea012c0870766 0x1c31b80250252))) (q (q (w 0x1f0c03380410036 0x26bc0328582800f 0x141d98a4119a2 0x2b6a00dc0870ba6) (w 0x275415e80258b06 0x21c2e980050766 0x342c01286428077 0x174c00283b3002e)) (q (w 0x6c01d80c5010e 0x144c05883e48083 0x34bc4a8406588be 0x5740d240678d2e) (w 0x141dc88c7033a 0x1fe18a80870ba6 0x21c2ef804315e5 0x10e46a584d48087))))) (q (q (q (q (w 0x155c65080431326 0x21c2ef80051166 0xf540678bba813f 0x22cc0218728815f) (w 0x10e04385df000a 0x1dc034817511d5 0x21c2ef899b080e 0xee44cd87570086)) (q (w 0x21c2ef8005118e 0x2a3c50340438766 0xecc0028a2715c6 0x2a8a03bc72b0e96) (w 0x21c2ef807708be 0x5c0e48a2280ef 0x35dc28985150b06 0x177c002809b15e6))) (q (q (w 0x101a058c3b3010e 0x10c174806700d2 0x1446383b91336 0x161d980870bbe) (w 0x18fc32080b704f1 0x10e390872f0bda 0x2062034c55f1709 0x1bc62340b7800e)) (q (w 0x2dc0c5881f101a 0x21c0a288271042 0x1734068810a80df 0x1d5205bc605010e) (w 0xc1462840bf9bde 0x19c407682bd0092 0x34411404987b2 0x33e1b68818801b)))) (q (q (q (w 0x344021840d13d1 0x712021c0ed0c0a 0x1d3c32d869d16be 0x10c22e880307e6) (w 0x2272021c0ed01a2 0xf643388a4b0b5e 0x173406ec8230bde 0x372072c08701da)) (q (w 0x10c4f940dd81da 0x37405b82091006 0x5fc0c380e501da 0x552021c0cf1036) (w 0x2de653881d0006 0x162021c0870086 0x257c0ba81eb0546 0x175402f81ab19f2))) (q (q (w 0xd4202cc08701da 0x1ca42b18d6d0e92 0x26d206ec0ed0416 0x3b42ea8cc3014e) (w 0xd8c3ff40a7810e 0x3962ea8613038e 0x181441185ef0091 0xa8c34f83610da6)) (q (w 0x39405381a901ba 0x33c40d817f00b2 0x1b40218087016e 0x62404380b70996) (w 0x10e003806f0316 0x12630280d100c5 0x308a021c043104d 0x16614a808d154e)))))) (q (q (q (q (q (w 0x4a031c00b10a5 0x11fc64040139146 0x2074271881a80df 0x23402c80c0814f) (w 0x20843ee87a7142e 0x2bbc0c38817103a 0x10c40f8819014e 0x195a02cc0070316)) (q (w 0x3294506408d852e 0x17346028da113d6 0x2de34b80870c0a 0x30fc1c581ad1365) (w 0x4ec0768055087a 0x28404d87250e1e 0x206405380ed00c2 0x16405b8823103e))) (q (q (w 0x1b40c58043000e 0x249c30e4059810e 0xe409780db00ba 0x10e43c886f30776) (w 0x4c231872b0e52 0x127c1b08363150a 0x29342b58665092a 0x4a426586971906)) (q (w 0x165441440c1810e 0x2064001808700c6 0x1640608087103e 0x6240c58043000e) (w 0x30657780a680b3 0x12243ee880d198d 0x145c20940cf9046 0x1ca40fa805f00ae)))) (q (q (q (w 0x26c06788030276 0x207405380ed00c2 0x10c34b80590182 0x28ba02bc0071032) (w 0x20202fca9302f6 0xc54077405780ae 0x68415c8d6280c3 0x36f409785db09d6)) (q (w 0x1d4c37987910776 0x173c394872b0872 0x127c1b08363150a 0x32a467b80131146) (w 0x4a46418a4d0ad6 0x10c00380870d2e 0x434009c05700b2 0x15e2ca87f08087))) (q (q (w 0x1254268854d1a9d 0x31dc02b853313b6 0x18c094817f0fb6 0x4c02180870006) (w 0x1f0c04080071032 0x112425587f88007 0x202a003c68917de 0xa5c0df838705ea)) (q (w 0x2eda009c0031196 0x2f941564043900a 0x84c5e18929001e 0x3343a8884f0946) (w 0x15e344859d1002 0xa5c1c38c151015 0x318c2b7811280b3 0x81441340638ea2))))) (q (q (q (q (w 0x15e411800300ae 0xa5c02c8a8d1015 0xc043803d0172 0x209c08f881680b3) (w 0x30646581608137 0x10e23b85770085 0x142c40b80591045 0xc01880570d66)) (q (w 0x21c410806d103a 0x343465b891480af 0x1661b887dd0626 0x25540a481f70295) (w 0x10241e984d9126a 0x14e42c7816b14ce 0x209c10080d500b2 0x21c01e881b0a16))) (q (q (w 0xc031859d0d12 0x2bbc0b087dc80b3 0x4e4467809b1036 0x30400140cf8006) (w 0x18c02c80ce8183 0xc40e80570c6e 0x207c043806d1042 0x232c1b7880a80af)) (q (w 0x132c285814480b3 0x208a031c057010e 0x4c40b40cf80ba 0x207c0438053109e) (w 0x21a031c06300ae 0x12c03180cf819e 0x1e6a031c00300ae 0x34641480438086)))) (q (q (q (w 0x1540448a5b0f4d 0x9c0f980aa81ab 0x14cc50e8b0d0c5e 0x6343d381830fba) (w 0x25341c580d502a2 0x208c0f280db17ca 0x16740a281bb184e 0x344043837100a6)) (q (w 0x132c025881f00c6 0x20ea013c00300ae 0x4e42780430026 0xc0a580fd029d) (w 0x74c02785c68157 0x7b460e8072809f 0x24a42948be502a2 0x16434280ab009e))) (q (q (w 0x4e446788171052 0x18c01380130b3a 0x12c40f808700a6 0x4e00180570996) (w 0x132c009861d010d 0x644009c82100ae 0xaf2027c5ad004f 0xc09c82bb002e)) (q (w 0x1662518c00802f 0x1e9a031c04f102d 0x16b4009818f140a 0x4e402788cf1052) (w 0x472068c0630006 0xd9c0c787a70112 0x4c09c804f119e 0x286c41480030b5a)))))))) (q (q (q (q (q (q (w 0x4a044c06301a2 0x2243ee85ad030a 0x16b400980790113 0xa5c09c804f119e) (w 0x34da03cc0630006 0x187c0e885c5051e 0x1f7403c8a1b0282 0x4e402788cf0996)) (q (w 0x33c03182970006 0x16b400981850112 0x14c41380030096 0x1f72031c81d010e) (w 0x4c03181850182 0x13e02788170b5a 0x209c031cbf7138d 0xc6018809280f3))) (q (q (w 0x24e37d80991035 0x22402785ad0026 0x16b4009804f0062 0x3da018c003010e) (w 0x401a89ed017a 0x940374001818a 0xec0008041002e 0x4e41d9801b00ca)) (q (w 0x1df45dc40018006 0x14cc1c583a107ca 0xc414864d1456 0x207c63688190766) (w 0xc440b802719e2 0x5e001804b010e 0x6e00181af138d 0x283c2dd8b050395)))) (q (q (q (w 0x191c580865b09a6 0x10542898c6f1b1e 0x119408089a503ba 0xecc00d882303b2) (w 0x164200dc0311042 0x33442a689af0a02 0x2ac6ca81211482 0x206400d881f0706)) (q (w 0xc44108c6d1052 0x232c0438053095e 0x21c0a28003002e 0x5e40e80030096) (w 0x9c63680011031 0xc44918817062a 0x5c34b8087095e 0x205c03f88188003))) (q (q (w 0x209c00b80010026 0x1cca000c08700a6 0x266c1918719118e 0x206451783b30c22) (w 0x21c2ab882118da 0x27ec40c401b8062 0x6c00980ab0242 0xc00088cb002e)) (q (w 0x12c0438053104e 0x20a2000c81d0006 0x21c01880010032 0x5e01888208027) (w 0x206c416849706e5 0x4c0008557002e 0x51400080870c3a 0x23043954001810e))))) (q (q (q (q (w 0x1a5c1af842d02e6 0x6000881c8027 0x10641af80131101 0xd7418a8b65115e) (w 0x426580570d2e 0x207c07388228027 0x163c22b83f2802f 0xc446bf854d069a)) (q (w 0x181454189e709ea 0xd7c3ee8539002e 0x207c26580570306 0x205c67888270002) (w 0x21c00084cb00da 0x33c40098816802f 0x4265806d002e 0x93440f4013810e))) (q (q (w 0x1ebc0b284090322 0x209c636887f011e 0x40188003010e 0x1f7200bc8170026) (w 0x137c0dc86690a4a 0x30fc2b781310716 0xb1c254881f0f2a 0x1ebc0b2881b0812)) (q (w 0x31b443f808f0096 0x21c01880010006 0x4e40b80170026 0x271c00bc0c10001) (w 0x246405540198026 0x4c46585490eea 0x206a00dc0030002 0x1a5c3ee801b1452)))) (q (q (q (w 0x6440f809b002e 0xc00983711052 0x60438001007a 0x1e34000826107a1) (w 0xa009c00115ea 0x21c000868b01ea 0x52c5c18131001e 0x21c000868b03b6)) (q (w 0x209a00bc00302b2 0x33cc2b7840914c2 0x303434581db029e 0x18400983050266) (w 0x457a800f0066 0xc07c8105010e 0x1b4432801701b6 0x205c32680870996))) (q (q (w 0x5e04287928027 0x209a00cc1570f25 0xdc440d8171017e 0x564001804b0026) (w 0x3664562401b938e 0x12407980e318e2 0x1a400080b7030a 0x36b43a3803f0c0a)) (q (w 0xa0c2af8a0d0d3a 0xdc400d88230562 0x132c03680030026 0x6e40f8821010e) (w 0xe6414f84531625 0xf1c34480090266 0x23442cf800e8013 0xf4004c009002e)))))) (q (q (q (q (w 0x5e00d8003010e 0x2e447286250fb9 0x2dc410401b802e 0x209c34b801b1046) (w 0x4c0018017023e 0x9604384cb00da 0x26c34b801b0ec5 0xf4001801306e2)) (q (w 0x1b400b8025010e 0x17d400bc0870996 0xf400480870002 0x62004c0870006) (w 0x15cc42a86350efe 0x208c0048ba90912 0x400180170bb6 0x260098087007a))) (q (q (w 0x21a00bc0630005 0x5c00cc009005e 0xc04d8827103e 0x153a009c01306e2) (w 0x1acc1748cab144e 0x208405082b1016e 0x42af8a8b145e 0xf441480130d2e)) (q (w 0x1c448d4017810e 0x5c02a81490037 0xc63f87dd0212 0x21c01e88290026) (w 0x5c3b8881e802f 0x20a400980b71046 0x5e4108087007a 0x2bbc40f80b90fb9)))) (q (q (q (w 0x5c012c81b0032 0x20a400980b71046 0x5e4108087007a 0x1a245ec879700b1) (w 0x9e2518bc31252 0x9a017cbd30225 0xc2c080190036 0x66043803d002e)) (q (w 0x6e00987710049 0x5c2518bc302f9 0x16c40d40258006 0x207c00d8823004a) (w 0x5c2d680010032 0x2064043803d1052 0x2458b80130012 0x514004c0870002))) (w 0x13810e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,1245237),(2,314474553042884138092301033513),(3,9372026980363715403977),(4,1761333),(5,17114497145),(6,14295105608),(8,2109568691251464584298080327868434),(9,1015861),(10,3320792278522472734729),(14,12953264180),(16,84121834545192),(17,1135039063399112893),(20,140203840405625),(21,80274080735272),(22,1017930077441392789),(23,9076811516791234404502),(27,623994323872359171437967605800),(28,39034340671495),(33,140203907670241),(35,4462657519995044427008637865156681),(37,14295834777),(40,76473450416678704055296052),(46,7379269653164534194229),(47,8523849838),(50,37782769222615993248432188),(51,38388006895679900993626157),(54,8456708182),(57,15839035494),(58,76472417322445533625852039),(59,170159794741738596394481436945490020499497),(60,968391028141686881),(61,110510113611816),(62,869295893689450548),(64,1835033),(65,84121834528808),(67,983093),(69,1017903684128563285),(70,1085498366040219688),(73,117661972291681),(74,1761400),(75,801735851965055028),(78,5111761499650913878471174930890792),(79,21104030011615395928536488712685846569),(82,968391031362994228),(83,123708547711060),(84,968391031631585332),(86,42373057311451808005997145433733144601),(87,77077913371531361235042345),(88,20771276762515151087606419678161993751),(89,10469515289),(90,27204041017111690512547879),(93,846779546632224820),(97,68727664771117),(99,139103322218702),(100,1085494518890553545),(101,139104395952292),(102,132506655056079),(105,4295393304),(108,8117414167029220417588),(112,314474552304838721562902642716),(114,572023680042131497),(120,1139543211977138389),(125,84122639949876),(128,4169432591650964299855),(129,117107988783156),(131,86321931657268),(135,117108257234996),(138,8117526754820881481780),(139,117107988668468),(140,14361501719),(146,1148524020200775732),(149,4058752127208035393543),(157,572025873830674440),(161,1835037),(162,14362312825),(163,2535603291679361968748515425615892),(169,72544072527512889412976680),(173,2576143351179295940261280410353708),(174,69827377209365),(177,15033663632),(179,14294777880),(183,69827377897575),(192,74356870952121120821756036),(203,2089080),(204,8486331033006531444776),(205,572025879736934487),(216,631415918076926246499239755921),(217,14362312789),(218,3800452665382795550758),(219,38387896287282397079478280),(221,14295441480),(222,123709353992337),(223,1013427026496037017),(224,9663914009),(230,36574175399359794083340313),(231,96218475716648),(232,127005338427432),(233,127004801294376),(234,9076838540037728886919),(235,123709488226449),(236,4612194978517702336585),(237,1116998273119723561),(240,16577650790),(248,626465669888815022535158079513),(252,6789194543930004275240),(253,828759099600830504),(254,792724804889280552),(255,828753601908244520),(257,828759099466383400),(269,38388006927186405009727526),(274,1835073),(280,1067454278367510568),(289,468430990793498671),(298,2040023),(311,4169459613796336648237),(312,38388006967746843095334996),(318,106114751782952),(323,8892159402077714448424),(331,132504104607784),(340,12550823988),(341,12013690932),(343,9408924972110023557313),(354,103916265185332),(356,846777896962129972),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(361,106115287646248),(363,16711688244),(365,136901613223976),(366,16711360564),(369,4169428079254102941764),(391,9076883578784056729766),(396,27203967239142594794635270),(397,139104395690148),(403,37478951172067865758367772),(404,33854018585813373099032620),(407,842263300809064500),(408,139100905914420),(410,562996686692261913),(411,106115556941876),(417,140202833739983),(430,572025879065534511),(487,1179713),(512,224306412503116),(545,572019280922140745),(554,76473450493252542641373236),(564,508963937396793361),(595,76472860120800716390563846),(622,122060220711062),(625,123709488275657),(627,38388006963242141405921340),(631,122060220457095),(636,129755525840936),(638,76776087812551869449257115),(679,139654889046108),(702,9335043399330678931601),(717,1639371844329504829),(735,124257967702056),(743,562979093835259945),(754,37783101318059662709833774),(756,117110337478708),(763,54432000286740),(782,117661972242528),(792,1013428127953821748),(794,76775681939148450454683841),(804,11073388584),(806,1278017),(810,132506252460245),(832,2040039),(839,16711868600),(855,1017930623573082164),(866,122060220711091),(881,108313439240333),(890,224851335888900),(899,1572889),(902,968391028141760564),(906,3350821),(910,1013430876867518609),(911,3837341644433029365768),(913,85772108210197),(914,217707194990636),(918,982955827027461095863823540265),(922,7859182271294428389428),(936,127007888285736),(939,222657145061452),(941,217709342736460),(944,118211795386501),(948,1085453832127152168),(952,132506252402901),(956,139104396042404),(970,8892344071655152361618),(976,1035945575461928982),(977,828752501658509364),(984,828760198239789108),(986,6936804518167793008680),(987,689132116713570344),(991,8486331026406911295528),(1005,123709756711113),(1014,56221839806623085169639464),(1017,140202833838225),(1025,69827176570927),(1030,123709488226505),(1033,1013430326977044532),(1034,8523224521153279221800),(1046,14363033704),(1059,1148550411231862990),(1063,132506654711848),(1066,1067476821175042249),(1074,1835200),(1081,631424986975536369779006291990),(1085,463922444504809545),(1088,69827377741886),(1090,563012081533165641),(1091,1277977),(1097,1139511872674177076),(1099,130857387319462),(1104,8117549263472565567628),(1113,572025878663061551),(1117,1139547610023633084),(1118,990909030103982132),(1120,563017027993190445),(1123,572013783632502857),(1134,1013428127148482695),(1143,846777895552704564),(1144,959370087072161844),(1145,959381083329691700),(1146,1139548159443738676),(1148,1139548159778988084),(1152,101715093651496),(1173,905307647808536721),(1177,136901613223960),(1188,95668719894569),(1193,1139534413736378525),(1200,69827377856604),(1216,1017903684128817244),(1220,106115489980583),(1226,68727664648261),(1227,4132561614353581309996),(1228,69824827531286),(1230,123315045791160495952724012),(1231,105011884277870),(1237,106115557081140),(1238,103915527053364),(1243,8117414155484079988869),(1244,37782363340203724858834988),(1266,1108007568553975958),(1286,572024230469492830),(1294,123709353599123),(1301,1013427027301343385),(1303,69827377872990),(1307,40878588655868438485289975538365308936),(1313,572025877857533981),(1314,846777894210412596),(1318,69827377684542),(1319,1108012517093875847),(1321,959382182505422900),(1322,572025879736934494),(1323,1022420481855488052),(1326,1022418281489924148),(1330,127008023036070),(1332,4058752127208035786790),(1341,1139540462862303355),(1349,563017030140936269),(1353,69827377872958),(1355,138548934615101),(1356,124258303909940),(1365,17046183999),(1368,8117526743274465820724),(1372,4462657519994195737160312458649670),(1380,106115355779217),(1381,2039934),(1386,37783433377478385121165357),(1420,3837283095438648746009),(1425,5792966772361092284561),(1426,68725181653069),(1438,10469777433),(1445,1013432526134952140),(1447,8117490733720443977873),(1451,140203907621071),(1459,508960090515800137),(1461,132506654711860),(1469,572019281996005438),(1477,132506319167540),(1479,139102516387892),(1481,15839584420),(1490,4169432575156343218193),(1498,69827377741871),(1511,139101174472756),(1518,139102986543292),(1522,123709353992340),(1523,1108007568553951367),(1525,139104396001444),(1528,1139547610023633044),(1529,1139528917520589001),(1535,1013427027636887700),(1538,572025879736934462),(1550,1135039063399170237),(1551,1108007568822427783),(1554,1139543211976663092),(1555,131954818097257),(1563,990910129816936500),(1564,1112490274037334068),(1571,1139534415212953804),(1573,9335137995815655211208),(1574,7859141735599247138868),(1582,136903627644980),(1585,1040453574142926980),(1586,139103321833629),(1590,126457259958377),(1595,123709689569481),(1600,563017029805056045),(1607,121504558719036),(1608,9335065929424986906676),(1609,950360687451996212),(1611,118211795820692),(1618,572009384579162156),(1620,6107619353),(1634,1842040971433844782),(1643,563017029335531597),(1645,16710533144),(1653,959370085729984564),(1656,1572961),(1657,122060220211335),(1662,123709689569425),(1665,1819479540909793286),(1679,29017651170518961356374044),(1682,572004986935435337),(1686,117108525670452),(1690,1112492474402897972),(1692,1108016365720846471),(1698,2474706539524364112119894490103829),(1699,4686036001855554265096),(1702,544997682218082321),(1707,68726725238869),(1713,69827377856572),(1716,4058752127208505663561),(1727,69826370871355),(1729,3837283095438514528281),(1732,508942496182009897),(1733,139102583955577),(1744,4612235519711716900941),(1774,68725584339004),(1777,123709890871453),(1792,88255421988844984502124548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x207c40b81bf0c99 0x1a2c00181db19e2 0x211a00bc0870002 0x141405a401996ae) (w 0x27c033821b1902 0x22cc34b8001000a 0x207c2ab8a8b0376 0x1a5c004881d0006)) (q (w 0x1994692401b8026 0x1e2c39286150b9e 0x28bc5da80050e5a 0x6ec000888106c2) (w 0xc00d86550a9a 0x208c004881d0026 0x19942e78076800b 0x21ec0da82450162))) (q (q (w 0x409c8d690f42 0x6ec40f881d0026 0x20a400482af1042 0x5c001804b000a) (w 0x207c40e85591046 0x1441480190012 0x1cb43ad40059046 0x144c55c83b3075a)) (q (w 0x11940ec8b670a02 0x156400280010376 0x50c3ee8109103e 0xc004881d0026) (w 0x102467e83428027 0x20a43f981bd0a46 0x2440e808700ba 0x6ec02584690f4e)))) (q (q (q (w 0x400180050026 0x6ea002c009105a 0x21c00080050bbe 0x2404980018006) (w 0x21c000800b1052 0x21c00080090c3a 0x1edc61c81808003 0x128c08786491202)) (q (w 0x207a001c0010e1a 0x44138c9100f2 0x146c58826800b 0x2600082dc800b) (w 0x3a002c005104a 0x307404e88f1149e 0x2e4c3a885bf084e 0xb4c32486890b3a))) (q (q (w 0x1ec1fa40138002 0x41cd80a50792 0x1600287c2802f 0x436584bf059d) (w 0x6e13e82128033 0x19e400c8bcf10c9 0x17bc5f584f90ce2 0x66000864901e2)) (q (w 0x208c61381f10101 0x209c00b80191032 0x58a00bc145000a 0xe6c0528d2d00ea) (w 0x42718c9717e6 0x1200cc8271032 0x3c440f40258316 0x208a013c827004a))))) (q (q (q (q (w 0x14012881f03e2 0x209c00b80190bbe 0x1a4200bc145004e 0x1d8200cc00105b6) (w 0x5c4124025822e 0x432480ca802f 0xc60008b8e804f 0x2fc434982c51175)) (q (w 0xc459e40338002 0x5c0028033103e 0x13cc60f4005904e 0x30e43d18409001e) (w 0x24040018c370e1a 0x2a40008649021e 0x2e2c1a740038002 0x53200bc0010ed2))) (q (q (w 0x3c01081f9009a 0xaa41a783a7044e 0xb340df87a314a6 0x43c48082d11926) (w 0x432480050d66 0xce52b85a48063 0xe6c3ed8c7711e5 0x8c2d340358002)) (q (w 0x192400286b31726 0x9f44d540238002 0x33cc2778d3503f2 0xb3201dc00117ce) (w 0x1cd201ec2ab0206 0x9201fc00105a6 0xb4c3d440258002 0x74c0fe87ed0056)))) (q (q (q (w 0x1abc5d2820f0456 0x109c675838b0c02 0x16745c980230b7e 0x18dc32480050d66) (w 0x401e402b8002 0xbe01789e4807b 0xcdc29981b10709 0x10600081251a5a)) (q (w 0x12668f89950e3d 0x26546c1404b81c2 0x258406189970822 0x2582026c5df0d2e) (w 0x2b22027c5e30a3a 0x10602080ad0552 0x1f0a029c0010249 0x19400a40038006))) (q (q (w 0x7641d983e905c6 0x309c41084650202 0xc1400b80231046 0xb4452e881f0552) (w 0x744808031189a 0x1435984af021e 0x1f0c00083db0c92 0xe001881d02ce)) (q (w 0x1b445e8a97191d 0x435987c301a6 0x411280d2802b 0x5c3188014802f) (w 0x440e84a3000a 0xecc0ea8820802b 0x15437183e7022a 0xe2c08781491646)))))) (q (q (q (q (q (w 0x7600086770cda 0x15340518cfd0b1d 0x7409084d11142 0x2ac433d8495012e) (w 0x14cc50e83a7117a 0x43c5f284091456 0x5c32680011026 0x1f0c0b380d30bbe)) (q (w 0xe00080150006 0x560008d2d17fd 0x208a00bc0810005 0xea00ec81d0ee2) (w 0x20840078a0d0a9a 0x1c1c1698013007a 0x1924359801d0c6e 0x207401284a30d2e))) (q (q (w 0x1b40028003002e 0x225c16740138002 0x358c0e8861f060a 0x1cc42785e10426) (w 0x34b419780051042 0x1c1a00ec0010c92 0x8e0008649007e 0x7ec2f48045001d)) (q (w 0xb4c14b803d0406 0x432480b3102e 0x4ac6818a68804b 0x301430287570486) (w 0xac41088c70766 0x208c221804f0166 0x963ee8005004a 0x205c16980530381)))) (q (q (q (w 0x1f7401288290166 0x401a88190046 0xb4c14b88148047 0x2a5c6758817001e) (w 0x20a46b1801d060a 0x1cc3a880430bc2 0x8c2e98c2718da 0x192400980351032)) (q (w 0x5c00180050d66 0x1dc440e40138002 0x4840ae813e803b 0x208c13881e1005e) (w 0x1f742ef806b003a 0x207405386311032 0xc00284af00da 0x400980170b02))) (q (q (w 0x1ac024804c803b 0x12bc0238ca90d2e 0x34b40ac80050b02 0x18dc00a88190a66) (w 0xecc43940238002 0x208408c866f0cea 0x8c41480af015a 0x34b42658189102e)) (q (w 0x8e00080151032 0x12a012c1890005 0x6dc0128a4d1952 0x5642c084af0d2e) (w 0x8c41181cd00d6 0x5c00a88190026 0x4002801d0006 0x940208816800b))))) (q (q (q (q (w 0x11a43d380051052 0x5440c80231046 0xc00980171a5a 0xc4438001003a) (w 0x177c2ed800c8007 0xe41280130006 0xa002c00101a5 0x360c4800119b6)) (q (w 0xc00682d7102d 0x20c3df40038002 0x2ec109400d801e 0x7fc44981cf0662) (w 0x4e00080210406 0x1ed40ff81d10661 0x4c007800d0106 0x34a009c0010f46))) (q (q (w 0xcc200ac0010322 0x3452b8021050e 0x19243d1877917d6 0x8c401940178002) (w 0x43248203044e 0x23bc522800e803b 0x52010c001066e 0x7400d40158316)) (q (w 0xb2403d82a90406 0xb4c324833700fa 0x295c4c0401b8002 0x8403d802c803b) (w 0xb4c1688a570406 0x19240018337052e 0x400e40218002 0x1ae42cd86bc803b)))) (q (q (q (w 0x76182801c8047 0x5e0008901002d 0xb3a012c0010591 0x4168402b8002) (w 0xbe00080fa805b 0xaa2018c0010555 0x45e740338002 0xee0008932806b)) (q (w 0xcc201ec0011359 0x452b403f8002 0x10e0008a5c8083 0x23e2023c001064d) (w 0x447a40498002 0x13e0008c248097 0x2a62029c0011c01 0x462e40558002))) (q (q (w 0x16600080e080af 0x41a02dc00116d5 0x419b405d8002 0x146000805080c3) (w 0x2402031c0010c91 0x416940658002 0x46000801080cf 0x1da2034c0010f45)) (q (w 0x422a406f8002 0x1ce00087b080e3 0x54a01bc001006d 0x406c40758002) (w 0x1a446e800c8003 0x56a006c06300ca 0x26746628d631bba 0x1b4c01f8a7a80ef))))))) (q (q (q (q (q (q (w 0x1c462586030c3e 0xca201fc0030bde 0x22045498309062e 0x8ec4a4407189ce) (w 0x180c2e18d3900e2 0x35c27e40719526 0xcc0008169001e 0xc3c1e98213007a)) (q (w 0x1a2402d859d14ca 0x34e44c489488003 0x19400940338b86 0x2d2c631401380c6) (w 0x1c7402e89b7169e 0xc0328036807b 0x146c00e86bc806f 0x146c0618146803b))) (q (q (w 0x31c23b805080b7 0x9e03180270636 0x2340cc825703f5 0x62028c067052e) (w 0x2a5c52140198d06 0x5c03788270fba 0x1f0c41180031036 0xbc49583ce802f)) (q (w 0x208c3e187950262 0x42017c015103e 0x265459281470936 0x184403b851719ae) (w 0x1a5c54988811182 0x13c413835d1556 0x20642ef86cf02b2 0x2094001881b005e)))) (q (q (q (w 0x5440f882304aa 0x209a008c64d002e 0x16741af8071007e 0xbc008882103c2) (w 0x460c48823002e 0x5e1fe85170099 0x7c244848f0121 0x26042ce804300a2)) (q (w 0x1f7434b80450a36 0x84413820303f6 0x18c0138067052e 0x440028139102e) (w 0x206c00a881f1046 0x13c443401f8006 0x207c4118005104e 0x215431a4021802a))) (q (q (w 0x205c0648489101a 0x207c41186cf0022 0x7240294027802a 0x8a017c7150dea) (w 0x8e3c384010a0e 0xbe07580df005d 0x70c0668de30001 0x3ac01780531042)) (q (w 0x1c54359813b01b6 0x1ac6a380170046 0x1a5c01388190bbe 0x1400f86cf0042) (w 0x208c12a88250022 0xc40d8015103e 0x1f74391805a8003 0x1ac2ef8d470002))))) (q (q (q (q (w 0x8434b80271032 0x440028139003e 0xc40d8255104a 0x1f0c08c89988003) (w 0x207430e88250012 0x54001881b0002 0x20a400581968003 0x46a000c0030002)) (q (w 0x26001801b00aa 0x1b140998073001d 0x196c2db83ab09ba 0x18145bd86d30a9a) (w 0x22c1828040801f 0x179456a40119bba 0x12cc01c40179372 0x1ae46c18b190632))) (q (q (w 0x182c31d863d1aae 0x3200fc5dd0d2e 0x1774234400d800e 0x431b800c8043) (w 0x207c00c88250016 0xda006c003002a 0x4e00086370026 0x4c4108aab001d)) (q (w 0x2c036800d184e 0x640328069104a 0xc000863700c6 0x363e180050996) (w 0x362413780e5008d 0x176c1af8183180a 0x3e3028d7f0c0a 0x208401e81d71bc5)))) (q (q (q (w 0x1e9c6c48305001e 0x20940c1818d0fba 0x4e414835f103e 0x1f0c009803b0d1d) (w 0x340008015000a 0x1a1c3468824800b 0x18dc00180050052 0x1a5c00e40058002)) (q (w 0x1040188008801b 0x209c01a802d004a 0x19c00d87dd001a 0x1c1c03180031036) (w 0x2094265806d0272 0x162004c0050032 0x200c1b0856d002e 0x1a5c6028a550022))) (q (q (w 0x206c0ac8953104e 0x205c00a881f0006 0x3292006c0010c0a 0x29546d083350642) (w 0x463028697180a 0x129c2fb83b70b6d 0x9433a804b0a02 0x1c8c0088827006a)) (q (w 0x2084302800d0fba 0x62440b806700ea 0x18c09c8015103e 0x206c0008637184e) (w 0x1b400488190006 0x142658019104a 0x360c480048013 0x46265806d0129)))))) (q (q (q (q (w 0x203462380c717b9 0x3440b8827006a 0x20840b78015103e 0x18dc00886cf000e) (w 0x1e00a881f0002 0x1242be8695133d 0x205c44380350a72 0x84413800f0f4e)) (q (w 0x5440f800902de 0x181400280071032 0x15c383400d8002 0x14006800f904a) (w 0x34036800e801b 0xca006c0050996 0x14e4632857d04b6 0x62440b859d006a))) (q (q (w 0x207c0f08d4d0f4e 0x20944438001002a 0x206400688210d02 0x3e0028009000e) (w 0xac2a782a11a89 0x28dc0d386390116 0x784301801f03d6 0x221c030800b0b3a)) (q (w 0x351c34b8189102e 0x4ec06f80db110a 0x1774035800f104e 0x1b400080071032) (w 0x208434088250996 0xc40d8009001a 0x3c413805f000a 0x1a0441284cb00da)))) (q (w 0x2b2a002c00d1042 0x20740d980010336 0x209434088211036 0x5400180050c3a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h44 h58 h59 h64 h91 h108 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2803 u117 117)⟩,⟨Z180,Z1215,Z2050,(R u121 Z3027 121)⟩,⟨Z492,(R u85 Z1493 85),Z2329,Z3412⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z1654 u128 128),Z2435,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4058 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2840⟩,⟨Z291,Z1235,(R Z2086 u33 33),(R u57 Z3124 57)⟩,⟨Z512,Z1520,Z2353,Z3517⟩,⟨(R u16 Z795 16),(R u114 Z1755 114),(R u114 Z2586 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z404 u80 80),(R (R Z1313 u58 58) u154 154),(R (R Z2164 u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z594,Z1543,Z2375,Z3613⟩,⟨(R Z930 u81 81),Z1796,(R Z2641 u116 116),Z3923⟩⟩,⟨⟨⟨Z156,Z4134,Z156,Z156⟩,Z1187,Z2023,(R u57 Z2926 57)⟩,⟨Z466,Z1438,(R Z2220 u108 108),(R Z3261 u128 128)⟩,⟨Z714,(R u15 Z1569 15),Z2394,Z3670⟩,⟨Z995,Z1822,Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813⟩,⟨Z184,Z1219,Z2054,(R u121 Z3039 121)⟩,⟨Z498,Z1504,Z2336,Z3475⟩,⟨(R u16 (R u15 Z783 15) 16),(R (R Z1658 u80 80) u128 128),(R u16 Z2450 16),Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4064 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),(R u101 Z1938 101),Z2850⟩,⟨Z332,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R u15 Z519 15),Z1527,Z2361,Z3524⟩,⟨Z894,(R Z1760 u97 97),(R (R u114 Z2592 114) u122 122),Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1154 u151 151),(R u101 Z1987 101),Z2888⟩,⟨(R u1 Z420 1),(R Z1336 u122 122),(R (R Z2169 u108 108) u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R Z613 u80 80) u108 108),Z1547,Z2380,Z3639⟩,⟨Z946,Z1800,(R Z2645 u116 116),Z3929⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,Z1193,Z2030,(R u121 Z2935 121)⟩,⟨Z473,(R Z1442 u91 91),(R u37 Z2281 37),Z3318⟩,⟨(R Z720 u80 80),(R (R Z1600 u79 79) u91 91),(R u15 Z2400 15),Z3703⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R (R Z2774 u50 50) u53 53),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u37 Z1908 37),Z2823⟩,⟨Z189,Z1223,Z2060,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨Z502,Z1511,Z2342,Z3493⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R Z1735 u33 33) u50 50),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3825⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,(R u85 Z1109 85),Z1958,(R Z2855 u117 117)⟩,⟨(R u16 Z364 16),Z1288,Z2124,(R Z3155 u117 117)⟩,⟨Z542,Z1533,Z2367,Z3547⟩,⟨Z920,Z1772,Z2606,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R (R Z2907 u116 116) u128 128)⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z617 u80 80) u108 108),Z1551,Z2385,Z3645⟩,⟨Z969,Z1810,Z2654,Z3936⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1199,Z2042,(R u121 Z2939 121)⟩,⟨Z478,(R u21 Z1461 21),(R Z2299 u173 173),Z3323⟩,⟨(R u16 (R u15 Z727 15) 16),Z1606,Z2411,Z3746⟩,⟨Z1021,(R Z1866 u108 108),(R u114 Z2791 114),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4053 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R Z2832 u53 53)⟩,⟨Z284,Z1227,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨Z506,Z1516,Z2347,Z3500⟩,⟨(R u16 Z791 16),Z1751,Z2488,Z3870⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u37 Z1969 37),Z2862⟩,⟨(R Z376 u136 136),Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1539,Z2371,Z3601⟩,⟨(R u114 Z925 114),Z1782,(R (R Z2616 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z150,Z4129,Z150,Z150⟩,(R u85 Z1169 85),Z2016,(R (R Z2911 u116 116) u128 128)⟩,⟨Z455,Z1434,Z2214,Z3257⟩,⟨Z671,Z1557,(R u15 Z2389 15),Z3663⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1817 u97 97),Z2664,Z3943⟩⟩,⟨⟨⟨Z176,Z4167,Z176,Z176⟩,Z1203,Z2046,(R u121 Z2943 121)⟩,⟨Z486,(R u85 Z1482 85),(R u101 Z2313 101),Z3351⟩,⟨(R u16 (R u15 Z731 15) 16),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2420,Z3765⟩,⟨Z1036,(R (R Z1870 u108 108) u116 116),Z2795,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4033,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u116 116),(R u101 Z1889 101),Z2806⟩,⟨Z181,Z1216,Z2051,(R u121 Z3028 121)⟩,⟨Z495,Z1496,Z2330,Z3417⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z1655 u80 80) u128 128),Z2437,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4061 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u150 150),(R u101 Z1935 101),Z2841⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),(R u121 Z2093 121),(R Z3129 u53 53)⟩,⟨(R u15 Z513 15),Z1521,Z2356,Z3519⟩,⟨(R u16 Z796 16),Z1756,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R Z1983 u167 167),(R Z2882 u184 184)⟩,⟨(R Z405 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2166 u108 108) u122 122),Z3204⟩,⟨Z599,Z1544,Z2377,Z3632⟩,⟨Z936,Z1797,(R Z2642 u116 116),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨Z157,Z4137,Z157,Z157⟩,Z1188,Z2025,(R u57 Z2927 57)⟩,⟨Z469,Z1439,(R Z2221 u108 108),(R Z3262 u128 128)⟩,⟨Z715,(R u15 Z1573 15),(R u15 Z2395 15),Z3689⟩,⟨Z1001,Z1831,Z2767,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1905,Z2814⟩,⟨Z185,Z1220,Z2055,Z3052⟩,⟨Z499,Z1506,Z2339,Z3488⟩,⟨(R u16 (R u15 Z784 15) 16),Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2851⟩,⟨Z333,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z521,Z1529,Z2362,Z3525⟩,⟨Z897,Z1765,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3906⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2889⟩,⟨(R u65 Z434 65),(R Z1337 u122 122),Z2170,(R Z3209 u122 122)⟩,⟨(R (R Z614 u80 80) u108 108),Z1548,Z2381,Z3641⟩,⟨(R (R Z957 u17 17) u27 27),Z1801,Z2646,Z3930⟩⟩,⟨⟨⟨Z161,Z4150,Z161,Z161⟩,Z1194,Z2031,(R u121 Z2936 121)⟩,⟨Z474,(R Z1444 u91 91),(R u37 Z2284 37),Z3319⟩,⟨(R Z721 u80 80),(R (R Z1602 u79 79) u91 91),(R u15 Z2401 15),Z3742⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R (R Z2776 u50 50) u53 53),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1910 37),Z2824⟩,⟨Z190,Z1224,Z2061,(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z503,Z1512,Z2343,Z3495⟩,⟨(R u16 Z788 16),(R (R Z1737 u33 33) u50 50),(R (R Z2485 u80 80) u128 128),Z3854⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R Z2856 u117 117)⟩,⟨(R u16 Z370 16),Z1293,Z2135,Z3158⟩,⟨Z547,Z1536,Z2368,Z3557⟩,⟨(R u114 Z922 114),Z1773,Z2610,Z3911⟩⟩,⟨⟨⟨Z139,Z4123,Z139,Z139⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R Z2908 u116 116)⟩,⟨(R u65 Z447 65),Z1431,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z651,Z1552,(R u15 Z2386 15),Z3649⟩,⟨Z972,Z1811,Z2655,Z3937⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,Z1200,Z2043,(R u121 Z2940 121)⟩,⟨Z479,(R Z1470 u157 157),(R u101 Z2304 101),Z3325⟩,⟨(R u16 (R u15 Z728 15) 16),Z1608,Z2413,Z3747⟩,⟨Z1026,(R Z1867 u116 116),(R u114 Z2792 114),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4054 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u37 Z1914 37),Z2837⟩,⟨Z285,Z1228,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨Z507,Z1517,Z2348,Z3501⟩,⟨(R u16 Z792 16),(R u114 Z1752 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3871⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u37 Z1970 37),Z2863⟩,⟨(R Z400 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z567,Z1540,Z2372,Z3602⟩,⟨Z926,Z1785,(R (R Z2618 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨Z151,Z4130,Z151,Z151⟩,(R u85 Z1170 85),Z2017,(R u57 Z2923 57)⟩,⟨Z459,Z1435,(R Z2217 u108 108),(R Z3258 u128 128)⟩,⟨(R u16 Z683 16),(R u15 Z1561 15),Z2390,Z3665⟩,⟨Z989,Z1818,Z2665,Z3944⟩⟩,⟨⟨Z177,Z1206,Z2047,(R u121 Z2944 121)⟩,⟨Z488,(R u85 Z1487 85),(R u101 Z2316 101),Z3352⟩,⟨(R u16 (R u15 Z734 15) 16),Z1633,Z2425,Z3769⟩,⟨(R Z1037 u116 116),(R u37 Z1873 37),(R u114 Z2796 114),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4034 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2811⟩,⟨Z182,Z1217,Z2052,(R u121 Z3036 121)⟩,⟨Z496,Z1500,Z2332,Z3420⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z1656 u80 80) u128 128),(R u16 Z2439 16),Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4062 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z2842⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨Z516,Z1524,Z2358,Z3521⟩,⟨(R u16 Z803 16),(R u114 Z1757 114),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z408 1),Z1326,(R (R Z2167 u108 108) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z605,Z1545,Z2378,Z3635⟩,⟨Z942,Z1798,(R Z2643 u116 116),Z3925⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,Z1189,Z2028,(R u57 Z2928 57)⟩,⟨Z471,Z1440,Z2222,Z3263⟩,⟨(R Z718 u80 80),Z1583,(R u15 Z2398 15),Z3690⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2768,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2815⟩,⟨Z186,Z1221,Z2056,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z500,Z1507,Z2340,Z3489⟩,⟨(R u16 (R u15 Z785 15) 16),Z1723,(R (R Z2482 u108 108) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u101 Z1940 101),Z2852⟩,⟨Z336,(R u121 Z1280 121),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R u15 Z525 15),Z1530,Z2365,Z3545⟩,⟨(R (R Z906 u17 17) u50 50),Z1770,Z2594,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2895⟩,⟨(R u65 Z440 65),(R Z1338 u122 122),Z2188,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z615 u108 108),Z1549,Z2382,Z3642⟩,⟨(R (R Z962 u17 17) u27 27),Z1808,Z2652,Z3931⟩⟩,⟨⟨⟨Z162,Z4152,Z162,Z162⟩,Z1195,Z2033,(R u121 Z2937 121)⟩,⟨Z475,(R u21 Z1449 21),(R u37 Z2285 37),Z3321⟩,⟨(R Z723 u80 80),(R (R Z1604 u79 79) u91 91),(R u15 Z2402 15),Z3743⟩,⟨Z1018,Z1845,(R (R Z2778 u50 50) u53 53),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u37 Z1911 37),(R Z2829 u53 53)⟩,⟨Z191,Z1225,Z2064,Z3105⟩,⟨Z504,Z1513,Z2345,Z3496⟩,⟨(R u16 Z789 16),Z1749,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R Z2858 u117 117)⟩,⟨(R u16 Z371 16),Z1294,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3168⟩,⟨(R (R Z559 u79 79) u91 91),Z1537,Z2369,Z3560⟩,⟨Z923,Z1774,Z2613,Z3914⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R Z2909 u128 128)⟩,⟨(R u65 Z449 65),Z1432,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u79 79),Z1553,Z2387,Z3651⟩,⟨Z981,(R Z1813 u97 97),Z2656,Z3938⟩⟩,⟨⟨⟨Z174,Z4165,Z174,Z174⟩,Z1201,Z2044,(R u121 Z2941 121)⟩,⟨Z480,(R u85 Z1475 85),(R u101 Z2310 101),Z3327⟩,⟨(R u16 (R u15 Z729 15) 16),(R u16 Z1609 16),Z2414,Z3749⟩,⟨Z1027,(R (R Z1868 u108 108) u116 116),Z2793,(R (R Z4018 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4055 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u101 Z1932 101),Z2838⟩,⟨Z287,Z1230,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z509,Z1518,Z2349,Z3505⟩,⟨(R u16 Z793 16),Z1753,(R u121 (R u114 Z2516 114) 121),Z3872⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u37 Z1971 37),Z2869⟩,⟨(R Z401 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u16 Z576 16),Z1541,Z2373,Z3603⟩,⟨(R u114 Z927 114),(R Z1788 u33 33),(R (R Z2619 u59 59) u179 179),Z3918⟩⟩,⟨⟨⟨Z154,Z4131,Z154,Z154⟩,(R u85 Z1171 85),Z2019,(R u57 Z2924 57)⟩,⟨Z462,Z1436,(R Z2218 u108 108),(R Z3259 u128 128)⟩,⟨(R u16 Z684 16),Z1562,(R u15 Z2391 15),Z3666⟩,⟨Z990,Z1819,Z2666,(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨Z178,Z1213,Z2048,(R (R u121 Z2945 121) u122 122)⟩,⟨Z489,(R u85 Z1488 85),(R u101 Z2322 101),Z3359⟩,⟨(R u15 Z736 15),Z1643,(R Z2430 u79 79),Z3773⟩,⟨(R Z1038 u116 116),(R u37 Z1875 37),(R u114 Z2797 114),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4035,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1046 21),(R u101 Z1895 101),Z2812⟩,⟨Z183,Z1218,Z2053,(R u121 Z3037 121)⟩,⟨Z497,Z1501,Z2335,Z3471⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z1657 u80 80) u128 128),(R u16 Z2444 16),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4063 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2849⟩,⟨(R u15 Z308 15),(R (R Z1256 u17 17) u27 27),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u15 Z517 15),Z1525,Z2359,Z3522⟩,⟨Z883,(R u114 Z1758 114),(R (R (R u114 Z2591 114) u116 116) u122 122),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z414 1),Z1331,(R Z2168 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z612 u80 80),Z1546,Z2379,Z3637⟩,⟨Z943,Z1799,(R Z2644 u116 116),Z3928⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,Z1191,Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z472,(R Z1441 u91 91),(R u37 Z2278 37),Z3317⟩,⟨(R Z719 u80 80),Z1588,Z2399,Z3694⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2769,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2816⟩,⟨Z187,Z1222,Z2057,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z501,Z1510,Z2341,Z3491⟩,⟨(R u16 (R u15 Z786 15) 16),Z1727,(R (R Z2483 u80 80) u108 108),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R Z2853 u117 117)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1282 u81 81) u91 91),Z2117,(R u121 Z3150 121)⟩,⟨(R u15 Z530 15),Z1532,Z2366,Z3546⟩,⟨(R (R Z908 u17 17) u50 50),Z1771,Z2600,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R (R Z2906 u116 116) u128 128)⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R (R Z616 u80 80) u108 108),Z1550,Z2383,Z3644⟩,⟨Z968,Z1809,Z2653,Z3933⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,Z1197,Z2035,(R u121 Z2938 121)⟩,⟨Z477,(R u21 Z1456 21),(R u37 Z2287 37),Z3322⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R Z1605 u79 79) u91 91),Z2409,Z3745⟩,⟨Z1020,(R (R Z1865 u108 108) u116 116),(R u114 Z2790 114),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4050 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R Z2830 u53 53)⟩,⟨(R Z272 u5 5),Z1226,(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨Z505,Z1515,Z2346,Z3498⟩,⟨(R u16 Z790 16),(R u114 Z1750 114),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),Z2859⟩,⟨(R u16 Z373 16),Z1296,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178⟩,⟨(R (R Z564 u79 79) u91 91),Z1538,Z2370,Z3598⟩,⟨(R u114 Z924 114),Z1775,(R (R Z2615 u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨Z149,Z4126,Z149,Z149⟩,(R u85 Z1168 85),Z2011,(R (R Z2910 u116 116) u128 128)⟩,⟨(R u65 Z450 65),Z1433,Z2213,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2388,Z3661⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1814 u97 97),Z2657,Z3939⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,Z1202,Z2045,(R u121 Z2942 121)⟩,⟨Z481,(R u85 Z1481 85),(R u101 Z2311 101),Z3328⟩,⟨(R u16 (R u15 Z730 15) 16),(R u16 Z1620 16),Z2416,Z3756⟩,⟨Z1029,(R (R Z1869 u108 108) u116 116),Z2794,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4056 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1933 101),Z2839⟩,⟨Z288,Z1231,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨Z510,Z1519,Z2351,Z3506⟩,⟨(R u16 Z794 16),(R u114 Z1754 114),(R u114 Z2574 114),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z403 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2161,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1542,Z2374,Z3604⟩,⟨(R u114 Z929 114),(R Z1791 u33 33),Z2639,Z3922⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,Z1182,Z2022,(R u57 Z2925 57)⟩,⟨Z463,Z1437,(R Z2219 u108 108),(R Z3260 u128 128)⟩,⟨(R u16 Z687 16),(R u15 Z1563 15),(R u15 Z2392 15),Z3668⟩,⟨Z992,Z1821,Z2667,Z3946⟩⟩,⟨⟨Z179,Z1214,Z2049,(R u121 Z3026 121)⟩,⟨Z491,(R u85 Z1490 85),Z2325,Z3375⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z1653 u80 80),(R Z2432 u79 79),Z3774⟩,⟨(R Z1039 u116 116),(R u37 Z1879 37),(R u114 Z2798 114),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

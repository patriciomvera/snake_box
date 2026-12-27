import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819341499) (lf 194620404039779) (lf 3211615)) (node (lf 29138736029701) (lf 6778691653) (lf 132507192058031) (lf 105565196386356)) (node (lf 1297071879269580816) (lf 8781650092566125265038) (lf 69827176546398) (lf 1297071879269580816)) (node (lf 3154436111) (lf 6376104027) (lf 3326241) (lf 3154436111))) (node (node (lf 11074183301) (lf 139101174472891) (lf 57731273252903) (lf 3244399)) (node (lf 14295670933) (lf 56630687948871) (lf 1153054011731837104) (lf 136351656640566)) (node (lf 55528894275589) (lf 132506252353743) (lf 141304224751809) (lf 55528894275589)) (node (lf 11215908654132681342992) (lf 68725718556749) (lf 3309867) (lf 11215908654132681342992))) (node (node (lf 13745036271621) (lf 69823350956091) (lf 66528037642341) (lf 125353990062096)) (node (lf 118207768879239) (lf 647245) (lf 2089191) (lf 131955623329876)) (node (lf 15503646887) (lf 50583239802900) (lf 3252619) (lf 15503646887)) (node (lf 3691405331) (lf 16980353237) (lf 3277119) (lf 3691405331))) (node (node (lf 6493974569610265067656) (lf 35738356162593) (lf 139104396091621) (lf 136349643374616)) (node (lf 972865490711117960) (lf 15906480325) (lf 68727732019293) (lf 131956697071716)) (node (lf 4094042157) (lf 47834259308566) (lf 3162391) (lf 4094042157)) (node (lf 34638307680295) (lf 1843297) (lf 3244363) (lf 34638307680295)))) (node (node (node (lf 1106053) (lf 35738222026805) (lf 55531981545509) (lf 3318163)) (node (lf 10182836929063844724740) (lf 46734412128261) (lf 1974385) (lf 126455917625396)) (node (lf 10805780625) (lf 62128917192783) (lf 1153061708313116862) (lf 10805780625)) (node (lf 4058562945784431820814) (lf 6376087635) (lf 3309861) (lf 4058562945784431820814))) (node (node (lf 1543577607) (lf 106115557138605) (lf 61029808136231) (lf 3342703)) (node (lf 47830433718291) (lf 126458200121478) (lf 1153054011597390000) (lf 117660629778496)) (node (lf 15369412773) (lf 132506252353681) (lf 141303956250849) (lf 15369412773)) (node (lf 16174686383) (lf 12839492372788973043788) (lf 3244337) (lf 16174686383))) (node (node (lf 9739988966106397196292) (lf 69823216705591) (lf 1941613) (lf 138548129792016)) (node (lf 13745439023113) (lf 1695949) (lf 1892535) (lf 123159664394326)) (node (lf 96768164659336) (lf 120960776315076) (lf 3326211) (lf 96768164659336)) (node (lf 29140480991253) (lf 69825498701915) (lf 3178821) (lf 29140480991253))) (node (node (lf 1543675923) (lf 35738289045536) (lf 1135037413527748780) (lf 1490998)) (node (lf 10805797013) (lf 6376005711) (lf 68727664771132) (lf 131956831289446)) (node (lf 7315234853) (lf 119311441764505) (lf 3293463) (lf 7315234853)) (node (lf 34088551858198) (lf 53332555735073) (lf 3178833) (lf 34088551858198)))) (node (node (node (lf 4630585349) (lf 68723839311925) (lf 468429893160960036) (lf 3309923)) (node (lf 99516071190675) (lf 116561924366468) (lf 62129722695729) (lf 139650057355316)) (node (lf 15100813457) (lf 5436448785) (lf 141304359002305) (lf 15100813457)) (node (lf 12819226767) (lf 122060556427418) (lf 3227943) (lf 12819226767))) (node (node (lf 4764917767) (lf 139101174472877) (lf 495453140528185382) (lf 3309947)) (node (lf 47832446984211) (lf 7047094343) (lf 811091) (lf 131954281152576)) (node (lf 56628540203047) (lf 6107619411) (lf 9482770506747171700960) (lf 56628540203047)) (node (lf 132504104607917) (lf 15101305051) (lf 3227955) (lf 132504104607917))) (node (node (lf 10268844169) (lf 106115691405495) (lf 68727060930637) (lf 100065759117336)) (node (lf 13745371906056) (lf 7315529805) (lf 17181909208) (lf 138552827412566)) (node (lf 385069) (lf 990910679573102740) (lf 3293449) (lf 385069)) (node (lf 29140413874196) (lf 69825364451415) (lf 3162439) (lf 29140413874196))) (node (node (lf 3422740499) (lf 1153027620231151776) (lf 62129856897071) (lf 1835104)) (node (lf 12684796045) (lf 5302181903) (lf 140754468700348) (lf 138554572243056)) (node (lf 15906218149) (lf 136903762026649) (lf 3244315) (lf 15906218149)) (node (lf 4228358203) (lf 53332488618016) (lf 3277139) (lf 4228358203)))) (node (node (node (lf 4630814725) (lf 11658900736126696767532) (lf 15369535652) (lf 3260781)) (node (lf 14295441557) (lf 6912860231) (lf 508967238012370992) (lf 123157516910646)) (node (lf 123708011454609) (lf 6510223377) (lf 141304358904001) (lf 123708011454609)) (node (lf 62125695688721) (lf 68725718605909) (lf 3162411) (lf 62125695688721))) (node (node (lf 11208351879) (lf 16980091061) (lf 7047274597) (lf 98965710602256)) (node (lf 10256777044238822162438) (lf 43985163288584) (lf 2089209) (lf 117661971955796)) (node (lf 1324114368627269638) (lf 1744981) (lf 3162371) (lf 1324114368627269638)) (node (lf 3691421747) (lf 15101305045) (lf 3309885) (lf 3691421747))) (node (node (lf 26940249612297) (lf 140200686117039) (lf 68726792429613) (lf 123155503644696)) (node (lf 720660063086346376) (lf 6241755149) (lf 8523833435) (lf 131956428636256)) (node (lf 1433773) (lf 47834326425623) (lf 3227925) (lf 1433773)) (node (lf 12148048020) (lf 123710025195735) (lf 3293511) (lf 12148048020))) (node (node (lf 1220629) (lf 1613893) (lf 69826438291503) (lf 2031736)) (node (lf 35736342700049) (lf 4058707078566841466894) (lf 69827243663455) (lf 35736342700049)) (node (lf 3288719399) (lf 1117012018962530456) (lf 3211553) (lf 3288719399)) (node (lf 4228341811) (lf 9445746397716005126304) (lf 3244381) (lf 4228341811))))) (node (node (node (node (lf 155653) (lf 12685107355) (lf 1876069) (lf 3244383)) (node (lf 46730922074117) (lf 5704818693) (lf 140203907735759) (lf 116560312827956)) (node (lf 1297089471455625232) (lf 1712209) (lf 69827176546366) (lf 1297089471455625232)) (node (lf 7449468967) (lf 6241869907) (lf 3178789) (lf 7449468967))) (node (node (lf 13221666949) (lf 12685107381) (lf 61029808365639) (lf 3260783)) (node (lf 117110136283269) (lf 56630687883271) (lf 1085498367919390896) (lf 138550679928886)) (node (lf 1315079681447600132) (lf 123709085573265) (lf 141304224686305) (lf 1315079681447600132)) (node (lf 11216124826914795126800) (lf 12839366271999406669900) (lf 3326251) (lf 11216124826914795126800))) (node (node (lf 1140924421) (lf 35738356211759) (lf 7584161893) (lf 126453501706256)) (node (lf 118209782161559) (lf 745549) (lf 2089175) (lf 136353669906516)) (node (lf 11879620745) (lf 46734747664404) (lf 3260675) (lf 11879620745)) (node (lf 11289668611578937106450) (lf 16980353229) (lf 3309887) (lf 11289668611578937106450))) (node (node (lf 7674638256168252850312) (lf 35738221944865) (lf 139104396091597) (lf 138548666662936)) (node (lf 155035032051730) (lf 15906611405) (lf 68726792364093) (lf 136354743648356)) (node (lf 3288702989) (lf 51682885550102) (lf 3211543) (lf 3288702989)) (node (lf 34638307680279) (lf 53332690051153) (lf 3260747) (lf 34638307680279)))) (node (node (node (lf 9798992004) (lf 68723839311931) (lf 59930162274341) (lf 3342687)) (node (lf 10182981044251920580612) (lf 55531042021381) (lf 62129856946257) (lf 131953475846196)) (node (lf 12953329817) (lf 53331750412305) (lf 141304359002361) (lf 12953329817)) (node (lf 11879702695) (lf 8255168603) (lf 3326245) (lf 11879702695))) (node (node (lf 2617319431) (lf 12953559221) (lf 495453140528414790) (lf 3252619)) (node (lf 30238247673863) (lf 5436399685) (lf 1007715) (lf 123158187999296)) (node (lf 15369281669) (lf 5839167571) (lf 141303956250817) (lf 15369281669)) (node (lf 132504104607919) (lf 12839492374438441812044) (lf 3309873) (lf 132504104607919))) (node (node (lf 10268778631) (lf 69823216672815) (lf 68727060930661) (lf 139647641436176)) (node (lf 18143619768329) (lf 14631420108) (lf 1761463) (lf 125358687682646)) (node (lf 11141415048) (lf 120960776315028) (lf 3350935) (lf 11141415048)) (node (lf 33538661720085) (lf 53332690001999) (lf 3227973) (lf 33538661720085))) (node (node (lf 1812111379) (lf 35738154827808) (lf 1957999) (lf 1572928)) (node (lf 12684894363) (lf 7449747535) (lf 68726725247036) (lf 136354877866086)) (node (lf 7315365933) (lf 123709622509721) (lf 3326231) (lf 7315365933)) (node (lf 30239925518358) (lf 53332622934096) (lf 3293521) (lf 30239925518358)))) (node (node (node (lf 4630618117) (lf 68723839311917) (lf 486445941139210276) (lf 3342691)) (node (lf 12147925139) (lf 125358017388676) (lf 62129722499121) (lf 105565330604086)) (node (lf 15101075617) (lf 62128917192781) (lf 141304358969585) (lf 15101075617)) (node (lf 1450033) (lf 1810525) (lf 3260711) (lf 1450033))) (node (node (lf 4765048839) (lf 16980123837) (lf 130857387475110) (lf 3342715)) (node (lf 47832446984199) (lf 5436399625) (lf 811059) (lf 136352327729216)) (node (lf 56628003266567) (lf 5839151123) (lf 9482770506747171700928) (lf 56628003266567)) (node (lf 12953460881) (lf 139103053766869) (lf 3309875) (lf 12953460881))) (node (node (lf 9731940485) (lf 140200686117051) (lf 68727060930605) (lf 105563317338136)) (node (lf 17593863946248) (lf 6241755205) (lf 8523849851) (lf 139652339056726)) (node (lf 483373) (lf 1761367) (lf 3244303) (lf 483373)) (node (lf 32988905898004) (lf 69825364418639) (lf 3211591) (lf 32988905898004))) (node (node (lf 5570224147) (lf 9445602264933595480224) (lf 69826572574799) (lf 1867876)) (node (lf 990895282853200020) (lf 7449862223) (lf 139104060407996) (lf 139654083887216)) (node (lf 15906349229) (lf 136904298930329) (lf 3293467) (lf 15906349229)) (node (lf 4094124083) (lf 9445746397716005191888) (lf 3342675) (lf 4094124083)))) (node (node (node (lf 10000343173) (lf 11658900734477227950124) (lf 129757741613220) (lf 3309933)) (node (lf 99516071190661) (lf 6912925767) (lf 508966138500743216) (lf 125356540198966)) (node (lf 1351717) (lf 7583965201) (lf 141304358772929) (lf 1351717)) (node (lf 35737416605713) (lf 53332555767885) (lf 3195179) (lf 35737416605713))) (node (node (lf 1122313) (lf 16980091053) (lf 66528037642343) (lf 100065222246416)) (node (lf 100615582834835) (lf 57179302821896) (lf 2040039) (lf 123159530176596)) (node (lf 1324114369164140550) (lf 51132995624981) (lf 3187075) (lf 1324114369164140550)) (node (lf 3959857203) (lf 139103322218701) (lf 3326269) (lf 3959857203))) (node (node (lf 44533509398537) (lf 1581121) (lf 13429734148748914294828) (lf 125354526933016)) (node (lf 7969714099905612644488) (lf 3984911095072614285324) (lf 8523833403) (lf 138553498501216)) (node (lf 1532079) (lf 52232641372183) (lf 3277077) (lf 1532079)) (node (lf 103366241058964) (lf 140202833862875) (lf 3342663) (lf 103366241058964))) (node (node (lf 29138736029715) (lf 5704884293) (lf 13503521126143398363182) (lf 2064508)) (node (lf 53328528744465) (lf 14027448519) (lf 69827243663423) (lf 53328528744465)) (node (lf 4228259887) (lf 1117015867454570648) (lf 3244321) (lf 4228259887)) (node (lf 4228341787) (lf 9445746397715736690848) (lf 3277149) (lf 4228341787))))) (node (node (node (node (lf 155655) (lf 12819325083) (lf 59930162520133) (lf 3277151)) (node (lf 46732801155093) (lf 6778560517) (lf 140203907735727) (lf 123157382692916)) (node (lf 1297089473536073752) (lf 6510223439) (lf 69827176415294) (lf 1297089473536073752)) (node (lf 4228243471) (lf 8255152219) (lf 3195173) (lf 4228243471))) (node (node (lf 13221798021) (lf 139100906021045) (lf 61029808365607) (lf 3285391)) (node (lf 1237015) (lf 12027736550504854511622) (lf 9445818464107209818288) (lf 139650191573046)) (node (lf 1315106069726666756) (lf 132506252353741) (lf 141304224686273) (lf 1315106069726666756)) (node (lf 12953460911) (lf 12839492374438441861204) (lf 3178801) (lf 12953460911))) (node (node (lf 1677795333) (lf 69823350956087) (lf 8121032805) (lf 131951059927056)) (node (lf 1253401) (lf 745551) (lf 2089143) (lf 138552693194836)) (node (lf 96768164659336) (lf 50583239688212) (lf 3293443) (lf 96768164659336)) (node (lf 1482805) (lf 1826911) (lf 3326271) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 35738289143856) (lf 139104396091565) (lf 139648178307096)) (node (lf 155037179535378) (lf 15906480269) (lf 68727664902236) (lf 138553766936676)) (node (lf 7315267629) (lf 999917878962077846) (lf 3227927) (lf 7315267629)) (node (lf 34638307581975) (lf 53332690051105) (lf 3293515) (lf 34638307581975)))) (node (node (node (lf 1409359877) (lf 68723570860085) (lf 486445941139456068) (lf 3162467)) (node (lf 10182981059645083369476) (lf 11953940565911115702276) (lf 62129856946225) (lf 136351522422836)) (node (lf 15100813465) (lf 6510223437) (lf 141304359002353) (lf 15100813465)) (node (lf 12819226791) (lf 6376087579) (lf 3162407) (lf 12819226791))) (node (node (lf 4764803079) (lf 139101174472885) (lf 495453140528414758) (lf 3187075)) (node (lf 47830433718279) (lf 7047012421) (lf 1007699) (lf 125357211287616)) (node (lf 1026919682631049348) (lf 6107603027) (lf 141303956119745) (lf 1026919682631049348)) (node (lf 12953460909) (lf 123709890978005) (lf 3326257) (lf 12953460909))) (node (node (lf 84122371432581) (lf 11732417495893935570990) (lf 62129722662989) (lf 1245208)) (node (lf 18143619751945) (lf 5436448837) (lf 2039929) (lf 126458199326806)) (node (lf 11812520072) (lf 118761551593620) (lf 3178761) (lf 11812520072)) (node (lf 32988906012708) (lf 69825498701911) (lf 3293509) (lf 32988906012708))) (node (node (lf 3422724115) (lf 869299194305052832) (lf 69826572574823) (lf 1736788)) (node (lf 12684894357) (lf 6375989319) (lf 140754468831452) (lf 138553901154406)) (node (lf 15906250925) (lf 136904298930389) (lf 3162395) (lf 15906250925)) (node (lf 34088551759894) (lf 53332622934048) (lf 3162451) (lf 34088551759894)))) (node (node (node (lf 2483200005) (lf 68723570810925) (lf 15839568068) (lf 3178861)) (node (lf 10268876933) (lf 1630279) (lf 508967238281003088) (lf 116560447045686)) (node (lf 106113677861009) (lf 53331750395921) (lf 141304358969569) (lf 106113677861009)) (node (lf 35737416622097) (lf 53332555817045) (lf 3309863) (lf 35737416622097))) (node (node (lf 10134560903) (lf 12685058221) (lf 62129454243941) (lf 83572547584016)) (node (lf 10256632912558071889926) (lf 5436383241) (lf 679987) (lf 138551351017536)) (node (lf 56628540137479) (lf 6107586579) (lf 9482770506746634698944) (lf 56628540137479)) (node (lf 16174817457) (lf 123709890928845) (lf 3178813) (lf 16174817457))) (node (node (lf 11611021453) (lf 106115691372719) (lf 62129722466349) (lf 116558433779736)) (node (lf 17593863929864) (lf 7315497029) (lf 8389615707) (lf 125359358771296)) (node (lf 483375) (lf 52232641470535) (lf 3178773) (lf 483375)) (node (lf 12617949348) (lf 12913153249393756520526) (lf 3227975) (lf 12617949348))) (node (node (lf 3025491222364862709779) (lf 1153027620231053472) (lf 69826572574767) (lf 1884262)) (node (lf 990895282853150860) (lf 6375989263) (lf 1153060608667254972) (lf 138555109113976)) (node (lf 15906218125) (lf 1117015867454570708) (lf 3326235) (lf 15906218125)) (node (lf 4094124059) (lf 8302034753247350751392) (lf 3178845) (lf 4094124059)))) (node (node (node (lf 11074084997) (lf 106115557187765) (lf 129757741613220) (lf 3342701)) (node (lf 117108257235077) (lf 5839052807) (lf 132507192107217) (lf 126456051843126)) (node (lf 29140078338053) (lf 62128917192721) (lf 141304224751857) (lf 29140078338053)) (node (lf 62126769446957) (lf 68725987057749) (lf 3244331) (lf 62126769446957))) (node (node (lf 1140924423) (lf 1564735) (lf 7584161895) (lf 105562780467216)) (node (lf 118207768879251) (lf 57179973926920) (lf 2040023) (lf 125358553464916)) (node (lf 12282355879) (lf 51132995510293) (lf 3195139) (lf 12282355879)) (node (lf 3557187603) (lf 16980386013) (lf 3211583) (lf 3557187603))) (node (node (lf 2951695233922430500872) (lf 35738356260913) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 972865490711134356) (lf 15906513101) (lf 13946306041455445753914) (lf 139653010145376)) (node (lf 12483674284) (lf 51682885648454) (lf 3293461) (lf 12483674284)) (node (lf 103366241058964) (lf 123710025162959) (lf 3162443) (lf 103366241058964))) (node (node (lf 46730922074131) (lf 6778626117) (lf 13503584177088541343790) (lf 2080894)) (node (lf 53330676293657) (lf 14966989007) (lf 69827243532351) (lf 53330676293657)) (node (lf 7449485359) (lf 1117015867454554264) (lf 3277089) (lf 7449485359)) (node (lf 8254906427) (lf 9445746396616225063072) (lf 3293533) (lf 8254906427))))) (node (node (node (node (lf 141838207991812) (lf 1548349) (lf 59930162520101) (lf 3293535)) (node (lf 46732801122309) (lf 55531042086981) (lf 132507191861423) (lf 125356405981236)) (node (lf 1297089473536073744) (lf 7583965263) (lf 69826371108926) (lf 1297089473536073744)) (node (lf 7449600047) (lf 6241869851) (lf 3227941) (lf 7449600047))) (node (node (lf 1105927) (lf 16980091067) (lf 56631493189671) (lf 3309935)) (node (lf 30238247673875) (lf 117661570228358) (lf 1153054011731607728) (lf 116561118134336)) (node (lf 12148056197) (lf 123709085556881) (lf 141304224555201) (lf 12148056197)) (node (lf 11879702673) (lf 12839492374438441861196) (lf 3211569) (lf 11879702673))) (node (node (lf 1677860873) (lf 69823350956079) (lf 8121098345) (lf 136349106503696)) (node (lf 18143619768341) (lf 181425459019852) (lf 1892567) (lf 139652204838996)) (node (lf 11812520100) (lf 121510599237781) (lf 3318163) (lf 11812520100)) (node (lf 33538661834773) (lf 53332690034775) (lf 3350935) (lf 33538661834773))) (node (node (lf 1204243) (lf 35738289143840) (lf 1080994217999302828) (lf 1474612)) (node (lf 155037179789339) (lf 5436465223) (lf 68727664902204) (lf 139653278580836)) (node (lf 4094009381) (lf 123709622509781) (lf 3277079) (lf 4094009381)) (node (lf 34088551858214) (lf 53332689952801) (lf 3342667) (lf 34088551858214)))) (node (node (node (lf 2483101701) (lf 35738221977645) (lf 486445941139456036) (lf 3228003)) (node (lf 10268876947) (lf 125908377247941) (lf 62129856716849) (lf 138550545711156)) (node (lf 12953329809) (lf 7583965261) (lf 141304359002337) (lf 12953329809)) (node (lf 11745419407) (lf 4501428942933745877018) (lf 3211559) (lf 11745419407))) (node (node (lf 2617434119) (lf 12953559213) (lf 468430992672604198) (lf 3219847)) (node (lf 47832447000599) (lf 4765294601) (lf 1007667) (lf 126456722931776)) (node (lf 1368103) (lf 5704933395) (lf 141303419248833) (lf 1368103)) (node (lf 16174686381) (lf 139103322218715) (lf 3195187) (lf 16174686381))) (node (node (lf 10268778629) (lf 11732696719620923932718) (lf 62129722662957) (lf 98966247473176)) (node (lf 17593863946260) (lf 6241787981) (lf 17249018073) (lf 131955757547606)) (node (lf 11812503688) (lf 120960574849172) (lf 3211529) (lf 11812503688)) (node (lf 32988906012692) (lf 69825498701903) (lf 3342661) (lf 32988906012692))) (node (node (lf 1812127763) (lf 1153027620231151792) (lf 62129856897103) (lf 1753174)) (node (lf 14832607393) (lf 7449731143) (lf 140754468831420) (lf 139653412798566)) (node (lf 12684992677) (lf 123709622493337) (lf 3195163) (lf 12684992677)) (node (lf 104465886920854) (lf 53332622835744) (lf 3227987) (lf 104465886920854)))) (node (node (node (lf 4630683653) (lf 11658630518499585720364) (lf 15839568036) (lf 3244397)) (node (lf 12147957909) (lf 5839118407) (lf 508967238281003056) (lf 117659958689846)) (node (lf 123708011454617) (lf 7584096337) (lf 141304358969537) (lf 123708011454617)) (node (lf 62126769446959) (lf 68725987057755) (lf 3326247) (lf 62126769446959))) (node (node (lf 13355786375) (lf 139100905971885) (lf 66527500755045) (lf 1179664)) (node (lf 10256777027746147745798) (lf 57179973926980) (lf 67076786634802) (lf 139650862661696)) (node (lf 1324087980348203014) (lf 12470404365078758055954) (lf 9482770504547611443392) (lf 1324087980348203014)) (node (lf 132504104607889) (lf 139103322218709) (lf 3277117) (lf 132504104607889))) (node (node (lf 1216014783430647814) (lf 140200686117047) (lf 68726792429645) (lf 117657945423896)) (node (lf 119307280507017) (lf 7315628109) (lf 8389615675) (lf 126458870415456)) (node (lf 163831125229612) (lf 52232641470487) (lf 3195157) (lf 163831125229612)) (node (lf 12617949332) (lf 12913288357932669026382) (lf 3260743) (lf 12617949332))) (node (node (lf 10134659219) (lf 1153027620096835744) (lf 69826438291535) (lf 1966192)) (node (lf 1318945) (lf 7449731087) (lf 2089087) (lf 139654889193596)) (node (lf 1433647) (lf 1008925627905638552) (lf 3178785) (lf 1433647)) (node (lf 8254890043) (lf 9445746397716005191840) (lf 3195229) (lf 8254890043)))) (node (node (node (lf 13221568645) (lf 12953559227) (lf 1892455) (lf 3211631)) (node (lf 117110136316053) (lf 6912794631) (lf 132507057660081) (lf 131953610063926)) (node (lf 55528894341157) (lf 101553901350691461298487312) (lf 141304224751841) (lf 55528894341157)) (node (lf 62126769446929) (lf 68725987057741) (lf 3260715) (lf 62126769446929))) (node (node (lf 1677795335) (lf 35738356244535) (lf 8121032807) (lf 123154966773776)) (node (lf 100615582834823) (lf 57179973910536) (lf 2039991) (lf 126458065109076)) (node (lf 15503581351) (lf 50583239802948) (lf 3227907) (lf 15503581351)) (node (lf 3959873587) (lf 139103053717709) (lf 3244351) (lf 3959873587))) (node (node (lf 2951695242168969052172) (lf 35738356260897) (lf 13429788191944442740780) (lf 131951596797976)) (node (lf 972865490711134344) (lf 14832738501) (lf 2072701) (lf 126459138850916)) (node (lf 3288703013) (lf 51682885648406) (lf 3326229) (lf 3288703013)) (node (lf 1499191) (lf 140202833862863) (lf 3195211) (lf 1499191))) (node (node (lf 46732801122323) (lf 5167947781) (lf 13503584176538181550126) (lf 100067638165556)) (node (lf 53330676293649) (lf 16040730831) (lf 69826438225983) (lf 53330676293649)) (node (lf 4228243495) (lf 1794139) (lf 3293473) (lf 4228243495)) (node (lf 4501284810151336230938) (lf 6913040483) (lf 3342685) (lf 4501284810151336230938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd7237cc29b06b9 0x1a7a37dc2a10796 0x141237ec69d0876 0xcac1af46ff89a6) (w 0x1394256833e8e03 0xa0422184128e07 0x9640ae47058896 0x12b4282425384a6)) (q (w 0x1c2604281ce8e0f 0x160c092470b8372 0x1c29c853b0e1b 0x1c4605780ce8e1f) (w 0x7a2389c46d0a05 0x12d41af4715895e 0x1c660dc81e88e2f 0x164a38dc32b0681))) (q (q (w 0x118434345938c4a 0x10aa38ec68b0d1e 0x1444278471f87fe 0x1c8e23084ec8e43) (w 0x1c9635a86b10d5a 0x1862393c62f0bbd 0x45c33846198c4a 0x1cae11687208e53)) (q (w 0x1042396c4b106b9 0x134c280472f8962 0x1cce25685008e63 0xcac1a1473586ba) (w 0x1ce626985028e6f 0x134c39dc2450a09 0x1cfe28784f08e7b 0x15ba3a0c4370da9)))) (q (q (q (w 0x6b40ae456f8c5e 0x1d160dc81d08e87 0x6060c2818103cd 0x13ca3a3c1b504ed) (w 0x13d23a4c3930892 0x151c2b4474b88c2 0x168430485e48a8f 0x1cd22b4c157058e)) (q (w 0x9ba178c2f105ee 0x8b427842f7836a 0x55c2a585a28e6b 0x1d3625984108b47) (w 0x15923a7c23909e1 0x26434145658c56 0x11b42834683812e 0x1d4e1e0834a8ea3))) (q (q (w 0x13d22b5c54b0ad5 0x75a1e1c3c308c6 0xe7433147558472 0x1d6608686708eaf) (w 0x9da3adc44909e9 0x14123aec1b50a4a 0x12d41a1475f89b2 0x16862d081568ec3)) (q (w 0xd7a3b1c3bd0e9d 0x2f400547658e0e 0x2ec00547678182 0xf341f74769817e) (w 0x1db63b486a48ed7 0x1dbe085823304ed 0x13a23b8c44b09d5 0x9140f3477389a6))))) (q (q (q (q (w 0x1dde047800a8eeb 0x2540704779812a 0x1df625a81ce8ef7 0x1dfe16387270c3d) (w 0x12bc39d478188f6 0x1e16315853e8f07 0x1e1e112823702b9 0xb1c00387850bc1)) (q (w 0x1e260dc81cc8f0b 0x103a3c5c62b0bc1 0xf341ae478d8956 0x1e4612282688f1f) (w 0x79a3c9c4b303cd 0x8ec0ae47958372 0x152c2a4423b844e 0x152e258840c8a93))) (q (q (w 0x24c0eb4797867e 0x1e66195835c8127 0x1e523cdc4d309c9 0x944138479d848a) (w 0x1e8611e87948f3f 0x1a7a3d1c20704e5 0xfc23d2c69b0896 0x2bc1b147a7862e)) (q (w 0x123427347a9879a 0x1eb6140833e8f57 0x1c2a3d7c30307e1 0x84427447b18422) (w 0x1ed6269839d0f67 0x15042cec59d02ad 0x1a3dbc0070a7e 0xd0229fc5410a7e)))) (q (q (q (w 0x15061ce84e5095a 0x1ee60e884b50681 0x128425382dd08d1 0x1eee2d1862888d3) (w 0x13923dec2810d35 0x4fc0ae47bf85aa 0x1f0e04287448f83 0x9b23e2c44b09c9)) (q (w 0xa0433947c78366 0x1f2e17082908f93 0x2143e6c4af039d 0x73a3d9c7b30422) (w 0x1f4610887cf8372 0xada3e9c2810689 0x12ac20647d5862e 0x1f66295866a8faf))) (q (q (w 0x5722f0c5e1058d 0x88c0ae47db843a 0x12b42744223846a 0x19aa3eec33f046b) (w 0x3f43d347df81fa 0x5be0b781d68fc3 0xd0a3f1c08503a1 0x12bc28247e584f2)) (q (w 0x14ec29c80068fcf 0x14ee05783608a73 0x1e623f4c20704d9 0x134c3e247eb879a) (w 0xe74042871a8fdb 0x1fc6195853a8fdf 0x61c23d82410f75 0x7aa3f9c5010a0a)))))) (q (q (q (q (q (w 0xe4c1a547f58372 0xecc16547f780f2 0x20406a43b3877e 0x73c25784e88ff3) (w 0x15b6316856c8ff7 0x19f23fec3cd07d9 0x1eec23d47ff8ee6 0x114c10a84e69003)) (q (w 0xb1c39386009007 0x1860c780608e4f 0xd820c7c04f0015 0x112c3394805814a) (w 0x202618b83ea900f 0x1f6a405c3cd0cf9 0xdcc26847db8452 0x203e108826a901b))) (q (q (w 0xd84408c4b10855 0x5b60b684ee9027 0x140240ac31b0579 0x8bc0ae481788da) (w 0xffc2164819843e 0x207608982769037 0x15a240fc11b03b9 0x10ba410c47708f2)) (q (w 0x11b440d48238962 0x38400e81d8904b 0x95440c48278136 0x1e7a414c27504ee) (w 0x6c40d5815d1032 0x12ac215479f9052 0x20b622484ee9057 0x20be19083dd07f5)))) (q (q (q (w 0xec61ec83b107ed 0x1bfa418c44b09cd 0x112c2094833847a 0x37c00d80dc906b) (w 0x20de29484d08037 0x9d241cc09703b9 0x6c40ae483b8316 0x9c413b825104aa)) (q (w 0x20fe4118360907b 0x207a420c29b06c5 0x1184277484380f2 0x211e14d8360908b) (w 0xafa424c279057d 0xb741fe484b8636 0x15262a4800685bb 0x213618d846d0931))) (q (q (w 0x7ba0b7c16f03b1 0x2146097884f847a 0x126a429c46d092d 0xffc21748558636) (w 0xd2a42cc29b10af 0x8840ae485b876e 0x7c1a6485d8462 0xb1c3c585ca90bf)) (q (w 0x218611681d68f17 0x2162431c2810dc9 0x8dc0b648598872 0x209621a882482db) (w 0x2132178c3d305e1 0x1514003484d887a 0x14f629e80068a8b 0x55a003c543000d))))) (q (q (q (q (w 0x166c0ab45438b32 0x55e2cf81568b33 0x70a2cdc5b10385 0x16cc0e1459f8b5e) (w 0x16be2ee82c68387 0xb1a2d8c5df058d 0x179416345b38bc6 0xb1e2f382c68bbb)) (q (w 0xcda2efc5ef066d 0x17cc19b45e38be2 0xcde2f683368bcb 0x10022f3c60f0801) (w 0x184420045ed8c26 0x100630684008bdf 0x13722f8c63309b9 0x18b42b044dd8c62))) (q (q (w 0x1636316858c8ac3 0x150a2e8c62d0ba1 0x18b42d745438c5a 0xcde31683368b5f) (w 0x155a200c62d0801 0x18bc2c245578c5e 0x17ce31785f68b0b 0x166229ec62f0a79)) (q (w 0x18bc2cf45998c5e 0x16c631785b08b3f 0x161a2acc62b0ab1 0x18ac2c845878c56) (w 0x172e31585ca8b23 0x166a2eac62b0ba9 0x18ac2ef459b8c56 0x179e31585e68bbf)))) (q (q (q (w 0x175a2fbc6250c45 0x189400345d78c4a 0x55e3128156800f 0x15422d9c6250b65) (w 0x18242ae45518c12 0x15ce30485728abb 0x17322bfc6090afd 0x18242ec45cd8c12)) (q (w 0x17ae30485ea8bb3 0x181a2fec6090bf9 0x18242a246078c12 0x177630485dc8a8b) (w 0x162a2e2c5c70b89 0x171c2ba458b8b8e 0x165e2e385968aeb 0x16ea2afc5c70abd))) (q (q (w 0x171c2c045bb8b8e 0x16b62e385ac8b03 0x106a2e3c4b303a1 0x1eda20dc4eb0892) (w 0x13c2304c1bd0376 0x4a40ec460d82e6 0x184614d86888c1f 0xccc309c29d0a7d)) (q (w 0x2a311c35f06c6 0x110434f4625817e 0x1114373462b8d36 0x18be22286728c5b) (w 0x1ba2318c4450d35 0x1a1a319c4370882 0x111c42a4865888a 0x219e12a827490ab))))))) (q (q (q (q (q (q (w 0x140a434c279069d 0x12ac272486b88d6 0xcb43c2486d881e 0xc5c15f486f865e) (w 0x77408d841090e3 0xd1419f80790962 0xb8c0b8846690e7 0x5c627784f103aa)) (q (w 0x14fa171c761039d 0xf243af4875814e 0xc2418982c68ebf 0x21de27d84b68613) (w 0x125243cc06f01c9 0x1d2424d487b889a 0x13fc1f7474987e2 0x21fe003856690fb))) (q (q (w 0x186c22f48818172 0x7040f448838bba 0xfb2443c0a7110b 0x12da444c3950792) (w 0x95c33e488b8812 0x12d40f442578cd2 0x223e20284b6911b 0x86c2dbc1570b6d)) (q (w 0x156e003855a8437 0xf04448c0a10695 0xffc236842a9127 0x225e205849a912b) (w 0xfc244cc4af03cd 0x2ac43a489b8626 0x2276236849490eb 0x20c244fc10f0c6d)))) (q (q (q (w 0x16d410b48a189a6 0x55c2e042178a86 0x228e0f8824f849e 0x140a452c4d709d1) (w 0x141a453c17b02fa 0x13ba454c17b02fa 0x226445348ab8a22 0x17a244cc17b02f2)) (q (w 0x59422e45e98b5e 0x22b62d682c688bb 0x22be0bd817903d9 0x2292458c16109d5) (w 0x156c04648b38416 0x156e018842e811b 0x22d60be81791035 0x10aa45bc3ff081d))) (q (q (w 0x156a45cc2ed05e6 0x14fc2d4455b805e 0x22f61ff840c9177 0x1a7a45fc22d03a9) (w 0x230635186930a4a 0x230e16982d70825 0x14fc2fd807d0751 0x1872462c5e10b66)) (q (w 0x117622e88c78b46 0x232612084db0a09 0x232e28685110d61 0x232c35b85250de5) (w 0x1ad428c86f69197 0x1032465c8cb0de2 0xffc2ad48cd85ae 0x234622484ec919f))))) (q (q (q (q (w 0xf3c1f782eb0a01 0x11640b084e691a7 0x235e120826691ab 0x23662708407096d) (w 0xafa46dc7d709cd 0x1e3446a48dd8632 0x594458478d88b2 0x235611e85049163)) (q (w 0x104a46fc3c506c9 0xb443cb48e18236 0xa5446f48e3859a 0x2396310847a91bf) (w 0x140a473c3cf0a09 0x119427748e989b6 0x143427848eb846e 0x177430d845a91db))) (q (q (w 0x11ea478c16b11df 0x84c3db48f38c52 0x235e10588d691eb 0x15a247bc24704d1) (w 0xcb419f48f99192 0x1e0e3c181e891f7 0x75a47ec2850575 0x240611588ff8142)) (q (w 0xa4a481c23d04dd 0x24161a5834d05be 0x241e1e783c90bb9 0x24261e783c90bc1) (w 0x126a485c23903b5 0xe741f6490d8896 0x244618a83f0921f 0x6c60d881ab02b9)))) (q (q (q (w 0x1a8a475c8eb04a5 0x81c3ee4913873a 0x1354272491590e6 0x1e0e1228782922f) (w 0x19d248cc3930e9d 0xefc276491b88da 0x88c0eb43bf88c6 0x176c152491d8142)) (q (w 0x237602388dc923f 0x9a2490c2b301a5 0x115c2064923916a 0x22e41f7492584fa) (w 0x115c1438702924f 0x90c09881e69253 0x24b609a81ea9257 0x16842ce854510ea))) (q (q (w 0xbac173842a925f 0x11f2493c9271263 0x66c13549338c3e 0x24d60b481228337) (w 0xb2a49bc21109cd 0x159c05a43ad875a 0x14ac2684939800e 0x24f605981389277)) (q (w 0x1cc249fc24504cd 0x112c24b494188da 0x251629184ec9287 0x88442e81b110cd) (w 0xa0448a41b1907a 0x245622588da907b 0x11b421888510a05 0xa0415d494789a6)))))) (q (q (q (q (q (w 0x245610889149293 0x10323b8c2110ee1 0x14940d8494b8892 0x253618b83ee8363) (w 0x253e23782990855 0x3824a8c25304e1 0x1be24a9c0dd006a 0x7bc09788239046)) (q (w 0x1bfc420823d014a 0x20f24aac29b087e 0xcac37c483d888a 0x25402680d892af) (w 0x8cc1e08720809b 0x256623985008e43 0x256e05480ad0a91 0x25762f082c70c46))) (q (q (w 0xa5c178c2f105f1 0x161c2f042f988e6 0x2586140841092bf 0x212a4b1c3670695) (w 0xedc27a4965808e 0x2056023881492cf 0x25a61ff8435081d 0x9aa4b5c39f0f4d)) (q (w 0xd024b6c2131162 0xfda4b7c3810712 0x8c1a549718a5a 0x13c3bd49738692) (w 0x25de07e80ce92eb 0x1cd23d5c7ab0a05 0xca41fc49798a42 0x4a40ee43298a46)))) (q (q (q (w 0x25f601d82ba92f7 0x1dba4bfc23309e9 0x8cc2784981836a 0x26161e084f29307) (w 0xfea4c3c5870249 0x14406c49898646 0x263629684d09317 0x118420b498f86e6)) (q (w 0x118423182929323 0x264e02380d288c7 0x5324cac3cd0e79 0x2643a949978096) (w 0xb7427a499986d2 0x266e236873885bb 0x12a24cec22b12f5 0xf641c8499f836a))) (q (q (w 0x268e29387349343 0xe424d2c24504c9 0x9140f449a787b6 0x2bc4d5c1b91353) (w 0x26be11c874a935b 0x12824d8c11b0839 0xe7419f4487890e 0x13cc224849a9367)) (q (w 0x118428684ec936b 0x26e60c1847c936f 0xd224ddc8d503dd 0x27c0ec49bd876e) (w 0x4a404881d8937f 0x15462a880489383 0x7aa4e1c593026d 0x1a43db49c58e2e))))) (q (q (q (q (w 0x79c49581eb047e 0x272609481d4938f 0x12823a1c1a50e85 0x13d411d84810352) (w 0x4fc0d4814c9397 0x27361958360827f 0x273e16b8381058d 0x2746124824b0ad1)) (q (w 0x10ac2178183026d 0x139416982b693a7 0xfba4eac451061e 0x253a4ebc2bd0196) (w 0x3fc31b494f887a 0x276e07e864c93b3 0x2776119852509e9 0x277e03f80870a91))) (q (q (w 0x26823eec39d0fb9 0x111c37449a1875e 0x1c5c0f449e1887e 0x8040ae49e3815e) (w 0x80627884ed02e6 0x139c00a8549139d 0x27960e684e9039e 0x13a2304c609039d)) (q (w 0xdd406e49e7842a 0x6f400c893893d3 0xcf40e781d30372 0x261e4c3859c93d7) (w 0x8540e6816909d5 0x7ac019836093db 0xcac42349ef8166 0x27ce1c9877293e3)))) (q (q (q (w 0x13ba399c73306bd 0x13ca4fac3bb08ce 0x9ac1c98449040e 0xc7407f83f10936) (w 0xb5415b431d833e 0x27e62d985e293ef 0x105a149c0090525 0xf3428049fb8892)) (q (w 0xe7438d49fd89a6 0x280618c83f093ff 0x11f210ec21d1391 0xdb42684a038efe) (w 0xb940ba8466940b 0x226e1cd889a940f 0xff2504c3c109e1 0x136425b42fd85fa))) (q (q (w 0x283616783a89417 0x234c17384ad0f1d 0x284602780e0941f 0xb72012c0250521) (w 0xd9c42d42dd8776 0x149411983c29427 0x215e21b8856942b 0x233a50bc4371035)) (q (w 0x147439148cf886e 0x225621a88949433 0x24a245bc437116d 0x232c39249298742) (w 0x23ae28c88ea8e4b 0xbe23c6c15f0f19 0xb3c47142f987a6 0x286e1e686f891c7)))))))) (q (q (q (q (q (q (q (w 0x190a17cc30705f1 0xb1a320c641086e 0x26ba321c3950736 0xf043a749af877a) (w 0x281e50380f4943b 0x152450fc5ed096d 0xa7414d80b103c6 0xa0c1ae835f0dfe)) (q (w 0xcac19f832b0502 0x288609081d083c7 0xd02511c32b0f59 0xb8427a4a258726) (w 0x105c16f802485c3 0x962308a19082a 0x286619980a906c1 0xde41fb4a278536))) (q (q (w 0x7c40f981e686f3 0x5ec3c9842c9453 0x12c005479382fa 0x28b614d842a9457) (w 0x21a415b4a2f87fe 0x28c605780d090d3 0x8de232823709e9 0xeee1d783bb0595)) (q (w 0x11b41b0802f0861 0x17742a485ef053a 0x28ce25882f9058e 0x4da51ac4b10681) (w 0x2a41af4a378056 0x16c430083d69473 0x28f6226840c9477 0x7aa51fc4b104fa)))) (q (q (q (w 0xcfa520c0b10382 0x23d2521c3a10f7e 0xd0419f84e9002e 0x29160c1847e91eb) (w 0x291e29c85550111 0xa5c3cc82e90579 0x2f404880dc9493 0x292e14d82b68123)) (q (w 0x1b82526c80b0cdd 0x19da527c447088a 0x8ac0eb4a51929a 0xbf41fb4a53813e) (w 0x2c40598a4685fb 0xe241f54a55815e 0x60c24c4a578706 0x12b44ac4a5982f2))) (q (q (w 0x26f61b389bc92b3 0x220a52dc3db0595 0x297624a849902ca 0x13a21c4c3890bc5) (w 0xbc05b45e38426 0xd9252fc1e903ce 0x140201ac035006e 0x140a530c4d907a2)) (q (w 0xa241a14a638e2a 0xf441e9856894cb 0x29a622282b694cf 0xb2a384c1bb0e11) (w 0xfb2191c3270646 0x15a2535c3ef059e 0x12ec34e4a6d860a 0x165409c4a6f897e))))) (q (q (q (q (w 0x10dc34e4a718a8a 0x16cc2fd4a738d36 0x12fc25c86a494eb 0x16742c8813694ef) (w 0x29ee18b849894f3 0x37a53ec3cd0a0d 0x2582025c00b0096 0x12ec377496187fe)) (q (w 0x2072540c4b914ff 0x23ac17b481d9032 0x9ca17bc22d0a22 0x92c3ca48eb821e) (w 0xb7c1704a838262 0x5d40b980f485bf 0x5d63e0843282e7 0xd6060803501b5))) (q (q (w 0x36e2d785f50745 0x5438742e1870e 0x12521c3c1cd039e 0x2a16239850105d2) (w 0x11141a181cb0825 0xa5c1ae4a878502 0x277c2f64a8987a6 0x732545c29b053a)) (q (w 0xf1c2f04a8d823e 0x5f423d4a8f8796 0x2a4e13d87849523 0x2a560dc80af03d1) (w 0x4e201bc037054d 0xf340f14a978306 0x1dc07041e389a6 0x11b44a1407781be)))) (q (q (q (w 0x2a6604280d09287 0x1682229c4530ad1 0x13fc0f64a9b841a 0x2a7e04e80e0953b) (w 0x2712550c2950865 0x12d429d4aa3815e 0x2c41af4aa583d6 0x2aa61c983f0954f)) (q (w 0x2aae1e680af0f05 0x14ea556c7e703cd 0x25ca557c0af111a 0x59c2cc4973876e) (w 0x5ac2074ab18b1e 0x83c2d14ab382ce 0x1c1c37c4ab58412 0x250e21a8942956f))) (q (q (w 0x208a3d9c39d0f65 0x2cc41f48238536 0x3f4134483f8546 0x13541cc84e49573) (w 0x29442787069577 0x2af626984e6909f 0xd8a55fc2810e6d 0xc5c14d843d13ae)) (q (w 0x2b06122899a93af 0x2b0e4e985450b29 0x74a562c3971041 0x12c45164ac78236) (w 0xf341f54ac98df2 0xb8a566c3171597 0x26406e4acf810a 0x113c226856895a3)))))) (q (q (q (q (q (w 0x2b56187849a95a7 0x21456bc2810685 0x2b6e11e8a9495b3 0x24ba56ec04510e9) (w 0x2b860408adf80f6 0x33a571c207039d 0xe7441e4ae5814e 0x25561e68954907b)) (q (w 0x17923f4c7e9039d 0x2045104ae78a92 0x2bae03d878495d3 0x1402576c1bb0399) (w 0xb8a577c3cf08ee 0x1e12578c0850502 0xe6447d4af387a2 0xd7257bc28115eb))) (q (q (w 0x2be614d833107a2 0xc7a57dc1bd1101 0x2bc4e945e98bd2 0x2bf61ff88cf06b6) (w 0xc3415f82d307e1 0x9f446683f095ff 0xfc45d48cd861a 0x23a245dc1a3008a)) (q (w 0xe042724b018482 0xe5c1844b0389aa 0x139a582c3ed07de 0x117a583c4d7041a) (w 0x81c27a4b0985a2 0x2c360b085689617 0x1252587c19d04c9 0xada588c49902ca)))) (q (q (q (w 0xe6c1f84b1384fa 0xb40158aa4962b 0x7ec0734aa5815e 0x2c5e2cc858e83f7) (w 0x125258cc2cf0935 0x2c6e22884e5059e 0x2c7617482ed056d 0x168258bcb170271)) (q (w 0x1c4a58fc2470482 0xcac521482b9056 0x2c8e26d87129643 0x25fa592c2ef058d) (w 0x7b2593c527077a 0x57c0e64b29825e 0x2cb61c98acc9657 0x205c597c4ab0859))) (q (q (w 0xf1c2b44b3188da 0x24461cf89109667 0x14fa59ac1870931 0x8fc2ce4b378166) (w 0x20fe09a883e9673 0x2cee0bf81870859 0x126a43fc87f14bd 0x42c5684b3d82d6)) (q (w 0x1cbe140872e967f 0x12625a0c0870a7d 0xd825a1c2f305d2 0x2d164ad85490546) (w 0x12da5a3c38111f5 0xbbc3984b49870a 0x2d361e9835d1697 0x2d3e2d985fb074d))))) (q (q (q (q (w 0x256c4b785ff074d 0xd0c169836106ba 0xe9a5a8c32b0682 0x13542744b53858a) (w 0xb1a5abc39916ab 0x139a5acc54915ee 0xbb42d74b5b88b2 0x25bc1d38b510bea)) (q (w 0xcac1a0834305a6 0x33c4ad864296a3 0xcac1a083e50796 0x149c1de837896bb) (w 0x135c27343798226 0x2d86089867096bf 0x12da5b1c2450a05 0xabc0684b6589ba))) (q (q (w 0x4406a4b6786c2 0xd0c1a08b5d07ca 0x2d9c1a14b5d8656 0x10a40f64b678656) (w 0x13143774b6994c6 0x16de2db821896d7 0x7c45b6c1870499 0x2dbe3b987310dfe)) (q (w 0xb1a0e1c5450385 0xf441e984d31642 0x83c08f81d296e3 0x141c1c28b2496e7) (w 0x2c962a28b1f0a0a 0x1d8a5adc21316b5 0x196433286630a1e 0x162c2f647638c9e)))) (q (q (q (w 0x2dde04b875496eb 0x1e1614182970f09 0x2de6116852704ed 0x12da592c5491649) (w 0x21443a84b7b83ee 0x9540ae4b7d9662 0x11244704b7f84a2 0x1d3a27ac4f503b6)) (q (w 0xb1a470c65f0a1a 0x14141778b8189b2 0xbbc5a74b838a0e 0x2e16282850709b2) (w 0x9ec3c28a8b1415 0x2e1e03f832b0502 0x14125c4c4750a0d 0x1a7a5c5c4db03e2))) (q (q (w 0x16ba5c6c7bd0e46 0xb4c1d385f5052e 0x2e462ee85ee971f 0x117a5c9c2970536) (w 0xe642f0445f85ae 0xef436a4b958742 0x2e66230841c972f 0x2d4a576c20d15d9)) (q (w 0xef433d4b538582 0x15e0c280569737 0x19da0c2c2d509d5 0x1b625cec67b0e46) (w 0x25125cfc50f0a1a 0xa743c2494588c2 0x132433a478584f6 0x1aaa5d1c6691743))))))) (q (q (q (q (q (q (w 0x126a5d2c5230a4a 0xb5c58c4ba785aa 0x2c665a18381169e 0x2e9e1848ba7058d) (w 0x1b725d4c2d51105 0x143c3554bab8a4e 0x2eac35b4bad8a22 0x2c403a4bab975a)) (q (w 0x2ebe0588360975b 0x17b425b81fd0be1 0x17c60dc87950862 0x2ec64618381074d) (w 0x159c17680b506c1 0xcac4ef8007058e 0x1a7a003c07f010e 0x22122b3c6990a46))) (q (q (w 0x3415f48858162 0x2ed60df84b69767 0x24e25bdc1bf16f5 0x135c5da4bb780d2) (w 0x2ee60c9826c976b 0x223a5ddc2430b41 0x274451d44e189c2 0xb940b98466911f)) (q (w 0x3d4476817389e6 0x3d60b980f485cb 0x1d1a0b9c23905c9 0x13aa172c22b0226) (w 0x21433344678396 0xcac3268341177b 0x2f060428340977f 0x27ba5e1c1a51031)))) (q (q (q (w 0x2f164ef89ef8372 0x9d413b822904a5 0x6b43ed89508453 0x21b2114c229034a) (w 0x4a420c446788ce 0x26cc13c86730fb7 0x2674372486d8656 0xcac1a0807910da)) (q (w 0x267436a486d9446 0x254428d822892a3 0x1b9a114c07916c2 0x288c1148079133a) (w 0x1932114c71b10da 0x6b4129486d977a 0x21b20d6c27104ee 0xaf2114c71b0452))) (q (q (w 0x1e14080803d807a 0x1fc5d3858113be 0x2676307867292a3 0x27b41c349b380f2) (w 0x6e45e3c9ef177b 0x9dc13a820704ae 0x199c33d807f0216 0x19dc28c81b50656)) (q (w 0x2f2651182291366 0xe1c52c820d0b39 0x6e44f787950a7e 0x22c4136823d04ae) (w 0x31433d89510326 0xcfc00b87a701ee 0x4025e5c07f0656 0x15a42c081998332))))) (q (q (q (q (w 0x22c426b82d5058e 0x1e9c4a884e909d6 0x81c33d832b067e 0xf9c33380c51796) (w 0x26cc1e583c70f4e 0x135e5e48a230452 0x22c60d6851b0ce1 0x29406c803b0579)) (q (w 0x28ec17682e906c2 0x13a4275838b05aa 0xcac4588207067e 0x1e426b810b0cf6) (w 0x27b42b442298452 0x25ec103841a89af 0xa415e441b8252 0x1c6c114867c9163))) (q (q (w 0x15ec0cc859c8453 0x4c423884308333 0x19aa4a8ca8b0bde 0xb0c1eb42298452) (w 0x1e141b049b38582 0xcac33480af067e 0x1c6c326807d098a 0x21843334a8b878e)) (q (w 0x19625e5c0791793 0xce45e5808506f2 0x1c6c1e284cd06a6 0xde2545c2291516) (w 0x2a2c40586dd0672 0x8a41e284cd06a6 0x94c3a1827486f3 0x6b411882211517)))) (q (q (q (w 0x2f2e08585118a22 0x1d0a5e6c22906f2 0x1dbc13880f3040a 0x2eac03c8233077a) (w 0x27d2079c6dd022e 0x5b43a184f1043a 0x5b61168b790e8e 0x9dc13882510e85)) (q (w 0x21743a18866840b 0xd0210ec2050442 0xde45e6880b01e6 0x2dea079c2290656) (w 0x3cc3354229884a 0x19fc042865081e7 0xde61958bc484a3 0x9a429f80b3115d))) (q (q (w 0x1682433c243110a 0x219e43388b312da 0x4924fac55b13a5 0x27b42c38b798816) (w 0xb542578a8f039a 0x2eae10884eb09d2 0x1a8c5e2c21109d5 0x97c38a4bcd8cfe)) (q (w 0xd82275cb2109d6 0x256c0698549005a 0x2f3e19580fd00fa 0x106e351841b0d35) (w 0xcac19f82d509d5 0x2f463ed86e489d7 0x183c5e9c7ad0ce5 0x2f5638d80790656)))))) (q (q (q (q (q (w 0x19ea5ebc4af0399 0x5c5ea86671756 0x3cc38d832b067e 0x19a429d864c9757) (w 0xcac5d58a3b05da 0xd84157833e97b3 0x2d643394bdb8656 0x34c12f81ed0066)) (q (w 0xd84326807d17b6 0x774094866914aa 0x71407984e9040e 0xcac19f801700f2) (w 0x2f641c582c50e36 0x100c3de4b598cf6 0x9e438d80790836 0xd825ecc32b067e))) (q (q (w 0x5c0e282ed14aa 0x2f6e38d832b067e 0xcc2a1824303d9 0x2f760448a470aaa) (w 0x101421385a30bd9 0x221452084b70486 0x29541b08bdd00da 0x28ec1c58b030bc6)) (q (w 0x3cc4598bd917b6 0xcfc00b81c51756 0x19ec062871b0656 0x181c433440596b2) (w 0x29541eb84eb0c06 0xcfc16182c1002e 0x71420d8bd10656 0xcfc143827900f2)))) (q (q (q (w 0x2eac07984050656 0x107434d42c18e36 0x73408d84058816 0x84422484e9095e) (w 0xcfc13c867f179a 0x106e19580f30582 0x27b40e6840b070d 0x27bc0dc8bc50422)) (q (w 0xcac19f834100fe 0x3cc160841b0cce 0xe1c0af82648837 0x4c42f744eb839a) (w 0x83c26e859d096e 0x17c40f284eb0412 0xbcc1b088630806 0x14fc1958a3b05da))) (q (q (w 0x182c0dc89b30a8a 0x178e213813889bb 0xd6c0f481eb0486 0x40c42a847c8be3) (w 0x5a40f2826b0862 0x7341c384eb02be 0x83c2d041038372 0x24ac08188678412)) (q (w 0xd8443184030bde 0xb141c584b70be2 0x15142bd859509ba 0x27bc0dc86290a7e) (w 0x1a3c042807f06f2 0x5c5d5841b0d46 0x3cc1608341067e 0x288c33942c18656))))) (q (q (q (q (w 0x196404286848837 0x1a3e5ea8bbe89bb 0x13a2431c17f0861 0x2f543334a2397ae) (w 0xba4458836096b3 0x2d5c0038a3b05da 0x2d645e2821105aa 0x1c6c19f868f018a)) (q (w 0x77c5d580f30656 0x1d52003c67b0582 0x8fc5b242c180f2 0x1b444283610be2) (w 0x1b60448a55000a 0x1a2a5b2c29d06c1 0x1b25d5c65f010a 0xb1c2ac859106f2))) (q (q (w 0xf2c1958a8f0bba 0x5c26f827b078e 0x3141958341067e 0x3cc003868f0cd2) (w 0x29240cf8048977f 0x11ac2844bcd9686 0x2d960598b6497a3 0x40c104820f0b39)) (q (w 0x17c42f7895106c2 0x2f3451d838b096e 0x182c4d9853f0c52 0x15dc2a681b906f2) (w 0x27bc2a285950a72 0x2e72081c07f0656 0x2e7c33884df077a 0x106c2018b590206)))) (q (q (q (w 0x5c0038bbf0cd2 0xcac0798341067e 0x1e33e868f018a 0x13c2079c1090c6d) (w 0x131400341038476 0x2a9446240078cfa 0x106e057808301a6 0x194a2f8c6a30cc6)) (q (w 0x2f3a20dc6930836 0x1cac20d864d0106 0xe741c083930be2 0xf2c321839b07ca) (w 0x1cac335441b800e 0x18dc18e86768be3 0x1a3e11c810911da 0x25ec0b948c58be2))) (q (q (w 0x1e4462823902e7 0xe741c9841b0cf6 0x2d74331441b800e 0x23b65ae8652918b) (w 0x11fc133822903cd 0x168c24a81bf047e 0x13cc0cb819d0892 0x194447082390e92)) (q (w 0x231439588ed16ba 0xf8c1ce83930656 0x1774313864307ca 0x1c1cd83810796) (w 0x25c34781728453 0x8a433d85f10472 0x1c1ce83930836 0x8a65bb867a82e7))))))))) (q (q (q (q (q (q (q (q (w 0x19a20b9c4c502e5 0x28ec176864d0fe2 0x19ec00383a10702 0x1f45a2847e8837) (w 0xd0c2fb817d0106 0x181430584951632 0x2d3c1eb82cf05a6 0x2e7c3f8844905da)) (q (w 0x8e43a7876309e6 0x1c1c083930656 0x106c33484df02e6 0x17c433d441b82e6) (w 0xd0c5d9806c8be3 0x181c2ab85930be2 0xb3c16986010c0a 0xcac51d83d70742))) (q (q (w 0x31400383810726 0x1b620d81730cd2 0x25c06c803b1491 0xbb44e680a50eb2) (w 0x1b620d817300da 0x1b20b9c20b04cd 0xe8451d406d898a 0xbb40038381073a)) (q (w 0x1b4333441b8fe2 0x87c1178a8a80db 0x57210fc51b035a 0x2eb20d7c1a9035e) (w 0x6429f888503f6 0x6e41bc81d10686 0x7ee2ba832b13de 0x19a2117c0af16cd)))) (q (q (q (w 0x17840fd8557898a 0xe041e586430736 0x164e338800700da 0xb4c30589df0685) (w 0x17c61c08a3b07ae 0x2d4c2ff81fb0bf1 0xcac4f783810be2 0x17e6089866a8bef)) (q (w 0x17e4347c21f0cd5 0x5a4386472b8b26 0x6427385390816 0x2b3c0e781d3095e) (w 0x1d2604280ad0152 0x1cac10889cd0c9a 0x1b41c08a3b05da 0x1c1d0859307c2))) (q (q (w 0x1740b082188e57 0x16ec2c081070376 0x17fc06a81d103a6 0x2d4c00880190026) (w 0x17c41a182e905ea 0xcac0428b510002 0x164c1f0806d000e 0x150c09d81888027)) (q (w 0x98c12f820f0b1a 0xbcc2fa81bb0856 0x171c0e982ed05ea 0x2d3c1d380d503a2) (w 0xb4c00880190002 0x2141a1801316a2 0xe04195872b0c9a 0x164c1f0806d000e))))) (q (q (q (q (w 0x176089821e8027 0x4ee1f087590d1d 0x4a10fc4c90d5d 0x1d6209dc5930276) (w 0xcf458e42f587c2 0x139c22484048b8f 0x74c13c84af0236 0x28ec2e38343039e)) (q (w 0x164c1f083810656 0x1b410880070742 0xb42f844058276 0x171e58e82bf056e) (w 0x67430c845f0929 0x2d3c58c85fb05e6 0xb4c5c68281074e 0x117e35183810726))) (q (q (w 0xadc14d84c10d39 0x143c1fc830308be 0xe4c1e284050d46 0x4c09d82f507c2) (w 0x4e26280070b26 0x1d1429c82150e19 0xcf4140828313d6 0xe0451d82e90b8e)) (q (w 0xbb41b080b10742 0x27bc1f083811476 0x4c20d83a10656 0x4ee2c9800700da) (w 0x17da17ac5e3096d 0x164c1f080070276 0x1e33e806d0026 0x872009c3ff13a5)))) (q (q (q (w 0x294380406d8226 0x1016288866a8277 0x1c0220dc087176d 0x1446326845f815e) (w 0x106a2c9c58f0025 0x19d22e3c35d0062 0x17c614d85e38982 0x1e003832b06ba)) (q (w 0x2a322fbc4c90dad 0x21420d45fb841e 0x1a3e5ca833e8c33 0x19f2386c3270595) (w 0x65c1344007800e 0x5fc09c472b8486 0x1d8e52088850e9f 0x29ac4ad82e7058d))) (q (q (w 0x31c04183ef1112 0xf34380864d079a 0x1fc619580070f1e 0xffc08d8449081d) (w 0x197432d88bf09e6 0x8ac4e484c90cc6 0xa0c4ae86530ca2 0xb4c4ff83cd1512)) (q (w 0xd041ca83930686 0x199c003832b0fe2 0x1fc600383cd0a22 0xf4c1e886130bc1) (w 0x1934041807d1642 0x2dc245fc00709a6 0x22fc1b088c592b6 0x1c195864d0106)))))) (q (q (q (q (q (w 0x8ac4e487c8917f 0x19ac45f832b0686 0x149c0b647c98cce 0x2186430867a82db) (w 0x19c445fc16d0cf5 0x1fc43e488e196c2 0xbd23e4c6670cd6 0x7a40f584fd0496)) (q (w 0x16fc5ca8b6e85eb 0x1a432680830a7e 0x140417787010062 0xcac003835d09a6) (w 0x1e443045118a22 0x17ba288c7c90a22 0x7e427084b70846 0x134c2808b8b16be))) (q (q (w 0x17742e18b6c83f3 0xcac1ae850105de 0x1384058878489c3 0x140417785dd03f2) (w 0xe841cc834306ba 0x134c37f871b0e02 0x2382270c0070656 0x1f2428884e10fe2)) (q (w 0x149c03644e18cd6 0x1386270866680db 0x20d433b852f05c9 0x46c33886730502) (w 0xf3411581dd12f6 0x2e4c25b42e5800e 0xb9604b82e48a23 0x16fe00383cd0ce1)))) (q (q (q (w 0x1c1e68729117d 0x19ac27085bf05ca 0x42c27042e58cce 0x7740a1826c8e53) (w 0x8f405280d90456 0x1ca400386ff0e02 0x27a20a1c4e105ca 0x13341a983390276)) (q (w 0xb943948143117e 0x19ac270809709c2 0x1c74250413b8cce 0x67458c41438d16) (w 0x2dc4144847b067e 0x16c429e85990c52 0xcc09c858f0b2e 0x7b42148183037e))) (q (q (w 0xcac1b08a6303d2 0xd0c00682ba85cb 0xa0c54944e18506 0xd0c1878bb28e53) (w 0x14f4314828908f6 0x4e42c785970b62 0x136417784290306 0x1cec0588507155a)) (q (w 0xcac1ae8031048a 0x1522144c0070e02 0x24d23e4c07d0106 0xffc208840d002a) (w 0x2b5a3f8c65b0cba 0x183c339829d0f92 0x1c1b08b710c9a 0x25ec34d48618656))))) (q (q (q (q (w 0x1d5437648bf850e 0x1b92476c4c911c3 0x1d5433d49358eaa 0x1f6c34d486190c2) (w 0x1f241a182790516 0x1c1958b71118a 0x57c58c47db815a 0x2ec427a81230ace)) (q (w 0x4a448541238d46 0x1a8c19f81230d36 0x17fc1638583117e 0x1f241de82390a72) (w 0x48e35186510106 0xd0c27ac2d3169d 0x1f6c09185678e36 0xcac32880a9015a))) (q (q (w 0x1c1e983d1079a 0x1fc2091c8610b7e 0x20c46245bf8b16 0x2dc414085be8fb7) (w 0x1c3ed80070cb6 0x48c43084c90c1e 0x197446780128b7f 0xa2c4ce47db8cb6)) (q (w 0x2dc42cb87db118a 0x1c19585bf0686 0x2184264860f06b6 0x7cc2cf45bf8246) (w 0x13fc27c84b704ce 0x2bf438f83ff0b1e 0xcac063893511c2 0x19342b380a906b6)))) (q (q (q (w 0x48c30784c90b7e 0xf3409d832b10c2 0x48e00383d307a2 0xf4c1e883cd05c9) (w 0xb960038245110a 0xb9427cc0af0c99 0x256a091c1230276 0xb1c3268b670506)) (q (w 0xf4c1e8871b05a6 0x1c19580790686 0x167e264865c8acf 0x140a091c5670245) (w 0x211c5d1456788ea 0x2d400080888b7f 0x157c19585bf00d2 0x48c0628b710ad6))) (q (q (w 0xa044ce4089800e 0xcac044856b8686 0xd8401482ba8113 0x8a409145bf853a) (w 0x22609180970112 0x1ca42708a550685 0x1c12288850656 0xb941ad80b30276)) (q (w 0x4ec1e883d30112 0x2e5447a4089800e 0x1bfc05a82470aca 0xd7401888c909a6) (w 0x48e00387010656 0x2a2438080690452 0x22406280070656 0xe6428842298276))))))) (q (q (q (q (q (q (w 0x15aa172c32b09a6 0x8a604b832b0452 0xe64163808312b5 0xcfc2698b210246) (w 0x1c04195834300d2 0x23b43344123800e 0x1446195834300f2 0x14422b5c59f0ca1)) (q (w 0x2a241ae829b0246 0x282a091c0070656 0x256c0e185118bda 0x2a414182810f0a) (w 0x232414d856b0246 0x1c04195835d0062 0x8a4003813b0112 0x199c09d80890512))) (q (q (w 0x48e4238ba08113 0xcac2df83430836 0xd0a09dc0c50112 0x2240e2832b10da) (w 0x8a624e84328387 0x4ee0e1813b0cd1 0x70e03c875901b1 0x99220dc1690399)) (q (w 0x200c58f8503091a 0x15ae269821109ce 0x16fe2818a9104c9 0x1f6e291832107f1) (w 0x74c27381690249 0x14bc3cf47f18422 0x14bc29186b48f3f 0x19dc4a38ba090c3)))) (q (q (q (w 0x48c052835b0f3e 0xa0c14087f10cd6 0x1c26980890656 0x162c19e83cd0eb2) (w 0xf4c1e882d3058e 0x29409147f1800e 0x22fe45382648247 0xf3416987f1169d)) (q (w 0x4ec00383d307a2 0x19dc2018a328fe3 0x19ac590879f17a6 0x1d6403f8087096e) (w 0x1dcc38d81c70422 0x224003832b09a6 0xfe42918676838f 0xaf431b83030636))) (q (q (w 0x1e145cd803b00a2 0x22438d807f0386 0x71c3ac81230cf6 0xf341e2832b0fe2) (w 0x19c409d800707a2 0xb9201dc007079a 0x71e1408785037a 0x2de201dc03b0cd1)) (q (w 0x139c0e981690032 0x11d424b42e58422 0x11b44318a668f0b 0x200c5d0820d1336) (w 0x2d9c33b835b0e92 0x193433585f90f3e 0xcf41728b210076 0x1c2698b710b16))))) (q (q (q (q (w 0xf3433880890276 0x2f043264749800e 0x22401d87490fe3 0xf3427a47498656) (w 0x4ec00383d307a2 0xcac3f844f58e92 0x19a4044803b09ea 0x21c29f8b948077)) (q (w 0x13d61a1833f00fe 0x16f40fc82e50499 0x2e542d885dd0b0e 0x134c590833d0732) (w 0x1cc417784f5030e 0x7e6195835d0062 0x2e2c03f80870f6d 0x7e43b9834113ce))) (q (q (w 0xd743988031030e 0xcac26986ff0e02 0x7e601d8089000e 0x504357806d0dd9) (w 0xb9601889388283 0x83c0de85a3143d 0x91c26c89eb1272 0xb4c1958b85171e)) (q (w 0xa0414188c90062 0x13644dd47498536 0x5061f08b8f0282 0x91c4ad88f314c1) (w 0xb4c5c28749171e 0x126a3f8c29b0506 0x97c13081d302d2 0x1fc405480d5164a)))) (q (q (q (w 0x2a241578b850e92 0xcf400382830556 0xcac1ae803105a6 0xaae044803b0e02) (w 0xa6c0a0474987c2 0x506195835d014a 0x1fc62cc85bd0499 0x1c38087490281)) (q (w 0x50609d81f90076 0x83c0de812503a1 0x190c4f589390b16 0xc419e80890556) (w 0x2a2414082830e02 0xec195835d000e 0x19c00d804a8557 0x29406289390216))) (q (q (w 0xa6c1ba82ab043e 0x13341a983390506 0x3140a0813b03f2 0x1c04195835d0062) (w 0x14944c0401b8076 0xe544ae859e80cf 0xd74544829b0bee 0x6c16982830656)) (q (w 0x1c01d813b0282 0x171c380401b8cd2 0xcac1a08bc10076 0x71a00dc0890036) (w 0x134c59084f50732 0x49201dc32b1512 0x2a1c546413b82ce 0x16644e784b70bda)))))) (q (q (q (q (q (w 0x165c0bf84fd0492 0xbd40f581e90b1e 0x6e4195835b0536 0xb3c15b414187a6) (w 0x152439482c7038f 0x5041b084e10162 0x22400d832b13de 0x50600383d307a2)) (q (w 0x17b4227811f0825 0x92425b847b0b3a 0x2e0c26c8a610496 0x7e631481b9169e) (w 0xaae3ca8a970a0d 0x167402f81611655 0xaac125824900ae 0xb3c16c82bf0092))) (q (q (w 0x15342c7810503f2 0x14e429e85530af6 0xd0c04383790a7e 0xa6c54482890372) (w 0x27bc3cc80070076 0x22438080b10656 0x1524288403b8036 0xec14182810e52)) (q (w 0x6e40038a890536 0x2c43cc832b13de 0xee00d80890e02 0xe6c1ca81fb0bc1) (w 0xcac544803b0c86 0x6c044845f000e 0xf4c394403b8282 0x27bc19f800707a2)))) (q (q (q (w 0xcac01d834100fe 0x1e6202bc0890036 0xcfc1a08057170e 0xcac4f781b90076) (w 0x1e00d8089000e 0x6e1028bc31051 0xdcc06e403b8216 0x1c33c4057821a)) (q (w 0x226308835c80bf 0x416006801710e1 0x506089852d0035 0x1ff20fcc16b042d) (w 0x12fc02f41fb873a 0xb3e39483428513 0x1c0216cc39d0681 0x1e41a142f5879a))) (q (q (w 0x14ec49083f086eb 0x2802270c0af01fa 0x3ec323451181fe 0x154e16882b68a9b) (w 0x5b22cfc2391071 0x1e1c4e445c7822e 0x52e0a5814f0316 0x7620a7c10f04d9)) (q (w 0x1c1433b418b812e 0x46c33d8373106e 0x1f122fbc05f0316 0xe743d646478fae) (w 0xcac35186990e0b 0x78a3a4c5f70512 0x17dc33881e3873a 0x12e436e47498e92))))) (q (q (q (q (w 0x17c3a4832b0e0a 0x13c51545f78bee 0x17de2fb867a8e0b 0x17dc0c581290ce5) (w 0x25c11181dc8317 0x17de122875083bb 0x19da3a4c7bd0685 0x2afa3ccc29b112a)) (q (w 0x147c40647c580f2 0x20e64b0869c9053 0x19cc3e287550315 0x1c14094814a90c7) (w 0x62c431814b9382 0x218e3c786d48317 0x27f2462c0af108d 0x1a7c34e88e188da))) (q (q (w 0x2102476c6a30d32 0x1f140ec48f3815e 0x196c46286de8f8b 0x12ec3e2832b0d36) (w 0x1f160c5805f0512 0x29c2462c9610cb9 0x75c111817716ca 0x914057832b03da)) (q (w 0x20c0eb822b0d5e 0x2a041a1807900fa 0x20e446280af13e2 0xa0425d811b0656) (w 0x20e605789f08447 0x1f140c582890445 0x19d20c5c67300be 0x8c3e542238976)))) (q (q (q (w 0x28b2011c419082e 0x8c0ec47c588da 0x62c462c1290f97 0x46c4b4418b8672) (w 0x1abc28b86ee91eb 0x24861e686fe9217 0x199a229c45108a5 0x24096418b8316)) (q (w 0x4b611986808013 0x29c249ac1830a05 0xdcc41b493994b2 0x6a4a3c69f106f) (w 0x63428449518226 0x1e1c0d78485029a 0x25ea0a6c1d7044a 0x11c15e40238046))) (q (q (w 0x6bc2428142844b 0x122426f82270476 0x22fe12388be8287 0x112c14087d71061) (w 0x2f1419e81ce92c3 0x6e42258211122a 0x8443e68936922b 0x26760c580851303)) (q (w 0x19da3c2c1970f09 0x26ce0c582111062 0x1db4140837501b9 0x1bcc086891512ea) (w 0xcac1b989b309a6 0xfc06843758316 0xb8c20581d28edb 0x134c273818b0422)))))))) (q (q (q (q (q (q (q (w 0x14540e28bab0de6 0x24560c582110a52 0x25d60c582111061 0x25d4269899d0cc9) (w 0x14541ba89150896 0x23c38243758a52 0x4341b980df00ae 0x17c1ba867a922b)) (q (w 0x25d6235843286eb 0x180a1bac3750ce5 0x26761eb86038a7e 0x26ac05980b109d5) (w 0x26ce0dc8211048a 0x19a2091c32b0245 0x2940c581231356 0x48c4f88a7e8247))) (q (q (w 0x1f9420c4123814a 0x9440e9811b0833 0x23c04a804a8fcb 0xcac4d587e48097) (w 0x13aa04ac211038a 0x9440dc82450166 0x1f9610881c500fe 0x2543f287d10cd1)) (q (w 0x2560c58403122a 0x1a9448a870b0cc9 0x84409184bf012a 0x17c28a83750316) (w 0xa043ee40958cf6 0x19c41ce87fe8247 0xdd60c582110a26 0x1b640c5821112c1)))) (q (q (q (w 0x1dc433b45138daa 0x144c1ce818b0ce6 0xdd602f809506ea 0x12dc0e6840709cd) (w 0x1b5436e81b909a6 0x101e108832b0d32 0x19ea04ac0950ce1 0xac217437586ea)) (q (w 0x1ed435245138576 0x27c40598bbc8ee3 0x1fec03f81b90cea 0x1ed60c5839d0422) (w 0x6e41088403178d 0xcac33487fb00fe 0x2541ce818b0422 0x25633d83750512))) (q (q (w 0x19aa1bac29b0fd5 0x1f9602f86710a5a 0x1f92167c0b1059d 0x1ca427a47e5812a) (w 0xf4405880b309eb 0xcac40b89f107a6 0xe642b447eb89a6 0x10241a147ff8742)) (q (w 0x7ac0bf88a2922b 0x116a4e0ca951377 0x25433548c7918e 0xf2c1e384f4812b) (w 0x2b3227ac0b30656 0x145c33e89c9873a 0x19dc3f2805f012a 0x19ec02f80950a56))))) (q (q (q (q (w 0x1f963f7867a812b 0x1fbe2538321006d 0x19324f4c32507f9 0x27c433a49eb906e) (w 0x84438586689403 0x37c03b86249417 0x37e55f867280ef 0x193402f80951019)) (q (w 0x287e05786688c4b 0x18943358a0b0315 0x70a312c67b0512 0xa6c052834312fa) (w 0x196436b828113e2 0x844091497d8656 0x25f64be81238316 0x100c0c584c1080d))) (q (q (w 0x1b72091c97d0246 0x101e34c84b91366 0x101c3da84b90ee1 0x12ec0c5805f0246) (w 0x1c2c34c412380be 0x62c10881230f66 0x1ada091c2890c4a 0x1a4c02f84b903c6)) (q (w 0x189409186ab0512 0x20640d641238cf6 0x69413a41ad8216 0x19c20d6c1ad04b2) (w 0x263c36e425993d6 0x1be434e44078cca 0x12ec1e6832b03c6 0x12e433e4625897e)))) (q (q (q (w 0x964312805f0ee3 0x1fac36b462580be 0x19344c786d911da 0x48c25f86250976) (w 0x101a3d9c18b00be 0x17c09187b30972 0x18944e48676880f 0x13d44f84625880e)) (q (w 0x2a0437c834100fe 0x17c0c5832b14ee 0x101e3128407073a 0x81c11e8b6104e1) (w 0x6e4057870b03d2 0x81c4818a9489eb 0x12fc27a86688c4b 0x101c02f8123012a))) (q (q (w 0x189438540958316 0x21416c80948247 0x19ec0c5832b080e 0x6b608581ac812b) (w 0x25d216cc1350f6d 0x15b42c14295852a 0x26ac0c5440781ce 0xb1c0e3833e89eb)) (q (w 0x2cc1ad89df0e52 0xf441e9832b09ea 0x2d3a27ac18b00fe 0x15b61a1834104f6) (w 0x25426f832b09ea 0xaaa27ac3d107a6 0xaae29e858f048a 0x73c0e8820f0249)))))) (q (q (q (q (q (w 0x1ece195833e8c4b 0x2eea3dac545163d 0x6bc24347eb847e 0x118442282270476) (w 0xc8419282ca835f 0xc960b385b6844f 0x147c338448783e2 0x202a476c05f012a)) (q (w 0x25402f88ed0a16 0x19a24bac7011207 0x286c15542898512 0x25d405980b10656) (w 0x21c14488ed1206 0x25f619583430316 0x25f4155c2830555 0x240c476832b1436))) (q (q (w 0xa244ba80b10166 0x17c290866b0316 0x254285867d012a 0x251c328409580be) (w 0xdcc36b450b8d32 0x142a476c4bb09a2 0x142e04284bf1356 0x1d6406e83730ce1)) (q (w 0x240e052864d00f2 0x62c04283cd0a16 0x12fc34e450b80be 0x25d61878b4e928f) (w 0x17c25d89f1128d 0x18fc0cf884c92fb 0x3740e1837300a2 0x12ec4a3897d014a)))) (q (q (q (w 0xf3403c805f0eb2 0x12fc128419f8a16 0x62c02f81c5033e 0x1c020cfc3cd09ea) (w 0x62c042805f1206 0xdd433a419f833e 0x67e0cf805f0976 0xf444d580b3059d)) (q (w 0x67c0c5832b07a6 0xb3e25f86688387 0x193227ac2630935 0x70c37c850b91da) (w 0xa2404a805f0656 0x18fe144818b135a 0x1cdc05980b10555 0x18fc1e68a1b05ea))) (q (q (w 0xa240c5819f0656 0x67e02f84b90cfa 0x12ec33a83750ee1 0xaae4c786708513) (w 0x1934155880d0d55 0x13c2144c0950512 0x1c2c1c982f5840e 0x25414480850e36)) (q (w 0x4e204ac2cf0316 0xc3415f42899562 0xd7c0528b7c86eb 0x94e23282528c7f) (w 0x119604a84390445 0x19cc012843d0ced 0x119404a83390446 0x19e202fc05f012b))))) (q (q (q (q (w 0xb7c1484095812a 0xb7e0d2826e8523 0x118409582910829 0xce4317812b9322) (w 0x4ac31642918cee 0x111c14844658982 0x196c4cb82a68523 0x12840ba846105f6)) (q (w 0x6d442e8481094e 0x8c611082310f82 0xa4433a83530cee 0x25402f8447088a) (w 0x111c29286768523 0x17e02f80950522 0x254148c43f000d 0x12ac40b405f80be))) (q (q (w 0xfb41c987348e37 0xb7a3acc74701ee 0x4ec385425584aa 0x130437e42df8f86) (w 0x2e5c39a46fd8d4a 0x8ba39ac07912f6 0x17c33387c1810a 0xcac5128722909b)) (q (w 0x4f4563814691db 0x117c1e684dc828f 0x1b7a26ec0c5045e 0x2172481c6e10876) (w 0x4ae09584a10902 0x1a2c344871d036a 0x4aa38ec4df10ca 0x6d434d869d08c2)))) (q (q (q (w 0x132447686de8257 0x1a7a432c3390256 0x21944f088ed8992 0x1c2238445087e) (w 0x10fc38e80850f82 0x2540038447088a 0x23023e0c05f0672 0x111c4f084dd0992)) (q (w 0x14942938095000e 0x137602f84df0f82 0x1d62011c1290045 0x1c423acc22d079a) (w 0x3dc34d87590e6a 0x1b8436f87470992 0x111c11683390046 0x1cd6003843f088a))) (q (q (w 0x1cd42928023149d 0x13741168095000e 0x4aa26ec05f0672 0x1bca232c46516d6) (w 0x213423286fd098a 0x13744658445087e 0x254003844709be 0x4ac34f44658672)) (q (w 0x21743a1870b028e 0x21423282070442 0x111421f805f0e3a 0x111c26f84dd1196) (w 0x17e19c8095000e 0x8c37382f70dc1 0x111c222805f045a 0xce426e8095000e))))))) (q (q (q (q (q (q (w 0x4bc14a40238cd6 0x25628e884480bf 0x2c7a095c54510cd 0xb4444141478bba) (w 0xbde0dd85688443 0x219a232c4ff0931 0x296c1fb44dd832e 0x1b861b389728a3b)) (q (w 0x117237ec443147d 0x10ec429445d82ca 0x1cd6089879e8e3b 0x1d8a3a1c1310f25) (w 0x9244744747800a 0x50e28681428eb3 0x23fa049c2390125 0x147c50247638472))) (q (q (w 0x1e7e21c8a2e8f27 0x12620a1c2390285 0x26b433342218442 0x213609489908f83) (w 0x352429c439033d 0x232e07c8865808e 0x8c0cf843914dd 0x10f4012869e91ff)) (q (w 0x23fc25f8a6f0d36 0x1f040118339033e 0x160c31247c18046 0x2c41a182830a72) (w 0xcac0dc87010166 0x74247fc667079a 0x1a140dc84190236 0xb3c19588ff0daa)))) (q (q (q (w 0x10663b88abf0046 0x142e28f83e10a15 0x197c0dc8ae30129 0x142c21e864f0cb6) (w 0x147c406819f157e 0x1dc43e082cf0832 0x10e454040958046 0xb3e3738023033e)) (q (w 0x25419c88c501bd 0xe4c27940958cf2 0x10660b5849681bf 0x252285c2fd0a39) (w 0x10f4379451d90da 0x29fc167819f004a 0x67e25c80230672 0x12fc5378a1b0d31))) (q (q (w 0x214c01142cf8656 0x193e3c786d88a3f 0x193c37c843d0385 0xa6c28f8863004a) (w 0x8c167832b0672 0x960cf84bb0cea 0x920cfc0510c6d 0x252012c51d1052)) (q (w 0x9633c80250582 0xd0204ac78703ad 0x1f3206fc32b01be 0x17c28341c384be) (w 0xb3e1e6878f155a 0x130433e451d848a 0x1b9c21b86ee8a3f 0x1c21b86748c9f))))) (q (q (q (q (w 0x1a16012851f0ce6 0x1a3a0c7410dad 0x147434d47c1888a 0x132419587c10daa) (w 0x1a1601280230d0a 0x943e0c62f000d 0x203621f86de8f9b 0x14743c782e506bd)) (q (w 0x26dc33e42e5879a 0x21417286708a3b 0xcac39b807f010e 0x9e4011851f0cce) (w 0xb963e68461082a 0x148c23083bd1395 0xb963e682e51053 0x1a9437d83790c85))) (q (q (w 0xcfc1c989b70dde 0xb943e6832b0e6e 0xde413c841486f3 0x19f21bcc7cd08c2) (w 0xde43384415898a 0x1ebc2544379882a 0x13ba37dc26b0326 0xde4348850d0286)) (q (w 0x50e3e684610806 0xc430c82ad0685 0xcac1e6878f06be 0x2e621bcc025000e) (w 0x81c13c81d30236 0x118419580df0686 0x77c1bc867081bf 0x10840c18a708c33)))) (q (q (q (w 0xc4122879d0a0e 0xf343c783790f06 0x9401180070656 0x4c409584ea86f3) (w 0x9143ce81b913de 0x18641bc86d70d32 0xcac06f807f010e 0x50c17287cd0806)) (q (w 0x251206fc6670046 0x10fc34e4143877a 0x37c0a187cc85cb 0x50e260862c81bf) (w 0x50e0a184c50c9d 0x94260862d000d 0x1086286891886f3 0x1972270c32b09c1))) (q (q (w 0x532275c65b086e 0x3fc1e2864100a2 0x129c18183f107d6 0x13ac04a81a9090a) (w 0x10841a0807909c2 0x193c286874114e6 0x1c195814306f2 0x50e06f80250046)) (q (w 0x1cdc06a82af0f1d 0x13aa0a6c32b01fa 0x1d04011814d16ee 0x37c1608025000e) (w 0x37c42686850286 0x50e3c384f08047 0x5d20a6c4451019 0x6a4240813f0fde)))))) (q (q (q (q (q (w 0x8dc0a1815b82b6 0x148c1958353144a 0x56a0a1c0df0046 0x50c03c809502b2) (w 0x940038353029a 0x26bc011852301be 0x8e06f80230a46 0x1a7a04ac6331205)) (q (w 0x8241c340df888e 0x111c33b414382a6 0x8c0bac00702b7 0x2944d54023804a) (w 0x8de0de81d0804b 0x2dcc0e981210c11 0xde6056835e8583 0x13b2210c3c112fd))) (q (q (w 0x283c1f744e18c1a 0x99c26e826889d7 0x126a276cb1f09bb 0x19e2306c16902be) (w 0x8c3364619897e 0x18ce0ce8b1e8c5b 0xb02320c8670581 0x9aa327c24704be)) (q (w 0x1d32319c2670c66 0x1a160908a21050a 0x219a34cc0110821 0x13b6276863302a2) (w 0x26d2319c4c90cd1 0x73a131c20704c6 0x2a8455747418376 0x2ca40578a6308d6)))) (q (q (q (w 0xccc538474d815e 0x59c0f88b168f0f 0x28c43e7817f154a 0x6e43a28a9503d6) (w 0x17c39947af815e 0x1f363d489c500bf 0x107c31987af0ccd 0xd7c12587868fdf)) (q (w 0x1e1e05789e3138a 0x83c0e9815f04d5 0xf3405787cc901b 0x214e10787ce8f9b) (w 0x6223f7c7ef0c99 0x60444c847514b2 0x8642da85430496 0xf345c58447062e))) (q (q (w 0xf3438382ce90c7 0x21b60198362859f 0x1e7247fc0b303d6 0x10ca481c9ab127a) (w 0x127c24e8149006e 0xa9a01bc3f90fb6 0x8a43ed80370012 0x111c24a400987f2)) (q (w 0x8a60888328806f 0x2532147c28f0595 0x3f413342a781fa 0x188c17788e48653) (w 0xafa219c3630e66 0x1724146449d819a 0x17260528850893f 0x1c1a428c2cd0575))))) (q (q (q (q (w 0x10cc399835f030e 0x9e422382ba8867 0xf045528033069e 0x92c35386b114e2) (w 0x8c54a89ab03d6 0x107c33c81b9015e 0x239603d808100f2 0x272c1e281590011)) (q (w 0xd8c41485f90206 0x1f3401986ab174a 0x2bc20f835314e2 0x8c35383c1025e) (w 0x2a544d581eb0496 0x1ec47281b9015e 0x9143a640098102 0x1d3612282ce82b3))) (q (q (w 0x1fbc00481590d01 0x149c4c140098c66 0xcc3d48671077a 0x6e405781eb14e2) (w 0x1ec0408a950496 0x239629384f09053 0x18cc004841f1051 0x21b43c340098fde)) (q (w 0x199a3c3c0af138a 0x1a52004c4bb0012 0x105433447ef8992 0x1304004867c882b) (w 0xf618d803c8013 0xf44414c33106bd 0x16742c8890290db 0x14e42aa808a9207)))) (q (q (q (w 0x246400a81cc9233 0x251e004864c927b 0xd7a4b9c333154d 0x25f648c8bb70666) (w 0x141c09782950f1d 0x9141e687750e0e 0x25fe04c8946852b 0x19c41db836f0695)) (q (w 0x216a4bfc97f128e 0x1f3a4c7c36f0132 0xb2a4cbc1b9127a 0xb741de89af85fa) (w 0x1d3434f49b3840e 0x22ac129826e936b 0xc345894253836a 0x8b6116866684df))) (q (q (w 0x12d437c425384a6 0x272e1e089829157 0x1be24f5c85d09e1 0x2b6c2844a058662) (w 0x269c101815d090a 0x2a942a2415d87b6 0x1882101c07b0102 0xa4c1a743db8b22)) (q (w 0x64418080ed0552 0x130428487db0402 0xedc39f848307be 0x16820c8c3210592) (w 0x34c121823f0406 0x2bc54a85fb019e 0x64433e42018372 0x8f45e8419186a6)))))))))) (q (q (q (q (q (w 0x80e0578aaf1026 0x1aba149c37109a1 0x1a12154c6b1087a 0xf141b142c98102) (w 0x1682101c0af0406 0x287433343018492 0x1be40f287068643 0x29e21efc8231082)) (q (w 0x121625a84838bf6 0x94e0e282530cd5 0xb0422e81c9116d 0x8e409641c984d6) (w 0x11764b98918825b 0x1d4440b81fd0499 0x205c256863e83fb 0x205c25686f88a13))) (q (q (w 0x1c7458484988c7f 0x234438e47db88da 0x269e503898491a3 0x8cc1e080990216) (w 0x99c0ce87ea940f 0x29d41d44a0b84d6 0x269a461c8c30753 0xa8438f49a78782)) (q (w 0xccc1b04a0f88de 0x28ae1e684ea944b 0x2cc43a8817f03f9 0x14040c3847a83fb) (w 0x28ce2568707145f 0x15ea51fc5dd0c4e 0x27d41b14a418a7e 0x292637c829b0962)))) (q (q (q (w 0xe4c253848113d5 0x14941f783ed0606 0x129e07b82748903 0x281a4f5c7210cf9) (w 0x8743344a0780ce 0x143433e421d81ee 0x81c49e82c094ab 0xf0408184f102ee)) (q (w 0x314011866b0ce6 0x6e447f8a0712e6 0x2954190867d0a1a 0x136439d866a82ef) (w 0x24f601184df0752 0x83c28381831205 0x23244cb879d048a 0x28fe1988a3e9207))) (q (q (w 0x2a2409c83db08f5 0x1c1c05981830df2 0x9143c18aad0a0e 0x5dc2448a070cd6) (w 0x16542a380b482ef 0x2924420802f0666 0x283205ac8230df2 0x2924198858f0be6)) (q (w 0x4bc42743db8df2 0x1abc41186f91082 0x21022f9c6930992 0x26406c8675014a) (w 0x276433480510992 0x2d45d1478381ee 0x199a05ac177018a 0x2d452841778ec6))))) (q (q (w 0xbde17b81ce909f 0x3d204fc09f0ccd 0x3d60dc81cf040e 0x1a02082c1051231) (w 0xa7408280f50eaa 0x314011809910d2 0xfac1c9897301ee 0x2d44278677062e)) (w 0xf5940e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(4,9335092931777203462169),(9,88859885128368867582066694),(13,140750441865376),(17,16979255381),(18,680113367083835445),(26,67103352950413652806238343),(27,544997684701659216),(29,140750441865369),(30,508963937195270151),(37,972865490711134357),(38,720660063086321797),(43,1121520012542263444),(46,17114603713),(47,69820151979125755559075862),(48,53199193175658590463164552),(51,139104395731097),(54,139103321989303),(59,7969817686545534091396),(68,8486312973522206081076),(70,3099287203109908037636),(72,7969961813278951940243),(73,16980025491),(74,1080990369707925609),(79,117108257234996),(90,626470506071708848958537973847),(109,3542193746401240399948),(111,1080963974248079414),(121,10805780496),(122,42041460283496299046971483105945714743),(129,140754468700334),(130,279805884528852588349645537286),(145,633883637278556880452310179865),(149,19647295310230786880356356),(150,139100905013300),(157,1315106070867517444),(159,132506654728328),(160,136904298733751),(161,30225543832836830037950470),(163,38386715538020300755558444),(165,139103590326425),(166,126459139006569),(167,869299194305052817),(171,220455974060076),(172,8522967767039607234585),(173,16107118697),(174,2854842513473736579290529825906295232321200153),(182,1139534413736353952),(183,12148121748),(184,9445872508401712857269),(185,562985691710447648),(186,131949516218453),(187,16980287540),(192,30239925592079),(194,563000536124137532),(197,57180443811892),(199,84122438541446),(200,5192923329040899391455642656948311),(204,980482665629869768148489871384),(205,292766964148076561),(207,10268778512),(214,140754602696857),(215,1153060609002873039),(216,1139543209829392544),(225,4538191810746502094868),(227,468425493705179204),(228,92798869805978623660165851463767483666292798952570886),(238,99517480599705),(241,4686035998007800537143),(252,4021678471983831351342),(253,4686035998007800537120),(254,787368252549707210962902712374),(256,30528586971502428029190169),(257,633902372972501819284898897945),(258,1153027620096893088),(267,2361457992901419450412),(269,4575067281746565644332),(270,1153060605780213793),(271,105565398024256),(272,20605326119331164377508251374140653612),(273,2039910),(274,468418346409467921),(275,132506252427473),(276,9335137992517187502225),(278,139101174472756),(279,391859900516605972),(280,5192923329041010022369492688732184),(282,68725651431484),(283,29139474219027),(285,16980091054),(295,4648867771589467684908),(296,6715425574331791884309),(297,9445881522748665536576),(298,1153027620096893103),(299,106115690905654),(300,136905371680792),(305,626464154967913802707998580769),(311,468429893093924934),(324,30829859164184106292781062),(327,1031444175731146949),(328,66527366406229),(329,140754200207513),(330,69820151992636554038665266),(339,508960090515578905),(340,1080990367291875392),(341,136902150922336),(352,30527775292244086690578438),(355,224306412503116),(356,468429890140708869),(359,8522967772538641825847),(364,255033179546521786635035754500),(366,77380587521266241387331744),(367,88255274563518880117104644),(368,3542193743102302847003),(369,382843355748802580),(370,1035927977974374454),(376,38387453479846891496267846),(378,140754468700221),(379,222852783929026279072388710420),(380,69826572378191),(382,9445746396616225054880),(384,14905541203348301398060),(388,1837530776884428881),(398,9334561465236040720401),(400,140754468642868),(401,123709689569425),(402,4575080794195117850661),(404,436884902144081945),(411,14351972260597132320786),(442,468427692728418312),(444,423386199231766535),(451,30225359338372845508116486),(452,14757823148216879308818),(468,4575211414528975290444),(470,1013431426489106636),(472,9445746396066469306528),(473,139103053717710),(477,139103322218702),(479,1153060609002741965),(481,1153060609002676412),(493,2515276313514286753511796560764982),(495,4685941425714630418487),(512,213861857525859),(514,140204712394816),(515,161084493742107),(522,1032246),(524,4169459613796068098093),(525,490925348289396781),(528,1153060608667197633),(537,38387527302855832113430532),(553,37783101318059662709833774),(558,232759024621528825423844130820),(559,423386199433338905),(561,1139543212782297220),(562,38387564205351728073662512),(563,37782916828106975730901013),(564,77380550699847784177467564),(576,626470506182299254052161830944),(577,2048684319705342683744764059508742),(578,2048728887662524720218100054941702),(579,4575080795294830805029),(590,3837283092687386517525),(591,14315123807345938309124),(595,1153027620231053345),(619,2535529008627396288674104045092910),(622,14905478154053499658272),(624,140754468700333),(629,4685909895568966672416),(630,14905541230836763238432),(634,34156139369251541522817057),(636,83568722632727),(644,55313042229327946379411543),(645,77380661308244735987122336),(648,53332488495121),(649,3837386691973973835783),(654,1139543212245614718),(655,1892478),(668,213856219611140),(669,391858252256043033),(670,216055242866692),(671,218254266122244),(672,563009333559468052),(673,213858904293420),(674,222652312633348),(675,3318039),(676,224851335888900),(677,486445941139333188),(678,9150233644883486449689),(680,14941970794892490752004),(681,490949539155984452),(683,2089014),(684,3252501),(685,468430992672219143),(686,3318037),(687,3350805),(688,3186967),(690,3252503),(691,572024230469156911),(692,3320765255823988736044),(693,14905541237437054328885),(694,37480242588286357860892692),(695,3219739),(697,3318043),(698,3350811),(703,3318049),(704,3350817),(706,3219749),(707,3252517),(709,3350821),(710,3186983),(712,3252519),(713,118478567708927282362368006),(715,3350823),(716,216057927548972),(717,14646976032994075500562),(718,217707194990636),(719,139100368961689),(720,222105241501740),(721,224854020571180),(726,3350833),(727,213861052039244),(728,216060075294796),(729,220458121805900),(731,4575080794195117850668),(733,3350845),(735,7423676388582859890083266424193084),(738,3350847),(739,1139534413736353945),(740,100609542119447),(741,3252549),(742,3318085),(744,3187015),(746,3252551),(747,3285319),(748,3318087),(750,222657145061452),(751,14647120165776485146642),(752,217709342736460),(753,2089062),(754,15052948535398095282194),(755,218259904036963),(756,33853465129440271045066768),(757,3318097),(758,224307217989731),(759,222108194734179),(760,17113473095),(761,58033125282922966744039478),(763,4685981958111276572727),(764,15100813376),(765,454899300049502253),(766,3318109),(769,192965498683396),(771,3318111),(772,18135842856281024290144260),(774,508963937866588197),(775,15369412756),(776,1035926876180766772),(777,1787976885586771972),(780,1499256),(785,1787980734951243780),(786,88255274473445787856699396),(789,8855464076159304409142),(790,16980279383),(791,15301812329),(792,1026920778719633462),(793,1892406),(799,572019281996005463),(800,122105234316143551899140102),(801,1837521980522930254),(803,37783101313563761207640132),(807,314467297753792344709077827590),(833,84122639433780),(834,468429890140667909),(839,14610384303066133938244),(844,3837377684772436910085),(880,1139534415213011077),(892,56631157776466),(893,633898146602046584692788396064),(894,62129185644621),(895,69827377741886),(896,51682885672982),(897,563009333223923780),(898,10268852361),(899,69825297276990),(900,382838957635182617),(901,382838957366747161),(902,1013429776953229457),(903,3689546993467687747588),(904,391843406298685460),(905,572024230469492798),(906,67624126308374),(907,51682885394454),(908,34088551882774),(909,572019281996046430),(910,4686017992406793510960),(911,495453140528439366),(912,140204712829121),(913,1153060609002873052),(914,66498004196050639363276864),(915,192970331111500),(916,3320796782121629925382),(917,508942495712141344),(918,54432134520902),(919,468429892288667684),(920,69827377872990),(921,572017632124526614),(922,132506252222647),(923,47834460618772),(924,69827377872958),(925,572024229194113079),(926,572025878461554743),(927,1148557008301686972),(928,32989308690452),(929,468430989786751023),(930,30240126828564),(931,1324114371378864147),(932,8412534999478484516884),(933,9445872508951536042172),(934,8522967772538641850423),(935,1324114369768120326),(936,572019281996005438),(937,139102718173332),(938,16980025492),(939,9297843613625530097688),(940,69826370822199),(941,1153060607593250925),(942,1139543209829433504),(943,69825498669118),(944,46733808001044),(945,16980287669),(946,572008835561537558),(947,118207768879236),(948,100615582834820),(949,572010484829126688),(950,13745371906055),(951,1153060605781213337),(952,2039934),(953,69827377725500),(954,571992890495352870),(955,84122639843460),(956,10268876934),(957,972865490711019653),(958,45633759518740),(959,201766424133708),(960,33854018585810625662386222),(961,527408701727263993170703597601),(962,4685981960860726730799),(963,38387158331941710465277956),(964,32989040255012),(965,178676679950412),(966,563007134804353069),(967,572010484829143110),(968,571992890495336480),(969,139104932864213),(970,34088551882790),(971,3984965149814021595204),(972,1080933736470323287),(973,69827377856604),(974,571992890495377446),(975,60480052568151),(976,105007051874342),(977,9445602264932790042685),(978,8855464076159572877366),(979,62128917282848),(980,4685909891719534927897),(981,38388007008284184792236081),(982,55531511914578),(983,3763527634444456501268),(984,4612068860133533720601),(985,50583374045252),(986,38385793133245025526792196),(987,2140029502323630850052),(988,414377898519330836),(989,201764276387884),(990,1026920776303419446),(991,563017029805252677),(992,125352446451797),(993,382836208453320729),(994,4685981958661636636759),(995,869299194304921745),(996,1842018978516606982),(997,125908309942436),(998,8522967772538641768473),(999,32989040254996),(1000,562985691240636436),(1001,55531511914516),(1002,508963939007643716),(1003,554002134774620228),(1004,141303956250688),(1005,60482449981279039897517304902351978540),(1006,563003285440069692),(1007,105559626096665),(1008,508960090381361177),(1009,382835108740366361),(1010,9297595910147929448473),(1011,69825297104947),(1012,58337681351875366213795860),(1013,1819489987813892140),(1014,572025879736918108),(1015,127007820775478),(1016,2361467000100808409132),(1017,314473646348514927369418973228),(1018,30240126844950),(1019,118761550749717),(1020,238708374114467845),(1021,563000534983155732),(1022,572010485164728352),(1023,37782363340203724858834988),(1024,33854018585804027250196524),(1025,563017031214342189),(1026,83018967040070),(1027,125352715100269),(1028,62128917299292),(1029,139644487065687),(1030,292763115857379348),(1031,562985691106377760),(1032,495453140528291910),(1033,4058752127208035762198),(1034,508963937195335697),(1035,572024230469492830),(1036,12953559214),(1037,495453140528439334),(1038,1153045212618424494),(1039,103366240927781),(1040,38387490413869084560539692),(1041,468430992404308006),(1042,572019281996062758),(1043,972877036053012613),(1044,51683154124822),(1045,38387564232378275183771710),(1046,140754468438125),(1047,77380144799408473029337248),(1048,563017031214735420),(1049,105011884302430),(1050,4612194982366663966756),(1051,136905372737689),(1052,463918596079673369),(1053,9445602264932722991264),(1054,6678284371163511267413),(1055,468430991934283783),(1056,56631157776406),(1057,103366240018453),(1058,1153060609002873020),(1059,56630687973398),(1060,108308875313160),(1061,508963937061052424),(1062,139104396026037),(1063,5132014194762731817257261121331232),(1064,468418896635412488),(1065,292764215905984532),(1066,544997684566949905),(1067,544992186539229222),(1068,56631627538470),(1069,1139534415280119956),(1070,139101174472878),(1071,972894627433619589),(1072,1157557610485874752),(1073,172884047884222771445816074212015100805164),(1074,17593863929873),(1075,1819489987679658030),(1076,8117526740523673059398),(1077,131400163344446),(1078,69825095983126),(1079,3136320334185749331972),(1080,508963939007627272),(1081,56826191711672146827321412),(1082,1787959290313760772),(1083,4685972948162437439538),(1084,155037179535383),(1085,4169459613798752714829),(1086,4685972947612547407904),(1087,212944427136656475319624056836),(1088,3173083187703512612868),(1089,37480722248671019093557292),(1090,47832917008403),(1091,34088551653395),(1092,572010485097603104),(1093,4501460462632102674469),(1094,45633893752854),(1095,237713202851774116047855476780),(1096,120960776315061),(1097,139102718173365),(1098,572019281996062790),(1099,34155991781788153232621605),(1100,69822679752751),(1101,508960089911697440),(1102,4685981960860727042128),(1103,12953329680),(1104,572025879736918076),(1105,4648867771589669011500),(1106,68725651243067),(1107,69827176046639),(1108,69825296998447),(1109,56631157776435),(1110,167681563672652),(1111,30239858483222),(1112,468418346409451527),(1113,68725651284027),(1114,468430992873758767),(1115,544994935452770340),(1116,468430992672809039),(1117,277313379838514087694780465161),(1118,486445941273698372),(1119,572024227247915055),(1120,9482446177196128600118),(1121,307040565540745475671861084196),(1122,15369666741),(1123,33853944789819433645621292),(1124,69825297129531),(1125,35735805788177),(1126,3837377684776531107872),(1127,544992186538844167),(1128,633901772789344742156568158256),(1129,572024229395554336),(1130,105011884277854),(1131,572025876515348512),(1132,37782953708079925550268453),(1133,4612172464368527114300),(1134,468427692124086289),(1135,972895727079120967),(1136,4686036006804967399511),(1137,468429892288651341),(1138,1139534415548391612),(1139,572024229395554366),(1140,69826370846779),(1141,9445602264933595480209),(1142,131956898398262),(1143,33853944789827131569438764),(1144,33853944789827131569438781),(1145,463922444504588313),(1146,743156068171702373),(1147,571992890025566240),(1148,314465183056012789434441646124),(1149,50583642480708),(1150,468429891281420293),(1151,423386197420032007),(1152,14295769269),(1153,172880391959544926816707036498143979126790),(1154,1026939476591673476),(1155,1824027674583752780),(1156,1783495277937418316),(1157,9482747976646218530880),(1158,4612194982366664065072),(1159,563003286044188704),(1160,563003284902903825),(1161,9297978721614351212598),(1162,3726688205987186515988),(1163,68726725247067),(1164,3099161102320341663748),(1165,126452360945775),(1166,14295670958),(1167,15053002578593220976646),(1168,572025878663061566),(1169,31435871794158843363450912),(1170,563007134804754509),(1171,3837386691975785865248),(1172,68726255427661),(1173,463906499438460975),(1174,463901001544548359),(1175,2089231806845254059076751080964100),(1176,468430992672694351),(1177,14462814868921438027822),(1178,572024227046481959),(1179,563017030878896181),(1180,279805884713302022934367354884),(1181,136905372664001),(1182,5131925037085821382817148868067383),(1183,571992890830938144),(1184,572025879736934494),(1185,4686036006804967432240),(1186,1139543212245655772),(1187,1139537711398584407),(1188,468429892288561160),(1189,1067410293070250052),(1190,62128917299232),(1191,62129319985231),(1192,140752589430967),(1193,972865490711117959),(1194,55313042283380487756718167),(1195,56631157776469),(1196,572019281391935567),(1197,1842020078028251140),(1198,28413077566733106960080900),(1199,161084493905996),(1200,4612194982366664106044),(1201,1013430876867567764),(1202,508963937061117969),(1203,9445872506202488479932),(1204,508966138433806372),(1205,563012082338471968),(1206,563000535318634528),(1207,52232909922324),(1208,75263934305763913476087968),(1209,51682885427219),(1210,37480869804610860333277262),(1211,436884899660742676),(1212,1139547609687924917),(1213,125906699329684),(1214,232759024621524321824216760324),(1215,9335092949921024442455),(1216,563009331411722260),(1217,140754468700353),(1218,139104060350652),(1219,3689610048812018343940),(1220,77379554490087314904318097),(1221,720660063086346385),(1222,136904298922177),(1223,139103322153113),(1224,139104396026020),(1225,17593863946257),(1226,4686035998007800373303),(1227,25389656068923175989297158),(1228,139102651064473),(1229,572025879736934462),(1230,311989907624873321228211896324),(1231,1153054011597390017),(1232,1139534415481462938),(1233,1139534415548391605),(1234,571992890830938160),(1235,76473413554718501531549844),(1236,571992890495352854),(1237,571992890495377430),(1238,4685864843627626668057),(1239,77379554481081215765545120),(1240,129757741613093),(1241,77380587521267341636927549),(1242,594281041038252138348533178433),(1243,1148557009375502556),(1244,13503584177088541343783),(1245,311980235037594166445973274646),(1246,1139534415213011140),(1247,117110136406169),(1248,20937105661722705870220209271324483606),(1249,1805973140476846086),(1250,423386197419933718),(1251,2089249138005804045390101610545156),(1252,4686036006804564664405),(1253,140754468643009),(1254,47834460635158),(1255,1837528577726980174),(1256,38386715538020300621275180),(1257,88859885128367218314625030),(1258,4612235519711314026566),(1259,4169428084752600719385),(1260,79171347292193),(1261,83569393803297),(1262,1139543212715376833),(1263,1842018980395655174),(1264,131956831363177),(1265,423386197889835033),(1266,2535603286540910613948541442342918),(1267,563017029805056045),(1268,77380144799410672119685280),(1269,139102516682878),(1270,563000534513369133),(1271,391858251249393671),(1272,56630687997974),(1273,121504558719036),(1274,88859885128367218314625047),(1275,490949539357368390),(1276,27204004159657838140555282),(1277,15369273453),(1278,572025879535558743),(1279,563003285574426644),(1280,126449676361750),(1281,38085295888482371839295534),(1282,56631157809239),(1284,140754468643004),(1285,14905478154053365456928),(1286,12839492372788973043793),(1287,4169432591651232735311),(1288,972865490711117957),(1289,1139534415213011092),(1290,139104395829441),(1291,544996034964398118),(1292,47833453633555),(1293,572013784035156050),(1294,140754468642997),(1295,100061396803607),(1296,454892702778163205),(1297,563000534983155748),(1298,47833453608979),(1299,56630687506451),(1300,33539064520742),(1301,572010484829118496),(1302,495453140528414807),(1303,906210496653181138927253831743),(1304,391843405828882440),(1305,110621398472192531379150926),(1306,54432000286740),(1307,1324087980348203017),(1308,423386199231766547),(1309,4649011904371877331020),(1310,4169432590551519699012),(1311,314470623664994976677317165132),(1312,158880638222340),(1313,563017029335531597),(1314,13503584176538181550119),(1315,1918569481602930360324),(1316,10847153946333620658230),(1317,468430991934488644),(1318,139652338819167),(1319,131956697145449),(1321,117110941851801),(1323,53332421533776),(1324,508963937866604583),(1326,2515298598550983041090666382344268),(1327,84023517582450822507331602),(1328,69826371084375),(1329,572017629976780822),(1330,382851053470777349),(1331,38386900045993434027507756),(1332,544991085618315332),(1333,53332622811168),(1334,29319771904421380357472300),(1335,16710942774),(1336,3763342978061292322820),(1340,2140065532221906542598),(1341,508967238012510256),(1342,572017632325853246),(1345,572013781216305199),(1346,4686022496006420889679),(1348,69824827506767),(1351,1783478785128718412),(1352,13503521126143398363185),(1354,391847256133115929),(1356,382835107062530056),(1357,14905532195049400811564),(1358,4685972946511357853718),(1359,7969952794534355206277),(1361,423386197419933721),(1362,391843405828792327),(1364,121502545084448),(1365,4685909891719199383577),(1366,572008833883758630),(1367,391851654649405465),(1369,468429893160902701),(1370,1842007985816510510),(1371,572013783833829438),(1372,436884902143983641),(1373,68726725238869),(1374,69827377856572),(1376,4686036006804967137335),(1377,257522661627091293989276532740),(1378,2576175538225075449395465706487852),(1380,495453140528382039),(1381,572010485164728400),(1382,572019281593335895),(1383,382843355748802585),(1384,972894628239057046),(1385,34156176249234388490338350),(1386,508966138500718640),(1387,55531042127892),(1388,454910297111961625),(1390,1787959290313760777),(1391,17114986961677228093904426061900455940),(1392,2089231806845364757556692634509333),(1394,247715573369307155),(1395,27204004159657834113449988),(1396,454892702778204165),(1397,222852783928994738480156295172),(1398,68723436593188),(1399,572024229798355023),(1400,454910295635566617),(1401,314465485176787228646323568644),(1402,68725584339012),(1403,68726255476821),(1404,69825901322327),(1405,25993897608793307228454916),(1407,468427692728123400),(1408,69826370871355),(1409,68726725271643),(1410,15053106176229332729888),(1411,68726724976693),(1413,1153060608667254845),(1414,27203708975711765798461486),(1415,508942496182009901),(1416,508967238012370989),(1417,468429891953074246),(1418,436895898468458528),(1419,3763397025106856566790),(1421,4612235519711716900941),(1422,57180980633668),(1423,1819524072808636460),(1424,563017029469773901),(1425,572019281995743291),(1427,139104060448961),(1430,995365344221339735),(1431,554003234286264358),(1432,4685981958661636603942),(1433,240189082819664412155060797484),(1434,4169432579004298559535),(1435,14647106637931078631428),(1436,14610114074992051601452),(1437,468430992672546863),(1438,4169432579004164341805),(1439,972894630453649558),(1440,14647097629632178044934),(1441,508963938873499696),(1442,123616465476733266517180420),(1443,52232909922372),(1444,441403896880578610),(1445,572025878461669447),(1446,572025877991931983),(1447,4575224926977527496780),(1449,1567320846489067599),(1450,68725651497020),(1451,68725584339004),(1453,563017030409134125),(1456,12953329760),(1457,572024230267854903),(1458,47834259185671),(1460,4685936904520669257750),(1465,454899300049461268),(1466,161085299392611),(1467,16980025497),(1469,441397847553171511),(1471,106115691372716),(1472,1837538475210555468),(1476,572019281391763503),(1477,69825297096763),(1480,3763586205431351590988),(1482,1783494178157273166),(1485,15101304956),(1488,1499238),(1489,835638),(1491,1010193228048634083570570797104),(1492,37480722248671019093499948),(1495,391858252256043027),(1498,563003834994483255),(1500,869299194304921649),(1506,563009333223759925),(1508,139101174136884),(1509,140204712665241),(1515,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac1c982630f9d 0x29463aa8666940f 0x21a414e8105140e 0xe4c4b980c50046) (w 0x2d433b831707d6 0x3d604c884f01ea 0xe4c434829b1745 0x19dc04c831707d6)) (q (w 0x2d605a80f5109f 0x19f207ac525133d 0x29ac03389b7127a 0xe4c1f78305016a) (w 0x21a64a6867707da 0x240a4cfc0670cd5 0x6e447f897307be 0x14761e0851c87bf))) (q (q (w 0xf7c16787070111 0x52c4cf851d048a 0x22605a80c50046 0x1d140b388630cf9) (w 0x2f2c33b81050f9e 0x25cc062802309be 0x19ac0dc88ff0112 0x4b44bd866687bf)) (q (w 0x2d401183df0d06 0xc5c0828a06825b 0x8c0dc88ff0cee 0x4b40448973018a) (w 0x1a0c528408990d2 0x1a22044c0230112 0x872082c67f0992 0x17cc392412d8a4a)))) (q (q (q (w 0x1324377421d8912 0x64c13543df8d4a 0x1fcc235820f0946 0xe1410e83df14c2) (w 0x3d408289b70752 0xc0c18283db0726 0x137c1f783ed14d6 0x52c23084030046)) (q (w 0xf0410e41058912 0x41420184df025a 0x4143c180b50112 0x2244278089016a) (w 0x2d652986ac8113 0x3d41818aa90e45 0x2cda07ac4610a4a 0x233450141058162))) (q (q (w 0x21643cf83ff0262 0x2241e689ea843b 0x87433a43858cd6 0xd4c52686730982) (w 0x12241e383cb079a 0x1544505421d8112 0x2bfc37e820713de 0xea404c89a70242)) (q (w 0xc741f880f31186 0x137c3398677062e 0xf1c1e580c50046 0x87610e83850112) (w 0x7ac121823f162d 0x60c499431d8e32 0xe163cf88590b62 0x1bea10ec21d02ed))))) (q (q (q (q (w 0x14344228393040e 0x29341efc461136e 0x2241a980f50cd6 0x2f2c33540f5843a) (w 0xadc008828c8947 0x29140f5451d857a 0x297428e835b0536 0x2a3c2d885cb0c3e)) (q (w 0xc5c1e383cb079a 0xd4c2518a4c8aa3 0xb4c2f882b68947 0x19dc2a8831707e2) (w 0x8fc2cc45f18806 0xa6c23f87190c3e 0xadc0cb819d06b6 0xb5c16984950936))) (q (q (w 0x6e41e583cd0aa2 0x8c26f85f088ff 0x22410e81b901ea 0xc5c23f83f08aa3) (w 0x3d425185510de6 0x2241e6802309be 0x3d60bb821d0806 0x2241a985571499)) (q (w 0x172c54740f581ea 0xadc169821d8a3a 0x2c4c1c2447f87e2 0x122426086750536) (w 0x216409781488947 0x7340d3811b0bc6 0x2644d382630476 0x10144ec80510782)))) (q (q (q (w 0xf3433984a30cee 0xf9c07b83c70796 0x4be0dc808901ea 0x2a3c29f81051449) (w 0x20fc15b828504fa 0x4bc0bb41498536 0x8ee1998bae825f 0x178c14d883f1232)) (q (w 0x98c3e781cd002a 0x10141e089b70cee 0xf9c07b80c50046 0x6e4097808901ea) (w 0x153c11d853c81eb 0xadc15e80110092 0x5da024c29b107e 0x155c044880b01ea))) (q (q (w 0x2260448353149a 0x80a07ac7210cd5 0x1ec2a4412f8536 0x5c1ba423b8102) (w 0x1142c78a310b62 0xa6c14b8a710272 0x52423f42638066 0x22432641498536)) (q (w 0xd7c1988a0c86eb 0x522202c3ef07da 0xa6c409847d062e 0x187c2fa84050796) (w 0x2a94538853d0a72 0x7ac040807b0486 0x2bc4bb8a9501a6 0x13dc01184df06ea)))))) (q (q (q (q (q (w 0x3d44ed80f50372 0xdec44941498112 0x13341f083530cce 0x98a0a4c1490112) (w 0xd8c1af817f0662 0x2bc4f189c512e6 0x5241a98a4d06ea 0x12c41aa842a8293)) (q (w 0x10160a4866884c7 0x5241f783db07d9 0x1a621edc4df0046 0x19d2090c7f90242) (w 0xf6e044894707b6 0x105223fc2331771 0xf6e1ed83cd0292 0x13cc224881f116d))) (q (q (w 0xf6e3b183da8947 0xdd41ed80fd01e9 0x8cc3ae86768a9f 0xf6c07e866b01ee) (w 0x95c3e3455186ea 0x8cc28482578c96 0x170401789c28aaf 0x7f459887331152)) (q (w 0x14dc1e0846d11a2 0x154424485570d6e 0x5241f084cd0a9e 0xf6c07d80fd01ee) (w 0x95a0fec40506ea 0xf3407a86b70466 0x7f433a425781ee 0x524044894704ae)))) (q (q (q (w 0xdd41ed80fb01fa 0x52621f80898ec6 0x6d452684810ce9 0x524390867706a6) (w 0x95e223808883fb 0x13ac49e41fd83fa 0x1adc1e68a6b07da 0x7f435786930982)) (q (w 0x10dc33941fd8292 0x7f404483df06eb 0xf6e044843b0cee 0x19da1efc9e10111) (w 0xf6c2f1425784ae 0x6e414a867c87b7 0xf6c044814d0c62 0x81c4c2429583fa))) (q (q (w 0xd72202c1b9039a 0xfbc53582b1147e 0x101435283cd1456 0xa5423084170236) (w 0x12240a483db0112 0x1a443a68688852b 0xf6c0fe82950cfe 0x26d437942958292)) (q (w 0xf6c0fe8089088e 0x94a0fec29507be 0x2d432d42538a1a 0x1d8c0fe40b5909a) (w 0x1abc21b86ac83fb 0xac60a68088852b 0x118433585250841 0x52433a42b18562))))) (q (q (q (q (w 0xf7e317808887b7 0x9da05ac4450169 0x8c60da85250462 0x46c11884050d01) (w 0xf7c2018461082e 0x7f405a80f706a6 0x1a4a05ac2b10112 0x2d60fe80b5025a)) (q (w 0x94c33e87cd0cd1 0xac405a80c50012 0x23fc4b989028013 0x6e44db86ef079a) (w 0x10fc01186890782 0x2240fe80fd029a 0x52c32e40b58012 0x53417280b50292))) (q (q (w 0x7f400480fd0112 0x10143a686908113 0x130423084170236 0x224004866907be) (w 0x1bba004c2570ec6 0x13241ed4089887e 0x256c2e740098012 0x4b60048670816b)) (q (w 0x80a0a4c3b71305 0x149c0a4414b8c22 0x6f429e4149825a 0x13f409b84b70b1e) (w 0x52433541fd9676 0x80e44688468293 0x16742a281051259 0x4b2118c23f0fd6)))) (q (q (q (w 0x148c50e4253931e 0x94e129864c84af 0x19ca158c15f0e39 0x2da455743db8f32) (w 0x120a1efc0af048a 0x1c7c28082a3095e 0x101612382411036 0xd8c1ae88cf0909)) (q (w 0x2045b944178852 0x98c15181fd14f2 0xffc27f881b0e3e 0x1eda0fec2470482) (w 0x11e42fd88cf0152 0x141c46487e70eca 0x24ba131c7e715d2 0x6e42fd8a270592))) (q (q (w 0x1a42164c2530292 0xb240a5c2570296 0x2cec0968523047e 0x10540a4825307fe) (w 0x148c54a814a8593 0x10541648253025a 0xb2c0ae84148297 0xefc39f84e10d0e)) (q (w 0x6440a586e704ae 0x94c0968523076e 0xccc2fd87b48297 0x7220aec35f0e2e) (w 0x31c20888b705aa 0x2c7c4338641023e 0x2a41ac8545096e 0x105c21782a302ba))))))) (q (q (q (q (q (q (w 0xffc1ef840509f6 0x193a0aec2470482 0x57400081210102 0x12241ff83df03fa) (w 0x57611486368243 0x5720c8c2f504cd 0x98c1e2819101f2 0x137c0908523076e)) (q (w 0x57602288fc8243 0x52c09085230641 0x19cc1298149025a 0x2042a2412186ea) (w 0x17ec0e787eb00f6 0x20fc10081b904be 0x2b415183628297 0x7261998a388323))) (q (q (w 0xf0411c80a10945 0xa6c5138ac283fb 0x48404a814a8403 0x4ba0a4c14904a6) (w 0x7f4348412f8a1e 0x94c0968149025e 0x4be20a8121012a 0x4bc20a80af0405)) (q (w 0x204a097c67304a6 0x4ba0a4c0ad0546 0x2512090c12107b6 0x794218412f876e) (w 0x115438e414b9026 0x29e42c7819d0b62 0x171c35841fd826e 0x97c38842578d16)))) (q (q (q (w 0x19f2131ca950f9e 0x13fc40940f581ea 0x2bc54a82a39082 0x11415e42c98536) (w 0x163c2d8853d061e 0x12ac281817f026e 0x5245308a2d0862 0xb2433b846d05f2)) (q (w 0x4bc14d8a2701ea 0xa8c55740f5825a 0x268c33342a3815e 0x3d409683b70cd6) (w 0x4bc4f0812104a6 0x267207ac121025a 0x204c040833105e6 0x98c41f853b1082))) (q (q (w 0x98e513829b015e 0x10520a1c1bb0285 0x94c07a800904c6 0x9fc02282ba84c7) (w 0x185412e87da8593 0x9760a18543070e 0x674107841b0e39 0x12cc255871304ba)) (q (w 0x11b40a181fd085a 0x18940fa840684bb 0x6f403d8075039e 0x8843c243598006) (w 0x88612e8151032e 0x1ccc150835506b2 0x5244d684031026 0x88212ec46d14c2))))) (q (q (q (q (w 0x8862368a610542 0x1c4c1e9824703f9 0x10c421584ab0e36 0x97405481430442) (w 0x19dc236814914c2 0x100c26f8263135a 0x3d4090812d025e 0xb2429e40a984a6)) (q (w 0xbcc1eb8a3b0c02 0x14ec40983630662 0x289c14d80af107e 0x4a6094866681eb) (w 0x4bc4f080a902ed 0x2a633a8121025a 0x26054800912fd 0x2600480a10eaa))) (q (q (w 0x1ac2054c0691231 0x4861e686af0c7e 0x4b60d185430b49 0x4be26d82490a09) (w 0x7740d380610289 0x1440848053024e 0x50e1ce84e880c3 0xd020d3c11312e1)) (q (w 0x20429f41dd8efa 0x886224893683fb 0x94e29f8b951231 0x97649882e90e59) (w 0x206a131c0ff07dd 0x63441d42c98262 0x268407584f0831b 0xd66011866e81d7)))) (q (q (q (w 0x3ae1d783f701d6 0xebc42d80e90721 0x3ac1d783f70cda 0x1140dc8afa81d3) (w 0x33c06a81cf0052 0xdd6004866c81d7 0x19b21c8c0f90c6d 0xefe01186790f26)) (q (w 0x22f21ebc02306e9 0xf744c443db8502 0x149c0d9876e87bf 0x149c0d2876e880b) (w 0x3a61ec80e8880f 0x149c1b5885d05b9 0x3a420382cb022e 0x2152203c36b0a4e))) (q (q (w 0x1c6431d869f105a 0x19e411e8365014a 0x95c42a86388823 0x1b412d84110d1a) (w 0x9c4202816d097a 0x112441782770326 0x45c1fd82fb09de 0x149c1b5840707ba)) (q (w 0x6340a2419390ba 0x13c5088021034a 0x30405e800b0326 0xf741fd82fb06ca) (w 0x149c1b58117080e 0xf3c23985068043 0x63621e8a4a8183 0x64e069800d019d)))))) (q (q (q (q (q (w 0x95e4b688b30b39 0xb1a17dc45d12f9 0x444374365872e 0x3541a283410052) (w 0xb421743fb819e 0x101646780d30056 0x9a2203c0a112c5 0xac3db4411915e)) (q (w 0x7b40c980d3037e 0x1046443841103d2 0x105634b80230d29 0x21ea20bc0070d51) (w 0xf3431f43138626 0x44c40c82708843 0x12bc110841c88ab 0x8440e981cf0236))) (q (q (w 0x8c00486ba8443 0x117610881cc883b 0xd720b7c16f0ccd 0x71a240c3310702) (w 0x124c28e41c785a6 0xb5c06d44838896 0x128e39383d4890b 0x13864988299056d)) (q (w 0x6e403f808710fd 0x13be176856889d7 0x10c2278c07f1681 0xd0227dc135053e) (w 0xd3a27ec07f065e 0x143603c80cd1092 0x143e2cc85a70341 0x153e13d84510e05)))) (q (q (q (w 0xd422a8c397122d 0xee420343518772 0x9143d589a4880f 0xf441bc455789a6) (w 0x1ec1d185450662 0xde62fe8081010a 0x153a206c75b0819 0x20c2a2454f8742)) (q (w 0x47c5eb45c780fa 0x236a2f8c803042a 0xa0456b84130396 0xcc4581835c8be7) (w 0xc5c1e383ea8c23 0xd461b783508c73 0x1cc2325c4ad06c1 0x14f2327cb4308e6))) (q (q (w 0x2cec491467f80f6 0xe7437b468187fe 0x1a1e397833e8d07 0x806022803f0401) (w 0xc34344c39f07e1 0x1a361e583628d17 0x1a4601f802f01a5 0x27a20fec07b03f9)) (q (w 0x59413543b5876a 0x2ac069469982d6 0x6e422e46fb807e 0x1c0e4dd81e888bb) (w 0x103238dc2cd0519 0x2b3c1a182070962 0x1c961838974881b 0xd42393c0990695))))) (q (q (q (q (w 0x57c0e943518132 0xee41a5472d82c2 0xff41ec82268e5f 0xed41d643f787ee) (w 0xeb61b383f7105e 0x113c38e815f12d1 0x11401f853e876b 0x113e28c81ac87ef)) (q (w 0x24b228cc46d1055 0x1c545b1473f8ab6 0x1d560198a788e2b 0x23aa3adc7d70a09) (w 0x28bc282475d836e 0x140417782b68ec7 0x9aa3b2c3cf060a 0xb4152476f81fa))) (q (q (w 0xfaa3bec2b7057e 0x24fa3c1c3cf060a 0x27442f478581fa 0x4540db8064813b) (w 0x6de0b38412822b 0x932209cb3b0a05 0x61c5c585690426 0x170c26985050e62)) (q (w 0x58413445c38bba 0x91420887850f33 0x3ec4c947ab81fa 0x10460b084108f6b) (w 0x17823e3c11107e9 0x10143db47cd87ee 0x2b5a3dbc3ff116a 0x1f6e140844b0a96)))) (q (q (q (w 0x97233fc0810cfd 0x3c3a2425d85ce 0x27d23f9c7f90102 0x1fe61b1835d0962) (w 0xe961d582c30749 0xeae32a80230cad 0x123417983810f01 0x994282850302fa)) (q (w 0x1dcc269893705ae 0x7c40fc480b8422 0x206608c83de83f3 0x139c2df82d70efd) (w 0x13a41c084d30ee6 0x1ce437f82f309a6 0x215c4dc871e8b7f 0x207e06382668eff))) (q (q (w 0xfb41f7839714d9 0x1d3c0f5482b94d6 0x22643dd482d83d2 0x9fc2a947bb9522) (w 0x16840e385450f36 0x139a13fc4791042 0x154e109826502ca 0x6fc5da842503cd)) (q (w 0x80c1e8827f06ae 0x20fc14d86ff110a 0x1be4198827e8407 0x80c12484ff12e6) (w 0xada101c29b107e 0xbe4175845b050a 0xb444fb427f8bba 0x14fa142c1c70f36)))))))) (q (q (q (q (q (q (q (w 0x15a413f82eb1162 0xd8c1ae83310666 0x1674533861d0e62 0x1cc213fc5a10b46) (w 0x109637f8357830e 0x2522114c3bd0451 0x10f43e2482f888a 0x1a3614b868c8f8b)) (q (w 0x8da343c2810d0d 0x1244241423780f6 0x101621b84048907 0x1eda206c0850819) (w 0x10fc3764491886e 0x288c22489b08f6f 0x84413c833d178a 0x2116011867a9077))) (q (q (w 0x19d2347c53f0d1d 0x1bc2148c4c10522 0x2e4425b44c1888e 0x213626486a49093) (w 0x18743cd89e708b5 0x21c03f89df04a6 0x1c4394461d89a6 0xab41cc89cd1092)) (q (w 0x2c8419587370682 0x1d8a038c007088a 0x1cde31482c707a2 0x21261958b650c65) (w 0xcac5a684d300e1 0x1c43e4873680e3 0x2c841958b4d083e 0x21240ba848909a6)))) (q (q (q (w 0x20c03e868e909f 0x14ec1178297055a 0xcac42784c90d4a 0x1f64248291000e) (w 0x199a117c2910cf9 0xce446280710c3a 0x2d34201841f0912 0x1f42698b210656)) (q (w 0x8bc0ba87c11092 0x1f65c0873680e3 0x19d401180710cf5 0x1e22038c007087e) (w 0x8be10a8abd02d2 0x17d422983a30f35 0xe0427442918b5e 0x8c35e429789aa))) (q (q (w 0x34c05587c8855b 0xc3458a44d581aa 0x15243e48ae48beb 0x187626a8045007e) (w 0x1a3e0f981f103d1 0xff239bc52312cd 0xec61d883df0e1a 0xf7e01180090d7d)) (q (w 0x128a386c4cb0d39 0xbb45a5484992de 0xbac1748730909f 0x5fc0c3843085d3) (w 0xaf438d82ba85d7 0x215621487328e37 0x8c20a7c1b3029d 0xcbc39442319256))))) (q (q (q (q (w 0x1ca61a28341065a 0xfc242bc7f30255 0xa945488309038e 0x165c2d885d90c52) (w 0x239c09c858f0b2a 0x86c0fb8a291602 0x215c0b0875f1556 0x1e4444c87ab0156)) (q (w 0x3f43c28245110e 0xe7c27247ab883e 0x239c3dd856908a6 0x1eac26987390416) (w 0x9143af8899083e 0x1e1407e879102c2 0xb5c43747ab8cea 0x1eee140834515ae))) (q (q (w 0xe661cc83a10bd1 0x1a221d0c7c9123d 0xf2c1e382c70612 0x2acc55e4689960a) (w 0xf34212485788b2 0xfdc42882bc90b7 0x11f430f86210b62 0x21462e385a088fb)) (q (w 0x2af230ec61d058d 0x7e4274485d8d32 0xfba0fcc4d30f36 0xb44272485f860a) (w 0x150a168c39f07d6 0x11415f48638486 0x1db6055876c90d3 0x139a3e3c3b90f8d)))) (q (q (q (w 0x13d6187845109ea 0x125424c81650a1d 0x2bc54e8aa28a1f 0x21fe437834290f7) (w 0x1efa0b6c16d0ccd 0x2433d47bf85a6 0x224e053892e911b 0x136c0df824903fd)) (q (w 0x22141218b389167 0x16242c3855d0116 0xbea2aec015024a 0x2415648c391fe) (w 0x23163df8568855b 0x2346383895913a1 0x11a246dc4290f51 0xb444e8446988d6))) (q (q (w 0x11ae269822f0dfe 0x11e409887430311 0x21d2475c24b0302 0x22640c448fd8fe6) (w 0x2401186c09207 0x229610688a4922f 0x7a4347817f0649 0x5fc16c491f83d6)) (q (w 0xb660dc871903d6 0x1ee204ac4c90129 0x1c43364923810a 0x24c639a8676925b) (w 0x199a499cb070ad1 0x43c00d49019202 0x43e0b481d28037 0x1b3249ec215157a)))))) (q (q (q (q (q (w 0xe7c56243df87be 0x25160408aea927f 0xe1a4a4c2090e11 0x13b24acc1cf00f6) (w 0x9443a4495b920e 0x94634d87bd0a96 0x168a193c32707f9 0x12f4337454b8426)) (q (w 0x1f9601187e48e93 0x1ec601187b10cf5 0x259e01189ff0cf5 0x191a414c3c71051) (w 0x8fc0b946478896 0x2cc14e836282e7 0x25c61cb83ea92d3 0x13aa499c8031265))) (q (q (w 0x1e740e88975805e 0x25ee0dc82451356 0x79a4bec3590cf5 0x25d60dc81e912ea) (w 0x191c3ed833b0be5 0x199a19dc4430896 0xe743f645f390e6 0x75e0eb866690e7)) (q (w 0x25fe1f783810751 0xc9a4c2c0af0cdd 0x4441d843278222 0x262626c84a28763) (w 0x263e35380230d51 0x1f6c41a82071085 0x110e221828112c2 0x114a322c3190c89)))) (q (q (q (w 0x21433647db88e6 0xc8c1dd83fc906b 0x4ba191c1191032 0xfdc06943fd9212) (w 0x127e2d7849e9033 0x142a2d7c52d0ce1 0x106c2734327864e 0x9e4110441b842a)) (q (w 0x142e11f88628443 0xd22421c22b0ccd 0x114428e428f851e 0x1c2c33343498896) (w 0x2cd2115c2070456 0x2040684863915e 0x4d442848af808a 0x36c3f648518262))) (q (q (w 0xf4c125829092c3 0x1cc439c87591636 0x1f8a148c4d314c2 0x21425984b1122a) (w 0x11d44548498922b 0x35456e80ce9327 0x50c478879a933b 0xf24269839d050a)) (q (w 0x217458f48f1879e 0x1c56122871490bb 0x199a203c4070ccd 0x289c3e640a18142) (w 0x217e1e5885e8f9b 0x1fea04bc0970ccd 0x203417b499f8422 0xbde133826b02f6))))) (q (q (q (q (w 0x2bca4d0c39707d9 0x268e14283631432 0x26c623a88a70931 0x8340dd88a112b1) (w 0x1d24dac4d31006 0xd540de807b01ce 0x188c29f857307a2 0x26c44da859d0b42)) (q (w 0x134c40189a30566 0x39e22382f9007e 0xa8a1aac46504d1 0x1e3a151c29b087e) (w 0x119653e87070852 0x2f5a2b9c1690e39 0x1a64135893702be 0xc3c15f4623841e))) (q (q (w 0x75433347078f7e 0x7660ec866683ab 0x199a0edc1db0ccd 0x28c333409b8136) (w 0x49e09386668147 0x199a11cc2390ccd 0x5c4333471d904e 0x183e307866682e3)) (q (w 0x199a413c91d0ccd 0x20f433340918122 0x24765bb8666907b 0x199a4bcc9790ccd) (w 0x167c33347cb8f96 0x24e04986668b3f 0x251a030c0610ccd 0x26fc3334947838a)))) (q (q (q (w 0x7160e282509347 0x199a128c4430ccd 0x1d8451044439122 0x12d43f1428b8516) (w 0x199e008800f0686 0x1d8636184bb0d7d 0x140c37f82f30945 0x229c58647e389a6)) (q (w 0x2a1424b8b0303e2 0x2c6c3988739157a 0xb744d7449789a6 0xd6433642dd8a4e) (w 0x1d8401186cc9123 0x15a41438646935f 0x191e2258abb0ffe 0x1cba147c367051d))) (q (q (w 0x82c2a5472f86de 0x271402f83628a97 0xa464fe829080bf 0x1ce2316c62d0d71) (w 0x118c4de49b793a2 0x1782231c7370dc2 0x204063853f14d6 0x19a4036866a8dc3)) (q (w 0x91c125867b0ce2 0x24dc16b845a8e6f 0x20aa4dcc21109d2 0x234c2b449bb920e) (w 0x10e621c83da937f 0x267c108883b0fb9 0x61c3ca483b873a 0x25c07041878306))))))) (q (q (q (q (q (q (w 0x21be4378ad89387 0x1a5a4e6c4af09cd 0x1e1a4c2ca1f130a 0x2bc55187a910aa) (w 0x21560408787879a 0x11bc150881106b9 0xf34399435d8796 0x204642e82668e67)) (q (w 0x17141af80af0499 0x1f63c0807d0662 0x98a42ec02d0a91 0x235c4df42638632) (w 0x9ac1cf839702ca 0x1dcc49b80fd117e 0x26820b2c4d30422 0xd5c3af49a18792))) (q (q (w 0x186c4778543120e 0x138c22d87830c2a 0x116e104874086af 0xb440f8816b06ad) (w 0x1bfc0a1839d0f36 0x1ffc5aa435789a6 0x88456746158ad2 0x2e22110c211010a)) (q (w 0x57c3c4461b848e 0xde18b8036937f 0x1df24f4c08512e9 0x296459749eb8ba6) (w 0x99a4f7c46d1362 0x2a6c52347998f32 0xcbc00680cd0a8a 0xc3452185f5057e)))) (q (q (q (w 0x5ac39488ef04f6 0x50c478879b053e 0x10fc1e483cf073a 0x5e4597414389a6) (w 0x9c3944179914e 0xcb413d895e804f 0xd041a28019024a 0x1c62478c0851246)) (q (w 0x27b24afc795005e 0x13c439449f5895e 0xd1416683fa89e3 0x27de4ca884487f7) (w 0x1c924f5c5b113d5 0x1d942f04725862e 0xa2e043828a8ecb 0x252e255894b09e5))) (q (q (w 0x20ba0b5c16b036d 0x18b20dbc2bf05ce 0xbf2173c3590012 0xbf61db85270226) (w 0xd6617e836d0cf1 0xd64316c0090cdd 0xf217ec2fd06ce 0x8444843598066)) (q (w 0x2c9a4ffc2fd0043 0x130c1d54a078892 0xf6a506c2fd13fe 0xc0c44e43db940e) (w 0x6bc1fc84490cbe 0x196c1de8113164e 0xeac1ee852707b6 0xbf432a8a0d0cca))))) (q (q (q (q (w 0x131c32e41af93fe 0x27fc1d581af07b7 0x10fc1ed41af85fa 0xbf44ff83ab035e) (w 0xeac25e8660835f 0xbf401081af05fa 0x6be17e866c8043 0x2e6c04282f5039d)) (q (w 0x149c01081b909be 0xebc4c14021835e 0x285401085270596 0x841dd88e4835f) (w 0x2433c40218466 0x8b408982dc85eb 0xb7629380e90042 0xb720edc12703b5))) (q (q (w 0x44c0b642dd877a 0xb9c1df40218042 0x257c58b416d8cde 0xbf64af8a7085cf) (w 0x6e400280690639 0xeae1998846863b 0x1e520f2c23103ca 0x2112118c24b126a)) (q (w 0xf4c17841e383c6 0x13a2178c2e908ee 0x3442e43af8fee 0x202a1ddc2bf056e) (w 0x2ac29c43bf848a 0xac41643f9814e 0x16341fc87f51532 0xc02015c2df0b06)))) (q (q (q (w 0x1a52180c24b045e 0x2c1c2d044e99226 0x1b1c01186d28b1b 0x20b60dc802a8fef) (w 0x1a5a42ec0311101 0x1292472c02100da 0x13c3b444a590d6 0x152c45388f6809f)) (q (w 0x26842ee82c71022 0x204626980ff1222 0x9da04dc09b03b5 0x19120d5c52f0356) (w 0x88c33c41db862e 0x21ae49686788c8b 0x254c070801d0015 0x1b9c0f1869a803b))) (q (q (w 0x10843b048f78daa 0x25c42181d69227 0x6b628b81ac926b 0x1be201dc03b0cd1) (w 0x96c4e4890b149a 0x6b401d832b06a6 0x286c37445178976 0xcac25d85170de6)) (q (w 0x16bc01d852b035a 0x78c33e403b8076 0x1d24155803b035a 0xec42287488077) (w 0x19ec29082928077 0x19b20d6c03b0cda 0xf343a4403b8076 0x6b60d689410556)))))) (q (q (q (q (q (w 0x88a155c3af0f9d 0xdc449d41ad835a 0xee0d686770076 0x1dc20d6c0990e5d) (w 0x7c4474403b8076 0x145e1798800875f 0x16be25787e716c6 0x2272397c7370acd)) (q (w 0x54054474988a2 0x23a638c895f0153 0x19ba030c0610015 0x276c338486b90d6) (w 0x19b4038866e9217 0x19bc317818a92a7 0x15c30786790cda 0x25c06e836b06de))) (q (q (w 0x1c74005405781ee 0x15c05f80bb01ae 0x30c4a9405781ee 0x15c070836f01b2) (w 0xdcc33c809701ee 0x3dc04b805701c2 0x35e4ec867080af 0x15c05f80bb00c2)) (q (w 0x25c4c580d680c3 0x15e030805701ee 0x19ec0bb84cb1121 0xbc424080da80c3) (w 0x1dcc55e829b05ae 0x2840eb82070177 0x19d433780710cda 0x19f403084c90996)))) (q (q (q (w 0x15c48583e1098a 0xb0c1ea40578c32 0xf741e182ca80c3 0x2fe114852307b2) (w 0x132c33783d70c31 0x132c33740d78cf6 0x1a5c00484148317 0x39e02280e68453)) (q (w 0x156c06842cb86b6 0x9ec2f0872907ee 0xd144b7894f065e 0xd6e2238a350682) (w 0xf0e4ba895f0e51 0x10e220ac57f020d 0xa0420644398f76 0x183e49a864c881b))) (q (q (w 0x283a38ec3df135d 0x4240264729886a 0x4260fd8844809b 0x21120fdc90f1089) (w 0x11e416447bb90e6 0xc8e07483228593 0x2882088c111064d 0x5f40bc4327810e)) (q (w 0x5f623a87da82f3 0xe623bfc4370efd 0x134c45f4399873a 0x6de22281b68fb7) (w 0x120a150c2a105e1 0x10fc10142f188a2 0x120e04186668407 0x1012275c08509d5))))) (q (q (q (q (w 0x1c148440587fe 0x9a420882668523 0x104e23c84128823 0x1a1c3ee81cb0fa5) (w 0x1c5a0e5c281073a 0x199e0e78609015a 0x16ba096c8a70259 0x7a40f681bf0306)) (q (w 0x1a0429f82568b5f 0x2d143144257880a 0xa6c1c2877f0662 0xbbc03e4687944e) (w 0x27f43d482d1025e 0xf344ca892110b6 0x2d6c2d7407d89a6 0xbbe269824516c6))) (q (q (w 0xd8c4f1829b0e9d 0x17842c88969138a 0x29c21b1c0af10da 0x16be019829b115e) (w 0x247a38bc2990871 0xf3c321474f87f2 0x1c7a3bfc3f107de 0xec35747a988ee)) (q (w 0x4923eec4bb0cba 0x150c05b85830006 0x219c104820f0a8e 0x7a409a81cf03a2) (w 0x2de0dc81e713d2 0x17842e783070a39 0x11401f83f70a92 0x14ec21387f4826b)))) (q (q (q (w 0x21aa0f3c4b1015e 0x114456a44278a5a 0x17fc2d283a30342 0x19f21d1c5a30a86) (w 0x39c10b451b8a36 0x2af424d868f02c2 0x36c228830f0e0e 0xa4423a847309a6)) (q (w 0x1a3c0be40e790da 0x21b407387730f36 0x56c33d86770522 0xf8412d851b0cd2) (w 0x19bc19c85270a5e 0x14b433c8427130a 0x5f6296867881cf 0x85e03881ad0cd9))) (q (q (w 0x5f4073864d0cde 0x38400f876881cf 0x45c1a88099167e 0x19bc496801f86de) (w 0x8344f2409981ce 0x52458d827f0966 0xa6c3e28803092e 0x134c150846d1282)) (q (w 0x193433d8677144e 0x19da0a4c41f13c2 0xbaa0bec7391236 0x14bc0a487390536) (w 0x11b4337827f8a4e 0x26428d867b13c2 0xa4633a852f0a4e 0x1ba40a4847904fd))))))))) (q (q (q (q (q (q (q (q (w 0x278433d82910d9e 0x146c04c85270a5e 0x52600089b48133 0x36c2f78331096d) (w 0x2284333845106f2 0x6ec58387730292 0x109437f87f1041a 0x1c1a13fc4d31006)) (q (w 0xa4626982850596 0x299c57681490249 0x29344b084d31006 0x162c27b817506a6) (w 0xf5c33d8291058e 0xbe4244815b0c9a 0x132404c42cb87a2 0x18dc08c81b304ea))) (q (q (w 0x26c4334823d0636 0x19ac16582310ace 0xa4433885dd0ad6 0x13dc1a983d1149a) (w 0x134c326848902b6 0x26617c83d70cf6 0x200c4ae81490ad1 0x11c1d1411989a6)) (q (w 0x1c1c2728b07126e 0xbe408c845105a2 0x46621284d31006 0x74c2458019057d) (w 0x14fc10889370102 0x200c2ce87f107ee 0x9fc24589708293 0x2b40a488c9160e)))) (q (q (q (w 0x464161886d06c6 0x1cc421286ff0392 0x134c17c80990c7e 0xf5c0ad864d0cf6) (w 0x195204cc48902ea 0x1c7208cc6630012 0x5261a989470012 0xf34566839708d5)) (q (w 0x19ec33482170ce2 0x26617c809907ae 0x5f20bac6750992 0xa6c40984310b92) (w 0x107c24483d70cf6 0x2640ba843b08da 0x5d600a81248133 0x8340dd8aed039e))) (q (q (w 0x2c3a0bec5850b32 0xc4068427f841e 0x49c4d14291805a 0x1d4446f85188587) (w 0x1de54f80768597 0x17a2025c04b01b9 0x155c2df40dd859a 0x5c3a242cd848a)) (q (w 0x2c1c12740178032 0x1d0217cc44b0be2 0xbb41af4351841a 0x7840f2435f86c2) (w 0x91c23c873883c3 0x1403d860883cb 0xd8e51383f686c3 0x1c7c3988b3b09dd))))) (q (q (q (q (w 0x134c1ff88210a06 0x116408f840e8747 0x6461e68190881f 0x1d12213c2830e1d) (w 0x1a520a2c1450236 0x10c6353802100da 0x1a6c2248b0b15e1 0x7163288723038a)) (q (w 0x57415e825d0d0d 0x10fc14d8201124a 0x151426e420187fe 0x11ae25986248877) (w 0x1a5a20bc4170d4d 0x10e2245c695000e 0xffc140828b09c2 0x6e4495828b816e))) (q (q (w 0xcf41dd443993d2 0x58459e407f80fe 0xcb439282be89bb 0x1d141a28343001e) (w 0x19ba270c087002e 0x221c21d44e58986 0xb7c3a785828877 0x4942c3861685bf)) (q (w 0x146e406889289df 0xea41c1c3831691 0x1c427243a98372 0x5b60b6867a8a3b) (w 0x26722abc4cb0cd1 0x1bec3f5859d0b8e 0x7b22b3c24304be 0x19b22e4c0c710a2)))) (q (q (q (w 0x13bc4dc451d8a3a 0x17a60c18a7889df 0x1f0c38581b905bd 0x17be021884a85bf) (w 0x1d122f8c7350d45 0x5c438800f001a 0x3e085877a801b 0x63415e87bf0f99)) (q (w 0x63614d831706ba 0x2b7a30bc8fd019d 0x1dbc3e7823f033a 0x1fcc39581b90652) (w 0xf944f6466781fa 0x115c5e246878c46 0x157434388c28d1f 0x1f4422e80150372))) (q (q (w 0x1a1e1438a3c8abb 0x1152387c10d1385 0x6960898275034a 0x1d141a88215130d) (w 0x111c20b42758f9e 0xc5c49c44178d62 0xa0419d4455801a 0x112c00b802a8677)) (q (w 0xe740428541068a 0x150636786570372 0x9a238ec4470cbd 0x177426a87eb00b6) (w 0xc5407e830b058e 0xc2e448867a80b7 0x155218ac6310915 0x5404588e90a16)))))) (q (q (q (q (q (w 0xc762ae811f063a 0x14fa14ec29d0079 0x2532245c5910e8e 0x2432285c68b151e) (w 0x16240b381250332 0x15143a287cf06a2 0x9d217dc97305f6 0x1c64045886305f2)) (q (w 0x15642c881050e8e 0x15562ad888085f3 0x16722acc4dd1145 0x18c627e853f114a) (w 0x1c7e0e0832f096d 0x7060e0806903d5 0x1c9635689350cb5 0x25da3a0c8e908b9))) (q (q (w 0x3f40dc892b0a36 0x1d1e02388ba8a37 0x146a3a0c7410fa1 0x3f43f987cf0412) (w 0x1e544af84548a37 0x36c26b474f910e 0x1dee1fb82ba89af 0x1fd23e2c97f07e1)) (q (w 0x23bc58347cd90ea 0x218c127484b82a6 0x157e2af85ce849f 0x15a22e7c3690e4d) (w 0x11b44f787591622 0xf3c33686751136 0x1c9e4a683170cfa 0x21463cd89e711dd)))) (q (q (q (w 0x155a431c4c30cf9 0xfc44a683810e4e 0x1c9e26384c3062e 0x99c13481791569) (w 0x19da435c80d163e 0x49411b47278e4e 0xfc26e83f710de 0x3ac484858b0906)) (q (w 0x21444d877f01aa 0x1dfe4a683cf062e 0x161c1fb813b046d 0x120c1e7890910de) (w 0xad443f413b807e 0x120e1f78305056b 0x65431284af0259 0x219c141828104d2))) (q (q (w 0xbdc3be8b1f0412 0xb1c03f886b101a 0x6561f885f51112 0x19ac17bc0670cf5) (w 0x161c2ea819510d7 0x12241a98909120e 0xfc41ce83cf0bea 0x203409287b8832b)) (q (w 0x30c06c47b98fa6 0x21fe12283c290e7 0x67c07988730cd1 0xd4c3dc807910fe) (w 0x13c400085870632 0xf8c1e785f51212 0x214417b44f1832a 0x12243e98341095a))))) (q (q (q (q (w 0x14c08a42f7879e 0x3cc06c86370ece 0x19ac17b8079033e 0xc0c2fa888909e2) (w 0x19340ca831907c6 0x9a2079c8630e4e 0x177447c8b1f1152 0x1d8c14f8512832b)) (q (w 0x57c0e684af0966 0x203413589df067a 0xb1c1f68195041e 0xfbc18285dd0c4e) (w 0x1f3a0cac5f51112 0x23020cfc745064a 0x9dc01c8b7f028a 0x23c078800b029e))) (q (q (w 0x1543b380d900f2 0x14408a806300a6 0x6d408580670c92 0xc0c335800b8912) (w 0xa043ad403987de 0x1d74224865b047a 0x149411989dd0e96 0xe432986350cc6)) (q (w 0xc141c98399032a 0x3cc1f783ed0632 0xe643187270912 0x15646b88110259) (w 0x18e29f80690c49 0x3aa01cc0390cd9 0x3542fa83530276 0xfc4318483010a)))) (q (q (q (w 0x2142fa80d5008a 0x214201cc0390cda 0xf241e784d30396 0x1e4013877880cf) (w 0x3640298766811f 0x1343bb887280a7 0xa243e7404d80a2 0x141c4f48439030e)) (q (w 0x25ec3ce8245005e 0x155c46481b91352 0x9a06cc35307ca 0x30c439804d00f2) (w 0x21fc31b866900a2 0x1e0c07f80f706a6 0x218c1f0890b01b2 0x59c10c40278072))) (q (q (w 0x16ec03f87cf0e8a 0x126423f867a809b 0x19dc0608473047a 0x13432180f70cd6) (w 0xfa41ce83e5025e 0x92c0c38506809b 0x9c026855680ff 0x21aa026c03910c6)) (q (w 0x1360268027073a 0x274402c827b10e1 0x92c58884990a1e 0xf0c27f86770492) (w 0x1e0c1a983e70792 0x6cc029806480b3 0xc5c0ed86b100a2 0x3dc02c83eb0606))))))) (q (q (q (q (q (q (w 0x218c3c1808f0aae 0x9ec2ec877c80a7 0x19c0e583010286 0xf0c435824b0f06) (w 0x12243c1835307ce 0x15fc180800a80b3 0xc641e181010cd6 0x14c02c83eb0606)) (q (w 0x155c431878306a6 0x19340138039009a 0xd1400b853c8017 0x257c52f89e90ac6) (w 0x1c22013c4fd0372 0x1f9c0e7404d9716 0x17142b4824d09ba 0xe6c1ca80850c86))) (q (q (w 0x143c2398993009a 0x23c2026c04d1326 0x712029c7d302ce 0x19ea02cc6a31182) (w 0x13433b80590362 0xe4c1f483e5073a 0x3f407d867d018a 0x130c01c80f70016)) (q (w 0x248c02981dc809b 0x19f43ef804d0f06 0x2c04280390986 0xa0c14082de809b) (w 0xe7448f80cb057e 0x1c2c0dc80fd07d2 0x1f4c21340538f86 0x14c02cc4fd068a)))) (q (q (q (w 0x1c2c3e1876d02ce 0x2c0428039009a 0xe613f8b168017 0x22cc389806f08a9) (w 0xbc12284db0412 0x1360dc89a90f3a 0x17642f684090ef9 0x16542cb84b703a2)) (q (w 0x115409c807300d2 0x6e426d875908da 0x2c336405394b2 0x196236874e8017) (w 0x192033c7590492 0x2264287406589fe 0x19603380650932 0x1be28081c30a0d))) (q (q (w 0x10fc047c4c70ce9 0xebc2db400b8016 0x3662c082c68187 0x3c60e7848703a1) (w 0x3ce33e84b90cf1 0x2e208ac4bd0cf1 0x1a44217413b8ab6 0x5161c183a68287)) (q (w 0x9612280250595 0xeb20cac28309dd 0x284c231852301da 0x1aac1ce86b481db) (w 0x6ce3ab86548363 0x25120e1c6830d8d 0xa320e5c299053e 0x2040e841db8032))))) (q (q (q (q (w 0x1a820edc28d03b6 0xa3a0eec02100da 0x21a213bc3d907ba 0xa641ea42838506) (w 0x60452c89028513 0x8542ce428f8496 0x2ac21d42cb841a 0xaf216fc2451356)) (q (w 0x1c1400742f78066 0x3e02580bd0ece 0x19aa05ec20d08a5 0xc243a4403b8076) (w 0x932192c3c9120e 0x257404087cf06a2 0x16cc2e084250dfe 0xf9440c8a8e867b))) (q (q (w 0x8ec34682c6872b 0xe6605787cf12d2 0x85405781b91381 0xf0412a8102874f) (w 0x121427341038466 0x65212ac4d30ee6 0xb8c57881d302d2 0x1e2a0cac2111302)) (q (w 0x126c24c834908de 0x816298820485c7 0x77637a81dd0d65 0x19ba090c1210d6d) (w 0x52c4cd43c3822a 0x3f43b543d988da 0x10843b843dd862e 0x19c433c866f0446)))) (q (q (q (w 0x211433643eb822a 0xfae1f5867687df 0x1f3a0b6c11502da 0xf241e78933017a) (w 0x2a0c18b843d0e92 0xd2205ec94109a6 0x24240e5889d0b96 0xc5c21e87490792)) (q (w 0xf6205ec0bd1282 0x19321a4c43d0536 0xf6633c803b8076 0xfcc31e83030449) (w 0xd2435b85150222 0x1aa435782a90536 0x5b425d8115034e 0xfac1dc867906da))) (q (q (w 0x69e29681a48223 0x19e41e188f30445 0x2632088c111078a 0x444349422586da) (w 0x19e41f582250c32 0x4440d686528223 0x44633c83eb044a 0x19e41118ac10ee1)) (q (w 0x1a5a112c16d0222 0xaa633c8115097e 0x18fc1e983d104a9 0xaa4111867d07c2) (w 0x89419c81110422 0x12e40b6867907d6 0x1b72088c6770cf2 0x211a112c6c70fca)))))) (q (q (q (q (q (w 0xb1c4b389df1162 0x1be413d83c70796 0x19b4195839d0f66 0x44421e829b062e) (w 0x454337867102da 0x444336416d8c8a 0x5b60b686768223 0x254411e8a950d39)) (q (w 0x1f74357852d034e 0x20e433441a78976 0xf0c33c816d034e 0x50433541a78222) (w 0xf6433c816d034e 0x12fc3d886688283 0xf0c0a086790222 0x434402804a8283))) (q (q (w 0xa6c195864d06e6 0xf0c0a081110446 0x23ca025c67902da 0x1abc3498111879a) (w 0x236c4e241418d56 0x129a0b6c3cd0e66 0x69e54a8711047a 0xf0c0d388550ce1)) (q (w 0x12fc334804b036a 0xf0c25d81410cf2 0x1f640798679097e 0x19b2079c04b0cf2) (w 0x12c33c893b06da 0x19a2079c0f30cd6 0xf0c02581b50246 0x3cc3358679097e)))) (q (q (q (w 0x14ac0d883408247 0xcac04281230a52 0x12c33c80f30046 0x26b41e140f38786) (w 0x19a433c877101e6 0x652079c679097e 0x60c2174123810a 0x6561228ab68283)) (q (w 0x45608a866f079a 0x69e33c80f30075 0x19e425f81150cd1 0x69c33c82230cfa) (w 0x69e1f1821c822b 0x6c61e383cb0709 0x96433c84b90229 0x12e02580f30cf2))) (q (q (w 0xdea079c4f913e1 0x23e02584cd011e 0x130443880cd0f4d 0x9e41c987530de2) (w 0x45603c834d0696 0x87635489cb0da1 0x4541a583c10db5 0x8741ed80790096)) (q (w 0x23e0dc81cf011e 0xc5c032850d1299 0x278437486ef11ba 0x1e41a782790096) (w 0x14c41e084c700cb 0x1934338804b099a 0x45633781b9039e 0x19210ec9fb1579))))) (q (q (q (q (w 0x6e40e786ef13e6 0xdec26386d700cb 0x261a111c04b099a 0x87432d42598496) (w 0x131c032421d8cca 0x8bc01f895880cb 0x1b3c369844710e2 0x1e41a6827900ca)) (q (w 0x19602581b9039e 0x19436484c70dad 0x1e2408d821d0446 0x1b6a032c115011e) (w 0xd2c37886f7165a 0x29c4019864b0556 0x2a541bd81eb02fe 0x1941a98149015e))) (q (q (w 0x1e2400a84cd0806 0x6e40e7807b00f2 0x1e1c36a408f8096 0x1e2400a80650dce) (w 0x45604781b9039e 0xfdc29f82f703d5 0x1d3c125859d10ea 0x88e0dc8067062e)) (q (w 0x1e2400a86770cfa 0x293c0dc81cf00f6 0x177c3b2424b8096 0xe7c1cb88d90816) (w 0x6e43b98abd09a6 0x47c125427b8f12 0x92e08a808f0f12 0x2d8436d8233134d)))) (q (q (q (w 0x1b6435586dd1142 0x1e404781150496 0x462047c1b9039e 0x46c19c8065043a) (w 0x196047804b0f12 0x70403588b3162d 0x252c01682311232 0xd3c13c88710faa)) (q (w 0x228433182330782 0x19943298065023e 0x23c38e865f0cb2 0x1e240e7801500f2) (w 0x19619c804b0372 0x1d3c006806704b1 0x7440b3815b0cee 0x88a035c04b0372))) (q (q (w 0x1ec040831709ba 0x1ac33b8447011f 0x21543d7406b8096 0x19c4035867c822b) (w 0x55409c8a2880d7 0x16d429e82190b1e 0x59c48f83f9014e 0x70658b87cc82ab)) (q (w 0x134c10682310596 0x744510816702aa 0x19da0aac1b90eda 0x1ac2228155011e) (w 0x5ec53d421d8096 0xc5c3a78559030e 0x1ac222821d0de6 0x7042ce421d8096)))))))) (q (q (q (q (q (q (q (w 0x7ac1ac81068383 0x70443a857d0df6 0x83411882cb02ae 0x269c36d822f09a6) (w 0x55403c808116c2 0x87436c86ab0dba 0x6e40358403088a 0xa3a035c2070096)) (q (w 0x19320f5c1b9030e 0x1e1a032c06500d6 0x73c35c86c7002a 0x1ae0dc870b0f12) (w 0x23c2a081eb01e1 0x1ae422383170e9e 0x2c0dc81150d9e 0x894369408f8096))) (q (q (w 0x12c005806b011e 0x195a035c67100ca 0x196432a80070016 0x12c032806b0e3a) (w 0x8fc37d81c080cb 0x1e24133815f02f6 0xb9a035c7f304d6 0x9143ce87911132)) (q (w 0x1cac0e0408f81fa 0x82404786f30df6 0x3f43f9806b041e 0x5ee40f81ce811f) (w 0xe2c5a1830f0945 0x1cbc44c807f14b2 0x9fc0bd8209162e 0x26b43ce83bf12be)))) (q (q (q (w 0x1b7422382451352 0x12c0dc808f0db2 0x7ac4af803880ff 0xc5c122804d0f3a) (w 0x1c7432f86590cca 0xe6025806500fe 0x19c2368b11125d 0x5421f88eb062e)) (q (w 0x6e40e7807b0f12 0x21d42b8404d8096 0x7fc1e4871901ca 0x5426d812f0492) (w 0x6e40e7807b0f12 0x136026867680cb 0xc5c03384dd0b6d 0x6e421f88eb017a))) (q (q (w 0xa1448340678096 0xce4033867680ff 0x2c337404d809a 0x12c151804d00cf) (w 0x61c3a18a7a809b 0x19f2047c04b087e 0x1e14379404d809a 0x1bec2a288670cce)) (q (w 0x24ac07e808100f6 0x1360dc804d0a36 0x1ec49781690561 0x6e43c481cf002a) (w 0x23ac0cf40bd8096 0x11b43ac81b9087e 0xd6c0ed41698096 0x2c6c22584e312ca))))) (q (q (q (q (w 0x134c4a08497020e 0x172c05e861702d2 0x1d642d0857f0b3a 0x6e421f88eb08da) (w 0x23ac2ce81fd0096 0x1d6421f84fb0372 0x10620b4c04b08da 0x28241be41db82c2)) (q (w 0x2b0401285370db6 0x81c0ed816904b6 0xa8c3ac86c9017a 0x1b6436e846d11d6) (w 0x10fc0dc84cd009a 0x13ca026c04b0072 0x228433183c10466 0x2f62248789024a))) (q (q (w 0x2f20fec3251281 0x125400686530b6e 0xc5c588859d0b0e 0x2b4c03140bd8eb2) (w 0x9144d4875f0182 0x168c2c381fd017a 0x1d64005859d0b42 0x195c588849509f6)) (q (w 0xc5c006846d011e 0x197c32c86650842 0x6e401c843f009a 0xa4405c40398096) (w 0xfdc1e680d1057a 0xc5c0e781bd0fce 0x6845d3404d8aca 0x2bfc43880fb011f)))) (q (q (q (w 0x1774026807b07ee 0x1fc42d2875f0182 0x16742d085a30a86 0x1ed40d0849a809b) (w 0xc5c3be88810816 0x2f629e85d30b4e 0x7f635184c90dd9 0x256210ec04b0292)) (q (w 0x1ec0e68015017a 0x295c19b4223839e 0x4942c18401096e 0x68452b88ac844b) (w 0x102c204849b096e 0xaf401887b504fa 0x894111803f10e2 0x7340e7801500f6))) (q (q (w 0x13426d81bb0e12 0xf3c2804223862e 0xe7c19e423388e6 0xf34566821d12e2) (w 0x13426d82330446 0xc4c1634223862e 0x73400a854912b2 0x2ea2119c1cf00f6)) (q (w 0x8cc01f88710816 0xf3c25784d3039a 0x264c4d880370792 0xc5c025822308ea) (w 0x3340e387a68447 0xa943af82bd058e 0x15242de85d3049a 0x1432125c3170a7a)))))) (q (q (q (q (q (w 0x1a5a126c67b0782 0x2a12cc6cd0992 0x9360258259049a 0xfc15e803101a6) (w 0x204401821d0496 0x8dc0e681d3095e 0x54458884730c1a 0xc618b822302a6)) (q (w 0x49415285d10b05 0x1e9c3e28045038e 0x21c2111c31701aa 0x1df2125c0450032) (w 0x17442d480fb011e 0x160c2c585870446 0xce41128125000a 0x11d418b82590016))) (q (q (w 0x12c0e8824b08e6 0x6842d685da811f 0x1134137849b054a 0xc5c3bf88650f8a) (w 0x222a111c47308ea 0x966068887100e6 0x17540d088970ef9 0x1bf42ee85e10b56)) (q (w 0x3ec12c80cb00ea 0x11d418b80bd0446 0x1d60e8824b08e6 0x2f601f82910579) (w 0x7d43af8075011d 0x16dc26d81f103e6 0x2f401884dd043a 0x1df203ac475062e)))) (q (q (q (w 0x17543af8921118a 0x134c10682cb0fe2 0x137423a847300ea 0x1df203ac3170062) (w 0x49416a85830ba2 0x102c4f5408f9106 0x744125808f0626 0x26c41e483cf095e)) (q (w 0x137410e85b71326 0x12c1d78037062e 0x1ce44d887f0811f 0xebc04781f189a6) (w 0xc5c01884dd00ea 0x126c2d481a080eb 0x2bfc16b804707ee 0x93418b87a70f8a))) (q (q (w 0x21418b84dd043a 0x11d4018807500f6 0x1c1c2b4408f88e6 0xb2c3f883f70ebe) (w 0x11cc04784d3041a 0xc5c01884dd08ea 0x1df203ac07500f6 0xf3c48385d105aa)) (q (w 0x8644c985b50b72 0xc5c26e821d0b6e 0x1d401b83af03e2 0x12c18b803109ba) (w 0x37a018c0390cee 0xe401889e10992 0xb4c3be40318096 0x13b44ad83cf0bb2))))) (q (q (q (q (w 0xc5c3f083dd129a 0xc40ad867701fa 0xaf2018c67d0096 0x8ca03ac29f007e) (w 0x6ec40b8aef0792 0x2c444f7804d09b6 0x10fc18b807508da 0x1fc44cd404d8096)) (q (w 0x2c4402683af0b6e 0x10fc18b846d13de 0x256a026c6770096 0x1f844a6803705ae) (w 0x19dc07e804b08da 0xe4018867d009a 0x18b2018c64d0ce2 0x19ec025851d0986))) (q (q (w 0xe5433740378062 0x1e9c4c280cf00f6 0x130c01b868b129a 0x27b412740398062) (w 0x111c0dc874f015e 0x12c45280fd062e 0xe7c1d38398809b 0x1341f28809072e)) (q (w 0xe407e866f0cd2 0xdc01884c309ee 0xdc2628030806f 0xf7c37640378cee) (w 0xd740e387c48073 0x1e9c18b843f0536 0x147419c866f0096 0x12c01b80310986)))) (q (q (q (w 0x1b4439086a8809b 0x147402680fd111a 0x13602580310986 0x13436780090de1) (w 0x12c01884c30a3a 0x142c065864a809b 0xaf41e38363031a 0x12c21f831713ae)) (q (w 0x13433786770536 0xc601b80310986 0xde00180b9115d 0x41a018c0310ce1) (w 0xc4326404d9482 0x11440cc849a8063 0xf9454788a513da 0x15ec080829d05f6))) (q (q (w 0xc5c0dc800d05f2 0x37e1cb8638811f 0x22d4178878d0b19 0x1774171849f0b96) (w 0x4615e80110bc2 0x56e1b382dd0cf5 0x56c0c6c4c70e19 0x1b4191863a8333)) (q (w 0x19f20d0c3670a4e 0x63433587f305be 0x56c33541998332 0x68413c896482b7) (w 0x19ac0ad867b137a 0x1c620adc04b088e 0x1f3c15f825f0196 0x284c4de807904f2))))))) (q (q (q (q (q (w 0xc433d804b088e 0x232458b41a1831a 0x1db43ba88530c36 0xfd403c867d078a) (w 0x6e433d83b71426 0x684181855706ce 0x66407b803102b6 0x554385415b8062)) (q (w 0x1adc0ccc085105a 0x1b120d0c0210862 0x1fcc0d086f70332 0x7c603686688333) (w 0x7ce183830f0569 0x19ac0fe81f10061 0x6660ad80310332 0x82410785670d8d))) (q (q (w 0x1fcc03582df0876 0x17f40a2406b8df6 0x4942c185890802 0x13f41a18ad705a6) (w 0x22040de8237065e 0x12c2238283017a 0x1140f94145810a 0x3544068145007e)) (q (w 0x1ac3368085019e 0x56c01883e10332 0x10c427081a080d7 0xc433d804b088e) (w 0xc1c4374145831a 0x1e5448a868714b2 0x97c10781c10056 0x6e438584e10eda)))) (q (q (q (w 0x12c4a48085088e 0x5143368ba10cd2 0xae337815b00d6 0x702035c8e50d51) (w 0x1bec3f98231136a 0x6340a2c4d31006 0x17bc083415b8cfa 0x16840e0857f002e)) (q (w 0x8bc22383510eda 0x66602584d30462 0xc04019803d0829 0x31c3fa81e914e2) (w 0x8c40cc808100f6 0x12c0dc844709a6 0x56c0c683e10cfa 0x1db410a81c0807b))) (q (q (w 0xec41c8418d8f9e 0x14cc33e87730726 0x133401e825b0422 0x56c1b384df0096) (w 0x213c4e78730807b 0x1734178848d0b46 0x203c46b87db0ee6 0x200c108856b126e)) (q (w 0xf4337415b89a6 0x4945ba84b6807b 0x22040de8237065e 0x33c06a803f008a) (w 0x134c40180850676 0xc401e81450cda 0x20b442641458056 0x21419d80d5008a))))) (q (w 0xf40a286ef0d8e 0x18c20a2c0310056 0x26c405e884f0ffe 0x111c18d88150506) (w 0x2141a884d31006 0xbd8096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(4,139102516093015),(5,968390476238168117),(6,4169432588349610565637),(7,972895729965334681),(8,1393950399820065466779147772576971148996681781),(9,88859885128368867582066694),(11,37936842579973),(13,140750441865361),(14,7969736621752241520786),(15,1013427027100229785),(16,139103321989175),(17,16979255381),(18,4381532826993217730446938014670901),(19,27808467073957205939494936),(21,5152326296490137717063580771590169),(24,131956428963893),(26,67103352950413652806238343),(27,84023517546420924298870789),(28,1035945570361876582),(29,16710631448),(30,42207857201613352956108205478514171929),(36,31435871731116694447521808),(37,983093),(38,29016581002621219397222404),(39,100615582834825),(41,11601929379991342166493857930050459769698812878854),(42,21104030036377219028752593988643815456),(43,100609676443681),(44,27808430036343973631655942),(45,1967616586453945731687391428812817),(46,17114603713),(47,8522967770889374326806),(48,12913153249393488019533),(49,8052839599858199626201181043343364),(50,38386973711363192876605465),(51,954829647966289973),(53,1139534415144861760),(54,139103321989303),(55,38387453479834795056046100),(56,8120885333),(58,468430991464275975),(59,7969952807179208827016),(62,314474553042879639991171342361),(63,122408425271983060701405254),(68,1144040757646008425),(70,3099287203109908037636),(71,11510719344380680526055719669153506252461562929176),(72,7969961801733610037300),(73,16979746868),(74,1080989267176398953),(75,10268876852),(76,572023680713547829),(77,103364361756724),(78,972894627769163909),(79,117108257234996),(80,14295408692),(81,117107988668468),(84,3099219650765100589062),(90,1463717709329129476),(91,17115838899642535859787111778115502104),(93,38388006922706447701278780),(94,38388006967736394378846225),(95,9335137992516717478033),(96,572019281593229374),(97,38387970060725903742582828),(107,1499260),(108,158885470650444),(109,3542193746401240399948),(110,33853465129440271045009424),(111,563012082338586711),(115,1157548813655220406),(116,9445872500154771898583),(117,3173110225794890932244),(118,1139543211977138389),(120,37479061875050856176795668),(121,684603774048313399),(122,38085000704551694606196761),(129,1153060607123529911),(130,1787976884513071108),(132,572010484829167648),(135,490925348289355796),(136,4685936918815998140441),(138,38387158345452509347618841),(140,5608368711287790272536),(144,76775645018617807100371008),(145,37783433372961038712348697),(147,11074052148),(148,15369281588),(149,19647295310230786880356356),(150,38387896282753508818911248),(151,69825297080375),(154,18777455058675928265903065816319016969),(157,688326097714452092432729432082),(159,132506654728328),(160,4095645615356193062959),(161,31435871780650791246962695),(162,5152326296489731839145564952592409),(163,38386715538020300755558444),(164,9334737114967692730421),(165,33249297426088228964261943),(166,126459139006569),(167,106115624304785),(170,2576118589959514764678019214942228),(171,220455974060076),(172,8522967767039607234585),(173,38388006967735845428568096),(174,468429891281559557),(178,4686035998006323879961),(180,2576145825246022557982897876598809),(181,468429891147636781),(182,38387195238940656766492694),(183,11611045940),(184,9445872508401712857140),(185,562985691509088288),(186,1315106069726666773),(187,16980287540),(188,572014334193311791),(189,19647332235247982129389591),(190,14499703846868267417644),(192,30239925592079),(194,563000536124137532),(195,61026586763311),(197,1499222),(198,2535553757755926785545787611971588),(199,84122438541446),(200,4685936918815997894663),(201,17593863946245),(202,4685936917166730780727),(205,292766964148076561),(207,37479061852533957752897556),(210,140752589430974),(211,2109618216107587226056855999053894),(213,8892344059559652221088),(214,15101239449),(215,9335137992515239993397),(216,311994743623349234970693132364),(217,9298113859840010592280),(219,4464566976134622248968),(225,9372081013107238641757),(226,42540427911500628376470628843479547957),(227,57180846399558),(228,51682885181459),(229,31133160611322576867893269),(234,12617809972),(235,12617678900),(236,11007066164),(237,508967238012215341),(238,1117016410968490048),(240,255041944627725441412058374148),(241,572010484829167671),(242,572025879065534511),(243,3800475183379724541977),(245,38387564205343480058650671),(252,38388006873149258003284014),(253,436900846740611104),(256,2555893131644070396427414712795161),(257,314474553374961569013124489260),(258,5152356036069580381515972422852768),(267,123705326772311),(269,4575067281746565644332),(271,105565398024256),(272,8449171782446002642969),(274,1360484308933389308520851645801663812128096260),(275,132506252427473),(276,1139528365683712054),(277,869298637636034585),(278,139101174472756),(279,572025875844210733),(280,572024226576769071),(282,68725651431484),(283,29139474259987),(284,16980090932),(285,1842001386330562566),(296,563012082606972980),(297,309513120224451282288920018948),(298,38388006891177951573426236),(299,170161290143531123540902925155333061099524),(302,468430991934496847),(305,53332622712849),(314,37782621459499023270576132),(315,8449622218285445210325),(317,172884213692891570737242137437492157521938),(321,468421095859625989),(322,572025879132741702),(324,105784809677957034024812615),(325,1159778960949688950461905772901964768960741382),(328,39034340671495),(329,140754200207513),(330,8486529200182671515712),(331,68725852823612),(336,572025879065714767),(337,4686017986907825692697),(339,508960090515578905),(342,1139536058171293783),(352,30527775292244086690578438),(353,117108257103924),(355,224306412503116),(356,4685941425715099918383),(357,1783494176009527342),(358,4686036000755103006775),(359,8522967772538641825847),(360,563017030140936269),(364,255033179546553311831286497284),(368,3542193743102302847003),(370,1035927977974374454),(371,252558508504491642501588156455),(372,69827377635407),(373,468430990793498671),(375,314474553042879642188718202902),(378,139104865656919),(380,297082179529773031446279824797204077567326874438402052),(382,252558508393802167011315433476),(384,14905541237433698803765),(388,1837530776884428881),(389,14363033724),(394,8412679184492260171830),(398,170158133085024647919955050910532459757589),(400,140754468642868),(403,454910295165779973),(404,436884902144081945),(413,563012082606972981),(424,68723436593172),(426,314470925970241356379577516064),(427,38388006963241044042039381),(430,4169432591650964299855),(431,47834259382294),(432,18135842856281024625795076),(433,1787985682753593353),(434,15053106167432971141196),(442,139096341798996),(444,8214690355266556165292223898001429),(449,53882311630898),(450,311994743623349231121865490508),(451,30225359338372845508116486),(452,14757823148216879308818),(456,79169199546393),(464,252565763055637102942576877574),(465,2576175536109455283082613892792364),(466,1567320846489067604),(468,307038751856827609554493038645),(469,56630687481875),(470,9445818456958974992544),(471,69826370838587),(473,139103053717710),(474,4686017992406457950253),(477,15089905070640688439314),(479,4686036000755102965813),(491,16979533911),(503,14228095063),(507,218254735982601),(509,27808430162463454560198676),(510,14610393316862055637047),(514,4464575992126815543303),(515,123709488275508),(518,633901772789241148368142901273),(519,4612154448320548741165),(520,2398355982997856133142),(521,4686022491058282971183),(523,8855401042261960499264),(525,563017027187785773),(526,1139533859148005463),(528,572019281996030039),(536,1139534415010627648),(537,38387527302855832113430532),(545,120960776314932),(551,140203907358873),(557,35738087759892),(558,562985691240636452),(559,423386199433338905),(561,9335137992516717682876),(562,38387195238944507204976679),(563,37782916828106975730901013),(564,77380550699842283129634927),(565,88255274626574772458389508),(574,20937612838342158098752097202355773458),(576,51133398310982),(581,14647174209519822618628),(584,20106662774517447867734071207283277828),(587,4686036006805437251688),(590,3837283092687386517525),(591,30226466282644251840389124),(593,3542202753600629358668),(594,633898146602546530435076145214),(618,15089819488501457166344),(619,20771134768315858466097421907279626286),(626,2089046),(628,9298113876332685008950),(629,25995041347460474903633926),(634,37783433377475084505587745),(644,55313042229327946379411543),(645,14610384318460303433760),(648,53332488495121),(651,33854018585813373099032620),(652,4685981958661636407358),(653,31133418816191216807518228),(654,17114497145),(655,1892478),(668,213856219611140),(669,391858252256043033),(670,216055242866692),(671,218254266122244),(674,222652312633348),(675,3318039),(676,224851335888900),(677,1842040971433844782),(678,9150233644883486449689),(679,68727060734029),(680,68726725288027),(681,563017027993190445),(682,257522661627163351583650103300),(683,1761334),(685,468430992672219143),(686,2535548817783977116510075702648856),(687,2662677),(688,3186967),(692,3320765255823988736044),(694,37480242588286357860892692),(695,3219739),(697,38387859393793699971702821),(698,3350811),(703,3318049),(706,3219749),(707,3252517),(712,3252519),(713,118478567708927282362368006),(715,3350823),(716,216057927548972),(717,14646976032994075500562),(718,217707194990636),(719,139099228020788),(720,222105241501740),(721,224854020571180),(727,215423027224516386338524807186),(728,216060075294796),(731,4575080794195117850668),(735,38388006963242141405921340),(737,314474552378742799696000426038),(739,1824004580007124998),(740,2089298657723290842374773225496597),(742,3318085),(743,120960709206169),(747,3285319),(750,222657145061452),(751,14647120165776485146642),(752,217709342736460),(753,2089062),(754,15052948535398095282194),(755,218259904036963),(756,4095438422831675006982),(757,3318097),(759,508963937061052421),(760,9298244504367821455414),(761,56823350899569048402034740),(763,4685981958111276572727),(764,15100813376),(765,454899300049502253),(766,3318109),(769,192965498683396),(771,3318111),(772,18135842856281024290144260),(775,12952436760),(776,563009333156831302),(777,1787976885586771972),(778,309510702373046261654355296300),(779,14646962521644095184916),(781,572019281391788079),(782,27203967239144243122667545),(785,562985691106353184),(786,88255274473445787856699396),(789,8855464076159304409142),(791,15301812329),(792,309512818251381413798393987076),(793,1892406),(800,122105234316143551899140102),(801,1837521980522930254),(803,2535581006341135234067634657280044),(805,67625804152854),(807,4686036006805034360880),(831,1769943792292634630),(832,3837386693622905561120),(834,468429890140667909),(836,15053106176229332672544),(837,68725986926624),(838,53332153065494),(839,4612140932572455116853),(840,21442624430087),(844,59927746158624),(880,16118796218247631296296920847959080966),(892,56631157776466),(893,30238717452295),(895,69827377741886),(896,51682885672982),(897,38083524775852071021019158),(903,1013428673682931764),(905,572024230469492798),(906,572017630178107414),(907,31133566480224592909615108),(908,34088551882774),(909,97926828761958441661038596),(911,549493036313665555),(913,1153060609002873052),(914,1026875694917255192),(916,508963389520404559),(917,508942495712141344),(918,29140346839060),(919,4686031508153813434415),(920,69827377872990),(922,132506252222647),(923,572025328839942191),(924,69827377872958),(925,572024229194113079),(926,572025878461554743),(927,3837386691972967055367),(928,37782031208729609245204504),(929,468430989786751023),(930,30240126828564),(931,33851730937318614220554249),(934,8522967772538641850423),(936,572019281996005438),(938,2619698896935045136423),(940,69826370822199),(943,69825498669118),(944,116556286443604),(945,110621398517234025747955790),(948,100615582834820),(950,30238247649287),(951,436884902009765913),(952,2039934),(953,69827377725500),(954,571992890495352870),(957,14647183207374101094418),(958,98531291680774055686422596),(960,33854018585810625662386222),(962,4685909879624235933721),(964,32989040255012),(967,572010484829143110),(968,571992890495336480),(969,139104932864213),(970,34088551882790),(971,3984965149814021595204),(972,35738289020960),(973,69827377856604),(974,571992890495377446),(975,60480052568151),(976,105007051874342),(977,9445602264932790042685),(978,8855464076159572877366),(980,4685941425715100115014),(981,38387232154952300551921689),(982,55531511914578),(983,3763527634444456501268),(987,1135033558257049705),(989,4685981957011966451797),(990,1026920776303419446),(991,68727664648261),(992,125352446451797),(993,382836208453320729),(995,8302034751048126169233),(996,1842018978516606982),(997,125908309803060),(999,32989040254996),(1000,562985691240636436),(1002,508963939007643716),(1003,554002134774620228),(1005,572025876515356719),(1006,136896043286552),(1009,38388006891177951707627582),(1012,58337681351875366213795860),(1013,1819489987813892140),(1014,572025879736918108),(1015,127007820775478),(1016,2361467000100808409132),(1017,247727118711201797),(1018,30240126844950),(1019,1144053407936053374),(1020,88859885128365020432351286),(1021,563000534983155732),(1022,572010485164728352),(1024,33854018585804027250196524),(1025,563017031214342189),(1027,125352715100269),(1029,4686036000755103023157),(1030,292763115857379348),(1032,4686035998007196393489),(1033,4058752127208035762198),(1037,495453140528439334),(1038,1153045212618424494),(1040,38387490413869084560539692),(1041,468430992404308006),(1042,572019281996062758),(1043,14295613492),(1044,53332421566486),(1045,37782510954677715259981856),(1046,30831298131823994318561284),(1047,544991085953859592),(1048,563017031214735420),(1049,105011884302430),(1050,116551789518869),(1051,136905372737689),(1053,8449171789044414685237),(1054,4612231009514147192884),(1055,468430991934283783),(1056,56631157776406),(1057,12953559092),(1058,8322211925),(1059,56630687973398),(1060,29017724939481407440912404),(1061,309518863434048459936100737077),(1063,69827377619015),(1067,4686036001857030864941),(1068,56631627538470),(1069,572025878663061551),(1070,3173159765939943784452),(1071,53332153065504),(1072,1157557610485874752),(1073,1761406),(1075,1819489987679658030),(1078,69825095983126),(1082,1787959290313760772),(1083,4685972948162437439538),(1084,155037179535383),(1085,4685972942113311342617),(1086,4685972947612547407904),(1088,3173083187703512612868),(1090,47832917008403),(1091,34088551653395),(1092,572010485097603104),(1094,117106310848599),(1095,237713202851774116047855476780),(1098,572019281996062790),(1100,69822679752751),(1103,12953329680),(1104,572025879736918076),(1106,68725651234869),(1107,69827176046639),(1109,56631157776435),(1111,29138736037893),(1113,571990141984759834),(1115,544994935452770340),(1116,468430992672809039),(1118,486445941273698372),(1121,232759024621528839717696741380),(1123,33853944789819433645621292),(1124,69825297129531),(1125,35735805788177),(1126,3837377684776531107872),(1127,544992186538844167),(1128,314470925601283958557255327788),(1129,572024229395554336),(1130,105011884277854),(1131,572025876515348512),(1132,37782953708079925550268453),(1134,468427692124086289),(1136,4686036006804967399511),(1137,468429892288651341),(1139,572024229395554366),(1141,4685941425712012869679),(1142,131956898398262),(1146,743156068171702373),(1147,76775202269732942950096981),(1149,50583642480708),(1151,423386197420032007),(1152,14295769140),(1154,1026939476591673476),(1155,1824027674583752780),(1156,1783495277937418316),(1157,123155503390753),(1159,563003286044188704),(1160,563003284902903825),(1161,64077754453064152687239252),(1163,1139542655241158743),(1166,16979796020),(1170,563007134804754509),(1171,3837386691975785865248),(1172,68726255427661),(1173,463906499438460975),(1174,14228070487),(1175,2089231806845254059076751080964100),(1176,123708011634800),(1178,12953264180),(1179,563017030878896181),(1181,136905372664001),(1182,572025875709927444),(1183,314474553005990655443782287404),(1184,572025879736934494),(1185,4686036006804967432240),(1189,76472675504762084393787460),(1190,62128917299232),(1191,62129319985231),(1194,55313042283380487756718167),(1195,56631157776469),(1199,34088551882759),(1201,1013430876867567764),(1203,53332153114644),(1205,563012082338471968),(1206,563000535318634528),(1211,436884899660742676),(1212,1139547609687924788),(1213,314462765019847561098163421208),(1214,14362312789),(1216,563009331411722260),(1220,38387933104204405648506956),(1223,1139528367697559616),(1224,139104396026020),(1226,4686035998007800373303),(1227,25389656068923175989297158),(1228,139102651064473),(1229,572025879736934462),(1231,563000535318700052),(1234,571992890830938160),(1236,571992890495352854),(1237,571992890495377430),(1241,77380587521267341636927549),(1243,314474552969038610054706028588),(1245,8214690364031415881901383115702304),(1247,270246217769164845),(1251,2089249138005804045390101610545156),(1254,68726724984883),(1257,88859885128367218314625030),(1258,4612235519711314026566),(1267,563017029805056045),(1268,3173222820734921252885),(1270,563000534513369133),(1271,4685981958661636489263),(1274,563017579560869933),(1275,4685909891720541642807),(1276,27204004159657838140555282),(1278,572025879535558743),(1280,126449676361750),(1281,38085295888482371839295534),(1282,56631157809239),(1285,14905478154053365456928),(1289,1139534415213011092),(1291,544996034964398118),(1295,100061396803607),(1296,454892702778163205),(1297,563000534983155748),(1299,56630687506451),(1300,33539064520742),(1302,495453140528414807),(1305,110621398472192531379150926),(1307,1324087980348203017),(1313,563017029335531597),(1316,10847153946333620658230),(1318,139652338819167),(1329,572017629976780822),(1330,382851053470777349),(1331,38386900045993434027507756),(1332,544991085618315332),(1335,16710942774),(1336,3763342978061292322820),(1340,2140065532221906542598),(1346,4686022496006420889679),(1348,69824827506767),(1351,1783478785128718412),(1354,391847256133115929),(1362,391843405828792327),(1366,572008833883758630),(1367,391851654649405465),(1369,468429893160902701),(1370,1842007985816510510),(1371,572013783833829438),(1372,436884902143983641),(1374,69827377856572),(1376,4686036006804967137335),(1380,495453140528382039),(1381,572010485164728400),(1382,572019281593335895),(1384,972894628239057046),(1387,55531042127892),(1392,2089231806845364757556692634509333),(1395,27204004159657834113449988),(1398,68723436593188),(1399,572024229798355023),(1402,68725584339012),(1403,68726255476821),(1404,69825901322327),(1407,468427692728123400),(1408,69826370871355),(1409,68726725271643),(1411,68726724976693),(1416,508967238012370989),(1419,3763397025106856566790),(1421,4612235519711716900941),(1422,57180980633668),(1423,1819524072808636460),(1425,572019281995743291),(1431,554003234286264358),(1433,240189082819664412155060797484),(1437,468430992672546863),(1442,123616465476733266517180420),(1443,52232909922372),(1447,4575224926977527496780),(1449,1567320846489067599),(1451,68725584339004),(1453,563017030409134125),(1456,12953329760),(1457,572024230267854903),(1469,441397847553171511),(1488,1499238),(1498,563003834994483255),(1508,139101174136884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d432788490e61 0x41c2bc817d114e 0x2142a7833b017a 0x12c2698803088e) (w 0xf840a2803d0cda 0x19b205ec02b0062 0x984120864f0c2a 0x84440584f50fb6)) (q (w 0x111c2698803017a 0x12c018802b007a 0xc1c06c40bd828a 0x17bc1418af5020e) (w 0x1324352882d002e 0x153c19d86e70442 0x51405e86ef0d8e 0xac01e844707c2))) (q (q (w 0x18a015c04b0062 0xfdc09b81bd1036 0x16dc2c385910c2e 0xfc02283af0b3a) (w 0x111c06a80cf01d6 0x19ea01ec46d0096 0xf4031c0791426 0x76c03180ea817b)) (q (w 0x11b40258447017a 0xc3c4c4875080c7 0x27bc39b872f060e 0x76c01e40bd888e) (w 0x18c336808501d6 0x12c22383e1017a 0x114304403d88da 0x74a031c0d5007e)))) (q (q (q (w 0x366025872d0ae6 0x19241dc82770f8d 0x36403c8a130dca 0xed40ed83030636) (w 0x11b402584471622 0xf4337414586ce 0x1b1201ec02b0062 0x1fc428141998862)) (q (w 0x30c0e784af0376 0xa22061c46d02d2 0x9145b1851909b2 0x1d5421641a188da) (w 0x97c38941c18856 0x70425984ab039e 0x168430381a18342 0x111c0618b0100de))) (q (q (w 0x12c1f080bd08da 0x19ec509866c817b 0x2f605e8079010a 0x76c0a2883501b1) (w 0x11b40258447017a 0x111c0d0806e817b 0x12c58085a10c0e 0x225438d40c388da)) (q (w 0x1ec0668545053e 0x173406180850102 0x12c58084470b42 0x2f433740c388da) (w 0xf601e802b0062 0x19f2035c06b0da1 0xacc175403d807a 0x8440b487f113de))))) (q (q (q (q (w 0x111c1a880d501d6 0x12c26988031336 0xba409a82bc817b 0x2c6c4a084a30396) (w 0x11b424b844b09a6 0x1ec042804b088e 0xacc44080d281b3 0x1fc44f782eb053e)) (q (w 0x5a406c8297041a 0x214040807b02b6 0x25044cd8447017a 0x2f602584d31006) (w 0x158401bc0370249 0x7442bc85770b0a 0xc6c259829f020e 0x1fc44f78b3b05d6))) (q (q (w 0x134c401899b02d2 0x2f423684970896 0x3ae0258351088e 0x134c40181e50185) (w 0xa7c02640c3817a 0x1fc44f782eb0636 0x1ec06c8297041a 0x30c0b480eb0102)) (q (w 0x25042698803017a 0x19f402584471336 0xac018803d07c2 0x26433e402b89ca) (w 0xaea01ec02b0096 0x13624f85e10c26 0x2494233861101b5 0x1c1ff844b0e52)))) (q (q (q (w 0x266025829b088e 0x147205ac0b50e35 0x12c015803d111a 0xf402e8030817b) (w 0x30e4e681ce80bb 0x36a01ec5e30079 0x114424084b3129e 0x1c4c0899f039e)) (q (w 0x844025829b088e 0x11bc4ea80da81b3 0x204c3258297046a 0x111c0038841108e) (w 0x2d2075c04b0536 0x83426b40b58192 0xcc4237847113aa 0x204c32580eb096a))) (q (q (w 0xa6c2238007108e 0x36433540c98096 0x26405a40d987c2 0xf8406480d90102) (w 0xa6c0258447000e 0x2f4015803100ba 0x12b456b402b807a 0xae01586768063)) (q (w 0x1efc08383110571 0x15a41758738807b 0x2be4142893d1042 0xd4414d843f0542) (w 0x27b41d1405d8096 0x36c02684b5114a 0xb1c0408363168a 0x2be4142805d0bc2)))))) (q (q (q (q (q (w 0x289c14d843f0542 0xac326404d8096 0xc3c1dd860a8057 0x2c745a384a307aa) (w 0x19d4263866e8133 0x1aec00586b8817b 0x3ec06a40c98096 0x6bc33d4047808e)) (q (w 0x36e431866e81b3 0x3ae069885d0575 0x148c336840d0ce5 0x19ea07dc5230e46) (w 0x4d602580bd0292 0x26da0a2c8af0865 0x234c3b1847b0792 0x8920a4c4d30d16))) (q (q (w 0x1dcc040807b07d2 0x6e426987cf0f12 0xb14519415b845e 0x6320b4c5df0712) (w 0x12dc0b4800300f6 0x83416581570bce 0x5f430f814902b6 0x134c118822f0372)) (q (w 0x188433f861682af 0x8bc0a486fb0c3e 0x9ea0a4c4d30462 0x111405380c702aa) (w 0xba43b140a78096 0x55614282bd120e 0x5520abc33902ad 0x168c01f80330c52)))) (q (q (q (w 0x1fd41248301162e 0x11140a480a70e32 0xefc117833902ae 0xce269804b0462) (w 0x1f0c1ce876d00b1 0x8bc01980c9010a 0xac24481350ce2 0x1664fc88d88067)) (q (w 0x29e10a84591579 0xce5d080330cd1 0x1db41398b170f41 0x526042822b06a2) (w 0x14bc0aacb610759 0x19b20abc3e10cd6 0x8bc29781b50292 0x17e433584d30462))) (q (q (w 0x4d401983bf02ae 0xce334866f0056 0xaea091c4d30245 0xfdc22282c10522) (w 0x167446381bd0816 0x1f6c49e81cf03a6 0x1dcc269893705ae 0xca0a4c04b0422)) (q (w 0xfc01e40338316 0x16bc1e9888f0afe 0x51418085450d22 0x20403d886d0fea) (w 0x8bc0578a950462 0x19a426981150f5e 0xcc09a802b0912 0x594338403d9742))))) (q (q (q (q (w 0x21b45448254822b 0x188c20d80c7096a 0x9040a48379163e 0x8443b982d71016) (w 0x4541f084d3126e 0xcc01e84890246 0x19d2019c1350056 0x1c8a019c0330a3e)) (q (w 0x128425482ff0766 0x185c1fe403d88c2 0xe0c1f64115833e 0x8ec29f82c71212) (w 0x249c466811500f6 0xffc39f88eb0fe6 0x456025843f0372 0x221c3af8ae716f5))) (q (q (w 0x67c07881cf0d0a 0x2acc3c441358372 0x1c64124892f023e 0x4d4040807b018e) (w 0x23ac1ff81150e7e 0x19cc02581b9087e 0x6d40058339007a 0x19ac33786710a4a)) (q (w 0xcc025802b0cf6 0x19a42928102807b 0x12c01580670cf6 0xf6338803d0cd6) (w 0x3b40cc83bd0389 0x12c019843f00da 0x3642f8802b10c2 0x19ac01e866f0056)))) (q (q (q (w 0x834032403d81b6 0x19e0dc8ae080cb 0x249425b83350745 0x22bc16c827507fe) (w 0x23ac11784d300ce 0x1b602581b9087e 0xc341f488c70f35 0x32c00b8a21057e)) (q (w 0x19c30b806d10ea 0x6e421f88eb0b3a 0x1960258065045e 0x1e6c39884230705) (w 0xc442ee88c71606 0x288415d82bf0532 0x21d40658107002e 0x1674036857f0c2e))) (q (q (w 0x10fc47583510b42 0x1b6025822f0372 0x22cc16b847705c1 0x83458388a50eb2) (w 0x194036808500ce 0x10fc0dc88eb045e 0x1d401b40658096 0x241c3cd830d08ae)) (q (w 0x161c39c86ff127e 0x16842ce87f10a8e 0x12c49e8351087e 0xfdc09d80d0806f) (w 0x104c2d0859d0a8e 0x10fc11b81d10966 0x8f43f440678096 0x11e420987390966))))))) (q (q (q (q (q (q (w 0x10fc44f8067006e 0x122403281b509a6 0x24f41a880470056 0xde025803d0066) (w 0x151437f829f00fd 0x11e21f85a10fe2 0xc3434587bf0939 0xbac1e481ca80cf)) (q (w 0x19c23c87390e62 0x1fe025843f09a6 0x22941cb80591095 0x1660dd8aed160e) (w 0x72c2f0849f0ef5 0x2bbc05389e7072e 0x19c03d8081010a 0x11c025843f09a6))) (q (q (w 0x214577807f00b2 0x134c033807b0102 0x19401b804b087e 0xac2448033007a) (w 0xe343f140378ce2 0x924459812f05ae 0x24bc1068b07114a 0x8bc036808100f6)) (q (w 0x10fc24481b911d6 0x1292023c3e10096 0xdfc5818449044e 0x1bfc303847707aa) (w 0x134c3f885a10e72 0x2d843d1405987c2 0x8f459d84b3039e 0xf8402c84790e72)))) (q (q (q (w 0x10fc49e83510a5e 0x16602381b50096 0x2140aa87350d29 0x19bc297804700b2) (w 0xcc015803707c2 0xde06d866b007a 0x10a418f806100dd 0x5c15f82bb0532)) (q (w 0x17ac303861707ee 0x219c28d859d125e 0x1e7444381670412 0x23ac12287450f9e) (w 0x12c465843f0372 0x285c43b8ab8807b 0x169c31281a307fe 0x16742cc8a790b0e))) (q (q (w 0x91c55c40478096 0x1cc023405982f2 0x18c4408209037a 0x2034067803d1196) (w 0x3f406a8045007e 0x11e025843f00b2 0x4467846b0ab5 0x10fc1fb80d10172)) (q (w 0x19b2030c5870096 0x18e33d867108c6 0x189410380130e2e 0xc00281bd06c2) (w 0x151c2c3859100c2 0x10fc01585a10b3a 0xe02580370066 0x81c45c856d00c5))))) (q (q (q (q (w 0x99425584ad09b2 0x5e439b85070a06 0x1224023843f08f2 0x12c01b80330056) (w 0x1224023803d0006 0xcc01b845b0056 0x3b433d40038cde 0xe4c07d867a800b)) (q (w 0x19c4002866d0682 0x10fc0e784b50056 0x83c337804b0066 0xcc01b80470006) (w 0x4aa001c02b0912 0x1ec04087850df6 0x12c21f805901fa 0x12442e6828c800b))) (q (q (w 0x90458f8aff01d6 0x2143b783290e8e 0x16407e807b0102 0x4e0258005087e) (w 0xfdc14f84050e35 0xf62ce85cd0a8a 0x214009820910ce 0x16407e807b0102)) (q (w 0x21f2009c04b087e 0x4dc4e9842d0566 0x10fc01f867f0b1e 0x155406940478096) (w 0x57c0e684b3008e 0x4c10787990ede 0x3f403d8081000a 0x16025843f00b2)))) (q (q (q (w 0x26a44af812b02f5 0x2040dc88eb048a 0xa7c38d401380f6 0x1d1c24885cd0a8a) (w 0x9ac39b8241163e 0x392023c43f04ce 0x232426d81ff071a 0x169c2b785990376)) (q (w 0xc7a02cc2650346 0xaec38d827d0f52 0x17ac2a2829f00ea 0x5e402c40618b9a) (w 0x3340308b1f04ca 0x12c21f804701f2 0x18e03d8081010a 0xf621f803d0b41))) (q (q (w 0xf40bc873704d1 0xf52032c04b087e 0x2cbc45c81330c06 0x141c28184ab09b2) (w 0x97c030886708f2 0x82403280f9019a 0x214025843f00c6 0x18e002807b0102)) (q (w 0x72a032c20900c9 0xacc27f82db071e 0x274c071842d055e 0x15c406983a5146e) (w 0x14fc44085ff0b1e 0x12c21f823b0cfe 0x19e03d8081010a 0x12d4033829f0285)))))) (q (q (q (q (q (w 0x58c0e684af0966 0x1e64135869902be 0x5440a9843f0026 0x19b2009c04b041e) (w 0x19ec015890b01da 0x21403180130cde 0xcc01b8003000a 0x522001c02b0912)) (q (w 0x235c01e400586a2 0x18458f401383ca 0x4c07c80cd00b2 0x84409181e5087e) (w 0x594002807b0102 0x258c33640138096 0x188c33780791216 0x1dcc1c981230026))) (q (q (w 0xdc00180050422 0x36c01584890066 0x12d40bf80f08007 0xf343c78823156e) (w 0x12c14d805d087e 0x4e20e86da800b 0x66400485f10d69 0x17400280138026)) (q (w 0x12c151843f000e 0x210423b86e0800b 0x10fc1e681911592 0xde0258af9144e) (w 0xdc02680130095 0xa8c21f8007000a 0x8a435140058096 0xf61ba867a8027)))) (q (q (q (w 0x12c21f800700ba 0x12c032804680b3 0x12d405a8846808f 0x9ac0af81cd116e) (w 0x289c023820f0d32 0x1c01b804d0102 0x11e025829b087e 0xaec15e83d301b9)) (q (w 0x3e406380cd1082 0x1402c8037008e 0xa6c21f848915f2 0xfc38d40058096) (w 0x160c2c485390b9a 0x211c01785e8806f 0x12cc25a8a2d085e 0xa6c21f812503a2))) (q (q (w 0x59c16c402f8096 0x2bc3a287cf115e 0x10ba01fc351144e 0x8542598a2d0bd2) (w 0xaec00c81d303a2 0xa6c21f8001008a 0x30a00cc04b06a2 0xdc0178215021e)) (q (w 0xd4401f82010032 0x289c21f80070536 0x1c244803d0096 0x66002804b087e) (w 0xbac19888b908f9 0x79c29d88411026 0xa6c21f80af152a 0x11f2017c04b144e))))) (q (q (q (q (w 0x12c419882f30282 0x10fc42088471026 0xde0258a270536 0x2b405a867f0b25) (w 0x64040802f006e 0x1c14d8489000a 0xac001804b087e 0x1d12001c64d0066)) (q (w 0x27a2002c7cf02ce 0x26fc4d24019848a 0x64054402b841e 0x26ac3e8878912be) (w 0x26da00cc211048a 0xa6c14282a10406 0xbe025843f15f2 0x94c51682f30df1))) (q (q (w 0x106c08e84ab095a 0x143c480b113da 0x12c21f81b9107e 0x22144cb4005842a) (w 0x117400a89c703c2 0x1c0dc883f0fa2 0xce108804b087e 0x211c11a81c7034d)) (q (w 0x10fc003829b1082 0x69c45540378096 0xa6c3fd81cf007b 0xfe025843f000e) (w 0x2a41c3803d1445 0x12c21f80070536 0x11601b803f00d2 0xc341cf8185056d)))) (q (q (q (w 0x10fc00380ba808f 0x106a026c2110096 0xa6c0dc80050c96 0x1e240ba87ce800b) (w 0x17617e879480b3 0x1e72030c1990d75 0x1b1a031c24505ce 0xe7c1b240658a3a)) (q (w 0x1b64fa89e680cf 0x1be3df84571179 0x462039c51d0cf9 0x6b40014075908a) (w 0x213c1748a6880f3 0x3e007800280f7 0x19a4001801f0cd5 0x1e603c867080ff))) (q (q (w 0x19b2040cad10005 0x12c05e807100f2 0x117418e87d080f3 0x21603c8003018a) (w 0xce420f80090cf6 0x29e06d86330096 0x3140e680a9039d 0x131c52640a98006)) (q (w 0x82403181830a0e 0xac3ba895f0152 0xce420f80790e32 0x18cc12284f70372) (w 0xda400740a7814e 0xbe428540ad8cde 0x3142238317011e 0x23e02580790006)))))))) (q (q (q (q (q (q (q (w 0x2c60dc80b30151 0x5400180c51185 0x560dc81cf039a 0x1e404784470019) (w 0x29c335408f8096 0x2e610286a4816b 0x2b2c15c884f00cd 0x20ac08083190086)) (q (w 0x15fc2d18003018a 0x4bc117885b0b42 0xb2c2458017079a 0xce435a885b002a) (w 0xf340dc88ff0012 0x14c200bc04b00f2 0x81c1368271036a 0x1bfc00a810b047a))) (q (q (w 0xf3427b83e1099a 0x19ec021c0030096 0x147c0538339002e 0x12c004841f00f2) (w 0x3a00bc4c90cd2 0x2b4001400f8216 0xc05a80170216 0x26540f186a6802f)) (q (w 0x20ec3d688f6814f 0x1b1c0e186b70656 0x77c28e83e1014e 0x1e433784df0096) (w 0x1b2a053c017083e 0x18c4c882310062 0x13ac4bd845b0236 0xac167895f0192)))) (q (q (q (w 0x19ec4c787f7048a 0x147400180c5014e 0x5c20f807907c2 0x186c02e40318096) (w 0xf344428447001a 0x9140258079122e 0xe6c0f5856880bb 0x111c18b80c100a6)) (q (w 0x17406486cf004e 0x26ac3ba895f0ebe 0x19ec3fb82450056 0x3140188417014e) (w 0xf840dc851d0006 0x12c00b841f00f2 0x107c03c80170016 0x1cc025402b8096))) (q (q (w 0x21c3184031802e 0x17c0598967073a 0x137c01583cd0086 0x1e42698231045e) (w 0xc2c3378031083e 0x107c03c800b002e 0xd5a015c04b002e 0xc542748acd0806)) (q (w 0x12c01584c90d2a 0x107c03c8031079a 0x1fba018c0170cf6 0xc2015c02b002e) (w 0x2c337802b0046 0x12c20f8079002e 0x5c04286ae802f 0x1774033868e8047))))) (q (q (q (q (w 0x1fac1e583c70b46 0x8443a08015047e 0x314495855d0bf6 0x8c33581b90006) (w 0x57c02c40158672 0x161c55a878904d6 0xc340d88a8f058e 0x6e4495831707ce)) (q (w 0xea2011c3c70796 0x144416981a707fe 0xf2c0118049056e 0x8e14d8003018a) (w 0x97418b830d1405 0x2b2413183310092 0x1ad449580230df2 0x31400a87b70072))) (q (q (w 0x6e419c80170006 0x62200ac04b0012 0x6043a1818705d6 0xca011c1b90262) (w 0x19ac00180c5000a 0x12c004867b00f2 0x113c3744015802a 0xc37686ef011e)) (q (w 0x265a015c25b002e 0xc06280b10756 0xc6025843f107e 0x414006844f0ced) (w 0x96c0dc80030e06 0x14018867d0596 0x31421f829b0046 0xce4004802b0006)))) (q (q (q (w 0x12c004867b0096 0x8f40d2400d802a 0xdbc04080a50e32 0x19c40738003022e) (w 0x19bc0ef8015001a 0x1dc0278080801b 0x5c33a40158006 0x192c41881b08047)) (q (w 0x29e2015c29b1082 0xac2ad80a90376 0x1e7c42c89250306 0x84419c83ff081e) (w 0x1c6c2af808a8057 0x603480010052 0x114054803d00d9 0xdc023803f0002))) (q (q (w 0x600180c50536 0x10fc10883390056 0x3433580230096 0x5608680148053) (w 0x19c4001836f0cd2 0x2433d800d0052 0x3433440298096 0x19f422780028057)) (q (w 0x81c05c40318052 0x44345804701ee 0x37c18b835d0faa 0x131437786f30536) (w 0xce400b84cd0062 0x7c3388009001a 0x12c00180290056 0x342628088801b)))))) (q (q (q (q (q (w 0x19ec00b804b0056 0x36337804b0012 0x1abc349822f0405 0x15a2008c04b13fa) (w 0x4150845915f2 0x8c49b88c905ca 0xb4400889950422 0xce400b83cd10b6)) (q (w 0x600684d30096 0x1a4c002c005005d 0x1e40268003018a 0x2433d800d0002) (w 0x2be42d840018096 0x11dc14287f90b1e 0x1a7417287310536 0x5c02583cd0086))) (q (q (w 0xc06280048023 0x4403c867100fe 0x12c004800d0672 0x2433d800104b6) (w 0x255402540018096 0xc1b78014800b 0x3401180050ce2 0x12c004867b0002)) (q (w 0x119455640018cde 0x4496804a800b 0x2643180018cde 0xc06280190cd1) (w 0xd4c004866b001b 0x266400140098002 0x2600480010cf6 0x3600083530019)))) (q (q (q (w 0x24025800b0001 0x148c07489b28023 0x43401280a90d82 0x6e400186bb06d6) (w 0x1b144f4828a802b 0x257c1a98003018a 0x2d4c2b640198002 0xcbc38f84d9004e)) (q (w 0xc9c32085450bfa 0x544f480b707fe 0x26ac475895f0032 0xc06281b9048a) (w 0xd4c00880bd0012 0x36c33586690002 0x19aa004c00106a6 0xd4c06d8009001a))) (q (q (w 0x10fc02540098002 0x2600480170cea 0x36000800f0005 0x4025800b06d2) (w 0x19c2005c0090006 0x4001800d06d6 0x426580090016 0x1e7c57c88208003)) (q (w 0x1eac591821a8007 0x2600082450f0a 0x52c513882908f9 0x10fc14d8aaf0486) (w 0xc82005c0af0d1a 0x5dc33d400d8a6e 0xf84006400f8002 0x101c000800c8023))))) (q (q (q (q (w 0x412d84c3099a 0x560008176801b 0x4200bc0210cd5 0x183a008c00104b6) (w 0x15455c40198002 0x91407e855311ce 0x5b403e401f89a6 0x152c5054021815e)) (q (w 0xccc1af86890bba 0x34c0c98aa5011a 0x3f44bb872b12d6 0x8e00080af1052) (w 0x2922012c43f01e9 0xe5c2cb8781087e 0xfb442f885b00ce 0x134c1e689fd05a2))) (q (q (w 0xa61e6894d004f 0x409480a103b1 0x41dc84428057 0xc628e8678805f) (w 0x4e4020846d0345 0x164429f85ab09aa 0x234c48489070c86 0x7dc09787591452)) (q (w 0x5841ce839b0436 0x16ac0d140338002 0x16c3e485c70612 0xfb41f883cf07f6) (w 0x22640b080ab0066 0x22242088267110e 0xce07e82450f22 0xea01bc8890c39)))) (q (q (q (w 0x25c00e403b93ee 0x75200ec0010b3e 0x40ec403d8002 0x10600081d6807f) (w 0x28a021c0010141 0x411640458002 0x12e0008238808f 0x5c2026c00102dd)) (q (w 0x42f9404f8002 0x156000859a80a7 0x209a02cc0010435 0x4048405b8002) (w 0x17e000883c80bb 0x25e2031c0011239 0x43e540698002 0x1de000809280db))) (q (q (w 0x7e203cc001080d 0x4480407d8002 0x206000809680ff 0x210a042c001013d) (w 0x412840878002 0x22e00081288113 0x2f22046c0011269 0x4093408f8002)) (q (w 0x15e00080568123 0x1c3a049c0010135 0x416140978002 0x600087248137) (w 0xae045802b00d9 0x1ce410582130a2d 0x1412036c5bf0dfe 0x19ea045c4d90702))))))) (q (q (q (q (q (q (w 0x1f245324017802e 0xf54300860b0a7a 0x136421582ed0946 0x1d4405584ab095a) (w 0x11b45318503110e 0x15d443c89a8813f 0xb1c0df820b1166 0x19436140a18ad2)) (q (w 0x24c07780e080cb 0xda40428905013a 0x216326802b0b9e 0x19a2049c66d0cde) (w 0x5742a4401f803e 0x2dec3ac85e50852 0x5341ff80591452 0x1d7c44c88870cea))) (q (q (w 0x2ac55c826702c2 0x3f433982450822 0x18bc3d5409d8056 0xac334809d083e) (w 0x24c335801f0cf2 0x26ec58f401f8ce2 0x20440968269048e 0x1a2c46b8b5b11a6)) (q (w 0x26ec2d0409389a6 0x24c06b409d8d16 0x24e01580570ce6 0xfe0228091007d) (w 0x1b22022c093003d 0x11600f80450996 0x7c02284cb0d51 0x2456087aa803f)))) (q (q (q (w 0x1a8c46b809c8013 0x6740cb80090022 0xc5c223894d06aa 0x122427b808501fa) (w 0x19bc3368679003e 0x19bc265866b0ce2 0x18c02f867a8013 0x2401586730c9a)) (q (w 0x2bdc49487e28023 0x238c2eb877c803f 0xbcc1ea8b4f0c0a 0x22c4a5873b16c6) (w 0x11614082450726 0x19a2008c0110ce1 0x10a41d040338066 0x3540db8a290eb2))) (q (q (w 0x22643a38059105e 0x1e4413387990df6 0x1661408245110e 0x2400880330ce1) (w 0xda008c66b0cf2 0xce1e7839b07ca 0xac06b805f0ce5 0x19e433880110012)) (q (w 0x2403f866c8013 0xde00c80088023 0xcc0a7894b11a9 0x14c33d86370726) (w 0x21c140805f11ba 0xdc01586730c5e 0x19c42ab80090022 0xa1c22687968013))))) (q (q (q (q (w 0x19e4004866e8023 0xce01586728013 0x2633784bd0011 0x19ea01bc0431209) (w 0x1b8c35682ad132a 0xbd400440538056 0x263c1228004810b 0x21400483cd06a6)) (q (w 0x265400440058cf6 0x215c49f807c810b 0x1bfc39882c90492 0x241e686b3052a) (w 0x21401583ff083e 0x160048053000a 0xd4c4c7874d0d7d 0x19ec00280150012))) (q (q (w 0x16a002c009108a 0x26543354053827e 0x1d2002c0050012 0x2433c867b00c6) (w 0xac4aa869a80c7 0x215c168800280eb 0x10dc1ff86ff0482 0xe03a84d3079a)) (q (w 0x14431d80ff004d 0x9a028c69d00a6 0x1ba2013c05100ae 0x1afa013c02711da) (w 0x15c26483cd03f6 0xc32680270cd2 0x1a4c4aa821e8007 0x20cc0f740038006)))) (q (q (q (w 0x1da402d83cd027a 0x42436140278136 0x1a8402b8661004e 0x2403180030d66) (w 0x35c0094003800a 0x24002867906a6 0x2407e8028804f 0x9c00180050cd6)) (q (w 0xe4c1bd834a8053 0x241a980430ffa 0x14448786c280a3 0x9c01486b301fa) (w 0x241e68003018a 0x1d840ca86a68007 0x25f426683cd001e 0xa600483530006))) (q (q (w 0xa400a80d70d45 0x5425f8694802b 0x241a9897d0052 0xfc01b40158006) (w 0x194c1b880298056 0xde00a8003010a 0xdc4ca81110d5d 0x5400184bb0012)) (q (w 0x265401d86a6806f 0x1c04353403b8012 0x241e680af132a 0x5400180370076) (w 0x6a423489fc806f 0xa402d804d099e 0xa6015804309be 0x12fc34f403b8012)))))) (q (q (q (q (q (w 0x54001803b007f 0x15c1f6403b806e 0x19b41ce83cd0cd2 0x1344ab87dc809b) (w 0x19b2026c3cd0cda 0x2402680fd0212 0x5401b803b0cd6 0x5603f80038006)) (q (w 0x1b0c01bc3d70cf5 0xee00a8009108a 0x13601587c10d79 0x13402f84c90d7d) (w 0xac1a9831512aa 0xec00c80210cf2 0x560018009002a 0x660348347011d))) (q (q (w 0x1fc1bb893b0d81 0x54046835303c6 0x1a8a010c0090006 0xfc49d84bf0032) (w 0x541a9897d0cda 0x6601080090006 0x1ba2014c029007d 0x12ec336893b12ae)) (q (w 0xa41a9808d06ee 0xc00a80210032 0x170a001c009079a 0x2a14450855105a2) (w 0x112c26983cd0882 0x250426486ea802b 0x1401980150d42 0x9c0018009079a)))) (q (q (q (w 0x1084149865c800b 0xa9c09040198976 0x12ec24483cd09ee 0x3c26f85350032) (w 0xc244800909ee 0xf342fb400f800a 0x13344be87610d4e 0x241a98003000a)) (q (w 0x142434a4019801e 0x1af421a83cd0032 0x14266897d0ec2 0x3c00483530006) (w 0x78c48940198056 0x3c00284cd0012 0x2384537400f8006 0x640028009001e))) (q (q (w 0x3e03f80058006 0xdc3618521009d 0x24422867b008e 0x3c00280030912) (w 0x6cc3f640198056 0x137c046825b0002 0x117c35e40018056 0x1eec33640218056)) (q (w 0x1a010c3cd0042 0x1b8c35e869b012a 0x6c2a640278056 0x5436186a1121e) (w 0x13dc2988021004e 0x426f8489079a 0xc002800f0032 0x238436f40018012))))) (q (q (q (q (w 0x250435f40058056 0x12ec00283cd0f76 0xc00780190002 0x2122000c6710012) (w 0x7b406384b51486 0x22640c182690eea 0xbcc122800107c2 0xe2698b630e7a)) (q (w 0x72002c43700dd 0x41b58077021a 0x26337867b0c9a 0x25c01a805d031d) (w 0xf141b58081021a 0x155c12280010dfe 0x26326866f0012 0x1934004808d0cd5))) (q (q (w 0x5603c8000801f 0x12c02c80bf0721 0xcc00a866d0cf6 0x95a00ac001001e) (w 0xffc0418bb50b92 0x1b4424832d0116 0xf8400189290142 0x1ce437f82f30002)) (q (w 0xcc44384d30aa6 0x19b200cc245001e 0x400c801b80f2 0x2d5c10588008033) (w 0xc2a987e3058a 0x41f087391252 0x134c1228033001e 0x5400c84370036)))) (q (q (q (w 0x19a2001c0330002 0x1a52007c00301ae 0x56265800100f2 0x7c57b807b028d) (w 0x2d6c00083e10f7a 0x66015892909a6 0x2bdc123807b0ad1 0x41f0801f0502)) (q (w 0x235c49484d316b6 0xcc00a801900ae 0xe3358003001e 0x44c04381ab1039) (w 0x3e00081b50a5e 0x19e433b866f0006 0x2001c66f097a 0x19e43268003042e))) (q (q (w 0xbbc2148aae802b 0x6638a824510f6 0xc50f80330cd2 0x76001866b006e) (w 0x2abc21481590071 0x2bc1228a6303da 0x62009c3530026 0x660198003015e)) (q (w 0x4e00180d70025 0xcc40e48055096d 0xa842b48a670b3a 0x19d41ff800503ca) (w 0x7402b84c911ae 0x134c5ad801904b6 0x1600980330006 0x19aa007c00f0039))))))))) (q (q (q (q (q (w 0x1400780011262 0x1942002c679002a 0xc32e865501e6 0x13441b688370976) (w 0x140008529097e 0x287c500866c801f 0x12fc268836d0976 0xc002800f0a52)) (q (w 0x1b7a001c6770002 0xac001869b1582 0xc244800c800b 0x19b404f8674801b) (w 0x91400083e1001a 0x2342007c0090006 0x4419f88fb0132 0x81c0b58045068a))) (q (q (w 0xc00083e10882 0x29c40f640118502 0x29a415f802d0196 0x4e14088870506) (w 0x123c24987d716c5 0x99c13281970026 0x3433682810022 0x221c33d800f083e)) (q (w 0x240198441048a 0x2633c86690006 0x182c1ea88071605 0x11d423982cd0a96) (w 0x91456086ff0e72 0x24001800107c2 0x191c34a400d8056 0x11d4105821300f2)))) (q (q (q (w 0x1e9424b8abd150a 0x1224000869b0c56 0x3401584d30006 0x2626586790012) (w 0x19d4122899b0005 0x19bc25e8008801b 0x19a400080170013 0x24000806b0996)) (q (w 0x22400d80008013 0x19bc00480330006 0x102007c0370013 0x2af4103866d0086) (w 0x1c400180330896 0x19e4007c00f0012 0x41b6802e8023 0xfbc00440138022))) (q (q (w 0x3625d800d002b 0x91c120819d0ea9 0x22544cd8943104a 0x12ec002800d0d3a) (w 0x4c00180150022 0x7743c98060800b 0x41f088450cf6 0xa000c00f0012)) (q (w 0x23d401e40099142 0xcc2258009040e 0x19d400280010006 0x42000c0110976) (w 0x36c000c001097e 0x4039888d0007 0x152c0cd40058cf2 0x261cb80670ad2))))) (q (q (q (w 0x241f6896d1665 0x5cc34089271222 0x2607f843707fe 0xc5c1c281b11409) (w 0x24940048049060a 0x26000843707fe 0x2433881ad0c99 0xc0038065000a)) (q (w 0x19a40008033086e 0x1c011800a8013 0x40128001086e 0xcc00280090cd2) (w 0x19f2001c6790006 0xc26280058002 0x12001c0050bc6 0x1fc33580030972))) (q (w 0xc2001c00100ca 0x1dc400280030672 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h64 h79 h92 h100 h116 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1475 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3752⟩,⟨Z473,(R u36 Z1726 36),Z2839,Z4035⟩,⟨(R (R Z798 u14 14) u15 15),Z2009,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3475,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1530,Z2604,Z3821⟩,⟨(R u78 Z504 78),Z1782,(R Z2907 u116 116),Z4062⟩,⟨Z903,Z2045,Z3303,Z903⟩,⟨(R Z1203 u20 20),Z2346,Z3524,(R Z1203 u20 20)⟩⟩,⟨⟨Z152,Z1557,Z2658,Z3910⟩,⟨Z547,(R u37 Z1873 37),(R u123 (R u121 Z3036 121) 123),Z4120⟩,⟨(R u84 Z971 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322,(R u84 Z971 84)⟩,⟨(R u57 Z1251 57),(R u78 Z2374 78),Z3610,(R u57 Z1251 57)⟩⟩,⟨⟨Z400,Z1614,Z2790,Z3937⟩,⟨(R Z617 u92 92),(R u101 Z1937 101),Z3166,Z4144⟩,⟨(R u21 Z1078 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422,(R u21 Z1078 21)⟩,⟨Z1352,Z2435,Z3665,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1501,Z2551,Z3756⟩,⟨(R Z480 u14 14),Z1730,Z2859,Z4043⟩,⟨(R u78 Z814 78),Z2019,(R Z3261 u125 125),(R u78 Z814 78)⟩,⟨(R Z1154 u151 151),(R u37 Z2287 37),Z3495,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z90 1),Z1537,Z2613,Z3825⟩,⟨Z516,(R (R Z1815 u97 97) u100 100),(R Z2911 u116 116),Z4069⟩,⟨(R u84 Z924 84),Z2057,Z3307,(R u84 Z924 84)⟩,⟨(R u84 Z1215 84),(R Z2354 u14 14),Z3547,(R u84 Z1215 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1566,Z2753,Z3916⟩,⟨Z567,(R u101 Z1889 101),(R u123 (R u121 Z3040 121) 123),Z4124⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z2164 u105 105) u122 122),Z3327,(R (R u84 Z1038 84) u116 116)⟩,⟨Z1296,Z2385,Z3632,Z1296⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2804 u117 117),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u78 Z698 78),(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4150⟩,⟨(R u21 Z1083 21),Z2253,Z3428,(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2450,Z3689,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1513,(R (R Z2565 u58 58) u178 178),Z3773⟩,⟨Z488,(R (R Z1760 u97 97) u100 100),Z2872,Z4049⟩,⟨(R u78 Z818 78),(R u36 Z2024 36),Z3294,(R u78 Z818 78)⟩,⟨(R u85 Z1169 85),(R (R Z2325 u105 105) u125 125),Z3501,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1541,(R (R Z2619 u59 59) u179 179),Z3871⟩,⟨Z528,(R u36 Z1824 36),(R u57 Z2926 57),Z4075⟩,⟨Z954,(R u57 Z2076 57),Z3311,Z954⟩,⟨Z1223,(R u78 Z2359 78),Z3557,Z1223⟩⟩,⟨⟨(R u84 Z184 84),Z1580,Z2767,Z3924⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1908 37),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4131⟩,⟨(R u21 Z1044 21),(R Z2169 u122 122),Z3357,(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3642,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1655 u92 92),Z2813,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u78 Z714 78),(R u37 Z1971 37),(R (R Z3207 u122 122) u125 125),Z4163⟩,⟨(R u85 Z1109 85),Z2265,Z3445,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1524 u14 14),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3814⟩,⟨(R u78 Z498 78),(R u36 Z1771 36),(R (R Z2884 u64 64) u184 184),Z4056⟩,⟨Z823,(R u36 Z2029 36),Z3299,Z823⟩,⟨Z1192,Z2335,Z3517,Z1192⟩⟩,⟨⟨(R u65 Z126 65),(R u78 Z1545 78),(R u36 Z2650 36),Z3901⟩,⟨(R Z538 u15 15),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u123 (R u121 Z3026 121) 123),Z4114⟩,⟨(R (R Z959 u17 17) u20 20),Z2117,Z3317,(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 Z1239 57),(R u78 Z2368 78),Z3603,(R u57 Z1239 57)⟩⟩,⟨⟨Z370,Z1588,Z2771,Z3931⟩,⟨(R Z612 u92 92),(R u37 Z1914 37),(R u57 Z3117 57),Z4137⟩,⟨(R u85 Z1060 85),Z2185,Z3415,(R u85 Z1060 85)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2409,Z3649,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z459,Z1712,Z2824,(R (R Z3978 u15 15) u79 79)⟩,⟨Z794,(R Z1983 u167 167),Z3225,Z794⟩,⟨(R u21 Z1130 21),(R Z2273 u100 100),Z3470,(R u21 Z1130 21)⟩,⟨(R u21 Z1458 21),Z2485,Z3745,(R u21 Z1458 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1481 85),Z2541,Z3753⟩,⟨Z474,(R u36 Z1727 36),Z2840,Z4039⟩,⟨(R (R Z799 u14 14) u15 15),Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1142 21),(R u37 Z2281 37),Z3488,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u78 Z1532 78),Z2606,Z3822⟩,⟨Z505,Z1785,(R Z2908 u116 116),Z4063⟩,⟨(R (R Z904 u17 17) u20 20),Z2046,Z3304,(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1205 u20 20),(R Z2351 u14 14),Z3525,(R Z1205 u20 20)⟩⟩,⟨⟨(R u36 Z154 36),Z1558,(R u36 Z2659 36),Z3911⟩,⟨Z548,(R u37 Z1875 37),(R u123 (R u121 Z3037 121) 123),Z4121⟩,⟨(R u84 Z1027 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323,(R u84 Z1027 84)⟩,⟨(R Z1256 u17 17),(R u78 Z2375 78),Z3611,(R Z1256 u17 17)⟩⟩,⟨⟨Z404,Z1620,Z2793,Z3938⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1939 101),Z3178,Z4145⟩,⟨(R u21 Z1079 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424,(R u21 Z1079 21)⟩,⟨Z1353,Z2437,Z3666,Z1353⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1504,Z2560,Z3757⟩,⟨(R Z481 u14 14),Z1732,Z2862,Z4046⟩,⟨(R u78 Z815 78),Z2020,Z3291,(R u78 Z815 78)⟩,⟨(R u85 Z1156 85),(R u37 Z2290 37),Z3496,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u78 Z1538 78),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z520,(R u36 Z1819 36),(R u57 Z2923 57),Z4070⟩,⟨(R u84 Z925 84),(R u57 Z2067 57),Z3308,(R u84 Z925 84)⟩,⟨Z1217,(R Z2355 u14 14),Z3550,Z1217⟩⟩,⟨⟨(R u84 Z175 84),Z1571,Z2764,Z3917⟩,⟨Z570,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3041 121) 123),Z4125⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R Z2166 u105 105) u122 122),Z3328,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1305,Z2387,Z3635,Z1305⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u78 Z700 78),(R u37 Z1961 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4151⟩,⟨(R u21 Z1085 21),Z2256,Z3430,(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3694,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1515,(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨(R u78 Z491 78),(R (R Z1761 u97 97) u100 100),Z2875,Z4050⟩,⟨(R u78 Z819 78),Z2025,Z3295,(R u78 Z819 78)⟩,⟨Z1182,Z2329,Z3503,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1542 78),(R (R Z2643 u113 113) u116 116),Z3872⟩,⟨Z532,(R u36 Z1825 36),(R u57 Z2927 57),Z4076⟩,⟨Z955,(R u57 Z2080 57),Z3312,Z955⟩,⟨(R u84 Z1225 84),Z2361,Z3560,(R u84 Z1225 84)⟩⟩,⟨⟨(R u78 Z284 78),Z1583,Z2768,Z3925⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1910 37),(R u57 Z3106 57),Z4132⟩,⟨(R u21 Z1046 21),Z2170,Z3385,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3644,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z421 1),Z1656,Z2814,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u78 Z720 78),(R u37 Z1972 37),(R (R Z3209 u122 122) u125 125),Z4164⟩,⟨(R u85 Z1111 85),Z2268,Z3447,(R u85 Z1111 85)⟩,⟨(R u21 Z1452 21),Z2482,Z3706,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1525 u14 14),(R (R Z2592 u113 113) u122 122),Z3816⟩,⟨Z499,(R u36 Z1773 36),(R (R Z2885 u64 64) u184 184),Z4057⟩,⟨Z883,(R u36 Z2030 36),Z3300,Z883⟩,⟨Z1196,Z2340,Z3519,Z1196⟩⟩,⟨⟨Z141,(R u78 Z1546 78),Z2652,Z3902⟩,⟨Z541,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u123 (R u121 Z3027 121) 123),Z4115⟩,⟨(R (R Z960 u17 17) u20 20),Z2124,Z3318,(R (R Z960 u17 17) u20 20)⟩,⟨(R u57 Z1242 57),Z2369,Z3604,(R u57 Z1242 57)⟩⟩,⟨⟨Z372,Z1606,(R Z2776 u53 53),Z3932⟩,⟨Z613,(R Z1931 u166 166),(R u57 Z3118 57),Z4139⟩,⟨(R u85 Z1066 85),Z2188,Z3417,(R u85 Z1066 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2411,Z3651,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z462,(R u36 Z1723 36),(R Z2829 u53 53),(R (R Z3979 u15 15) u79 79)⟩,⟨Z795,(R u101 Z1985 101),Z3226,Z795⟩,⟨(R u21 Z1131 21),(R Z2274 u100 100),Z3471,(R u21 Z1131 21)⟩,⟨(R u21 Z1461 21),Z2486,Z3746,(R u21 Z1461 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1487 85),Z2547,Z3754⟩,⟨Z475,(R u36 Z1728 36),Z2841,Z4041⟩,⟨(R (R Z800 u14 14) u15 15),(R u36 Z2016 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z800 u14 14) u15 15)⟩,⟨(R u21 Z1143 21),(R u37 Z2284 37),Z3489,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,Z2607,Z3823⟩,⟨Z512,(R Z1791 u33 33),Z2909,Z4064⟩,⟨(R (R Z906 u17 17) u20 20),Z2051,Z3305,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1213 84),(R Z2352 u14 14),Z3545,(R u84 Z1213 84)⟩⟩,⟨⟨(R u36 Z156 36),Z1560,(R u36 Z2661 36),Z3914⟩,⟨Z565,(R u37 Z1879 37),(R u123 (R u121 Z3038 121) 123),Z4122⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1288,Z2382,Z3612,Z1288⟩⟩,⟨⟨Z405,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2794,Z3939⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4146⟩,⟨(R u21 Z1080 21),(R Z2218 u105 105),Z3425,(R u21 Z1080 21)⟩,⟨Z1358,Z2439,Z3668,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1507,(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R Z484 u14 14),(R Z1737 u33 33),Z2863,Z4047⟩,⟨(R u78 Z816 78),(R u36 Z2022 36),Z3292,(R u78 Z816 78)⟩,⟨(R u85 Z1166 85),(R u37 Z2291 37),Z3498,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1539,(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z521,(R u36 Z1821 36),(R u57 Z2924 57),Z4071⟩,⟨(R Z934 u81 81),(R u57 Z2070 57),Z3309,(R Z934 u81 81)⟩,⟨(R u84 Z1219 84),Z2356,Z3551,(R u84 Z1219 84)⟩⟩,⟨⟨Z178,(R Z1574 u15 15),Z2765,(R (R Z3919 u15 15) u79 79)⟩,⟨Z576,(R u37 Z1906 37),Z3052,Z4126⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R Z2167 u105 105) u122 122),Z3351,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3639,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1653 u92 92),Z2811,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u78 Z709 78),(R u37 Z1969 37),(R (R Z3205 u122 122) u125 125),Z4152⟩,⟨(R u85 Z1106 85),Z2261,Z3441,(R u85 Z1106 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3697,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1518,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3810⟩,⟨(R u78 Z496 78),Z1765,(R (R Z2880 u64 64) u184 184),Z4054⟩,⟨Z820,Z2026,Z3296,Z820⟩,⟨Z1190,Z2330,Z3505,Z1190⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1543 78),Z2648,Z3895⟩,⟨(R Z533 u15 15),(R u36 Z1831 36),(R u57 Z2928 57),Z4077⟩,⟨Z956,(R u57 Z2083 57),Z3314,Z956⟩,⟨(R u84 Z1226 84),Z2366,Z3598,(R u84 Z1226 84)⟩⟩,⟨⟨(R u78 Z287 78),Z1584,Z2769,Z3929⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1911 37),(R u57 Z3111 57),Z4133⟩,⟨(R u21 Z1050 21),Z2181,Z3412,(R u21 Z1050 21)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2404 u15 15),Z3645,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R Z429 u137 137),(R Z1657 u92 92),Z2815,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u78 Z723 78),(R u37 Z1973 37),(R Z3210 u122 122),Z4165⟩,⟨(R u85 Z1112 85),(R Z2270 u100 100),Z3449,(R u85 Z1112 85)⟩,⟨(R u21 Z1455 21),Z2483,Z3742,(R u21 Z1455 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1527,(R (R Z2593 u116 116) u122 122),Z3817⟩,⟨Z500,(R u36 Z1774 36),Z2888,Z4058⟩,⟨Z900,Z2031,Z3301,Z900⟩,⟨Z1197,Z2341,Z3521,Z1197⟩⟩,⟨⟨(R u36 Z148 36),Z1553,(R u36 Z2653 36),Z3903⟩,⟨Z542,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u123 (R u121 Z3028 121) 123),Z4116⟩,⟨(R u84 Z967 84),Z2135,Z3319,(R u84 Z967 84)⟩,⟨(R u57 Z1245 57),(R u78 Z2371 78),Z3608,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z376 u136 136),Z1608,(R Z2777 u53 53),Z3933⟩,⟨(R Z614 u92 92),(R u101 Z1934 101),(R Z3129 u53 53),Z4140⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3418,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2413,Z3661,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z463,(R u36 Z1724 36),(R Z2830 u53 53),(R (R Z3980 u15 15) u79 79)⟩,⟨Z796,(R u101 Z1986 101),Z3227,Z796⟩,⟨(R u21 Z1133 21),(R Z2275 u100 100),Z3472,(R u21 Z1133 21)⟩,⟨(R u21 Z1462 21),Z2487,Z3747,(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1500,Z2548,Z3755⟩,⟨Z479,Z1729,Z2842,Z4042⟩,⟨(R (R Z801 u14 14) u15 15),(R u36 Z2017 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1144 21),(R u37 Z2285 37),Z3491,(R u21 Z1144 21)⟩⟩,⟨⟨Z88,(R u78 Z1536 78),Z2610,Z3824⟩,⟨Z515,(R (R Z1813 u97 97) u100 100),(R Z2910 u116 116),Z4068⟩,⟨(R u84 Z923 84),Z2052,Z3306,(R u84 Z923 84)⟩,⟨(R u84 Z1214 84),(R Z2353 u14 14),Z3546,(R u84 Z1214 84)⟩⟩,⟨⟨(R u36 Z159 36),Z1562,(R u36 Z2664 36),Z3915⟩,⟨Z566,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u123 (R u121 Z3039 121) 123),Z4123⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2156,Z3326,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1294,Z2383,Z3613,Z1294⟩⟩,⟨⟨Z406,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2802 u117 117),(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4147⟩,⟨(R u21 Z1081 21),Z2250,Z3427,(R u21 Z1081 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2444,Z3670,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1511,(R (R Z2563 u58 58) u178 178),Z3769⟩,⟨(R u78 Z486 78),Z1755,Z2869,Z4048⟩,⟨(R u78 Z817 78),(R u36 Z2023 36),Z3293,(R u78 Z817 78)⟩,⟨(R u85 Z1167 85),(R Z2299 u173 173),Z3500,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1540 78),(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z522,(R u36 Z1822 36),(R u57 Z2925 57),Z4072⟩,⟨Z936,(R u57 Z2074 57),Z3310,Z936⟩,⟨(R u84 Z1221 84),Z2358,Z3555,(R u84 Z1221 84)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1577 u15 15),Z2766,Z3923⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u123 Z3084 123),Z4129⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R Z2168 u105 105) u122 122),Z3352,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3641,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1654 u92 92),Z2812,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u78 Z713 78),(R u37 Z1970 37),(R (R Z3206 u122 122) u125 125),Z4153⟩,⟨(R u85 Z1107 85),Z2262,Z3443,(R u85 Z1107 85)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3701,(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1521 u14 14),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3813⟩,⟨(R u78 Z497 78),(R u36 Z1770 36),(R (R Z2881 u64 64) u184 184),Z4055⟩,⟨Z822,(R u36 Z2028 36),Z3297,Z822⟩,⟨Z1191,Z2332,Z3506,Z1191⟩⟩,⟨⟨(R u65 Z118 65),Z1544,Z2649,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z534 u15 15),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4078⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2086 u33 33),Z3315,(R (R Z957 u17 17) u20 20)⟩,⟨Z1228,Z2367,Z3602,Z1228⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1586,Z2770,Z3930⟩,⟨Z600,(R u37 Z1913 37),(R u57 Z3112 57),Z4134⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2183,Z3413,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2406 u15 15),Z3647,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1658 u92 92),Z2823,(R (R Z3977 u15 15) u79 79)⟩,⟨Z777,(R u37 Z1974 37),Z3211,Z4167⟩,⟨Z1129,(R Z2271 u100 100),Z3469,Z1129⟩,⟨(R u21 Z1456 21),Z2484,Z3743,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u78 Z1529 78),Z2594,Z3820⟩,⟨Z501,(R u36 Z1775 36),Z2901,Z4061⟩,⟨Z901,Z2035,Z3302,Z901⟩,⟨Z1202,Z2343,Z3522,Z1202⟩⟩,⟨⟨(R u36 Z150 36),Z1554,(R u36 Z2655 36),Z3909⟩,⟨Z546,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u123 (R u121 Z3029 121) 123),Z4117⟩,⟨(R u84 Z969 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,(R u84 Z969 84)⟩,⟨(R u57 Z1248 57),Z2372,Z3609,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z377 u136 136),Z1609,(R Z2778 u53 53),Z3936⟩,⟨(R Z616 u92 92),(R u101 Z1936 101),Z3158,Z4141⟩,⟨(R u21 Z1077 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420,(R u21 Z1077 21)⟩,⟨Z1341,Z2416,Z3663,Z1341⟩⟩,⟨⟨Z469,(R u36 Z1725 36),(R Z2832 u53 53),Z4034⟩,⟨Z797,(R u101 Z1987 101),Z3231,Z797⟩,⟨(R u21 Z1140 21),Z2276,Z3473,(R u21 Z1140 21)⟩,⟨(R Z1470 u157 157),(R u57 Z2490 57),Z3749,(R Z1470 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2599041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15772319828) (lf 155653) (lf 155653)) (lf 16711606441) (lf 14967070875) (lf 9482770504547611443392)) (node (lf 113261375774854) (lf 125907840311429) (lf 53332690051153) (lf 3211591)) (node (lf 52231030431767) (lf 6241755205) (lf 139104396091621) (lf 3539313)) (node (lf 11611185293) (lf 5704933395) (lf 1859795) (lf 14362673238))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 4362510381) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 14161207443) (lf 118211393167559) (lf 1859683) (lf 3375445)) (node (lf 1466531) (lf 6375989319) (lf 62129856897071) (lf 3408255)) (node (lf 12819226791) (lf 117112149942421) (lf 16846119099) (lf 15772057652))) (node (node (lf 2617434119) (lf 140200686117051) (lf 139103053652125) (lf 3359007)) (node (lf 117108525670547) (lf 57729796874249) (lf 1892455) (lf 3375457)) (node (lf 1324083581831888902) (lf 53331750412361) (lf 131407143362735) (lf 123155772080156)) (node (lf 97318390276241) (lf 122609976631495) (lf 1720444884832075838) (lf 16107618416))) (node (node (lf 4899086345) (lf 1859779) (lf 69825364418639) (lf 3211569)) (node (lf 118209782145171) (lf 972888033719779464) (lf 1621357445551800392) (lf 3457383)) (node (lf 385069) (lf 132506252353743) (lf 132507057660081) (lf 1376419)) (node (lf 3557187605) (lf 136903762026697) (lf 141304359002305) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 139652204838996) (lf 1335429) (lf 1335429)) (lf 105565331554472) (lf 53332555817045) (lf 3195139)) (node (lf 7674638247921714299016) (lf 8412670172895966150788) (lf 193520556818512) (lf 3424585)) (node (lf 10551960982613777367054) (lf 15906513101) (lf 139104396091565) (lf 3449251)) (node (lf 1433647) (lf 14698586323) (lf 17249018073) (lf 1376363))) (node (node (node (lf 11074117765) (lf 16107044971) (lf 11074117765) (lf 11074117765)) (lf 8389140509) (lf 139103053766869) (lf 3211535)) (node (lf 1220629) (lf 118210990497927) (lf 1876069) (lf 3490133)) (node (lf 55528894275589) (lf 7449731087) (lf 69826438291503) (lf 3539327)) (node (lf 16040583343) (lf 972894631594852500) (lf 1711436586065690716) (lf 139650057355316))) (node (node (lf 10134560903) (lf 140200551833775) (lf 53332690034775) (lf 3309861)) (node (lf 117110136283269) (lf 12101532530700077006856) (lf 13208364209916567142438) (lf 3490145)) (node (lf 127005875364007) (lf 53331750395977) (lf 9372022478413690945710) (lf 1376286)) (node (lf 132503030800529) (lf 999917878962176150) (lf 141304358887647) (lf 109964048269376))) (node (node (lf 110512261111943) (lf 55531042054213) (lf 123710025195735) (lf 3522869)) (node (lf 153933104447496) (lf 745551) (lf 1941739) (lf 3178861)) (node (lf 1532077) (lf 114912724066449) (lf 1153054011731607728) (lf 14228414548)) (node (lf 99517749035156) (lf 1117015867454570696) (lf 141304358904001) (lf 2031683)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 483355) (lf 53332555767885) (lf 3293443)) (node (lf 1204243) (lf 56630687899719) (lf 123709890961569) (lf 3162443)) (node (lf 123708011454609) (lf 15906611405) (lf 130307497500845) (lf 3391869)) (node (lf 7449485359) (lf 14698569875) (lf 8389615707) (lf 16912810108))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 1564735) (lf 139103322218709) (lf 3375385)) (node (lf 46732801122323) (lf 127008023044231) (lf 13134550210374361710628) (lf 3424599)) (node (lf 125905424130181) (lf 16040730831) (lf 140203907735783) (lf 16644177936)) (node (lf 62126769446959) (lf 1540282755446358086) (lf 1153060609606910172) (lf 13423263816))) (node (node (lf 13355901063) (lf 175926223028272) (lf 69825498701911) (lf 3326247)) (node (lf 2080563219) (lf 119311039013063) (lf 130857387704486) (lf 3391845)) (node (lf 11342766245) (lf 53331750363153) (lf 13577312605488510992464) (lf 14227767326)) (node (lf 12282405043) (lf 123709622509781) (lf 1153061709118554334) (lf 126456722931776))) (node (node (lf 110512261177481) (lf 97926681079912863791333380) (lf 140202833862863) (lf 3408193)) (node (lf 18790662152) (lf 1794253) (lf 1941613) (lf 3309935)) (node (lf 1417261) (lf 132506252353737) (lf 1007667) (lf 2031779)) (node (lf 12282290327) (lf 8255152219) (lf 141304224686305) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 1126004372998078618) (lf 68725987057693) (lf 3416479)) (node (lf 10403094675) (lf 56630687883271) (lf 9445746397716005191840) (lf 3293515)) (node (lf 319523) (lf 5436465223) (lf 9298226494919463764140) (lf 3506557)) (node (lf 7449600047) (lf 1531274456545771540) (lf 16980599003) (lf 109963242962996))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 69823350956079) (lf 139103322218653) (lf 3490073)) (node (lf 5704425477) (lf 1646665) (lf 129757741858980) (lf 3277149)) (node (lf 8412526040113757855906) (lf 16040845519) (lf 140203907735727) (lf 12215091228)) (node (lf 11216124826914795126800) (lf 122610110882003) (lf 140754468831452) (lf 15302312036))) (node (node (lf 1140924423) (lf 811075) (lf 69825498701855) (lf 3260715)) (node (lf 5838659591) (lf 119311039013001) (lf 62129454243941) (lf 3539301)) (node (lf 97318121808009) (lf 101553901283135817486237712) (lf 13577312604388730732592) (lf 2031646)) (node (lf 12550824083) (lf 136904298930391) (lf 1148555359906676926) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 117111478853765) (lf 1144037465621479638) (lf 3522881)) (node (lf 120409073885339) (lf 1794243) (lf 68727060930637) (lf 3441009)) (node (lf 368677) (lf 8855446076609906966728) (lf 1666398938913718322) (lf 1376323)) (node (lf 12282405033) (lf 16846135515) (lf 141303956119745) (lf 138551887888456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131955623329876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16711688373) (lf 14698569883) (lf 9482761497348356702400)) (node (lf 1187857) (lf 125908377182341) (lf 1585320401457348688) (lf 3227975)) (node (lf 10551960965571011592206) (lf 7315628109) (lf 132507057823949) (lf 3359091)) (node (lf 15906218149) (lf 6107619411) (lf 1859763) (lf 15033761888))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (lf 4362510365) (lf 123709890978005) (lf 3383707)) (node (lf 12013756563) (lf 127007486189767) (lf 6913040483) (lf 3391829)) (node (lf 1859747) (lf 7449731143) (lf 69826572574799) (lf 3441023)) (node (lf 11745419407) (lf 121510599237829) (lf 9372081034554964132026) (lf 131953475846196))) (node (node (lf 4764917767) (lf 140200686117047) (lf 8265136760400524181660) (lf 3522847)) (node (lf 117110136283283) (lf 12101532530700077023300) (lf 13208364209916567371846) (lf 3408225)) (node (lf 127005338443943) (lf 62127843434569) (lf 9372026984762366017742) (lf 16644276252)) (node (lf 132503030833321) (lf 118211661586583) (lf 1720444884831944766) (lf 2031798))) (node (node (lf 9740205138888510980100) (lf 1613893) (lf 52232641437727) (lf 3375413)) (node (lf 118209782145159) (lf 972891882211819656) (lf 893035) (lf 3506535)) (node (lf 876591) (lf 123709085573265) (lf 1153054011731837136) (lf 1490979)) (node (lf 1387137825643986964) (lf 136904298930377) (lf 141304358969585) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 15772336214) (lf 1597573) (lf 1597573)) (lf 136352328237236) (lf 68725987057755) (lf 3227907)) (node (lf 7674638256168252850316) (lf 1630279) (lf 193520556802128) (lf 3457353)) (node (lf 106113677893777) (lf 14832738501) (lf 132507057627309) (lf 3187075)) (node (lf 3288719399) (lf 14295916691) (lf 17181909208) (lf 1925288))) (node (node (node (lf 13221601413) (lf 2031723) (lf 13221601413) (lf 13221601413)) (lf 8389042221) (lf 121510733455517) (lf 3293455)) (node (lf 1946329107) (lf 127007083520135) (lf 59930162274341) (lf 3539285)) (node (lf 10773348923200854310916) (lf 100949364644900102929432590) (lf 69826438094895) (lf 11275468816)) (node (lf 16040452239) (lf 990909030104334484) (lf 141304224768237) (lf 12886392896))) (node (node (lf 11208302727) (lf 1144019871287689390) (lf 69825498701915) (lf 3211559)) (node (lf 810733704834072708) (lf 114912455614661) (lf 127008828350631) (lf 3514795)) (node (lf 127005875298439) (lf 62127843418185) (lf 1974385) (lf 1490974)) (node (lf 1466419) (lf 972895731106496662) (lf 141304358887615) (lf 116561118134336))) (node (node (lf 92918464454789) (lf 46734143692805) (lf 140202833862875) (lf 3326269)) (node (lf 153933104447496) (lf 12175328519692063703106) (lf 1958123) (lf 3309933)) (node (lf 1532079) (lf 132506252353741) (lf 1153054011597390000) (lf 14362632278)) (node (lf 12282388647) (lf 1794139) (lf 141304224751857) (lf 2031811)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 16845889723) (lf 68725987057749) (lf 3318163)) (node (lf 1812127763) (lf 47833655336967) (lf 141302345474209) (lf 3195211)) (node (lf 105563922071696) (lf 15906480269) (lf 139104127393965) (lf 3416479)) (node (lf 4228243495) (lf 8043744303020015894674) (lf 8523833435) (lf 17047027838))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35738356244511) (lf 123709890928797) (lf 3408153)) (node (lf 3557007381) (lf 7896134315035445444742) (lf 13134568226422339960868) (lf 3473751)) (node (lf 125906229502117) (lf 14027448463) (lf 132507192058063) (lf 10940022812)) (node (lf 35737416605713) (lf 1540282755446358038) (lf 140754468946156) (lf 14228570196))) (node (node (lf 13356032135) (lf 565315) (lf 53332690001951) (lf 3162411)) (node (lf 5838659603) (lf 114912455614601) (lf 127008761233574) (lf 3424613)) (node (lf 11879653543) (lf 62127843385361) (lf 13577312605488510992432) (lf 14362001438)) (node (lf 12148170899) (lf 119311441764553) (lf 1153061709118554302) (lf 15772155968))) (node (node (lf 756683911430455428) (lf 117111747322053) (lf 140202699612375) (lf 3440961)) (node (lf 18790645768) (lf 1695939) (lf 68727060930661) (lf 3342703)) (node (lf 3288703013) (lf 123709085524113) (lf 811091) (lf 12080971828)) (node (lf 105015642841239) (lf 6241869851) (lf 141304224686273) (lf 13422649416)))) (node (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (lf 4362559541) (lf 68725718556749) (lf 3449251)) (node (lf 12013707411) (lf 98530627489893313900199942) (lf 9445746397716005126304) (lf 3342667)) (node (lf 417827) (lf 6376005711) (lf 1957999) (lf 3539325)) (node (lf 11879702695) (lf 1531270608053633044) (lf 16980598971) (lf 116560312827956))) (node (node (node (lf 2617319431) (lf 16913465468) (lf 2617319431) (lf 2617319431)) (lf 69823350956063) (lf 139103053717709) (lf 3522841)) (node (lf 5704687637) (lf 44535120453641) (lf 125909249589412) (lf 3293533)) (node (lf 8412490009117514285188) (lf 14966972559) (lf 132507191861423) (lf 105563585773596)) (node (lf 97318524493969) (lf 119311441748167) (lf 2089087) (lf 15436529766))) (node (node (lf 4899020807) (lf 1614019) (lf 69825364451415) (lf 3309867)) (node (lf 47830836371475) (lf 972891882211819716) (lf 57731273498697) (lf 3359079)) (node (lf 11342749833) (lf 123709085573321) (lf 141303419363565) (lf 16912449566)) (node (lf 6863008549520194945170) (lf 136903762043081) (lf 141304359002361) (lf 139650862661696))) (node (node (lf 918828891648401540) (lf 125907571875973) (lf 1144037465621479630) (lf 3547567)) (node (lf 1286173) (lf 1053962173398220994) (lf 68727060930605) (lf 3457393)) (node (lf 892973) (lf 1728595) (lf 2056419) (lf 1597608)) (node (lf 16711606453) (lf 14832853147) (lf 141303419248833) (lf 139651399532616))))) (node (node (node (node (node (lf 1106053) (lf 16644735060) (lf 1106053) (lf 1106053)) (lf 16711590057) (lf 9224371956933029675162) (lf 3162371)) (node (lf 6493974569610265067656) (lf 7822338331541218279556) (lf 193520556818524) (lf 3293511)) (node (lf 10551960982613777399830) (lf 14027432133) (lf 132507057823917) (lf 3391859)) (node (lf 15906218125) (lf 5839151123) (lf 1728691) (lf 15302197348))) (node (node (node (lf 11074084997) (lf 16644882534) (lf 11074084997) (lf 11074084997)) (lf 8389140533) (lf 139103322218715) (lf 3178761)) (node (lf 14161240211) (lf 113812943986823) (lf 15504023779) (lf 3424597)) (node (lf 1351717) (lf 5302181903) (lf 69826572574767) (lf 3473791)) (node (lf 16040452263) (lf 990910679573217476) (lf 2072701) (lf 16644472884))) (node (node (lf 4765048839) (lf 140200686117039) (lf 9298167940976811278492) (lf 3178789)) (node (lf 117108525670533) (lf 12101532526851584983048) (lf 13208364209916567371814) (lf 3440993)) (node (lf 127005875314855) (lf 62128917192783) (lf 8855513644349823500462) (lf 138548935098396)) (node (lf 132503030833297) (lf 122609976533143) (lf 1720444884026638398) (lf 16912924796))) (node (node (lf 92918464454791) (lf 46734412161093) (lf 69825364418591) (lf 3391797)) (node (lf 100065692762246) (lf 972891882211803272) (lf 909419) (lf 3539303)) (node (lf 10994736881380318609442) (lf 123709085556937) (lf 1153054011731837104) (lf 1491107)) (node (lf 12148170917) (lf 1008925627905638600) (lf 141304358969569) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 16644751446) (lf 1204359) (lf 1204359)) (lf 136352328220840) (lf 53332555816989) (lf 3252619)) (node (lf 7674638256168252850312) (lf 47834058006599) (lf 123710025212121) (lf 3490121)) (node (lf 123705863938193) (lf 15906480325) (lf 139104127590605) (lf 3219847)) (node (lf 4228259887) (lf 14698602707) (lf 2056315) (lf 16107503728))) (node (node (node (lf 11074183301) (lf 2031851) (lf 11074183301) (lf 11074183301)) (lf 8389042205) (lf 139103053766813) (lf 3277079)) (node (lf 3556941843) (lf 127008023109831) (lf 13134568226422340206660) (lf 3359063)) (node (lf 125905692598437) (lf 14027448519) (lf 110620845065368920025317422) (lf 12214992912)) (node (lf 1450033) (lf 990910679573102740) (lf 141304224768221) (lf 1491011))) (node (node (lf 13355786375) (lf 1581121) (lf 53332690034719) (lf 3227943)) (node (lf 954862087049461892) (lf 119310502125765) (lf 131407143297191) (lf 3539297)) (node (lf 6715398561535624495238) (lf 62128917192781) (lf 62129856716849) (lf 12885426206)) (node (lf 3959857203) (lf 999917878962077846) (lf 140204578824383) (lf 117660629778496))) (node (node (lf 110510650499205) (lf 55531042086981) (lf 123710025162959) (lf 3350935)) (node (lf 18790662164) (lf 1695949) (lf 1925347) (lf 3211631)) (node (lf 1925307) (lf 123709085556881) (lf 1007715) (lf 1925283)) (node (lf 12282388631) (lf 6376104027) (lf 141304224751841) (lf 16912449603)))) (node (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (lf 12550824091) (lf 53332555767837) (lf 3326211)) (node (lf 5570224147) (lf 56629748359175) (lf 9445746397716005191888) (lf 3244363)) (node (lf 123158188531856) (lf 8707854109071898083468) (lf 8855504637150434525356) (lf 3441021)) (node (lf 7449468967) (lf 1744981) (lf 8523833403) (lf 12215287860))) (node (node (node (lf 1105927) (lf 16644964464) (lf 1105927) (lf 1105927)) (lf 69823350956091) (lf 139103322218701) (lf 3424537)) (node (lf 5704491029) (lf 8486430125394151096454) (lf 130307497435301) (lf 3490135)) (node (lf 125906229436549) (lf 14966972615) (lf 132507192058031) (lf 11275567132)) (node (lf 62126769446957) (lf 1540278906820018198) (lf 140754468946140) (lf 14362787926))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 69825498701903) (lf 3195179)) (node (lf 2080563207) (lf 119311039013061) (lf 130857387475110) (lf 3457381)) (node (lf 11342766217) (lf 62128917192721) (lf 13577312605488510795824) (lf 15033171998)) (node (lf 12550856883) (lf 136903762043093) (lf 1153061709118423230) (lf 131954281152576))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 140202699579599) (lf 3473729)) (node (lf 10404369013426366930962) (lf 1794255) (lf 62129722662989) (lf 3375473)) (node (lf 401453) (lf 132505178546321) (lf 811059) (lf 1491112)) (node (lf 855784546461073558) (lf 14967087323) (lf 141303956250849) (lf 131954818023496)))) (node (node (node (node (lf 2483101701) (lf 16644866148) (lf 2483101701) (lf 2483101701)) (lf 8389140539) (lf 105181121531399715726983244) (lf 3482023)) (node (lf 14161191059) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3359055)) (node (lf 1351843) (lf 7449747535) (lf 69826572574823) (lf 3359103)) (node (lf 11879702671) (lf 1531274456545656852) (lf 17114816731) (lf 117659824472116))) (node (node (node (lf 4764803079) (lf 17047683198) (lf 4764803079) (lf 4764803079)) (lf 69823216705567) (lf 121510330736797) (lf 3244315)) (node (lf 46732801187861) (lf 44535120437257) (lf 1062975421309026468) (lf 3342685)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 140203773452495) (lf 13087506460)) (node (lf 132503030849705) (lf 122610110881991) (lf 69826438225983) (lf 1491051))) (node (node (lf 1140924421) (lf 1630403) (lf 52232909938719) (lf 3326251)) (node (lf 47830836371463) (lf 7969930299079227113608) (lf 62129454243913) (lf 3408231)) (node (lf 11879653513) (lf 132505178595529) (lf 132507192107217) (lf 17046683678)) (node (lf 1482805) (lf 123709622493385) (lf 141304359002353) (lf 13422362691))) (node (node (lf 9961593105863934074886) (lf 125908377247941) (lf 1144037465621446862) (lf 3178821)) (node (lf 990878240020267148) (lf 1679437) (lf 110016824881924623630434348) (lf 3482023)) (node (lf 11879686309) (lf 5839167571) (lf 2056403) (lf 13423149128)) (node (lf 12953510057) (lf 14967070931) (lf 9482770506747171700928) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 16711688361) (lf 1810525) (lf 3187075)) (node (lf 7674566190327676371080) (lf 8412634141899923931268) (lf 1585320401457348688) (lf 3408201)) (node (lf 10551960982613777399822) (lf 14832771277) (lf 139104396091597) (lf 3252619)) (node (lf 1062946280693858444) (lf 14430150867) (lf 137454121795762) (lf 15436415078))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 8389140525) (lf 123709890977949) (lf 3293449)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 8634112179769926238370) (lf 3473749)) (node (lf 55528894341157) (lf 7449862223) (lf 69826438291535) (lf 3506559)) (node (lf 12819226767) (lf 990910679573217428) (lf 8389501021) (lf 138550545711156))) (node (node (lf 9597689991) (lf 140200551866551) (lf 1826911) (lf 3227941)) (node (lf 117110136348821) (lf 12101532530700077023240) (lf 13208337187768711561254) (lf 3473761)) (node (lf 127004935774343) (lf 53331750412305) (lf 9372026984762365821102) (lf 139648446742556)) (node (lf 132504104607913) (lf 999917878962176198) (lf 141304358985967) (lf 17047142526))) (node (node (lf 110510650499207) (lf 55530505183301) (lf 69825364353055) (lf 3506485)) (node (lf 117657878806662) (lf 647245) (lf 1007723) (lf 3342697)) (node (lf 1433773) (lf 132505178579145) (lf 1085498367919390896) (lf 1597603)) (node (lf 12148056213) (lf 1117012018962530504) (lf 141304358904033) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 516155) (lf 68725718605909) (lf 3260675)) (node (lf 7674638256168252833928) (lf 56630151028807) (lf 141302345490649) (lf 3539273)) (node (lf 123708011454621) (lf 13758931085) (lf 139104127590573) (lf 3375485)) (node (lf 3288719375) (lf 14430134419) (lf 8523849851) (lf 2031784))) (node (node (node (lf 13221666949) (lf 16913358972) (lf 13221666949) (lf 13221666949)) (lf 11658900732827557789724) (lf 123709890928845) (lf 3293463)) (node (lf 5704425491) (lf 127007486173319) (lf 13134568226422340206628) (lf 3408215)) (node (lf 125906229469349) (lf 14966989007) (lf 110621361574202983892762670) (lf 109960827043856)) (node (lf 35737416622097) (lf 1761367) (lf 141304224653533) (lf 1597622))) (node (node (lf 11208417415) (lf 4362592305) (lf 53332690001999) (lf 3309863)) (node (lf 1237015) (lf 110514274869385) (lf 130857387704518) (lf 3375461)) (node (lf 8486285992611741450374) (lf 62128917192777) (lf 62129454063665) (lf 13422362654)) (node (lf 3557187603) (lf 999917328870719638) (lf 140203773386943) (lf 123158187999296))) (node (node (lf 110512261111941) (lf 55531042021381) (lf 140202833862871) (lf 3375425)) (node (lf 153933104447496) (lf 1679555) (lf 2056427) (lf 3285391)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 1007699) (lf 2031651)) (node (lf 12819292327) (lf 6241869907) (lf 141304224751809) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 16644833376) (lf 873787397950718084) (lf 873787397950718084)) (lf 16845856923) (lf 68725987057741) (lf 3350935)) (node (lf 10134659219) (lf 56630687948871) (lf 8302034753247350751392) (lf 3260747)) (node (lf 303139) (lf 1695823) (lf 9298240007368015970476) (lf 3473789)) (node (lf 4228243471) (lf 1531274456545771588) (lf 17114833147) (lf 105565196386356))) (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (lf 35738356146207) (lf 123709890863261) (lf 3473689)) (node (lf 3556941829) (lf 8486466157489704943750) (lf 129757741859012) (lf 3539287)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 140203907735759) (lf 98966515908636)) (node (lf 62126769446929) (lf 1540282755446259734) (lf 139105000063196) (lf 15033876576))) (node (node (lf 1122313) (lf 680003) (lf 53332689936415) (lf 3244331)) (node (lf 5838725143) (lf 119310502109321) (lf 1071983720075411622) (lf 3506533)) (node (lf 11879653541) (lf 101553310987325458780586000) (lf 13577312605488242360368) (lf 16107044894)) (node (lf 12282388627) (lf 123709622509769) (lf 1153061708313116862) (lf 16644571200))) (node (node (lf 95118293082253) (lf 125908377215173) (lf 1008928926708973774) (lf 3506497)) (node (lf 120407060603027) (lf 1925327) (lf 62129722662957) (lf 3408241)) (node (lf 7315267629) (lf 132506252353681) (lf 679987) (lf 12886278208)) (node (lf 12953510069) (lf 14832853203) (lf 141303956250817) (lf 16644636744)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 8389091381) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 12013723795) (lf 98531217821735768159698950) (lf 9445746396616225063072) (lf 3178833)) (node (lf 1368227) (lf 5436465167) (lf 62129856897103) (lf 3383707)) (node (lf 16040468655) (lf 121510599237843) (lf 17114816699) (lf 125356405981236))) (node (node (node (lf 1543626759) (lf 139654889193596) (lf 1543626759) (lf 1543626759)) (lf 69823216607263) (lf 139103053717661) (lf 3326235)) (node (lf 46732801122309) (lf 57729259970569) (lf 129757741613220) (lf 3318163)) (node (lf 1368103) (lf 1712209) (lf 140203773452463) (lf 116558702215196)) (node (lf 132503030849681) (lf 119311441649815) (lf 1720444884832075870) (lf 1925302))) (node (node (lf 4899020805) (lf 1728707) (lf 69825364451359) (lf 3178801)) (node (lf 10256777031044682629126) (lf 936859236700815496) (lf 62129454227529) (lf 3424615)) (node (lf 792726454291169416) (lf 114912858284177) (lf 141303419347153) (lf 1376291)) (node (lf 3557187621) (lf 136904298930389) (lf 141304359002337) (lf 14228676692))) (node (node (lf 113809185431687) (lf 117111747289221) (lf 1843297) (lf 3162439)) (node (lf 990879889489035404) (lf 6241787981) (lf 110016824868412175078228012) (lf 3506545)) (node (lf 15906250925) (lf 6107603027) (lf 2056371) (lf 14228455508)) (node (lf 16711688375) (lf 16846151899) (lf 9482770506746634698944) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a420c2910761 0x210e11185b7087e 0x211631a87090d89 0x5ba423c37d0765) (w 0x170a120c241048a 0x1c4c36842458ade 0x12cc425c6f71093 0x1ab41db484d8ab2)) (q (w 0x3c4427c6310c46 0xeda429c45310a3 0x11d41e3485588a6 0x216638f86ac90af) (w 0x1b0c388c7130e21 0x134242dc4850b52 0x14742e0485d8b06 0x21862be85d090bf))) (q (q (w 0xecc431c8590c61 0x219e2bb83b290cb 0xe9c01780c1002d 0x15f41d34869874a) (w 0x21b62cb85b090d7 0x7a2437c71f0e39 0xa841e6487182b6 0x9e41d4487388da)) (q (w 0x1c4437b48758192 0x215237bc5510b52 0x176c436485581ae 0x17bc2f687ce90db) (w 0x20642fc87d890ef 0x128c26145f990ee 0x1e641f0879a8fb3 0xf843e5479b8f4a)))) (q (q (q (w 0x16d240cc7d70f92 0x1a8243bc5970bc2 0xec443cc6ad0e3e 0x188c381857890f7) (w 0x1a4e38686928e07 0x1b0243ec5970b69 0x220638e887f8e3e 0x176c2c548838912)) (q (w 0x221e3618486910b 0x19dc30f86c90911 0x1b8437e86b29113 0x222e38986a28d67) (w 0x21fc356488d8d86 0x1864361848a90ff 0x1c742e2488f8d46 0x198a448c6c10c46))) (q (q (w 0x1b2c36448938c46 0x225639384870d93 0x1a9244bc2a70795 0x199c0f146a58e12) (w 0x16fa30fc6a90c3e 0x226e1d888998ade 0xe9244ec8830b85 0x165c2d9489f84e6)) (q (w 0x228e2ef887c9143 0x1c74311866f04a1 0x229e13983ac914b 0x22a63fc85db0ff5) (w 0x16e2455c71f0de9 0x184c31748ad8a02 0x196c35f86988c27 0x5ba317c16505d6))))) (q (q (q (q (w 0x226a457c4eb0a72 0x16d2192c3250652 0x185c32e4329880e 0x14742e2465d82ca) (w 0x22c621f83a69137 0x22ce215843d05f5 0x5a45ac7130cc9 0x16e23f5c7710fd6)) (q (w 0xe6a45bc4410a0e 0x1bf4353461f8c3e 0x12c41cd88b98daa 0x91e123816e9177) (w 0x1c7435182450735 0x1b0436186230c32 0x22fe45285c4917b 0x1aa2447c88f0739))) (q (q (w 0x16141e546a98d96 0x230e27885b89183 0x170a36dc71f0db5 0x166420248c58b26) (w 0x232621682fa918f 0x592465c5770735 0x10c4451465b8cb6 0x22ae455871c919b)) (q (w 0x233e1c880f70809 0x19942e1857103c5 0x19c431186190e3a 0x229442f48d18cde) (w 0x116445e848891a7 0x5340b581da917b 0x235608f82070406 0x1df2459c8b310d1)))) (q (q (q (w 0x1ed246bc7b10402 0xeb246cc781028a 0x5c21e8273018a 0x22cc1c4838b05f6) (w 0x236e21e88a69167 0xe9a46ec1450efd 0x12ea46fc5870b5a 0x1a4c37648e184ee)) (q (w 0x1a4e11c852d05d6 0x1ac639187090d61 0x8ec12848e38762 0x239e384868891cb) (w 0x122416388e98d8a 0x23b62cb85d091d7 0x145a477c7070c15 0x23c625b84bb0306))) (q (q (w 0xbac00188ef0d29 0x23ce22883b091df 0x23d635187130d0d 0x12e247bc50d096d) (w 0x166c2c348f98a1a 0x5c0b781d983b2 0x12dc25c8281025a 0x110446448fb8a1a)) (q (w 0x23f644085c29193 0x227611d84591139 0x29a30ac6170c29 0x16742c3461783a6) (w 0x81c0b485ff03b6 0xe3414280070a2e 0x23fe10282fb11e2 0xe5c480c5730959)))))) (q (q (q (q (q (w 0x1b4630c86a30da2 0x1684481c1d50b0d 0x1b2c35a4905871a 0x7940f582088d6b) (w 0x24263608484920f 0xec4485c6ad0c46 0x243e209837d121b 0xe62488c5990b0d)) (q (w 0x5ba05ec415017a 0x16642cd82fb0a26 0x232646485b90b6a 0x1d2a489c88d0909) (w 0xef42c5491590aa 0x24661038774922f 0x81c3c0491b8f56 0x247e1a7848a923b))) (q (q (w 0x24863ca82250f55 0x2482491c0bb0f29 0x158a492c205040e 0x175a493c56902fe) (w 0x245c2e84929922e 0x24ae1ea858a922f 0x14662b189270a31 0xf8416885691005)) (q (w 0x24b62cf816e85a3 0x1f02497c1ff0ee9 0xb44159832d0ad2 0x35c42942d184ba) (w 0x24c6112877290a7 0x24bc3ba81fb0eee 0x1a36365868c9267 0x1d7249ac3e10f65)))) (q (q (q (w 0x514492493788a6 0x188431d49259266 0x122249cc0f30c77 0x9a41cb493b86aa) (w 0x24fe05a8736927b 0xa352c6a50e29 0x23ca4a0c60d0c16 0x21e61be839910f2)) (q (w 0x8944a1c92f0eed 0x251e19f8568928b 0x1dcc4a4c1fb0ee9 0x1ea40fd87c69297) (w 0x114422c8752929b 0x1e64134879e8ea7 0x1e7e27885668f33 0x1ec24a7c0cf01d9))) (q (q (w 0x24c24a8c7b904d2 0x5143b949319292 0x9a43c249538f2a 0x25464a881450efa) (w 0x19a24aac14302dd 0x7fc3bb46218c42 0x255e1a7878c8cd3 0x5924acc34f0585)) (q (w 0x15bc2d4495b8cae 0x1df40a287b092bb 0x1e4c0a287c692bf 0x258e34a82ea92c3) (w 0x1b1c37dc6fd0df5 0x259e47482c292cb 0x9a426f89698916 0x25b63c2896b869e))))) (q (q (q (q (w 0x2ec447496f8f1a 0x25c640f87a704d2 0x25ce13484df0585 0x25d640f85db1041) (w 0x25de2ed85e3106d 0x25dc41f85eb1071 0x25dc4b588a892ef 0x165c48b497992ea)) (q (w 0x25ee3fd87f9122f 0x25ac4b88947106d 0x8140a98917103e 0x24a40f781a1029a) (w 0x20de029811f0516 0x5bc0a6859b1205 0x15a4493819b02a6 0x2ec4a64927823e))) (q (q (w 0x249a4a3c269111e 0x25ac4a38839067e 0x20cc410858b0776 0x25e44bd8837107e) (w 0x1e4a410c0530516 0x20cc3a388c90286 0x105408f825d107e 0x251e0f787c4906f)) (q (w 0x133441b8929122e 0x8143c84837855a 0x1e9e07680bb0f4e 0xf242be89470bb1) (w 0x18dc2c487a7019e 0x3ca30ec68b0c3a 0x187441f47a780ae 0x1b142448447099a)))) (q (q (q (w 0xd3c4b986890c36 0x1ea230ec28b12ee 0x25824a3c0bb040a 0x22a430e894d8bb6) (w 0x1334410883712ea 0x12e230ec2a70996 0x54417d816f0a22 0x17440a6859d0b3e)) (q (w 0x24a41de81a103de 0x14c08f825d0b16 0x12ec18688fe8a23 0x51408f81510972) (w 0x20fc28885e30f22 0x133423f825d105e 0x144615682a70996 0x5c0b7838f03b1))) (q (q (w 0x223a0ecc131025a 0x85407e8747082a 0xe34017802b0b0e 0x251c0b782fb050a) (w 0x16ac287850d04c6 0x76425c84bb0b5e 0x1fec1a787930286 0x9744bb85db1066)) (q (w 0xa9c2658053023e 0xe5430e8511055a 0x20e41a7888e83b3 0x2ec2808263082a) (w 0x1ea425c84bb0e8e 0x50c10281511192 0x245c3c98833023e 0x187428881d912f6))))))) (q (q (q (q (q (q (w 0xe5426584cd04ba 0x16e20ecc2ad054e 0x12dc01882850616 0x167e0a889068a23) (w 0x12cc30ec8490d0d 0x208628685108967 0x6dc1aa84df1099 0x9a4044872b0f1a)) (q (w 0x1e140d1819b004a 0xc4c184816f0276 0x47c27885130a0e 0x66e2cd84ef024a) (w 0x101c183856312dd 0x20840cd85b90516 0x161c2cc84ef05f6 0xe5412e824d0b3e))) (q (q (w 0x59c0a6419b82a2 0x47c10181ff0272 0x144409cc77702a2 0x4e20d1c151072a) (w 0x1c46a413982a2 0x7ac0f2859f026e 0x143417d85990b0e 0x68c27481830272)) (q (w 0x14c08f825d0336 0xeec0a8877d02a2 0xa9c26584cd0b16 0x25cc3c64139855a) (w 0x186c344877d0f0a 0x78a0cdc4890d8a 0x199435181a39196 0x22743a441e58c32)))) (q (q (q (w 0x16343be878d069e 0x24940ec84cb0b0e 0x17ac0a887770b3e 0x144615381390bde) (w 0xa2c332c96d0ef9 0x12dc2db878d080e 0x15f41c780170062 0x14c08f825d0a22)) (q (w 0x4e42f581510996 0x12cc4b94511854e 0x1e141a7826909be 0xbec286878d0efa) (w 0x13c42d58587071a 0x5442cf851109d2 0xa9c265828b04ba 0x17ac2f78125055a))) (q (q (w 0x11643a441398272 0x144605d81e28967 0xcfc447850112a1 0x54c49384150aca) (w 0x23242c587390776 0x2ec3e087bf0bd6 0x50c029811f04ba 0x132c15382ad028a)) (q (w 0x1e64447459f899a 0xcfc20a80b50a02 0x54c49387370aca 0x17ac2c588c90776) (w 0x9742cf87a10f46 0x132c2668053023e 0x8140a182ad054e 0x1ee420a896a8b3f))))) (q (q (q (q (w 0x1a2a39bc7b10e72 0x24fa31bc6370dfa 0x28c0ed468b8176 0x1e6611d88bc8147) (w 0x10142c3821502dd 0xbec2d785ab0a1e 0x3b23d0c8fb0972 0x2ec3d1c9730c6e)) (q (w 0x1ec43ca87b9069e 0x12e427487a09043 0x9741e480cf1042 0x98c44747a18516) (w 0x25cc47a839a9043 0x2ec47c87b912a2 0x1efc3ca834f05f6 0x1e841bd838d0f62))) (q (q (w 0x14c08f828b04ba 0x51415682a70996 0x23a424447a18286 0x1ec43dc834f12e6) (w 0x20be22382a70516 0x1e663d587990e95 0x1e641a783550e5d 0x3f4040868b0112)) (q (w 0xde417d802f0802 0x16bc13182850056 0x12e425d88f909d2 0x8142c487a1105e) (w 0x11fc12e815302aa 0xa9c1ca84cb00a6 0x50c0a28139055a 0x7642cf854b040e)))) (q (q (q (w 0x10544104401924a 0x1a2c39b87390976 0x1efc464468b869e 0x100410287b10d16) (w 0x9740a281430b3e 0xa9c265811f0516 0xe72200c139055a 0x1b0c13186190d46)) (q (w 0x2d4332848b0976 0x167e1a78735082a 0xbec47c84b30335 0x9742a5828b071a) (w 0x12e40cd46198f16 0xf242c384470b56 0x7c40f585890c32 0x47c12e81491192))) (q (q (w 0x167c1a7854b055a 0xa2c3c584cb054e 0x4e449281d90eea 0x18439541398802) (w 0x766422848a8337 0x143c25c459f81e6 0xa9c09c877c8c33 0xc1c2dc41398802)) (q (w 0x1e342898053124e 0x16642cd82fb02de 0x16240f5858709de 0x1e32332c11f04ba) (w 0x19941e4468b8bd6 0x52415684cb099a 0x1a2e345858a8ccb 0xefc33243bb8776)))))) (q (q (q (q (q (w 0x1dd41dd868b077a 0x170a09cc4010272 0x222c31943bb8ae2 0xe5a332c39b0803) (w 0x1814001468b8822 0x5143c846a38c0e 0x249409c872f8f8a 0x1cde228890e8273)) (q (w 0x24b23ccc0cf076d 0x100407647a189de 0x46c28848218732 0x2494397411b822e) (w 0x20be0a287768e5f 0x2ec145887911b1 0x21360a28792906f 0x20de2ed883712c1))) (q (q (w 0xd541a3882905d5 0x1834312869500c6 0xc302860b0c0e 0x36400f8253057a) (w 0x46c1cd848901a6 0x1a8436080ed01e6 0x1ab431186310cc6 0xdf44a6845111e6)) (q (w 0x104405d85eb0516 0x18d208dc8370812 0x181633982bd8e12 0x862303c25101da) (w 0x46c46c466383aa 0x1a5610287748237 0x46c4a9883783f6 0x23ca08dc1390e5e)))) (q (q (q (w 0x174a43cc4511216 0x244c05e48a98b2e 0x81439c8795082a 0x684223814d1192) (w 0x1f1c2cb85d30ba2 0x1ed43df837d11e6 0x14c08f828b04ba 0x162c1f282a3099a)) (q (w 0xe5409c872f0236 0x23ca45ec6ad08fe 0x1e043c988d586fa 0x5140f788a90516) (w 0x1cbc08d84cd117a 0x1d1a45ec6ad0272 0x1ea41be88c9017a 0x7bc454880f1066))) (q (q (w 0x1d1e08f814903f6 0x12143d4c4150e71 0x23b40d084471192 0x1d1c3e387bf1152) (w 0x50c3ba4747823e 0x21e420a87391192 0x9743da87bf06fa 0x21e2407c11f0516)) (q (w 0x202c2d8837d080e 0x1e72405c4e909de 0x105424284510446 0x7ec40588c90e6a) (w 0x1d1c40781450292 0x133408f828b04ba 0x46c2c583e50546 0x11fc1ca81390e5e))))) (q (q (q (q (w 0x22f431186c10d42 0x1e7648e87cc8e8f 0x5343e381a11151 0x1f3608f820703fe) (w 0x1f6c3d581ef1151 0x2f439d47cd8f9a 0x5240fd88c90f2e 0x2f608f87d30f56)) (q (w 0x3b439dc0d70e95 0x80c0ff87950176 0x188c31886a1017a 0x1e741be88d50d5a) (w 0x14c26687cd04ba 0xf9415187470516 0x4e4397811b0b16 0xaca05ec47f072a))) (q (q (w 0x5243ba411b87c2 0xa8c3be41398286 0x1e5e1f0877e8e8f 0xd3c3a3879d8566) (w 0x162c12e86c10912 0x9743ce474780a6 0x2dc02f80f28f3b 0x182c30d80030c6a)) (q (w 0x195c244860d0d8a 0x1dcc3be8165069e 0x5c43ce82a30ebe 0x13bc2cd84e502de) (w 0x161c2df82350472 0x15bc1c2824501b2 0xec41db825706f6 0x1d1c31186ad0e3a)))) (q (q (q (w 0x2f4265828b08a2 0x7ac0fd83af0b16 0x1e4c029811f029a 0x5340f788a90eee) (w 0x1334029811f0272 0x15f41cf85b482e3 0xbdc196878d124e 0x11fc12e83e50566)) (q (w 0x1cfa1cfc053075e 0x1e6c40088c90446 0xe7c15c82a307c2 0x162c05e84cb04ba) (w 0x47c09c814d03f6 0x1ddc0b884cd00a6 0x162c1d782d082e3 0x188c356891485a3))) (q (q (w 0xe7e1a784890d82 0x23b43e384510f62 0xa2c12e82b3066a 0x54c1688935075e) (w 0x13340298171028a 0x1eca0b8c58b017a 0x182e0a282d1817a 0x5c430583d50f69)) (q (w 0x1e02305c1450b16 0x182c3bf860d87aa 0x5c62c580bd02e2 0x5c4305c207125d) (w 0x2f446e82d082e3 0x76c0b682fa817b 0xc2c04f842902db 0xb461d488df074e)))))))) (q (q (q (q (q (q (q (w 0x10ec214816d0b0d 0x5c01783a50b5a 0xe1c1e482d1012e 0x47c12e82ad07aa) (w 0x111c3a984cb00a6 0xb461c383c882db 0x186e0a281f10f02 0x11440b681450c1a)) (q (w 0x21543a4416d888e 0x122436086230d5a 0x5143be828b069e 0xf541f087810f1a) (w 0x5c405e816d0bd6 0x10fc434460d828a 0x88c1bd87350c6b 0x1b0431186ad11e6))) (q (q (w 0x1dcc3be834f0912 0x1e343bb825d0516 0x137c4b384888caf 0x9f43c2878d069e) (w 0x16b417d83a504c6 0x235c2c384ef0b32 0x186c3c083350782 0x47c145825d0cae)) (q (w 0x17ac2f784cb00a6 0x5140b880bd02da 0xbea1e0c60d03d6 0x161c2cc85ad113e) (w 0x122419f82e48b5b 0x188c1d686c10046 0x5c356840704e6 0xe2c479887905f6)))) (q (q (q (w 0x1e2c2d6837b0712 0xa8c3c0828b04ba 0x18340f583c1054e 0x132c029811f028a) (w 0xf060b880bd02da 0x1eac39c82230f29 0xa8c3df88b30997 0x17bc029811f04ba)) (q (w 0x183611d874a8b5b 0x1ed2265c5ef0995 0x132c21f8869070e 0x132e029811f04ba) (w 0x23cc39c837b0c69 0x1b0431186ad0446 0x1ec43e0834f0912 0x16b426587ab0f2a))) (q (q (w 0x14c08f828b04ba 0xf0405e816d0bd6 0x1f02265c1710bde 0xa2c3da87b1073e) (w 0xf0426583d507c2 0x2f40b885eb02da 0x2f42ed87c6817b 0x176c05e884d02e2)) (q (w 0x12ea05ec83702e2 0x8943e2416d8506 0xedc43f848882e3 0xf0631b80f0873f) (w 0xeb2265c0d70e91 0x11443c945ad8506 0x75c2c3461b8f02 0x20bc3d546238716))))) (q (q (q (q (w 0x195e10087908c6b 0x2f439746ad8f8a 0x162c495811a817b 0x8043b9411b84ba) (w 0x8044a5472f8f2a 0x1d4e1a7839e8e8f 0x16a23cdc5eb0ad1 0x8542c3479d89e6)) (q (w 0x114449b4217842e 0x16fc45585528f9b 0xacc1f187828fa7 0x24a42eb83350b16) (w 0x47c0a681a11017 0x1f120d0c05304ba 0x162a407c5971242 0xcd4159882f87c6))) (q (q (w 0x814103880f0ba2 0x97426680bd0342 0x68605e87b700a6 0x6842c583d90f6d) (w 0x7bc40541a1817a 0x14c12e81a1028a 0x1f1c0d0c0bd099a 0x12e20d0c1a1109a)) (q (w 0x1eda405c4bb061a 0x25842f28783028a 0x170a0d0c0bd0342 0x12ba2e1c4650476) (w 0xc242b2480f8aea 0xa8c1f248338ad2 0x11941db4837855a 0x15cc261484d8522)))) (q (q (q (w 0x14742df4869876a 0x22ce384872290f3 0x22f60b381690495 0x39a464c4a509a5) (w 0xf1a073c007000a 0xf2a46cc38d08d2 0x237e07088dd871e 0x151a47ac0e10fd5)) (q (w 0x60407f48fb866e 0x149c294862e8303 0x241e25284d091ff 0x154a37cc7090df1) (w 0x15b4261490f9096 0x1b4e38486d29227 0x1c7245cc8b90959 0x22cc36f471d9126))) (q (q (w 0x1b8637e86e09127 0x22ce23484270931 0x146c48ac28b09ad 0x1b5637e86d4922f) (w 0xb42344c6f90d11 0x14042d942d187a2 0x1bf602684d28df3 0xb2248ec0270975)) (q (w 0x1854001492586a6 0x91e12482468c2b 0x19e2124c4a30989 0x1ac41d946798cf6) (w 0x163c358c4650b86 0x24a644985c4924f 0xe9a36fc7090dbd 0x9d425b47098862)))))) (q (q (q (q (q (w 0x19ec321492d8a06 0x19ee2c785c28c87 0x175c2ea85390f41 0x19ec11d88a48a73) (w 0x76e09081da914b 0x15222d1c4ef0b45 0x13ac2a1454989d6 0xade12e82b68a87)) (q (w 0xad22a2c4eb0a89 0x98425342b584ba 0xace12e82b2894f 0xa221c9c25f0725) (w 0x96c142428984b6 0xa1e12d8286850b 0x532439c3d710e5 0x47c0a7414d823e))) (q (q (w 0x151e2758546829f 0x145a28ac4e90a29 0x47409d44e989d2 0x4de08e81368277) (w 0x28a09ec11d0279 0x13ac47d40a3842a 0x13ae27184fe842b 0x50227ec4e309f9)) (q (w 0x94c13841198232 0x9c612a829a8283 0xa7214dc255053d 0x1394297429d84aa) (w 0x13fe272852c853f 0x213208bc1170255 0x1184192412b81ae 0x145e27288fe864b)))) (q (q (q (w 0xa296c6110005 0x183c001452f8c12 0x182632981648007 0x592307c65502c9) (w 0x1a4417541658cb2 0x194e34b82ea8c23 0xbaa32ac69905d5 0x1a7419542eb8d36)) (q (w 0x15e638285788657 0xcaa320c71f0c81 0x1c4c2bc432b8e3e 0x18e636586388af3) (w 0x182232cc70b0cfd 0x1c2c30846098e16 0x14be386852e8c23 0x191a307c70d0c1d))) (q (q (w 0x1c1c32646478e0e 0x19fe38386828c9b 0x592001c6ef0005 0x1bbc32941658dde) (w 0x189e35f86268ca7 0x1a12315c6bf0c55 0x1afc35d46838d7e 0x14b635f852c8d0b)) (q (w 0x18fa32ac6bf0ca9 0x19b4328463f8cda 0x19ae336866a8ca3 0x5a179c2f3002d) (w 0x96c00b425f84be 0x97612e801684b7 0x5a130c261002d 0xbe400b42ef85de))))) (q (q (q (q (w 0x19b63bd801685f3 0x5a348c7df002d 0x1ebc00b46978fc2 0x5e39e80168d33) (w 0xbea00ac01505f5 0x2c17d469b8ece 0x4600882fa8017 0x129a17dc76d0d35)) (q (w 0x48405144a78246 0x48609182608147 0x1a42130c7610cd9 0x1dac34b466d8ed2) (w 0x1a5e3b286988d23 0x97a00bc733002d 0xeb41c5869984f2 0x1d1234dc431074e))) (q (q (w 0xb9234ec223044a 0x1faa35dc37104ee 0x20b40058011002a 0x1b2e0a284d28d7f) (w 0x10c41d3857d0b69 0xe1414989408ddf 0x1f1a382c3b3076e 0xd8424a47078476)) (q (w 0x14c40a284d08e17 0xe041bf88ee8e1b 0x105405a888e8e27 0x1006200839c882b) (w 0x60c28a471f81e6 0x1cf62cb85d48e67 0x23123a2c057011d 0xd3417547678896)))) (q (q (q (w 0x13d42a84769868a 0x1db62be83ca8ed7 0x1742226c44d0909 0x12223bdc51b088e) (w 0x154a2dec5570b7a 0x1c023d7c4e309ca 0x1c042de47df8c76 0xc31645bd8d9a)) (q (w 0x1bac275400381be 0x2204242462d8caa 0x1f86204844b0ece 0x2136204844b0909) (w 0x3b2226c4090899 0xe62462c0af01a2 0x1b04445886f048a 0x1afa477c4850d86))) (q (q (w 0xa9416e48fb88e6 0x10fc06383a691ff 0x24de18885b4926b 0x227a49fc2a110ad) (w 0x147426149478876 0xa9c412894d8946 0x12ac2ac49518516 0x25862f0873c92a7)) (q (w 0x25ae45084f10aa1 0x3ca4b6c34d0915 0x11643ac47458e8a 0x25c61e983a692df) (w 0xe5a47ac0e311e9 0x3ca4bac25704a6 0x1ba427e49778152 0x16fa27ec4e30c22))))))) (q (q (q (q (q (q (w 0x184434f46e989fe 0xa9c1e3435986b2 0xe1c1e983c88c23 0x25ee2ee88ec92f3) (w 0x922021c043098d 0x1c4a4bec1910316 0x25d41cc839d04da 0xc8419384c292eb)) (q (w 0x10e02080428643 0x41a4bfc4a30959 0x2ac210498181ea 0x194c4a086b9015e) (w 0xe1c4b840ab92c6 0x7a42bf85b492e3 0x139c27285be9307 0x6340c7810889cf))) (q (q (w 0x261618184ac831b 0xeaa4c3c2a7099d 0xc742df4989870e 0x96a4c5c4550912) (w 0x63c4c0498d8062 0x2bc04a83989303 0xe1c1e98896812b 0x264631c80ec931f)) (q (w 0x9424c6c11d1319 0x16542e04993846e 0x265e29b88ec932b 0x9724ccc5dd10f9) (w 0x1bcc27f499b802a 0x267e42280f0933b 0x268629a814909a1 0x23a624488e90591)))) (q (q (q (w 0xf2a4d1c8f50791 0xf3a4d2c2a901c6 0x25dc4c449a7870e 0x23a436682630c76) (w 0x10b435f49778912 0x166c2db49a98882 0x17a412085389357 0xf4c1c38610935b)) (q (w 0x26be28d85be8c23 0x134c26781a502dd 0x16d4284857b0b36 0xd9c35f49b18b72) (w 0xc6c24249b386ba 0x26de29a84d4936b 0xa1a4dcc0111319 0x15ec26849bb8016))) (q (q (w 0x26f62f185310ba2 0x17444dfc57b099d 0x178c4de8531017a 0x11542258654937b) (w 0xe1c1ea83a69383 0x27162ed88a09387 0x12224e3c28b079d 0x272e07989c9908a)) (q (w 0x27361e7858109a5 0x1b4620984f30da1 0x266e15082a91335 0x121a4e7c0c304b9) (w 0x1b3424549d192ca 0x133c0d2814c93a7 0xcbc171414d89a6 0x129e27684a693ab))))) (q (q (q (q (w 0x13b6171802705b5 0xea2144c28905b5 0x22341cc49d78186 0x6a42a2488d890a) (w 0x24de49b89c493b3 0x168a469c58f11a5 0x38c1e649db87f2 0xe3c12f49dd8552)) (q (w 0x121444085be93bf 0x146629b85189103 0x278622c823b117d 0x264a4f1c5e30b15) (w 0x25f41284993835e 0xb0c02d829a92fb 0xc84244429b8592 0xc8602282708593))) (q (q (w 0x130a4dac9b50915 0xb244f2c31d0632 0x94c16187dc8593 0x115c24449e784aa) (w 0x27ae23983c693d3 0x27b613780b90739 0x16ec26781a109a1 0xcd41e282b28343)) (q (w 0x114c3a443c580a2 0x27c613b813a93df 0x12724f9c3510911 0x163c3e949f586b6) (w 0xcd415b47d38a3a 0x27e615388de93ef 0xeb24fdc5f10b61 0x14042d849fd8862)))) (q (q (q (w 0x280637d855693ff 0x15aa025c04b0df9 0x21641d946fd8a06 0xeca502c6c11407) (w 0x28142424a078ade 0x211e42c88469413 0x2822505c3550ab1 0xa441cf4a0d88a6)) (q (w 0xad2507c34f08a6 0xf2c508c3c9066a 0xa3c2614a13871e 0x116444d4a158a3e) (w 0x9e44f84a178476 0x1a8c33e814093e3 0x141409984b88283 0x133c05e84d08cfb))) (q (q (w 0x28662298488817b 0x12da50dc4a50971 0xe1c1e54a1d894a 0x28861ed877c943f) (w 0x27c61f089f10759 0x288e06480c304c1 0x2274360856f1405 0x10fc43b4a038912)) (q (w 0x289e0d68552944b 0x2f247ec8fd0909 0x148c2df4a29894a 0xa34192832a9457) (w 0xc9643788590a46 0x1542195c6b30985 0x1ace28e88791156 0xe92455c2630749)))))) (q (q (q (q (q (w 0x9dc1d24a2d870e 0x1844924a2f87ba 0x216436d8868924b 0x211e423863090d3) (w 0x15aa518c4310b71 0x38c50f4a3386e2 0x28de134839c946b 0x28e625184d9095d)) (q (w 0x102c22483831411 0x28f61b8849c9477 0x199a51fc4a50b0d 0xbc1d349919322) (w 0x10040764a41874a 0x291605980ec9487 0x291e06282790759 0x126e2f883770935))) (q (q (w 0x4da524c2a3099d 0x12d41d54a4b8306 0x293613b83a8896b 0x16da527c2a705c1) (w 0x13b41444a51887e 0x228628788a08513 0x1b62529c3630939 0x218c07646d98c42)) (q (w 0xf2419a83ca90c7 0x295e1ea83c894ab 0xea252cc3df0e11 0x94252dc3a70616) (w 0x10bc1d64a5d8cf2 0xf1c02883c894bf 0x298e186851494c3 0x2996129825512b1)))) (q (q (q (w 0x2982533c0bb0735 0x162a534c38707aa 0x12ea535c3d90bea 0x13c1e54a6d850a) (w 0x12b44258550809f 0x94c12b8a669097 0x1404283828694cf 0x17444ec85d494df)) (q (w 0xe1c1e9894693b3 0x29ce1ae82e494e3 0x94c12b866501d9 0x29d61c583a68ccb) (w 0x293253bc18509d1 0x129425d4a798716 0xe942be85b094f7 0x135253ec3050612))) (q (q (w 0xd4c2ab4a7f854e 0x1a344f34a81836e 0x279e26e84c30dc6 0x279a541c6fb0aa9) (w 0x1f7412c82550a3a 0x279e223848884b3 0x23a542c8830b89 0x2a261b78a8780f2)) (q (w 0x15a2545c5970df1 0x9dc16d4a8d86ba 0xb72547c2a106ba 0x114c2424a91865e) (w 0x28b613b8a2c9527 0x12da54ac38d0791 0x292c25b4a978b02 0x16c2525c5810976))))) (q (q (q (q (w 0x2a662cb85010bba 0x11ea54dc4310749 0x11c44cb4a9d85e2 0xe4407b80a6932f) (w 0x1b603682dc814f 0x179c17683610a31 0x2c00a866c86c3 0x277a28cc8010022)) (q (w 0x20061e683c90562 0xb9419b804d056d 0xf7c2c549df85b6 0x2a860188136953f) (w 0x462551c5eb1159 0x131e26184c7032a 0x2202552c4a50d95 0x137450a4aa78b1e))) (q (q (w 0x26ae4d5816e942b 0x2aa61ad83650021 0x15124f5c38d13d5 0xa7219ec1ab067a) (w 0x21bc1224aab8632 0x241e0a48906955b 0x186244cc8990765 0xf4c5264aaf8266)) (q (w 0x14c44544ab1870e 0x2ad625289869567 0xa12494c9290989 0x50c4db4ab7861a) (w 0x2ae613b83aa936f 0x1d7a546c5371519 0x1d7e3b1876f0402 0x14523b1c30905c9)))) (q (q (q (w 0x25b23b7c313030a 0xe8c50e496d8822 0x2af617f84209577 0x262c18c856f11e5) (w 0xedc48b8898957f 0x2b060bf8514922f 0x16e2561c0310509 0xdac2b54ac58a12)) (q (w 0xf44384436b8a0e 0x224c43c4ac7870e 0x29de1898a769593 0x228252bc38714ad) (w 0x177455945e18bc2 0x28b61e98a2c9143 0x29f235dc3dd0d75 0x17745454a7d860e))) (q (q (w 0x2a3e1e98a8e9517 0x253234dc3dd0d35 0x34509494d89b2 0x24de2cb89369427) (w 0x18b217bc2f706c1 0x1184192436189c6 0x18b62288a02864b 0x11e623c82f508f9)) (q (w 0xc9223ec5db126d 0x1c439843258686 0x1a43f549378f1e 0x25c46e4a038f1e) (w 0x102420882ea91bb 0x260c2be84b49567 0x31c21f85b50b72 0x14ec00a89b8896b))))))))) (q (q (q (q (q (q (q (q (w 0xa1c0ab82d50ad2 0xc4186813b0a2a 0x60c1d383ab02de 0x15f42cd8599023a) (w 0x16d44c185b909de 0x3fa018c43f018e 0x13be2dc813b8ede 0x5023b7c12903c5)) (q (w 0x7142b541418ebe 0xc342dc41c58a12 0x26e61b9849e9307 0x12e4565c30b1585) (w 0xe1406983b4959b 0x1b642584acf8522 0x211c07646d983c6 0x2b4614884c2908f))) (q (q (w 0x1252569c5970b0d 0x46256ac37107ba 0x34c1d9403b8076 0xed614883b495af) (w 0x15cc13384f50959 0x32606489ce95b3 0x3241d582cd074d 0x273e2e385868193)) (q (w 0xeda56dc4190e85 0x176c476487f90fe 0x62c0ca855695bb 0x28ae2b78a2a832b) (w 0x21e256fc3d11535 0x1341e64ae19106 0xa9c46c4ae38092 0x1b613c806c95cb)))) (q (q (q (w 0x2b9e2c9845b0b7d 0x2ba606b84651131 0x2bae06b845d0765 0x1212576c5810755) (w 0x162a577c48905fe 0x1d7c28b4af18bd6 0x1a8e3af86a28a2f 0x1c4a297c75f0a5d)) (q (w 0x1d7c30a47138ebe 0x25063af89408c2b 0x196a296c75f0a59 0x1d7c32e465b8ebe) (w 0x256e3af895a8cbb 0x183a304c75f0c11 0x1d7c0b2460f8ebe 0x1c163af870482cb))) (q (q (w 0xa4bac75f12e9 0x1d7c31740038ebe 0x2ae3af80aa8c5f 0xbaa3afc0c104c1) (w 0x194c35c4af395de 0x41a55ecabd15eb 0x18ba01fc105007e 0x159a0d9c3590366)) (q (w 0x24a257bc18302fa 0x2be6251851d09b2 0x189603186a30c49 0x250432d863d1301) (w 0x193408c463d8a5a 0x2b743e2498192b6 0xd3c2ab4afb8f8e 0x1124204888c95fb))))) (q (q (q (q (w 0x2c0630a82ea95ff 0x2c0e1c780e10791 0xb724c1c30b1305 0x29040118b05860e) (w 0x1cfa583c27314b6 0x3fa39fc0bb0166 0x47c4aa4185830a 0x2c2606b884692ab)) (q (w 0x2c2e0a382b109a5 0x176227fc19109fd 0x9945804b0d848e 0x258c33f829c961f) (w 0x2c462c7885e853b 0x1e6227dc4fb0c5d 0x12da3ccc1f50516 0x15e2550c4b91542))) (q (q (w 0x26412e4b13870a 0xe1c56f4099805e 0x10c41c38a4095bf 0x2c5e05d8b08962b) (w 0x2c6610d82210cb9 0x103e2c8840f0b51 0x1bca027c053009d 0x148431745918cba)) (q (w 0x1efc100878a8a43 0x131c296864e8de7 0x154c127885e8c9f 0x1b6c37086f50e4a) (w 0x1e2e2c7851d09e6 0x12b6256861d0585 0x187627b84f50c5d 0x1a962d486a51279)))) (q (q (q (w 0x2b423dfc8e310f1 0x1efc39185730dbe 0x1efe148851d10f2 0x16fa471c2690735) (w 0x122a49ec4550a4e 0x99e1a48267130a 0x17c02d852f0cc1 0x8d44ca49858372)) (q (w 0xe04a800295a3 0x1da21b9c373092d 0x102e24284890816 0x2c6e06980d90c29) (w 0x21e258ec3450c5d 0x1da42444b1f8b1e 0x2c8e208848a9643 0x196a592c2ff0ab1))) (q (q (w 0x217a593c239046a 0x16b2594c51d1226 0x213427e45ad818a 0x2cb62b684c49657) (w 0x1312597c51d10f2 0x1562598c1930332 0x1bcc4164b3382f6 0xc9c18d85568de7)) (q (w 0x194c35c841e8637 0x194e29888ec864f 0x2aca416c2e9083d 0x16342df4b359636) (w 0x15444144b378b6e 0x2cee09a82609673 0x171259ec14b09a5 0x140425f4b3f8a4a)))))) (q (q (q (q (q (w 0x8cc11b895a9683 0x20b6173882c9687 0xe641cd83010281 0xc9c1818b248283) (w 0x258218dc31b07da 0x77c38149618486 0x90e12185d48e07 0x902592c50f026d)) (q (w 0x1bcc0b742418de6 0x23c637988f082df 0x2a123c6f3048d 0x1bcc008400b8de6) (w 0x5637980148023 0x26b24d8c6f31361 0x1bcc4dd49ad8de6 0x266e379899a9377))) (q (q (w 0x26aa554c6f31551 0x1bcc58649ab8de6 0x1bce3798954961b 0x255600580150d2d) (w 0x2d16005801504c1 0x196a021c043098d 0x1cd2263c21b0442 0x128c25842298452)) (q (w 0x2d2606b80ec968f 0x2d2e0de81c302dd 0x18ba522c0d71489 0xce423b4b4d846e) (w 0x5a23bc73d1152 0x5e00580150022 0x15a2454c30905bd 0x1ad41d8456986e2)))) (q (q (q (w 0x2d462c181f4969f 0x159629881c30ac9 0x25525a2c0111689 0x35c3ae49558022) (w 0x2d4e1378b008ebb 0x15a60e389df0ad1 0x2c3a4efc21902dd 0x2e430a4b0f84d6)) (q (w 0x14942e04b55815e 0x2d66292855296af 0xb0a0c9c1930231 0x8542684b5b85fe) (w 0xce53b803296bb 0x1d6253bc9650aad 0x2d8640b8b5f88a6 0x249a5b1c23b0eb1))) (q (q (w 0x11943ac492781ae 0x2d9e180832696cb 0xe6a01dc03b01d5 0x176c43e40eb961e) (w 0x2dae00c852c96d3 0x1e9230cc12d0c31 0x1cc25b6c20103f2 0x14d42684b6f80c2)) (q (w 0x109e21386be96e3 0x2dce1b1836d0d7d 0x5ba489c51d1225 0xc2c1424b758a1e) (w 0x2de633c870096ef 0x2dee2e0851b09a1 0x2ada5bec1730aa5 0x2ade25d84b9005e))))) (q (q (q (q (w 0x113c1a28297073d 0x13ee27c84fa96ff 0x9421cbc8b9072d 0x14dc35f48b996f2) (w 0x2e060d8825096f3 0x2e0e5b682050f85 0x1e525c2c5e50b15 0x1d625c1cb6d1706)) (q (w 0x10dc2134b8781ae 0x140c13a84be884f 0x11ac23886be9713 0x11c61fa844288d7) (w 0x2dc21cbc269072d 0x15ec2cd816f0de6 0x2d660d88b589717 0xada5c6c0bb1705))) (q (q (w 0x2e3e17082e5065a 0xe6c45d87030d41 0x2e4610087c48e07 0x2e4e098827b097d) (w 0x2e4a5cac2251075 0xce098827b0066 0x2e0a4b9c68712e5 0x114c5844b93844a)) (q (w 0x2e66291862e972f 0xcaa5cdca930eb1 0x1efc14888410ada 0x2e761aa848a8657) (w 0x1f5a5a1c9411685 0x211a5cfcb83172a 0x1f0a5d0c0d708ca 0x90c3e14ba383fa)))) (q (q (q (w 0x2e961b3856a8487 0x28f25cfcba3173d 0x8043d54a3d87c6 0x2e445cf8b93174f) (w 0x2e7c5c8c207173e 0xa6414b8b009727 0x86010839a9603 0x22d444581e30282)) (q (w 0x1a263448550973f 0x2ea60f18221022d 0x2c82136c26d16a5 0xdf4110865d15fe) (w 0x15d42b887029643 0x2cd2136c1cf04da 0xdf41cd839904de 0x2d4e0d885588e07))) (q (q (w 0x1b0c3b78b350909 0x1c0c355888b0c42 0x6bc45f47038176 0x2eae5cb8758966b) (w 0x86c2558b530cb5 0x1dbc288839b0a5a 0x188444586fb0442 0x122436686c30d8e)) (q (w 0x2ec1be8703068a 0x282a255c0d901a6 0x10e44514703836e 0x2d4e11d889a9417) (w 0x2c2422e846316cd 0x2084319888b0736 0x3ec3ac80d701da 0x1fa45c985a506fa))))))) (q (q (q (q (q (q (w 0x1d0a22ecb830176 0x2e0c22e84638446 0xd1444185be88bb 0x12ac2b8826d0a46) (w 0x211c06c837d15fe 0x1172136c0bb08a2 0x11765c180bb1756 0x1f0c22e81fd0fad)) (q (w 0x1edc255c20108bb 0x15c65c9845d0bda 0x11742b885db0f99 0x6c44f047cd9726) (w 0x86c296865b0a4a 0x1d2a441c0dd0442 0x12ac3a54b098402 0x11742f587568957))) (q (q (w 0x2e0c05d8ba11726 0xc9453380ea96cf 0x122436186c11116 0x3ae1be8aff069e) (w 0xa7459781931135 0x2bbc3b483450ca2 0x21bc36188d50912 0x1a8444588590db6)) (q (w 0xeec11c8b208327 0x2e7c43786cd0436 0x3cc31986310c76 0x64c1cd8141003e) (w 0x3ac1be8aff04da 0x211c06980d916ce 0x2e0c2b887cd0176 0x95443d8a668327)))) (q (q (q (w 0x1f345c1837d0326 0x64c3ae88468327 0x2ec22e8b930bb6 0x17bc5d38b830f9a) (w 0xc9a0c9c45d1726 0x1474195426d8696 0xc9610087ba853b 0xcae1be88630769)) (q (w 0xed61008ba10e95 0xeee5c68ba10955 0x8043e386530f81 0x10d44aa4325864a) (w 0x14f42da84ab884a 0x1edc57d87bb0b2e 0x111c10085a50f8e 0x2ec06b832a8ae3))) (q (q (w 0x64c1dd85711612 0xcae5c18b9308ba 0x1f1c3db848d1145 0xc9619282010b16) (w 0x2e0c1958b171611 0xf942c5432b88ba 0xae41d783950777 0x64c22e832b08fe)) (q (w 0x1edc41787b08657 0x2e5c584448d8402 0x2e0c19580bb091a 0x12220c9c19308ba) (w 0x2f2195c55112ca 0x81c5d34651935e 0x17862f082408ca7 0x250a3aec253161d))))) (q (q (q (q (w 0x16642da46538ca6 0x211e5d387768f9b 0x1ec2431c509048d 0x1d2243dc7b707c6) (w 0x2c9425d48d5972e 0x137c41a49af896e 0x4d425d4aff903a 0x4c453d4b0f84f6)) (q (w 0x67c4834b2184f6 0x2cbe5ae84d2964b 0x194c415845d0f1d 0x2d9e5d1878e96bb) (w 0x50222ec82b08b9 0x2d120a0ca67039e 0x14242b24b838a0e 0x23de13a88f68acb))) (q (q (w 0x5ba5c9c5070ad5 0x26842dc8b9f8a12 0x2e9e2da857b0b36 0x15aa524c5331491) (w 0x2a8425c82d502fa 0x2b342528a1d05ab 0x2b362528a1d0b16 0x16da16ac2d5096d)) (q (w 0x23525d5c599085a 0x2e843a44bad8176 0x2eb65d687729743 0x1e0a5d7c5eb105d) (w 0x1e3c3be8baf175a 0x166c4d0816e975b 0x260c5614baf8af6 0x1be42bd84b70972)))) (q (q (q (w 0xe544c1c5010bd6 0x18ec5a487489587 0x2ec1cd86ab1763 0x2ece3b9837d04d2) (w 0xae45d98ac30f09 0x1942561c78f175a 0x28e2328c57b0b1a 0x2e843c9490f921e)) (q (w 0x23544178782975b 0x2e62417c0bb0efa 0x2ec5d648d58a4a 0x2dd2417c82f0bb6) (w 0x13c42aa4b758b36 0x147451487ba9733 0x20bc3b94bad8a36 0x2ece50c8748905f))) (q (q (w 0x2dd62da8b750b71 0x1d2406b83291041 0x2ec3c9859706fa 0x2ed614289ae9043) (w 0x20825dbc50f0b71 0x131a410c0bb1742 0x3740754ba18362 0x1e243a4862d01b6)) (q (w 0x176c3c98b5d08a2 0x20842f68783069e 0x220c31640db8f1a 0x36c05f80b10e92) (w 0x1e343c98783069e 0x17b42ed87890ef2 0x20bc3b98b5d1042 0x14fc48340b19586)))))) (q (q (q (q (q (w 0x37628f852081b7 0x11041b480790629 0x1e3a075c50d04ea 0x100c1c943158162) (w 0x240c10c80a5814a 0x143440e41d583aa 0x100e1eb8ae48433 0x265a28fc3d11629)) (q (w 0x137c56c45218bbe 0xdae2f8836a8c5b 0x1c4a410c5f51479 0xe0c575471384ae) (w 0x1e2e26c878a905f 0x13ea019c06f0065 0x138c30e44fb89c6 0x220e12a8b008c3b))) (q (q (w 0x1efa06ec4e501b9 0x137414e47bf89ba 0x243e26c890e853b 0xc218dc7af0635) (w 0x35c5064031896a 0x1dd40fd80b0896b 0x1ebe1b18b448163 0x8043db8b970e95)) (q (w 0x17b423f848c932f 0x2e7a246c0b1132e 0x265e2da85b90b36 0xc92506c2a505bd) (w 0xc960c984db09be 0x12ae29084ab1531 0x13745848571162d 0xc943dc84ab0f82)))) (q (q (q (w 0x64c2c583e508fe 0x1e543e387bd0bb6 0x80415c83af072a 0x3ca192c0b1091a) (w 0xed4192448d80c2 0xc9605882050162 0x2d4a1dacb850f25 0x117418a44ab88ca)) (q (w 0x15fc0fa4315864a 0x14865a4875888bb 0x2a2b8c3250f1d 0x1f0a51ec36506b6) (w 0x15c4192831503f2 0xa7e2c8829e862b 0xb8205ac0b50e69 0x2c43c7432584f6))) (q (q (w 0x3c402b82de8163 0x129429e81a08ae3 0x2a6629288be8b23 0xc52358c0d70d61) (w 0x26aa058c0b1171a 0x6c432e43158a2a 0x14242d94ac3836a 0x165c2ee88a1048e)) (q (w 0xb2c18282848a13 0x22842b282468597 0x48c38645658bba 0x8c42e245658aca) (w 0x13542c1851b03ea 0xecc14580cf09a6 0x114442c886f11e6 0x140421c85b88b67))))) (q (q (q (q (w 0x2c090470d8be2 0x16d2450c011002a 0xf842c548f38af6 0x2b962f5878e95b3) (w 0x21923cbc7970b15 0x1e3a575cb4901ae 0x2b943cbc0b10f2e 0xeee1dd88049603)) (q (w 0x1cd258ac43f174d 0x262c3494b5d8446 0x2bbc27382450b7e 0x1dca349c6cd0e52) (w 0x1a4a4c5cb1516ba 0xeea12bc2570ade 0x2c423f83af1316 0x2a7c3c743bb95ca))) (q (q (w 0x1a4e058877f0f06 0x17ac4c5c5f1102d 0x1d8458083bb0d26 0x3b21ddc24d0412) (w 0x2344128469390ca 0x34c4c881e290cb 0x2a6432d48d1839e 0x34c3494991964e)) (q (w 0x8844c840d3870a 0x8ec3a446938436 0x1e4c00e88651533 0x213c07648658c36) (w 0xf606c803d109f 0x1de434988650a59 0x1e3430d87930f12 0x91438e876e90cb)))) (q (q (q (w 0x2bac3a4471d8aee 0x93c263852d0e3a 0x1e243bc88650362 0xf43c980d30f1a) (w 0xec201ec3af0c36 0x1a0c32a8aab07de 0x1a4e5d086928763 0xec41f780d90765)) (q (w 0xd1434983b18caa 0x1b342428aef0912 0x3cc318863b10b2 0x1e4c30d878d007a) (w 0x176c3bc87890f0a 0x1e3c15c84c1075e 0xf61dd87970ee6 0xd3c5d98bb10d99))) (q (q (w 0xeec01e877d0f1a 0xeee2f68a9e807b 0x1e3c3bf871d8f06 0xf6058803d0f2f) (w 0x2bc42f5850105a9 0xb44f842d5894a 0x12dc4d781830b5e 0x219613b88e115b2)) (q (w 0x14045518abb07c9 0x2a7c56643e595e2 0x17ac2808aa307ca 0x26be1c4890287cb) (w 0x8e44f8c52d098d 0x3cc2e280d900be 0x1b0431d886f01da 0x186c24480d30d9a)))))))) (q (q (q (q (q (q (q (w 0x1e243bc83af0f26 0x10a421d8b449557 0x5bc4d78b449577 0x2aec2d88bb70a1a) (w 0x165c06d85910bb6 0x146c3c6834f1556 0x219405e877d07ca 0x1d843bf87750f2e)) (q (w 0x129405883af0f1e 0x1f2a01ec773007a 0x12221f2c7b303fe 0xe2c458477394ee) (w 0x101c48f48658182 0x1edc0ff87ce935f 0x17e41f28a9f0f9f 0x211407643e58b4a))) (q (q (w 0x35c422c4890bf3 0xf44a14a7788a6 0x5b401683ac807b 0xf43c74aab8506) (w 0x2b3630a8768807b 0x94255fcabf0911 0x2c565938b019742 0x23824dcc3dd1371)) (q (w 0x8044024b8d894a 0x118c3eb4b978162 0x1d625d0c201173f 0x10fc5d04bb18402) (w 0x2ece1008b5e9743 0x245a5d8c0d71761 0x3b4318885910de 0x165c5d88201107a)))) (q (q (q (w 0x51447985b51766 0x2ec61f98768922f 0xecc2a5838304ad 0x1f5c41e860108a2) (w 0x57c1398ac09767 0x2a94092807105be 0xa2c0f187310fee 0x219c19f8355069e)) (q (w 0x1d642298a1910aa 0x165c2b285b7106a 0x18ec42c86cd1766 0x8045c380ed0c62) (w 0x5142608ba1122e 0x1afa2b2c03d172e 0x148248bc4290876 0x159433386390402))) (q (q (w 0x80440b4521807a 0x1e92290c03d0a42 0x148601e85210402 0x16d4214843b12a9) (w 0x165c2d28afb0a7a 0xca424245658f8e 0x1f1c2b28597088e 0xe0c1a782568acb)) (q (w 0x1b3422883b30912 0x2164366856504af 0x1cec07686310c76 0x1ecc2608ad90f62) (w 0x26422b2c7ab0162 0x15341d8820f02f2 0x1214191824503c6 0x219c1db8aef0912))))) (q (q (q (q (w 0x1b3412b88990766 0x18ec45a885910de 0x1cec07686330c62 0x17ac3e387c108a2) (w 0x1edc3d585650bb6 0x1eb43e187950f7a 0x2e9a0bcc4c10a42 0x170c41e420f8ee2)) (q (w 0x10c42da88a30b1a 0x18c443780b1100a 0x8043eb87591692 0x2bac556863084af) (w 0x1d6411d84651692 0x1f5c12b85df107a 0xeec3d942578402 0x2c40bc82570f86))) (q (q (w 0x81c3e14179807a 0xf40bc81fd04af 0x10a421d8016807b 0x5fc0af4017887e) (w 0x4c40b641798306 0x21743cc43b1894a 0x16fc118851b09aa 0x11442d9856f048a)) (q (w 0x1b2a122c86f10b2 0x258a290c12104ba 0xecc38283830c5a 0x251c2be89fa8a9b) (w 0x58426345658a0e 0x16fe29685b3962a 0x18b62e18465140d 0x1d62382c0c10fd5)))) (q (q (q (w 0x10fc2da4795948a 0x47c0a189968f33 0x15ec2c68b7a8287 0x3c5a5836a90bb) (w 0xeac29982b31376 0x166c2cc84d109a6 0xdae218857b0afa 0xaca277c43109dd)) (q (w 0x134c26883370022 0x16641d586f304fa 0x1bce252857d0b36 0x15f436582cd0755) (w 0x2dbc07848678af6 0x18d426b49918c62 0xedc316851b0516 0x264442c886f15d2))) (q (q (w 0x35c2bd84ef021a 0x1d643fb84310b6a 0x12a437783dd0e86 0x1bca277c0b30152) (w 0x16d4218857d145e 0xebc277881d176e 0x13be218803d0152 0x15f41b583dd0e11)) (q (w 0x1c341d784310b6a 0x10c427781430e86 0x205c01e80b30152 0x2cc39a436b96ca) (w 0x126e086849a89df 0xbec008801504b5 0x83231ac28304fa 0x2c4402436b86d6)))))) (q (q (q (q (q (w 0x9121b5c36b0ddf 0x1ac43ac4245828a 0xd1432a83830b26 0x1b0457784890b66) (w 0x1f5c41a82450cde 0x11443e1882b0fd2 0x1d0c21f820e8d63 0xf405986b10416)) (q (w 0x2c4402820d06d6 0x2dc06c85be841b 0x1604365420f815a 0xf7434d88b10556) (w 0x2164424854c86d7 0x21422a6c66f0ce2 0x18b234dc05b0526 0x16cc337885910de))) (q (q (w 0x1d6406b869b0a5a 0x20d41b587f716ca 0x1fa43b887430fae 0x2cc05487c31056) (w 0x180401e80ad016e 0x1bbc3c7820d0b76 0x16da1b5c20d1316 0x160426886b18ab6)) (q (w 0x1ac426a46ef8afa 0x22c41f48867059a 0x1d0c21f86ef0756 0x1f0c23f83af028a) (w 0x11fc30080b30152 0x1e3c05888050b76 0x83601e820d06d6 0x8320fec1fd0f1d)))) (q (q (q (w 0x1a6a106c7a516ce 0x9143a0436b81b2 0x18b43aa46b18e72 0x21641dd80b107ca) (w 0xa4c2df43e590de 0xf844af82938a9a 0xc8c1d384d50f72 0xdec145851b175a)) (q (w 0x22643d687ab0f82 0x91427383b3076e 0x216410383e508a2 0x35c584424590de) (w 0x2b405b80a9048a 0xeec10087b6848b 0x219434c83ac87cb 0x1ec401a83e11162))) (q (q (w 0x12242d9834f0a5a 0x1ef439c87ab0f82 0x114410087ad0eca 0x91433786c107ca) (w 0x2b405b80b30152 0x9161068207007a 0x1d0435884511211 0x46a1f2c407087e)) (q (w 0x2bb41968287000a 0x2dc428385010f36 0x16e44d88535037a 0xf840a18765132e) (w 0x91457885eb0402 0x2cc05483bb07ca 0x1eca08dc20d007a 0x834058811b0402))))) (q (q (q (q (w 0x46c38e820c8237 0x1df414987848287 0x95422887770f1a 0xc8c27380ad016e) (w 0x11441db886f1132 0x22c439a41bd90b2 0x146c51481bd07c2 0x2a41d9889906f6)) (q (w 0x21bc42c84510166 0xbec12e41bd8996 0x9e4139838b0712 0xb941d382a30556) (w 0x1df4122c3e105c6 0x15c4ab8407067e 0x2a407884850912 0x6f422886c10c62))) (q (q (w 0x1fcc3ee820e84ab 0x12c08f825e841f 0xb3c2c0838b09a6 0x9141d383ad004e) (w 0xd3c107404b87c2 0x12c3ab834f0f92 0x12142448407067e 0x19bc360825501ae)) (q (w 0xf422880a9037a 0x12e0a1811b041a 0x21bc32887990e69 0x1ba20dec4510166) (w 0x1bb42c981890e4e 0x14bc05589970d6a 0x1de43c48761076e 0x169415d869b0682)))) (q (q (q (w 0x152c22880ad016e 0x2bbc078877d080e 0x114426084850912 0x6f431886c10996) (w 0x12c57885eb07c2 0x46c01e820d0286 0x1dfc08d820d125e 0x832025c11b0162)) (q (w 0x20f2025c04b0e5e 0x12c3a188171416 0x1e62055c03d0166 0x12c41e411b8b2e) (w 0x6f605987428287 0x35c2298a051431 0xdec41a834f0eb2 0xebc15c83e91162))) (q (q (w 0x2ac0de80a908fe 0x5e428a40ab807a 0xeac55c827314a2 0x22c416b843f0b2e) (w 0x7d20bcc43f0756 0xaac12e85cb01ce 0x16041c586cb09a2 0x46c0a281790b0a)) (q (w 0x2a41d7878f0ee2 0xf40de80ab0fee 0x2c440287c30286 0x39e2ee811a8157) (w 0x2cc025883d0e86 0x2c440280ab007a 0x2ac10087928157 0x81c3c941438096))))))) (q (q (q (q (q (q (w 0x50c3e341798fb6 0x46c277404b8096 0x3c20a1c5db0402 0x1e6439c41bd9392) (w 0x165c2ed8143041b 0x2ac01e80b30096 0x2ac100877e807b 0xf43d9803d0162)) (q (w 0x1cbc3d2803d8162 0xe0c1d9404b807a 0x19520a1c45b0157 0x6dc395420f868a) (w 0x95632e899c848b 0x140413b8a971499 0x10a41c483a48527 0x2a41bd88b085af))) (q (q (w 0x1cc403087f68647 0x1eac111873887cb 0x11dc21485b487d3 0x32c1d544778b2e) (w 0x54005801104be 0x132e286863505f6 0xb1a277c3a3096d 0x16644ff42c78782)) (q (w 0x287429983a30c6a 0xe8e57885011452 0x2a6a1e0c0970195 0xbec12f454d8afa) (w 0x1df426e87868b7f 0x15bc14e45cb8f1a 0x2bd4210429d8f7e 0x10fc09d8a508c5b)))) (q (q (q (w 0x21bc42c8abe8277 0xda41af8b448ca3 0x15cc02183b686d3 0x1da2021c8410522) (w 0x10362448485081a 0x171234cc51d15cd 0x24f44b1469b847e 0x10c2b783830c9a)) (q (w 0x139c36d88591082 0x139459c404390de 0x2b430a44e389c6 0x9dc16f44e7816e) (w 0x1ac60d8898085bf 0xde41848305096d 0xc262bd85b6860b 0x15961ee84310ac9))) (q (q (w 0x1b2e172804d05b5 0x2a069c0ad01a5 0xeda374c35d06ce 0x2b5a06cc0d90532) (w 0x2b3c32746ed870a 0x4341b9464f8522 0x1bbe0ad82e486e7 0x16dc379c73303d1)) (q (w 0x1d0618685b68e67 0x1f5a3ccc1e702bd 0x1e4a2f9c5eb0be6 0x1e1c30d878d053a) (w 0x1e3a3dfc3af0f06 0x218c4e247db9286 0x193a23bc3af08ee 0x17c36088590db6))))) (q (q (q (q (w 0xa44475848900b6 0x1e341a789ef0c9f 0x1dd425184db08ee 0x1e3c3c287790ec2) (w 0x197a23bc7830f0e 0x2e0a304c1b90c12 0x6fc3cd856b0a76 0x16643b081c502de)) (q (w 0x121420385b50b36 0xd44021872b0d82 0x136c327833f0692 0x1de430d87930946) (w 0xebc3c787870f0a 0x10e23b87830f7e 0x2b943c785db0f7d 0x1e5a021c77d0086))) (q (q (w 0x10e02180b108fe 0x1e3c02189490095 0x294418687328087 0x24d41d6857d0b0a) (w 0x6fe21f80c70b12 0x71626f82690da1 0x138a23bc2a709a5 0x1352271c829069e)) (q (w 0x1e2229dc9cd0b9e 0x2b822e7c82b0402 0x17ac1d1464f869e 0x197e05d80ec8747) (w 0x2bda2e7c5cf0f79 0x59c17683670a92 0x1b460f884d08a93 0x7f2212c4250f99)))) (q (q (q (w 0xa841e341fd83fe 0x1e5e134897e8e67 0x1cca3cdc0b10f01 0x97a399c46d07ae) (w 0x1ccc4ee8b0309da 0x11b41eb835b0542 0xe6c27889008f7f 0x210644588490b72)) (q (w 0x27d2431c19b0ef9 0x1dfa433c3d708da 0x16041e3479b8f36 0xad2480c4bb11d7) (w 0x294a484c32d0022 0x95c3ba493588da 0x24f613b84be84af 0x250e29e82ad099d))) (q (q (w 0x252607180e104b5 0x255e078801b01d9 0x3b4079803912e9 0x165c300495f93da) (w 0x1c4a4bac5b90b6e 0xe741cc8039003e 0xd624c5c0ed01e6 0xf1a0d7c1af0362)) (q (w 0x1eca1acc25d04be 0x1daa4c8c7b50162 0x114414e476b869a 0x1d4e1488752933b) (w 0x2164434877b076d 0x47c09184d28ef7 0x26c62808a1a90d3 0xb0a4ddc30116b5)))))) (q (q (q (q (q (w 0xe62161c9e5051e 0xad41e749c98702 0x48c08e880a939b 0x202e36489e68247) (w 0x1a5a45cc8b915f9 0x3c00486978402 0x243f549e78026 0x221a4f6c00f0026)) (q (w 0x221e1a78413038a 0x130a4f7c51d13c1 0x1dba190c4c50642 0x4a445a8849101e) (w 0x9844f389ec901f 0x3e00780090026 0x982168c46f05a1 0x176c49541f983f2))) (q (q (w 0x98434b86be93cf 0x3c17c82ef05e6 0x2bc05c852c8d2f 0x133c0d28546815f) (w 0x19fc19049ed89a6 0xf841d2467f92c6 0x6140c084bc93eb 0xd3c0e289728303)) (q (w 0x7162368a60830b 0x109225ec46914c1 0x15b41cb49738bbe 0xc2c3a043978ade) (w 0x2b4297430b8af6 0x128c598897c8a5f 0x5400586968e83 0xa224bec3651552)))) (q (q (q (w 0x105c24542898546 0x27ee13b8a4a8547 0x21604783330109 0x2932199c503096d) (w 0xd041cf450393f6 0x8043e349fb889e 0x281e0b38546940b 0xf32502ca050f25)) (q (w 0xcd431a4a1b9522 0xe1c40083cb07ea 0x133c19c83c69003 0xcdc19c83cc9453) (w 0x16c02080f0948b 0x10f4215800a8083 0x275e1c589d694a7 0x2a52136c34304d9))) (q (q (w 0x10ac1d3434388d2 0xe2c06183a69523 0x2a5e1ed8af0952b 0x1112285c50b1749) (w 0x2a556c2ed05ea 0xa224cdc99b0542 0x133c4f682ed0662 0x2a142a788be8513)) (q (w 0x297e13e8a5e8a9f 0x7d21cbc3970d49 0x130c09f828b1182 0xb2433f413f898a) (w 0x17ac56c467f92da 0x23061b78b928d4b 0x7661a881d90919 0x32a55fc4591509))))) (q (q (q (q (w 0x8ec4694ac1800a 0xa5614a82c4959f 0x161a162c3670df9 0x25c04d83c907fe) (w 0x200404f85868dfb 0x1bf41d383a907f2 0x122a04fc4a5070e 0x10408c43f98bf2)) (q (w 0x17c02d89408083 0x17e609888e08233 0x1e92400c86110ad 0xcb440047a58e5e) (w 0xe1c1e3432d8662 0x1604478480187aa 0x16dc2ad85b490af 0x116411d85c490c3))) (q (q (w 0x9dc4cd82da95af 0x1222572c3d314e2 0x6942694ae988b2 0x150c2a382a7094a) (w 0x150e0228980834b 0x2a7233fc84d0cfd 0x11d44bd4a9d85da 0x99434545378a6e)) (q (w 0x25ee15883ca8d17 0x2bae03482a505bd 0x9dc1c580c10755 0x1e2c26c87d895f7) (w 0xa1e54e828695fb 0x29a452b809704b9 0x11642424a579002 0x2a760068ac094d3)))) (q (q (q (w 0x2661d280990809 0x2622202c59d13b1 0x167446749d98506 0xc7e18f862e9583) (w 0xf545208a571385 0x43424b4b09870e 0x2cc61a089e8962b 0x202457c8af1619)) (q (w 0x6a42a341a7834e 0x2d2e25286189673 0xc3e015830f0509 0x224e5a988931299) (w 0xd5c13886590d3d 0x1f4c0228319036e 0x1e2c2628afd0d66 0x163c251851d09b2))) (q (q (w 0xb3c53d427189e6 0x12940aa815b09a6 0xb3e05b852e82ab 0x3ba18cc4510ca1) (w 0x3545a1435790c6 0x3544a044c581a2 0x10cc4dc452f81a2 0x15cc36c4651821a)) (q (w 0x2cf232cc39b0aee 0x2ce4268469f8556 0x1ace0ea81ef048e 0x7d230bc1f10c2d) (w 0x6a60a489070352 0x54159892d0d65 0x3425284d3066e 0xe2c2be81690026)))))))))) (q (q (q (q (q (w 0x521c8c391071e 0x752359c4e91492 0xe3c1c5857d094a 0x7bc1c884d083ab) (w 0xaca0eac4a503aa 0x8540708015125a 0x134c26881f5066e 0x1e8410985a1001a)) (q (w 0x12940e881d50b0e 0xe460b4816b0026 0x12ec25c830d0d65 0x185c06181e7156e) (w 0x85c2cd85a10722 0x12940b481d50b0e 0x7ec3c740c383a2 0x141459c41d5828a))) (q (q (w 0x5bc0f385cd0972 0x2740d481f50b0e 0x30c00981d1012e 0x75426884d3066e) (w 0x4cc0f44217894a 0x23dc2cc80148723 0x20f439b880c8b43 0x185e41d8805102e)) (q (w 0x23c416582cd092a 0x276c17883ff0192 0x161c2d085fd0b46 0x7ec07080a10566) (w 0x36c5b881a903ee 0xcdc10b839102de 0x75426984d10516 0x1c00680130186)))) (q (q (q (w 0x7a2050c1d1094a 0x4d458780c3956e 0x21845bb84b68193 0x6a42a38501175e) (w 0x134c2688051055e 0x2abc0e8869f0296 0x2c434841d5894a 0x32405081d50cda)) (q (w 0x75600781d1094a 0x32413041f78c2e 0xa2c2698aa50296 0x2840e884a503ee) (w 0x52c064825c83ef 0x129426884cf023e 0x277a08fc0a103a2 0x165c29f8247014a))) (q (q (w 0x129455781d515a6 0xa12052c11f03a2 0x12e409a898d0d3e 0xe4c17884e911e2) (w 0x74425287a10b0e 0x47c29880a50142 0x2adc34f825a814b 0x4cc1c884bb005e)) (q (w 0x75605081d1094a 0x12dc2ad855d0929 0xff41fb82f1050a 0x7dc10985870726) (w 0x8540fd81f507ce 0x1a7c0a584d300a2 0x47c05081d1094a 0x85e290826083ef))))) (q (q (q (w 0x2940b780a103ee 0x74425280c903aa 0x97458782b2814b 0x15040d484d300a2) (w 0x74425280a50292 0x1dc2052c11f0142 0x42052c0a503f6 0x161c1c486350666)) (q (w 0xacc02881f50426 0x19f40b781d1099a 0x29400784a51342 0x5b412d40c98a66) (w 0x2a94130411f8976 0x134c0a5811f026a 0x3c25280a10192 0x4d408f40c9814a))) (q (q (w 0x1344267814b04ba 0x29400780a1094a 0x47c09a869683ab 0xe441d084ba823f) (w 0x173412385870266 0x1440d481f5042a 0x129408f814b09a6 0x29400780a103a2)) (w 0x5183aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6896247072203837819573774380482564),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,1139532216055480348),(16,12544168821173281521669),(24,1153060607123431581),(25,76171182104311845520310405),(29,10847946548528264953876),(30,1139537711398051893),(31,10551960982613777399815),(32,1324212226974138407),(33,9335079439123485098071),(37,139103724535895),(39,972895731106242695),(40,8855477612802951536821),(54,65289853509024612403519621),(66,7637744768020833730696),(74,1531274456545288211),(76,340319257460493890709275695937201821098118),(79,4685803661178187157829537433280644),(80,1040457420286369939),(81,100067639189659),(83,8080475631340185878675),(85,1540282755714834454),(87,1824004582758588422),(88,16979255381),(90,92369446412309),(94,1121527164602957921),(97,69219342056131921282744484),(100,596759340776702470624214704309),(105,51682885410835),(108,1540287703718486023),(109,1148544913941913775),(110,279808000370424893023302664236),(115,1148557009375371421),(117,9335083938325132976273),(139,1315106069726666756),(140,1787969188669833225),(141,1153061709319676061),(143,69219342060625074274320518),(144,124804368744580),(145,15369609379),(149,12618144960200697258015),(155,810742502202318980),(156,15503581351),(157,626473226597592426626728304788),(158,1026919682631049348),(159,59487334344221021694586083048166318178),(160,56494218272293882079840806851290644484),(161,1540300897656692758),(166,8523413684433464918150),(167,1035923583082487942),(170,1040457421494231177),(178,1806001728584532012),(182,1031448573777313925),(183,102266259734690),(184,138550679445557),(188,139654687866944),(192,567044850418962585529831628948),(194,37783101282034714451451974),(198,10551960975468025602070),(201,761166618121920597),(202,13577312602188096593959),(205,92368641007625),(208,1148554810150936802),(209,102770058244436240212721684),(210,76775645059170552631640265),(211,113262516625542),(212,8523427186985741443222),(215,17614096561584327188257083269163917359),(217,1248986025796747394734326425294449235749904430),(222,436900846270332936),(223,636377653938335624569996877981),(226,8302007728900404797575),(234,8781690636508113330357),(236,436899746288926737),(237,837769598330101906),(242,15384967400829044949012),(252,824258247410106500),(254,1581239),(262,9445872513898264313884),(263,1002765587886708778216215642178),(266,1144046262788087982),(267,8523220009855862489220),(268,1139547061073059940),(276,92369446740033),(288,1148524020670759074),(289,9445881521099868192961),(290,756683909819277361),(291,1148522920622260386),(292,13208364209916567396390),(298,277332120402588641210264829996),(299,1581238),(300,7379269648765816537155),(301,887298196832829572),(302,896305396087570564),(303,950348591616016516),(304,92368775725188),(307,881519697280694527872081698889),(310,20605326109423714648438051064108302364),(312,172884213875438210139559112320511715639361),(322,954875284611965060),(323,76775202269755489650253956),(324,5152326320370260086189277071352006),(329,76473450452711899523522708),(330,99135754595077822269685767),(333,6653437518339196800118881595760708),(334,4685981958111276752969),(335,311994441502579288907440308268),(337,1585335794821365837),(346,1035941177416278150),(347,1035945575865442438),(350,3449113),(353,886464203882927368394676707396),(354,9445818459157327061168),(355,3837283095438648590344),(356,108211847831768195333365839),(359,1769950940997263366),(360,1148541614467752086),(362,626472924403044530714580517032),(363,1139531116745236676),(367,8449568166842304348296),(373,15053020595190753755202),(375,923326993851793540),(377,932334193106534532),(379,9408974517204422500559),(380,986377388634980484),(381,119860593524899),(386,72543998803600184572494024),(388,139104060465372),(389,139103456305349),(391,116561655931021),(394,626470203840285498540880658594),(396,15238595941778422685775),(397,61147003104702867452716371966354128924),(399,2150158271677700482952799449350159),(400,7261909808262209505806627541467208),(401,9335025395925070274581),(402,8449581673792693928069),(403,2515281263158786803703400460992540),(404,140754468946013),(405,34156213174255431157792848),(406,77380661294731738014687439),(414,131957436235919),(417,1013430327178879126),(427,10331077493571463594004),(428,67103352950414751847989380),(432,307042076661112988414421516332),(436,981899631222128785),(437,51682885574663),(441,68010268698602296885616785),(459,309517654655852345189689081929),(463,3579091736498750930966),(465,76473745654668521815842913),(472,1040457422299537541),(474,1121520016770269310),(477,139104932864213),(480,810733704968315012),(482,122608969900183),(498,136352864796681),(500,105565331357749),(508,436899746758705172),(512,1265562078530797588),(513,1040455223679312073),(514,77380661375804228358594766),(517,1010265462141191375150966882370),(518,1010265461698437987236542169117),(519,1711436585126027349),(522,436895898468384797),(530,140754468741339),(531,1117016417478754461),(550,1585320401255964703),(558,1130507972356915350),(561,136349911359541),(565,1148554259522642124),(568,8265145769249046364316),(571,1040455773166575782),(572,139653010940118),(574,140204713124045),(582,153936526999569),(589,76473450434700800018325649),(595,15436906723),(597,115457101755155196991250463),(598,267426484283635819374929559620),(601,92367500353631),(602,436899747228958751),(606,8302021240249378291847),(610,262463238002884740210099412996),(611,1819512527936462894),(613,5132036482521614609740739795910812),(625,13577884560991651110985),(627,1842008535035191302),(628,1135039063399170220),(629,13429788191944442740780),(630,972891882211819653),(631,8707894651365222981845),(637,309519165997544756919495245870),(638,307042983687519092713074475052),(639,13503521126143398363185),(641,567041827846181653771925487748),(644,9408979020804250853538),(645,9445818445962918887597),(648,1387155418031472676),(650,1080994217999302828),(651,314470321470415540720478142508),(652,981901280825409620),(655,1139534415213011077),(662,1823994134176776196),(663,1787965338030366724),(667,1148557009375387855),(668,77380661380303427791585442),(669,77077544364577448055324822),(673,3911029531088892821543),(674,1080995317645164718),(675,1144046262788145326),(676,76775681912113108325081253),(678,9335183028513058496708),(679,314470926191647330608160972862),(690,9335137992516583399625),(692,348489191385925354324619846342153684394153),(696,10331113540514049720342),(700,1878068121400131634),(712,1148554809681158351),(719,436899746758688776),(721,1144052860663316666),(726,8449599696438547423365),(729,122113314269304002955452469),(734,1069618581506773910340428619824),(735,65894242622850078675615876),(737,14093884496542821785631),(741,1080990367829262441),(743,107),(752,9408979014204631015586),(761,141304224686144),(764,8449626716386238996613),(770,2629913),(771,292768063860949012),(772,33853833920188962826453008),(773,2040001),(774,100064081485887),(775,1769972931565568044),(776,1040453574143418569),(777,3318039),(778,1842008532686258180),(780,1139536614974136489),(781,1144031964371361887),(782,279807395833728110513388732462),(783,25692699239112873404039188),(784,3547445),(785,1126024165952250003),(786,21763099804354644795244548),(787,3318025),(789,3318031),(790,2515281262251981731506388558430236),(791,262470492037476332793191841836),(794,1031444175731146949),(795,2695449),(796,3514649),(797,3547417),(798,214020291254243630300654520572190951052600703864324100),(799,3350811),(800,3383583),(801,3547423),(803,3252517),(806,3252519),(807,38387896287281850679541833),(808,9445746392766927315089),(809,2039872),(810,14942340130748496445506),(811,138555176706172),(812,841830662511993713534555160596),(813,1819512527466643500),(814,1842030525603495980),(815,153937332576278),(817,1126004372998119578),(818,46733740654612),(820,136901479956544),(821,3350845),(828,3547457),(829,14093884498192089227295),(831,267919558568477607174841064820129082938210620164079682),(833,3318087),(834,3318109),(836,12138466567739165966416),(837,12544222866021097775177),(838,3514697),(841,122106193763037307189338165),(842,16711598261),(843,9798992004),(844,14093884491596093415511),(845,14093884489946221633567),(846,138548934615093),(847,1040455772226904199),(849,1751936540138848260),(850,1139547611097374921),(852,3514709),(854,16913473660),(856,279806487811053695101948977158),(858,3514711),(861,8892362091552025682056),(863,136354073264332),(868,3514721),(869,972891882211803271),(872,1071983720075288727),(873,3449189),(874,3481957),(877,3383655),(879,3449191),(880,3481959),(884,1085487370991116421),(886,188022797295635),(887,7969930299079092674725),(889,72544293960501566184505492),(891,309521886228302930912586989648),(892,1153060609606951141),(893,3481969),(894,68312389455026564260602003),(897,111225344855152483302383633),(898,9150544413602230616196),(899,1144014365272825887),(900,9335065929974743187604),(901,77380144799411771899838671),(902,1139543212245655709),(904,3416445),(905,32039670540121858879045636),(910,1139547609217957984),(911,414377899525832712),(919,16711581748),(921,1013428127752904905),(925,12214525975),(926,1153061709319749822),(927,116558701961237),(928,108210667240147478123126831),(930,84632482011280210482266132),(931,16711606324),(937,34155954870293305093595158),(942,262470492295739760873408970758),(943,7859069666459330330756),(945,8744729581171271827592),(947,1720444883154198590),(948,123314603042287727034376258),(949,111225344864159682825822285),(950,1130522268155822230),(951,11363649242107861958661),(953,34156213156237184156172336),(957,8377269068686498840691419730460694),(965,108505778346419773397311553),(970,1261144240944488477),(971,107598382910852910686052425),(972,6678514081137148731528),(973,139102583947432),(974,14020088513050473963612),(975,1085498366040080493),(976,1148555905367113890),(977,279804977391748032151549034516),(978,1474612),(979,18791604244),(980,819740900598718549),(983,8302016732800721682577),(991,8302003220902126739618),(998,140754468700379),(999,136904230830144),(1004,13208364209916567396422),(1005,1376320),(1007,3023129),(1008,572010485097603134),(1013,136349240836228),(1024,1121518367436087494),(1029,235860210229328),(1031,126034501659974902866935813),(1036,977386677893398592),(1040,9187564039927510933664),(1046,12839492374438441771036),(1047,188022595969055),(1049,1153054011731583152),(1051,8523404687681584226503),(1056,8458398706495535807934371929292820),(1057,76473782579684614330654773),(1058,436900846270332948),(1059,16711680064),(1060,3416421),(1061,279807698323500494243930701892),(1062,1585336894333083733),(1063,423386198426435604),(1064,423386198426435592),(1065,436896997308620808),(1066,1540284404713701407),(1067,9298240002968425955524),(1068,3383639),(1069,4612235516962065334364),(1070,14094443002825301549118),(1071,14093884496544566927422),(1074,1139529467276009619),(1075,9445746393866841956512),(1076,15503769763),(1077,1130524467246309524),(1078,1148557009912430812),(1079,3383679),(1080,815249400431542409),(1081,1013428127551529110),(1082,7969952822025367494789),(1083,140204712886465),(1084,14093884496544566927454),(1085,1121515616441466952),(1086,140754603188444),(1087,1589822351347335190),(1088,4686022494356415168604),(1089,262474421489161483201370275844),(1090,140204713124056),(1091,37783101282034715055530057),(1092,176478126587984),(1093,3416405),(1094,3579091739247865643028),(1095,3579082728199984545812),(1096,1589840494832894014),(1097,314470925933374897526839713823),(1098,1724931989905834064),(1099,8523368657784919367830),(1100,115465033918161135642271766),(1101,14093884491596093440062),(1102,4686022487208448499743),(1103,8117540287063797637321),(1104,124809201172684),(1105,140204712927452),(1106,4686035992508765700127),(1107,8117540287063462060180),(1108,8744680039376146169992),(1109,990910679573217349),(1110,1153060609002873052),(1111,631424986791600399434116333730),(1112,9335025395928627650708),(1113,77379554476576516559077533),(1114,3416373),(1115,1153060609002676381),(1116,279807698175895001061485166640),(1117,257522057164249056065618214932),(1118,139650863194285),(1119,4685968442362645954608),(1120,9445872508949925068945),(1121,140754468700269),(1122,153937332396051),(1123,9335052421375286984858),(1124,127008962560166),(1125,1531270607113969684),(1126,140204712927445),(1127,9224371956933029240979),(1128,391842307055452179),(1129,38388006967746290789105712),(1130,2576145827664243249198766473297964),(1131,16711745608),(1132,1013430327178879174),(1133,7969952819276588228756),(1134,972895730300788883),(1135,972895730301067411),(1136,1031448573777617060),(1137,12544240880419607224340),(1138,1441221704109391903),(1139,3449161),(1140,31435650401713008532815880),(1141,1022439175701061830),(1142,1153061709319880926),(1143,38386973864503724162400276),(1144,9298240002969432588484),(1145,140754468757724),(1146,1117010917370028164),(1148,1139536614974398628),(1149,9408956492909435797708),(1150,4686022487209388245054),(1151,65289669037080275546341511),(1152,69219194500201977594020004),(1153,1126024165750956215),(1154,1017933926738911415),(1156,8486484173537817460935),(1157,188572754493532),(1158,3579091739247999860806),(1159,34156213174254881670037540),(1160,1139534965237235890),(1161,108203546882508916916019270),(1162,1071983720075149383),(1163,1139547059999383758),(1164,16711688374),(1165,16711598144),(1166,1031448570488758405),(1167,1585329197751697481),(1168,105565331554429),(1169,100067638419477),(1170,12101573076290862874641),(1171,4686035992509906690079),(1172,314470019275912684102266372134),(1173,140754200223957),(1174,1085493419445952713),(1175,16711688360),(1176,136900472971329),(1177,16711483517),(1178,77379554463065167384281233),(1179,136352931848208),(1180,29058301960),(1181,1585329197751713809),(1182,1062975420436652196),(1183,9408812373322977894601),(1184,1787965337157812228),(1185,1148544913740849359),(1186,136900472971317),(1187,9335025395928628043977),(1188,7932987261437885997188),(1189,16711483444),(1190,13208440776058035019846),(1191,18791718932),(1192,7261716721353962852079567725461605),(1193,911158024905821670478988050469),(1194,119860593524918),(1195,18790662149),(1196,99136086640987943144570948),(1197,1783483730447679532),(1198,1711436585126035539),(1199,841883855432596268745663037460),(1200,1148557008100139191),(1201,14610298737421724516418),(1202,3023201),(1203,13023869734385554604100),(1204,31435650392705809278091332),(1205,911201249575474169020322480208),(1206,1585329197751640141),(1207,136347965464671),(1208,990910129817329812),(1209,140204712927451),(1210,76473708756679523212951744),(1211,4462662491399397460933783316930568),(1212,999917329072070806),(1213,8523368657784918950023),(1214,1013429776953229513),(1215,13134568226422474448964),(1216,3910970977696532979718),(1217,9335174030110769184968),(1218,2271810634803806764752605657825289),(1219,1071983720075550921),(1220,990910129817288852),(1221,841883855432555732500256227348),(1222,108312969494662),(1223,1040449725718405270),(1224,139102583947446),(1225,1441187618040832017),(1226,1720444884026376251),(1227,9445872508950931685538),(1228,140204713058524),(1229,8043748802220925706402),(1230,4685981958111478079561),(1231,23689609224),(1232,1085494518957400239),(1233,74961592143371466979074180),(1234,7969961829224622252167),(1235,999917329072046230),(1236,1139547059999326365),(1237,9335115471767049961634),(1238,9408924967160811716770),(1239,1585388572453380169),(1240,1139543212379906212),(1241,1117025213370474697),(1242,193520556802127),(1243,1085494517078286505),(1245,12101532537847171063878),(1246,9408961006405741690977),(1247,138004683088070),(1248,122408425186410819356295234),(1249,1121517267924459668),(1250,140204713124076),(1251,999917328870326343),(1252,1531274456545263635),(1253,436900846270316552),(1254,569519521387309359252768997510),(1255,9482775003198496850098),(1256,1661881595122647120),(1257,237501021913168),(1258,8228220748206916026504),(1259,972894630655205523),(1260,8449599695888791535749),(1262,8191327264457543311495),(1264,4685968444011913281567),(1265,140204444623064),(1266,13208337187768711651407),(1267,1148557009912258773),(1268,1585320400517718047),(1269,1148538315999994054),(1270,9372026980363782439110),(1271,38387564200849226951163935),(1272,262463238002839705312464781316),(1273,1585320401457192977),(1274,9187469457737461080260),(1275,1035950524204638342),(1276,8523368657784315240595),(1277,3579060206902843064342),(1278,9335065929974743072916),(1279,9445872513900143747292),(1280,15680241429891131244592),(1281,1117003218305491076),(1282,17047691390),(1283,1144046262788145325),(1284,3579091739247999860758),(1285,140204712927389),(1286,7674777890300112208007),(1287,34155954870289455863029782),(1288,569517707998579934010404946054),(1289,8486475169636828758163),(1290,13208377720165357969481),(1291,115457101755155197662339103),(1292,1585320400987488287),(1293,534855084371945943980223676552),(1294,129757876101316),(1295,972895731307823254),(1296,1121515618656649288),(1297,959366237707739270),(1298,1148557007496159389),(1299,13577600837514064396392),(1300,69823804983961882663182534),(1301,14093884491595489370191),(1302,1031445275377049801),(1303,8449622216635707965641),(1304,1153060608667295957),(1305,9445818463006959935664),(1306,7969961830873688367239),(1307,12544240884268099248148),(1308,13134590746619634556964),(1309,563003285842878486),(1310,1013429776953188485),(1311,1126026915805282482),(1312,990910679573217413),(1313,414377899525849108),(1314,1076479072627450006),(1315,8117540287063193264261),(1317,8449559153044570308740),(1318,8449581680390569533588),(1319,8523368657784315347080),(1320,1139548160517644445),(1321,995412629462950021),(1322,972895731106570390),(1323,75263823593770421912248452),(1324,9335174021313602404500),(1325,972894631594926228),(1326,238048629997616),(1327,8449622214436684669076),(1328,999917878962176135),(1329,1080994217999245484),(1330,12101573076292473528387),(1331,186922681524277),(1332,1585336894333091871),(1333,136905372737751),(1334,69219342056134121580953732),(1335,9335137999112780685444),(1336,1139528917520589001),(1337,8892303534860459868296),(1338,990910679572709523),(1339,436896997979709460),(1340,8449581680389965119635),(1341,127008962543780),(1342,9445872495206566863053),(1343,1071983719337238694),(1344,111225344864159680946511889),(1345,15680241429891399680048),(1346,4685968444013859700798),(1347,62871706577752443885592712),(1348,72845344589573134576918664),(1349,140204713058533),(1350,9445881516149314232496),(1351,8892362086054467592393),(1352,8080646798916378140820),(1353,1585320401323089951),(1354,990910679572979859),(1355,1139547611097391305),(1356,92367500091455),(1357,9335065929974743187652),(1358,98966516703367),(1359,140754200305877),(1360,8707894651362471149736),(1361,1139547611097506012),(1362,1040457421293019305),(1363,4686036005155297280092),(1364,1013429776953188487),(1365,8449626720235536687237),(1366,1135030266232430748),(1368,1031442526463664276),(1369,123314344747336099095494722),(1370,1071983720276877513),(1372,8449599694789079015572),(1373,1139532216055480488),(1374,20605184100368234344513846969725632540),(1375,4685968444012920029215),(1376,9408839397670124757139),(1377,15089945617330784911409),(1378,1153060609002799277),(1379,1139534415213011092),(1380,13245334269153927553118),(1381,995412079304810661),(1382,2292174757820739162940198124306436),(1383,38388006967746290788991007),(1384,1720444884026400827),(1385,1148557008368713906),(1386,77380144799411771899814089),(1387,14093884489946423107615),(1388,140754200207561),(1389,1116978477884252253),(1390,1148557009912447198),(1391,1139534415213011140),(1392,38387896287281850679541840),(1393,999917878961578119),(1394,626466878925324163788406595746),(1395,1720444884026613847),(1396,1585336894332993567),(1397,69218862422775455957721223),(1398,1022438075987951764),(1399,193520556818509),(1400,139104932995288),(1401,1010265461440143036158426333250),(1402,12876304794493026664514),(1403,1085498366040055973),(1404,38387564200851427920691238),(1405,8449599694788474675347),(1407,1117024664284897353),(1408,122113314206249757130080309),(1409,999917878961954963),(1410,66801121450496542247518344),(1411,65289853518034010883276933),(1412,9187478468785342161058),(1413,1040455773166313607),(1414,77078245444448234050519202),(1415,1031448572972146821),(1416,14093884498193834369086),(1417,15385134050510213890067),(1418,68010268698602297355378833),(1419,423386199433322527),(1420,1842030526073315374),(1421,1842020080779714564),(1422,18777495616067495222851165422361100332),(1423,14093884498193834369118),(1424,1040457421494231173),(1425,1585320400853270605),(1426,1040457420286337199),(1427,14905541226988472623148),(1428,945894393560867997995703517246),(1429,479138676634410564464328488649847200038956),(1430,13208422760010325221414),(1431,9372026980363782176934),(1432,1585320400450560031),(1433,13577312602188096602157),(1434,38387453479834795660140561),(1435,115461750888668850079776862),(1437,8449424029661579591814),(1438,1040455772025577607),(1439,14093884491595489198127),(1440,1139543212245418148),(1442,119860593524904),(1443,13134550211474074664996),(1444,153937466613780),(1445,1139537714687090857),(1446,17614096554156082120668585983861948447),(1447,1932095923027591238),(1448,1022421581300023446),(1449,115457101755155197461012511),(1450,1842018981268070406),(1451,14093884496544566591535),(1452,111225861386506744799698991),(1454,92369446248501),(1455,136345952182359),(1456,136354475008087),(1457,136347965202495),(1458,136347965448279),(1459,2031809),(1460,140204713124060),(1461,1824030971037630470),(1462,12282306612),(1464,1085494518957334694),(1465,1117016417277452433),(1466,9445872502353861918882),(1468,9408956502806651158732),(1470,111225344864161882049978405),(1471,4169428084752130891798),(1472,1441214007528112175),(1474,140204444491992),(1475,16643710999),(1476,1085493418036633764),(1477,76473819441644812828483746),(1478,1040457422299799716),(1479,69521204585161854402232454),(1480,16913473705),(1482,138555108630581),(1484,13577871053491706396720),(1485,1585403414786572375),(1486,1585329197751697425),(1487,136352328024117),(1489,16644579497),(1492,762659319474267695125717221380),(1493,139104060399773),(1495,76473819441644813566705826),(1496,1010193228122421061514877747227),(1498,5132016674573996467982646822371460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599041,get4 s2599041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32434f8b0f042d 0x129400781d500a2 0x28408f40518142 0x240fc40a5894a) (w 0x2cf2052c0a1014a 0x26340f440c98562 0x12ea08fc25b005e 0x2a94434811f1676)) (q (w 0x14406480a103a2 0x4d4061411f894a 0x29405081d104ba 0x47c15384a50192) (w 0x48c53640a180a2 0xa9c0508009023a 0x14406480a5023e 0xe344884009894a))) (q (q (w 0x28623288be80a3 0x2032052c635096d 0x1e02061c8050162 0x2ec3bf411d8096) (w 0xe942158a9c823f 0x2d12091c3890752 0x26c2099c423085e 0x4d62808a1d1596)) (q (w 0x126a0a5c4a11229 0xe3425e41d18872 0x7a623a832c83ab 0x9520fbc2ad1451) (w 0xa344fd41f989ca 0x85e05688d08427 0x6ba12ac2ff1579 0x21020b1c1b302c6)))) (q (q (q (w 0x30445341af8176 0x21c0ce80808367 0x75c0534087811e 0x6761238538814f) (w 0x273212dc3491645 0x1e72146c00d01c2 0x9ec25d42af8b1e 0xb2e2f88a308567)) (q (w 0x125a166c0c114e9 0x1e1a178c36308da 0x12ea196c7bb0402 0xa0e098828315da) (w 0x1272050c23b0141 0xc1c24e41e983d2 0x46414a43338932 0xe0416189630e26))) (q (q (w 0x15d445d429586fe 0x10cc52342c38c3e 0xe242118a2e8723 0x18ec36683188727) (w 0x1ab441d43198c62 0xea6102872e8743 0xf9e13a88a9096d 0x15f42c286f314a1)) (q (w 0x18041ee83a711b6 0x31c018843f037e 0x6fe15282e28063 0x112417587690545) (w 0xb1a151c40b089e 0x116447e435386a6 0x9447043f78476 0x2a4a1fec5811496))))) (q (q (q (q (w 0x25a21ffc45310fe 0x14ea205c341051e 0x1e84481444f854e 0x165c301449b82de) (w 0x3c406a8b548943 0xbac4b1811901e6 0x113412d8b31118a 0x62c0c884c8897b)) (q (w 0x1bb44ab88828317 0x1326229885501ae 0x1012266c8eb130d 0xbec4cd440585ea) (w 0x14861b8856885f7 0x14e60ea81c50021 0x133615383d70999 0x23ea29dc0750111))) (q (q (w 0x25ec34b455b88ea 0x15a648988788abb 0x1a5a2c2c4730809 0x23ba2d0c0c50182) (w 0x15bc47e45cd88b2 0xb6a301c4511412 0x26d44af42a5854a 0x73e0e78b128c2f)) (q (w 0x187e07180e10d2d 0x38446f83431335 0x10b45a2466d87ae 0x129430c81708cfb) (w 0x81c3d582050f4a 0x12e413e84e88c33 0x5c213ec4a514f6 0x1eac10287a5110a)))) (q (q (q (w 0x5c43d24691840e 0x81c3d582050d67 0x29418884ca8db3 0x1a5c04f886512aa) (w 0x1b6402587b51616 0x54446484d1066e 0xec41028765094a 0x1a5c04d8586813f)) (q (w 0x1ed458583871386 0x9f42d585af0096 0x12941d8809f0972 0x26e30c82050b16) (w 0x6941c789d5078d 0xa1434b8155054e 0x291204fc4a51616 0x28c028895501ca))) (q (q (w 0xd3c20a873901fa 0xbc590802b0f62 0x2c2c05e809f000e 0x17b44c885af0f6e) (w 0x12e4131830d09d2 0x18642c584a514f6 0x26c3d986910f82 0x202c333402b840a)) (q (w 0x72c05181e3118e 0x16ac2d789550b0e 0x272a017c7a50a1a 0x1cb403084c71382) (w 0xa1418782fd0112 0xe3c1a7802f096e 0x11dc34b87b1060a 0x17b44c887b71616)))))) (q (q (q (q (q (w 0x1eac2c587bd0f5a 0x248c3e387c1040e 0x8143d2809b0f66 0x55c0ad8131024a) (w 0x8540d58189066e 0x54426886911192 0x1e940b884a50056 0xae10387ab040a)) (q (w 0xac017c5eb02e1 0x81410387a50f56 0x12a015c7750b16 0xf543da809b8d2a) (w 0x76c028409f8056 0x20dc10a895502d6 0x2ed40038005029a 0x2a82051c991094a))) (q (q (w 0xbb4286854702ce 0x11c2051c4a50146 0x1cf423e8955085a 0x1d942c885e110ee) (w 0x4d445640fd8bde 0x80c07e80a3029b 0x2f423f85ef040e 0x28e015809f094a)) (q (w 0x2d2c5c5813513fd 0x1d942a08b7481fb 0x16e209ac4a5017a 0x16d42cc89550a1a) (w 0xc5c4aa4135826a 0x1ce44c5842d0882 0x88c132863b1116 0x247c44786cd0d86)))) (q (q (q (w 0x1f041a78135080e 0x1ef43b2820901fa 0x1e9405187ab1246 0x16243d8809f0f66) (w 0x264204fc6950056 0x2642051c3e107b6 0x27c3db83df07b2 0x1dd436c802b0146)) (q (w 0x27e11287a48057 0xb540a640fd840a 0xf6c4fc41358746 0x1e941128656829b) (w 0x8943c841518012 0x55e2748aa082ab 0x91c1dc85890ba9 0x129406d849b0f42))) (q (q (w 0x80e19883788357 0x1e6c104c3db149d 0x54413d82b3004a 0x5343cd427d894a) (w 0x1a7c0a8827d0d2e 0x2afa0a6c201094a 0x9f63c987490476 0x146c13e834f0ef9)) (q (w 0x9f610084a5017a 0x22140d5850f1389 0x534100879b04fa 0x1e320a6c151001e) (w 0x7c4522427d8402 0xac0a6827c8567 0x9f61008780829b 0x16bc3118aab0d2d))))) (q (q (q (q (w 0x151c0b38aa10b56 0x24ac064838703ee 0x1294004820107aa 0x544025827c83ef) (w 0x279c0fb427d8012 0x129405e814d04fa 0x4d20a6c02b02a2 0x5440a685eb0402)) (q (w 0x28fa09ac02b0012 0x3244c681d7071e 0x8043bb414d894a 0xac0ff813502a3) (w 0x7de1ec8782826b 0x1ab413ec2250eed 0x243d281ff060b 0xde62f68424861f))) (q (q (w 0x4dc286800b0f06 0x29ec0048a1d0306 0xf321d1c30f055a 0x6ac2c585c903e2) (w 0x6ae25284cf09a6 0x6ac4f681f70565 0x60c1d184d3099e 0x3c2528a1d14f6)) (q (w 0x8540b381568357 0xf0c00589cf00a2 0x7b40f888c9055a 0x187c00484a50b16) (w 0x187c14081f70da2 0x17fa0f6c1ab094a 0x2a0f8c0510686 0x17b43c142818502)))) (q (q (q (w 0x161c55081690b46 0x1a5c142838f061a 0x7ac0f886350502 0x240ff80c90b16) (w 0x13444c381ed0356 0x129426782ad0342 0x171c10a41a183ee 0x2a840a681670eda)) (q (w 0x162c00484a50972 0x27b40b38214829b 0x1e0c2f68b8502ae 0x162c522814d061a) (w 0x6ac0f681a103ee 0xac09a8009094a 0x474187802a826b 0x4d60158009026a))) (q (q (w 0x22b416a84ef1305 0x12942f5850115e2 0xac09a830f0012 0xeda004c02b0402) (w 0x137c1cb402b9216 0x1cec3da413589e6 0x55e102804a829b 0x2d5a0b3c9c10b65)) (q (w 0x238c2638b270ade 0x19c4437888b0442 0x10440b389c10cde 0x686134834f111e) (w 0x16cc47183810a59 0x16c02f86791116 0x122447486cd0d86 0x9a41a784df0342))))))) (q (q (q (q (q (q (w 0x6ae5b487c68343 0x248c44784070342 0x1eac3de87ad0f4a 0x243dc8269040e) (w 0x1ecc0f6c205069e 0x1ec40ab87b507aa 0x1f043db8b910146 0x137c0c941f18402)) (q (w 0xf6443d87b30f6a 0x1ef40f8847f07be 0x8043e080090f72 0x2134107848883e3) (w 0x19dc36685b312da 0x111c07686390c76 0x160444b83c7019e 0xa9c49187a50512))) (q (q (w 0x22144c887c7040a 0x1ef43d680091722 0x1edc3d581f10f82 0x7de1ca8201040e) (w 0xa2c223837b078d 0x104c0c28887026a 0x64c3da81ed0f8a 0x1ef40fb87b109be)) (q (w 0x7c43e080090f72 0xa1a09ac2010f6e 0xae458483a51482 0x253a0c2c3870012) (w 0x295405981938c76 0x247c4aa87390d9a 0x101c21d843f0852 0x55c3da8387030a)))) (q (q (q (w 0x1f040078b91110a 0x1ecc10287a50f6e 0x55e0f88201026a 0x2a405988b10e71) (w 0xb8c038872c830b 0x2b5a038c33f06aa 0x51c26a874b0a36 0x25c452088dd0d2e)) (q (w 0x21bc3668487080e 0x111c1c386310c76 0x1c615380710c22 0x2eac26a8a0714c5) (w 0xf0446e8697028e 0xcbc4aa842912e2 0x15c10482e304f2 0x33c0c2807101d2))) (q (q (w 0xa9c1c38a710c22 0x12c3e387b5131e 0x1edc3e08009110a 0x8143d282070f56) (w 0x1ec40f881350f66 0x1e940b8820102ae 0x80410387ab040a 0x8142f686b28097)) (q (w 0x81c3d581f10b16 0x1a5a025c04b0402 0x127a038ca47059a 0x12c3ba413586da) (w 0x55e0258776828f 0x12c0a382250cd1 0x162a0c2c1470e8e 0x17b4025879b07b2))))) (q (q (q (q (w 0x1ab41dd81850d5a 0x187c2ae4185830a 0x10fc4328a4103db 0x7de025878c83e3) (w 0x1ddc3c0803d02a9 0x7ec3d281ff0096 0x18541514207828e 0x83e21f89c28413)) (q (w 0x8561ed82a70511 0xa0623a853d0ba1 0x18ec19f86cd15d1 0x187c32f84ed0e92) (w 0xf6c1538897019e 0xa163bc81a10efa 0x16d421682811689 0x1e4c2ed828188fa))) (q (q (w 0xa162bd8581050a 0xa062ed85970501 0x1e4c10a81a10ef9 0x1e143bf82850502) (w 0x7dc02580090ef2 0x173c0a381fb0f4a 0x7fc0ab41f7840e 0x47c0fb4157828e)) (q (w 0x51c0fd87a50096 0x12c5ae411f82ae 0x47c0ab81f78f4a 0x7c208fc14703f6) (w 0x7da0abc38707aa 0x81c08f815703f6 0x7fc0258777028e 0x5543bb411f828e)))) (q (q (q (w 0x47c0fd87a50096 0x239208fc14703fe 0x13b20a3c4591112 0x47c3c14157867e) (w 0x1e0a025c04b030a 0x1ab208fc7b70402 0x1e6c1824185844a 0x17d40fd87a5153e)) (q (w 0x8040ff804b023e 0x7c6025811f14d6 0x29ac4c889210d59 0x12c2fa8a9f1232) (w 0x7c434a81f1023e 0x1eac07e877483e3 0x26c3e240fd9232 0xca4477409b81fa))) (q (q (w 0x7de3a5870708b2 0x81e2cc87ab0f8e 0x246410384731379 0x17ac3ba82051246) (w 0x1ed41ea87b303e2 0x3f43e28af10136 0x54c41942078096 0x11d41de84d512aa)) (q (w 0x1ed43ba89bd0a62 0x1f14578809b0bd6 0x81c02581f101fa 0x16c420381d882a7) (w 0x70c0e48b8b0e5a 0x1844e541d98eca 0x23042b5872d067e 0x7da10ac50703b2)))))) (q (q (q (q (q (w 0x8544aa8533137e 0x7de3e38447077a 0x290c10ac407132d 0x26dc2c083cf019e) (w 0x1d9429982ad017a 0x81c0a981f704d2 0x1eac3ba82051246 0x1ecc00487b91232)) (q (w 0x1ec404d87b507aa 0x1f142f58af10146 0x2602581f101fa 0x20cc1838535132d) (w 0x255428381d90ad6 0x81449182070012 0x1ed41ea87b30eea 0x2bc405187b10136))) (q (q (w 0x1d9407e87c50bd6 0x804004c1f10096 0x8ec10a88ee8137 0x1d243b080bb08b2) (w 0x23bc20388f28147 0x7d43a4823108b2 0x5242c184d5077e 0x1e4c05189a10a6a)) (q (w 0x7c405d87610a12 0x7fc04d858b0eee 0x12c00481fb0f4a 0x10b422085188147) (w 0x1e44051877e817b 0x28e04d858b07aa 0x2404d81fb0239 0x28e04d80a30f22)))) (q (q (q (w 0x28c0ff809b04f9 0x26e00481fb0f4a 0x28e29982ad09a9 0x26c2fb81510011) (w 0x7ec04f40fd8096 0x2432b80fd0012 0x26025809b0bd6 0xe92025c4490155)) (q (w 0x235204dc38707aa 0x5434b409f8442 0x10d4055c00b0022 0x4761c48a9081fb) (w 0x1dfa0a4c44101fd 0x13b20a8c77d04d2 0x2c2df4153947a 0x1ddc11487908017))) (q (q (w 0x4d6086813483b3 0x2a120f8c36d1629 0x4400541f78a46 0x7ee51087808017) (w 0x2aa0ffc8910909 0x14ac542420587ea 0x2aa10ac341040f 0x1232114c4290876)) (q (w 0x37213ec0bb0c66 0x3762a9855905fe 0x154c3418173164d 0x1bec1908b111472) (w 0x1c5c4f2886f0da6 0xabc37b870f0e2a 0x13cc28e878b0946 0xb320b9c58f09b2))))) (q (q (q (q (w 0x17b42c542818866 0x6fa143c185050b 0x2e220dfc0ab1552 0xa261b382750dde) (w 0x6d427b8127121d 0xace1da87828547 0x1e6c021843f1159 0x19ec25586ad0f1a)) (q (w 0xebc09586b50e4e 0x4ae3be80090f0e 0x22cc5a284370269 0x291a09ac3d9126a) (w 0x11a45a242d5887e 0xf5c24f849906ca 0x2641d3430590ce 0x7fa04cc5990852))) (q (q (w 0x84432e8a851762 0x6c40da8643020a 0x116450b89e10e52 0x1d24186c51d0476) (w 0x1ddc06787890ef2 0x1e342f687830bde 0x1e4c00487870bd6 0x2ca2187c7910bb6)) (q (w 0x1e42190c7290dca 0x101c27885a70b72 0x222c424839d0f2e 0xe92194c0bb09b6) (w 0x4ce09983658c6a 0x19fa1c0c1fd0ee9 0x18c431d86db0d9a 0x15bc44043978a3a)))) (q (q (q (w 0x10f41e981b28747 0x54e20181528367 0xec627b8b7d095d 0x262a1dac51b0f3d) (w 0x3143af43b78176 0xefe004878e8773 0xf8c3c743c38f0e 0x10d608e87ae882b)) (q (w 0x296c58388dd04c1 0xfd41b4443b870e 0x1b61f08a4100da 0x10ec1d280491609) (w 0x24fc5a28a1f04e6 0xf4c4f5838707a6 0x8ec12288be86d3 0x1ddc30f874900da))) (q (q (w 0x111c1e98a1f070e 0x1e4c28e83811002 0x1e3c004878706d2 0x1e92036c28b0eea) (w 0x76411280c7818e 0x1e1a1b4c7770b4a 0x1e342fe851d0012 0x43409a443b8f26)) (q (w 0x11264998790826b 0x11e2238c34f12cd 0x74c3d2447788fe 0x121e445868a83a7) (w 0x126e3c38acf0e91 0x32a0edc1dd03b5 0x77406640cb83ba 0x79e0f387a4819b)))))))) (q (q (q (q (q (q (q (w 0x1e9224fc8710f49 0x774105412f825e 0x4de0ee81368417 0x1e9209ec1dd0279) (w 0x288c3d244ab90ea 0x132e0ee8a4a895f 0xf2267cb0f0f49 0x7741e0403d83ba)) (q (w 0x137e54a87a48783 0x48a274c9d70f49 0x77454e412383ba 0xff60ee83fc89db) (w 0x140a018c0310f49 0x1e643d241dd83ba 0x9bc465876e89df 0x7c00e81a284df))) (q (q (w 0x10ac21e80aa803f 0x13de33c81668347 0x12862ec84a10bad 0x2c32281c8571499) (w 0x20c49b45098a36 0xd6e1ad897c8a33 0xd961e8838706c9 0x1c2404b8a6106b1)) (q (w 0xb4423783870a3e 0xc1c35f42d187a2 0x291c382435987ea 0xe1c1e9893e8a63) (w 0x9cc4fa87d68a67 0x6cc34e4273870e 0x137c3368a7104e6 0x4e0fe83d70026)))) (q (q (q (w 0x7f61eb8387113d 0x1a5c1c383d71481 0x4c1eb8387134a 0xd0c17d83ca8027) (w 0xf5c399853901ca 0x4e0fe8013070e 0x25c43983430029 0xe9c00981fd07ae)) (q (w 0x2aa009c38707ae 0x10bc21183870e66 0x29bc56f40138026 0x5600982cb0a3e) (w 0x18d20fec0b10741 0xf4456f8a550686 0x11bc0f44273870e 0xa6014807a83d3))) (q (q (w 0x1ee3c082010f69 0xb92097c12f097d 0x1b545a342cb8dd2 0x108e183844485f7) (w 0x2921afc35f11fd 0x10be22288a10a02 0x20ec26fc22d0e85 0x15062af8ad90a73)) (q (w 0x1cc2a0815b1279 0xe242148a4d0046 0xdc41ba835d085e 0x9dc17082db060e) (w 0x29c416b842e860f 0x1482214ca8f04ee 0x8c03945218bf6 0x12741fe8111149a))))) (q (q (q (q (w 0xdc413b89f70a42 0x2932088c5fb0d76 0x9dc037802307fa 0x5660ac813687fb) (w 0x12fc2af892b0a71 0x9dc011802d05ca 0x2c0c3e145219562 0x3c290825d14ae)) (q (w 0xa2409b45219562 0x14e45c489e30a92 0x108c5c482e5004a 0x10a429083f5088a) (w 0xc1c13b8013054e 0x2bdc0ac85668513 0x26cc0168337171e 0xa4c2808917007a))) (q (q (w 0xc1c13b853905ae 0x1f5a016c289101a 0x20ec5568111044a 0xb45c68b41056e) (w 0xb6144830704ee 0x158a088c5f515b1 0x44455685010bd6 0x2e3c15b82d3066e)) (q (w 0xc1c144802d0012 0x1aec222402d84ee 0x7742c08069125a 0x13b40918a4d0526) (w 0xb613b802d000a 0x16041c58aab0195 0x9dc01683a5075a 0x1a45398010805b)))) (q (q (q (w 0xe24265825f125a 0xe942d682cd0b02 0x4460168277001e 0x132c12f835d15d5) (w 0x9dc007838b0016 0x441ae82a48247 0xdd40ad80728023 0x48417082db11c2)) (q (w 0x48c52680c104ba 0x10f42158011001e 0x1ce13b802d0222 0x10ac03983fd0595) (w 0xb613b802d0222 0x2c00884cf05e5 0x236c526811d0b02 0xb4274800f018e))) (q (q (w 0xdc4217407384ee 0xbcc12f82db074a 0x13a4007825d05de 0x1ce0398277005a) (w 0x4600883670d95 0x44626785810955 0x44413b801100e5 0x79c25f4011805a)) (q (w 0x13ba039c58b0abe 0x14c3c7812f0ac2 0xbe43658073009a 0x2934274800f0222) (w 0x9dc01680110712 0x18ec4e9878280a7 0x15c034833f01e6 0x2a41c9805305c2)))))) (q (q (q (q (q (w 0xe241d28407149a 0x44400882f90d96 0x9dc01684e9001e 0xaa457182e08023) (w 0xe2c1c4800a805b 0xbcc0348a0c8017 0x71c2f482c480a7 0xfec33188ae80d3)) (q (w 0x1ce123859d07ea 0x163c44083b510b5 0x1f0c5b6878e8223 0x48600883e1023b) (w 0x1b34145863b0ae1 0x17ca091c4850056 0x1d0c2bd86f90446 0x9dc280843f096e))) (q (q (w 0x4be090801107c2 0x26b42e983f516f1 0x216a0acc2410bd2 0x56441e858f08a2) (w 0x13c428282250fae 0x2e2447084bf0af6 0xf7440b8277001e 0x20ec20383d3101a)) (q (w 0x48400883e1025e 0x36410b8b6a82b3 0x7e432d813710b2 0x8ac0e386c10332) (w 0x121447e8881043e 0x20ac3f4854b0222 0x26cc228858f024a 0x442092c6bf062e)))) (q (q (q (w 0x10f44d9812502fa 0x114411687430856 0x90a088c407107a 0x15ac546857b06b2) (w 0x9dc282817d096e 0x20ec0ac81110bd2 0xf4c4068121025e 0x441f083dd102e)) (q (w 0x1ce03987c2824b 0x1a622280690f1d 0x1afc54681c70f1d 0x4940398069087a) (w 0x205c00781110bd2 0x4841e9880d07ba 0x441f0812f1076 0x89440c406982b2))) (q (q (w 0xae4097883b00d2 0x48400883e1072a 0x1ce5af880c80d3 0xe5440c82250241) (w 0x12da088c2b90022 0x44441d85010612 0x1a400883e104ee 0x441f08ba280d3)) (q (w 0x441f0878f00d2 0x1a60608a788023 0x2262033c06706bd 0x48a088c85910de) (w 0x2ac4406845301ae 0x205c20382770182 0x267c54941218866 0x101c558880d01ae))))) (q (q (q (q (w 0x280a091c433102e 0x4840918125818a 0xd5453b412180ae 0x48457d8124825f) (w 0x60401488e0826f 0x48409b8aed01fe 0x1d64176851904ee 0x9dc09183ac8053)) (q (w 0xa416c8069024a 0x492014c0570eb2 0xc4c07f40698182 0x2ae4576800b096e) (w 0x49401481a304ee 0x2e01481a315f6 0xa63eb843f1729 0xa457d812515d9))) (q (q (w 0x10fc478402984ee 0x945018afb087a 0x4413b802911c2 0x3fe24f878e8053) (w 0x48601480c703a6 0x10fc478858301fd 0x31c0088277087a 0x133c50140ff8052)) (q (w 0x9dc09080ff15da 0x6f2014c029018e 0x2ac440680d708a6 0x20d41aa875900ae) (w 0x205c08587310022 0x1a4014800b021e 0x1d6409789368017 0x20d400587430166)))) (q (q (q (w 0x812014c11d0022 0x24f4188897914aa 0x56c1e98387145a 0x8c3c78a03012e) (w 0xa6014880d1562 0x140a011c0231405 0x9dc0118a5f13fa 0xa440b801107ba)) (q (w 0x2a6c116883a8047 0x13a400587430716 0x205c1ee82770046 0x1474553400b8052) (w 0xd6c172402388a2 0x9dc40b83dd0726 0x20bc26440298016 0x23c425288250eb2))) (q (q (w 0x1b3431d882b04ee 0x20345cd86c110b2 0x15e00880290a66 0x16a42b784b50eb1) (w 0x1b0c388805709f2 0x10f4299880d1736 0x20d411687430346 0x47441d80290022)) (q (w 0xa841704057880e 0x8c40683d300d3 0x9dc47884a5104a 0x20ec014800b106a) (w 0x68c02b883d080e 0x47426f843d0022 0x15bc48640239076 0xa2c41d8b5f10b6))))))) (q (q (q (q (q (q (w 0x314141878e80af 0x10643a18afb0d2e 0xf9c27882ab00ae 0x9dc25288f1096e) (w 0x203441d80110016 0x15e0148023145a 0x18e436489570411 0x314019878e812f)) (q (w 0x2bec00880350fd6 0x6c56640338046 0x35c429884f073e 0x257425a401b88a6) (w 0x25a063c41709f2 0xaa04bc6b501b2 0x20ec14c803315b6 0x114c06b8057104a))) (q (q (w 0x28b440680290eb2 0xcfc16f40338046 0x250414580b714ee 0x31c4b180330036) (w 0x20ac3f480970e32 0x28ec229811d0016 0x20ec3ac80d716fe 0x28b44068011106a)) (q (w 0x15c41280290046 0x1d64229811d01a6 0x8c516880d0052 0x8e05b884e8037) (w 0xa2c16f833f1089 0xa405b800b0046 0xa45af8b87023a 0xa841e08a1a8047)))) (q (q (q (w 0x28b41e98917087e 0x64011880d1562 0x6c08e800b04ee 0xf4c03489168033) (w 0x6c0058277145a 0xa2c5af802a8047 0xcc00582de8067 0xa4011880d080e)) (q (w 0xcc19f83f88067 0x101c21f87430166 0xce00d811d0052 0x2bbc3938ae70c59) (w 0xecc50486c10d6a 0x2dfc228851d0222 0x3c2fc805280af 0x3ac055878f04ee))) (q (q (w 0x24ec2448731067e 0x6c00888350052 0x95457683eb0d82 0x2a4c50c8b7f0152) (w 0x1d6406b84531692 0xe5407d843f15f6 0x169441587e904ee 0x209400888350052)) (q (w 0x8c406801b007a 0x118c08e86c10c62 0x3b2029c11d0fae 0x1144034c40d1636) (w 0x2cc3e18961107a 0x6c08e882b0fd2 0xa4011880d0032 0x1b043188011106a))))) (q (q (q (q (w 0x2e1c02b409780a6 0x12241a282550706 0x289441e8451090a 0x1b0402980970e86) (w 0x169441587e9072a 0x209400888350052 0x203400d811d007a 0x147408840538046)) (q (w 0x2a453b409788a2 0x220c1bd834d1572 0x114c42a86ed0766 0x20ac019804b0eb2) (w 0x4441a80290032 0x203400d803d104a 0x47402988590046 0xce011880d170e))) (q (q (w 0x14e0118b871019 0x2a43a1843f1571 0xecc076822306f6 0x1224366863b00a6) (w 0x4441a882b0ed2 0x1fa400c86ed0c2a 0x6c01e882501b2 0x8c4068033088e)) (q (w 0x14e08e87d70052 0x2164029882f0eb1 0x1e52029c023101a 0x1d0c20686cd0c76) (w 0x18540298477144a 0x1fa442c80d90dda 0x20d401480191056 0x47401e88250022)))) (q (q (q (w 0x111c011880d0036 0x2cc03440538066 0xfac05540698e86 0xe5407d80eb0c5a) (w 0xb7c19a80690b4a 0x64005882b0fd2 0x1214318801b023a 0xcfc49d873115de)) (q (w 0x14c3608489068a 0xcc2238023101a 0x2e0148011106a 0x1d1a00cc4490f1d) (w 0x24bc3bb801b8446 0x392011c7750f1e 0xf5457840298e8e 0x2d7425740338f1e))) (q (q (w 0x1e3c49787770772 0x1a644a8b5280a7 0xcc203878d069e 0x1e1c22c80531386) (w 0x1e3c49787770012 0x284a019c77d0e92 0xee425782610782 0xe1c0048a590a3e)) (q (w 0x1e4a063c78f07aa 0x1e0c01980d393ce 0x1e3a019c78f018e 0x29343c240c793ce) (w 0x1e4c22c80531126 0x1e343c1806d018e 0x1e1c01986a50026 0xe1c49787770012)))))) (q (q (q (q (q (w 0xce3a4878f07aa 0x28b413b80671575 0x224c4f08785048a 0x1e0c3c9806d0a3a) (w 0x1a9400980c70f1a 0x24bc3bb80090f0e 0xcc53084470e92 0x4e1c3878f07aa)) (q (w 0x1df4029c34f1509 0x1e3428e80130476 0x298422380090f0e 0x1ddc1c383d50066) (w 0x4e3a4878f125e 0x1e0c1bc81c50265 0x1e3c1ea83870026 0x28d43ba40138066))) (q (q (w 0x4c3c288930516 0x1ddc00487870f1a 0x29842238749125e 0xe1c3c783d50066) (w 0x34c3c783d515e2 0x4e3c784490f1e 0xb1a019c43303b1 0x172c1b182910336)) (q (w 0x29f41ad8b450efa 0x17b41bc8495067e 0x1e3c1ef80090f0e 0x1d24009878101ae) (w 0x1cac0cd835280cf 0x1cd4111894a80db 0x172c148806d021a 0x1ddc00487870efa)))) (q (q (q (w 0x1e0406b878f125e 0x762036c78d0026 0x1252063c92f06e6 0x179420280d386b6) (w 0x31c12288a50f26 0x1e34033879100da 0x1e0449787770012 0x1d243c783df0026)) (q (w 0x44c09582b280cf 0x17d456a849506ee 0x1e04497877700ce 0x1e3c1ef847f0026) (w 0xdb421a40678e92 0x284122836903b2 0x1e44009878107be 0x1e343c7892f0eee))) (q (q (w 0x17942fa843b0f26 0x19c24b84990bda 0x1d243c783df125e 0x1e3c497803280cf) (w 0xc32019c0670862 0x1de43c4874901ae 0x24bc3bb80090f0e 0x1cd421f8b690f26)) (q (w 0x1e043c784490046 0x19e01987830026 0x22b4021c6a50085 0x4c3c080670f1a) (w 0x11240118735087e 0x86c4c040678f1e 0x278411d81b115f2 0xc43a4851d0546))))) (q (q (q (q (w 0x24bc3bb87890f0a 0xf8403880350c36 0x17ac3c6899d0efa 0x1e04004878700ce) (w 0x10fc5b487930026 0x1e0c22480230e6a 0x27d2018c78f0066 0xc413b87470996)) (q (w 0x26743be83e105aa 0x1dd403385eb0f1a 0x1cd421f8b690f26 0xcc3c184490046) (w 0x1e043c780090f0e 0x176c23c40238026 0xc42c5878e8063 0x1e3c1f080230026))) (q (q (w 0xc63c7871d08fe 0x1d2406b87530e39 0x243c38023088e 0x1e04018877d0f1e) (w 0xce42b140318026 0x14044568abb065e 0xc43c685eb0046 0xc43c680430f1e)) (q (w 0x643c780130f02 0x8e498878e8027 0x91447240318eee 0xc2019c10d0e92) (w 0x2d4c3a440318702 0x652033c86f0087 0x7ec4c08783069e 0x130c09f804507b2)))) (q (q (q (w 0x1e242b68595165a 0x13a022c7810a3a 0x15f422e814f0b12 0x2d6427885b70b72) (w 0x845d4404f8312 0x256c32380bb0a22 0x4fc010c5730aea 0x7f43c084a90f12)) (q (w 0x1b63a380130efe 0xf640fd864f0f05 0x1b2063c7810f1e 0x11402780c70436) (w 0x1e3c28e84c10e8e 0x222c39486210f02 0x1bec39186df0e42 0xe043bb80430e4a))) (q (q (w 0x4c3bf81fd0f22 0xec49440458062 0x256c01080bb0c9a 0x6c408282110e8e) (w 0x33c3a4823b11ca 0x1dfc3c7851d0f12 0x190c31d86790026 0x1c8444587290c42)) (q (w 0x150c261403b8086 0x843a3404f9252 0x222c39486210f1e 0x1c8c36f804f0e42) (w 0x1e2428e84a90086 0x1d1a010c0130efe 0x82027c78f0436 0x114118804f1702))))))))) (q (q (q (q (q (q (q (q (w 0x10c39486790076 0x8625483810eee 0x840da817b0aa5 0x10c39286fb0a3a) (w 0x863ba83810eee 0x1e0c28e8a990a9d 0x13042e583db050a 0xe043bb878f0a96)) (q (w 0xc40fe87810f22 0x8601080130efe 0x1e343c78aa30891 0x1122010c0210077) (w 0x1163c9878f16d2 0x2ec24640218042 0x1b611c8b3e809f 0x31e1c680f9118d))) (q (q (w 0x1d22010c0210785 0x12cc3c140e588ce 0x23640ea82b481d7 0x125207fc3d901f3) (w 0xbf42f683790f5e 0x117c27d862f0f22 0x154439581770e92 0x1de43c48a810aae)) (q (w 0x1ddc3c183d9088e 0x17b42da410b925e 0x2c442e087910b1a 0x2a6437a886f0a3a) (w 0x762087c92f0eee 0x125408681118bda 0x1cac19f8113892e 0x3940878a810216)))) (q (q (q (w 0x1e3c49783d90eee 0x8422384b30f06 0xefc3c3851d09ba 0x42e497811281cb) (w 0xdb41b180ff1689 0x1ddc540872b0216 0x1bec3c7892f07b2 0x137415c89950e4a)) (q (w 0x1d22085c7870a3a 0x111c075810b047a 0x2d64469836081d7 0x24bc3bb810f0362) (w 0xefc3c384a90ef2 0x13741a5878f02c2 0x117c25987830f0e 0x3943a4823f08ce))) (q (q (w 0x42e01083bf01d6 0x43c089c1b10aad 0x42c3c7892f0eee 0x3ac07284b30f06) (w 0x1e1c01084dd0a3a 0xf2201dc03b077e 0x187c3ba40e5861e 0xa2075c5810792)) (q (w 0x3940758007128a 0x111c2c083c914c2 0xebc0fd858b0042 0x392003c78f0076) (w 0x162c01084471266 0x1e3c01d83af03f6 0x6fc22c87828053 0xb457182750e92))))) (q (q (q (q (w 0x94480402d888e 0x1d8a072c27b064a 0x39425d899b004a 0xb412f827b096e) (w 0x1c014838f071a 0xec3be878f03f6 0xebc01084470ec2 0x1e6c00c4007808a)) (q (w 0x126a003c013000e 0xdcc3c6872b036e 0x1ddc00483e31042 0x7a45a24021925e) (w 0x242f285850666 0x1f7c540402587b2 0x33c39583570053 0x24245a283cd126a))) (q (q (w 0x172c3be892f0eee 0x1e1c01287930a3a 0xccc24e878d0012 0xbd407f402587b2) (w 0x444012402d8012 0x762012c92f005a 0x4c49780250f36 0x7f4116894a804b)) (q (w 0x94535802d8f02 0x1cd4009877f016a 0x4c016877e804b 0x3f40ec402d8e6a) (w 0x1c1fa802d08da 0x124c2c5402d925e 0x1c01680250922 0x3841e740258f1e)))) (q (q (q (w 0x249c3a4402d871e 0x1164a5878e8077 0x9421c80230f21 0x247a011c7db000e) (w 0x13c428d855112ca 0x244e28add0b96 0x1e3423a834f0f1e 0x10b42208a8b168a)) (q (w 0x1e0c3be8007080e 0x7f43c087910046 0x96009877f0062 0x152c2c2847d0885) (w 0x2d62ed80130012 0x176c05a86f90f19 0x1e442cb8023000e 0x1dfc01881fd0f02))) (q (q (w 0x963c780250026 0x1e1c3bb8a170e91 0x21bc3c78009125e 0x12cc24140b58d82) (w 0x1e0c203834f016a 0x943c9877d0046 0x260c3c74023800e 0x1e4400980230f1a)) (q (w 0x12cc0ff40238062 0x1e3428e8007080e 0x1124009879b152e 0x1e3c00487870046) (w 0x7ec2c540079532 0x1e3c22485db0162 0x4c3bf80070f26 0x1e3ed80230572)))))) (q (q (q (q (q (w 0x24bc3bb803b0565 0x7f41be84150f1e 0x1e0c01180130efe 0xf5c1424025800e) (w 0xc44a287908063 0x943c080450f1e 0x1e01180070f06 0x8e3c78a970891)) (q (w 0xae41d781fb1109 0x8ba012c78f0892 0x1c9433583b115a2 0x1b8405d87690dea) (w 0x19fc30b848b0db6 0x128c1cb851d109a 0xc6424888b09b2 0x11543b583b10c5d))) (q (q (w 0x1bec3a08ad10896 0x19e436d886f0086 0x1e2436686c10d8e 0x1e1426c84a30ef2) (w 0x18ba01dc51d000e 0x10e22a84810226 0x10c0368b1d0911 0x1bd439283b115a2)) (q (w 0x19fc01886db0dc2 0x212401d884d12da 0x4c3bf87790f12 0x1c3c284d90946) (w 0x1b7433f40318a3a 0x136428e80310d86 0x11243c385a50946 0x1de43c4878f0012)))) (q (q (q (w 0xebc07d80070f0a 0x1e4c011878d0572 0x1f6c009877f004a 0x111c13883c28063) (w 0x1e341d780070f0a 0x1e1426c83c28077 0x372021c78d000e 0x1de40048787021e)) (q (w 0xec1b982450f1e 0x89c207821d0836 0xae4009877f055e 0x1ddc018878307ae) (w 0x1e1427980430702 0x1e4c011878d000e 0x111c010403b804a 0x1e3c0048787163e))) (q (q (w 0x1c3c33c886f0066 0x8c3c6803b0e36 0xe043bb80310f06 0x8601287930f22) (w 0x8420381730785 0x1c3c287890f22 0x8c3c682b9075e 0xe043bb80250f26)) (q (w 0x19bc22380668043 0xc141ad8033092a 0x242f683790f0e 0xf5c01287930f1a) (w 0x10e401183810eee 0x1e3c01887830042 0x8e1a7826c8043 0x552012c0bf04dd))))) (q (q (q (q (w 0x24bc3bb83d9050a 0x682018c0450f1e 0x1de43c487930176 0x1c3c280130efe) (w 0x12f2019c92f0eee 0x1d2419486330d86 0x1e0c22480330bb6 0x243c380450062)) (q (w 0x1dfc3bc87890f1e 0x4c01081510efa 0x19f2018c0070f0a 0x112429b8999116e) (w 0x1e3c018878d0bc6 0xee12d82948067 0x1b5c35480bb0cb1 0x243c384a30962))) (q (q (w 0x4c3bf80070f0a 0x136c00981511296 0x843be80070f0a 0x10e3c780090f0e) (w 0xb24426825b09f9 0x1de419486c30dba 0x136c25180130efe 0x17ac2d280070f0a)) (q (w 0x1e4c00487870f1a 0x2ec01d839a80cf 0x1b5c36d86a90d92 0x49c03387970d9e) (w 0x1e2402180450252 0x4c3bf81510ef2 0x136c25180310032 0x843be80070f0a)))) (q (q (q (w 0xcc3c780090f0e 0x1a1c19480448067 0x242f587870066 0x1df43bf80190f1e) (w 0x1e14009802102a2 0x66018878d000e 0x1df43bf832904f9 0x1c3c2801302a2)) (q (w 0x17d409a872b1296 0x643c180310f1a 0x1e1e1878f0042 0x24bc3bb893103f9) (w 0x1e04009877f0f1e 0x6c39a4007800e 0x1dd44978777000e 0x177c4b980d2800f))) (q (q (w 0x1e3a009c3d708de 0x11a435f4007800e 0x6e564894c8033 0x9a426d82fb0d4d) (w 0x2db40034021946e 0x21bc596885e8063 0x1a019c51d0db6 0x6c42a1403b825a)) (q (w 0x1161eb83728087 0x1eca033c145000d 0x804003406d8f52 0x2d61d480068163) (w 0xcaa05fc3a31119 0x1ba416e40d389e2 0x396005881c81bb 0xe1c53880991335))))))) (q (q (q (q (q (q (w 0x14c41a40998552 0x137441240eb907a 0x3fe1ee839081fb 0x2aa085c3dd0501) (w 0x2552087c47308ea 0x2f2088c441085a 0x57c00340bd887e 0x2cc00b83aa8227)) (q (w 0x9a40d740178152 0x48621b81f0823b 0xa7a091c38f0519 0x27437e412589ca) (w 0x4ae0078ae4813b 0x7a096c0090941 0x704003401f8172 0x4be0e180068173))) (q (q (w 0x1a099c1c9000d 0x6ec003413582ba 0x1ae0358006826f 0x1a032c065000d) (w 0x1bc00341318262 0x15e0fe8056800f 0x1be1eb835b05b5 0x134a09fc0d10231)) (q (w 0x740f1414580ce 0x50200ec0b701de 0x272429640ef8aee 0x115455940af815e) (w 0x15a20a0c48b0912 0x620a7c7270dc6 0x2694298401988da 0xe1c21f83d31162)))) (q (q (q (w 0x354068863c82a3 0x2014012884d0cbe 0x1b2447287c302a2 0x18ec32186211116) (w 0x1ca439087270cf2 0x20ec11d87e91056 0x1d0c110821b044a 0x63418f41558446)) (q (w 0x42422686070912 0x56e2ee88b682b3 0x12240ac83451699 0x1b3422686310c82) (w 0xeaa0acc0ed0c76 0x20141c3827f018a 0xa720aec2ed1352 0x11c045415f96ca))) (q (q (w 0x2d9c3eb4047811e 0x23e401d89aa82e7 0x294c52341778a1a 0x5f65088a1e82f7) (w 0x5b6252813102d9 0x83c43280c50d2d 0x5f61c3817c8303 0x126024804d143d)) (q (w 0x2dc2026c42d10f9 0x11b4385418d8272 0x666562819c832b 0x66e282812f0ad5) (w 0xec03b80b9030d 0x143c01d84b880ef 0x61e2968b008077 0x138c3f941a1898a))))) (q (q (q (q (w 0x6ee56182ea8347 0x2aa0bac1751665 0x11c046807900fe 0xdb41b180aa808f) (w 0x15cc50a4047808e 0x13428380aa80ff 0x68e0d184bc811b 0x14dc02688b70155)) (q (w 0x94296404d8bba 0xd144f44025898e 0x18944c9895a837b 0x7c46280d50a5e) (w 0x11cc2168198837f 0x177429b815b0156 0x86c53381be82b7 0x143c03b41998442))) (q (q (w 0x99c28d814a80ef 0x15420a5c76b1376 0x165c278850f0a12 0x96c5988654837f) (w 0x706119865b089a 0x1a5a0e1c0611309 0xf1a035c06500d6 0xe1c538810f0132)) (q (w 0x26ea04cc3d3001e 0x314316861f138e 0x173c1c3839501f6 0x13c4513853a821f) (w 0xf3c528806b0c3e 0x165c1c38337005a 0x67c04441c58a36 0x2ac2a2806b00f2)))) (q (q (q (w 0x22619e81c50246 0x292091c0d10341 0x2622052c0ab0a1a 0x256434b82630182) (w 0x187c1e7828b0562 0x75c34b419f870e 0x187c1e781f50562 0xc5c05541a180ce)) (q (w 0x71e06289d8838b 0x26220e4c00f05a1 0x24c07a41d38c6a 0x18ba049c109020e) (w 0x56207ac5170d36 0x256c22b89cb027e 0x104420481b10376 0x1b2425e413f869e))) (q (q (w 0x19cc33b82bd02b3 0x944110813e83ab 0x86c05887e903aa 0x2c43ac413f8176) (w 0x8dc11081c083b3 0x197c332863b0d9a 0x88426241c18176 0x272c058805f0fd2)) (q (w 0x76409f81c10202 0x20d2080c34f0176 0x406080813f8162 0x101c08081ab0f85) (w 0x40620983a10b9e 0x6ae22a852300a5 0x7da0e0c2590fc9 0x1b240a741dd88aa)))))) (q (q (q (q (q (w 0x197422a828f0282 0x5061a781b50376 0x5042de84f70ee5 0x8e411a834f0a3a) (w 0x6ec4738a648283 0x12240ee821b0d8a 0x76422c823b028e 0x173c2088409069e)) (q (w 0xaec0c541dd8202 0x18bc31d86df01e6 0x17141a087290e46 0x88428b8a85117e) (w 0x1b240d1418b8436 0x1c94393863b0df6 0x86c28b8ad70e52 0x2441187570442))) (q (q (w 0x10240ee87e7106a 0x68e15c81010822 0x188444581990cbd 0x1b3436186790c76) (w 0x77605d84891396 0x222c15e801f01e5 0x19c4339852f116a 0x258c0dd8b010c0e)) (q (w 0x79e05d821b0caa 0x79c22b834503b9 0x2c43f485cf03b2 0x7c658c876883d3) (w 0x115c0fbcb191565 0x76411b81f103ba 0x173c208840903d2 0x68e0d180b10fd2)))) (q (q (q (w 0x2a1445f83450375 0x6ec500867483b3 0x7a622a848102ce 0x27e10d809f03b1) (w 0x22e209fc1a3027d 0x173c3dd81bb0a3a 0x86c3e180090f5a 0x243dd41a38356)) (q (w 0x1eb40d181410f86 0x4042e784090822 0x40609f87c1027e 0x1ec43e383db1109) (w 0x115c0ee41418f86 0x5020d1c3450eb2 0x27a080c101027e 0x1044204821b03d2))) (q (q (w 0x13c44378b3683b3 0xd14244832b0d82 0x8e40fb851d08aa 0x173c3dd851d03b2) (w 0x1f0c00487ad080e 0x4fc3e0813f0202 0x14dc046886c8203 0x2704263408d8bd6)) (q (w 0x18ba09fc5cf0316 0x71611088b7038a 0x2ec3e3860d027d 0x4fe3d687bb0f62) (w 0x62410d87cd0389 0x4fa0e2c00f132e 0x265c0588189011a 0x3c00485eb152e))))) (q (q (q (q (w 0x4fe22a8214811b 0x1044080808d0f85 0x29720ecc4070812 0x122403086cd0372) (w 0x27041a086611396 0x884263862f0c1e 0x20ac2a58b630436 0x5620f4c0bb0fd2)) (q (w 0x171439487270c76 0x1d640ea825109fe 0x2ec2a5896f0316 0x56c41e81e90472) (w 0x1fa432a86f103b2 0x1044080808d1056 0x4fc00784070812 0x56c41e81e90472))) (q (q (w 0x40404687f703b2 0x3c20384090822 0x63c3218092827f 0x14a407a88bf0e52) (w 0x149c542409382c2 0x16da07ac4550682 0x1dc4d541598afe 0x1de007881d0a02)) (q (w 0x62e0ad8b631079 0x101c2048411011a 0x63e00781d90202 0xc741a381b913c1) (w 0x183c330875903ba 0x152c0fb84550442 0x56c41e87e91056 0x23409f821b0572)))) (q (q (q (w 0x40420384090822 0x29fa0dcc00f03b2 0x20944f080670a36 0x11640ee809302c6) (w 0x3ec559863f0eb2 0x20ac2a584110812 0xae40ad883d0fd2 0x1d62049c00f0436)) (q (w 0xd1c398807702aa 0x11542958a850b8a 0x6e40c480938126 0x56c41e813f031e) (w 0x1024203808d03b2 0x23600781010822 0x20f4208840903d1 0x40600787c302b6))) (q (q (w 0x16dc4d5857b0075 0x4fe007881d0a02 0x2a1439482c11271 0x754472819115ae) (w 0x20ac05d875908b2 0x56c41e82390fd2 0x3c04681010f86 0xd1c11086088203)) (q (w 0x11542938a85117e 0x1f0a0aac21b03ee 0x1b9a0b1c00f0316 0x58c0aa84e11632) (w 0x2342a587e91056 0x4043e1815b107a 0x8e40494155801e 0x56c41e81550312)))))))) (q (q (q (q (q (q (w 0x101c08087f70f86 0x24140554093801e 0xec06d817702de 0x36e00784a51286) (w 0x2bfc203883d0f86 0x20d404687f701fa 0x25bc07541018126 0x134428d8b630b76)) (q (w 0x16ec3008b750272 0x11fc12684070202 0x1fdc07e8aff094a 0x3c0498835011a) (w 0x250c06380aa81d7 0x5dc0b786010ab6 0x3c252803b16ea 0x20ac0d181f68077))) (q (q (w 0xae404988350fd2 0x34435140c781d6 0x3bc5d486450eb2 0x2d42077c0bb0fd2) (w 0xa9c0338145089e 0xe407784d9104a 0x222c15e80f3003e 0x19c433980cf116a)) (q (w 0x2ec15c82510c0e 0x3bc11b875881df 0x23406381b10f86 0x31e0758093106a) (w 0x149437d88c30aa9 0x59c0fb81bb0cea 0x27c10d84550902 0x2d8c2088409080e)))) (q (q (q (w 0x934063883d0c02 0x20d43f4882b08fe 0x173c0e240938126 0x27e05887ad0bd6) (w 0x31e3d884dd0f75 0x27c05880090f82 0x1024208808d0126 0x13ac54140eb880e)) (q (w 0x6ec375867502c2 0x12044e0816703ee 0x102410d854f08aa 0x136428e860d0822) (w 0x1f043e385cf0f76 0x2c41ed87ad110a 0x27c00485a501d6 0x1024208808d0126))) (q (q (w 0x2c9c103408d880e 0x1af434282211632 0x18b421084550682 0x1822049c7e91056) (w 0x9444f982210436 0x1ca439386790d92 0x25da04fc44b0ece 0x1fdc39883e506a2)) (q (w 0x1b7c3a0807681d7 0x1ca439181890cf2 0x152c4158767013e 0x14d4125845c80ef) (w 0x210c2b388f50b36 0x1afc283836f02ba 0x1dc41280670146 0x3ac09987590476))))) (q (q (q (q (w 0x266441e83eb0896 0x1de40287f7049a 0x86c04185290c11 0x51c0758a850442) (w 0x1d6411d882b08b2 0x20144cc883d0a96 0x86c0c881f881df 0x8ec0a38a850442)) (q (w 0x3bc080c75908b2 0x1dc04982e70692 0x3ec2d287f70f86 0x2344cc883d0a96) (w 0x5443e14077880e 0x22742c6884281df 0x136c40e85010eb2 0xd240808999107a))) (q (q (w 0x1fdc41e854b05ce 0x20144cc80ef00ee 0x27a080c407011a 0x136c09f818916c6) (w 0x1fdc41e854b1056 0x117204fc99901de 0x9344218baf117a 0x141c0ae88f5001e)) (q (w 0x209403380a30d7e 0x24c1f587c3013e 0x3bc3fb80770202 0x16942038999107a) (w 0x1de046880501f6 0x19e458082371631 0x1a143ac81bd0d9a 0x169431684210d7a)))) (q (q (q (w 0x20d43f4882b01f6 0x269a049c08d00ee 0xa2c4c489d91292 0xb9c20389bb021e) (w 0x6fc421409f801e 0x169404f868d0dfe 0x1fdc2cb88350fd2 0x3c17e855b0132)) (q (w 0x269c0f985d8813f 0x212c569828b0a36 0x207425384a3095a 0x28e4128597070e) (w 0x239c37d86c90295 0x19cc33a86771092 0x1bfc3b541018ce2 0x6c414d81250d1a))) (q (q (w 0x94411086830436 0x43e173834f1602 0x14040853b0229 0x4ec28a802702fe) (w 0x14fc0628a511312 0x17640d0853d0406 0x19c080810f0462 0x27c40e80a30982)) (q (w 0x11fc1268407075e 0x156c2cb83871056 0xbf418083030f86 0x20d43fb834f0126) (w 0x201403b883d0132 0x36c07e4027811a 0x101c3e1802715fe 0x201441e80990fee)))))) (q (q (w 0x9e03b8835011a 0x2b4c0f5806b0225 0x144c253813d0c46 0x94442181ad0a1a) (w 0x13c452840818b2e 0x93c4a9409392fe 0x24c131801703c6 0x20742538ad30396)) (w 0x20d43fb834f0b2e 0x17904a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6896247072203837819573774380482564),(3,13490004101),(4,2040039),(5,136354811519177),(7,163),(8,132506520821961),(9,9408979012007419896009),(10,1139543211977138389),(11,10160570466819055850918962299404715328789746160862676277833021858135924789),(12,1117016417613045964),(13,38387896287281850947977286),(14,11364455386441161293829),(15,12545173125540526235653),(16,31133566511757490439618580),(17,2515298597341651348065471051612188),(18,462835196440499537138417904224679367950342),(19,42041865936641341974997836473408430133),(20,84931208287541496396652561),(21,3579091739247999762454),(22,999917328065290387),(23,9482747982697290276917),(24,1499188),(25,124826276857169123924754470),(29,344406966260209359810814173366832363585693),(30,139103723774005),(31,10551960982613777399815),(32,1324212226974138407),(33,279806488032446154131993100327),(34,68010268698601747129802897),(35,557138910629564697202163515527),(36,972895731307323527),(37,1540284404982276118),(38,1148557009375387805),(39,1261054629807300625),(40,1139534965237276850),(41,38387564232374426289119294),(43,172884047721946165269810483394343495499798),(50,9731907719),(51,15503646887),(52,2576145825246059586599376894042143),(53,9799082121),(54,954863187030450269),(55,8302016736099055485124),(56,8117540287063193264262),(57,136353803935839),(59,5132063720829071604726581476991029),(61,16711860310),(63,13208377720164351336521),(64,239475723764021961325485544637971106862788245052702773),(66,7637744768020833730696),(67,62871743399174749788635270),(68,151399226112156243218235731350096662619061041803982657205817974888),(70,626462645433921244858746937397),(74,1531274456545288211),(75,124826276857168573766492182),(76,1148557007630541001),(77,1121517267924459716),(78,8338914728396796895379),(80,4685968438514355142687),(82,9335083949871146377422),(83,8080498149338322731155),(85,14631420108),(87,122416283436329225825599492),(88,2039991),(90,2039860),(92,11879686289),(94,1139532215585316948),(95,38387453493361539474432020),(97,139104865665236),(99,1035937877672730729),(100,1040455773166428295),(101,702643465285042229),(102,954845044417790005),(105,71633024271780577085734992),(108,1540287703718486023),(110,596752993362621062023832731781),(114,136353737678948),(115,1148557009375371421),(117,5030582340310521850520689634451550),(119,9335169512216416821405),(122,4685936918815461417022),(124,69521536649081426923864264),(126,1117019159009239113),(127,1013427027636887685),(133,1013427027636887699),(136,1139532215585521821),(137,96768164659336),(139,1315106069726666756),(140,1787969188669833225),(141,1153061709319676061),(142,8458398706495535807934371929333813),(143,16711942240),(144,8302034751047588880529),(145,435580207154340540889087120707049970778116),(146,38085258954455229361668140),(149,76473007681313984837451977),(150,631421964366411451708906930366),(151,16174686381),(152,15369281669),(153,16174686353),(154,1450121),(155,11879702673),(156,15503581351),(160,1139528915439566920),(161,1540300897656692758),(164,9334975827192111595660),(166,14362787863),(167,129359748680723983330164806),(168,76473708644076886601162909),(169,69823768090473734640025733),(171,972888033719263313),(172,139104060407987),(173,77078356138419626899161245),(174,76473708644072485601452116),(175,9150157079841933549641),(178,1806001728584532012),(179,53171695977222787670108087562583679029),(182,127008962683013),(184,138550679445557),(185,2031680),(186,1657386792259289133),(188,139654687866944),(189,7969952819826344042629),(190,69521204589672051367919750),(192,76473745542069733964357766),(194,138555175739445),(195,53171412006145085557790430008010915844),(198,132506655146159),(201,29059375124),(202,77380144799410672119767247),(204,3791562296360821910171569459154350048150741001),(205,1153054011127627949),(206,77380661380303427321823394),(207,29963359603561240067071309744119631573744234537033),(208,69823657405502943237955716),(210,76775645059170552631640265),(211,113262516625542),(212,8523427186985741443222),(213,4685981954811735121982),(215,8458398706495535807934371929292853),(217,7933059331129169125523),(224,8486403063658440163395),(225,277320634131324067962964557833),(227,8449599695888791609477),(228,1148557008301646037),(231,15385134050510213914643),(232,9335137992517186986129),(233,69219120722232883017269396),(237,837769598262722613),(242,15384967400829044949012),(243,153825243944835673332947835662479867158559),(246,69823436044574058253271172),(248,2292174757820739162940201278808110),(254,8322211925),(255,4685968444013859799102),(261,136352328237109),(262,9445872513898264313884),(263,9335174015816043831444),(265,436896997912944662),(268,1139547061073059940),(276,139103053717710),(292,13208364209916567396390),(298,2515281262251981731508037960089628),(299,1581238),(313,9335083949321189236886),(322,139104932864216),(323,1121520016769425461),(333,6653437518339196800118881595760708),(334,4685981958111276752969),(337,34156213151735781605679149),(353,257522056684620191652699734036),(358,990910679572783251),(359,1769950940997263366),(363,1139531116745236676),(376,68010194893611054184792209),(379,9408974517204422500559),(389,139103456305349),(394,626470203840285498540880658594),(396,1265581320789745743),(397,61147003104702867452716371966354128924),(400,130568674500338612504674366),(401,9335025395925070274581),(403,2515281263158786803703400460992540),(406,16711991398),(417,1013430327178879126),(429,123709689569481),(434,69219305198682468769243342),(437,51682885574663),(441,68010268698602296885616785),(463,3579091736498750930966),(475,841883855432555732500256227381),(477,139104932864213),(480,702644564997996597),(482,122608969900183),(500,105565331357749),(507,4686022487209253806111),(508,436899746758705172),(511,3579082729298824781846),(512,1265562078530797588),(513,1040455223679312073),(517,31435871776159289402007620),(530,140754468741339),(531,1117016417478754461),(550,1585320401255964703),(561,136349911359541),(565,1148554259522642124),(568,106691873013579375486484548),(579,15385021453372368724041),(595,15436906723),(611,1819512527936462894),(614,8781690634309627207881),(627,1842008535035191302),(630,85771907293237),(645,9445818445962918887597),(648,1387155418031472676),(650,1080994217999302828),(655,1139534415213011077),(662,1823994134176776196),(663,1787965338030366724),(667,1148557009375387855),(673,3911029531088892821543),(678,9335183028513058496708),(685,1148554259388358860),(690,9335137992516583399625),(700,1878068121400131634),(719,436899746758688776),(720,117108525670534),(729,122113314269304002955452469),(737,14093884496542821785631),(742,38386973855492675073204244),(743,107),(769,4685909894469454905366),(770,2629913),(771,292768063860949012),(773,2040001),(775,1769972931565568044),(777,3318039),(782,279807395833728110513388732462),(783,118209782145156),(784,3547445),(786,21763099804354644795244548),(787,3318025),(789,3318031),(790,2515281262251981731506388558430236),(791,262470492037476332793191841836),(795,2695449),(796,3514649),(797,3547417),(801,3547423),(808,9445746392766927315089),(809,2039872),(810,14942340130748496445506),(815,153937332576278),(828,3547457),(833,3318087),(834,3318109),(836,12138466567739165966416),(841,122106193763037307189338165),(843,9798992004),(844,14093884491596093415511),(854,16913473660),(856,279806487811053695101948977158),(863,136354073264332),(874,3481957),(877,3383655),(879,3449191),(886,188022797295635),(893,3481969),(897,111225344855152483302383633),(902,1139543212245655709),(911,414377899525832712),(925,12214525975),(927,116558701961237),(928,108210667240147478123126831),(930,84632482011280210482266132),(942,262470492295739760873408970758),(949,111225344864159682825822285),(957,8377269068686498840691419730460694),(977,279804977391748032151549034516),(979,18791604244),(991,8302003220902126739618),(999,136904230830144),(1004,13208364209916567396422),(1008,572010485097603134),(1024,1121518367436087494),(1031,126034501659974902866935813),(1046,12839492374438441771036),(1057,76473782579684614330654773),(1059,16711680064),(1060,3416421),(1061,279807698323500494243930701892),(1063,423386198426435604),(1064,423386198426435592),(1065,436896997308620808),(1066,1540284404713701407),(1068,3383639),(1070,14094443002825301549118),(1071,14093884496544566927422),(1074,1139529467276009619),(1077,1130524467246309524),(1079,3383679),(1089,262474421489161483201370275844),(1090,140204713124056),(1093,3416405),(1095,3579082728199984545812),(1097,314470925933374897526839713823),(1101,14093884491596093440062),(1105,140204712927452),(1109,990910679573217349),(1110,1153060609002873052),(1114,3416373),(1115,1153060609002676381),(1119,4685968442362645954608),(1122,153937332396051),(1123,9335052421375286984858),(1126,140204712927445),(1127,9224371956933029240979),(1131,16711745608),(1132,1013430327178879174),(1137,12544240880419607224340),(1138,1441221704109391903),(1139,3449161),(1142,1153061709319880926),(1145,140754468757724),(1146,1117010917370028164),(1165,16711598144),(1166,1031448570488758405),(1167,1585329197751697481),(1170,12101573076290862874641),(1173,140754200223957),(1179,136352931848208),(1184,1787965337157812228),(1185,1148544913740849359),(1187,9335025395928628043977),(1192,7261716721353962852079567725461605),(1195,18790662149),(1196,99136086640987943144570948),(1197,1783483730447679532),(1205,911201249575474169020322480208),(1206,1585329197751640141),(1207,136347965464671),(1210,76473708756679523212951744),(1215,13134568226422474448964),(1216,3910970977696532979718),(1217,9335174030110769184968),(1219,1071983720075550921),(1220,990910129817288852),(1221,841883855432555732500256227348),(1224,139102583947446),(1227,9445872508950931685538),(1228,140204713058524),(1229,8043748802220925706402),(1230,4685981958111478079561),(1233,74961592143371466979074180),(1234,7969961829224622252167),(1239,1585388572453380169),(1245,12101532537847171063878),(1248,122408425186410819356295234),(1249,1121517267924459668),(1256,1661881595122647120),(1262,8191327264457543311495),(1270,9372026980363782439110),(1271,38387564200849226951163935),(1272,262463238002839705312464781316),(1281,1117003218305491076),(1282,17047691390),(1284,3579091739247999860758),(1285,140204712927389),(1287,34155954870289455863029782),(1295,972895731307823254),(1301,14093884491595489370191),(1302,1031445275377049801),(1305,9445818463006959935664),(1306,7969961830873688367239),(1307,12544240884268099248148),(1308,13134590746619634556964),(1312,990910679573217413),(1313,414377899525849108),(1320,1139548160517644445),(1322,972895731106570390),(1332,1585336894333091871),(1333,136905372737751),(1336,1139528917520589001),(1339,436896997979709460),(1347,62871706577752443885592712),(1348,72845344589573134576918664),(1355,1139547611097391305),(1359,140754200305877),(1370,1071983720276877513),(1376,9408839397670124757139),(1379,1139534415213011092),(1386,77380144799411771899814089),(1388,140754200207561),(1392,38387896287281850679541840),(1396,1585336894332993567),(1399,193520556818509),(1400,139104932995288),(1401,1010265461440143036158426333250),(1402,12876304794493026664514),(1404,38387564200851427920691238),(1407,1117024664284897353),(1408,122113314206249757130080309),(1409,999917878961954963),(1412,9187478468785342161058),(1419,423386199433322527),(1426,1040457420286337199),(1427,14905541226988472623148),(1429,479138676634410564464328488649847200038956),(1431,9372026980363782176934),(1434,38387453479834795660140561),(1443,13134550211474074664996),(1444,153937466613780),(1447,1932095923027591238),(1449,115457101755155197461012511),(1456,136354475008087),(1457,136347965202495),(1458,136347965448279),(1459,2031809),(1460,140204713124060),(1465,1117016417277452433),(1471,4169428084752130891798),(1475,16643710999),(1482,138555108630581),(1484,13577871053491706396720),(1486,1585329197751697425),(1487,136352328024117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20400b850d12e9 0x11fc12682ed02ba 0x5e4028099070e 0xfc08280d10a59) (w 0xcc404440819602 0x6c403e40898132 0x94401f81070c56 0x2242ec82311602)) (q (w 0x5c2ad80ab0eb2 0x19e42cb882b0f86 0x212436686210c86 0x122436386fb0d86) (w 0x20c41a87f7069e 0x5e402809901d6 0x210c0d8812501a5 0x165c12882210436))) (q (q (w 0x12243668679107a 0x135c1de81ec807f 0x17240fa858303ae 0x20e03381a10c3e) (w 0x156c055853d0259 0x1f0c08d808302ba 0x5c260803f0462 0xd3c1c3847f049a)) (q (w 0x201441e80990fee 0x250c0524017906a 0x5c57f80fd094a 0xba41f583ed07e6) (w 0x20f404c87f7004e 0x20d40468805080e 0x25bc029401780ee 0x2d8c412851d0fee)))) (q (q (q (w 0x1a0c473829a804f 0x116457486930d8a 0x18b41808759069e 0x20ac07d83af0356) (w 0x9c26087f70fd2 0x2345b185a5106a 0x11ea013c01700ee 0x1940cf80550676)) (q (w 0x168406280e30562 0xa6c03382631312 0x239c2d986830f86 0x1b3436288250cf2) (w 0x164c24480eb15c2 0x9c17483eb0896 0x101c1d787f7069e 0x234402882b08fe))) (q (q (w 0x5c2dd8077106a 0x3dc1de88c6802f 0x168434b83a703a6 0x4e426982ad0562) (w 0x3f40b684a50076 0x3bc3fb801715fe 0x20141c38077106a 0x23423f824d080e)) (q (w 0x2c449587b2802f 0x9e00b808d0bd6 0x1eca01dcb691011 0x23400b803f8162) (w 0x15605887c080a7 0x1961a784710911 0xa2c3668193143d 0x1ec41a780650912))))) (q (q (q (q (w 0x98c22383d50162 0x5a40b5831480cb 0xcbc055805103b6 0x2c415484a705c6) (w 0x1540328a71145a 0x60416680a90092 0x2c2404d83d51386 0x5c013800900a6)) (q (w 0x2942029c00f080e 0x1440ed81690a2a 0xb8c19780ab0b32 0x29c451682a9094e) (w 0x2c40248055018e 0x2c241ea8181059a 0x240138053007e 0x3c203808d002e))) (q (q (w 0x136407287f6802f 0x118a013c82501fa 0x2c40364049802e 0x14e058873880a3) (w 0x14600b80510091 0x28b405584a70139 0x32c0be8a5514e2 0x29041c383c109da)) (q (w 0x1441c383d51386 0x101c00b80490012 0x5c0c28b95002f 0x79c11b81f0802f) (w 0xa1408f4049868a 0x196535811e80a3 0x47a014c029009d 0xf64142406d802e)))) (q (q (q (w 0x1f0a036c18500da 0xe1c28f886503da 0x1b440b880507a2 0x224c40e4077802e) (w 0x1d6413984470516 0xe1c30f89a3146a 0x72441e851f07a2 0x20943e18083906a)) (q (w 0x219400a869700ee 0x205c40283d10a3e 0x1b45ca806d002e 0x65445b86be80ef) (w 0x2a22044c5f1084a 0x43409980190f4e 0x2ec027873103a2 0x20940c68996811b))) (q (q (w 0x18cc0d784db11e6 0x22b440e8269011a 0x17c404483d70fee 0x18ec3a24093801e) (w 0x226c45f8729035a 0x1afc24b8079088e 0x43417880f916e6 0x147426e80290e62)) (q (w 0x2663fb80bb0982 0x2cbc4f683c50351 0x19c28684a502b2 0x19e432180808137) (w 0x238c16186ab0252 0x26c40e8aff04d2 0x1a1420f837f07e6 0x11b400c82fd0d26)))))) (q (q (q (q (q (w 0x5c40b8407088e 0x16ec05d87e91056 0x1fdc11d88350b4a 0x44a040c06d0f86) (w 0x1a5c5928131123a 0x19c25280c9165e 0xa2c06787a28137 0x2ac19f88d90686)) (q (w 0x2760868121092e 0x27e02786371249 0x1cc408682f10139 0x207457f8269013e) (w 0x20940408b030136 0x3ec3fb87c30132 0x1d6411d85bb0176 0x205c03b8093106a))) (q (q (w 0x2660368407002e 0x24dc398810d150d 0x22fc1ad81ad036e 0x27622384690032) (w 0xc9c17f83030aa9 0x19d41f684670df6 0x1cc40db88e5117e 0x205c203809d008a)) (q (w 0x8ec07d87e91056 0x261c1858018808b 0xa9c20184cd00de 0x11428d851d104a) (w 0x20d42d287590132 0x5c40b80770126 0x862022c06d080e 0x2d4c39085b9023a)))) (q (q (q (w 0x111c00c848f0eb2 0xf5c3fb80fd104a 0x1be2b7885e8033 0x21402380750d2d) (w 0x1bec18d4047821a 0x8ec47288bf0cea 0x11e035804680eb 0xa2c079863b0641)) (q (w 0x216048802d0232 0x11c04780790155 0x23e035810d16e6 0x1bd431d80410065) (w 0xc9c18185510e02 0x21404783eb0046 0x256c35c864b105a 0x6d40d881650c1e))) (q (q (w 0x86c3e18075035a 0x1cc400c87590476 0x209407e851d0052 0x2ec07d87e91056) (w 0x1dc04988350b4a 0x1141eb87f7080e 0x660368017102e 0x26c09b80b90629)) (q (w 0x1afc156802d008e 0x140664029801e 0xbb40358149010e 0x69c045400580f2) (w 0x75c04381f5026a 0x1e4002800d01c2 0x19c5b9802905da 0x14bc0764005821a))))) (q (q (q (q (w 0x1a3c343880f0c76 0x1a04416829b0c3a 0x594307895b0d72 0x3601181b50362) (w 0x34445a888b0049 0x181c338852501aa 0x9a400688e500ea 0x233c04d881d15fe)) (q (w 0x20ac1d783eb0b32 0x1fdc2d285bb0fd2 0x86c07d80810982 0x1f0c41a80bb0476) (w 0x1141eb80190eb2 0x101c00b88170126 0x2392006c06d00ee 0x1cc40db804f0c0a))) (q (q (w 0x2043e1800d000a 0xf5c3fb80190eb2 0x101c0498835008a 0xe5407d8017102e) (w 0x2e542dd806d00ee 0x56c5ca400580da 0x66451883c801b 0x101c00b8817000a)) (q (w 0x118c0368b9500da 0x5cc329800580da 0x1bec5cc4005800a 0x8e053899a802f) (w 0xd92012c9a30f85 0x92014c46908da 0x961e88387038e 0x9e417a82a101b9)))) (q (q (q (w 0x1d62016c17b000e 0x3cc01c805f0246 0x19e431d83f90442 0x20d41a7891f0d9a) (w 0x1fa440b87d70fee 0x1d62019c0051056 0x10602d80f101aa 0x2c043ac8237098d)) (q (w 0x2dc05680410a5a 0x1b3433c863b0066 0x1f5c3fb8835123e 0x1441587e9102e) (w 0x1f5c0a88b948067 0x25b44e084848083 0x18ec33b86cd0b66 0x1b0c5ce40458c72))) (q (q (w 0x404a80631116 0xe4313861301be 0x222c00f80028003 0x42d98671116a) (w 0x114079865f0072 0x8ec2e640018176 0x605d80010007 0x25b4245844d0091)) (q (w 0x197c0cc80f2803f 0x19e431d86211116 0x7e00f86cd0d86 0x10440280bb0eb2) (w 0xcc15c82230e86 0x20ac00288350f86 0x205c5b387d70fd2 0xe611187d68067))))))) (q (q (q (q (q (q (w 0x70a020cb67173d 0x3b4079819101a2 0x1b3433c863b04a2 0x1164534822103fe) (w 0x1fa400287590476 0x3c2022c7f70a96 0x6440e1895b0a5e 0x1b3433c863b11ca)) (q (w 0x29a4110821b03fe 0x2b43ac823b08b2 0x20ac0028045016e 0x152c40b87d70fd2) (w 0x3441e40458fee 0x3c3e187d7008a 0x365b380330082 0xf2c06081b30045))) (q (q (w 0x1f0c4d288f50d2e 0x1d0c1c383d3005a 0x1d62011c00f0072 0x20ec026883d0006) (w 0x8c40280bb044a 0xe43a187d7000a 0x2d9c40b8033001a 0x36007899a8007)) (q (w 0x1efa011c00f132d 0x3c0ce402d801e 0x20140148024801f 0xe62012c0030872) (w 0x18c4445886f00de 0x1d740f240298c66 0x45c338845f08ce 0x14b432485b30d26)))) (q (q (q (w 0x3cc462805b00be 0x161a019c2210176 0x19c1bd81d710ba 0x20941cc809b094a) (w 0x18c4014888b10de 0x1d6411d80330c66 0x20ac00285bb0f86 0x12a441a81730fd2)) (q (w 0x1fdc02080250176 0x1040018a0b107a 0x7b40418824804b 0x147c43285a10f86) (w 0xc1c383d1158e 0x17c0c3403982e6 0x1c7c33c80d501a2 0x1d64355823b1486))) (q (q (w 0x201405d8269073a 0x1fa441580050072 0x10441a87f702e6 0x10e400c8025103a) (w 0x5cc5ca80410006 0xc3868b94804b 0xe6020802502e6 0x2ec13484010119)) (q (w 0xc0028015100a 0x1161128172802b 0xe440e80151729 0x1fdc0b980250082) (w 0x96126820a802b 0x12fc33a833f002d 0x9ec098825105ca 0x1cc434b81b7000e))))) (q (q (q (q (w 0x2741b989dd1606 0x69455a88250a3a 0x1d6411d8025005a 0x4c41e83d7106a) (w 0x5400180410872 0x940b9401782e6 0x155c4a88156804b 0x54a016c51d09b2)) (q (w 0x1bec0168825054e 0x94433786750db6 0x2c0c3988697036e 0xb61eb837313ba) (w 0x2094153806709a9 0xb404e851b0a3a 0x8ec00b881d004a 0x10e4009883d0eb2))) (q (q (w 0x104001801502e6 0x4e0b98b95106a 0x541eb84390111 0x2e5400980410006) (w 0x2cac4bf400382e6 0x102c36a86c30692 0x49c353888b111e 0x8451b826909b6)) (q (w 0x5622c80688027 0x1b0c29484870c5d 0x88410d80f50ade 0xfdc3f0848503fe) (w 0x2fa00bc4590476 0x1f4428e874d08b2 0x1f2c3ea80bb0012 0xf643e783d50c16)))) (q (q (q (w 0x59c515402182f2 0x21bc2e783991316 0x1b0433c863b1116 0x122c13286cd0d86) (w 0x961a781c1111e 0x1fbc1a780150ea1 0x2400287ff1006 0x9200ac00307aa)) (q (w 0x2012c0090176 0xebc01287dd0fe6 0x1fd400b8756804b 0x9441187e71052) (w 0xc0048005002a 0x8ec0148032802b 0x204440987e30eaa 0xf543fe80bb0012))) (q (q (w 0x1d042a1402587b2 0x13743ec82490546 0x19e436d821b0a3a 0x9a41ce86ab0d42) (w 0x204440a80bb004a 0x5440987f10ffa 0xf641ea8009000a 0x1fc1db40158006)) (q (w 0x222c36d82650732 0x1b0c360888f0c76 0x247c05d834f0d9a 0x20c441c87fb1012) (w 0x8400a88271036 0xf641ea8009000a 0x45c28840158006 0x2bc0ba85770c92)))))) (q (q (q (q (q (w 0x188444586fb0732 0x1b0c363805b057e 0x94c134826b0d9a 0xd3c447891f0b3e) (w 0xc002803f0043 0x9600183d500aa 0x11d4476851b12d5 0xec36380bd0df6)) (q (w 0x13742dd85db123e 0x200c1a780090ffe 0x182c11287ca8053 0x2ec01488070176) (w 0xf5400280250e7e 0xa00ac0150006 0x7c3a740258c16 0x1f7400280250f92))) (q (q (w 0x1fbc05d87f50fe6 0x5600a800307aa 0xc00a83d9023d 0x7e004832c802b) (w 0xa2c11488ab12b1 0x33c4738a1f14aa 0xd3c48f83f90d8a 0xc002803f070e)) (q (w 0x1ce410787b2804b 0x9626e80248053 0x2a405980b10051 0xc00a801f004a) (w 0x9405d8020804b 0x860018055000a 0x182c0588171108d 0x860108003004b)))) (q (q (q (w 0x8601088d70005 0x142014c60b0bfd 0x9400180150042 0xa449540158006) (w 0x3419788008043 0x28b416b82290256 0xf6c1c3894704ee 0x96112883e801b)) (q (w 0x224c57c821b0085 0xa8c22c823b13de 0x173c00687b90e96 0x2405887bb0a3a) (w 0x600087b2801b 0x5043d687b7001a 0xae400180050162 0x361d785cf002a))) (q (q (w 0x1eb43e380010f6d 0x173c00680210162 0x5432982b9075e 0x194c14380050006) (w 0x15400a800307b6 0x221435640018006 0x4329822507b6 0xa000c003002a)) (q (w 0x2bc40c2400d8ca6 0x864c1801587aa 0x201c41f80170eb5 0x8411285cf0fda) (w 0x47c46b8015003e 0x2ec009401794d6 0x152c3dc87b3003e 0x1ec405887ad0b4a))))) (q (q (q (q (w 0x1f1c0588017002a 0x89440340218162 0x207c3f680128053 0x7c01482250176) (w 0x8943fc40138a96 0xa400980248053 0x19400b80150042 0x340008003000a)) (q (w 0x2c408883e8800b 0x614126853716d2 0xc000800d000a 0x2c454b87c4800b) (w 0x4002800d044a 0x1a244dd40018006 0x212a001c30305fe 0x18b412a83030602))) (q (q (w 0xc0417f884a800b 0x4e57a841c801b 0xa7400183ed08c2 0x1fa43fb899d0522) (w 0x147440681fd1056 0x36181800c8007 0x7f41f684510025 0x1611180048027)) (q (w 0x73412487411301 0xa6433c85790dbe 0x6c39487210e46 0x142c983ef0d32) (w 0x3415181fd0026 0x2d3a002c51d0946 0x118400d814f0ade 0x2074002800d852e)))) (q (q (q (w 0x209401380030016 0x1fa441d803d0186 0x20f4000880d1056 0xe41a8173044a) (w 0x161a689d10ed5 0xf4412815f0fed 0x203441a883d1076 0x2d9434940138002)) (q (w 0x3441587e90caa 0x20f4061800b103a 0x2be2006c001101a 0x1d6411d80a10d62) (w 0x205c1ee8071006a 0x1d0c21f8b65000a 0x20ac006821b0446 0x2c40e82a3004e))) (q (q (w 0x209441e851d0186 0x4c000880d007a 0x5cc41a883b0006 0x210c1ee854c8007) (w 0x10fc278826312ea 0x77c3a18a39168e 0x207425185790446 0x1c843fb88490016)) (q (w 0x116c1c18699053a 0x5cc12680030b26 0xf40618825004e 0x203441e88351076) (w 0x1ca001c0450002 0x283c3ac40058002 0x4e01e8b94801b 0x5cc000880d104a)))))))) (q (q (q (q (q (q (w 0x20345c3800c802b 0x363fb88350002 0x18ec2bc81e101d9 0xfbc02586b70d5e) (w 0x2dfc251862d07e2 0x188400e40178446 0xe1436688830c76 0x282424285770706)) (q (w 0x189200bc0170056 0x3c44ab86ed0e06 0xa6431d88590df6 0xe7c36686c10d8e) (w 0x5c27a834d15de 0x203441587e9000a 0x20d401383950002 0x2c40e82b90982))) (q (q (w 0x44068b87001a 0x8940fe400b844a 0x2c00bc805001b 0x5cc000880d002a) (w 0x2c46688168017 0x5c0b98b950006 0xe000880d02e6 0x40c082819700f9)) (q (w 0xffc577862d07e6 0x114c41587e90426 0x190c3608629044a 0x1adc42c8061059e) (w 0x214c1b58b17109e 0x35c229822310aa 0x1fa441282910eb2 0x205c00087f7101a)))) (q (q (q (w 0x4406801302e6 0x119400c400b82e6 0x2c06184310eb2 0x4e000880d1076) (w 0x8c2968189098d 0x2144427805f015a 0x1fa43ac80d706d6 0x30c21881731056)) (q (w 0xa44001800b0be2 0x203441d803d104a 0x89400987f70002 0x17c456a400b82e6) (w 0x2032009c0c30862 0x2d8200ac00116ca 0x7bc2ea40178026 0x60c35f81130b3a))) (q (q (w 0x66c519850b05ee 0x179c0078371025e 0x203400b883a8033 0x2b045014017888e) (w 0x142c00384270d7e 0x640cd812f05ee 0x1f0c2f3800f06e2 0x10400b85a5088e)) (q (w 0x20f400080030016 0x160028817002a 0xc6412a88590285 0x8ec5a486030c62) (w 0x1e0fe80d714ee 0x256c59385291669 0x3e02e89410a5a 0x20ac07d80070eb1))))) (q (q (q (q (w 0x440680410fd2 0x266441e400782e6 0x30c21f8003000e 0x1e02080011076) (w 0x18ec0e7800f01d1 0x16342e187290e42 0x35c110821b0b6a 0x1cc441e8759006a)) (q (w 0x42c328846b0d2e 0x4c2f8856501fe 0x20742518007102e 0x30c21f88250022) (w 0x20ac3f4883b007a 0x5cc0018001101a 0x89402080050016 0x12c579400782e6))) (q (q (w 0xa6442c86cd09ce 0x2144318863b0632 0x164007401181e2 0x1adc3218108801f) (w 0x3c31280d9006e 0x8ec00882210436 0xf4412875901ae 0x1415c882b0fd2)) (q (w 0x2c00380ad016e 0x5cc000880d107a 0x16d2002c173172a 0x10cc1ee886b0be2) (w 0x1440b8b95100a 0x10400581730006 0x1600380bb0152 0x201402080e70005)))) (q (q (q (w 0x2e5400280070176 0x16058800382e6 0x1dec36089af16d1 0x137414885970bb6) (w 0x1400087b4800f 0x3b404b86308017 0x88c12b87aa801f 0x4e48d80028023)) (q (w 0xa002c0050021 0x4a002c00500a6 0x235a008c0030162 0x4e00f811f133a) (w 0x7c3e3814d000d 0x4001807b0026 0x47c00180b10f62 0x1e00186ad0006))) (q (q (w 0x3ec007832300ad 0x1eb450287bd0e76 0x1edc1f088850162 0xc058800100f6) (w 0x1400f80070d5a 0x2c44c840058006 0xc03d81fd100e 0xc02a80050002)) (q (w 0xc1dd86ac800b 0x1ec0fe803f000a 0x42002c0010006 0x213a002c005044a) (w 0xa442288001029a 0x1edc00180090f76 0x2b44f840018016 0x8c0c48001016e)))))) (q (q (w 0xdac1118739087e 0x443de87ad000a 0x600587b708a2 0xc0008ad90f61) (w 0x165c111820c8003 0x1ecc3e280010f8e 0x600882250022 0x43d98a9f0005)) (q (w 0x42000c0030162 0xbc000800b001a 0x2c40088003000a 0xe01880018006) (w 0xc3e180010169 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h30 h44 h58 h59 h64 h79 h92 h116 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1429 92),(R u101 Z2317 101),Z3315⟩,⟨(R (R Z352 u69 69) u79 79),Z1757,Z2437,Z3644⟩,⟨Z743,(R u37 Z1910 37),Z2790,Z3832⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z2942 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1511 30),Z2354,Z3339⟩,⟨(R u65 Z447 65),Z1796,Z2488,Z3707⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),Z2813,Z3882⟩,⟨(R u85 Z1166 85),Z2152,(R u121 Z3150 121),Z4045⟩⟩,⟨⟨(R u1 Z102 1),Z1583,Z2375,Z3460⟩,⟨Z492,Z1837,Z2594,Z3758⟩,⟨(R (R Z957 u20 20) u27 27),Z2016,Z2851,Z3952⟩,⟨Z1220,Z2207,(R (R Z3233 u59 59) u64 64),(R Z4061 u27 27)⟩⟩,⟨⟨(R u12 Z159 12),(R u101 (R u65 Z1704 65) 101),Z2399,Z3546⟩,⟨Z554,(R Z1868 u116 116),(R (R Z2672 u20 20) u60 60),Z3789⟩,⟨(R u21 Z1044 21),Z2045,Z2901,(R Z3982 u20 20)⟩,⟨(R u30 Z1294 30),Z2263,Z3294,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2330,Z3319⟩,⟨Z402,Z1763,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3654⟩,⟨(R Z749 u16 16),(R u101 Z1934 101),Z2794,Z3861⟩,⟨Z1129,(R u121 Z2096 121),(R u92 Z3097 92),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1516 30),Z2361,Z3384⟩,⟨Z459,Z1800,Z2541,Z3713⟩,⟨Z903,(R u37 Z1974 37),Z2824,Z3886⟩,⟨(R u85 Z1170 85),(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z116 65),Z1597,Z2383,Z3495⟩,⟨Z505,(R Z1844 u44 44),(R Z2619 u59 59),Z3762⟩,⟨Z980,Z2022,Z2858,(R (R Z3963 u20 20) u79 79)⟩,⟨Z1227,(R Z2219 u123 123),Z3245,Z4067⟩⟩,⟨⟨Z177,Z1726,Z2409,Z3570⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3810⟩,⟨(R u85 Z1062 85),Z2050,(R Z2910 u116 116),Z3996⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2274 u76 76),Z3299,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 (R u21 Z1455 21) 30),Z2340,Z3325⟩,⟨Z406,Z1773,Z2474,Z3661⟩,⟨Z823,(R u101 Z1939 101),Z2798,Z3874⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R u57 Z3111 57),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1553,Z2367,Z3432⟩,⟨Z469,Z1811,(R Z2565 u58 58),Z3719⟩,⟨Z925,(R u101 Z1987 101),Z2837,(R Z3915 u60 60)⟩,⟨Z1191,(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122),(R Z4053 u27 27)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2388,Z3506⟩,⟨(R u12 Z513 12),Z1849,(R (R Z2642 u116 116) u123 123),Z3776⟩,⟨(R u92 Z1017 92),Z2029,(R Z2880 u64 64),(R Z3970 u79 79)⟩,⟨(R u121 Z1265 121),Z2250,(R Z3258 u123 123),Z4072⟩⟩,⟨⟨Z186,Z1735,Z2416,Z3615⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1891 101),Z2753,Z3824⟩,⟨Z1076,Z2054,(R u57 Z2925 57),(R Z4012 u60 60)⟩,⟨(R u92 Z1375 92),(R u37 Z2284 37),Z3304,Z4105⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R Z1496 u94 94),Z2345,Z3331⟩,⟨(R u65 Z437 65),Z1785,Z2484,Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z2804,Z3878⟩,⟨(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121),Z4038⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1562,Z2371,Z3437⟩,⟨(R u12 Z474 12),Z1818,(R (R Z2589 u116 116) u122 122),Z3746⟩,⟨Z931,(R u101 Z1998 101),Z2841,(R Z3945 u27 27)⟩,⟨(R Z1205 u20 20),Z2197,(R (R Z3210 u94 94) u122 122),(R Z4057 u27 27)⟩⟩,⟨⟨(R u12 Z146 12),(R u37 (R u1 Z1678 1) 37),Z2392,Z3522⟩,⟨(R u12 Z521 12),Z1862,Z2648,Z3783⟩,⟨Z1027,Z2034,(R Z2885 u64 64),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u121 Z1280 121),Z2255,(R Z3263 u123 123),Z4077⟩⟩,⟨⟨Z288,Z1753,(R Z2431 u79 79),Z3619⟩,⟨Z654,(R u101 Z1898 101),Z2767,Z3828⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2058,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4020 u20 20)⟩,⟨(R u92 Z1422 92),(R u101 Z2310 101),Z3309,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4120,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1433 92),(R u101 Z2320 101),Z3316⟩,⟨Z353,Z1758,(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨(R Z746 u16 16),(R u37 Z1913 37),Z2791,Z3833⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z2943 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4150,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1512 30),Z2356,Z3341⟩,⟨(R u65 Z449 65),Z1797,(R u57 Z2490 57),Z3708⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),Z2814,Z3883⟩,⟨(R u85 Z1167 85),Z2154,Z3155,Z4046⟩⟩,⟨⟨(R u1 Z103 1),Z1586,Z2377,Z3467⟩,⟨Z495,(R Z1839 u44 44),(R Z2615 u59 59),Z3759⟩,⟨Z969,Z2017,Z2853,(R Z3958 u60 60)⟩,⟨Z1221,Z2211,(R (R Z3234 u59 59) u64 64),(R (R Z4062 u27 27) u60 60)⟩⟩,⟨⟨(R Z164 u20 20),Z1712,Z2400,Z3563⟩,⟨Z558,(R Z1869 u116 116),(R u37 (R u21 Z2710 21) 37),Z3791⟩,⟨(R u21 Z1052 21),Z2046,(R Z2906 u116 116),(R Z3985 u27 27)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2266,Z3295,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4128,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R Z1443 u76 76) 92),Z2332,Z3321⟩,⟨Z403,Z1765,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3656⟩,⟨Z817,(R u101 Z1936 101),Z2795,Z3866⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1518 30),Z2362,Z3388⟩,⟨(R u12 Z460 12),Z1801,Z2560,Z3715⟩,⟨(R Z906 u20 20),Z1983,Z2826,(R Z3900 u20 20)⟩,⟨(R u85 Z1171 85),(R Z2168 u122 122),Z3186,(R Z4050 u27 27)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1603 u79 79),Z2385,Z3500⟩,⟨(R Z506 u76 76),Z1845,Z2636,Z3763⟩,⟨Z982,Z2023,Z2859,(R (R Z3965 u27 27) u79 79)⟩,⟨Z1235,(R Z2220 u123 123),Z3246,Z4068⟩⟩,⟨⟨Z179,Z1727,Z2411,Z3604⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨(R u85 Z1066 85),Z2051,(R Z2911 u116 116),Z3998⟩,⟨(R u92 Z1369 92),Z2276,Z3301,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1488 85),Z2341,Z3326⟩,⟨(R u1 Z417 1),Z1774,Z2477,Z3663⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1941 101),Z2799,Z3875⟩,⟨(R u21 Z1140 21),Z2112,(R u57 Z3117 57),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,Z1556,Z2368,Z3433⟩,⟨(R u12 Z471 12),Z1813,(R Z2567 u58 58),Z3721⟩,⟨Z927,(R u101 Z1988 101),Z2838,Z3942⟩,⟨Z1196,(R (R Z2193 u44 44) u59 59),(R (R Z3206 u94 94) u122 122),(R Z4054 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),Z2389,Z3517⟩,⟨(R u12 Z516 12),Z1851,(R (R Z2644 u116 116) u123 123),Z3778⟩,⟨(R u92 Z1020 92),Z2030,(R Z2881 u64 64),(R Z3971 u79 79)⟩,⟨(R u121 Z1271 121),Z2251,(R Z3259 u123 123),Z4074⟩⟩,⟨⟨(R Z188 u76 76),Z1749,Z2420,Z3616⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1894 101),Z2764,Z3825⟩,⟨(R u21 Z1077 21),Z2055,(R u57 Z2926 57),(R Z4017 u20 20)⟩,⟨Z1379,(R u37 Z2285 37),Z3305,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4140,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1501 30),Z2346,Z3333⟩,⟨(R u65 Z440 65),Z1787,Z2485,Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z2806,Z3879⟩,⟨(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121),Z4039⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4165 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1563,Z2372,Z3439⟩,⟨(R u12 Z475 12),Z1825,(R (R Z2591 u116 116) u122 122),Z3747⟩,⟨Z932,(R u101 Z1999 101),Z2842,Z3946⟩,⟨Z1214,Z2198,Z3211,(R Z4058 u27 27)⟩⟩,⟨⟨(R u12 Z150 12),(R u101 (R u65 Z1692 65) 101),Z2394,Z3524⟩,⟨Z525,(R Z1865 u116 116),Z2650,Z3784⟩,⟨(R u92 Z1029 92),Z2042,Z2887,(R Z3979 u79 79)⟩,⟨Z1282,Z2257,Z3291,Z4078⟩⟩,⟨⟨(R Z296 u69 69),Z1754,(R Z2432 u79 79),Z3620⟩,⟨Z671,(R u101 (R Z1904 u69 69) 101),Z2768,Z3829⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2064,(R u121 Z2939 121),(R Z4021 u20 20)⟩,⟨(R u92 Z1424 92),(R u101 Z2311 101),Z3310,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1435 92),Z2325,Z3317⟩,⟨Z400,Z1760,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3649⟩,⟨(R Z747 u16 16),(R u101 Z1932 101),Z2792,Z3835⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2944 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4151 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1513 30),Z2358,Z3351⟩,⟨(R u65 Z450 65),Z1798,(R u121 Z2516 121),Z3710⟩,⟨Z883,(R u37 Z1971 37),Z2815,Z3884⟩,⟨(R u85 Z1168 85),(R Z2164 u122 122),Z3158,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),Z1588,Z2379,Z3488⟩,⟨Z503,(R Z1842 u44 44),(R Z2616 u59 59),Z3760⟩,⟨Z971,Z2019,Z2855,Z3959⟩,⟨Z1224,Z2214,(R (R Z3236 u59 59) u64 64),(R Z4063 u27 27)⟩⟩,⟨⟨Z173,Z1723,Z2401,Z3564⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1870 u116 116),(R u37 (R u21 Z2716 21) 37),Z3792⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2048,(R Z2907 u116 116),(R Z3986 u27 27)⟩,⟨(R u92 Z1316 92),(R Z2271 u76 76),Z3296,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R Z1446 u76 76) 92),Z2333,Z3322⟩,⟨Z404,Z1770,Z2462,Z3658⟩,⟨Z818,(R u101 Z1937 101),Z2796,Z3868⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),Z3105,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4157 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1519 30),Z2365,Z3427⟩,⟨(R u12 Z462 12),Z1808,(R Z2562 u58 58),Z3716⟩,⟨Z922,(R u101 Z1985 101),Z2829,(R Z3902 u27 27)⟩,⟨Z1182,(R Z2169 u122 122),Z3187,(R Z4051 u27 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1606,Z2386,Z3501⟩,⟨(R Z509 u76 76),Z1846,Z2639,Z3764⟩,⟨Z983,Z2025,Z2869,(R Z3966 u79 79)⟩,⟨(R u57 Z1242 57),(R Z2221 u123 123),Z3252,Z4069⟩⟩,⟨⟨Z180,Z1729,Z2413,Z3613⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨(R u85 Z1073 85),Z2052,(R u57 Z2923 57),Z4008⟩,⟨(R u92 Z1370 92),(R u37 Z2278 37),Z3302,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4137,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1490 85),Z2342,Z3327⟩,⟨(R u1 Z421 1),Z1775,Z2482,Z3665⟩,⟨(R (R Z828 u76 76) u79 79),Z1957,Z2802,Z3876⟩,⟨(R u21 Z1142 21),Z2117,(R u57 Z3118 57),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z88,(R Z4162 u60 60),Z88,Z88⟩,Z1557,Z2369,Z3434⟩,⟨(R u12 Z472 12),Z1814,Z2586,Z3722⟩,⟨Z929,(R u101 Z1995 101),Z2839,(R Z3943 u20 20)⟩,⟨Z1197,(R (R Z2194 u44 44) u59 59),(R (R Z3207 u94 94) u122 122),(R Z4055 u27 27)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1672 1) 37),Z2390,Z3519⟩,⟨(R u12 Z517 12),Z1855,(R (R Z2645 u116 116) u123 123),Z3780⟩,⟨(R u92 Z1023 92),Z2031,(R Z2883 u64 64),(R Z3972 u79 79)⟩,⟨(R u121 Z1274 121),Z2252,(R Z3260 u123 123),Z4075⟩⟩,⟨⟨Z284,Z1750,Z2425,Z3617⟩,⟨(R Z643 u5 5),(R u101 Z1895 101),Z2765,Z3826⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2056,(R u57 Z2927 57),(R (R Z4018 u20 20) u27 27)⟩,⟨(R Z1393 u123 123),(R u101 Z2304 101),Z3307,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4145 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1504 30),Z2350,Z3335⟩,⟨(R u65 Z441 65),Z1788,Z2486,Z3680⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),Z2811,Z3880⟩,⟨(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1569,Z2373,Z3445⟩,⟨Z478,Z1831,(R Z2592 u122 122),Z3749⟩,⟨Z934,(R u101 Z2000 101),Z2849,Z3948⟩,⟨Z1215,Z2201,Z3231,(R Z4059 u27 27)⟩⟩,⟨⟨(R u12 Z152 12),(R u101 (R u65 Z1698 65) 101),Z2395,Z3525⟩,⟨Z530,Z1866,Z2653,Z3786⟩,⟨(R u92 Z1032 92),Z2043,Z2888,(R Z3980 u79 79)⟩,⟨Z1288,Z2260,Z3292,Z4079⟩⟩,⟨⟨(R Z323 u5 5),Z1755,(R Z2433 u79 79),Z3632⟩,⟨(R Z722 u94 94),Z1905,Z2777,Z3830⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R u121 Z2940 121),(R Z4022 u20 20)⟩,⟨(R u92 Z1425 92),(R u101 Z2313 101),Z3312,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1438 92),Z2329,Z3318⟩,⟨Z401,Z1761,(R (R Z2459 u16 16) u64 64),Z3653⟩,⟨(R Z748 u16 16),(R u101 Z1933 101),Z2793,Z3854⟩,⟨(R Z1128 u94 94),(R u121 Z2093 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1515 30),Z2359,Z3357⟩,⟨Z455,Z1799,Z2537,Z3712⟩,⟨Z901,(R u37 Z1972 37),Z2823,Z3885⟩,⟨(R u85 Z1169 85),(R Z2166 u122 122),(R u30 Z3178 30),Z4048⟩⟩,⟨⟨(R u65 Z115 65),Z1592,Z2382,Z3491⟩,⟨Z504,(R Z1843 u44 44),(R Z2618 u59 59),Z3761⟩,⟨Z972,Z2020,Z2856,Z3960⟩,⟨Z1226,(R Z2217 u123 123),Z3239,(R Z4064 u27 27)⟩⟩,⟨⟨Z174,Z1724,Z2402,Z3569⟩,⟨(R (R Z560 u76 76) u79 79),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3800⟩,⟨(R u85 Z1060 85),Z2049,(R Z2908 u116 116),Z3992⟩,⟨(R u92 Z1328 92),(R Z2273 u76 76),Z3298,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u30 (R u21 Z1449 21) 30),Z2335,Z3323⟩,⟨Z405,Z1771,Z2467,Z3660⟩,⟨Z819,(R u101 Z1938 101),Z2797,Z3873⟩,⟨(R u21 Z1132 21),(R u121 Z2106 121),(R u57 Z3106 57),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4159,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u30 Z1525 30),Z2366,Z3428⟩,⟨(R u12 Z463 12),Z1810,(R Z2563 u58 58),Z3718⟩,⟨Z924,(R u101 Z1986 101),Z2832,Z3906⟩,⟨Z1190,Z2170,Z3198,(R Z4052 u27 27)⟩⟩,⟨⟨(R u65 Z128 65),(R u30 Z1608 30),Z2387,Z3505⟩,⟨Z512,Z1848,(R (R Z2641 u116 116) u123 123),Z3775⟩,⟨Z985,Z2028,Z2878,(R Z3969 u79 79)⟩,⟨(R u57 Z1245 57),(R Z2222 u123 123),Z3257,Z4070⟩⟩,⟨⟨Z183,Z1732,Z2414,Z3614⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨(R u92 Z1372 92),(R u37 Z2281 37),Z3303,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4138 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1493 85),Z2343,Z3328⟩,⟨(R u65 Z434 65),Z1782,Z2483,Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,Z2803,Z3877⟩,⟨(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),(R u121 Z3132 121),Z4035⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4163,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1561,Z2370,Z3436⟩,⟨(R u12 Z473 12),Z1817,(R (R Z2588 u116 116) u122 122),Z3724⟩,⟨Z930,(R u101 Z1996 101),Z2840,Z3944⟩,⟨Z1202,(R (R Z2195 u44 44) u59 59),(R (R Z3209 u94 94) u122 122),(R Z4056 u27 27)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z2391,Z3521⟩,⟨(R u12 Z519 12),Z1859,(R Z2646 u123 123),Z3782⟩,⟨(R u92 Z1026 92),Z2033,(R Z2884 u64 64),(R Z3977 u79 79)⟩,⟨(R u121 Z1277 121),Z2254,(R Z3262 u123 123),(R Z4076 u60 60)⟩⟩,⟨⟨Z287,Z1752,(R Z2430 u79 79),Z3618⟩,⟨Z651,(R u101 Z1896 101),Z2766,Z3827⟩,⟨(R u21 Z1080 21),Z2057,(R u57 Z2928 57),(R Z4019 u20 20)⟩,⟨(R u92 Z1421 92),(R u101 Z2307 101),Z3308,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1507 30),Z2353,Z3337⟩,⟨(R u65 Z446 65),Z1791,Z2487,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1962 37),Z2812,Z3881⟩,⟨(R u85 Z1159 85),Z2144,(R u121 Z3144 121),Z4042⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1573,Z2374,Z3449⟩,⟨Z479,Z1834,(R (R Z2593 u116 116) u122 122),Z3756⟩,⟨Z936,Z2011,Z2850,Z3950⟩,⟨Z1218,Z2205,(R (R Z3232 u59 59) u64 64),(R Z4060 u27 27)⟩⟩,⟨⟨(R u12 Z156 12),(R u101 (R u65 Z1703 65) 101),Z2398,Z3545⟩,⟨(R Z538 u27 27),(R Z1867 u116 116),Z2659,Z3787⟩,⟨(R Z1038 u116 116),Z2044,Z2899,(R Z3981 u20 20)⟩,⟨(R u30 Z1293 30),Z2261,Z3293,Z4082⟩⟩,⟨⟨Z333,Z1756,Z2435,Z3642⟩,⟨(R Z723 u94 94),(R u37 Z1907 37),Z2778,Z3831⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),(R u121 Z2941 121),(R Z4023 u20 20)⟩,⟨(R u92 Z1427 92),(R u101 Z2316 101),Z3314,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 1695949) (lf 1957999)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 14698602707) (lf 17114783927)) (node (node (lf 12147990677) (lf 125356540198966) (lf 12147990677) (lf 12147990677)) (lf 11363464594523139899412) (lf 139103053766869) (lf 17249018081)) (node (node (lf 51129505521685) (lf 16913358972) (lf 51129505521685) (lf 51129505521685)) (lf 17114325175) (lf 13208364209916567371846) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 15906513101) (lf 7449976913)) (node (node (lf 113810124955783) (lf 136350046027806) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 188022327492630) (lf 8389615707)) (node (node (lf 47832447049751) (lf 15436636262) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841255) (lf 140202699612375) (lf 3547567)) (node (lf 34636696870935) (lf 17181425840) (lf 66527500755045) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (lf 57728186064937) (lf 14966989007) (lf 2023669)) (node (node (lf 936845489248256136) (lf 98967321215016) (lf 936845489248256136) (lf 936845489248256136)) (lf 11215841098488869093392) (lf 2040023) (lf 1711436585126035516)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 1585320401323032608) (lf 3326235)) (node (lf 18144022470673) (lf 6778691653) (lf 8121032745) (lf 3375445))) (node (node (node (lf 2751537157) (lf 117657408552976) (lf 2751537157) (lf 2751537157)) (lf 1433773) (lf 6510223377) (lf 16980582645)) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 53332555816989) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 11658617006051033448476) (lf 59930162274341) (lf 3457321)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 1958123) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1695939) (lf 8523735119)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693858444) (lf 51132995624981) (lf 2039929)) (node (node (lf 14295670933) (lf 136351656640566) (lf 14295670933) (lf 14295670933)) (lf 134152566751396) (lf 123709890863261) (lf 3195139)) (node (node (lf 85837127537679366701088780) (lf 139654620758136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 105015911309471) (lf 131407277777063) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 13758931085) (lf 1657385143260479536)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 14430134471) (lf 17114833147)) (node (node (lf 10671546515) (lf 16643981379) (lf 10671546515) (lf 10671546515)) (lf 855784546461073558) (lf 122609976598687) (lf 3408145)) (node (lf 10551816850933027094542) (lf 565315) (lf 860263) (lf 3408201))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 89464347826477860678582280) (lf 16040714439) (lf 2007219)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 2040033) (lf 1153060609606975708)) (node (node (lf 1237129) (lf 125358687682646) (lf 1237129) (lf 1237129)) (lf 12819325107) (lf 15101305041) (lf 3490079)) (node (lf 1297054836638056464) (lf 125908377247941) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 11342520455) (lf 15771762704) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 123709085556881) (lf 16980549861)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 837769598330101906) (lf 53332555767885) (lf 9445881521099733975230)) (node (node (lf 120409073885339) (lf 15772450916) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705591) (lf 13134568226422339960868) (lf 3195179)) (node (lf 99517145063557) (lf 118211393151111) (lf 8389501029) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 1925339) (lf 69826438291503)) (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (lf 7449485359) (lf 1531270608053633044) (lf 8121024568)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 139103053717661) (lf 3293443)) (node (lf 86321998758028) (lf 140200551833775) (lf 9076870068535266394310) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 8707854109071898083468) (lf 1657384043480219696)) (node (node (lf 82209907429036952849072136) (lf 14362001443) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 14967038103) (lf 17114816699)) (node (node (lf 12282224791) (lf 17046683715) (lf 12282224791) (lf 12282224791)) (lf 1107989974220062870) (lf 8265145767599913156766) (lf 3391763)) (node (lf 105014032031887) (lf 1614019) (lf 7047274537) (lf 3539273))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 16040714383) (lf 2023603)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 14967087323) (lf 2089087)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 16845856923) (lf 6913040483) (lf 3326241)) (node (lf 811043) (lf 1026932878448541828) (lf 128108541542568) (lf 3424599))) (node (node (node (lf 756683911430455428) (lf 86871887822876) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094042157) (lf 1728595) (lf 16443547829)) (node (node (lf 10182981046450943836164) (lf 136351522422836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661834773) (lf 53332555702301) (lf 141304359002361)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672799) (lf 130307497435301) (lf 3326251)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 8389500973) (lf 3539297)))) (node (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 127005338443943) (lf 7315497029) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 14832804037) (lf 17249018089)) (node (node (lf 47830836371475) (lf 15033983072) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579666835947558) (lf 9298167940976811344028) (lf 3416479)) (node (lf 120956816359564) (lf 17248542897) (lf 9076870068535266164902) (lf 3326269))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 31339370061861) (lf 7449731143) (lf 811091)) (node (node (lf 792713258540826760) (lf 1925155) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288719401) (lf 16711868629) (lf 68726792364093)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (lf 66524279136297) (lf 1585320401323032608) (lf 3211543)) (node (lf 999886538786652302) (lf 1613893) (lf 8121032805) (lf 3293515))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 663631) (lf 1859795)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 9224371956933029675162) (lf 210015244632126)) (node (node (lf 10404224882845128286226) (lf 126458870415456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 1876069) (lf 3309863)) (node (lf 55528894308389) (lf 6912860231) (lf 909419) (lf 3359067))) (node (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 6107619411) (lf 16712130775)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 68725718556701) (lf 17249067233)) (node (node (lf 51129505521691) (lf 139653412798566) (lf 51129505521691) (lf 51129505521691)) (lf 12819325087) (lf 9003056068993060733092) (lf 3391797)) (node (lf 1026919682631073957) (lf 1477237857080344584) (lf 139104127590573) (lf 3375461))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 1679555) (lf 8523735143)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 14430134419) (lf 16577781975)) (node (node (lf 14295474325) (lf 126456051843126) (lf 14295474325) (lf 14295474325)) (lf 11363464596172608667668) (lf 121510733455517) (lf 1157564759124410592)) (node (node (lf 33537319477261) (lf 17046683755) (lf 33537319477261) (lf 33537319477261)) (lf 12819226783) (lf 13208364209916567371814) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 14027432077) (lf 7449976881)) (node (node (lf 113811198828687) (lf 138549069316126) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 1540278906820018198) (lf 8389615675)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 100617327796375) (lf 122610245099679) (lf 3383707)) (node (lf 34636696838159) (lf 17181425840) (lf 7047274597) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 89464347826477860678582308) (lf 16040730831) (lf 2056437)) (node (node (lf 936845489248239752) (lf 100066832859176) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702697) (lf 16711950549) (lf 141304224768237)) (node (node (lf 118209782145159) (lf 138552693194836) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 15101321437) (lf 3391773)) (node (lf 53328528793629) (lf 5704818693) (lf 860201) (lf 3391829))) (node (node (node (lf 2751602697) (lf 123154966773776) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 663569) (lf 16712114405)) (node (node (lf 46731190509587) (lf 116560312827956) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 68725718605909) (lf 141304358887615)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 11658900734477227884572) (lf 13134568226422340206660) (lf 3506473)) (node (lf 99517413531813) (lf 56630687883271) (lf 1925347) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 1794255) (lf 8523735087)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 51132995510293) (lf 991336)) (node (node (lf 99516339626117) (lf 138550679928886) (lf 99516339626117) (lf 99516339626117)) (lf 134152566751380) (lf 139103322218653) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 139654889193596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866551) (lf 128108608413863) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 1035927981531660455) (lf 15906611405) (lf 13577299093589848621104)) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14430134423) (lf 16980599003)) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (lf 1107989974220161190) (lf 140202699579551) (lf 3490065)) (node (lf 87421577519247) (lf 581699) (lf 7047274537) (lf 3424585))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (lf 89464347826477860678565896) (lf 13893165199) (lf 2056439)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 136354475983060) (lf 1153060609606910172)) (node (node (lf 1220745) (lf 126458199326806) (lf 1220745) (lf 1220745)) (lf 12819325083) (lf 17248821469) (lf 3522847)) (node (lf 303139) (lf 125907840311429) (lf 136904835915945) (lf 3539285))) (node (node (node (lf 9731907717) (lf 136349106503696) (lf 9731907717) (lf 9731907717)) (lf 128655344124076) (lf 123159329751244) (lf 16980549845)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 68725987057749) (lf 9445881521099197104318)) (node (node (lf 102815008776339) (lf 136354743648356) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705567) (lf 130307497681061) (lf 3244331)) (node (lf 125906229469349) (lf 127007486173319) (lf 7315693645) (lf 3473761)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (lf 3154436111) (lf 1531274456545656852) (lf 17249018103)) (node (node (lf 7822230220957683957892) (lf 14362001475) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638441930775) (lf 139103053652125) (lf 3326211)) (node (lf 990878240020267148) (lf 140200551833759) (lf 9076870068535266394278) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 1695823) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 15033172003) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 14430036119) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 17047249022) (lf 14429708439) (lf 14429708439)) (lf 9076653868811560468630) (lf 9371954918371161129118) (lf 3522835)) (node (lf 122606218076303) (lf 1630403) (lf 8121032805) (lf 3195211))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 128104984289417) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 14161191059) (lf 11275165736) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 14832853147) (lf 210015244730478)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 1126004372998078618) (lf 106993846205060452603936802) (lf 3178789)) (node (lf 1351717) (lf 1026937276495052932) (lf 136355080093864) (lf 3473751))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 5839167571) (lf 16443416757)) (node (node (lf 10537312403) (lf 138550545711156) (lf 10537312403) (lf 10537312403)) (lf 29140480991253) (lf 68725987057693) (lf 17249067261)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216607263) (lf 9003074085041039229124) (lf 3457327)) (node (lf 125905692565637) (lf 7047012421) (lf 7315497005) (lf 3228003)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 7315628109) (lf 1144045712696983726)) (node (node (lf 96217938927759) (lf 125354929586206) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 9003002017000365523092) (lf 1153058410315284712)) (node (node (lf 47832446984211) (lf 15301640259) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947542) (lf 9298167940976408625308) (lf 3449251)) (node (lf 1302559) (lf 1556656) (lf 9076870067985174806694) (lf 3211583))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 5302181903) (lf 811059)) (node (node (lf 936828446616682632) (lf 16643981347) (lf 936828446616682632) (lf 936828446616682632)) (lf 26941055115281) (lf 1761493) (lf 1711436586065690716)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119913) (lf 193520556802080) (lf 3277079)) (node (lf 999903581552459926) (lf 5704884293) (lf 66527500738601) (lf 3342667))) (node (node (node (lf 1140924423) (lf 98965710602256) (lf 1140924423) (lf 1140924423)) (lf 1044931881915957384) (lf 6510223437) (lf 1859763)) (node (node (lf 14161240211) (lf 139649252048936) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 1810525) (lf 1720444884832075838)) (node (node (lf 10404368998033204142098) (lf 15033262176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661785629) (lf 59930162520133) (lf 3375401)) (node (lf 55528894341157) (lf 6912925767) (lf 876643) (lf 3391835))) (node (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 5839151123) (lf 16712130743)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 105181121517887267174711324) (lf 141304224751841)) (node (node (lf 33537051025429) (lf 16643981419) (lf 33537051025429) (lf 33537051025429)) (lf 17114325179) (lf 9003074083391570215076) (lf 3424565)) (node (lf 1026915284316102788) (lf 1477237857751449608) (lf 139104127393965) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1794253) (lf 7449927759)) (node (node (lf 112711552966797) (lf 15771861020) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 8043744303020015894674) (lf 16577781943)) (node (node (lf 12147925125) (lf 12214689846) (lf 12147925125) (lf 12147925125)) (lf 99517816152213) (lf 139103053766813) (lf 3162371)) (node (node (lf 51131384602653) (lf 17047576702) (lf 51131384602653) (lf 51131384602653)) (lf 17114325167) (lf 13208337187768711561254) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 14832738501) (lf 7449944145)) (node (node (lf 927837190414786694) (lf 139648580960286) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 188022327394326) (lf 8523833435)) (node (node (lf 10256632915856606773254) (lf 1597547) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015642742935) (lf 140202699612319) (lf 3326223)) (node (lf 10551681742394114621454) (lf 2097328) (lf 57731273498665) (lf 3342663))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 89464347790445215167578120) (lf 14027448463) (lf 2007267)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 1843413) (lf 9445872513900345131228)) (node (node (lf 7896026205551422750854) (lf 139652204838996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8254890043) (lf 15101321425) (lf 3522845)) (node (lf 53328528793617) (lf 6778560517) (lf 8121032745) (lf 3424597))) (node (node (node (lf 9731907719) (lf 125353990062096) (lf 9731907719) (lf 9731907719)) (lf 1925293) (lf 6510223377) (lf 16712114389)) (node (node (lf 46732801122323) (lf 117659824472116) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 51133398294557) (lf 9445881521099734106334)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 13134568226422340206628) (lf 3522857)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 2056427) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1925327) (lf 7449731119)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 1531274456545771588) (lf 8121024568)) (node (node (lf 117108525670533) (lf 139650191573046) (lf 117108525670533) (lf 117108525670533)) (lf 1098977826827436180) (lf 139103053717709) (lf 3252619)) (node (lf 86322065875085) (lf 140200551866527) (lf 127008828350631) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487942) (lf 14832738445) (lf 1657385143260282928)) (node (node (lf 26940249612297) (lf 1597475) (lf 26940249612297) (lf 26940249612297)) (lf 12819226767) (lf 14967038151) (lf 16980598971)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 1107989974220161174) (lf 140202699514015) (lf 3522833)) (node (lf 105014032031895) (lf 680003) (lf 8121032807) (lf 3457353))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 16040845519) (lf 2023651)) (node (node (lf 82814444134824463330082835) (lf 123156577386536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879653521) (lf 6241869851) (lf 1139548161054703836)) (node (node (lf 10067542152) (lf 14362173526) (lf 10067542152) (lf 10067542152)) (lf 16845889723) (lf 17248821457) (lf 3211553)) (node (lf 319523) (lf 125908377182341) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 11342520453) (lf 138548129792016) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 123159329751184) (lf 16980549813)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 31339638579237) (lf 53332555767837) (lf 9445881518900173848766)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 34638307647519) (lf 130307766132901) (lf 3260715)) (node (lf 125905424130181) (lf 127008023044231) (lf 7315693613) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1679437) (lf 140203773452495)) (node (node (lf 9961593105864873598982) (lf 116558836432926) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468967) (lf 14832804051) (lf 17249018101)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 9298167940976811344076) (lf 3350935)) (node (lf 120956816408724) (lf 140200551768223) (lf 8781695141208057757862) (lf 3178813))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 5436465223) (lf 1007699)) (node (node (lf 97316511015053) (lf 15301640227) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 122609976533143) (lf 2072701)) (node (node (lf 12282159239) (lf 117661971955796) (lf 12282159239) (lf 12282159239)) (lf 31339772813353) (lf 1843297) (lf 3178773)) (node (lf 122608365592731) (lf 1728707) (lf 860261) (lf 3244363))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 1712209) (lf 2056403)) (node (node (lf 10403111059) (lf 15771959336) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 14967070875) (lf 1720444884832075838)) (node (node (lf 50029859676187) (lf 139652339056726) (lf 50029859676187) (lf 50029859676187)) (lf 33539064504349) (lf 15504023779) (lf 3227941)) (node (lf 29140078370853) (lf 1630279) (lf 136355080077480) (lf 3490135))) (node (node (node (lf 15944059559941) (lf 98966515908636) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 6107603027) (lf 17114800375)) (node (node (lf 12147925139) (lf 139650057355316) (lf 12147925139) (lf 12147925139)) (lf 33538930286613) (lf 68725718556749) (lf 141304358969569)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732696719070832476190) (lf 9003074085041039229092) (lf 3178801)) (node (lf 125906229436549) (lf 1477237857751449668) (lf 110016824868412175078228012) (lf 3309923)))) (node (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 1761367) (lf 2056315)) (node (node (lf 30238650327047) (lf 15302418532) (lf 30238650327047) (lf 30238650327047)) (lf 11437233557518980268054) (lf 123710025195679) (lf 3482023)) (node (lf 34636831121431) (lf 17181425840) (lf 1908841) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 31338833158153) (lf 7449731087) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 16912449571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703017) (lf 16711950551) (lf 1711436586065690684)) (node (node (lf 118209782145171) (lf 14227955796) (lf 118209782145171) (lf 118209782145171)) (lf 1405189058262908980) (lf 1585320401323032608) (lf 3277083)) (node (lf 999903581552459918) (lf 6778626117) (lf 7047258153) (lf 3359055))) (node (node (node (lf 2751537159) (lf 13087408144) (lf 2751537159) (lf 2751537159)) (lf 1044931881915941000) (lf 663629) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 53332555817045) (lf 141304358985967)) (node (node (lf 10404369013426501156891) (lf 15772418144) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570810925) (lf 55531981545509) (lf 3408169)) (node (lf 55528357404677) (lf 5839052807) (lf 1007723) (lf 3440987))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 14698586323) (lf 17114783975)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 139103322218715) (lf 17249050873)) (node (node (lf 51131384569883) (lf 16644923512) (lf 51131384569883) (lf 51131384569883)) (lf 12819292335) (lf 9003074085041038983332) (lf 3473717)) (node (lf 1026919682362613892) (lf 1477237857751433224) (lf 1067481769849749676) (lf 3424613))))) (node (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 1925325) (lf 7449927727)) (node (node (lf 918820095555379332) (lf 136349911810076) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218125) (lf 1744981) (lf 16577650871)) (node (node (lf 14295408773) (lf 15772074038) (lf 14295408773) (lf 14295408773)) (lf 99517749035156) (lf 139103322218701) (lf 3187075)) (node (node (lf 33537050976269) (lf 138555109113976) (lf 33537050976269) (lf 33537050976269)) (lf 17114325151) (lf 13208364209916567142438) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 15906480325) (lf 1657385143260479568)) (node (node (lf 927837191354318991) (lf 11274616867) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 14967038163) (lf 8523833403)) (node (node (lf 10256777031044682629126) (lf 1925315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 135802505322647) (lf 140202699579599) (lf 3375377)) (node (lf 10551816850933027127318) (lf 1597507) (lf 8121032807) (lf 3375433))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 89464347826474012186542088) (lf 14966972615) (lf 2007251)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 2040021) (lf 1153060609606975724)) (node (node (lf 1237141) (lf 123159664394326) (lf 1237141) (lf 1237141)) (lf 94905178124558541550665754) (lf 17248821471) (lf 3359007)) (node (lf 53328528777233) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 123709085573265) (lf 16712114357)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 68725718605853) (lf 9445881521099734106302)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 34638576148511) (lf 13134550210374361710628) (lf 3162411)) (node (lf 125905692598437) (lf 127008023109831) (lf 1941613) (lf 3408225)))) (node (node (node (node (lf 106662426886276) (lf 3539303) (lf 106662426886276) (lf 106662426886276)) (lf 56628540137479) (lf 1794243) (lf 69826438291535)) (node (node (lf 17043571204103) (lf 92369580261406) (lf 17043571204103) (lf 17043571204103)) (lf 4228259887) (lf 1531274456545771540) (lf 991288)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (lf 134152566636692) (lf 121510330736797) (lf 3260675)) (node (lf 121506572181645) (lf 105015642808479) (lf 131407143297191) (lf 3211577))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 15906480269) (lf 1657385142991847472)) (node (node (lf 82209907429028706310520840) (lf 14227767331) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040583343) (lf 16577716439) (lf 17114816731)) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (lf 1107986125593821334) (lf 9371954918371161194702) (lf 3358995)) (node (lf 122606218076311) (lf 811075) (lf 66527500754985) (lf 3490121))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 14966972559) (lf 2023635)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 12765696388745191374874) (lf 1153060609204256988)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 12550824091) (lf 1859683) (lf 3293473)) (node (lf 417827) (lf 954875284410613892) (lf 136355080093924) (lf 3408215))) (node (node (node (lf 11342585993) (lf 139647641436176) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 123159329734800) (lf 16443547861)) (node (node (lf 10182836931262867980292) (lf 15772057652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 31339638579221) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 981871590655615122) (lf 139653278580836) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672815) (lf 128108474179749) (lf 3309867)) (node (lf 99517413499013) (lf 963883583311200390) (lf 8389501005) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 6241755205) (lf 140203773452463)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 4228243471) (lf 14295916741) (lf 16712114409)) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3391749)) (node (lf 120956816408716) (lf 9371806279240076607646) (lf 9076843046387410583718) (lf 3277117))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 31338833174537) (lf 7449747535) (lf 1007667)) (node (node (lf 97316510998665) (lf 15435874339) (lf 97316510998665) (lf 97316510998665)) (lf 26941189333009) (lf 9076798001593970114710) (lf 68727732019261)) (node (node (lf 14429642887) (lf 123159530176596) (lf 14429642887) (lf 14429642887)) (lf 66524279136309) (lf 193520556802128) (lf 3227925)) (node (lf 855771350710796430) (lf 1859779) (lf 7047258153) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957412) (lf 6510223439) (lf 2056371)) (node (node (lf 12013723795) (lf 136350717116456) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 14698569883) (lf 210015244730430)) (node (node (lf 50029725442067) (lf 125359358771296) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860085) (lf 1053968771944571074) (lf 3211559)) (node (lf 29139809902597) (lf 5839118407) (lf 893035) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 3020201997) (lf 5704933395) (lf 16712130791)) (node (node (lf 14295408787) (lf 12214362166) (lf 14295408787) (lf 14295408787)) (lf 31339638464533) (lf 51132995575837) (lf 17249067257)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 12819325111) (lf 8707908163813707907236) (lf 3375413)) (node (lf 810742502202318980) (lf 1477224662940811272) (lf 139104127590605) (lf 3342691)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408241) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774343) (lf 14832771277) (lf 1144045712696787118)) (node (node (lf 96217938911367) (lf 15771877406) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 188022327492678) (lf 8523849851)) (node (node (lf 47830836371463) (lf 15435874371) (lf 47830836371463) (lf 47830836371463)) (lf 11437260579116744491030) (lf 123710025097375) (lf 3514795)) (node (lf 34636831121423) (lf 2097342) (lf 7047274597) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 31339370061833) (lf 12322920481182758518798) (lf 1666398938913718322)) (node (node (lf 936845489248256140) (lf 17046683683) (lf 936845489248256140) (lf 936845489248256140)) (lf 3288670225) (lf 1843415) (lf 1711436586065559612)) (node (node (lf 118208171532423) (lf 15772319828) (lf 118208171532423) (lf 118208171532423)) (lf 1405189058262908968) (lf 193520556703776) (lf 3293467)) (node (lf 999903581552427150) (lf 5167947781) (lf 991337) (lf 3490127))) (node (node (node (lf 1140924421) (lf 116557896908816) (lf 1140924421) (lf 1140924421)) (lf 10994736881380318609442) (lf 794705) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 68725987057755) (lf 141304358953199)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 59930430971973) (lf 3424553)) (node (lf 55528894275589) (lf 6912794631) (lf 1941739) (lf 3490139))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 14295916691) (lf 17114783959)) (node (node (lf 10537312389) (lf 123157516910646) (lf 10537312389) (lf 10537312389)) (lf 11363446580124630417428) (lf 123709890977949) (lf 17249050849)) (node (node (lf 33537319477269) (lf 16912449643) (lf 33537319477269) (lf 33537319477269)) (lf 12819292319) (lf 1892455) (lf 3506485)) (node (lf 1026919682631049348) (lf 12175328519692063703106) (lf 1135037413930401964) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c6c3db093d 0x3a4c7c11b0246 0xcc24c8c06500d6 0x1fa2194c3290ca2) (w 0x192418743319062 0xb741964307860e 0x26560f483069327 0x1a7c36b410b8216)) (q (w 0x12824ccc371132f 0xa0c0c8499b88e6 0x1aec31a848c933b 0x1c7441e87c7133f) (w 0x15a43fe87ff0e36 0x26862f483c10b6a 0x268e1bd838504d5 0x1fea4d2c6350dad))) (q (q (w 0x26a640f89a79076 0x1b2a4d5c4290111 0x1f32365c6cf0c86 0x26b63d386cf908e) (w 0x18ec18e49af894a 0x1c7c405878b0b0a 0x12943e987d50e3a 0x1c761ed85b10412)) (q (w 0x20e24d8c8470f05 0x26d63f389b39076 0x26e629d89b78d76 0x15de2bb86450af9) (w 0x97c1b782030631 0x1c343a9876b03c2 0x4382870b0e0e 0x1d4e15880a48afb)))) (q (q (q (w 0x26ee328865b0b25 0x26f636b86370635 0x1c6c38f884b0f16 0x12824dfc7d10faa) (w 0xb4c18d49c18c7a 0x1aa436249c38242 0x11cc24749c58cd6 0x3d4082800e938f)) (q (w 0x272e42388449393 0x1afc36b89cd906e 0x4bc00749cf8d3e 0x48425149d18252) (w 0x26fc25049d388e6 0xc2a4eac4730242 0x26cc40f49d78c82 0xb94171817293b3))) (q (q (w 0x199c336898693b7 0x1bf4380896093bb 0xde41c1826a93bf 0x278e2a8858093c3) (w 0x1d0e3f3883b0e85 0x279635486f30d91 0x1f344f3c8470f81 0x1bdc37e898a93d3)) (q (w 0x27b61c381b693d7 0x1f924f7c66d13c9 0x27ce42289f1908e 0x20a431f49f58a7e) (w 0x20c43bd48298e46 0x261c379898893ef 0x20943e949eb93d6 0x26c43bb49f99016))))) (q (q (q (q (w 0x27f631c856693f7 0x1f9c4ffc83b0f85 0x280e4f887cc9403 0x1fbc3f64a05893e) (w 0x2826343832c940f 0x1b4a3e2c8310f89 0x283624f8a0b8c6a 0x9aa507c6a90d8d)) (q (w 0x28460f181eb12d2 0x21ea092c7390249 0x9aa39cc8750212 0x268c4a24a13858e) (w 0xa4c18c4a15927e 0x10bc3664297852e 0x28663c18318942f 0x150250dc085032d))) (q (q (w 0x25520c4c1890e86 0x230233cc6750cf2 0x20723a1c8c90212 0x287e4028a1d908e) (w 0x2886333866111e5 0x288e47881091281 0x2502512c6570d8d 0x1ee2513c6610cd6)) (q (w 0xffc514c76f0fc6 0x19844784a2b84be 0x86c1974a2d8cda 0x28c6170830a945f) (w 0x10f45064a3381fa 0x78c183443b8876 0x283633686c8887b 0x1dc251ac3870745)))) (q (q (q (w 0xcb23b8c25f0e2a 0x86c1944a378d02 0x28ee19b868e9473 0x9aa51ec381073d) (w 0x40c4714a3f8d5a 0xcba39cc7390202 0xb741854a418c92 0x291613e826a9487)) (q (w 0x3a523c83b0ef1 0x1fbc3bf4a499256 0x124417f8a4b8f92 0x1ffc41287c6949b) (w 0x29462b38491149f 0xca2529ca010a81 0xe2c1354a55842a 0x295e52984928717))) (q (q (w 0x1a6a52cc7ef0f91 0x9aa52dc6750de2 0x29761c183790502 0x1fe452fc8471009) (w 0x298e35286d694c3 0x2996327865d065d 0x2112533c76f04bd 0x29a636a8a1d943a)) (q (w 0x972535c21f04b5 0x1282536c2c703c6 0x1f344228a6f934a 0xb0c12d4a718e46) (w 0x224e449800e94e7 0x29d60998137025a 0x29d448a89d1112d 0x29de343832e94eb)))))) (q (q (q (q (q (w 0x29e616e866d0615 0x29ee09a812b001d 0x20f253ec933121a 0x20c441e49f793ee) (w 0x2a0627986be94ff 0x2a0e1af86fd12a5 0xe6a4e6c9cd0d79 0x3a542c2a7053e)) (q (w 0x2512543c0ff01e6 0x20ec3ae4a898dee 0x1b445444a8b8ef2 0x2a3e21385fe951b) (w 0x111c548c4d50a5d 0xbf2549c1bf036e 0x20c43e84a958c7a 0x127c54cc84b152f))) (q (q (w 0x2a7641887aa9537 0x2a861fd8a9f8fd2 0x1aa43724aa38a7e 0x212c4188786954b) (w 0x2a9e36b83190f0f 0x2aa61b5837304bd 0x1dac555c82f0e15 0xa142ff4aad8002)) (q (w 0x972557c5730af2 0x2ac62ff8281050a 0x1d7a559c6b30cbd 0x1ed255ac8211062) (w 0x2aae1ff80011556 0x197c196834d0d65 0x26dc29b4ab785ca 0x1c6441c86be936f)))) (q (q (q (w 0x2aee4da86be9573 0x27c43c14abd8a82 0x27c616982fa8f07 0x1ea255fc82f0f69) (w 0xfd4560c7c31076 0x58c28284d89587 0x2b1e2fb8574958b 0x159a564c2d30631)) (q (w 0x27cc36b4acb83b2 0x1c4e38a8712959b 0x9742bc8281151d 0x158a38ac1eb0aea) (w 0x1fec2468a8f8c72 0x197a567c7190f86 0x281c29b4ad185c6 0x2b564cc8ad3909e))) (q (q (w 0x14dc35d86210da5 0x1c6c3f288371096 0x2b5e3e687d10e46 0x1fbc3ea4ad9893e) (w 0x28c256ec78b15b7 0x1a7436b4a3181f2 0x7641214adf86ca 0x2b8e171826a95c3)) (q (w 0x197a572c69f0d75 0x3ac2474ae78d56 0xdc45534ae989da 0x16f42b34aeb8d3e) (w 0x281429d4aed83b2 0x2bc6500853a95df 0x127a579c5e91201 0x117c2a04af588e6))))) (q (q (q (q (w 0x2be655d853a95ef 0x1a6c32184ad0dc9 0x2bee358826a895b 0x1eba57ecadd0639) (w 0x2bfe3b187af8fde 0x2c0616389e1073d 0x1232581c4650a7d 0x199c34d4b058782)) (q (w 0x2c263e2883c960f 0xee4585c6bb0926 0x2c362ba85790bce 0x1f2435f8635091d) (w 0x1dfc38d871f107a 0x1c2c000471b8ef6 0x1c8c50c470d8e1a 0x1c8e3318b0c8e3f))) (q (q (w 0x25243bdc6630ae5 0x252250cc5e70bd2 0x1c8e0e981d90e46 0x11cc24789e9093d) (w 0x2c460b081ba961f 0x2402589c3c111d1 0x106435d4b158782 0x88c571832c962f)) (q (w 0x2c6e16e83089633 0x1d7a58ec46110b5 0x9242a083318662 0x2c7e1a6865e8ebf) (w 0x9243b2c7210ec9 0x2c8e390878c9643 0x9aa592c2e1001d 0x170c1fd4b278432)))) (q (q (q (w 0x5840cb4b2988be 0x1c8639087809657 0x97a3c0c2cd0735 0x7c458d4aad955a) (w 0x9c21383ce965b 0x7ac38a85750af2 0x1c6c17e4b2f8cce 0xf0456184929663)) (q (w 0x2b0e4b785b508be 0x97a599c45f07e9 0x18ec18c476b8ed6 0x2cde584848e966b) (w 0x18d435d4b398d76 0x2cf631985629677 0x2c9259fc7b507fd 0x2d06187830b03d2))) (q (q (w 0x208a5a1c6350d7d 0x2d163f58823904a 0xfd25a3c5410c62 0xc2a5a4c3c10b6a) (w 0x20943d64b4b805e 0x36606c82e88f5b 0x6625a6cac10921 0x17e42ba4b4f80f2)) (q (w 0x2d4e31b86d696a3 0x1c1638387050001 0x123a383c15f0375 0x8a25aac88909da) (w 0x20943b04b57950a 0x2d6657e84a28ec3 0x12925adc3810dcd 0x179457d4b5d822a))))))) (q (q (q (q (q (q (w 0x28661dc8a1895f7 0x2d7e3bd83b90919 0xc725b0c6a90dcd 0xf342bc4b6385a6) (w 0x2d9e1c986ee96cb 0x2da60ec85bd048d 0x2fa5b5c15f0329 0x18dc35f4b6d80fa)) (q (w 0x1c643bc883905fa 0x1de61bf8a928e33 0x2dbe2528a030a7d 0x11aa5b8c15f01b9) (w 0x2dce05c80c100fe 0x2d5a5bac6fd11e5 0x1e9c5a4896d165e 0x250c57a87cd108e))) (q (q (w 0x1541d983d508be 0x254c521858d0b16 0x10345ba89c90dfa 0x1541d984c107de) (w 0x19dc34d84c71442 0x1212597ca210b16 0x26b45944b7581b6 0x2de637e869a96ef)) (q (w 0xfd44b683b9155d 0x117c2e187a71692 0x236457a87cd108e 0x1a6c37e894312a6) (w 0x211c3d38b3296f7 0x16f457a8b7d8f9a 0x254c46c896d0782 0x2dec33086631286)))) (q (q (q (w 0xecc1ea83ef0802 0x15a25bdc4c100aa 0x2ea5bfc7ef1002 0x16345bd4b8180d6) (w 0x2dee10e86770b16 0x10345c1c4c107dd 0x1541d984c716f6 0x2e4211846a96f7)) (q (w 0x211c3ad4b858182 0x27561b889d4970f 0x162c5c4c67716f1 0x2e360b181949717) (w 0x2a1c1e7802d0331 0x2ba44b68889155e 0x211c3d387c11692 0x2bd422f85150f9a))) (q (q (w 0x254c200840b08e6 0x131c4a184c107de 0x260429a83b307aa 0x294c5744b8f80aa) (w 0x2e3a529c47309da 0x2e2c597858d0b16 0x48454988a29717 0xcd43738b59022a)) (q (w 0x8a446c82a9054e 0xb4c02a83d50402 0x228a5c7c9531216 0xd941b883a31602) (w 0x20bc385898f063e 0x13a407683ff0f6a 0x1e2c246849109ba 0x1f5442387ef0f82))))) (q (q (q (q (w 0x1b944c58af50f9a 0xfbc1e08433088e 0xf5433b8201171e 0x14d42c780550766) (w 0x25fc49688bd0c86 0xb4c331896d1302 0x11cc5bd890b165e 0x1984332894312a6)) (q (w 0x2e2c34a84c11716 0xd7c0758b30931f 0x2cc606f848e965f 0x2dee34f8ad70949) (w 0x2e2e1af81c315f1 0x1de25c7c5e90d75 0x225c3bcc3ef0896 0x14d402a83b30982))) (q (q (w 0x1acc5ba865e9723 0x2a4c0dc834b01b2 0x102c2258b758766 0x13044a78b9387de) (w 0x1ad429a80550766 0xfba5cac48705d6 0x225c5ca8b97888e 0x2e5602a83b30982)) (q (w 0x13ac34f8ad715e9 0x2b5c5c88b9495af 0x1a542c683d50cee 0x13043bc4b91931e) (w 0x1541d984c7112a 0x13045c947798a6a 0xecc263893f112a 0x2e4e175853500aa)))) (q (q (q (w 0x111c02a83b31705 0x163433b87791726 0x2e444c786950d6a 0xba61748ab28ef3) (w 0x12140de887b02c2 0x14dc205844b09e6 0x265c1b2845f07de 0x211c41887e51096)) (q (w 0x24d425287cd0fa2 0x225409881330252 0x1ad402a83b307aa 0x197a559c11505d6) (w 0x2c7a5c1c351069e 0xba45c181bd0692 0x4c4174c129090a 0x102c2258ad7112e))) (q (q (w 0x131c55984c107de 0x1541d983d50cee 0xbac4c786b50b1a 0x2e5a1a4c7790d2a) (w 0x12d602a83b3096a 0x103444f813307dd 0xecc3bc84b50692 0x10341f7434980aa)) (q (w 0xb4c57544b58766 0x23f456b88fa8ef3 0x13ac22f8ad49567 0x1e3418f8121126a) (w 0x26641b888510f3e 0x8042638ab305a6 0x1e361a4898f07aa 0x1eac559c0591651)))))) (q (q (q (q (q (w 0x1fa45438831029a 0x2e2c29b811510f6 0x117c56b869f16f6 0x4541368b1895d7) (w 0x265c25283651552 0x1fbc423884f0f9a 0x1af258fc7ed0fca 0x97c5c8c5f106ba)) (q (w 0x1f8c1b9836b0ede 0x20dc42587b9132e 0x137c423883107fe 0x2dec3e687d109de) (w 0x243c49e869f094a 0x14fa5bdcad7115e 0x14da5c9c19d08be 0x1ed41ff84ef08b6))) (q (q (w 0x44000870b105e 0x11c423c8ab7001e 0x212c41887d1093e 0x1a7c35a8b930dae) (w 0x454457890f127a 0x2baa385c11f0232 0x1ee423c83ff09de 0x1dbc3e687e3093e)) (q (w 0x1c2c3f28b1f108e 0x243c45788c916f6 0x16341ea8ad7127a 0x87425a8349131e) (w 0xfbc219840b098e 0xecc34a86770f1a 0x28641fa434980aa 0x20c442087ab0d76)))) (q (q (q (w 0x14dc3f687e90fde 0x232c275845f0b86 0x8742638349126a 0x16342c583d50f1a) (w 0xd26260898f0d3e 0xba61d982e916e9 0x274c25aca030a6d 0x1c2c17488a48e17)) (q (w 0x14d41ea890d08be 0x13ac4c282eb0d6a 0x532174c955128a 0x1c2e06f811500b2) (w 0x1eac4e384a51652 0x211c41887c30f9a 0x1f9c3f287e91076 0x87446d845f0a6e))) (q (q (w 0x102c223844b05d2 0x1304275895507de 0x1a541a484c7128a 0x1541d983d50cee) (w 0x292174c98f0b1a 0x2b7425143498552 0x1bdc174476f863e 0x1e3626388e285d3)) (q (w 0x1bdc47a869f15b1 0x239447184eb08e6 0x1304174898f07aa 0x117c29b42e9898e) (w 0x13ac3f6c7e50f6b 0xc2c16e8b569433 0xecc02a89c91682 0x2522174c2e90cce))))) (q (q (q (q (w 0x2d244a44ab79342 0x1ea43e78af508be 0x1a7c35f88391076 0x2b0a41cc4eb07aa) (w 0x20e447a888b01d6 0xe5a561c3d509d6 0xe941cf834b1602 0x26da56cca87032a)) (q (w 0x117c2f4869f09e6 0x2b7649c894510f6 0x11cc587817f15dd 0x2bae275835f11ca) (w 0x2bac4458ad710f9 0x1b9456c8add1586 0x100420584470a2a 0x198c26083ef081a))) (q (q (w 0x2c1c263869b0c86 0xecc1ea86770452 0x14d42c7858b00aa 0x2b0e174898f0d6a) (w 0x2adc46582f90e45 0x1a7c41c8ad711ca 0x1c8e27584c107aa 0x25bc46d81d91341)) (q (w 0x1c8e275872311ea 0xae43698a1d0c51 0x18e424f48398c16 0x20c43fc87d10aca) (w 0x2ade422884b108e 0x4540988b7b1129 0x2adc36b8365065a 0x17a42de81d90d3e)))) (q (q (q (w 0x24d449c89451192 0x111c372872311c6 0x199c26083ef0866 0x1a6c32186490cc6) (w 0xf5433b821d098e 0x16342c580550766 0x1636174898f0b1e 0xe92391c4c11269)) (q (w 0x1634561898f853e 0x13244b142e985d2 0x190c5cb86e48b1b 0x16341d9869b095a) (w 0x163c2c5867700aa 0x1c044b144ad85d2 0x2cba2c5c4ad05d2 0x211c3fc4ab789f2))) (q (q (w 0x12b437b858a9587 0x162e098832c895b 0x1afa56cc63b0ac9 0x3ac27c89c71612) (w 0x4843b74aeb86be 0xaa40544b0186e2 0x2c7e13e81fa961f 0xbc0fd827d0749)) (q (w 0x29a43144b2f8616 0x160431986da94d3 0x2d5e27c89c69683 0x2dd6363856d0611) (w 0x1b1c1cf85f91345 0xb2c4d14b7b8d52 0xc225c9c39f074a 0xa04363865704fa)))))))) (q (q (q (q (q (q (q (w 0x2cbc0f889e0972b 0xfea5cbc309073e 0x180c3694b9988c6 0x2e7627c848e9737) (w 0x2e7e0a981551455 0x1b4c5d0ca1d0c5d 0xffc5148aa89747 0x2aa6418884a9453)) (q (w 0x19dc2e385550b2d 0x2e9e03e8198974b 0xff25d4c61704d5 0x29fc3fe4bab9582) (w 0xb745a58b1a94ff 0xf044fe84909697 0xe9413e8306975b 0x1afc34f8988975f))) (q (q (w 0x2e1c3e64bb18df2 0x266c4f4848e9767 0x2cde59b86be976b 0x128a5dbc69f09f2) (w 0xc225dcc58713f2 0x2eee13182df03f6 0x201a597cb2f0611 0x1541974bbd9076)) (q (w 0x13e44d04bbf80a6 0x2f060f8888712d6 0x2c6c067802f1491 0x187a5e1c2dd0616) (w 0xa0c0cc4bc58892 0x17a43018a68978f 0x28aa534c69f0b6e 0x16125e4c60f0c22)))) (q (q (q (w 0x26b41fc4bcb8c72 0x2f3e4188820979b 0x1b4a5e8c8090c52 0x20245e9c8311096) (w 0x1a7c1048bd58b0e 0x20743174bd78c06 0x2f465e8858297b3 0xf6c4e389e90945)) (q (w 0x17a45e84bdb88e6 0x15925e8c5510c06 0x20342c24a6194c2 0x1f563ea863b0fde) (w 0x201c1fc82370b09 0x2bb43fd883b0f52 0x1dba11bc5510782 0x1ff23b7c4a30faa))) (q (q (w 0x293c2b147d59062 0x2bb62f386c68ffb 0x2112554caa91011 0x1a7c5d149e793ce) (w 0x202e412880a9747 0x12425decbbd0f85 0x2f7e2398bdd9626 0x8b2402cb871009)) (q (w 0xcac196829f026a 0x243419a88f4970f 0x20c43e884a097c3 0x23c0488aac97c7) (w 0x69c0d4815302a2 0x213c36c408f8382 0x2f962f486bc8383 0x166a5f1cbe31095))))) (q (q (q (q (w 0x2fa63008be787aa 0x1f262f48b7f0f91 0x2dfe13582cb0749 0x2fae1008115065d) (w 0x1d6c3e882450942 0x211442588471062 0x2fbe30f859a97db 0x166a3ffc8250ffd)) (q (w 0x2f3c3d54bf180a6 0x118c1fe8631179f 0x8f41fe4bf380c6 0x20c43fd87ab0ad2) (w 0x18c440f88211076 0xe9416589e0847b 0x195c18547ab873e 0x37c5fac6c91043))) (q (q (w 0x2fde246849109b6 0x74c32b8aed0ad1 0xe92576c30f0616 0xddc1354bf98502) (w 0xd4a5fec1f117f7 0x2a644cd4bff82c2 0x1a041c0832a9533 0x8c01283069803)) (q (w 0x300e2f48bf28047 0x22c214842f0ae5 0x19342a680bb0ba6 0x8b45c3804d008e) (w 0x1a2a5c3c2cf05ba 0x89c5248c058b82 0x41407a81fb170e 0x2c6c185827d0202)))) (q (q (q (w 0x123a5c3c23105ba 0x13e4239899913ce 0x221c48489511142 0x37c4c389891446) (w 0x4040df8c0513cf 0x11c0a684bf0a8e 0x2e1c1148051009a 0xe6c1cf86ff0df2)) (q (w 0x2e1e1758231150a 0x25aa603c0bf00e1 0x11c1144c098af6 0x302e185814d05ba) (w 0x179c20280870511 0x1a7c0dc8b3902e6 0x26244f380c109f2 0xe642a68547130e))) (q (q (w 0x221c06f86ff0df2 0x288c25f895108e6 0xee41e08c08810f 0x1f0c41d87a907fa) (w 0x18c23184f9138e 0x1b1c43589870b86 0x21c1d282810596 0x196c16f830504d6)) (q (w 0x41406f897d0cae 0x221c1758a2301ea 0x21e25f89510202 0x136c27c86c9130d) (w 0x1f3442387c1138e 0x22841a681211336 0xe9413e89e104d6 0x7c44b5430592fa)))))) (q (q (q (q (q (w 0x279c27c89e11342 0xc1437f86f9130e 0x2424043830903a6 0xbac51180df12fa) (w 0x12fc4a88101110e 0x1bfc5348986860b 0x9f40f883a512d6 0x26241358a6992ea)) (q (w 0x2c6c1c08377044e 0x27240268047060a 0x24ac1b282311816 0x8a2182c2a712fa) (w 0x3026153832500a2 0x17942ef86c71301 0x2c6c1d2827d04d6 0x3036301893a9817))) (q (q (w 0x2e1c6048c050609 0x30144a843058462 0x2502604c4bf170f 0x13146048473180a) (w 0x9ac5348b1a9813 0xdf41bb836512fa 0x30144c44a69980a 0x2b0c3e64a6994d2)) (q (w 0xf6c1e084a30ace 0x7d44b58ac38aa2 0x25044ba8a490b62 0x4ac18681d3180a) (w 0xca408a8135028e 0x300460484c514d2 0xc2a534c30505ba 0x1a14607c32f028e)))) (q (q (q (w 0x29a618282dd14d2 0x30464be8339120d 0xb3c20980990175 0x17dc27e85490116) (w 0x13f61508a448133 0x15260908a991331 0x37c0808b9d110d 0x2840278bee948b)) (q (w 0x51c0a589c9010e 0x196c32883831256 0x2fbe02485969533 0x274400785d5029a) (w 0x2a6418781ef03e2 0x8c4328865b05c2 0x2f0254cc9e11256 0xc2c184810103a6))) (q (q (w 0x152445089e11532 0x1bfc37c89871312 0x2f0648484c51282 0xd3436480990d8d) (w 0xc241508b9509fa 0x29144c38b2f074a 0x266c3e688470f82 0x25045cb88a10242)) (q (w 0x4140808909098a 0x26649589c90296 0xe941508a99072d 0x2f04118809905be) (w 0x29c228859a8133 0xc2432d8087009e 0xe1c1c283a504fa 0x26433e8b931346))))) (q (q (q (q (w 0x24ac0a3814b1392 0xb7c27e40879782 0xe94185830f0133 0x30145e08087014f) (w 0x7d44e840879822 0xa8c4dd81bf0baa 0xb7c13e826b054a 0x22841cd830b061e)) (q (w 0x151c4c389890a92 0x8c41cf86ff0df2 0xc3e26289411256 0x2ba54cc09f037d) (w 0x118c39480b10306 0x1f0c435883b00c6 0x29145db808d012e 0x279c4c38989037e))) (q (q (w 0xe7c37f86f90a8e 0x4040a389c9110e 0x2504484830f01be 0x12fc26282eb1256) (w 0x302453480871822 0x2622043cc05060a 0x1bfc37c898717ae 0x2e545eb89868307)) (q (w 0xe1c4f08989074a 0xd943b781211142 0x16c41048183073e 0x30144ba890907b6) (w 0x30245348c11010e 0x302a043c4bf170e 0xdf41bb86b50dfe 0xc1626480868307)))) (q (q (q (w 0xc3e35d89d90c61 0x1ca618580231649 0x6644f3c4f9110d 0xc1c0e9802b1342) (w 0x29a6495814713a2 0x37c08089e71671 0x29a6534814c93cf 0x2c962468b090d75)) (q (w 0x3740af888709f2 0x279c53481491322 0x17a41e08bf310d6 0x11cc2a4896b1142) (w 0x254432386490ce2 0x12fc043854b1282 0x1a7c484892b098a 0x170c37c84c91312))) (q (q (w 0x27a44cd4b2f980a 0x191432d8308970f 0x2f0623183fc972f 0xe7c18381ef13c1) (w 0x302658f830697af 0x300c4354c13874a 0xc5eb81449807 0x8c40a38c13000a)) (q (w 0x18c5e04bd7897e 0x3056090899a9827 0x305445087ab1805 0x29143e1883b0f9e) (w 0x16f41e08bd7029a 0x2544338847312d6 0x131425f80871282 0x13244848b2f1822))))))) (q (q (q (q (q (q (w 0x191432d830c97af 0x305e15286e69807 0x30261d280231811 0xc3a389c7130001) (w 0x4845c34c198d3e 0xa042bd4b87938e 0x52c3388c089837 0x13241188bd7010e)) (q (w 0x18c1fe4b2f965e 0x30261b2839e97af 0x242a597cc05165d 0xc1433689dd0672) (w 0x1a7c4f34305965e 0x13f44c485e9060e 0xe7c1d2838106ee 0x138c5924b2f92fa))) (q (q (w 0x8f422c845d07fe 0x1be44c485e90d3e 0x25ac2de83c1165e 0x25044a8867108e6) (w 0x1ecc26284bf010e 0x24a419e878f106a 0xc4426482eb12f6 0x19045ad4087860a)) (q (w 0x3014043423d8c86 0x1bfc0c1839e810f 0xcba0c1c98713ba 0x30140c14b2f844e) (w 0x21e2648305010e 0x182422c881f0c4d 0x138c3fd83ff1076 0x17a44d0856909ea)))) (q (q (q (w 0xd645db43058782 0x290c06f8101110e 0x25ec182896b0ce2 0x97c0c184731252) (w 0x1be44c482b9057a 0x22ec4a08951074a 0x132426284bf12f6 0x1e3c41a87690f66)) (q (w 0x8e415a82eb067a 0x60e18880870482 0x60a182c2bf10bd 0x60e04382410d16) (w 0x11cc19ec3db0edd 0x1ece486894512aa 0x26423fdc5491141 0x13e4534888716d6))) (q (q (w 0x24ac2f489a113ce 0x27440fa83069323 0x534032872893a3 0x302394c67113a2) (w 0x1ca40a589c9012e 0x2284435899112d6 0x26242a482bf0d3e 0x1be42a5854d130e)) (q (w 0x254423983a50dfe 0x12fc49589091282 0x8e415a84c9098a 0x9043458183010e) (w 0xe441c54087810e 0x90627c86be8307 0xe2e33881f50619 0xcba394c2ab0655))))) (q (q (q (q (w 0x264616e8993054e 0x180c3178bcf07f5 0x15442c149c988c6 0x279e342899293a3) (w 0x29a600280030289 0xe3c19482a9037d 0x307614f832896b7 0x307e1ed85510b09)) (q (w 0x30861c086811325 0x2ee630183db1771 0xe6a611c2bf10d9 0x13405c4c25856a) (w 0x34c32f4c27808e 0x30a6028832a81a7 0x1242615caa90db1 0x20c440447c98f92))) (q (q (w 0x30b62398bb69013 0x25d2617c5550af5 0x3ac5ce4c318b36 0x30c61ea8c309867) (w 0x1d1c42387c1091d 0x142c44380eb011e 0x24a44bd86cb09b6 0x265a047c4731176)) (q (w 0x21ac047898717c6 0x9ac13682cb0502 0xe7c1b2837706fa 0x21c478897d074a) (w 0x4409888a1022a 0x11cc602892b14f6 0x1d1e51e8988811f 0x28a2047cc05011e)))) (q (q (q (w 0x13d427185f10c12 0x2ec435e89970da6 0x211c41888371096 0x24a44bd87cd0fa2) (w 0x1bfc4c3869f1176 0x45425086f91312 0x28a609888a108e6 0x2bc4cb819f0165)) (q (w 0x212c15f846300c6 0x211c418886b0e4e 0x1f343e8807300f2 0x2a1c2a5899b0332) (w 0x2624514835f110e 0x23c37f86f9130e 0x4d408a808711e2 0x4c4450892b14f6))) (q (q (w 0x13144a04073980a 0x1ce6028073011f 0x2be1be8c1d0745 0x25aa0cfc4731769) (w 0x19a461747278aaa 0xee41e0897512d6 0x1ea41fd83fd07b6 0x3ac4e387c31076)) (q (w 0x1b2c26d850b110e 0x154c176863e8f87 0x1f8c32487f517da 0x42aa87110af6) (w 0xf041e1811912d6 0xff425083dd0772 0x1e9c41587d107f6 0x25d4423883b1062)))))) (q (q (q (q (q (w 0x180c42288491096 0x261c34f8ba30dae 0x18c23184730f86 0x21ac26289410b86) (w 0x228413582cb0502 0xd941bf837709fa 0x25ec1d2839f056a 0x2bc45d892912fa)) (q (w 0x301404388f100e6 0x25d2176cc050e8e 0x2a1c5d182270c06 0x9fc435819908c6) (w 0xb8c542826b0596 0x309419683290736 0x1d1e2e1892b12fa 0x664010807d00e1))) (q (q (w 0x6523e1ca87029a 0x102c02b81750296 0x196c2cd861f08a2 0x1f0c0048227065e) (w 0x127c1ea83db12ea 0x9ac42588310fa2 0xd941bb837d0dae 0x25f4118819b0e8e)) (q (w 0x1bfc4c3869f1256 0x11cc2a586f91312 0x9aa3a3c4c51282 0xaa40b0804d0f86) (w 0xdfc0df81bb0652 0x2bac44387471142 0x13142a585471282 0x1be44c389890d3e)))) (q (q (q (w 0x8c403982ed0dfe 0x21c478892b12fa 0x26b41fd4073980a 0x1d1e0318b9885db) (w 0xca2193c327073d 0xa042ba47c386fe 0xddc2e9826b09fa 0xc9c05783a5073e)) (q (w 0x1934320897d0462 0x2f4c3e843278d0a 0x2f523e6c1150946 0x1f464ba83290402) (w 0x1f441b28a9b0da9 0x261c34f86030f9a 0x8dc4b583270dfe 0x25042d883db08e6))) (q (q (w 0x1a144c48975098a 0x21c47880730d02 0x12fc4a84073980a 0x1d2a039cc0500e6) (w 0x27344cb42378f3e 0x1d2e34f85e9064f 0x2372039c4c900e5 0x24223e6c8f10672)) (q (w 0x1f343e8c33b066a 0x21c03984c90f9b 0xffc55f87a280e7 0x228c090890a810f) (w 0x2116329857a9063 0x2bec135838d0dd1 0x195c2ef86c69257 0x29e1cf830b014e))))) (q (q (q (q (w 0x1bae375864b0dd9 0x1bb644e81211205 0x26b65ca8a3f0d91 0x7ea4e6c3c112d9) (w 0x1d4a514c02b0506 0xb44d5475388a2 0x29ee0268b0e9357 0x1aca1a4c04d0691)) (q (w 0x178430e46b38bca 0x186e2f0861a8c3b 0x155a1f8c3b307e1 0xecc1f74557876e) (w 0x12161da848487df 0xf421e7c3b1079d 0xec41e943d18762 0x187e2f0861e87a7))) (q (q (w 0x17fa2fec5df0bf9 0x199c58d45ff8bbe 0x2afe33d8992950f 0x2c1a06cc34f01b1) (w 0x17845e2434f8cf6 0x2e66080830a961f 0x275a2fac5d70be9 0x73410949d78ca2)) (q (w 0x8460e682108427 0xf921e3c3a9078d 0x176430943e58756 0x154e2ed85528c27) (w 0x2b1a0f0c1cb03c1 0x19a45a84ac78cd2 0x162e33d858a96a3 0x307a5b2c66f16c9)))) (q (q (q (w 0x1a1458c4bb18b46 0x2ac62ef8ab09633 0x2e2a5dac59f17a1 0xafc5f94b8b89e6) (w 0x2ee62d48bb8978b 0x1c525e4c5d91791 0x19a45bd47158cce 0x27262d489c896f7)) (q (w 0x2bb25e8c66d17ed 0x72c2be4aed8cda 0x1c4638880008afb 0x2384c7090001) (w 0x1c5c00f40018e1e 0x1c3e39780cc803f 0x33238bc7310199 0x1d9c12f40cd8e66))) (q (q (w 0x1cc63b4825e8e5f 0xa7212fc76d04bd 0x1e441a3429d8ee6 0xd1e3c983468e67) (w 0xffa3b3c7b707fd 0x1eec1ff47698f72 0x1db63de843e87ff 0x133a21fc7bf087d)) (q (w 0x1f6c26747738fb2 0x1e4e3ef84ce8f23 0x154a267c7dd099d 0x1fdc2a947b78fe6) (w 0x154e3fa85528f73 0x18fa3ddc82b0c7d 0x211c387463f905a 0x1cce42387328e1f))))))))) (q (q (q (q (q (q (q (q (w 0x1dca3b6c8470ed9 0x20ec00f4773908e 0x1c5e41d8716803f 0x1e421a3c83b068d) (w 0x20ec3dd47919076 0xa76412829c8f77 0x1d22395c7ef0e55 0x1fbc21f47498fde)) (q (w 0x1e4e3f78792887f 0x1cb23a2c79f0e89 0x1e7c066472d8f3e 0x1cbe419872e819b) (w 0x1cc2384c8350e11 0x20bc39b4731906a 0x1d5641787548e6f 0x1eda3cfc82f0f45))) (q (q (w 0x205c00047a3905e 0x97e40b825e8003 0x1cfa3b3c8170ecd 0x1f8c3a7473f8fc6) (w 0x1c463f187108e9f 0x1c923b4c7e30ed1 0x1e743a047258f3a 0x1e663ce87988e83)) (q (w 0x3a3a8c79d0ea1 0x1024007479d924e 0xed61da800e8813 0x3a1d8c3b1001d) (w 0x249400747b7915a 0xe9e1d3800e8f7b 0x3a1d9c3b3001d 0x100c00743b7876e)))) (q (q (q (w 0x103e207800e8807 0x3a3dfc8c7001d 0x244400747d9923a 0x1f76497800e8fb7) (w 0x3a3efc933001d 0x23e400747e3922a 0x1fce490800e8fdf 0x3a3fac919001d)) (q (w 0x217400747f791c2 0x3e43c800e902f 0x104a006c00d0825 0x2c2094007800e) (w 0x104e3338b4a8017 0x154a3dcc1d10f71 0x7443d1455383a2 0x20963368b948f47))) (q (q (w 0x1a2a415cb190651 0x170c5e2482d8b5a 0x1c562e68714905f 0x2b0a419c6f316f5) (w 0x7642b448358b46 0x2c0068a489077 0xec2423c97d000e 0x292242ec1350256)) (q (w 0xbea43cc1350256 0x20f439087d515b2 0x16dc2f486bd1086 0x1a142cb48ad83b2) (w 0x2c8c18d48c7843a 0x1a3247cc85111c3 0x60c51b4911866e 0x24661ed88ea922b))))) (q (q (q (q (w 0x129423d83dd0e19 0x180c475491d8942 0x24961e0896e9243 0x2402493c1e90619) (w 0x16e44b7492f8b66 0x4d409587be9267 0x4d409587f69587 0x2c662df868a95b3)) (q (w 0x18cc3be87ff0ac9 0x7642db88ad05f6 0xb2c5fd4b4b8bd2 0x2dee1d2839f058a) (w 0x22b645686371695 0xc2204ac7250129 0x2eec16f8725805e 0x2094150826b1697))) (q (q (w 0x2e5605383a5073e 0x2eee1838a290331 0x26cc2b286330d75 0x11d45554bc5934e) (w 0x117c1fe4aab88ee 0xc1c0e9856697a7 0x124c24680df0c72 0x2fb614285fc97ab)) (q (w 0x2fce4ff89a717a9 0xc245fbc42b17d9 0x192c32886c70d92 0x1b241408a3e983b) (w 0x1aa43744a3f8d96 0x2e563368b94983f 0xc2c017828503f5 0x1b2c36486570612)))) (q (q (q (w 0xb7c5a5830a985f 0xb2c162826a9697 0x32e065815a986b 0x90a0adc20913a1) (w 0x2b1261bc1cd0396 0x2b1635585230902 0x30e64be8c3510d5 0x204e3b488130be9)) (q (w 0x137453189f30a75 0x30f61bf832c9877 0x228434382dd0282 0x37c2484c3f9212) (w 0x16dc4b54c4193fe 0x19fc60f4c438b82 0x272c4d2848e988b 0x14ec3f387e513fe))) (q (q (w 0x31262908846988f 0x19fc5b08c45089a 0x14ac1c38c449897 0xdc436c4c458de6) (w 0x313e21586c8989b 0x312e3548a0f1896 0x1b242158501108d 0x211a628c6a9141e)) (q (w 0xc72291c5290a46 0x2c3ef4c53840e 0x189a62ac985000e 0x180c2c04c578bce) (w 0x2e262dc55118b3 0xdac36b4c5d80fa 0x7442b288b498bf 0x5d40cb4c618396)))))) (q (q (q (q (q (w 0x2c8c4e589bc98c7 0x158a4dec7f10fca 0x246c4968c658bd2 0x2f92633c3a9075e) (w 0x1e541b04c698d3e 0xe6c1c0870286c3 0xd941d04c6b874a 0x10a401683d098db)) (q (w 0x31c62ee86ba98df 0xd64639c6a30d7d 0x31d633f86ee86b3 0x31de14782910da9) (w 0x31e61d683a90919 0x31ee14782910db1 0x159263ec6f3141d 0xa3c18c4c7f8bb6))) (q (q (w 0x31c62eb8c709903 0x1612641cb3d0d75 0xa344e84c85807e 0xf46424c878522) (w 0x262c29588a2990b 0x322e2a885629913 0x32362ee85d90da5 0x31fa647c5e70d89)) (q (w 0x2cf435e4c7f8bae 0x324622b83fa967b 0x1f62649c0330761 0x3256003800d0016) (w 0x92264bc6871325 0xd9436b4c998ec2 0x175c2ed85629937 0x327e35386d4993b)))) (q (q (q (w 0x1f8a650cb4b04d5 0x253c00680070016 0x2a7e54f83fc9947 0x194c3774ca58a7e) (w 0x2a865508540994f 0x1b62654c4750919 0x14144234cab9396 0x1ab43664cad8a26)) (q (w 0x32c64e586d6995f 0x299a659ca7f0ac5 0x104c0fd4cb586de 0x32c265bc6671636) (w 0x120c25b4cb18d3a 0x32ee34f8af89973 0x1d6a65ecb23101d 0x3462a471f8e3e))) (q (q (w 0x32ac3f24c55930a 0x32fe3788a0e9957 0x1bba660c5e90c61 0x1b944c24cc38892) (w 0x1b1a662c5e10bca 0x14da5fbc65717ee 0x17a45674a9f953e 0x4440074acf89d6)) (q (w 0x1a7c4db4111821e 0x25a43d58864998f 0x3f607e81109993 0x165c2c882ab0451) (w 0x332e50084928223 0x9222abc5e30aad 0x28042474ccd8662 0x1c941854ccf8a76))))) (q (q (q (q (w 0x3346157861c8e4b 0x1b4a669cc4f197d 0x1b4a66ac53b13e6 0x1fc0cc4cd78d3e) (w 0x336e04b80b899b3 0x187a66ec9f3132d 0x13ac4d044438886 0xf4621383d099bf)) (q (w 0x10de21b84350b01 0x33861d583a907e9 0x164a671c2150655 0x1b442c884ad895a) (w 0x3540ba4ce58cea 0x266c36787ec99cf 0x146c20285188fdb 0x146e084830a8a33))) (q (q (w 0xbac27687430615 0x19043288b9910e6 0x80408a832899d3 0x10b40c7808a99d7) (w 0x2ec060827f0052 0xa8441282ce8117 0x2ebc4d1418f874a 0x19b40534baf8df2)) (q (w 0x235a677c6ff19db 0x33ce2648cf19632 0x273a67ac685165d 0xf6c4e44cf789b6) (w 0x2fbe0238bee9393 0x128267cc6350941 0x233a67dc53b1406 0x1a7c5c54cfd8b66)))) (q (q (q (w 0x13cc1af89ce9717 0x34063798a3c99ff 0x154155858f0459 0x34163798b609a07) (w 0x33ea683c4ed033d 0x2cfa684c8cb08e6 0x1b3c4c64d0b87ae 0xc4e18986d69a1b)) (q (w 0x343e36789cb0942 0x344635f82f5091d 0x1a7c68788370f82 0x1b1a689c47309d6) (w 0x29761d2839f14ba 0x14da68ac4650c61 0x1efa42cc85908c2 0xf642c04d1780d6))) (q (q (w 0x180c36c4d198c0a 0x18bc5a285409a37 0xcc2b781fa9a3b 0x165c41688d08adf) (w 0x1a2a68fc05300a2 0x11942a04d218b66 0x17e43664d23838e 0x51c5a78ac29a4b)) (q (w 0x235461a82e3065a 0xa043664d278736 0x34ae32b82cf1a53 0x1bf43308a3f0749) (w 0x23541be8b1911ae 0x2dc561814c9a5b 0x66413f82cf00f2 0x349c695832c816f))))))) (q (q (q (q (q (q (w 0x51c08184cb0d0e 0xe7c37e839b016e 0x5d423e849a816f 0x6640ca802d0996) (w 0x4ac56181390262 0x99c5428329028e 0x2de1cf86fd016e 0x19ac19681390995)) (q (w 0x1bf405b86410c92 0x33c205bcd2d073e 0x349e1cf8ac38dfa 0x1cc4695c6a70dad) (w 0x182c58c833f0f1e 0x14dc3f289cb0db2 0xe0413588db04da 0x349c1b2837d06ee))) (q (q (w 0x229c46a80b709b6 0x233422f831111a6 0x1bf460540b799e6 0x2ba446b88c1145a) (w 0xdf41bb86b51632 0x272c4d287e713fe 0x117c0e1853f0fca 0x236c1b2837f111e)) (q (w 0x131c678433f8702 0xcfe19f88c90f1f 0xe6a50fca1f0b0d 0x51c4c94c0b8596) (w 0x1f9c29b4d2794f2 0x2ba4697c9ff1a5b 0x232c2398d271182 0x2c6446b84c10cf6)))) (q (q (q (w 0xcfc3c788c909da 0x233422f80b710e6 0x2b9446d40b799e6 0x1a6c2b986f70bce) (w 0x233c33185c70aaa 0x26341dc83c111a2 0x27fc4d986cf091a 0x13ac29b87e70fca)) (q (w 0x1bdc51e433f88e6 0x232c19f88c88f1f 0x130433d84c715cb 0x117c05b88d919e2) (w 0xc2a05bccf3119a 0x2f2c4c64d278ce6 0x34c637b839e9797 0xcfa699c6770d35))) (q (q (w 0x3ac0cf433f88be 0x34de26088ca9a6b 0x1304263867515c9 0x34e637b8cf095cb) (w 0x223c69dc387073d 0x232c46487ed0242 0x2c6446b84c1098e 0x233405b88c31a72)) (q (w 0x1eac42c47ed99e6 0x1524687888f0fca 0x33cc46688d50d3e 0x1fb446d80b71186) (w 0x232c26388c908e6 0x70c68448598982 0x223c080812110e6 0x232c46a87ab014e))))) (q (q (q (q (w 0x29c0c7839e814f 0x199c464885911b2 0x2dc46184c1098e 0x29e6788cf3119a) (w 0x1a4c465833f1191 0x1c0c0c7c4c1098e 0x1fb40538ac311b2 0x532053ccf3119a)) (q (w 0x15bc4d580651a3e 0x1974170849b0f7e 0xa0c015830b0cb6 0x1d0c0cc8673060e) (w 0x13ac43988d71192 0x136c17584f3031e 0x15c41e8418f99d2 0x1974366849b0066))) (q (q (w 0xc1c19fc30b0cae 0x19b417588c90e86 0x63c56188d887a3 0x13b45cc8872831f) (w 0x19b436483d10cae 0x2641d243d189b6 0x19cc183830b073e 0x236427588c90e86)) (q (w 0xbac053818f07a2 0x26667988cd11aa 0x344c46d845f15c9 0x13044658cf3119a) (w 0xcdc46b84c71192 0x2dc46180991182 0x1a7456986d6814f 0xa0465f86c711b6)))) (q (q (q (w 0x198451f84db04d6 0x14da0c7c8d50dfa 0x12d425043d18fca 0x63c1bc888f0242) (w 0xd941508a3f09b6 0x198422f839f074a 0x11cc05388d90dfa 0x130426388cb1192)) (q (w 0x264460833711ae 0x233446a80b71186 0xba42c9409999e6 0x2b6c0e040a78b22) (w 0x53205bc98d0c06 0x1dea0c7c0ff00d6 0x179c0e0c5c70aaa 0x15c615787288adf))) (q (q (w 0x2afa394c2271749 0x1d0e16e867b1852 0x12923bdc44d0c39 0x14411647ed87b6) (w 0x21ce28889e490b3 0x29a447cacd0a75 0x2b0e33b85c70aaa 0x2b3633b85c70d35)) (q (w 0xe72572c6090da5 0x10ec3b64c298502 0x272c367860907ae 0x33a64fc85808877) (w 0x189a679cc350749 0xf045284a1d943a 0x343e61a839a9a13 0x2f12689c6f70dd1)))))) (q (q (q (q (q (w 0xddc27e4d1f83a6 0x1e9c1fd4d399636 0x5f60be81a69a7b 0x124a69fc7fd0921) (w 0x6bc0c94d418782 0x7340e78318835f 0x35162d9891a9a87 0x13f26a3cd211235)) (q (w 0x35261d2839f0696 0x31e26a5c5550cbd 0xb846494c7989d6 0x324e24d83070616) (w 0x24b26a6c6011585 0x292c17e4d4f8dfa 0x1bac15881be9497 0x7145814d51870a))) (q (q (w 0x355651d88de9aa7 0x4846abc1c319f5 0x356e0f583069ab3 0x1b326a4cd49060d) (w 0x283a6aec66b0a22 0x1f5a6afc5f90cd2 0x17dc36648e191c2 0x358e39088029ac3)) (q (w 0xbf26b2c6fd073d 0x35a64148d678eee 0x5326b5c4c11225 0x199c1854d6d80de) (w 0x35c626489289adf 0x35ce1d483ab1665 0x187a3a4c7490f15 0x165c2c88225089a)))) (q (q (q (w 0x35de09f84b69aeb 0x2b1e56383cf0af1 0x26a62b189a90c4d 0x24b457a89e918f1) (w 0xeac3328661121e 0x1b9466886e88ccb 0x2e6c34f8d4e8dcb 0x31e6034825a93d3)) (q (w 0xe6a668c3e9096d 0x17143484d4f93c2 0x35e6034814c8d23 0xc6a6bdc10919d9) (w 0x1eea3a4c1a70e92 0xb4c17e4d7d85a6 0x1a4619c86909aff 0x17fa6c0c59d0d15))) (q (q (w 0x15542bc4d83850e 0x361e16683a49b0b 0x21ca6c4ca4b0921 0x16a462c48738cd6) (w 0x19d433b8931123e 0x35c262cc3af0756 0x35cc48b4d719632 0x35ce3d6859d1ae2)) (q (w 0xeac260849f1225 0x35ce6b987d3075a 0x35cc52f8c590d35 0x16a4699891e98b3) (w 0x117c62c87a719c2 0x31666b98d71122e 0x316426086651225 0x319a332cd71122e))))) (q (q (q (q (w 0x1804561891b0b6a 0x213c4f486d3123e 0x127c3e78adb134e 0x35c448b83ad0756) (w 0x24b437b89310d3e 0x19966b586650dfa 0xe9a498c9f50db1 0x6524f4c06900da)) (q (w 0x356c6a249f58202 0x96262cc6651252 0x169c0f5891f043e 0x4144f483a71a8e) (w 0x1674332892901ea 0x1a444624c5998b2 0x23dc332892918b2 0x1994345892898b3))) (q (q (w 0x24a447b8d5518b2 0xb8c27e48f78cca 0x96412d832f0652 0x171448f88c5043a) (w 0x248e47b89230b5a 0x8744f482e5065d 0x16b42e2891f118a 0x1a1448f49e991ee)) (q (w 0x319e10e825898b3 0x16b4462891f03da 0xe9c0a488f70b8a 0x1a2c47b81350256) (w 0x1bdc34d43a79b02 0x247e4f48922918b 0x24a2491c6cf093d 0x136c64749e99a42)))) (q (q (q (w 0xbcc3dd4c8f8ac6 0x35161c0832899c3 0x14ca6a3c21d065d 0x196c1974533880a) (w 0x16b462c891e9aab 0x29e248fc8f70b3a 0x30a45074c598212 0xeb41d5849e9ad7)) (q (w 0x24a448f868a9ae3 0x199449483a70cca 0xb74338830c874f 0x7ac07a830c923f) (w 0x19944f4430d8ce2 0x3721d3c3a71236 0x1a045b3466582ce 0x5ae0b583529237))) (q (q (w 0xc7248fc1eb123d 0x343ed49e99382 0x2d9e49f800b000e 0x35ce07a81050fb5) (w 0x362e07980ff0fb5 0x64e284807f0325 0xc226c6c2a50c3d 0x284a6c7c1eb05be)) (q (w 0x1a141954a138586 0x2ba40e18af09b23 0x19f42c84af189da 0xf6c11a83f89b27) (w 0x1a145684d959762 0xda41b78a2a95a3 0x13ac34f89b89b2f 0x366601981f69373)))))))) (q (q (q (q (q (q (q (w 0x33526cdc555118d 0x36762758cd58d3e 0x9aa68cc5a91a31 0x3b43894caf995e) (w 0xd2c0b94d9f81ca 0xc6c59187ca9b43 0x36866d081b89b47 0x2a02676c6fd19d9)) (q (w 0x1afa540c69f06be 0x113c25b4da586ba 0x366a052c0a507ce 0x194c3634d9b8b92) (w 0x314c0f04da78c8a 0x1dac38887550246 0x9e436041e194ce 0xac4228861c84f3))) (q (q (w 0xd7413c82fa8eab 0xe7a13cc9b3148e 0x266a6d4c3810df2 0x270c090878b15b6) (w 0x36b66048d429b57 0x11cc275882907a1 0x131c45888af08be 0x1a7c0e881cf0982)) (q (w 0x22fc45983d1917a 0x36be37b87010dfa 0x1684453891f1169 0x11cc41a45a18b5e) (w 0x2ec44fc84a4906b 0xf542524db187b6 0xe2e082838a9b67 0xb7409a812b0f6e)))) (q (q (q (w 0x33c09a87b69b6b 0x104c33382dd0616 0x155c1a680d29b6f 0x86c10e826b0f6e) (w 0x199c16e88b903c6 0x1bf41d240d38cf6 0xcbc0698ca104fa 0xc2c209867b1b6e)) (q (w 0x199c45c837d0612 0xdf41848bfd05ba 0x34e33382dd1172 0x34c55f814714f1) (w 0x155e22f8aa081a7 0x22da55fc37d19c5 0x14dc2e387e51a1a 0x11cc4d0845f116a))) (q (q (w 0x130445788b109d6 0x22f40e5834f098e 0xf6c2c24bfd81a6 0x36de0e881cd19c7) (w 0x171c45a85e90ac9 0x297c6dccdb7116e 0x1bdc5fe4dbb934e 0x36f626488b297fb)) (q (w 0x34c1e84bfd97fa 0x13244598bfd117e 0x318453f86ba81a7 0x160a5fec8b50bd2) (w 0x17a46304dbf8c06 0x360445d4dc1916a 0x50c5174d8181a6 0x370e1e08566945f))))) (q (q (q (q (w 0x22ea6e2c1d10396 0x4d41974dc78d16 0x4ac3db4dc98436 0x34e412d4dcb826a) (w 0x1edc10d80690652 0x360445c80f5020a 0x16843454d818c82 0x22dc06988bb1b02)) (q (w 0x41449345a18d0a 0xb7432085a11b96 0x372c08289948b43 0x360632380dc924f) (w 0x22e418381e317f5 0x168449389931322 0x3d408287b697f7 0xcbc10d8bfb1b9b))) (q (q (w 0x168616e85a1124e 0x1a14111837d0655 0xcbc1138dcc924f 0x1a143388db51486) (w 0x16bc2dd88b7116a 0x229c06988bb05ba 0x34c45d868b0b42 0x13b40e18c4681a7)) (q (w 0x282e50584a08b43 0x2fee0e881cd1b7d 0x141e28385fd0d8d 0x284c4d6834d1b1e) (w 0xe941cf88250586 0x34c34888aa869b 0x1a441a688a68d23 0x132445d866d1172)))) (q (q (q (w 0x131c457434d8dfe 0x20343d78b490d23 0x22dc5d883db08be 0x7342e685cb116a) (w 0x1304458834d1166 0x202c2d48db6869b 0x22bc1ed8af50fa6 0x2c1c33b84c7116e)) (q (w 0xd3626088b1069a 0xe941cf882513c1 0xa9465049ad9172 0x1aa433a86e71066) (w 0xdc41ce88bf104a 0x223433688b906ca 0xd3406988ab135a 0x2b6c4cd8690869b))) (q (q (w 0x4841a6831f0f16 0x73c0e689ad111a 0x22c21a6c0d31156 0xd361a689ad8982) (w 0x22ea650c68f1175 0x1a2c1a68db58b7e 0x1bf41a6c34d1176 0x2c0e0e38b029b7f)) (q (w 0x371a6e6c1e304ad 0x1bf46da4dbf9b7e 0x160a1a6cdbf069a 0x1e1c36a4c2b9856) (w 0x36fe3ae8c369b6b 0x12da6e7c427079d 0x22d26e8c6ef0caa 0x72c2e689a19342)))))) (q (q (q (q (q (w 0x1a6a6eac4eb1ba7 0x1eea37ac6750dea 0x375e0e881cf08e6 0xd946ecc6990745) (w 0x202c6dc4d439a86 0x72c3c28789134e 0x271a6dcc59d03a2 0x30dc275875d13fe)) (q (w 0x131c06f82b5115e 0xd3445e814d1a86 0x4542ce84c91166 0x22ac0e781cd063a) (w 0x34e26088b101a6 0x91c3ae8dbb0eb5 0x7346dc80d300b2 0xd3445e81d10396))) (q (q (w 0x34e2ce84c11162 0xf6c40687af1651 0xf043484dbb9b6e 0x207c318823f07fa) (w 0x159440089a70f5e 0x16740e881cb0bd2 0x34c22f834d117a 0x2e4a6edc4c91166)) (q (w 0x18bc30188bf0dee 0x18c11f881d10ae 0x22dc6db8dbb14be 0x117c6ed88b50b8e) (w 0x130445888b901a6 0x34e2ce84c91166 0x22dc2f48a611b6d 0x229c2e685cb116a)))) (q (q (q (w 0x7440e5859d01a6 0x1304458834d117a 0x8fe34f8b9a81a7 0x19d433b88bf116e) (w 0x2e6c6a688b690af 0x1bdc58348b18da6 0x22cc1a683d094c3 0x19d4530434d8992)) (q (w 0x34c1a688bf07a3 0xd3627589c681a7 0x371a530c4eb0f69 0x34c45d85bf01a6) (w 0x15e42138ab081a7 0x348445a4dbb8aea 0x363e3388d8e9b8f 0x22ea6edc82d1175))) (q (q (w 0x22bc2638ddd9632 0x377e22483ee915f 0x4d46bc4de18b26 0x16742e68dc09af3) (w 0x379615a8c369bc7 0x9726f3cde1118d 0x1edc135806d03ca 0xb8c10d82151426)) (q (w 0x22e451b832905ca 0x87c1f747b78702 0xe044cb88be9bd3 0x212442b4deb86ca) (w 0x19d445f869f0f76 0x22bc23981d1039e 0x14dc3128bfc90af 0x1f9c34f8cd71162))))) (q (q (q (q (w 0x189645784eb1092 0x1bdc34d86631341 0x13ac31288b1917e 0x22bc0e584c91166) (w 0x13ac34f88b09343 0x13244d088b31bae 0x215e42b88af0396 0x203c3b28de51a85)) (q (w 0x171c19a88b71b6e 0x337c6ea88b5114e 0x215c2ce84c91166 0x22bc06988a90396) (w 0x2ff651d88ba9163 0x22c606988a91162 0x31843318db90d35 0x73c17d8daf0d6e))) (q (q (w 0x291c06988a90396 0x22fc33a8785134e 0x198c6e041cb8d3e 0x229c6f186f70d36) (w 0x22ec33a81cb066a 0x269c06988a91222 0x1e146eb869f117e 0x215a0e5c8af1162)) (q (w 0x22a45fe81cb0b3a 0xb8c19541cb81a6 0x215e08a899a8d6f 0x1f3c345859d0f6e) (w 0x1a3c19d88a7115e 0x72c45580d31152 0x372c0f685769163 0x16742af87b7116a)))) (q (q (q (w 0x1b0434585e70772 0x13ac247848d05ea 0x27fc4d98da91166 0x229c45784731162) (w 0x22ac06988a90676 0x22da2afc68f0396 0xca23dbc21d0b4e 0x1a2c6f587b710ae)) (q (w 0x1a7c3dd87cf1092 0x7440e7855f117e 0xcec45388af08e6 0x72c45580d31152) (w 0x13ac6de455f8d1e 0x22fc6d78a3c8f6f 0x22c64d08dd70d3e 0x19ec45787b71ba6))) (q (q (w 0x72c455855f1176 0x19ec45888ae8f6f 0x72c455855f1176 0x1a7c51e88be9163) (w 0x1f046888c369223 0x1eec414875d106e 0x73c1d282b51222 0x268606988a903a2)) (q (w 0x22fc34f87bb0c49 0x73c27589a10dee 0x72c455847303a2 0x22c42ce87b7114e) (w 0x1896457855f1176 0x244415a87bb1b7d 0x22cc3808073074a 0x11cc0e881cf0c4a))))))) (q (q (q (q (q (q (w 0x22ac2af88bb115e 0x16743db88a70396 0xa1c2fe41cb9162 0x1274265455f885e) (w 0x22d23dbc4870c4b 0x2fec45b85c71b8a 0x20a445f88070ff2 0x73c34e86a90f76)) (q (w 0x127a0e8c59d03a2 0x36dc40688af95b6 0x11cc2e388b707b6 0x2c12406c59d1bba) (w 0x203445a8c61149e 0x136c2f3859d08e6 0x1a6c0e886c90d8e 0x377433084730cf6))) (q (q (w 0x36b2406c1cb117a 0x36dc19a880f1646 0x171c2e688b7114e 0x16746ee80d31152) (w 0x2c1426d86c89163 0x22ce6e2880114b2 0x198445988b11169 0x11cc6ee81d10b3a)) (q (w 0x22320e8c1cb117a 0x22dc1ed8b0114ba 0x192c33a8677117e 0x73c0e681d10d36) (w 0x377433084731172 0x203445581cb117a 0x72c45e8ddd0dfa 0x73628586c88397)))) (q (q (q (w 0x126a0e5c1cb0d21 0x72c65041cf8caa 0x1a4635287ba83a3 0x376a406c2e317fd) (w 0xb8c509488d8396 0x11241f78bbf18f2 0x155410e85c90b26 0x22c645c86851b36)) (q (w 0x1274458888d116d 0xcdc455833b114e 0x22a40e588bb03a2 0xe0468240d381a6) (w 0x34c6e341d18d02 0x34e4d681cb1176 0x37720e5c37d0651 0xad41d240d381a6))) (q (q (w 0x58c359865e911b 0x2e6a453cb8301b2 0xe0451b48a99552 0x154e1d785529157) (w 0x1ee23d1c3af0f45 0x10bc6c143af875e 0x22c63308cbe8f73 0x35ca459c6f31abd)) (q (w 0x19dc05348b58212 0x22de33a8d12814f 0x316a45cc687145d 0x1aa466948bb8b3e) (w 0x22fe3208c1c917b 0x204a488c66b18a1 0x19b461748138bae 0x26b63398c929343))))) (q (q (q (q (w 0x292517c6ff16f5 0x100423640a58d06 0x19342cc446d88de 0xb84186446f8b2a) (w 0x56e2d2815a861b 0x10ea2cac6f11179 0x13a41ff443b88b2 0x1544565459989ba)) (q (w 0x29766708490917b 0x662554c7cf1319 0x2c063658acb8abe 0xd0c0638c851559) (w 0x90c17f82fb051e 0x1d943908ac9063a 0x34c10482d31646 0x90c13882fa955b))) (q (q (w 0xb4c3b28721155a 0x1c7c1214aad8412 0x8242d28c870532 0x31c388471f82b6) (w 0x159c18e801d190a 0x291c4d389b105fe 0x23dc169875d0eb6 0x16940ec85510622)) (q (w 0xbfa5dfc0d30412 0xb4c3908aad0026 0x1592556c31111ee 0x188e55688030c46) (w 0x299c5df82470486 0x1c7c2a882090b4a 0x56c2ec81d905a6 0x1764311471f81a6)))) (q (q (q (w 0x1694123824302b6 0x1e8a0adc5510412 0xa641a1876b1792 0x1aec4cb86d304f6) (w 0x1eec3c8884f18e2 0x266c3e78adb1366 0x23dc16d811b0192 0x32606984730622)) (q (w 0x9ec14c83430ed5 0x31c435d89970da6 0x1f3c56d89b3109e 0x1c141ee81230946) (w 0xc4447b87350e6e 0xd0c65a42db81a6 0x31c435d899704f6 0x1f3c56d89b3109e))) (q (q (w 0x9ec3b5462381a6 0x212441b8c8d0d76 0xd0c1b787bb1052 0x1e4a39bc0d3062a) (w 0xbc41ff80ef02f6 0x213c4d987bb18e2 0xebc39b86d71092 0x188c24f83d707b6)) (q (w 0x48c38687110e26 0x34c16d831111ee 0x133c0bd815885b7 0x1b4c1a186090ed2) (w 0x213c39f8c71132e 0x2b6c54b86231366 0x32416d899b0f9e 0x1524239831111ee)))))) (q (q (q (q (q (w 0x3261dd83c30782 0xc5438983af1051 0x265c1ee83db0236 0x1b3c4e5849f0942) (w 0x566069831111ee 0x1f0435f80c9091d 0xf041e18159106e 0x17a41d740c988e6)) (q (w 0xdbc13d863f0ee2 0x1afc1ed83150686 0x12844cb8c8d0d76 0x1b3c4e58841093e) (w 0x32424687c114b2 0x1232064c0d308e6 0x11cc1e081599756 0x18e42ae8b2485b7))) (q (q (w 0x19ec34d43158c66 0x188e5de8bb08abb 0x1eb43ff8d950acd 0x2c143e087c714be) (w 0x27a239bc55108e6 0x166239fc9b10d9e 0x34c58284911b3e 0xbfc6b185668f27)) (q (w 0x1afc5848b9c93d3 0x160a556c6370c7a 0xa441478b25966a 0x2cd61ed85808523) (w 0x25a464a4bab8aa2 0x2f2637986ca977f 0x128a2ddc5bb11b5 0x17ac2b14bfb87b6)))) (q (q (q (w 0x12325fec639077a 0x26cc4ff84f5162e 0x307614a8612962f 0x34c382873501dd) (w 0x30be1eb8af481df 0xd261bcd2112f9 0x4244ca4c518f72 0x318658c897c98b7)) (q (w 0x1b7636f86dd0cbd 0x31e436fcb191491 0x19cc18582e1098e 0x1bba638c2c30212) (w 0xabc5f84c878c2e 0x353c0a6839b028a 0x2a1463882510b9e 0x12ec62d82690586))) (q (q (w 0x19445218d5b098e 0x19cc18582e10cb6 0x516084830703c6 0x5141358c371421) (w 0xc1c0f1830b05be 0x51626386730212 0x946090837114dd 0x215642a81c710e1)) (q (w 0x21540e181c510a5 0x21562f08ba890a7 0x205a438c67d0b36 0x21a40058007001a) (w 0x14dc501899a902f 0x3ba501c4eb10d3 0x2aaa508c11b0246 0x17bc24784930786))))) (q (q (w 0x18ba5d4c0d30d72 0x2b925f8c28d052a 0x8746004ae58c6a 0x18bc1398812986f) (w 0xf409348138c4e 0x1b62093c31b0632 0x17b45154ba19742 0x34c2b385650832)) (w 0x833 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(15,126033025614159698469126149),(17,12147826821),(57,15099961385),(67,11990861078954968186946),(69,8154397711225463095432),(71,136354542321748),(74,15089787958356128948230),(76,11274756136),(82,571993285661066193087746924678),(83,9187550532977523703905),(87,140749770711190),(91,572013783364026430),(100,38388007008272641598070839),(101,10404368998033204142103),(102,130869245464505973024653331),(105,35),(108,100067639189659),(119,19949194611137382822494212),(126,959366236432547868),(133,99517144998021),(136,609136625549358428175966994566),(146,14462490564662384541702),(147,6288235297788053273067978110517266),(162,14295670953),(172,31435465893740974772355080),(173,7261835529744121306507266079662116),(181,9224227823600260079763),(190,708129812284214559682131632150),(193,1148546560659218604),(196,240188175866838092727716053004),(199,86321730297989),(201,8301958157414907936913),(207,414379000178327572),(215,67405731727066671241920652),(224,1121526065091354820),(229,100617059352726),(230,9445872513900345041053),(231,9261364524271848161428),(232,140204713033911),(240,1900373798425918812705989290977632890515336705685357477892),(264,10847144907794660253702),(265,10847144912193109417990),(283,3547423),(286,1153061708783009975),(287,210015244755047),(288,14020088513048594579485),(296,14094852773211485429791),(303,14794766160564486242338),(316,126035128795205474451865645),(328,7261870192367526539034915118637094),(331,11437233557518980341775),(334,128452426897000134244352014),(365,31435797966662248050589704),(372,1121523314164293729),(374,1544791852162007048),(386,954842291477291049),(387,12148048020),(390,125906229469331),(391,37783433354957087375491120),(393,14093884496540808437783),(394,37782916814595077337423909),(403,4686036011753104982076),(404,104465886920854),(408,2892073),(414,257522661221316971963724644374),(415,76473561092642293719277716),(419,126035017979635242799349786),(420,113260906021007),(422,12544348973408069525524),(423,1153058409375260853),(428,1711436584052023325),(432,14314948152665208881180),(453,125906229543045),(467,67),(471,224307217989731),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(483,11953940565911115702276),(487,116561924366468),(488,140204444549301),(489,125358554259588),(498,12027736550504854511622),(503,117661570228358),(504,126457663250566),(511,15053020595190753755202),(513,112709740839044),(516,113809252466820),(519,120406322233476),(521,136901480063109),(524,484579704875981214396874133141171615416356),(539,13208337187768711651407),(541,227057674674255),(542,99517413531796),(543,15827801855187573325838),(545,139654017458350),(566,15034097808),(567,1071984270166769830),(578,981902380739747986),(598,616568497283720817802066059390),(602,188572754477136),(615,15495814511654205014042),(638,1053947328648847525),(643,633901773896676366566932848812),(652,1135030266232471708),(653,134154714259634),(657,9150589481488032718968),(665,9371954918370355814558),(676,4686035992510107934751),(681,222108194734179),(683,3837359667077674434568),(686,1153058410180968631),(687,15906668685),(695,1121523316177797229),(696,1108016912255041711),(699,1062977070777794724),(702,231981141728482844655400983932343267865469223761395716),(709,1121500773102272671),(710,139654687866976),(714,1148557009912496333),(716,123314344747336099095494722),(720,38386973823954831217500180),(733,9371702663459204046949),(762,13429788191944442740780),(766,130307430383788),(767,138554371571884),(777,13503584176538181550126),(781,139654017630382),(782,131407076245678),(783,139654017433774),(785,1535784104560877606),(786,136354475966551),(799,1927607717301207090),(818,66196437058138960729112723),(828,136905774579798),(840,15385156568508619440178),(857,1144052860663316666),(859,1107989974488637606),(869,140754468831452),(871,3383639),(878,77682892848727232232439986),(879,136349240836228),(882,77380661420849021262217422),(885,1153061708313116862),(886,8486322015906839584791),(890,1148554810553598177),(898,14351864145614343290884),(899,8191210140077953040531),(900,14499438098204019703812),(901,1543675913),(902,14647012050793696116740),(903,124824616366432827151122451),(904,14942159955973048942596),(905,15089733908562725355524),(906,623997044066210344282984095880),(907,126033542186047456325828627),(908,126035128795207673676472340),(909,11400650838089163833364),(910,3800421123141765767190),(911,7261357684282907819923501408944169),(912,3547445),(913,136903425441876),(914,134152566751365),(915,1117019716415586404),(916,9187519006128649724039),(917,3514641),(918,3547409),(919,14352044302795457003554),(920,14499618255385133416482),(921,124826092160020613624643610),(923,257522661737870855769774653481),(924,81919253839900),(927,15237402448841687744534),(928,3350811),(929,1121500773102297223),(930,3547421),(931,1477237857080123409),(932,153521491862228804579623125014),(933,572025878931292220),(935,3318049),(936,3350817),(937,131401304367238),(938,16040902799),(943,17281931566740608370934409412074536968),(944,3481897),(946,3547433),(947,14794766178158820032578),(948,14942340130748496445506),(949,14610298719827390726178),(950,15237506044828867674126),(951,2109625640725028670359478737354774),(952,15089914065743839068194),(953,15237560094622271291418),(956,38388006711014722944417823),(957,131407076384942),(960,12752068753),(961,2892087),(963,3137847),(966,136901277941812),(967,17114800311),(968,15385134047211947704346),(969,462801633332184016474644802299873380966406),(972,3350845),(974,129202415255684),(975,3252549),(977,218259904036963),(981,140753193132177),(982,3481929),(983,3514697),(985,42207329826767847853008238625417379862),(986,23623114844),(987,136354474942549),(988,16913375373),(989,1878068121400131634),(990,80273342496875),(991,756685010740740136),(993,100616455315606),(994,3449173),(996,309516445619280203025519771668),(998,1116992775226073129),(1000,1116992766971650089),(1002,3449189),(1004,1026900988382969956),(1005,954843394345042004),(1006,1134987379439861884),(1007,1143994578694602878),(1009,963850593599782998),(1014,188023401275414),(1015,819735405523927094),(1017,1035908187637710950),(1018,1008886589873487968),(1019,810728206269186100),(1021,614066016741459404854550765623),(1022,12581165904211053658180),(1023,3481957),(1026,2941225),(1028,3449191),(1029,3481959),(1030,9224227823600595624093),(1033,61147003097275227364555517762478899266),(1035,981897982155816976),(1040,138005085331604),(1041,3481969),(1042,1153060604975915181),(1044,1860053722890649650),(1045,8634116662475879710870),(1046,991335),(1047,59378191638545),(1048,9297978755151536250903),(1049,140204713001189),(1050,3800484190580992409622),(1052,4686022493257372917801),(1053,107598382910851808959569961),(1058,9261364533069014925476),(1059,1117012568181407864),(1065,711654512695975969),(1066,1148549312122667180),(1067,188026622500949),(1068,1035923583082487959),(1070,108314177495172),(1076,3579082729299831816214),(1080,77077544414117043620905126),(1081,140204712829085),(1084,1116993323036344440),(1094,2097201),(1095,4686022487209253781536),(1097,711649014467035166),(1107,345768760463617649278324521429855204778139),(1108,197370861011047),(1109,140200014921878),(1110,4612140914978859687977),(1111,235851083300934),(1112,140204713124076),(1113,140204712960173),(1114,99515802632276),(1115,1148555360644874430),(1116,968374537145360519),(1117,1612358492500041798),(1118,107598235332395619655786537),(1119,1153060609405518005),(1122,1148554810687914216),(1123,8560329705973257527465),(1136,12654745688531666354198),(1147,1491011),(1148,14130485214428430483478),(1160,77380661434360918514974840),(1162,9408893420521936748694),(1164,1035926876180766772),(1165,9408965508355497320607),(1166,119998505561547816669724676),(1167,1031424932129874068),(1168,1035926878865449012),(1169,227054990278726),(1170,1144039658134085701),(1171,127005875388591),(1173,633902378211967181993612247199),(1175,1026920778719633462),(1176,4685968444012920029216),(1177,1144039658134380649),(1222,188023401275474),(1223,17181302951),(1224,1107986125795221654),(1225,1107989974220185750),(1226,99517144924293),(1227,210015244755006),(1228,1720444885032951839),(1229,188022327517206),(1230,779213455781740692),(1231,114860497212369227316109380),(1232,9445872501804106162344),(1233,140203437580460),(1234,210015244410942),(1235,3416421),(1236,33249445004552116728627268),(1237,108313439240333),(1238,8117526774613701460102),(1239,180875501813782),(1240,3383607),(1241,3416445),(1242,3121505),(1243,4612235516962065317968),(1244,4686036004055785578528),(1245,1071984270166614182),(1246,13023973307280238501910),(1247,12655038425806047469590),(1248,188022327238678),(1249,93694961032856553415680031),(1250,9445881522748330311893),(1251,1531274456680013844),(1252,4685936913315822444552),(1253,3383679),(1254,1135032458745126981),(1255,572025878327312444),(1256,13208364209916567396390),(1257,12617964806318856790047),(1258,4685864854622810071071),(1259,16577372308),(1260,3121521),(1261,981885336094474395),(1262,134702322122872),(1263,141303955292256),(1264,128655679651999),(1265,13208364209916567396422),(1266,140204713083100),(1267,1040435979809628310),(1268,2109620692288900960889202582781972),(1269,141295700902008),(1270,1148505326489878670),(1271,140204712886453),(1272,11363464596172743024676),(1273,3137889),(1274,120958427046042),(1275,3121461),(1276,2941271),(1277,2548021),(1278,13134550210373355077668),(1279,3416405),(1280,2892117),(1281,4612122915425703559190),(1282,194069641445446),(1283,3514721),(1284,968378385771675798),(1285,14094852773213029195798),(1286,1153060609606779061),(1287,1153061709319930092),(1288,215421516141055859897210675204),(1289,128655344148649),(1290,954868135906754644),(1291,9335178535359059959949),(1292,226507784724565),(1293,990904629574475930),(1294,1724939137671037008),(1295,13614192579538177277990),(1296,136905640345652),(1297,1116974629257904180),(1298,1153060609204256947),(1299,139104663568468),(1300,125355601207437),(1301,2150158270771006118241827568320546),(1302,139104663568436),(1303,1139539363686178961),(1304,134152566579347),(1305,134154714259603),(1306,140754602557599),(1307,1148522370866495638),(1308,855784545856962695),(1309,8120623157),(1310,17181958327),(1311,77380587606844530918564014),(1312,1108020210789826710),(1313,134152700993684),(1314,841874186793267153695102640210),(1315,3416373),(1316,1116972980930379896),(1317,12580949705037439189012),(1318,210474592166826171374978236436),(1319,2924885),(1320,257522057164249056065618214932),(1321,29319661241973535297241117),(1322,855784546259771542),(1323,29319845709414273399390228),(1324,3514709),(1325,1148557009912496360),(1326,8458606640825314068308624958464037),(1327,3383655),(1328,193522435891285),(1329,210015244476478),(1330,116010759012502),(1331,14905446625006743552034),(1332,963870386419851397),(1333,8560329678483520290951),(1334,1044934630963486856),(1335,14094852773211485487126),(1336,1860056470931357718),(1337,1044931332160143496),(1338,83021986971678),(1339,968374537145335958),(1340,139100503318676),(1341,113260906135695),(1342,1143997327339405366),(1343,3121509),(1344,14020097521897922011165),(1345,77682671352606235182931997),(1346,1433767),(1347,136901480063140),(1348,1157562007659987028),(1349,2531625),(1350,1157565308678602836),(1351,13134568226422340083780),(1352,9371954918370892693659),(1353,628941247698974383220349649038),(1354,11363568181163262910484),(1355,3449175),(1356,8191210148874180280455),(1357,210562315862086),(1358,3449161),(1359,3837359667078345818120),(1360,31435650392705809076453384),(1361,3837359660480604667912),(1362,9445881522749001547998),(1363,38387896057572428341461030),(1364,228705331503186),(1365,2150145892881844370974053398265860),(1366,37782326446705681365180436),(1367,623995532908949338447685451972),(1368,9298226493818341236872),(1369,1477256000834158633),(1370,3023145),(1371,4612068855185597153309),(1372,1878069772278267964),(1373,1589839396126556220),(1374,37783433305410893599178784),(1375,1107986125593895081),(1376,2793801),(1377,1121527164602982497),(1378,1139531116677685405),(1379,626471412913719610253556088964),(1380,11437260579666835972134),(1381,1067478470777610388),(1382,1153058410180960485),(1383,126035128849273411945013316),(1384,75566866777478066511241399),(1385,210562987032656),(1386,38388006895682650443800607),(1387,4686035998007800537158),(1388,824257697989820468),(1389,3514711),(1390,76775202215675455448293460),(1391,210023566794879),(1392,732891939054749636707565772838),(1393,1053942930132549804),(1394,210015244410959),(1395,76473634987712128990462130),(1396,12544222866021097578525),(1397,4612235505416387600413),(1398,881490688558513826195785424964),(1399,3579082729299630407712),(1400,3579051201351513268253),(1401,1026920778988101686),(1402,188022327517254),(1403,193520556802080),(1404,4612235510914415558688),(1405,140204578291884),(1406,12654718666383810674710),(1407,2695465),(1408,9445872501804105965716),(1409,193520556285969),(1410,1531279404817883218),(1411,1153058410315186357),(1412,3121493),(1413,37783433354950489835864084),(1414,40546159957512829663711936759556907028),(1415,139654017376430),(1416,8191210155471250104470),(1417,1026919676791791668),(1418,1026920776303419446),(1419,15385147574503101579341),(1420,121),(1421,134152700993700),(1422,810727104274112564),(1423,1026918033095172228),(1424,130870057148278909912268808),(1425,3547447),(1426,7261870194180952373618037546737702),(1427,8634116660276118233255),(1428,1477234008789426184),(1429,990894733030301836),(1430,1099004215442186413),(1431,9076838516396282527879),(1432,1531305793096949842),(1433,1477237858892300356),(1434,13208364209916567371863),(1435,37783433282889047305846804),(1436,37783433354950489835978772),(1437,1711436585126035539),(1438,940942028867007175288410374204),(1439,14610298737421724516418),(1440,945894393560854487196821405758),(1441,1711436584052219964),(1442,3023201),(1443,32644834489262066062721056),(1444,1477236208819634246),(1445,1099003665954807976),(1446,1481731012152557588),(1447,990878239617589381),(1448,9335097462319832473764),(1449,210015244238899),(1450,841875394796636959252603879444),(1451,12544348967910376710164),(1452,215426352397754669868924583958),(1453,999899734335545494),(1454,188026622500934),(1455,6896635830716315741480853397217362),(1456,9445881522749001547966),(1457,11437233557519181594646),(1458,8560320698775009263749),(1459,981901280825409620),(1460,89464237146016167200342024),(1461,990879339733221523),(1462,7674638263315883761806),(1463,3579060207452397240342),(1464,63475173286816934754680979),(1465,67707446749697457930748040),(1466,633901773896676369315980026034),(1467,1544788003199983624),(1468,1139547611433173224),(1469,140753193328785),(1470,1544791853302857796),(1471,1153050159950971025),(1472,936828446616682629),(1473,9076897086833086128283),(1474,8265069183311872639112),(1475,3394592769463074152468),(1476,1139547611298857191),(1477,4686035998005518393373),(1478,990912325216346260),(1479,1711436586065633372),(1480,1711436586065240109),(1481,140754603032721),(1482,9445872505103177916584),(1483,15235195044),(1484,134152566751389),(1485,210015244730471),(1486,12544348966810663755796),(1487,17613853160286055090968586459025743899),(1488,4685968447861210726448),(1489,4686036005155766927408),(1490,1121523316177813670),(1491,990887036314615953),(1492,56494725391962349291945290659000385542),(1493,13208364209916567396439),(1494,107606942200102011332231188),(1495,9408893443612553420948),(1496,1612345298226176038),(1497,2810153),(1498,4686036001307274641446),(1499,38388006841633956014825492),(1500,4685936913318104317974),(1501,8412706189046654935188),(1502,2941269),(1503,1026940575633997924),(1504,1477237856945709064),(1505,74962403651473226838622328),(1506,126035128867289459990429732),(1507,990887036851560596),(1508,140204713017564),(1509,108211478896886720403914790),(1510,1544791851490902024),(1511,3023177),(1512,102768140539719436372426820),(1513,1477237858892283912),(1514,881516073344047783783642603588),(1515,12101532530699741241361),(1516,1855543526596149296),(1517,3800443658184345960468),(1518,102767107193235759079784468),(1519,102767107193236858792738836),(1520,9371765743541136334889),(1521,210562315862038),(1522,1711436586065633340),(1523,9076870067985174544455),(1524,9076838540034976899143),(1525,1107986125592780823),(1526,130307430383781),(1527,9076843046387410083975),(1528,1657381842846081063),(1529,126037194884609667079249988),(1530,9445872510600199184532),(1531,77380587606841232450805925),(1532,17181810861),(1533,1540287703248683030),(1534,1603338648727216205),(1535,9224227823600260079773),(1536,140200014921894),(1537,124806717800596),(1538,991273),(1539,515036255277526834930227658884),(1540,2097215),(1541,12752101521),(1542,1035944471051493460),(1543,9076897063191639900326),(1544,1117021912418426921),(1545,1477237856945905681),(1546,1540278907021221919),(1547,77380661420849018577494191),(1548,38388006945228844220153904),(1549,73752924623199418436657316),(1550,13503584176538181550119),(1551,9445881522749001416894),(1552,140200014946454),(1553,1134986279256465449),(1554,1556529),(1555,792725353370058887),(1556,140753394712749),(1557,38387453524891685070815270),(1558,38388006850642804537008148),(1559,188022327517263),(1560,614092617205122999913261350983),(1561,12544348966810663952413),(1562,128655344148625),(1563,1148544910854865065),(1564,1116994974048518160),(1565,4685909893919564873760),(1566,1107986125593763990),(1567,9150553433993678077982),(1568,1878082963934691396),(1569,136354743525417),(1570,140204712845471),(1571,38386973855492675073212436),(1572,77078171589914098054824056),(1573,633902378470284661517708673144),(1574,1720444884026318879),(1575,9445872513900345139405),(1576,76171071275208273185276037),(1577,93693817303195486557224967),(1578,1144034165945630846),(1579,1657454962383061072),(1580,139102516601013),(1582,6494033123002691993736),(1583,1720444884831658015),(1584,2031851),(1585,66498963696977144620138636),(1586,13134644787616005505092),(1587,8560329682331811217544),(1588,1711437685778587708),(1589,1135043460573094064),(1590,17181311039),(1591,15302434957),(1593,1711436584052031547),(1594,9408965508355497582782),(1595,1720444884831576111),(1596,1044931881915957383),(1597,210015244132399),(1598,140204713083116),(1599,1603340298196131876),(1600,93693817303195487094300710),(1601,940942028867007175288410570820),(1602,13208337187768711176199),(1603,77078245480481981489201327),(1604,9298163434072474353694),(1605,13134568226422474448964),(1606,25636626539),(1607,59155838735760517916455815964602900548),(1608,12101532540046328512520),(1611,968378385771700374),(1612,128452205509049651562856456),(1613,210019539738746),(1614,1603340298196131908),(1615,1720444884026376251),(1617,981902380337037398),(1618,3837359660480470450184),(1619,9408947493957323702462),(1620,1531274456948449348),(1621,194072326029374),(1622,9335169515514481582200),(1623,76473561164711435246616748),(1624,227065996501054),(1625,14056905430107817787460),(1627,9187505470039859232936),(1628,9076798001593164415123),(1629,4686035998008135876640),(1630,2941239),(1632,13577366645385034596400),(1633,77078245480477032680317118),(1634,1153056760309465214),(1635,4686036004055785635920),(1636,1153046859603542032),(1637,1589821251701473300),(1638,106691540755986326418145288),(1639,3579082728200118468628),(1640,74357129229057803783684231),(1642,4686036005155297263648),(1643,210015244755054),(1644,990904628500660369),(1645,6493970066010503446663),(1646,194072326152254),(1647,563005485268770852),(1649,13208337187768711700518),(1650,9408961004756541432034),(1651,981886983952621719),(1652,12654961887705280823366),(1653,104465885880343),(1654,139104932503700),(1655,139103321890964),(1656,16644374568),(1657,140753193353361),(1658,1040432131183132807),(1659,995365345026359356),(1660,188024743452694),(1661,3579082729299630096406),(1662,1026913082138239016),(1663,4686035998006122553373),(1664,17114833079),(1665,131404995559591),(1666,1148557009711120574),(1667,3579060210198424764436),(1668,31435797993682746101497876),(1669,119687567256963715040862274),(1670,227056064061522),(1671,128655612657809),(1674,13577290084191100600337),(1675,6198763614035793461288),(1676,196819494387791),(1677,210015244574782),(1678,33249297399069380650074144),(1679,126036604683378749644513372),(1680,991333),(1681,1585320401322614801),(1682,9335178535359664062637),(1683,117110136520852),(1684,9335178535359059730605),(1685,210015244238907),(1686,228704928890960),(1687,187473242849360),(1688,17114800318),(1689,1153058410180968679),(1690,3394592769462939918358),(1691,136900472651816),(1692,9003065055298708742321),(1693,17181958303),(1694,1855540226450571272),(1695,267426484283635822124312592404),(1696,1531279404817883156),(1698,140200014823574),(1699,9076838516396282683542),(1700,1153050159615271060),(1701,75566940623003906559590578),(1702,1121523316177100897),(1703,128654673019039),(1704,9445881505701805940886),(1705,193520556302353),(1706,1108010315185176726),(1707,29319845718422569682706454),(1708,29319845718422571293335581),(1709,125906229469332),(1710,1139548160517644445),(1712,9335178535359664062669),(1713,2924853),(1714,16980582590),(1715,15200387363504195518484),(1716,302086991293749620346058063892),(1717,9445881522748866937005),(1718,92918800089233),(1719,136901345820820),(1720,22951944259),(1722,628947897455209185317934907527),(1723,74357129229057803179778183),(1724,100616656552071),(1725,140754468642997),(1726,15385134050509878386741),(1727,11363464596172743024660),(1728,9039706321523815121043),(1730,9003056070092773687460),(1731,17181253777),(1732,210474592166844187422956601364),(1733,954849442665644116),(1734,139654017433777),(1735,125906632220841),(1736,1040435979809603750),(1737,9408911461862038323398),(1739,21103644591356310488466181658901839906),(1740,887308094182588581),(1741,1040457421293019305),(1742,4686036005155297206304),(1743,123615801299355078483943430),(1744,549711270947250233615007760526),(1745,12580958712236828147734),(1746,14020088513049064284205),(1747,140754468831459),(1748,17114603703),(1749,26297272802364682087604255),(1752,463926292795146262),(1753,188029843726358),(1754,1400689311288770622),(1757,623995532835148849700872159368),(1761,13134550210374361849892),(1764,1107986125593845895),(1766,8560104498502420471974),(1767,130306356584580),(1768,631423777755100336306609701014),(1772,136904835580080),(1775,131406002446470),(1776,609136625549358436973200851078),(1779,4990047236500344315675665480597638),(1780,8523359645637123842215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a62dc6a50da5 0x2e7a233c46908ce 0x34c382446981a6 0x606980008e0b) (w 0x2aaa384c0d30e11 0x34c3894aab81a6 0x1c36069870c8e27 0x299a388c0d30e21)) (q (w 0x34c3b84a6781a6 0x1dae069876a8ee3 0x1cc2397c0d30e5d 0x34c12f473181a6) (w 0x2476069891c84bf 0x365a515c0d31455 0x34c6cf4b9f81a6 0x34e06981e098e3))) (q (q (w 0x78626384bb12a1 0x324e2e585cd12c9 0x325607980ff1491 0x842650c879065d) (w 0x1f823acc7110eb2 0x1c4453347678ece 0x32d608f84a08fc3 0x1c8e34481e10e45)) (q (w 0x164a65fc9bb065d 0x334e2aa821d0b92 0x1544301859f1855 0x1a6c33a890c99c3) (w 0x117c5d04d118aba 0x350e22f862e9a27 0x25e2684c5511a11 0x1fd26afc6750cee)))) (q (q (q (w 0x257400680070016 0x1eec17880ee9ae7 0x5fc2ad80c7007e 0x1aec24f899b003a) (w 0x2a5c247848d0d7e 0x212442589ff1366 0xe9c34f8d9d19ae 0x1c4c1ff40ef88e6)) (q (w 0x156e1eb83f482ff 0x36d45644d8388ae 0x3656106861106de 0x95a6cbc1d905fd) (w 0x2ada6cfc25b004a 0x6626d6caeb0c6e 0x4e41964daf850e 0x2e26dac65d0c9e))) (q (q (w 0x36de0358c3500f6 0xf6c1ee8c71075d 0x49638481249b73 0xca4196821515c5) (w 0x60c3774ae38cf6 0x36fe1dd817e9b7b 0x337a6a3c6851a8d 0x196c1a94dc183b2)) (q (w 0x8045f34dc58ca6 0xf0427c8b0a97cf 0x131c080893f110a 0x2efc2f4830701be) (w 0x2b3420684070822 0x199c36389810d3e 0x22161cc85df0bca 0x12f449f8cdf1ae5))))) (q (q (q (q (w 0x8a42cd83ef0972 0x9940e981fb0006 0x19dc2f182690bc2 0x10342038411177e) (w 0x1cc6d184908973 0x253c29884730242 0xf0444f8411081a 0x130429884c3127e)) (q (w 0x37c4c28cc5070e 0xc24183888505a2 0x32dc46a89070972 0x2b342e58981177e) (w 0x9943338b070d8e 0x104420684070bca 0x19dc1cc83650bbe 0x1b1c6e0898084cb))) (q (q (w 0x2efc2e5869711aa 0x17842f28ac3014e 0x177c208840d080e 0x13244ae42d18bc6) (w 0x24fa168c2d10973 0xe6416884bd898e 0x25f2132c26511de 0x2240c842d18d16)) (q (w 0x179433486c68987 0x1a1466946978bbe 0x227e02483ee910b 0x92a132c26518c1) (w 0x4245214b0b83b2 0x15d2630c6731822 0x1542c84cb78b92 0xfb46bb4da38b26)))) (q (q (q (w 0x131c41a893e9aef 0x32634f80c89b8f 0x261466283870a61 0x1e72662c411081a) (w 0x1b1a3cec12b026a 0x8245644dcb8cc2 0x261433a8cc49ba7 0x24fc4a78473016e)) (q (w 0xd9426384c90982 0x9944b98399198b 0x375e416897c9bab 0x99613289731baa) (w 0x372e2ef85e51b95 0x16ac331868d12f9 0x174a6eac96911aa 0x25f26edc57f0d12))) (q (q (w 0x74c2ba8ddb0d32 0x16ac2f185df0486 0x1a642e94ddb91aa 0x15d4019879c9bbb) (w 0x15fc2f185df1bba 0x235410489070652 0x37742b94de38402 0x15fc2f185df1bc6)) (q (w 0x99415a8dd51bb6 0x180c6a14dd592d2 0x1bdc6b989851bb7 0x209c346897d0e02) (w 0x101c15a8dd50eca 0x23542d58411081a 0xad422f8ba29bab 0x1bf44c08ddd8b56)))))) (q (q (q (q (q (w 0x378e37b89850c06 0x145c51b86cd0e05 0x318416e8b990f3a 0x23bc3388b1b03ea) (w 0x378c4be8c110676 0x17946ea80731ae6 0x177c208840d080e 0x1e764b488d504ca)) (q (w 0x304646a85ab05a1 0x328a630c5f11455 0x377446a4dd58982 0x377660884b90c06) (w 0x1e746ee86971301 0x19d4373469792d2 0x304434b89851bbb 0x9942f085e50f3a))) (q (q (w 0x1e7637b8ddc8d2f 0x1a2a608c22d0655 0x1e744be8ddd8b4a 0x1a5c2f285e104ca) (w 0x377446a4de391aa 0x9ec38f4ddd8d2e 0xb4c6e982fb06d2 0x1d6c52f89b1148e)) (q (w 0x7643ae89a70aca 0x372a38fc5a50aa2 0x21641964dcb8dfa 0x4e419448598656) (w 0x1bf45da89809bcb 0x10342088dd4976b 0x37566ee897d080e 0x19ec3a182dd1821)))) (q (q (q (w 0x8245da839e9823 0x9942bf8c11120e 0x378c4c288d504d2 0x25f2608c2b50d2e) (w 0x371a608cc111bba 0x1a6a6e3c1d9022a 0xca41008bb50ba2 0x19ec42c86491b8e)) (q (w 0x9a415a8ddd12fa 0x26142ac857f04ca 0x30444778dd51bc6 0x90a134c69711aa) (w 0x241c10483350e3e 0x304447781d904d2 0x235434b85a5056a 0x375a134cde3130a))) (q (q (w 0x17942f082650f3a 0x1c7e081814c8d2f 0x26044168dcb12f9 0x16a42318ba290b3) (w 0x104420688170c06 0xb3415a8985080e 0x9a642c869704d2 0xbea34bca8b0495)) (q (w 0x764169824b1516 0xccc1ea8b5c902f 0x235601883ce90b3 0x23be26480a71ae5) (w 0x177c2f286610d89 0x26dc27584bc920f 0x10445df85e90d3e 0x2602545c40d080e))))) (q (q (q (q (w 0x35cc22f8a8b1b96 0x23bc2e389850992 0x179458c897d0f3a 0x104420684070bc2) (w 0x9a44b982650bc6 0x15d46cc857284cb 0x179607f814c84d3 0x6fa545c11b0941)) (q (w 0x1340df4b5d809e 0x1cc04c4bb580a2 0x366609883289823 0x5326e3c2dd0655) (w 0xa40ca4dd58266 0x241c4c04dd7832e 0x22f61e088bc920f 0x241a5e5c3db1795))) (q (q (w 0x35b2483c4db09d6 0xc226eec0f30252 0x8b26f1c6410ca2 0x2f2a127c047049e) (w 0x206a5e5c6cf14be 0x1541f8481b8ee2 0x37b63038a2a9bd7 0x25cc662ccc50745)) (q (w 0x1044206840711de 0x101e2f082650bc6 0x21244b489ff16bd 0x177c2398cd701de) (w 0x178405389730c06 0x13ac37b89850bc6 0x1bf44c0870112ba 0x13044a784bd080e)))) (q (q (q (w 0x101e3ff856281df 0xf0458283150ff9 0x24fc483847319be 0x167426084c7129e) (w 0x372c4c080ef0bd2 0xc5625c80ef0d32 0x171c4b982651989 0x996077831512d2)) (q (w 0x20244c686391669 0xc5666b884b152e 0x3be077869904c9 0x9962f685eb1455) (w 0x26fc206c9c111f1 0x1aec5848b048823 0x12f654d8b9a8973 0x212c31c88091669))) (q (q (w 0xf6c3018b9b097a 0x177e4fd82fa897b 0xfc22f0c1d905f5 0x3bc16843f1809e) (w 0xb5616a82fa85a3 0x178e1e084e31951 0x1c32408c72f1021 0x1af2477c76b040e)) (q (w 0x1af651586a306ae 0x189a483c60b0ed5 0x28aa49fc62f04e6 0x1cc43ab494f95ca) (w 0x2c5a4b4c21112bb 0x804671497388e6 0x261626d87b49303 0x2e6c54dc6330b05))))))) (q (q (q (q (q (q (w 0x8245e54b178c06 0x32a603685e496bf 0x1c32662c4db0329 0x439d4ce38246) (w 0x9ec3184001824e 0x1cee1e08bf2824f 0x1c324fec3c113f9 0x16fc4be4dcb81da)) (q (w 0x1c4a077c2d101de 0x10e466b42d18246 0xa34109497d893e 0xdd2109c2470496) (w 0x17a45e2428d8f36 0x1e6e100859686eb 0x37be366869d0da5 0x1e5a6f8c161036d))) (q (q (w 0xffa3cbc36304be 0x4045dd4df387ae 0x29e26fbc87f1beb 0xf5c0bf4df98202) (w 0x1bfc1d24dfb8786 0xd161a288289bfb 0x189a6ffcdf51111 0x165a700c4350872)) (q (w 0x2b7c1cf4e03844e 0x326c1964adf8d92 0x9aa702c64b0d3a 0x3bc196837706fa) (w 0x139427b817e9c0f 0x19402b417f81d2 0x176c41444f7812e 0x1d5c1094e098bba)))) (q (q (q (w 0x1d5e1dd83fe8427 0x317a15bc2b70ed5 0x1a941ff4c5f8d4e 0x10e636c86d70872) (w 0x37ec6dc86a51051 0x39423983c10776 0x382e1bf839e9b73 0x15f2695c3691a55)) (q (w 0x15f60ec82d303aa 0x1b5a706c09700ad 0x1daa707c6a70686 0x2cfa708c2bd0572) (w 0xada709c4f509c6 0xd5c16a42b78576 0xb563ab848c8577 0x1d5e1dd83dd1bf5))) (q (q (w 0x38560df84510ddd 0xc0a70bc0850331 0x1ba270cc1d506b6 0x2ca270dc6810702) (w 0x1741fc4e1d80ba 0x4d43ee4e1f87ba 0x5fe071817e9c43 0x2ebe0778baf073d)) (q (w 0x9aa4d1c0ef1345 0x3bc4f0426b81de 0x20ae077882a93c3 0x2aba38ac0ef0e29) (w 0x3bc4194aaf81de 0x2dfe0778b7e9067 0x60a27ec0ef09f9 0x3bc3d5418381de))))) (q (q (q (q (w 0x24ae077892a8f57 0x1a48ac0ef1229 0x3bc5ca400781de 0x2dee0778b7a972b) (w 0x28fa5c9c0ef1725 0x3bc61a4a3f81de 0x2e077800a986b 0x343a006c0ef0019)) (q (w 0x3bc6a44d0f81de 0x28be0778a2e9a93 0x33ca69cc0ef1a71 0x3bc5094cf381de) (w 0x32be0778cae9427 0x353a233c0ef08cd 0x3bc5714d4f81de 0x36f60778dbc95c7))) (q (q (w 0x2c9a6dbc0ef1b6d 0x71c2a040ef81de 0xd1616c8344964f 0x6fa711c1290fb9) (w 0x1bae3758e258eaa 0x239a713c6711731 0x1cbc1b04df79bee 0x38a62f4856886c3)) (q (w 0x2742066c1510199 0x268c1cf41518402 0x38ae1d282c713a3 0xe6a02dc05b07f5) (w 0x226a716c9e11426 0x1bcc7154e2f9a76 0x38ce0f3825c9c63 0x28fc6c786ad0a0d)))) (q (q (q (w 0x37f416188251426 0xddc50945078cda 0x159271ac3a5073e 0x36840df4e378aa2) (w 0xd26d0c12f0142 0x18dc17d4e3980f2 0x36162e48d849c77 0x128a71dce3b0d7d)) (q (w 0x15442b344a387ba 0x19f41c686ea9c7b 0x17f2375c92b04d6 0x664366807d00fe) (w 0x19f41ca8c869257 0x1bae6a886ea872b 0x2eaa251c1230945 0x1be47154bab977a))) (q (q (w 0x19c40f58d84977b 0x354621e8182990f 0x1fd251cc1351471 0x9aa71fc0f301fe) (w 0x65403e8e4182c2 0x78c7034e438332 0x9aa722c30713ae 0x24aa1c4c38f0712)) (q (w 0xc2c183865703d6 0x19245ff438f8cda 0x2d8422685309257 0x2c0074e47983e) (w 0x1e42007c007001a 0x388448547918d42 0x33616b80cc9c43 0x9aa16bc0f318c5)))))) (q (q (q (q (q (w 0x181c3174c6386ee 0x121c29a84ca9c93 0x195c50b4e4b893a 0xc2c1c781e30112) (w 0x42c33683070332 0x285e10e8d90871f 0x39360de804b0375 0x3932716c1611c59)) (q (w 0x652726ce2d13c2 0xe6c1638e4f9c5a 0x10b416680889ca3 0x278472781910736) (w 0x1bfc2834e4f9c5a 0x2fd63368bf48a0f 0x5fe0bf871305a9 0xb56034812f0299))) (q (q (w 0x3a607480e302fd 0x53410a821d049d 0xdfc0988d990736 0xe9416389e082ff) (w 0x366637f824f873e 0x952631c37d18c5 0x36fa10bc21700d2 0x172412c4dbf8786)) (q (w 0xebc3484e53843e 0x366c5878cd28d23 0x2c441354cd38d0a 0x182c3144e558712) (w 0x3b43868e129caf 0x12442468e5981ca 0xf6c5e6849e9cb7 0x397e1d787ba9cbb)))) (q (q (q (w 0xf046df87130d21 0x37842cb46918786 0x2c3c2c94de18b96 0x278c4fc8bfa9cc3) (w 0x1bd24f1c8eb1232 0x15da37ac5cd0cc6 0x2d1431749f998a2 0x398e00e8bd298a3)) (q (w 0xabc5874e658026 0x39a616e8d6e9ccf 0x42c0f188791c0d 0x39ae16e830713ae) (w 0x2c265828b09171d 0x29e44c3891f12d6 0x39b60e188a0923f 0x39ac44384f9123d))) (q (q (w 0x11cc53c89870d3e 0x247e06f8e6901be 0x367a735c7011c69 0x30c222869914f6) (w 0xb3403c80b9074a 0x1b3c3f28d5310b6 0x4c44cd806d1122 0x2da56cc11515b2)) (q (w 0xcb44758d9f86ca 0x1b43fb82e51a8e 0x13244738ad9029a 0x2b6633d84731af2) (w 0xd0c14c827b06c1 0x265c66b86bf0d76 0x2b6213dc69f09d6 0x1324473436181be))))) (q (q (q (q (w 0x27fc3c880e895b3 0x1f9c0bd803f07ae 0x14ec57c8aef19f6 0x1a7c0bf88910386) (w 0x11cc27688df01be 0x5fe37e8e3481d3 0x239c07488df91e6 0x23c41b088750992)) (q (w 0x265443c40e9923e 0x35bc06f89891842 0x38d21b0c0df05ba 0x23c448fc8f50dee) (w 0x3a634580e906c2 0x21e21b0cdbf0921 0x39124cac68b0216 0x78c6314af985ba))) (q (q (w 0x86c19783291bc6 0x265457c80f91492 0x265616e868b0216 0x26564ca81011cd1) (w 0x29241a980d515f1 0xcac10a821b04d6 0x190c0f181e918c6 0xb74521830713ae)) (q (w 0x4d40828a4895f3 0x378e3458af9019e 0xd943e089cb132d 0x19044ee8993173a) (w 0x3916610898908e6 0x86c1a980d11491 0x192c52a832904d6 0x2c6c0f18e0718c6)))) (q (q (q (w 0x2be46f18e450e4a 0x34616e868b110e 0x2be606881471cd1 0x2be470381e3150d) (w 0xb744ca80d10cf6 0x1bd458940d181d2 0x1bd64ff88e70922 0x266c3e789ff17b9)) (q (w 0x7324cac66308e6 0x399c46341cd8df6 0x196c19485cb1376 0xd8257cc67b065e) (w 0x188c5ef436193fe 0x153c586462391d2 0x2f762c28b1b8c66 0x2fec27686f50f9d))) (q (q (w 0x9ea37ac47317b6 0x1f0452c89cb1082 0x239c46f84eb091e 0x11cc0bb891f1cd6) (w 0x1a7c2f48b3884f7 0x198c51088e909f2 0x272c4908cd691bf 0x247e2398b9d0f82)) (q (w 0x23a45898bab0921 0x1bf42ae89210b9a 0x11cc475891f11e6 0x239a48fc68b11e2) (w 0x157408a87011a0e 0x247c2e5821d15f2 0x23c423986d111be 0x4544ca48df8d16)))))))) (q (q (q (q (q (q (q (w 0x247e1c08649146e 0x23ac37a8ceb0c45 0x247c2ae85cb0b9a 0x237c47a83810dee) (w 0x344478827b10ea 0x34ca068c68b01d2 0x353447540e98b96 0x2d4213dcb9b0da6)) (q (w 0x4bc524462383ce 0x13e458446f58252 0x10f472748df910e 0x228421ec1010216) (w 0x1a2c06889090a92 0x1a2c239869f11be 0x237c5de898891bf 0x360418548df8d16))) (q (q (w 0x3e617080f902be 0x127424388df0995 0x147e28f884691bf 0x211a48fc0691491) (w 0x14940b949958a4a 0x392c283895e9757 0x237e34588df130e 0xb540a6806d1491)) (q (w 0x25d45cb8cb697bf 0x37c59c8bdb0bce 0x10f444384f91ab6 0x262434f85491142) (w 0x7ac3388473177a 0x10f624e84870996 0x32de21d83d71a79 0x25ac068843d1211)))) (q (q (q (w 0x262221ec68b11be 0xf6c5de85870c06 0x9544ba84cb0402 0x1f040348e5314be) (w 0x2f7c0828a451492 0x45409088a1061a 0x121c6c78a13087a 0x34424e890908e6)) (q (w 0x1a2c46f896b03d6 0x363c5098dfc887b 0x161e345898712d6 0x257a5dec5f904d5) (w 0x161e34585871c96 0x161a675cb5104d5 0x33aa21ec8df087a 0x97414f8d8f172e))) (q (q (w 0x404183458784b2 0x1f1c319840691bf 0x101e2f48b051612 0x27841cf4ceb89f2) (w 0x3606264843c9a0f 0x21042ac8af31905 0x2c143e38a590ffe 0x242c58a88ff09d6)) (q (w 0x36042ac80d108e6 0x2c5627580c895e7 0xb543fa812901f1 0x15240808b151132) (w 0x2bcc6c088df03d2 0x172c30b8ce481f3 0x1fe43678af499cb 0x15441ed85631bc7))))) (q (q (q (q (w 0x258c2f48ce512b2 0x196c16f826b0782 0x337c33381010616 0x3e446f81d303c6) (w 0x21fa07ccd81087a 0x101a672c3c119d6 0x33941e084eb08e6 0x1bdc7154ce588e6)) (q (w 0x360407c8ce499d7 0x1b403487dc81f3 0x39740098a1099cb 0x284623988351a12) (w 0x3bc5098ce504b5 0x172c5cc82df05c2 0x74c0f18a1112ee 0x273433388f711be))) (q (q (w 0x2e62508c1770ab2 0x1ed2722c26b05be 0x27fc3f38e4f89da 0x284444484ed160a) (w 0x360457980f912c2 0x3e621e80d108e6 0x28460808d5b1201 0x300c3fa806d0e29)) (q (w 0x22640f5830d05aa 0x152458a810112ae 0x300e34c825c95e7 0x25ba6c0c2d51135) (w 0x2bcc46f81eb19d6 0x10f40688a110992 0xf6c5ee4a1181f2 0x394c12c89030402)))) (q (q (q (w 0x1fbc3e0806914be 0x356c06f8105173a 0x17340f5830d09f2 0x199c239890110ee) (w 0x13e42398aee90ef 0x226c37b8cc895e7 0x15d25eec1c70386 0x2f7457b4cc99b9e)) (q (w 0x2c544ff896f0fce 0x22044ab84f9173a 0x2e5c5864af788e6 0x2c5434f887f09f2) (w 0xf6c2a78584961b 0x297c4ac82010e2a 0x1a43e08e5304b2 0x11cc43f87f5173a))) (q (q (w 0x26044bc4b9d8b9a 0x1f7c0348e5304b2 0x26042e683d09303 0x123c3e08a5f1636) (w 0x17345868b9d09d6 0x3d408284c915ee 0x199c239830701be 0x10f407c8a1110ee)) (q (w 0x324c1e8498181a2 0x25bc5ee8af307b6 0x22042648957162a 0x284443b898103d6) (w 0x21de07c843d01a2 0x297c2c2854f0e29 0x2584276848f0f82 0x394c4bb83db0992)))))) (q (q (q (q (q (w 0x356c06f81050fba 0x96410088df1112 0x17340f5830d19ca 0x11cc07c887712da) (w 0x248c3fc40f9887a 0x158c31083f48e2b 0xb7c50983a490ef 0x248e33386fd0612)) (q (w 0x31e24c0c4731319 0x196c2c98de1054a 0x28467228b990432 0x2f42579c5cb16f1) (w 0x159a576caed149e 0xf042a883db1bc6 0x16542fe88b095ef 0x10f467680f8961b))) (q (q (w 0x78c3338a109637 0x28045824a118b96 0x280650087b4973b 0x393c4ac4bd1960a) (w 0x27fc3f38af31106 0x11cc1e08d090922 0x3022579c6670992 0x1f044e586d70dfa)) (q (w 0x29442488d5f0c66 0x2bcc23983c11a12 0x74c58d80df0202 0x2bce21e80f91246) (w 0x1f6405b83711b01 0x2c34170896512de 0x199c24e8b991422 0x1ed2508c1e903c6)))) (q (q (q (w 0x324c5bc4a05940a 0x11cc2768a0507b6 0x4045084b1b8cce 0x13244ab8b1b1102) (w 0x1bec45f4a1188e6 0x255c2768a048df7 0x275c08088810df6 0x284433b896507b6)) (q (w 0x11cc4918af31202 0x1bee07c843d01a2 0x2b1a2c3c1eb0b0d 0x161c0368069076e) (w 0x1bec2e681eb061a 0x3e421e8667090e 0xc36301831481f3 0x395a21ec90b1206))) (q (q (w 0xc46e7458798ee 0x1dba37dc5790aea 0x9aa107c3e3041e 0xc2c18382df03c6) (w 0x1dbe37b897887c7 0x23c2491c5ef18c1 0x239c3458a118992 0x172c4c088ea958f)) (q (w 0x350a4c0c68b11e2 0xa7c11780a70c02 0x2bce12c825d056a 0x80410f8bb111d5) (w 0xb6a579c25915e6 0x2c6e02c806f163a 0x23c466f81d315e5 0x26044118a5f0d16))))) (q (q (q (q (w 0x2c143e086cf0f8e 0x13ac58d80d108e6 0x153c632498181f2 0x2c143e387ff1302) (w 0x23a42398ac709d6 0x7fa4c0c0f91626 0x96c13e8de10006 0x2b1e322864104b2)) (q (w 0x2bce27f85090019 0x260607c898111e5 0x2c5447a86751189 0x34446e84c911ce) (w 0x260433185cd11e6 0x231634580f911e2 0xfbc10c861f0b21 0x12324c0c6771bc2))) (q (q (w 0x21dc4f147fd8ffa 0x11cc4748b130aa2 0x284243bc91911d6 0x3a24f1c68b01f2) (w 0x1eb443b8a118dfa 0x266c3e787d3134e 0x1a2c47888c50cc2 0x360c2cc487781f2)) (q (w 0x1c4c4ff87ad160a 0x397400a87cf0fa6 0x2bde2398af7131a 0x360a58dc6330831) (w 0x23aa58ec43b0f4e 0x46c0918af71422 0x34446e88f710ee 0x1a2c47888c50cc2)))) (q (q (q (w 0x2c4c47489e311ce 0x1804409487781f2 0x246427484dd1586 0x208c3f283f50f6a) (w 0x23c43e986cf0f5a 0x2c7422f85590d16 0x2bd4508891895ef 0x246634588f10cc2)) (q (w 0x248647589211669 0x2b0c0e0860118ad 0xee413d86331242 0x2bdc4058823109e) (w 0x23d448c87d315b6 0x23c422f86b511ee 0x198452d49198d16 0x21dc2e689191243))) (q (q (w 0x2314068868b11e2 0x34607c89e311ce 0x1b5207ccc8f0919 0xf745e64295852a) (w 0xf3c55748778946 0x202c4278b40918b 0x183c24f87d315b6 0x37a42c943e187c2)) (q (w 0x246629689948c1f 0x26566ad8b970df5 0x27823fec3c10ff9 0x278e363839f0bf2) (w 0x20d43e789ff14b9 0x15441e0847317f6 0x1244179856694b7 0x159e4ff89a70f76))))))) (q (q (q (q (q (q (w 0xffc0e98c711a11 0x16421b820104b2 0xfe41fa8bb1190a 0xf6c2b387a9100e) (w 0x344239855114b6 0x37c69f44378782 0x29760978e2294b7 0x2be257bc60108dd)) (q (w 0x18541f74b35843a 0x6fc3aa86ee9683 0x2f7c2a58b6a8eab 0x37825eec0df179b) (w 0xe245714bdf843a 0xca437189ba95c7 0x172c5fdc21d1a8e 0x109c0368ab098af))) (q (q (w 0x318614f822e9563 0x25aa632c25d04b2 0x18244428a2b0bc6 0x317c4ba83730c02) (w 0x2e445cd899719ae 0x27fc4d98973109e 0x22844cd87cf15b6 0x1a7c1d381150262)) (q (w 0x25d42e7843692e7 0x212221bc68b12d6 0x29244cb8d791882 0x351c19482e506ca) (w 0x13d42718437043a 0x11cc4b583c1080e 0x2bac4438ca9074e 0x10de34580d10d3e)))) (q (q (q (w 0x25d410e81cb19a5 0x1a7c4b98437097a 0x3444af86f91312 0x26ec6c841cb8d16) (w 0xd9430085cb043a 0x2e6c4cb8cd712b2 0x1a7c4cd8adb109e 0x45438086f712c6)) (q (w 0x2b8c163839a886f 0x12f44ac497386fe 0x1bdc4b18b350d3e 0x72e0e584370e02) (w 0x6b672881ad0329 0x2bac44380ff0a96 0x228437a869f01a2 0x1a2c37c89890a92))) (q (q (w 0x393221bc68b12be 0xf043e44ae3858e 0x31e40e985c912d6 0x25d410f8ae304aa) (w 0x29240348547061a 0x32a45ee8bcd01e6 0x228421b8aeb110e 0x1be44c4869f0a92)) (q (w 0x344239895f1212 0x6b221bc1cb0d16 0x11cc1e0840709b6 0x1f262aa8dba835b) (w 0x1a640d6895703da 0x21fc4ac8e3f0d2a 0x1b434f8aeb061a 0x226409781290fea))))) (q (q (q (q (w 0x23fc37b89630a92 0x3440e584370e02 0x2f045608e5a835b 0x26023fac47310ee) (w 0x255c2aa8aaf0802 0x32dc3fa83b90782 0xb5402c886308c6 0xe9c24e814d1ada)) (q (w 0xc344ac85491132 0x35d23fac0d112c6 0x38b46e281b7009e 0xb1c509839915c6) (w 0x38fc0a5821f04b6 0x1a5434986990fea 0x2bac43f85491132 0x258c18689590d3e))) (q (q (w 0x6b438088ff0dee 0x6b606881cb086e 0x28aa0e5c6091455 0x261a186c4f509c6) (w 0x6b634581ad13be 0x101a21bc45f1405 0x392c0d644078782 0x32ec0ce89ce8feb)) (q (w 0x7b43e48c6490ef 0x12d44c647c98cc6 0x45421b44b588be 0x21dc1788db89303) (w 0x271c246849f196a 0x27fc367889d0ede 0x14dc3f387e5166a 0x13ac239845f096a)))) (q (q (q (w 0x335c3108b3890ef 0x188627584730d3e 0x1bdc068897310ed 0x260421b81ad0fea) (w 0x1f2221bc1ad074e 0x180466b47c98b9a 0x24043f28ac31396 0x2c5420387b5087a)) (q (w 0x14da43bc4eb08e6 0x27fc4e587e70c42 0x13ac239848f0f82 0x189c1dc856e8c43) (w 0x208c300848d0adf 0x1f9c3f58ac313fe 0x12d429b896f0ede 0x11cc43b845f080e))) (q (q (w 0x6b427587f50dee 0x2d3c4364437886e 0x3fc3da8d5309b6 0x4c471088a310ef) (w 0x1e4a4b9c3110256 0x2c745e983f50076 0x27fc23989cd12da 0x117c3e987ad0f9e)) (q (w 0x33943e487dc9303 0x25da3e4c12f0252 0x313405b86011586 0x26043e488a306e2) (w 0x2b6c42780d108e6 0x2ba444489731216 0x1f3c36789ff0fca 0x34423981151336)))))) (q (q (q (q (q (w 0x10dc4f587f5074e 0x33a23e4c1ad0d16 0x12f41ed898d0c66 0x2cd44bb89738c06) (w 0x1a9c40849cf8dee 0x1b4c1398c7b0bea 0x18042748d430c4e 0x213c2ac8ac30f6a)) (q (w 0x2b6c4c088230fca 0x25dc22f87d30d9e 0x722408c47312e6 0x1f9c5e9853f00be) (w 0x12443e389ff0f5a 0x37ec3a88c710e26 0x13b427484dd0b32 0xf5c22f83a708e6))) (q (q (w 0x27fc348848c8ea3 0xf5c3a885370fce 0x127c251811b0242 0x117c4b988111336) (w 0x242c16983a708e6 0x27ac3e489cf1023 0x3443458473086e 0x2c420d6c7f5035a)) (q (w 0x1fec484438d871a 0x1f2669a8886886f 0x15243fac24f1141 0x1fec71589888ff7) (w 0x6b44c38e351212 0x34bc24747fb8d16 0x273e0e38a529303 0x1572501c67b17bd)))) (q (q (q (w 0x2b1a529c5cd0cc6 0x19ec10e8a0317de 0x294c2e580e90c8a 0x1734331869a9583) (w 0x2b8e33180e8958f 0x2262588c4c912b1 0x258a5cdc549049e 0x132447f8b9b1c56)) (q (w 0x2e6e3fd81ad1c6a 0x11cc5cd84eb080d 0x8f410a877a880f 0x19243218c011c36) (w 0x8f62ae8649186e 0x1dee2ba81d30601 0x17345e6c4c912ad 0x1a6c33a858c97bb))) (q (q (w 0x2f765ee8bcd0cc6 0x10f25efce351201 0x2f7c3318a5301d2 0x101c3fd81ad162a) (w 0x38ac4b7443d9736 0x6b4203843d186f 0x1a6c25a8d5e880f 0x11cc20385cd0cc6)) (q (w 0x2e6c27587fb035a 0x38d44084407887a 0x6b406884c912c2 0x262a21ec4070ff6) (w 0x101c21e87fb9c56 0xf5457b41ad835a 0x6b437f895e880f 0x2f4a21ece4b0d16))))) (q (q (q (q (w 0x1bfc2654811969a 0x2d3626e875695ef 0x266a5cdc8230c61 0x212436b48e191c2) (w 0x31961f7859a9883 0x3ac443850b1601 0xf042484c7781be 0x1f3c4ff8c77190b)) (q (w 0x6b406884731336 0x1a2c4af8559087a 0x22840908908991f 0x257c6478d991c6a) (w 0x323e345843d035a 0x2282649cc710b31 0xb34127886b1aa6 0x266c36787e5074a))) (q (q (w 0x323c345843d1953 0x339630a8aa4991f 0x33a63458e351211 0x323c67481210fe9) (w 0x28fa647c68b087a 0x5f2674c3a50586 0x19a4674417d830a 0x6b421e8c8f12d6)) (q (w 0x142c3e44c8f8d16 0x24240908c8f09b6 0x257c6cc88a11c6a 0x1a2c21e81ad01a2) (w 0x22840908ca88f93 0x1f2471a8909049e 0x1e5a21ec43d0d16 0x323e1a187c984ea)))) (q (q (q (w 0x1232654c3dd07e9 0x1d443da4d2f9926 0x27fc36787e715ea 0x207431347518f82) (w 0x1bf421e4d6d8876 0x3a458841ad835a 0x1eb465487929aeb 0x11cc3e787d313fe)) (q (w 0x1c4c1d74ca98782 0x36246b483c30782 0x159c34e80f89ad3 0x2bd207cc9ff134e) (w 0x15441e080f90f9e 0x159e1ed866108e6 0x2d163138b450a7d 0x3e26c0c4c911fd))) (q (q (w 0x25ca07cc5510782 0x38d44814d8388e6 0x366633080e91b06 0x34423980f91551) (w 0x3e60d68bdf035a 0x3e44818d0112f1 0x3a46cc8d110b9a 0x14e207cc1ad0cc2)) (q (w 0x117c4378bdf838a 0xe9467482cd09b6 0x22944e986cf0fca 0x19845638675049e) (w 0x36642b38c369b33 0x3440d683db1b06 0x354c4334c3781f2 0x1b3c3f283a5059a))))))))) (q (q (q (q (q (q (q (q (w 0x93c376889d0942 0x6b40748473186e 0x30de07c83110cc2 0x2f8e0908be31899) (w 0x1f3c27280cd06c1 0x2f6c10783e10fae 0x336090837113a6 0x7341d286ad1425)) (q (w 0x33444c41cd8cc2 0x132443f824f01d6 0xe9c06881ad08e6 0x33607c8c3707b6) (w 0x1f4c2f388230c55 0x274c23186030d8e 0x284c44c88630d5a 0xf6c330824f039a))) (q (q (w 0x3341d282cd056a 0x35d40d680f9186e 0x33661b8661035a 0x3346ba856717b9) (w 0x6b40688661186e 0x3e652f815a819b 0x12820e6c1d70af9 0x1324466420f95fa)) (q (w 0xe7c1508a3e86c3 0x139626d83e1874a 0x159e0ec83c11499 0x15f64ac8acd12ad) (w 0x198423985670992 0x274e1b0833505a6 0x1d9418d870b0495 0xd9424687cb1646)))) (q (q (q (w 0x2c041cf82b509b6 0x15640ec83c1074a 0x11cc264857d10fe 0x37c19a82d30cc2) (w 0x1c2e1b089d301d6 0x12843c9811b0ea1 0x275458e8ca90946 0x171c46783c108be)) (q (w 0x11cc46880991a66 0x1d5c24f4751874e 0x35a43bb86a50d9e 0x274e23982fd1b12) (w 0x127c2478b4d0921 0x1ddc3bf86cf14b2 0xd140e649d588e6 0xcd43e587c11646))) (q (q (w 0x1d5c457863e868b 0x12441b184dd0d4e 0x1e541a28ae9091e 0x75c3898705075e) (w 0x274c4ea82ff04ea 0xcd42b3811b0246 0xbfa13ac47305a6 0x1f5c39082fd0f92)) (q (w 0x266c276836906de 0xb4c13a819f11c2 0x116c1fe4275866a 0x30bc3528db907fe) (w 0x1b3c41487ad093e 0xb4c23987c10f8e 0x2b34440434598e2 0x2124531445b9106))))) (q (q (q (q (w 0x166424686911b7e 0x115c176849e8c7f 0xe7c1b2863f07ae 0x11cc0a68059068a) (w 0x45407280df05a6 0x31c41d7812318e2 0x1e4a176c3a70246 0x1d6c4ff86cf185e)) (q (w 0xe9415a824b0eba 0xcd4239814d00b2 0xbb41e081d901be 0xbb61d381150246) (w 0x9d41768c0911c1 0x1ad43858751066a 0xb4c1d380cd0cc2 0xcc412542759b06))) (q (q (w 0x81c1ee8b5885db 0xd1602783ee8663 0x240a31fc1d91a11 0x1a4634d8d330cf6) (w 0x136c385cb9d0a6d 0x1e563f387b48ea3 0x1e4c63889ff0b32 0x2c74654849f07ba)) (q (w 0x1e4e1e0847308be 0x274e48185c71201 0x7140ac8c3b0ead 0x136c4328a0500c6) (w 0x226c5808b7b08be 0xd9406f83a708e6 0x562432c39f06fe 0x27562bd81598772)))) (q (q (q (w 0x17e426d80631b4e 0x318c51f845f10ce 0x13f443285c716f6 0xe7c15089d306ee) (w 0x1a443c9845b074a 0x9d407580e50cc2 0x233a22dc473074e 0x116c46885c70f26)) (q (w 0x9d40668691074e 0x118c16d445b8cc2 0x2dec26d886300c6 0x23fc2be85c71602) (w 0x116c1b0895910fe 0x1a4406f80eb0992 0x116e3308275019a 0x123a3c9c46117ad))) (q (q (w 0x2e6a432c4731402 0x2b7c365884d0bce 0xad422f886509b6 0x218a432c661074a) (w 0x1f1c3d68c1316f6 0x255c47f83c10922 0xd8458885c70992 0x11cc348845b10ca)) (q (w 0x360c06682750cc2 0xd860aa877284eb 0x200c3fc876501f1 0x3e62a881d90aca) (w 0x1ba422dc8b31345 0x16442b814c8d23 0x25bc22f82db1952 0x22bc3c542db8b8e)))))) (q (q (q (q (q (w 0x11cc10483351592 0x1eb4594485787b6 0x127c43787d300c6 0xf6c42b890d16f6) (w 0x315421982db12f2 0x28fc26d85050a26 0xe941cf83650542 0x11cc46d888b12c6)) (q (w 0x198434d80eb01be 0xa0458642db8992 0x21965078857874a 0x17e44e848af8cc2) (w 0x22be3308a0f115e 0x1a6c2e888b313a1 0x18c59449d18cc2 0x33445782da93a7))) (q (q (w 0x278409088a485b7 0x1b1c140839f16b2 0xf6c1d282d30412 0x357c46d890d17c2) (w 0xb6c32586750cf6 0xbac066866108e6 0x159c5bd8be085b7 0x2944031863b10de)) (q (w 0x25bc49281d91022 0x1f02408c2eb0b8e 0x28fc26d848f1a1a 0x11cc1d2839f0542) (w 0x236c4b1881112f2 0x1324330869b08e6 0x204606682db115e 0x2d6409089e31149)))) (q (q (q (w 0x18fc169820912de 0x236c4868be107b6 0x192c33a867b1abe 0x198423982db1022) (w 0x9d417583a7019a 0xb6e527883a84eb 0x1aa4373844d183d 0x20465fc85fc8c7f)) (q (w 0x21d241dc47317a1 0x20ec26d84ed1602 0x35ba43ac8e711d2 0x21d45fa830717ee) (w 0xf0457648758cc2 0x21d62648874924b 0xc1c6b7856d1449 0x25cc4754a258cc2))) (q (q (w 0x21d42e38a25149f 0x21d6330869b08e6 0x23d44928a2512dd 0x198434d847310ea) (w 0x239c41d88e890eb 0x289652788f491cf 0x21d433b847313ae 0xe7c41289e090eb)) (q (w 0x136c51f4a4f9bfa 0xa845ca866111ce 0x2dd2473c3a5073e 0x209413586ad05be) (w 0xa8447385c7144a 0x1a6c239839f074a 0x23aa473c4c90cc2 0x23a458988c10e6e))))) (q (q (q (q (w 0x48444848bf917e 0x23741048bb913c6 0x230646088f511d6 0x220c4818d591139) (w 0x1eca2bec9730afa 0x243445282090242 0xd942be88db1abe 0x40426489e3073e)) (q (w 0x136c45f85591182 0x11cc24e84870d92 0x19ec33b864b0cc2 0x9d4066887511ce) (w 0x27442e3885684eb 0x248433a8661141e 0x442066c0cd04ea 0x1bf406642759bbe))) (q (q (w 0x15f631d8a50819b 0x76c4ae45678ace 0x180431542118422 0x7641e085668c57) (w 0xea61d48dbe8acf 0xca231dc37111c1 0x180405347b38556 0x2b6c4278c8c90af)) (q (w 0xa044d148759336 0x22fe1d28a0f073e 0x260a460c6fd115d 0x1bf443a88af915e) (w 0xbcc1254875819a 0x214442487650f76 0x16412986db11a6 0xe7c0a682b506ca)))) (q (q (q (w 0x17642ee80df074a 0x25cc4b842538bb6 0xf0469f42f38b8e 0x94c179896711a7) (w 0x175c33084730d36 0x45406686fd0bb6 0xf0452d425390ea 0x11cc1798967124a)) (q (w 0x2c1c43ac5db0bae 0x33437e825311da 0x2386155861c84a7 0x33437e8253115d) (w 0xbbc70487f884a7 0x259c1e088d3193a 0x11cc460898305e6 0x94c34d85db0bae))) (q (q (w 0x94e06686fd0cc2 0x198434d8875115d 0x33412988ed0dfa 0x160c18b86da84a7) (w 0x1f3c40388490942 0x19445988d6e85df 0x23b450684db13fe 0x176c33d89051afa)) (q (w 0x1bf432584730bba 0x17642ee847305de 0x25c433a89830bb6 0x94c33d89050cee) (w 0x19845bc40cd819a 0x2612129c0cd0b3a 0x266c3678ce90fca 0x170c468824f0dda))))))) (q (q (q (q (q (q (w 0x1bf433d86770cc2 0xbbe12980cd0b52 0x33417785a91621 0x9aa066c2530cee) (w 0x13444234253813e 0x18fc50789e50856 0x19a445989a3183e 0xbce090863a85df)) (q (w 0x221a198c1230661 0x334725458395e2 0x23c463b85668bb7 0x176c4af8073172a) (w 0x10f446b84730ab2 0xbba2b3c0cd0d16 0xb4c17942ef8cfa 0x118c26d815885e7))) (q (q (w 0x21ac51f857b00c6 0x1eac15085f904fa 0x19a41cf83a51a0e 0x25ac23982f31142) (w 0x1a2c21e88d700e6 0x9f426d89d482b3 0xa846318a3f0bf2 0x118c334839f074a)) (q (w 0x2424517886b00c6 0x26242aa847302b2 0x10f446b896b05de 0x136c5c341598d16) (w 0x341c4848a3f1142 0x209406f8d390542 0x23c46fe8cef073e 0x19a42ed895f02b2)))) (q (q (q (w 0x1a2c4ba856712d6 0x182c5154159819a 0x182c3048b1a8acf 0x176e62f86d90dae) (w 0x12742438af702b1 0x142c6744159819a 0xc040e98d848a17 0x67c248817d0772)) (q (w 0x27fc285888701d6 0x1f5c3e782370e42 0x4841b882d31336 0x38d433488a11212) (w 0x16d446b896b049e 0x11cc725895f0b86 0x12742438af7019a 0x16d44b5417d819a))) (q (q (w 0x27ac4c482ef033f 0x25d40ac86b502fa 0x7ac37d417d819a 0x235c4b585551ab6) (w 0x23c42ce85c30b6a 0x121c4ba817d145a 0x2620bec159019a 0x170467e42ef8676)) (q (w 0x142e1718d908677 0x25ba2eeca1304b5 0x16cc4ab45bb8b76 0x284c07782568c77) (w 0x15546c781eb0c46 0x5642df817c81df 0x56458c897a82b3 0x202c0ad4159819a))))) (q (q (q (q (w 0x5f60ec87890ec2 0x91212bc2a50c39 0xe6c19482b50402 0x297c4e58b16848b) (w 0x2be09880ae8c47 0x1b6e2398d9f073d 0x11cc45e89a71551 0x116c4b546ed8b62)) (q (w 0x2624376839f10eb 0x16a421e46db8db6 0x25ec0ac86db11ae 0x136c39b46db819a) (w 0x8c42ac83c11342 0x16c46c146ed8b62 0x1cdc41989888e6f 0x342376c6ed12d6))) (q (q (w 0x23c437688d70b52 0x3344bd81590db6 0x1b6e2d48972819b 0x1ad423980cd13d6) (w 0x3360ac882d02b2 0x25aa0acce610b2d 0x169c4b246ed8cd2 0x1cde0f589948b4f)) (q (w 0x211a457c685197d 0x6540cc8163010a 0x234e5a982fe9183 0x374a406c80d04d5) (w 0x169471b417d82fa 0x9a413e857491cf 0x1aac28286cc91d7 0x101e10084068d57)))) (q (q (q (w 0x2d82476cbb30495 0xe2441549058c3a 0x25763568bbc924b 0x1b342fc83891019) (w 0x17dc28986c4901b 0x374c3c38d1a8d8b 0x1b244ae86ca8f0f 0x241631f890492bb)) (q (w 0x164c2c8822707dd 0x18245ec49658c3e 0x2f4a4b3c4590876 0x18146f6497395fe) (w 0x4c4712891a930b 0x75417d43938726 0x265607f8b4e9237 0x27460ca812f1929))) (q (q (w 0x12124eac4d502e9 0x66206dc0db09ae 0x19452444d7992a 0x27c1588c6493c7) (w 0x19842ca40a38146 0x28360818d8a8b2b 0x2ff21c5c2dd0715 0x19a43624a258b6a)) (q (w 0x28b61d68aaa8d8b 0x22f2517c6811b79 0xe9c09248bd8b7a 0x28fe2e18c12824b) (w 0x257211ec6f70479 0x13e4556495d8cd2 0x1d5e1d5875694b7 0x3682554c6f9175d)))))) (q (q (q (q (q (w 0x1bcc45f4aab8012 0x248e2eb8922917f 0x3ba132c5d704c9 0x19c439b40ef8b92) (w 0x26162ec89848e6f 0xa42051c2a90145 0x195c7024291841a 0x12f62d484bc955b)) (q (w 0x32da07cc5a501f1 0x7640ad4adf88b2 0xeae1d5843882b7 0x73221cc6691019) (w 0x31fc20c41cd866a 0x19b4288833e8833 0x374a087c10f060e 0x102c555433f866a))) (q (q (w 0x2aae0798b6a901b 0xeaa0adc33502b5 0xcd43c343ab991a 0x2bb62eb8ba88f0f) (w 0x344a57bc10113ad 0x1d840ad4afd9a9a 0x20443634aff94be 0x192c32b83329023)) (q (w 0x147628e851e961b 0x283a28fccbd0b09 0x19f46724585989e 0x184e40d8612941f) (w 0x234a40dc1630375 0x1d743ad89cb148e 0x2c463368b4a91a7 0xcf24b9c9730495)))) (q (q (q (w 0x1e2219ec2090b62 0x1eb43a34b139046 0x2c5e4d581988e8f 0x16be46d85af12f1) (w 0x2c6e326865b0659 0x180419983650db1 0x4542cb846f0cb6 0x272c24f84a107aa)) (q (w 0x169a598c6850d9e 0x16cc44045a78b66 0x2d361578cd28b67 0x18fa5a7cc510a7d) (w 0x14443654b538702 0x2de620b83c696eb 0x43603c810d0331 0x58c0d584670175))) (q (q (w 0x119e04e81be82c7 0x6fc5c3c4410181 0x315c57c4b95813a 0x14c4634af9843a) (w 0x211a501c5cb1406 0x9aa5cdc5010a1a 0x18045054b9d8542 0x1f9423786cf1396)) (q (w 0x2ea65b7853f07aa 0x2ebe10e86851bcd 0x21625d9c45d0c4d 0xd94300846f1376) (w 0x2cc431a89a50da6 0x1b4e4e586cf0d0a 0x58a42ccb4d1109 0x1a94267416380f2))))) (q (q (q (q (w 0x17ac5d944cf88f2 0x299a2f5cc5b07fe 0x2cfa442c35506b6 0x128448e8479144a) (w 0x2cc6367843b144b 0x3642199c2e30665 0x18041b2859b0cb6 0x129450589a507aa)) (q (w 0x1a1436789cb0942 0x101e2038a0a969b 0xec207dc0fb16d5 0xf341e4800b001a) (w 0x2ece029832896d7 0x34a109c7090425 0x1572069c1d903aa 0x34a57cc5cb15f2))) (q (q (w 0x34e18888f705a6 0x14c25dec3651385 0x16a5ecc401080a 0x11e4250405b88c6) (w 0x1c1439a80f097b7 0x17cc48340f1874e 0x384422e86310c5e 0x47c48e445d967e)) (q (w 0x11ec54545f38e1a 0x1a9427083608e6b 0x80c564436188f2 0x2fa424f4a8b86de) (w 0x166c228805697bb 0x2f7436c4bf587d6 0x25c05d4bdd934a 0x247e036891e97ef)))) (q (q (q (w 0x20aa5fcc12318a5 0x39c3884bfd98c6 0xee451f40e181c2 0x307e2a381be9827) (w 0x1782070c0e11109 0x291c6cb4c2f85a6 0x270c3a4878502f6 0x48416982eb0f9a)) (q (w 0x1d263408b5282f7 0xe0472385010d91 0x30de354866b0d02 0x70c4e1817b0bbd) (w 0xd941c382d31142 0x2d4c31f89090f9a 0x221c175867d1222 0x27120bdc1d910e6))) (q (q (w 0x14b448c8b9b0bee 0x2f2c5f584a48bbf 0x2fae230886696a7 0x2e540db8a91037d) (w 0x78c1844a918136 0x9841318396972b 0x313e19a8098872f 0x2da2628c63d093d)) (q (w 0x147a402cbb1100a 0x147e5ac831d0c72 0xc1c32b8bed0d8d 0x2d665fc80e08d8f) (w 0x166a5d8c2091761 0x314e30c822507d6 0x31562e185a911a1 0x29ba62dc0df1601)))))))) (q (q (q (q (q (q (q (w 0xdc409089bf081a 0x6760ce8124881b 0x1f0a614cc290bf9 0x18d436d47c38262) (w 0x89c6c844bd897a 0x382c28888528db7 0x214e33583e116f6 0x18c436b82b518d9)) (q (w 0x1b2c36485e70d3a 0x319622f87b509b6 0x126a636c2090c45 0x2ef431f4c778212) (w 0x424363851a977b 0x31bc24d46c78cd6 0x2b2c0cc8d5d0caa 0x3276288866b0206))) (q (q (w 0x17ce48e81190be5 0xc0a27dc76709f5 0x5323b3c1850302 0xf145e94ca980ca) (w 0x2b2c6ae4cb780c2 0x1cd41684cbd8a22 0x13841ff8b311ae2 0x1ed421d8cb709e2)) (q (w 0x272c64686cf1ae2 0x302e605882a85a3 0x15542e94c8d86fe 0x74c65fc57b0aee) (w 0x18c412583b90bce 0x2f5e15f806317ae 0x339662f85f308b9 0x2892646c1311919)))) (q (q (q (w 0x39940784a2587ae 0x33f62058b7299d3 0xf1a671c11b19c5 0x5e1fd83f5002e) (w 0x11ac210841d0ae5 0x34362d689789a13 0x142e2ee83770a15 0x2784223844b0379)) (q (w 0x346e00181ef0222 0x34ce328865b0221 0x2e82512ca250949 0x1a146e34d398c02) (w 0x31c0784d3f843a 0x25d407c88f0818f 0x2c6426388d712d6 0x178414780e09ad3))) (q (q (w 0x17419f8ae11b2e 0x221c59187650e42 0xb4c5ba880f100a 0x23c42d28bb10412) (w 0x2c644b588d712ea 0x25d2147c3a7098e 0x1ad44f58805897a 0x179c147480f8dfa)) (q (w 0x2c644078d690bae 0x17840708ce8851f 0x81431e847b1b2e 0x2f2c3d7898d0416) (w 0x1fe440087210d9e 0x7642d288e71006 0x25ac46b897511e2 0xe9c066895f12f6))))) (q (q (q (q (w 0x1782102c5e71632 0x2e6a070cd9701c2 0x12f44c489c50e92 0x131c4ba8909040a) (w 0x81658c880f051e 0x26418884c70f99 0x30dc05789048133 0x12f44c486810702)) (q (w 0x26426389751212 0x2c6424e880f040a 0x2be39787748133 0x2666bd84c50131) (w 0x816363850d1341 0x26658c880f0131 0x208c65b836119c9 0x1b3c4e5843b153a))) (q (q (w 0x14fc3f287e90fd6 0x24a470588531142 0x2c6422f85bd12f6 0x1f34443817b1312) (w 0x2641028c9d11e2 0x2c644af88d712d6 0x1ed43b3853e8417 0x269424f428f88be)) (q (w 0xa3c3f286cf1396 0x2b84100846f07aa 0x18040ec87650e42 0x10621b0c5bd1a26) (w 0x1b5c53186330d4e 0x182c1b0880310a2 0x7642de89671a26 0x209c4288c6486c3)))) (q (q (q (w 0x14362de866b0fe2 0x269c48483171661 0x1843f387e50da6 0x2b84125828f0402) (w 0xd8428687650e42 0x25ec49488f103b2 0x81444685bd1632 0x235c64e888712d6)) (q (w 0x81447843619632 0x82c1b0898902f6 0x25ac4af80990baa 0x27aa0bdcb1911ae) (w 0x2cc2102cb190d6a 0x18d44d389cb0626 0x1ed450287e70fca 0x26b469984db07aa))) (q (q (w 0x82e32e80030022 0x1cd465b87130bd5 0x272c54e88230c02 0x1fa43f585910d9e) (w 0x1ed421983eb0fca 0xa1436684db1736 0x19ac52481fb006e 0x25ac2de897b1252)) (q (w 0x346a189cb1911ae 0x14045cd88a102e6 0xc10589ad081a 0x196c32e82e10626) (w 0x2c444eb83070cae 0x3164511851b1212 0x25ec494866b019a 0x43c1758b1912d6)))))) (q (q (q (q (q (w 0x5ce58c895f040a 0x5540ab83dd0249 0x1a94270877315de 0x3394450412588f2) (w 0x9140318c3882ab 0x298c0aa41578736 0x98c0ab836506fe 0x32dc598811517fa)) (q (w 0x272c21d8a9d1046 0x1fac3b289a70d9e 0x1fc43f387e50fd2 0x5562de897b1252) (w 0x71c4508c8d10d5 0x117c0aa853f0386 0x1ffc50382d082ab 0x1ddc3be877f0f5a))) (q (q (w 0x2a2c5ac41578b7a 0x17846cb87f11646 0x1f341698157051e 0x327444381551212) (w 0x7644bd892912be 0x27ac58c896b11e2 0x26435a85d502e6 0x2660bd8b1911ae)) (q (w 0x2620aaca630bb5 0x7a04cc4c5098e 0xf14073807500be 0xef4515401f83be) (w 0x99420c856303b6 0x298c36b860b0c66 0x187202fc5b50db2 0xf0456740758892)))) (q (q (q (w 0x134c28a41578b6a 0x315c5208d1082e7 0x29420bdc21d0b96 0x16f41e089e90c7a) (w 0x12ac532420583b2 0x16542b68bec8417 0x9161a78a871162 0x23ba147c5e91371)) (q (w 0x139c07842d18406 0xe9c3868b3f1c26 0xd862e18d428627 0x8a21dec6431255) (w 0xf162c9859100aa 0xfae325865117fd 0x10de0668437130d 0x12ae0758a4b1865))) (q (q (w 0x139e0eb83c31499 0x217a286c5b70ad1 0x334472451b80c6 0x334513456d91c6) (w 0x13244a845a592a2 0x17ae1e08c8a8bb7 0x65c0ca80290111 0x25042e088c88053)) (q (w 0x3345b345c18992 0x2c644a8461d9946 0x1704345466b819a 0x12fc33584c91282) (w 0x131426486ff1c6a 0x19ae30486d88b83 0x1b1e30a83e71b25 0x284a0eec1dd0ac9))))) (q (q (q (q (w 0x1642369c32f05c6 0x1cbe33b85550b8e 0x5aa3b3c37f1411 0x99c16747738d5a) (w 0xd7448d477584c6 0xb9409e80dc8f9b 0x33447d480f8906 0x118c5eb485391fa)) (q (w 0x1dc440a85f49163 0xf6c2d48b528beb 0xb7460748158d9e 0x23be561893891cf) (w 0xb7411388b50615 0x13cc5cc887a9237 0x117c40a87e50a6e 0x250c48d893b05ba))) (q (q (w 0x19ec4738a8d048a 0x1c8c26489370cce 0x251425e893a848b 0x22d2122c2450e46) (w 0x9147348147165e 0x23ba122c67b05ba 0x1b6462f860100be 0x1f944d389cb0876)) (q (w 0x243c22f853f0fce 0x251202fc1c3127a 0x914471805f1156 0x1c8c33d832d06ca) (w 0x225202fc4c9126e 0x17e33d805f187a 0x21ea40ac67b1879 0xcbc1138a0d00be)))) (q (q (q (w 0x1bf45bd405f8cf6 0x225245ac1c710be 0x49437e8e0b19ca 0xc4449e890f1662) (w 0x1f9c4d388c90b86 0x1f9421d89cb0d9e 0x22d429f87eb1046 0x171c2bc412588be)) (q (w 0x239e32d8649116b 0x24e456e81251285 0x1c8c57c893711ce 0x44018802f0992) (w 0x192412281770226 0x496368805f05ca 0x213c50384e50f69 0xf5438a48e78c92))) (q (q (w 0x18cc353859b0832 0x298c4d286010c16 0x239c33586d90dae 0x196c48787230d32) (w 0x172c46481d90b3a 0xca41b2805f0cf6 0x49443d8a0d044e 0x132449b824511c6)) (q (w 0xc1469c859a8cd7 0x274a38ac0650092 0xf54425885f153a 0x1a642cd899716fe) (w 0x117c38a8bf50c3e 0x16741b286d10cf6 0xca41be85cb1192 0x132449b48e7844e))))))) (q (q (q (q (q (w 0x19ac4a188e711df 0x283402f82e30cb6 0x165a335c12510f6 0x19ec33588af1cce) (w 0xca4368805f0cb6 0x49443d8a0d044e 0x112415789648cd7 0x171c39488af0982)) (q (w 0x89c194866b1272 0x1b44092887b141a 0x49602f865b0cf6 0x1924335ca890d35) (w 0x1a6e092867b00be 0x195c19085890dcd 0x251434d86991a8a 0x51c33d805f024a))) (q (q (w 0x49633d866a80bf 0x251409286951479 0x49434c8a3c824b 0x1ac42f4125928a) (w 0x1daa2c4c1c5029a 0x17cc62f815506e6 0x1f944d386cf1396 0x243c2c4853f0fce)) (q (w 0x1626008845f127a 0x1f6c2c48e0b1129 0x2ff41368329044e 0x1f6c38a814c8cd7) (w 0xc841bf88950b12 0x196c172866b06ca 0x7642ce805f0cf6 0x91447185c71272)))) (q (q (q (w 0x1c8c09285cb1192 0x9b4264893708be 0x1c40a6466b97fa 0x22542c48b7f0d37) (w 0x19ac1978c3d044e 0x2ff4130826304da 0x1674092805f0cf6 0x238c2e3893903b2)) (q (w 0x1c8c2e588c9048a 0x217a2c4c4c9126e 0x2d343f28b7f1aa6 0x24dc192837706fa) (w 0x45439181250992 0xe7c2c48131112a 0x19845c445898d32 0xe6c11182ce8cd7))) (q (q (w 0x7146318c671752 0x66442f80810056 0x11e459f4715932a 0x1b3c21d84a1123a) (w 0x1ed44db87e50bde 0x1c5223cc45f0d3e 0x117c43d847909b6 0x24f448781491716)) (q (w 0x225449a811500be 0x4409281390262 0x250c09a812b0fb6 0x91447185890cd6) (w 0x89c6aa8bee88f3 0x664040807d00e2 0x17c33d8bfd029a 0x4943688b350b12))))) (w 0x5f88f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421964425521710937873090705925288419704836),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(11,812186592599971418776158175302),(15,15385039450175134900229),(17,12147826821),(20,8117486221324723634320),(45,1477237857079926791),(47,616563963147724377903659229268),(57,15099961385),(58,131407076188334),(67,11990861078954968186946),(69,8154397711225463095432),(71,136354542321748),(74,15089787958356128948230),(76,1139536064345866327),(81,74357461319992923332534415),(82,571993285661066193087746924678),(83,9187550532977523703905),(87,1373656164356964396),(91,572013783364026430),(99,3099179117818564100100),(100,4686035995259021467703),(101,10404368998033204142103),(102,16979255381),(104,6235476935654773530676),(105,3456759799952352037430425803351889702669139972),(108,100067639189659),(109,117661972979867),(112,419245490366227132103114929496340761387014),(116,1153058410180960425),(119,1139537714687156393),(120,3099179116718851145732),(124,32644797613768524266119209),(125,990909026681462931),(126,959366236432547868),(133,99517144998021),(134,990909026547146885),(135,139102516584605),(136,609136625549358428175966994566),(146,1121512867729752148),(147,13577272056596035665965),(162,14295670953),(168,13208620918393929523301),(170,63477857651017443275911757029347459103),(171,1878069770869022805),(172,76775866388575340004229286),(173,108209781791927237838544937),(177,557121078272726585324201902213),(181,9224227823600260079763),(185,9298167940976408625307),(189,5172631017428201203796847507783734),(190,31133566376633557492080681),(191,139104932520105),(193,140200551833772),(196,240188175866838092727716053004),(199,86321730297989),(201,8301958157414907936913),(206,19042574055921803428151300),(207,136354743648361),(214,9482387620504831451221),(215,67405731727066671241920652),(224,1121526065091354820),(229,2576140874392338474293128824471596),(230,421971238626495623837783361260723659489286),(231,9261364524271848161428),(232,140204713033911),(238,107598382910851810972770309),(240,14295171158),(258,30528992889944591942623252),(261,118211661455526),(263,26297162094878091974590486),(264,17614340000011127101951973209923690502),(265,3300651863796167059305211869282711465090924548),(267,792729753027379335),(283,3547423),(286,1148554809747890345),(287,210015244755047),(288,14020088513048594579485),(290,1121512867730202708),(295,17181253791),(296,14094852773211485429791),(297,837764099362381959),(299,131407076245681),(303,1806001728584532012),(306,32946955232168386186657838),(308,604186074354943536044875022504),(309,12483674284),(314,4990064567963310287404147288637574),(316,126035128795205474451865645),(317,945861454095721044208134135860),(326,14462814841979846115358),(327,4686036000207494881312),(328,886458763716739079472035536943),(330,14093884496541143916583),(331,11437233557518980341775),(334,128452426897000134244352014),(347,14610298719827592028177),(349,11363757331797856657444),(360,2150098843603716459575852614696964),(362,92919404068999),(363,66498963696977144620163212),(365,103064911087296949554421801),(372,1121523314164293729),(374,106691540755986326418128904),(375,92367097372725),(377,38386604889070060102393887),(386,954842291477291049),(387,12148048020),(390,2535563671855448907461402672087084),(391,37783433354957087375491120),(393,2535563671855190644012429787316228),(394,4686036005155767115863),(403,4686036011753104982076),(404,104465886920854),(408,26297162094878091974615047),(409,9076653871010919268502),(413,125355600846953),(414,31133049957874784706830358),(415,11437445230550093045801),(418,117661570228367),(419,126035017979635242799349786),(420,113260906021007),(422,12544348973408069525524),(423,1153058409375260853),(428,1711436584052023325),(432,1657385142521823273),(442,15385147564608570753060),(452,105015642783903),(453,125906363785349),(454,9408839379524156366998),(455,9335043392732199624852),(457,9408965503957450809503),(458,9408965504507206557855),(459,1144019320927789214),(467,67),(468,32039855016569794759639046),(469,15054263609028738867262),(471,224307217989731),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(478,1103486374861070493),(482,609138438975003871658447847592),(483,11953940565911115702276),(487,116561924366468),(488,140204444549301),(489,125358554259588),(496,140754468896988),(497,1098977826559041684),(498,12027736550504854511622),(501,1112493574115811485),(503,117661570228358),(504,126457663250575),(511,15053020595190753755202),(513,112709740839044),(515,7748727289708029807471413134942230),(516,113809252466820),(518,572004985190408223),(519,120406322233476),(520,115759333092942721904467990),(521,136901480063109),(524,59152755433121046056936128967443071012),(539,74960116142588407275249749),(540,626473226191728011716364329117),(541,227057674674255),(542,9150346227178059522133),(543,15827801855187573325838),(545,139654017458350),(557,140204712960191),(558,65804250032556289873488973753290801193),(563,8191286718314182787217),(564,2150128559605231334346751075393563),(566,15034097808),(567,1071984270166769830),(572,75264155621636456389025876),(578,981902380739747986),(593,1540278906819895303),(597,309510702520548154450635014173),(598,616568497283720817802066059390),(602,463924094107836498),(604,37783433354955438108090450),(606,8523669591),(609,61661563187457257821569156),(615,15495837029652341907482),(619,9150575938799018229880),(626,140754468896861),(627,210474591724090801157195333637),(635,7305658338148367868039),(637,2515281262251981731506388558430236),(638,105015844151461),(643,139103321890985),(645,8560329682331811233928),(646,13134568224770857705508),(652,1135030266232471708),(653,954842291477225481),(654,9150598493085333971064),(655,2109625640724585885447466298687510),(657,9150589481488032718968),(665,9371954918370355814558),(676,4686035992510107934751),(681,222108194734179),(683,3837359667077674434568),(685,12101532534548837556292),(686,1153058410180968631),(687,15906668685),(691,2576140874392338483305826174320684),(694,1139528367697461300),(695,911199133069738039840481083461),(696,1108016912255041711),(699,1062977070777794724),(702,257522056684620191652565516308),(705,614065412020169060476674023455),(706,9445881522749270032589),(707,115465993148859566548385839),(708,9187528014428355616852),(709,1121500773102272671),(710,139654687866976),(714,140204713124045),(716,123314344747336099095494722),(720,38386973823954831217500180),(722,1139547061610004600),(723,126459139006569),(727,9371981909726180876393),(729,1026906485068472348),(733,9371972902526926135401),(736,16980385975),(749,123709420404822),(750,1044937379474096264),(751,5192928284428571879603474630172792),(752,93091014622876103306788905),(753,1531292599561445461),(754,86321730224261),(757,13134568226422474448981),(761,14648255073431129939972),(762,307042076882518952194490089516),(766,130307430383788),(767,138554371571884),(775,4990062092083231716643599101255849),(777,311994441502579288907440308268),(781,139654017630382),(782,9335034403677772824780),(783,139654017433774),(784,4686035998007800537108),(785,1860056472072544294),(786,136354475966551),(789,13577880057941779415088),(797,1026943868463816800),(799,9445881522749001294014),(818,66196437058138960729112723),(821,139104932921575),(828,136905774579798),(840,77380661434362020241383646),(843,93393356740225405496360968),(845,6198781630084040147076),(853,1139544861982810269),(857,1144052860663316666),(859,1107989974488637606),(862,517249969098023311461261407400700556984364),(866,9445872513899338244253),(867,9408884439714182652111),(869,140754468831452),(871,3383639),(873,9076622340315030012054),(877,1040435979809603719),(878,77682892848727232232439986),(879,136349240836228),(882,77380661420849021262217422),(885,9445881505701604614294),(886,1139547061609234532),(890,1116980128896811128),(893,73753035317191154599231637),(898,1751936540138848260),(899,8191210140077953040531),(900,1769950938648330244),(901,3726679202636424167504),(902,1787965337157812228),(903,124824616366432827151122451),(904,1823994134176776196),(905,1842008532686258180),(907,126033542186047456325828627),(908,126035128795207673676472340),(909,11400650838089163833364),(910,3800421123141765767190),(911,117108525678728),(912,3547445),(913,16710811732),(914,134152566751365),(915,1117019716415586404),(916,9187519006128649724039),(917,3514641),(918,3547409),(919,1121527164602982598),(920,1769972931565568044),(921,124826092160020613624643610),(922,188022327271443),(923,1044961021859897513),(924,81919253839900),(925,15385399766187703500885),(927,15237402448841687744534),(928,3350811),(929,1121500773102297223),(930,3547421),(931,1914087020935061521),(932,1153061709319626935),(933,572025878931292220),(935,3318049),(936,8153915797474005106768),(937,131401304367238),(938,631424986976103888759909769366),(939,32039855025580842439712786),(940,252559716987521837668862312452),(943,17281931566740608370934409412074536968),(944,3481897),(946,3547433),(947,968374537145278614),(948,14942340130748496445506),(949,1783483730447679532),(950,15237506044828867674126),(951,1157562008867946598),(952,1842030525603495980),(953,9334908288042517389459),(954,102816216842384),(956,38388006711014722944417823),(957,51180227330040376804243785458293030932),(960,12752068753),(961,2892087),(963,4685936899572397154345),(966,136901277941812),(967,17114800311),(968,15385147558010829815834),(969,12101532540045590077457),(970,27918082140),(971,37480611392548597035008028),(972,3350845),(973,9076843046387410583591),(974,1148555360645005502),(975,3252549),(977,218259904036963),(981,17181171857),(982,3481929),(983,3514697),(985,1076464776828543126),(986,23623114844),(987,136354474942549),(988,16913375373),(989,1878068121400131634),(990,80273342496875),(991,756685010740740136),(993,12282282143),(994,3449173),(996,37480611392548597034950684),(998,93091900048575593386975273),(1000,1116992766971650089),(1002,3449189),(1004,1026900988382969956),(1005,954843394345042004),(1006,1134987379439861884),(1007,1143994578694602878),(1008,262463237744553761983627837444),(1009,963850593599782998),(1014,188023401275414),(1015,819735405523927094),(1017,1035908187637710950),(1018,1153057855391072286),(1019,810728206269186100),(1021,1153060054414377084),(1022,32644834507279763912695890),(1023,3481957),(1026,1117019159948886103),(1028,3449191),(1029,3481959),(1030,999912927401312391),(1031,968374535534575763),(1032,9445872513900345065676),(1033,61147003097275227364555517762478899266),(1034,1121496924475875478),(1035,2109620680803662948188856632287240),(1037,8191340761509711290518),(1040,138005085331604),(1041,3481969),(1042,1153060604975915181),(1044,1860053722890649650),(1045,1040435979809554582),(1046,991335),(1047,59378191638545),(1048,9297978755151536250903),(1049,17114833125),(1050,3800484190580992409622),(1052,4686022493257372917801),(1053,454916894853095509),(1058,9261364533069014925476),(1059,1117012568181407864),(1065,1139528367697477686),(1066,1148549312122667180),(1067,9187523510829667180641),(1068,9371986446865275478185),(1070,108314177495172),(1074,9445881522749202923748),(1076,3579082729299831816214),(1080,77077544414117043620905126),(1081,140204712829085),(1082,9408979024649856680036),(1083,106394769992238784330866719),(1084,1116993323036344440),(1090,14905446626656480772125),(1094,2097201),(1095,4686022487209253781536),(1097,711649014467035166),(1103,117661570228361),(1107,345768760463617649278324521429855204778139),(1108,197370861011047),(1109,140200014921878),(1110,4612140914978859687977),(1111,8781695141205171814550),(1112,500950148459655934462180834273825040703505),(1113,140204712960173),(1114,75264635322576059558822052),(1115,1148555360644874430),(1116,968374537145360519),(1117,1612358492500041798),(1118,13134545706773861802025),(1119,17114833140),(1120,614084758006465189480156528760),(1122,623995532835148849703758168196),(1123,8560329705973257527465),(1129,89767427858634905227657236),(1130,116561924366485),(1135,12148048029),(1136,131407076245671),(1141,604186074354943536044875063464),(1142,103669226206949753481363464),(1143,136903425523796),(1147,1491011),(1148,14130485214428430483478),(1154,77380661434359820144066734),(1155,14610393324560650289196),(1160,77380661434360918514974840),(1162,1148518522240204950),(1164,9408956492908697215096),(1166,14648255073431129866244),(1167,1116985626119446648),(1168,140204713124072),(1169,37782953658532082238308398),(1170,1040432130780553366),(1171,127005875388591),(1175,1026920778719633462),(1176,4685968444012920029216),(1177,1144039658134380649),(1183,1657385142991847469),(1191,63473212927219888915244401959587135532),(1198,1153060608197492910),(1203,572014333119815728),(1204,262474118076930293647676858374),(1209,257520847131494173931167055880),(1214,115465033918169381509677135),(1216,3579082728200118861844),(1218,33551491928950896100589612),(1223,17181302951),(1224,1107986125795221654),(1225,1107989974220185750),(1226,120956816334981),(1227,210015244755006),(1228,1720444885032951839),(1229,188022327517206),(1230,779213455781740692),(1231,114860497212369227316109380),(1232,9445872501804106162344),(1233,17114325164),(1234,210015244410942),(1235,3416421),(1236,33249445004552116728627268),(1237,108313439240333),(1239,180875501813782),(1240,3383607),(1241,3416445),(1242,3121505),(1243,4612235516962065317968),(1245,1071984270166614182),(1246,13023973307280238501910),(1247,12655038425806047469590),(1248,188022327238678),(1249,93694961032856553415680031),(1251,1531274456680013844),(1252,4685936913315822444552),(1253,3383679),(1254,1135032458745126981),(1255,29319661241973535297216529),(1256,74961518099658103785185400),(1257,1477234008789426193),(1258,1004404982089474194),(1259,16577372308),(1260,3121521),(1261,981885336094474395),(1262,134702322122872),(1263,141303955292256),(1264,12819202207),(1265,9150242665829321703544),(1266,140204713083100),(1267,1040435979809628310),(1268,2109620692288900960889202582781972),(1269,141295700902008),(1270,1148505326489878670),(1271,140204712886453),(1272,11363464596172743024676),(1273,3137889),(1274,120958427046042),(1275,3121461),(1276,623991905946860888497117528197),(1277,2548021),(1278,13134550210373489418276),(1279,3416405),(1280,22884917340),(1281,75264155684703895750516887),(1283,3514721),(1285,14094852773213029195798),(1287,9445881522747994783951),(1288,1139547611298848937),(1289,12483698857),(1290,954868135906754644),(1291,1040435979809603753),(1292,226507784724565),(1293,990904629574475930),(1294,1724939137671037008),(1295,13614192579538177277990),(1296,136905640345652),(1297,1116974629257904180),(1298,881516675039932461544588361732),(1299,139104663568468),(1300,125355601207437),(1301,262470492037476332793191841836),(1302,32039670540121858879045636),(1303,9408965508355497320620),(1304,134152566579347),(1305,134154714259603),(1306,140754602557599),(1307,1148522370866495638),(1308,104465886945415),(1309,8120623157),(1310,17181958327),(1311,180324470693905),(1313,134152700993684),(1314,841874186793267153695102640210),(1315,3416373),(1316,1116972980930379896),(1318,210474592166826171374978236436),(1319,1153060607928737951),(1321,1153058409173934249),(1322,855784546259771542),(1323,29319845709414273399390228),(1324,3514709),(1325,4612068857384486019092),(1326,1134994527406293116),(1327,3383655),(1328,193522435891285),(1329,210015244476478),(1331,1819512527466643500),(1332,963870386419851397),(1333,8560329678483520290951),(1334,1044934630963486856),(1335,14094852773211485487126),(1336,1860056470931357718),(1337,1044931332160143496),(1338,83021986971678),(1339,968374537145335958),(1340,139100503318676),(1341,113260906135695),(1342,1143997327339405366),(1343,3121509),(1344,14020097521897922011165),(1345,77682671352606235182931997),(1346,1433767),(1348,1157562007659987028),(1349,93696436745360302525505577),(1351,13134568226422340083780),(1352,42207532655818064223487422192606650504),(1353,628941247698974383220349649038),(1354,11363568181163262910484),(1355,3449175),(1356,8191210148874180280455),(1357,13208422760010325221414),(1358,3449161),(1359,3837359667078345818120),(1360,31435650392705809076453384),(1361,3837359660480604667912),(1362,9445881522749001547998),(1363,38387896057572428341461030),(1364,140202833518740),(1365,120956950651027),(1366,1720513058646966399),(1367,76171329691790631067287748),(1368,9298226493817871474821),(1369,1477256000834158633),(1370,3023145),(1371,4612068855185597153309),(1372,1878069772278267964),(1373,1589839396126556220),(1374,37783433305410893599178784),(1375,1107986125593895081),(1376,77380439974334148487053481),(1377,1121527164602982497),(1378,1139531116677685405),(1379,1153058410315161769),(1380,11437260579666835972134),(1381,1067478470777610388),(1382,1153058410180960485),(1384,75566866777478066511241399),(1385,210562987032656),(1386,38388006895682650443800607),(1387,4686035998007800537158),(1388,136901278040116),(1389,3514711),(1390,76775202215675455448293460),(1391,572014333119815688),(1392,732891939054749636707565772838),(1393,1153058409308528809),(1394,210015244410959),(1395,76473634987712128990462130),(1396,12544222866021097578525),(1397,4612235505416387600413),(1398,6896328783197754171519024765239302),(1399,3579082729299630407712),(1400,3579051201351513268253),(1401,1013431426018943123),(1402,188022327517254),(1403,16577372317),(1404,9187577554022310420630),(1405,140204578291884),(1406,616563963479382921827368550448),(1407,128463605808585524549951529),(1408,9445872501804105965716),(1409,193520556285969),(1410,1531279404817883218),(1411,1153058410315186357),(1412,4612235513113439019090),(1413,732891939054749636707565772808),(1414,1130507972356915350),(1415,139654017376430),(1417,3023159),(1418,4686035998007800537143),(1419,8117454696127331991696),(1420,121),(1421,124807321936022),(1422,4685941422415625707588),(1423,1026918033095172228),(1424,130870057148278909912268808),(1425,3547447),(1426,7261870194180952373618037546737702),(1427,12986944727638283100177),(1428,1477234008789426184),(1429,990894733030301836),(1430,1099004215442186413),(1433,1477237858892300356),(1435,37783433282889047305846804),(1436,37783433354950489835978772),(1437,1711436585126035539),(1438,940942028867007175288410374204),(1439,14610298737421724516418),(1440,9408915964910768808070),(1441,1711436584052219964),(1442,4058770142156972228640),(1443,32644834489262066062721056),(1444,1477236208819634246),(1445,1099003665954807976),(1446,124830114095222515898703894),(1447,4058752123909030936608),(1448,9335097462319832473764),(1450,841875394796636959252603879444),(1451,12544348967910376710164),(1453,999899734335545494),(1454,8191250689517163823239),(1455,15237479035876023918633),(1456,9445881522749001547966),(1457,11437233557519181594646),(1458,8560320698775009263749),(1460,89464237146016167200342024),(1461,1031444175731146949),(1462,7674638263315883761806),(1463,3579060207452397240342),(1464,63475173286816934754680979),(1465,67707446749697457930748040),(1467,1544788003199983624),(1468,11953940570859454898180),(1469,17181368465),(1470,1544791853302857796),(1472,936828446616682629),(1473,9076897086833086128283),(1474,8265069183311872639112),(1475,8228180198764080906376),(1478,990912325216346260),(1479,1711436586065633372),(1480,1711436586065240109),(1481,17181958289),(1482,1098977826827509929),(1483,15235195044),(1484,134152566751389),(1485,9335169515514951745656),(1486,105015844151468),(1487,2576128490155799620174094440783916),(1488,4685968447861210726448),(1489,4686036005155766927408),(1490,1121523316177813670),(1491,990887036314615953),(1493,77077249086046436683112594),(1494,107606942200102011332231188),(1495,70126220951341721758015622),(1497,896320791733649543),(1498,999903582089371783),(1499,38388006841633956014825492),(1500,4685936913318104317974),(1501,8412706189046654935188),(1502,421992675450469732950147045757137185054751),(1503,1026940575633997924),(1504,1477237856945709064),(1505,74962403651473226838622328),(1506,126035128867289459990429732),(1507,990887036851560596),(1508,140204713017564),(1509,1860043827621584934),(1510,136904499298400),(1511,3023177),(1512,454916894853079122),(1513,1477237858892283912),(1514,881516073344047783783642603588),(1516,1008928926440464542),(1517,188022595969046),(1518,7748727293939270622022412823879742),(1519,12986944727638283116561),(1520,9371765743541136334889),(1521,4685968438515496050719),(1522,1711436586065633340),(1523,9076870067985173766183),(1524,9076838540034976899143),(1525,1035907085978312785),(1527,9076843046387410083975),(1528,1657381842846081063),(1529,126037194884609667079249988),(1530,609136323133350497794323972231),(1531,7674561686727914750087),(1532,93694961005834405560000519),(1533,77682892794679635771465878),(1534,127005875339414),(1535,9224227823600260079773),(1536,140200014921894),(1537,9482747946962290770056),(1538,991273),(1539,515036255277526834930227658884),(1540,2097215),(1541,1040435979809374353),(1542,1035944471051493460),(1544,15100870713),(1545,180333127737361),(1546,1540278907021221919),(1547,77380661420849018577494191),(1548,38388006945228844220153904),(1549,73752924623199418436657316),(1550,13503584176538181550119),(1551,9482639868267144069262),(1552,140200014946454),(1553,1134986279256465449),(1554,1556529),(1555,792725353370058887),(1556,1153051812037230782),(1557,38387453524891685070815270),(1558,38388006850642804537008148),(1559,93091014622876103441031209),(1560,614092617205122999913261350983),(1562,12483698833),(1564,1116994974048518160),(1565,4685909893919564873760),(1567,9150553433993678077982),(1568,228706942402622),(1569,136354743525417),(1570,140204712845471),(1571,38386973855492675073212436),(1572,77078171589914098054824056),(1573,633902378470284661517708673144),(1574,1720444884026318879),(1575,92362802389045),(1576,188022327394355),(1577,9076838540037728886919),(1578,15436415081),(1581,9445872501804105965589),(1582,6494033123002691993736),(1583,210015244214303),(1584,1035927981732978822),(1585,12819292332),(1588,1711437685778587708),(1589,1135043460573094064),(1590,15237582619218282995753),(1591,15302434957),(1592,15089819494550180372486),(1593,1711436584052031547),(1594,9408965508355497582782),(1595,9003002017000365523125),(1596,1044931881915957383),(1597,210015244132399),(1598,140204713083116),(1599,1603340298196131876),(1600,93693817303195487094300710),(1601,940942028867007175288410570820),(1602,1531279404348096532),(1603,1040457421158785193),(1604,9298163434072474353694),(1606,127005875232913),(1607,37480611401557445557133340),(1608,12101532540046328512520),(1609,2150175606465360032561456377667590),(1610,1116979029250982008),(1611,968378385771700374),(1612,128452205509049651562856456),(1613,210019539738746),(1615,1720444884026376251),(1616,74962477438447873416003704),(1617,981902380337037398),(1618,3837359660480470450184),(1619,9408947493957323702462),(1620,82473305383047),(1621,194072326029374),(1622,9335169515514481582200),(1623,9335151509363248971948),(1624,227065996501054),(1625,14056905430107817787460),(1626,1540278906819698695),(1627,12101532542246559490053),(1628,9076798001593164415123),(1629,4686035998008135876640),(1630,9335178526562496782484),(1631,74962403890190398388502692),(1632,13577366645385034596400),(1633,77078245480477032680317118),(1634,86321998757981),(1635,4686036004055785635920),(1636,604184865318429938479120285828),(1637,1589821251701473300),(1638,106691540755986326418145288),(1639,3579082728200118468628),(1640,74357129229057803783684231),(1641,9371986446864738533545),(1642,4686036005155297263648),(1643,210015244755054),(1644,990904628500660369),(1645,6493970066010503446663),(1646,194072326152254),(1647,563005485268770852),(1648,572013784303386662),(1649,14647106643980540108804),(1651,981886983952621719),(1653,17114800297),(1654,139104932503700),(1655,139103321890964),(1656,16644374568),(1657,17181393041),(1658,1040432131183132807),(1659,995365345026359356),(1660,188024743452694),(1661,3579082729299630096406),(1662,67707926365043374379090056),(1663,4686035998006122553373),(1664,17114833079),(1665,131404995559591),(1666,1148557009711120574),(1667,17181278367),(1668,73753035317191155404906702),(1669,119687567256963715040862274),(1670,1144040757646008425),(1671,12752208017),(1673,4685968447862351577136),(1674,13577290084191100600337),(1675,6198763614035793461288),(1676,196819494387791),(1678,33249297399069380650074144),(1679,126036604683378749644513372),(1680,991333),(1681,1585320401322614801),(1682,9335178535359664062637),(1683,117110136520852),(1684,9335178535359059730605),(1685,210015244214327),(1686,228704928890960),(1687,462801633251024666592253287776828581388294),(1688,17114800318),(1690,3394592769462939918358),(1691,136900472651816),(1693,17181958303),(1694,1855540226450571272),(1695,1040435979809628329),(1696,1531279404817883156),(1697,1657385142991986736),(1698,140200014823574),(1699,1040432131183288470),(1700,140749636329620),(1701,75566940623003906559590578),(1702,1121523316177100897),(1703,11812569247),(1704,9408699765738161119380),(1705,193520556302353),(1707,29319845718422569682706454),(1708,29319845718422571293335581),(1709,125906229469332),(1710,1139548160517644445),(1711,136905774579814),(1712,9335178535359664062669),(1713,2924853),(1714,16980582590),(1715,15200387363504195518484),(1717,9445881522748866937005),(1718,38387453542906632598061135),(1719,136901345820820),(1720,22951944259),(1721,1008926177124515936),(1723,74357461301979076927676551),(1724,100616656552071),(1726,15385134050509878386741),(1727,11363464596172743024660),(1728,136901412257846),(1731,17181253777),(1734,139654017433777),(1735,125906632220841),(1737,9408911461862038323398),(1738,38387896242220013063675951),(1739,93091014604860055328464916),(1741,1040457421293019305),(1742,4686036005155297206304),(1745,9076870068535266394247),(1746,14020088513049064284205),(1748,17114603703),(1749,26297272802364682087604255),(1750,4612077878327971848221),(1751,1067474069576982676),(1752,463926292795146262),(1753,188029843726358),(1754,118211661512887),(1755,837764648178663557),(1760,4612140935321770958889),(1761,13134550210374361849892),(1764,1107986125593845895),(1765,119989023840511190087385094),(1766,8560104498502420471974),(1768,631423777755100336306609701014),(1770,118208171507848),(1771,120956816408709),(1772,136904835580080),(1773,13577375652584423694384),(1774,761195758737318033),(1778,118210252169382),(1781,126457663250599),(1783,115461750924706449433026670),(1784,7010605008561659625614),(1785,123314344715807602564980802),(1786,1026941673467609245),(1787,68917036850263168278495260),(1788,139100503318685),(1790,16980385968),(1791,76170739341910684661153820),(1792,1657384043480211527),(1793,74357498236005667501957255),(1795,1107986125593870486),(1797,17181368479),(1798,59847953106111429574983815),(1799,210015244230715),(1800,1783483730447704105),(1801,119688268305299409180672066),(1802,631424986976067851716553597078),(1803,990904629574475924),(1804,93089354384378223936118804),(1806,1477234008789426183),(1807,12101532534548031938567),(1808,9297839136966555172918),(1811,125906229543069),(1812,13134644787616005259300),(1813,17181958313),(1815,1153061707641028638),(1816,17114833065),(1817,8560320671284534255752),(1818,17181368489),(1820,59243416400319521383055493),(1821,940927521757099717952000139300),(1822,13134550211474074664996),(1823,1008892638194090080),(1824,783720903834050715),(1825,8117351106189076889745),(1828,13577272069241694453807),(1829,136345952116821),(1834,67102135280663800726134934),(1836,2535563671855448907461402336337926),(1839,126045569787484474801012786),(1841,12101532540042435690501),(1846,9150296695278269636637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c41582af115d 0x353466b471584c2 0x1f942f489cb1272 0x136c22f87b5136e) (w 0x17e092869f00be 0x272c58d885719ad 0x2a0467f883706ca 0x914471805f10f6)) (q (w 0x17e09284790b12 0x162402f866b1285 0x1a84491405f91de 0x13cc1ac86bf024b) (w 0x4963518124848b 0x11e62d58a1f06c1 0x22dc3ce844d11c1 0xe0445583290cae))) (q (q (w 0x1c8c25e89450b13 0x8b2335c05f1276 0x24e45448a53131e 0x17c49d8db1097a) (w 0x24d41008135022a 0x952351c66b0272 0xb8c61a479d83ca 0xe04600885f0746)) (q (w 0x12f45b78945038a 0x225408a83db08be 0x24ec09c89350262 0x24dc351866b00be) (w 0x12f454446a38992 0x17c49d86a310af 0x17e3358139126a 0xd3e2e5834f1581)))) (q (q (q (w 0x325c16e8b9518c5 0x1a8e00d87588cd7 0x22de1ed845f16dd 0xb4c07280ed0001) (w 0x112c2288dd08003 0x372a473c1bf0cfe 0x131c3ed48ef81ca 0x13ac0ab8d2c921f)) (q (w 0x2be05782c09237 0x14da160c45f1235 0xda464f491b9996 0xeec2f7899e9257) (w 0x1ddc57f877c92cb 0x1e1e1b88786931b 0x1afa3dcc7b90331 0x13d44b2498f89c6))) (q (q (w 0x267e26086de92cb 0x187a4d6c9230d75 0xaae2cb85910556 0xe924dcc5ab18d9) (w 0x126a4e2c39f09fa 0x19cc26d84f301fa 0x2efc64387be81fb 0x16a42da85c30fe6)) (q (w 0x100c20483b1081e 0x1ef4068890e940b 0x267c6518a0505d6 0x282620784030812) (w 0x11cc506c4eb0969 0x10244cf8ca3143f 0x35ca520c40f0806 0x1fcc5208a4b8992))))) (q (q (q (q (w 0x131c30e87dd0fb6 0x1024201840f133e 0x17a40e08bbe9483 0x37c1854a518bce) (w 0xb7433384eb1672 0x1a745208a511496 0xedc33d82dd0cbe 0x11cc33383b50762)) (q (w 0x18743ee8ca30fb6 0x100c207899f098e 0x37d40074a418812 0x12e4007c4db09f2) (w 0x4442e387d908e6 0x29041d983b70cee 0x18743ee8a511412 0x328c26387db0762))) (q (q (w 0x103c2018409133e 0x2964007848c94a7 0x294c31985631002 0x4442e387d90782) (w 0xec41db867714a2 0x11cc5048a050766 0x267c30e87dd1946 0x1f6c2048403081e)) (q (w 0x292a007ca41098e 0x1f6c30e87dd09d6 0x1024201899f098e 0x11cc25a461d881e) (w 0x1f6c00787f3140b 0x100c4cf8ca3098e 0x292c30e840f0812 0x3e20784030812)))) (q (q (q (w 0x103c20184091495 0x7dc2ff857a8c3b 0x36bc5e3857a9413 0x33450687dc9483) (w 0x10244cf8ca308e6 0x187630e840f0806 0x32142b482f91679 0xf044ff89a71366)) (q (w 0x292e6e08a4a8ad3 0x224c31482b51469 0x164415581210c02 0x6b41a785cb0fde) (w 0x15a440f8a4b0f7e 0xecc3de83b70b6a 0x19dc239800f0fee 0x1f7430e87f314a2))) (q (q (w 0x100c4cf8ca3019a 0xd3e20783b10812 0x198c1d9c5c7155d 0x18743f9834f177e) (w 0x328c06683b1076e 0x103c2018409133e 0x187613e8c1a869f 0x1bdc1b280b70fbd)) (q (w 0x267c65183a50736 0x187420784030812 0x171c2e687f31412 0xec41db8663155e) (w 0x328c066800f08e6 0x103c2018409133e 0x15a43e784a0816f 0x2dc3ec85b50bd2)))))) (q (q (q (q (q (w 0x33423987dd069e 0x100c204899f1946 0x243c00787f7081e 0x164410e85d4801f) (w 0x3c36f40b78b36 0xd3e3398c76801f 0xec632486411b91 0x1ff21dbc60919ad)) (q (w 0x3002201c6350c66 0x102616e8c2100a2 0x1f8a207c4030d75 0x1f8a314c0f5020a) (w 0x349a319c12b026a 0x1943f146df8212 0x1b43f147bd80d6 0x18f459b47bf80d2))) (q (q (w 0x18de38d83010c6e 0x1c6e52389b31c75 0x11cc4c5835f0955 0x13ac4c544ab819a) (w 0x19b441047d9819a 0x269c4fe848c8fbf 0x131c4a247ef93fe 0x1fde0338a6a8fe7)) (q (w 0x2d8a3fec7f31311 0x111405c48218412 0xf6c28f48938186 0x115c5b7490f8412) (w 0x7944f08780933f 0x381c171826a93fb 0x143c28180069413 0x21be05e886e9497)))) (q (q (q (w 0x8742ee82e3142d 0x134e2698174942f 0x16bc2dd81f117f9 0x29461ab82d08b5f) (w 0x1a2a499c9330d15 0x24cc0f38bfd1a1a 0x24ca529c90d14fa 0x23d419b8a5303da)) (q (w 0x1a3c3fe8945028a 0x16bc34543378ffa 0xbbc19c88f5121a 0x1ff419b868f11b6) (w 0x1a3e34787fc8b5f 0x29f41c585bb0d15 0xbbc19c88f5121a 0xcdc46d85af0d1e))) (q (q (w 0x155445a42ef8ffa 0xa7c70643378cc6 0xce604b8a931522 0x1cba2d7c6610dd9) (w 0x12b62aa8d5f095a 0x29ca2ddc99d03ed 0xaac30f82e9113e 0xba622686770dc2)) (q (w 0x12e2347c4030971 0x20f43ea85630c72 0x18fa2b1c69f171e 0x13042b646e188b6) (w 0x22ba2b6c8f3098e 0x1bb62598715161e 0x1cbe59188091649 0x7b42ba8ab10af1))))) (q (q (q (q (w 0x1f944e5827a8ffb 0x13ac160853711d2 0x1e3422f856d0d3e 0x100c11c830e84f7) (w 0x117c2e184eb19be 0x11cc66744038bd2 0x95c1ce478d89d6 0x2e4c42d42578dce)) (q (w 0x23740908cfb038a 0x13ac1c383811122 0x131c471839f08e6 0x2b6447886f70ada) (w 0x2aec29b46e791e2 0x239242dc4eb1013 0x1b9e47884c10dce 0x224612383170dad))) (q (q (w 0x1b54428872f1095 0x22d622f86268e5f 0x18c2208c411132d 0x32ca46ec5c3057a) (w 0x9ec47848e38c72 0x2b3213dc6e711ea 0x36c45346e78cc6 0x23c413d8ad881b7)) (q (w 0x1a1c1bb833284f7 0x229e17380dc8667 0x23a60a08687096d 0x18f423b82d10639) (w 0x1b8633f86e091eb 0x1a46379867f0d21 0x12da370c6f30dc1 0x14ca499c65d0646)))) (q (q (q (w 0x1945fb45338802 0x294e22b8536933b 0x1232532c6230fc9 0x4f41974a6b8752) (w 0x30d209ec68705ca 0x1abc3724a739656 0x29f623684308dcb 0x2ba206bc0d70db9)) (q (w 0x1fc439080eb152a 0x2e7236ec7e713fe 0x26cc59e4a878696 0xabc30f4a8d934e) (w 0xb421483ce9523 0x17a45478c84952b 0x2a3e4d389ff0782 0x2ac661a83791be1))) (q (q (w 0x111e1f784471985 0x380a4f4c63913d1 0x2b9a55dc68507da 0x19c452144818902) (w 0x1acc205861e9583 0x19c45968c628d67 0x2b3e09a8cf4959b 0x1b6e16e8acd0db5)) (q (w 0x3a4f3cacd13cd 0x1b6c4f380cf0e4a 0x33e33882dd1582 0x232a36dca950af5) (w 0xe6a392c8c9019a 0x3ac52d49e78702 0x2dac2b94ac1956e 0x254c55b887c8ae7))))))) (q (q (q (q (q (q (w 0x235a472c93511ca 0x221a56cc5bf0b86 0x25044788987156e 0x15ce3378572956f) (w 0x2b9e4a080cd12a1 0x10a621784290381 0x10be23a84e30f21 0x29223c8c2e309f9)) (q (w 0x293a57fc0f7020e 0x10142974a4f8dfe 0x171c2564b118802 0x2c960978ca8895b) (w 0x7d418582e1001d 0x352a595c3070ce2 0xa6466b4b2d8cde 0x5840de4b2f932e))) (q (q (w 0x29ce53980c2837b 0x28422d2c6610b49 0x1bcc3a44a118cc2 0x18ce09c86328e93) (w 0x28ca256c57f0959 0xdf452a4a338ce6 0x2cc61318db694ab 0x1d9a07cc33501f1)) (q (w 0xde43b947678282 0x1dce3218b4a86f3 0x239a545c3351515 0x175c2fa48e78a5a) (w 0x17d61af8ac08baf 0x32da40bc335102d 0x19dc0bd4ac18b7a 0x267e1eb899e82f7)))) (q (q (q (w 0x24723f7c3c10fdd 0x35c42f9491d9ae2 0x2de34280b68be7 0x139a487c5b1121d) (w 0xcd406944e781da 0x28966b88a2481a7 0x222ec5c308b9 0xeb447a4001874e)) (q (w 0x55663f815491eb 0x2a2458c2311161 0x2ee06180bb0546 0xddc6318a131b99) (w 0x1ada151c21d1a7e 0x1c00746b78306 0x321c0f58cc8966b 0x24c259bc5550ce2))) (q (q (w 0x9bc2b24b3986e2 0x208c41e87d50c62 0xcaa137c639107e 0x1a7c5c7456598c6) (w 0x2d4e6408242967b 0x189a5acc105060d 0xabc30d4b638bae 0x4fc1f481bf08a6)) (q (w 0xb16162839a87d3 0x25b2229c5251035 0x11cc642461b8382 0x2c2e2de8b0a9037) (w 0x2d9e4ff89a71759 0x29325b5c3ef0555 0x297c0a8457d8afa 0x1124376889e82a3))))) (q (q (q (q (w 0xb8c4dd88c70bba 0x26ee10e823d0cb6 0x2afc66985b512d9 0x8f42d489771376) (w 0x261a11ec67b0b3a 0x2afe26489bb9632 0x22aa42cc859142d 0x25b250bc12b05ca)) (q (w 0x170c46c4b758dce 0xfbc0298a9296ff 0x2c3c22480a3055e 0x2e2e00188c49713) (w 0x155415581110802 0x2b0c2aa8b890223 0x121c24e86630b8e 0x1b444dd86770622))) (q (q (w 0x258462782f31146 0x2c742cc42f3957e 0x117c5268c710e16 0x11cc496897f139a) (w 0x7644b68abf12c2 0x25dc5bf82f312da 0xb4c46c84730662 0x228a179c8f3189e)) (q (w 0xe7c1b283871386 0x1a243eb8b2313d6 0x1c2e4c58c4f1376 0x1a244e1c9eb1a75) (w 0x266c418c8311316 0xbcc4dd83110e16 0x20c448742f391e6 0x236418889bb097a)))) (q (q (q (w 0x23cc17982d3189e 0x136c2768dfe85e7 0x1b9c4b68bd10e17 0xbcc55f896108e6) (w 0x25b2418c9bb12ee 0x1c2c55f89611076 0x1c2e1798abf12c2 0x2f8c0888b891145)) (q (w 0x121c24e89eb0dee 0xbcc4ee831108e6 0x171c41886770d12 0x1c2c56186010aaa) (w 0x2afc4b089771376 0x37c0808b548e17 0x20c4559814c9063 0xf6c5e587a70f82))) (q (q (w 0x2afc4b08473022a 0x2364385820916fe 0x27ac1cf42f385e6 0xcf41b284bd0d12) (w 0xbcc4dd88d908e6 0x28f448542f38e16 0xcf64dd86f705e6 0x242c171837f1a1d)) (q (w 0x187c053470b85e6 0x25dc38a822717ea 0x1f740328699097a 0x2bc44448b7b031e) (w 0x196c172870b1146 0x242c4dd867b08e6 0x2afc4b0898b05e6 0x2f44212861a8e17)))))) (q (q (q (q (q (w 0x59c26d85150856 0x8b407981910332 0x63c03e8c270fba 0xdf41658af11112) (w 0xcb4703832f1146 0x11cc243870b102a 0xbcc48589bb0cf6 0x1a6a1becabf12c2)) (q (w 0x662079c00501e6 0x25dc19b896d0ea2 0x9c0128021097a 0x26ec23980ff029a) (w 0x1f7230dcabf12c2 0x71465240f381e6 0xdfc57e88a3139a 0x25dc113832906ca))) (q (q (w 0x2dfc46c84bd00c6 0x1194179890b1376 0x3ca34dcabf12c2 0x258443684650c36) (w 0x273c44440f3957e 0x308c232869b01e6 0x262c46c837d10da 0x2222079cabf12c2)) (q (w 0x1b3c57887e510ee 0x4ac710899b1146 0x11cc07981150262 0x2afc4b082f31216) (w 0xdf61bf858a81e7 0x1f9c52189ff1061 0xdf445181c30a76 0xb745cc888909da)))) (q (q (q (w 0x26ec239856d1442 0xcf40798abf12c2 0x344a079c2f31216 0x117c5a742f38c02) (w 0x29c3008abf12c2 0x6b42e580e90c8a 0x258407989bb12fe 0x12f43fd40e9957e)) (q (w 0xcf6079897f035a 0xcf44bb888d01d1 0x3a6079897f035a 0x16a42da8b7512ed) (w 0xfcc69784908b17 0x2bd44cd81230876 0x1f9c3f289ff0d9e 0x8f448589eb0a7e))) (q (q (w 0x2584239892d12fe 0x3cc4dd8689157e 0x117c4dd80e90b16 0x2ba2074cabf12c2) (w 0x258423984ed1402 0x1fdc4bb458b957e 0x27f40d687dd0b52 0xb344bf87ab1bba)) (q (w 0x35345f1461b81e6 0x16d4485897712da 0x6b44f5823d0b52 0x2afc4b0847312fe) (w 0xe9407989bb0d12 0xb3412e861b1146 0x11440dc461b81e6 0x2e2415580db14ba))))) (q (q (q (q (w 0x155433187fd05d2 0x25dc4b686771586 0x1bdc11e85a90b6a 0x12744bf824f035a) (w 0x26ec55f8961090e 0x1bc30d40db81e6 0x36c45181c510da 0xbac55f896101e6)) (q (w 0x36e2c5888901d2 0x16742e5833d12ed 0x36e07989bb01b6 0x25b42aa87fd166d) (w 0x16742d485b512ee 0x26ec2b68a21090e 0x25fc07980db01a2 0x3a658881be81b7))) (q (q (w 0x3ce58c84c7130d 0x261a11ec91d0ed5 0x36c4a98b190982 0xea2079c0f31286) (w 0x124c247847508ee 0xcf616e8a7685d3 0x124c642841b1459 0x18e4582456d8782)) (q (w 0x142e10e850a8b17 0xddc6318a130f39 0x5564e5815486ef 0x9ea30dc46517bd) (w 0xf5c648427b8d12 0x103c53f85ea8d37 0x1d4621681908e17 0x102c28a479d832a)))) (q (q (q (w 0x18d455c47dd8802 0x12341f98af48fef 0x1f9c3f289ff0d9e 0x366a1f9c4730a6e) (w 0x1b44188817b0966 0x115c1eb8aa282f7 0x21645f78bae8ff7 0x205634285550b92)) (q (w 0xaca418c6691a49 0x2bec56842b38c2e 0x163c377483b84d6 0x18041b0458f896e) (w 0x21b632486cc90b3 0x237243bcc251a85 0x16fc47848a38be2 0x9ec478868b04f6))) (q (q (w 0x4cc1c388e684f7 0x239e1ea8cb891bb 0x2ba372c40b0dc9 0x9ce313862f04e6) (w 0xe7a1f8c44b07e1 0x58468748f19936 0x110440648f38322 0x30405c842308d6)) (q (w 0x35ba060c09700ca 0x302211c2e101ea 0x1ef43f1814d0202 0x29d43d583990846) (w 0x4445a547bd8336 0x383468787810456 0xce434c86931526 0x2b5444b8a75012e)))))))) (q (q (q (q (q (q (q (w 0x2554333893509d6 0x117c37e80f30dee 0x1940018947073e 0x8ae263874311fa) (w 0x18a468782df1add 0x311c4aa422b8456 0x13b406f86f70673 0x225c0e18109126a)) (q (w 0xce2314c10110fa 0xd9406f86291726 0x70c084893509da 0x251c08287bd112e) (w 0xce6264810110fa 0xce41cf87010455 0xe2c31989928457 0x2c8c3b28b528673))) (q (q (w 0x363c13d46298406 0x1e064118d148e87 0xc1a3dec4ef1831 0xd1a406c9e103e2) (w 0xb6635382d906d2 0x2e321a3c4ed1285 0x2b945cf492d8a06 0x27840de4977934a)) (q (w 0x31224bfcc350596 0x18d455e498b8a4e 0x1f9c4ff835f15d2 0x3a4ddc4eb0a82) (w 0x250a4e6c30b01ea 0x1b924e7c95301b6 0x26346cb46e58a42 0x13ac247498d85a6)))) (q (q (q (w 0xc9e34f832693fb 0x27de3e689f71b49 0x1f82117c2a7045d 0xd741ab8299007e) (w 0x33ec07280ed111e 0x2bbc34f8cbb1b3a 0xa6627584730f1a 0x184410682910539)) (q (w 0x3a148c36f052e 0xa8c2d3429d85ca 0xcb2151c59d0676 0x113c0db429d853a) (w 0x4ac00742a78376 0x11c02283288677 0x184617286648b4f 0x21ea0f7c1ef16b1))) (q (q (w 0x2522332c4eb09e6 0x117c160898108e6 0x16d416d478d89d6 0x233440d85e90782) (w 0x187a16dc94712ae 0x11445b6481b8dee 0x110e13084430c3e 0x214e26384c110a5)) (q (w 0xf3c2ba81f504d1 0xfbc2008aaf0bfe 0x164c2c88261044a 0x2cda1e2c555078a) (w 0x130444f4a218b8e 0xaac13382190bba 0x100433b86f71036 0x1ff46c080a7079e))))) (q (q (q (q (w 0x1554331885315c6 0x179c4db4a3d8b8e 0x28f448681c10d3e 0x13ac571845f0dee) (w 0x3604429890b11f6 0x2a5c62882fa947b 0x335c428884b0e42 0x28f62638a3c94bb)) (q (w 0x23ea53bc6f70dcd 0x2ace2758a7f898e 0x170c45a4ab98d7e 0x230c55c87b50d72) (w 0x2134411869f147a 0x21244d9884f140e 0x1554053860119ae 0x242c53b890d0b8e))) (q (q (w 0x23f2429cd8110a6 0x15bc5e948b58982 0x29c300845f0b86 0x1ca22b7c5c70aaa) (w 0x2be2394c2271766 0x17fc13448c39406 0x230c0bd86ec84d3 0x1554331821d1b36)) (q (w 0x340c376417b8b8e 0x2a74411856e8ddb 0xfba51ec84b109a 0x1446247298e52) (w 0x1acc32f84c1090a 0x1004205826904c6 0x33c33b85711036 0x29c0bd84c70dee)))) (q (q (q (w 0x171c37386fd0aaa 0xc5b544858cc6 0x2abc14281f70802 0x198c33b81c1066e) (w 0x5320e0c5c70aaa 0x98458785970646 0xf2c018802704d2 0x29c06786630cee)) (q (w 0x1bdc37e85c70aaa 0x187a018c17b0dce 0x231442e84010e2a 0x1bdc06781c10062) (w 0x1554053817b098e 0x198c2e386e70dfa 0x11344994031890a 0xc437685970556))) (q (q (w 0x1b9c37b817b090a 0x171c2aa8677014e 0x14540cc403190a6 0x2a54200840b11aa) (w 0x2a4439482aa84d3 0x171c2aa867704d2 0x1b9c37b87010dfa 0xfbc3ee819884d3)) (q (w 0x164c2c882271c7e 0x2a54575887f04d2 0x130402f81c1128e 0x171c2aa8677098e) (w 0x1a7c37e80cf04f6 0x277c37b870112c6 0x13244b042698dce 0x3c1728a368647)))))) (q (q (q (q (q (w 0x3344a343cb90ba 0xc41348852890b 0x280a018c85302f6 0x19244638d470966) (w 0x230a0bdc5cb0c8a 0x9a632d88c70966 0x19dc5fd86e30656 0x14562e5855d043a)) (q (w 0x19dc19582690651 0x142a134c5cb043a 0x196c6a3850b8292 0x14541578b0f118e) (w 0x5ee0bd82690b96 0x5ec45785cb0a15 0x3a0bdc5cb043a 0x1a3a134c10d01f6))) (q (q (w 0x11cc285c5e90b6a 0x240453f84c111fa 0x23fc4858ab30062 0x5ee2648a1102f6) (w 0x25ca28ac8391455 0x13ac285455d80c6 0x36c347c4730ae3 0x36040188901019a)) (q (w 0x335a359ca7f116a 0x33443e46e3943a 0x162c6e146ed90f6 0x29643be87ff09d6) (w 0xe046b5458b8efe 0x33404c805e8e2b 0xad42ae88608e53 0x15f240dc3a516f6)))) (q (q (q (w 0x206a102c2050c72 0xf044e780cd0dfa 0x15f60ec84871b82 0x137c3b486091ad9) (w 0x20e44db8a6709de 0x17a40dc45f0d3e 0x170c2be8839898e 0x130426389ce8afb)) (q (w 0x5ec359872910a7 0x100c41c485d8062 0x1acc260857d10ba 0x15f634481e08807) (w 0x136c4308063153d 0x198437e83e116f6 0x17c6e083c112a6 0x34b22bec45f0afa))) (q (q (w 0x100c2be485d8fde 0x100e35984c10b86 0x1ed46388e5f0fcd 0x13ac42d83dd05e2) (w 0x117c2398ad70f1a 0x20e42bec69f1292 0x25ba3c6c3a70afe 0x1ca44b6878d0f1e)) (q (w 0x5ec01884031292 0x1c92201c4c10d66 0x1a3c4644729898e 0x232c39488d9098e) (w 0x5ec0188403119e 0x104c4e644038982 0x104e16e8667159e 0x2f1440f472984f6))))) (q (q (q (q (w 0x1acc20187288f1b 0xffc22c855a8807 0x12342f18c7109ea 0x251c16d84731c3e) (w 0x20043d78a590982 0x256c48b83c11c52 0x255c46681d90b6e 0x251a16dc41304f6)) (q (w 0xb6c4b080cd0982 0x104e263893685b7 0xc40bd86b305b6 0x642018c4030992) (w 0x764102417b89a6 0x25ba102c3c10b7a 0x36c23986e70ae2 0xb6e2648963019a))) (q (q (w 0x23142008b890555 0x117c1f944038ffa 0x258c3ec82db035a 0xb6e4aa89830992) (w 0x25bc1dc85550765 0x3342398b05091a 0x258c3ec87b48767 0x21ba1f9c9550992)) (q (w 0x10a46848d8d0562 0x1124587889f00c6 0x12b4088856f0766 0x2a7441185550b8e) (w 0x1fa43f5896f13fe 0x1f641f985710fce 0xc4433b84c912c6 0x33406d84870062)))) (q (q (q (w 0xb6c46d895508e6 0xd3406d42b18cce 0x5cc0c8434d819a 0x2a54213819902e7) (w 0x74c19b85750df6 0x27f43e5872105fe 0x15542e384c912c6 0x814445896f0cc6)) (q (w 0x36c23984870956 0x236c5f08955019a 0x9ec169831105b6 0x1daa19bc0310562) (w 0xaec3e587cd0c52 0x16f40ec8b050b16 0x1a8468543b385a6 0x23dc367882915ea))) (q (q (w 0x33406d84730622 0x12341dc81c087e7 0xebc20a83f30f82 0xecc4b78c710afe) (w 0xcdc169833111de 0xc445f087d911ee 0xb6c46d82b104f6 0x255406680db08e6)) (q (w 0x9d20e0c0311306 0x198c0e085c71716 0xecc4b78555095a 0x23dc33b833111de) (w 0x33406d84871306 0xb6c46d8be108e6 0xac413d82d30622 0x25543ec83370062))))))) (q (q (q (q (q (q (w 0x1ffc71441c18b1a 0x13040e042b18efa 0x7641588d968383 0x269c4d98c828563) (w 0x7043f942db8bd2 0x15543fe8a208383 0x129219bc6950b96 0x20221d9c12307ba)) (q (w 0x18b21f9c4df0d42 0x2b0a213c39b056a 0x19dc33185550806 0x2e4435e44038b96) (w 0x20a413789768957 0x153c25588371396 0x18043058609014e 0x26dc26f84ef0dc6))) (q (q (w 0xc4447b845f0b6a 0x17a434f803105a6 0x24f42018939014f 0x24dc67581c104f6) (w 0x28444a185cb0992 0x250c49e80a684df 0x172c26489371422 0x2e92053c1c104f6)) (q (w 0x29c49c44ab9b66 0xc7c10084ab014f 0x21444258b23152e 0x22544cc812106e2) (w 0x24d467581c104de 0x9ec1698a111286 0x31e43ed426f8062 0x28c408582190586)))) (q (q (q (w 0x9bc333810107c6 0x2b72137c5cb0982 0x250c33b8b07066e 0x172c26489371422) (w 0x180456180a6866f 0x2a0441b89cb19ae 0x33ac0e0833704f6 0x28444a1826f10f6)) (q (w 0x29e26384c9126e 0xc46758b150381 0x16d4471426f814e 0x15c41e085e9167a) (w 0x2b5444b84031292 0x14d401881c108be 0x121c50889cf09d6 0x28444e7826f19d6))) (q (q (w 0x251a137c0a7090e 0x6b412743378992 0x256c2a485b51132 0x132401880a7179a) (w 0x2e2430741ad8382 0x152420088990556 0x198c2aa87fd118a 0x19dc0e084c9035a)) (q (w 0x121c50889cf0062 0x172c1378337014e 0x16d439d40a799d6 0xc6401e8000835b) (w 0x26ea000c2d30636 0x12242b4403d88c2 0x16d42f482db151e 0x29e26080a684df))))) (q (q (q (q (w 0x2b8402e88ef1c21 0x1f3415d82d116d2 0x3b440187650e42 0x17a4158850d01ca) (w 0xf04169831111ee 0x313c155c5bd03b2 0x136c27c8df68563 0xc42ac82b10a16)) (q (w 0x11cc05388cd12b6 0x2262158c4c1128e 0x70408885491712 0x171c37383c50dee) (w 0xac44ab86630aaa 0x29c01883110cee 0x13044a384870d6a 0x384c17442b18992))) (q (q (w 0x35f41d787a318e2 0xaee18888f713fe 0xac615884c90825 0x13242608485126d) (w 0xac419182db898e 0x17a41e08a8c8563 0x18a45fc80e08647 0xc4447b8b230e42)) (q (w 0x2942070c1d905a6 0xcde18888f706ba 0xf163c987ef0f51 0x1992201cbd504f5) (w 0x223a209c4db1bea 0x259a242c3710386 0x34ac386845d1c22 0x214456083b30e6a)))) (q (q (q (w 0x23dc3d887d7104e 0x313c07044898622 0x3844d0827a81c3 0x13844f281c10912) (w 0xac4053803109b6 0x1bf437385c30cc2 0x117435288f081c3 0x1cd46958ac10e1a)) (q (w 0x10ec54e88230766 0x1fa43f586cf1396 0xc4447b87b50fca 0x122443281c08913) (w 0x1b9c33082b10062 0x1b9c49c80e10dfa 0x24f4464887b0dfa 0x29c26387231286))) (q (q (w 0x204465887e481c3 0x136c28983650f6a 0x1b9c1f0839f0382 0x250c33086fd117e) (w 0x38607082b1098e 0x218462781d90ab9 0x1ab45cc8cf304f6 0xf8428988110cae)) (q (w 0x12264a483a5056a 0x12ae62780eb0409 0x13b422f81ad1a59 0x122437684ab04f6) (w 0x1b9c4a485c30782 0x198437e80cd0e4a 0xc40708487139e 0x38626082b1014e)))))) (q (q (q (q (q (w 0x44456a8b89112d 0x2b0c1e884898382 0xb044a485550b8e 0xc4433b866708be) (w 0x29c35a85350062 0x131c260893509d6 0x117c24444ab8562 0x171c56186e70dee)) (q (w 0xc4433b86630aaa 0x24d427586b50a6a 0x29c15884c70982 0xaac4a444898062) (w 0x12ac13d8c4f0912 0xc4465894d126a 0x122626384c1014e 0x226c46f8d591101))) (q (q (w 0xe7c1d2838709fa 0xac405380311696 0x7042b886f70cce 0xac40188b1508e6) (w 0x1ce40e983068957 0x2d1c40f81c7178a 0x131c42f83051a2a 0x2e4a256c5e905d6)) (q (w 0x331c286c1c11512 0x24e42e185e9095a 0x29c20984ab1192 0x38422f84c70912) (w 0x17a440d44138562 0x2ad458544ab8b6a 0x217c18280630c62 0xd741ab84ab0a1a)))) (q (q (q (w 0x23dc49e88c9115a 0x313c158845f0622 0x3842f48031014e 0x1224158868f0b6a) (w 0x104c13d80e1098e 0x38bc0908868860b 0x15f427581c10dee 0x104c13d83051272)) (q (w 0xc4447b857f08be 0x131c26082b10062 0x146a182c0e10912 0x28f46c68d09017a) (w 0x112402784291192 0x4444628b1519ae 0x1bdc0018bef0382 0x2b0c373860104ea))) (q (q (w 0xc1433185550b8e 0xc418886770912 0x13041588535014e 0xc626380e10d6a) (w 0x9ea053c28111d5 0x89443840bd9ade 0x1e00383b481c3 0x13fc088c00b1669)) (q (w 0x4420e0c50915e6 0x17a42b1400d801a 0x116470083f48223 0x24c213ac81f0f52) (w 0x149c55242b18c12 0x16d408843058c2a 0x104e27581118782 0x10a61eb89af0d35))))) (q (q (q (q (w 0x14ea003c00b000d 0x1344006400b9956 0x1bc433085950d92 0x144c00644498d52) (w 0x27a452644598a0a 0x12ae3048b9e8913 0x12b623984eb0919 0x13fe0668b5701b5)) (q (w 0x5a11fcad3047d 0x232200bc5e90bde 0x283446c4505898e 0xc446880cd08e6) (w 0x34dc28284c9119a 0x142637b8b928a0b 0x1436275860319a9 0x33c228dc6031671))) (q (q (w 0xf643b645058a0a 0x14ac09d87068a93 0x3f413d413b870e 0x156e2968e1481fb) (w 0x73a2aecbf112d1 0x192406e41cf8c86 0x15be0a987328ac7 0x9ea080c10104f5)) (q (w 0x190c42242e185c2 0x162e69089388afb 0x9ea2cac5c90e6d 0x2e6413d41e383c6) (w 0xc26184827a8b6f 0x9ea2e3c99304f5 0x42413d430b8616 0xc1e183827a8213)))) (q (q (q (w 0x44a085c10b04f5 0x3d413d411385d6 0x416082827a81eb 0x9ea2e5c66704f5) (w 0x19cc13d45e38cda 0x18a6338827a8c1f 0x9ea0f4c1e904f5 0xb7c13d42dd85ba)) (q (w 0x7ae0f5827a85bf 0x9ea0f8c1f104f5 0xbac0fb41f583ea 0x7f617581fc83ef) (w 0x7e20ffc2eb03fd 0x277413d41f985d6 0x1986536827a8c5b 0x9ea06cc2eb01b1))) (q (q (w 0x8c13d46639842 0x199e412827a8047 0x9ea336ca4504f5 0x2e5c13d46719786) (w 0x19de61f827a8ce7 0x9ea352cb4b04f5 0x29e413d46b397e6 0x1b26521827a8d7b)) (q (w 0x9ea371c9ef04f5 0x356c13d46e79776 0x1bc66a4827a8ddb 0x9ea37dcced04f5) (w 0x51413d470793ea 0xf461e8827a828b 0x9ea392c99104f5 0x37e413d438b8716))))))))) (q (q (q (q (q (q (q (q (w 0x1cce554827a8e53 0x9ea39bcdf504f5 0x141c13d473b9c4e 0x1db6677827a8a0f) (w 0x9ea1c7c38f04f5 0x275c13d47939aa2 0x1f6e518827a8f9b 0x9ea087c10f04f5)) (q (w 0xf8c13d40ef81de 0x1fce57b827a87c7 0x9ea36fc6df04f5 0x19ac13d47fd9a7e) (w 0xd3e1a7827a8cd7 0x9ea3efc7df04f5 0x102413d48039466 0x16ee17585ba8813))) (q (q (w 0x2ada3b9c77304f5 0x2b3413d480985d6 0x2096527827a9037 0x2392414cb3704f5) (w 0x2cac13d483985d6 0x33e067827a908b 0x9ea19ec33d04f5 0xce413d486596b2)) (q (w 0x8ae115827a8673 0x9ea151c2a304f5 0x7bc13d480d901a 0x108e211827a83df) (w 0x29a0d6c1ad04f5 0x165413d40a785d6 0x2504018893a84f7 0x22542068a1485d7)))) (q (q (q (w 0x10dc4c44595926a 0x1bc4383443792a2 0xcb4324861c90d3 0x15543428bfd0736) (w 0x9245f383fa90df 0x140c287800c90f7 0x18fc22486e88a07 0x255433c86a908b6)) (q (w 0xda40e644498dfa 0x22540668896839b 0xbac066894a8a1f 0x220639680b08dd3) (w 0x1b9c18384db1a3d 0x144007489f8bd2 0x171c195810b01aa 0x22be340879305ba))) (q (q (w 0x42c4a8880f1491 0x1442cf80d1115e 0x1ff42e3832b12ea 0x25ec340879305ba) (w 0x310c44f896a8217 0x1f923c9c10111ae 0x107c42347fd9372 0x1292407c4d1083f)) (q (w 0x272c367873f080e 0x36e06680da880f 0x3382120c35f0481 0x2c6444348af86e2) (w 0x230e0378d16916b 0x384465a805d11d9 0x1eec2a987a30e22 0x1afc1ab82f905e2))))) (q (q (q (q (w 0xd94437405d9366 0x21244cd8997022a 0x12341dc805d0f9e 0x1a7c25e855908e6) (w 0x17607280ed01b6 0x17cc4be8c5f08b9 0xbc63e7881f1092 0x32d424f83d70625)) (q (w 0x335c30483128f47 0x2b6c3d6884f1c3e 0x13d424587a30fa6 0x11cc07680e500ba) (w 0x2cbc0e5405d81b6 0xea20e5ccd718be 0x32d424f811907ae 0x72c4258a971336))) (q (q (w 0xf0c17889b31722 0x271c24884f509c6 0x36c34f847300ba 0xc3426789ac80bb) (w 0x317c5978b910342 0x10ec420899b132e 0x29643e286cf1396 0x304456c805d0f82)) (q (w 0x1a7c4ba881511ae 0x12746d48989097a 0x257c494897b01b6 0x12f44c4405d9c96) (w 0xe2c4ba88791156 0x17602e82dd019e 0x13e4067c737110d 0x10f428581cb89b6)))) (q (q (q (w 0x25ec06d84730b6a 0x387c47742f192d6 0x30443d48e13040a 0x15a425c827511ae) (w 0x1a7c2da85e9087a 0xf041788da91312 0x36c239805d12d6 0x392c4af892912f6)) (q (w 0xce202ecb191212 0x1744a886871036 0x19c433542f19212 0x257a189c2dd1172) (w 0x171c1b284bf0b42 0x4e445589890d0e 0x1acc620433985ba 0x1cdc07984db0d3e))) (q (q (w 0xf0419c88870e52 0x262434385c706ca 0x8c416e81391156 0x2db219cc96b0b7a) (w 0xff43ee84550152 0x1640238071097e 0xcf43928737029a 0xb7434381391c0e)) (q (w 0x70c29d433d8d7a 0xe2c25f895e8717 0x1ea43f3833d110e 0x3cc58f81cb0d66) (w 0xce406f86bd060e 0x66c24382310b7a 0x7bc178896b0782 0x254409c86871c0e)))))) (q (q (q (q (q (w 0xbc648482dd00ba 0x78c52480f5060d 0x7bc17888d71172 0x254434381391c0e) (w 0xbc648482dd00ba 0x2db219cc0eb0b41 0xcf613080a9083e 0x12dc220844f16d9)) (q (w 0x1f40cc833d07ce 0x1a1c0a580710c22 0xcf652484830272 0xcf420fcc950299) (w 0x22ac4c48339110e 0x12fc4af832d06ca 0x98409e822d0336 0x1a1c52482e51c0e))) (q (q (w 0x26942c1433d8272 0x1f940a689cb192a 0x30e41658d5300e2 0xd947038263067a) (w 0x12fc4af8687065a 0x292417288ab1312 0x180c498433d8272 0x1bc4358461038a)) (q (w 0xce44438c95029a 0xd9419e8d4712ea 0x12fc4af8687065a 0x292417288ab1312) (w 0xd542b743398272 0x1c3405882b706d6 0x18d423b83c30126 0x2ba424982e90c7a)))) (q (q (q (w 0x1f9c3f2872d13fe 0x3ac23085390fe2 0x21ac4c4806309da 0x235c02380651a8a) (w 0x70c0898d79029a 0x24494848702ee 0x16f43f74113806e 0x14e44b587e703b2)) (q (w 0xf3c26d82870af6 0x14cc2dd81950322 0x12dc23081c513aa 0x52c032804910d6) (w 0x235c004819b090e 0xade25f895f0da2 0x1b3464285f912d5 0x27fc4e58987134a))) (q (q (w 0x1f9c3f284db09d6 0xcf60e28d53188e 0x12dc4ea880f032d 0x2e40618893009e) (w 0xcf44358c3900fa 0x196c15b814d01be 0xd9463186570c92 0xccc1058329065e)) (q (w 0x2409c819b0d0e 0x82e19c84bf12be 0x98c4358c3918b9 0xadc5328d52856f) (w 0x8844ba8a090b62 0x8040268227008e 0x44c44386870416 0x4e419c84bf12be))))) (q (q (q (q (w 0x29c4b5420b91ae 0x282463585d30582 0x261c32482270442 0x34044558d451636) (w 0x1a1c10589890702 0x4e419c84bf12be 0x110c05b85ce814f 0x79c43582b7009e)) (q (w 0x37c1b28255067a 0x282436985dd1312 0xec432b865b05c6 0x247c6a28d791472) (w 0x29c45c8a550436 0x12fc4af8113110e 0x4e434383390012 0x98c0bd81988013))) (q (q (w 0x28245428328809f 0x8402780a798c6 0x140cd8c95029a 0xf461c40058006) (w 0xf668089e7130e 0xdcc1dd89cb129d 0x246c3f2847506d6 0x117c29f8ccf188e)) (q (w 0x98c136803d1312 0x3ac0e184ed014e 0x12fc4af8005110e 0x2409c86871252) (w 0x263798714800b 0x174484800512a1 0x684564400592f6 0x81c08e831c807b)))) (q (q (q (w 0xb4c01e831c80bb 0x12dc0998ce6807b 0x202c54d40a79706 0x1c2a089c7890e5e) (w 0x252439185e909d6 0xc44a585a9158e 0x16a42f4870a82f7 0x21da103c4eb0343)) (q (w 0x25543018623103a 0x251c10083250f1e 0xc44a585a90bb6 0x37642ee420b92a2) (w 0xddc19582e31426 0x2544319806d0416 0xb943df814c8417 0x7946014221865e))) (q (q (w 0xc843df87e3073a 0xc8610d82c705ca 0x153c2e681e70ae9 0xd946708c2b1292) (w 0x189c2f38321065a 0x8841008623103a 0x162450489550c06 0x251c22f820b14aa)) (q (w 0xc44a585a90bb6 0x1ffc71e420b92a2 0x82c34a8e348443 0xb1c719420b92a2) (w 0x104c52a8a091292 0x1c8c0a581470d32 0x254c0bd86f712aa 0x176c4a3820b02fe))))))) (q (q (q (q (q (q (w 0x117c11f417b92a2 0x117c275823e82ff 0x2b1c37b872312aa 0xc44a585db128e) (w 0x81c391420b92a2 0x252c4a485db128e 0x82e10589510062 0x8fe29b89f31899)) (q (w 0x139471889550c06 0x1bf4127845f112e 0x23f410589530b4a 0x251c018894b02f6) (w 0x2e820bdc9510bb6 0x16a4301845f111a 0x176c4a380311296 0x1bf4127889706e2))) (q (q (w 0x5ec33c867b11fa 0x93c44b420b92a2 0x117c39184eb15aa 0x82c4a9867b11fa) (w 0x5ec33c85db128e 0x71c4dd420b92a2 0x5ec349820a849f 0x61c576417b92a2)) (q (w 0x26cc12283df0166 0x1814550872d13fe 0x18c3f887e70c0e 0x16ac2a08d1d168e) (w 0x1c8a105c2bf08ca 0x25442ed894709d6 0xa843ba826a848b 0x359411583a50cce)))) (q (q (q (w 0x25440bd86fb0dfa 0x252c489820a8543 0x9140bd88cb0062 0x42449a82a112a6) (w 0x251c1158861038e 0x2a62115c9510bb6 0x225c53a8b11101a 0x9ac34c8485118a)) (q (w 0x252442281f503e2 0xc44a58487040e 0xc1c12285db128e 0x196c2e586c911fa) (w 0x1a7c11580bd05be 0x254c4a886f712aa 0x1c8c4a842078542 0xc8410389c48643))) (q (q (w 0x8ac05e830705be 0x44c19f420792a2 0x359441c41138412 0x313c1698177090e) (w 0x2544190817b040e 0xad46ed84488457 0xd7c54183a512a6 0x1e24523882305fa)) (q (w 0x8ac1b2833f0f0a 0xb4c627898d1292 0xc8407585db128e 0x5ec46585ab040e) (w 0x8ae4a880311296 0x25540e186030015 0xd941bf8381112e 0x2542005c0311296))))) (q (q (q (q (w 0x8e431b43259aca 0x208c1b08a5b1072 0x254c1af8a81107e 0xc44a58603064a) (w 0x121c0bb817b1196 0x8ac47e800b01d6 0x251c103832109da 0x2552005c9510bb6)) (q (w 0x8ac47e800b0f1e 0x18c590400b92a2 0x1eac6a18861104e 0x180c0898371112e) (w 0x8242d585db128e 0x2544018894b1196 0xe9415a817b189e 0x13ac031875e840f))) (q (q (w 0x252c46582090b56 0xe9415a8c4f0062 0x34ec44b81c508ca 0x81c4aa84c7126a) (w 0x176c4a3895102f6 0x8e62d288be8457 0x254c115850910c1 0x254410389550472)) (q (w 0x2ac0e4850c840f 0x1d3c10487790016 0xc8427589f714ce 0xda416985db128e) (w 0x232c2d586030226 0x1bf44a9869f1b2a 0x5ec62780311296 0x254410386f712aa)))) (q (q (q (w 0x11945d140ab929a 0x180c0558861057e 0x1bdc37e895512a6 0x16ac2ed8947040e) (w 0xc44a5817b1196 0x5fc4a540ab92a2 0x13ac4a8817f8062 0x255439185db128e)) (q (w 0x344a103c9510f1e 0xe941cf82b506ca 0x180c10389530dfa 0x176c4a3878f12aa) (w 0x252c0bd88cb0b56 0x251a0bdc9510062 0x9144a885db02fe 0x23f405582a112a6))) (q (q (w 0x1bdc4e2417f82f6 0xb7c183817f12aa 0x2ac2e585b70202 0x2c43e817b11fa) (w 0x16fc345800b92a2 0xb8418540ab8016 0x15ec143803482f7 0xae4724417f83e6)) (q (w 0xd7c2798718840f 0x11fc23e80068457 0x8e63268ca6800f 0x9164c4840d1141) (w 0xa1e36789cb1415 0x299a01dc03b0e25 0x432150c7111a56 0x4dc0a643218a22)))))) (q (q (q (q (q (w 0x7d4432432580ca 0xcae6d680da83eb 0x5ca199c03705d1 0x5ce28c8a95084a) (w 0x176a19cc8ef05d1 0x254219ec0cd1632 0xb6c573436b8fda 0x131429a8a3b097e)) (q (w 0x199c084859485b7 0x3044412876d073e 0x12fc19e85071bfa 0xc1a16dc2db0dfe) (w 0x170448441e983d2 0xdce45488ba867b 0x1f1a1bbc06f0131 0x35041e085a30442))) (q (q (w 0xec62af81968443 0x26c44e582951591 0x2c5406d429586de 0x1106350898e887b) (w 0xea221c5a30bd5 0x4e1fe83f50026 0xc44c384eb05d5 0xd1c444403b8afe)) (q (w 0x2d042cb43478cca 0x5cc0cc43f58b26 0xa9c1a481b682e7 0x11f650e86d48893) (w 0x141225cc4bb0155 0x178c185425d84ba 0x1b8c2158c7c899f 0x9ec4ab44e58bc6)))) (q (q (q (w 0x17142dc89590a0a 0x196c18544f58b5a 0x13d434545078c8a 0x2ac25c84c112be) (w 0xc1a25cc0ab097e 0x301428244f58202 0x3041cc81be8a13 0xc94422450d812e)) (q (w 0x3d417084ce8a33 0xc242b586cc8a73 0x12bc16f83511706 0xe6461a81b7094e) (w 0x178c06080970a1a 0x14e40fa800f026e 0xd464d1839a8613 0x1c0c1a3810110d1))) (q (q (w 0xe3a253c4db0a6a 0x87c2e7438f8202 0x353c0f1866104aa 0x1b6c14444af80d2) (w 0x12bc0f185f90ce6 0x25aa257c5e31a9e 0x13044a089890222 0x153e0558b19028a)) (q (w 0x1a7c48484850fe9 0x26243818313110e 0x18a40f584f50982 0x2c6429a86b50a9e) (w 0x146a2a7c0ab0972 0x221c25788a10386 0x25d450984f5001e 0x3bc3a181eb03ea))))) (q (q (q (q (w 0x3be22f81450a72 0x3bc4b581ad1a59 0x2624189845f1212 0x3cc31684c11282) (w 0x12e458c81450a9e 0xe3c44340ef8156 0x514260894109da 0x130425341ad89b6)) (q (w 0x2c6405580ef035a 0xbc2077c4b9028a 0x29aa0d6c4ed090a 0x182462389ff01c6) (w 0x2ce461d86350fce 0x13b40e181ad0716 0xbc41b8845f12f6 0x14cc4ea84c281c7))) (q (q (w 0x197416f8049096e 0x16dc28c814d03e2 0x221c08084f50fe6 0xdc314853501c6) (w 0x7d429c8a49026e 0x22844c484bb1282 0x182c03b85d681c7 0x18c68a8b4f0166)) (q (w 0x1de22f82bf038e 0xc2404b880f0115 0x21ac19280650f56 0x272c4118d2b00ee) (w 0x1fc43f287eb0e5a 0x14a42918537082a 0x19dc35a896b0a6a 0x1de443845f0336)))) (q (q (q (w 0x1e92045c50d0f55 0x1cb41f280b1012a 0x1fc430486030c16 0x18c2a08d1d1542) (w 0x22c43582bf038e 0x14d444384ed00ee 0x117c0cd8137006e 0x1de25c8b190156)) (q (w 0x14a42918cad1ac1 0x37543ef8043037e 0x2b6403b8101101a 0x14e4524813701c6) (w 0x262407785050972 0x25044b581f50c52 0x1de58c80ab0976 0xe941cf82df09f9))) (q (q (w 0x25627a873b0117 0x71c52b83b9197d 0x278443580df03e2 0x22842f387ab101a) (w 0xad422f81ad061e 0x18a41d2839f15b2 0x1a7c25d894109d6 0x14d43818095110e)) (q (w 0x5ea058c0f31312 0x1dc05840e381ea 0x25ac07784b90156 0x4dc52440779632) (w 0x13b406740b1825a 0xf041e240cf89b6 0x1f54201412d8b7a 0x1acc3ca41378f8a)))))))) (q (q (q (q (q (q (w 0x250406785bd0782 0x2ac03b85590976 0x3bc2828b190972 0x204203bc0ab0982) (w 0x18b44f586a909ca 0x103a067c6d101e6 0x4dc41e80cf0bd2 0x33e4b5819f0782)) (q (w 0x19b2077c0df1235 0x4de4ff89b31676 0xad445080c110d5 0x150431881c3038e) (w 0x14d409b87e7103e 0x18ba09bc101110e 0x17c4533860d0572 0x141456c897b026e))) (q (q (w 0x3464388897504f6 0xba41ac863908ee 0x26cc52f88230cda 0x1f9c3f287eb13fe) (w 0x221c07783c314c2 0x25ec1d380df0202 0x38c524803708be 0x4de4a081f50c52)) (q (w 0x2a844ba83d501c1 0x117c1d381c70416 0x1e72070c06304d6 0x12dc295898b13aa) (w 0x384443814d0092 0x268c13582c510d6 0x141456c865d05be 0x141c376830b03e2)))) (q (q (q (w 0x2c433f8137060e 0x7d431480e31492 0x130425d8941019e 0x12e458c80770156) (w 0x27ac22d8c4a81c3 0x33c31480e101e6 0x130425d89410da2 0x33e0558b1900ee)) (q (w 0x136c27586e301e5 0x130425d8941019e 0x2ac25c8b1900ee 0x140a055c7b700ef) (w 0x2d7c24d897518a6 0x14dc54f87e50772 0x26ac1a740cf8b86 0x18c06784db0332))) (q (q (w 0x30e423280ab1282 0x1dc4af839b058a 0x30c2055c10104d6 0x212c54b84a506d6) (w 0x262445089970242 0xd941c28383055e 0x9ac4848a850156 0x197416f82dd03e2)) (q (w 0x292424e86510cb6 0x7d403b873b09ea 0x33e31480730fb6 0x2ac1c283830489) (w 0xb7c0f880cf04d6 0x261c3e685070cba 0x18a4087873b09ea 0x1dc4a08a231212))))) (q (q (q (q (w 0x348c03182ec81c3 0x2b64162886b057e 0x14d411887031346 0x166a09bc4f30d6a) (w 0x19f42aa817b844a 0xf541ed860112ea 0x13cc0e385571a3a 0xafc2e18063110e)) (q (w 0x85a067c465019e 0x33c28281eb0586 0x18a40fa80e31492 0x3f43c640cf80ee) (w 0xcc15f80030c62 0x141432e81d303f6 0x288c0a286df060e 0x67c2f4868f1282))) (q (q (w 0x119403b80cf12d6 0x9ac4d182c510d6 0x1c0c4d180aa8067 0x38c52486b5012a) (w 0x242428387cd03ea 0x18a4185865d0d92 0x132c4018a488157 0x211404c40cf964a)) (q (w 0x2b9c5118145164a 0x14d43d58703019a 0x166a066c077093a 0xf546a7826b053e) (w 0x2a8c4ba81f10c02 0x18c25e8099169e 0x14140e385c3057e 0x51444382df08ca)))) (q (q (q (w 0x1274573810f099e 0x262428387cd060e 0x336066886b00ee 0x1b7c16f87031389) (w 0x132c0668535060e 0x33603b849d12be 0x1dc24e81450995 0x33658c80cc81fb)) (q (w 0x38c4f68bab037d 0x18a442280430156 0x33c58f814d0eea 0x141403b849d0dea) (w 0x3cc1cd827d01fa 0x3341c3839f0de6 0x6ac5c040ab860e 0x115416f877306a6))) (q (q (w 0x348c318886b1872 0x13cc5e287e7103e 0x1414621839b056a 0x33e0fa896b0bd2) (w 0x23cc40f8d1510d5 0x17a40678887113e 0xac4b58c43029a 0x257c05581f50046)) (q (w 0xc1c07e850503a6 0x1bcc079839b056a 0x2ae0668387073e 0x33e32186570615) (w 0xd1c6ac8d211135 0xa8c31d85b3125e 0x38e2c584730d16 0x242433181151aad)))))) (q (q (q (q (q (w 0x36c27584731ab2 0x1e4c3e7899a835b 0x36c331810b022a 0xd42085c96b00ee) (w 0x1e4c43581e3059a 0x305467d87cf038a 0x11cc08589090242 0x18a40d6888709d6)) (q (w 0x2ac45080db0616 0x1dc183873312be 0x1b3c50c410b817a 0x2ac48488a1182a) (w 0x1ccc4e286f712be 0xb7c03b80db060e 0xe72085c10b05ba 0x6b64d1826b182e))) (q (q (w 0x6b40f881e30ba1 0xb7c01883d10dee 0x7ee045830683d7 0x13cc5e287e70a75) (w 0x1414621895f0386 0x82e4b585e9028a 0x85e0c884d30e6d 0x74c514820b110e)) (q (w 0x51405588a1060e 0x221c01981368157 0x7c4422826b01c2 0x14140fd89eb0156) (w 0x7ac4af8941028a 0x1f3416f82dd05c2 0x1ccc36881d3019e 0x2502019c10b060e)))) (q (q (q (w 0x42c01980bd0dbe 0x1ccc07e85088067 0xbaa019c0330d12 0x38603b80ab897a) (w 0x18041ea817b04d5 0x2ce45b781f1108a 0x12f422f809912ea 0x70c09085070f9a)) (q (w 0x257c45088871212 0xb7c0708145098e 0xcc1778b19099e 0x1dc06d86bd060e) (w 0x2664484409981e6 0x266444e40e19142 0x38607080311206 0x13cc33284c7110d))) (q (q (w 0x3844278a070f6a 0x2562070c077097a 0x257c07ec031097a 0x3562070c07701c2) (w 0x229444587d908e6 0x38448682ef12c6 0x264019830700ee 0x25ac0e1828e81c3)) (q (w 0x228444389891282 0x2f436f862912be 0xcc07082dd0d92 0x1a944e240e18132) (w 0xc1c071860f028a 0x1ad407086890e06 0x38e03b80330132 0x38c314808b0615))))) (w 0x1ad407086890e06 0x22e01983070132 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287759928510736232138759754465301),(2,9150125539248090554399),(3,117112150016204),(4,1148557009576452269),(5,14362280022),(6,14631420108),(7,9798992004),(9,1012734087889932557149410598930),(11,812186593374775213263990423622),(15,15385039450175134900229),(17,9195003956),(20,8117486221324723634320),(24,2040039),(25,17113972788),(29,9298199461219823001693),(30,93693817303197135623413787),(39,6383285104566225485964),(45,1477237857079926791),(46,93693817303195486557298695),(47,136903426236500),(57,15099961385),(58,131407076188334),(59,704564),(67,11990861078954968186946),(69,1008893188419780660),(71,136354542321748),(74,140752857571380),(81,74357461319992923332534415),(82,571993285661066193087746924678),(83,4990076945549982334363380362035355),(85,954832948044685396),(87,32038674262801896899411984),(88,1117010915222388856),(91,74962182506742967994728631),(93,62871743390167550533894278),(94,136901144248372),(96,8264934065977940910215),(99,3099179117818564100100),(100,4686035995259021467703),(101,10404368998033204142103),(102,9372063005308013936692),(103,16845537332),(104,6235476935654773530676),(105,421967749017621098016838501415330152333316),(107,636378258216773486448148144275),(108,100067571884085),(109,8322211925),(116,628941247699001404818113872014),(119,5497566633712541106244),(120,3099179116718851145732),(121,2064508),(122,10000425012),(124,3984960646211910934569),(125,990909026681462931),(126,1121519461041176663),(128,10537312308),(130,10000310324),(132,14295408692),(134,990909026547146885),(135,139102516387892),(136,572025878931538005),(137,2576138397908276546015288344617001),(146,4612240021110173220910),(147,13577272056596035665965),(150,30528956027997584028368913),(157,1148536113151058067),(158,118209782268051),(168,15237762766501980201061),(170,8377516618003343226277601250410527),(171,1878069770869022805),(172,76775866388575340004229286),(173,108209781791927237838544937),(177,557121078272726585324201902213),(181,9224227823600260079763),(185,76170591731938093320798348),(190,31133566376633557492080681),(191,604183958513249633632395526277),(193,140200551833772),(196,240188175866838092727716053004),(199,86321730297989),(201,8301958157414907936913),(206,19042574055921803428151300),(207,136354743648361),(208,563006585048891477),(214,9445881521099733680300),(215,67405731727066671241920652),(222,8191210155471250104462),(224,123709890871453),(229,614087174455935674909694009396),(230,421971238626495625348940635779010127872006),(231,1130524467044843668),(232,140204713033911),(238,107598382910851810972770309),(240,14295171158),(241,95119098552372),(244,92918665748532),(247,11610923060),(248,125905692565556),(250,15369019444),(251,774711505958502453),(252,1026915284316102709),(254,1026913085091250229),(255,1026915284114505781),(258,3726625139647538602004),(259,13577272069241694445609),(263,26297162094878091974590486),(264,17614340000011127101951973209923690502),(265,3300651863796167059305211869282711465090924548),(267,4624849954107909320210468480057396),(272,3800484193329771479060),(277,126035128817723472588546068),(279,1035932929870848134),(283,3547423),(284,1148548762098712766),(286,846783026615414598599700561924),(287,38387453493360439157252127),(288,14020088513048594522141),(295,37782510914157413711192081),(296,14094852773211485429791),(297,837764099362381959),(299,77380661420849021262086334),(302,1044931881580167208),(303,1806001728584532012),(306,32946955232168386186657838),(308,8117526746574544314502),(309,12483674284),(311,15385147562958229372981),(313,7464199112992829002547930111213584),(314,1873556825593995332),(316,126035128795205474451865645),(323,1860056472475066390),(326,14462814841979846115358),(328,70622499146272974635121726990330511407),(330,124826276897675129070723119),(331,11437233557518980341775),(332,2576175536713696768907899732140064),(334,9076653868809681158276),(336,63473212927212634327173925970670305284),(339,932349587141902486),(341,309517050082189996045583687721),(344,4685909887871848267808),(345,77077544251975361669415054),(347,74959784096699728287170576),(349,4649875535349972517949877382022667729516273670),(352,68726255525973),(354,12752117905),(360,2150098843603716459575852614696964),(362,92919404068999),(363,66498963696977144620163212),(364,15385156547615750807578),(365,16980385847),(366,12282388532),(367,12550823988),(368,12013690932),(372,102762605791365006471888902),(373,116556286443604),(375,139649050722388),(377,8818115681566956437552),(386,77380661434359820211380431),(387,11007066164),(389,134152365178932),(390,2535563671855448907461402672087084),(394,4686036005155767115863),(400,1139527814250373253),(401,15385147564608570695740),(402,118207433285767),(403,572025879401054268),(404,104465886920854),(405,391859900583944221),(408,26297162094878091974615047),(409,102763675765575525170003988),(411,2535563662182935433296210846433284),(412,8052958443916356020440079561826310),(413,100615448477828),(414,1139547060267057206),(415,11437445230550093045801),(418,117661570228367),(419,1135023664799686749),(420,113260906021007),(422,1531277205459083284),(432,1657385142521823273),(437,12618689956780719267862),(441,572024229798387782),(442,15385147564608570753060),(443,9335079439119793856599),(444,1139513522008613011),(446,136901480038559),(452,105015642783903),(453,1585320401322631197),(454,9408839379524156366998),(457,9408965503957450809503),(458,9408965504507206557855),(459,1144019320927789214),(467,67),(468,32039855016569794759639046),(469,15054263609028738867262),(471,224307217989731),(472,1067478470777610394),(473,188022327271431),(474,116008275722372),(475,210015244755023),(478,1103486374861070493),(483,11953940565911115702276),(485,9408726791184349970564),(487,116561924366468),(488,140204444549172),(489,125358554259588),(496,140754468896988),(497,1098973977932628020),(498,12027736550504854511622),(500,5152301558848911588035202345189511),(501,1112493574115811485),(503,117661570228358),(504,15436669071),(505,563003285842821180),(506,631423777533779945867128914054),(511,15053020595190753755202),(515,1022608598670229522597812822038),(516,140200014569524),(518,572004985190408223),(519,114852565035854140124397653),(520,38388006850630159885066262),(521,572025878931578965),(524,59152755433121046056936128967443071012),(527,9150292208173934755960),(529,16711311412),(531,1657429123859841104),(532,3837359664329499262984),(535,1878069770197835802),(539,76775940094459898951041109),(540,626473226191728011716364329117),(541,227057674674255),(542,572010484829167671),(543,15827801855187573325838),(544,1711436583985127484),(545,1603340847884836949),(547,77078245480472634096861318),(548,7010514936568910889104),(553,9408825870374541697174),(556,139103053660317),(557,140204712960191),(558,8032745365302281415640391833042985),(563,8191286718314182787217),(564,2150128559605231334346751075393563),(566,15034097808),(567,1071984270166769830),(572,33249260505569136455524390),(574,38387896273773801046147134),(576,76473634987712128990503090),(580,2109620688359892047141657764986900),(593,1540278906819895303),(597,2576140874392338474293129160089644),(598,12544348973408069525572),(602,463924094107836498),(606,8523669591),(615,139100167503924),(619,9150575938799018229880),(627,25692699185069677875634181),(635,7305658338148367868039),(637,2515281262251981731506388558430236),(639,1531271707766267924),(641,121510330744989),(642,1376296),(643,15234924596),(645,563005484933226578),(647,1139528367697281054),(650,1416263395848480123490771478722743074533244969),(653,38387195238936808475852831),(654,9150598493085333971064),(655,2109625640724585885447466298687510),(657,9150589481488032718968),(676,15237506057473318576142),(681,222108194734179),(683,3837359667077674434568),(685,77078245480468785201930390),(686,61146637999046475962139618168361246726),(687,15906668685),(689,9039850436711890976915),(690,1107986125593870502),(691,2576140874392338483305826174320684),(694,6896289168210393001981406527668228),(696,563005485268770898),(697,71335183677961896652873934),(699,1062977070777794724),(702,1130533264211607716),(706,9445881522749270032589),(707,115465993148859566548385839),(710,139654687866976),(711,42374213577181429352227435052864430230),(716,123314344747336099095494722),(723,104465886683271),(727,139104663568484),(741,16712114228),(747,37480722248663321169739820),(751,5192928284428571879603474630172792),(752,93091014622876103306788905),(754,86321730224261),(761,1788117074393161732),(762,562996686424023069),(766,130307430383788),(767,138554371571884),(777,311994441502579288907440308268),(781,1585320401322631185),(782,9003042556542897758381),(783,139654017433774),(784,4686035998007800537108),(786,136354475966551),(788,16443547700),(789,13577880057941779415088),(795,37782326446705681499455508),(799,9445881522749001294014),(818,954848891298914397),(822,841874185612567443835506540596),(840,9408979025751919280343),(843,93393356740225405496360968),(845,12101532540046865457160),(849,2068969201561778894193766430818310),(853,1139544861982810269),(859,9408947465916823994534),(866,9445872513899338244253),(867,9408884439714182652111),(868,134152700723252),(869,140754468831452),(871,3383639),(878,106691282632180281754689565),(879,14295646260),(880,1148557008570081487),(882,9445881518899636953303),(883,8412706181899091083316),(884,9335088446873300566118),(885,9445881505701604614294),(888,140747891441716),(890,1116980128896811128),(898,1751936540138848260),(899,120956816408628),(900,1769950938648330244),(902,1787965337157812228),(903,124824616366432827151122451),(904,1823994134176776196),(905,1842008532686258180),(907,126033542186047456325828627),(908,126035128795207673676472340),(909,126035128795207673676472356),(910,3800421123141765767190),(911,117108525678728),(912,3547445),(913,16710811732),(914,1107986125392363572),(915,1117019716415586404),(917,3514641),(920,1769972931565568044),(922,188022327271443),(924,81919253839900),(925,125906028044340),(927,15237402448841687744534),(928,3350811),(930,3547421),(931,1914087020935061521),(932,140204712779959),(933,572025878931292220),(936,995408228128080020),(937,131401304367238),(938,631424986976103888759909769366),(939,32039855025580842439712786),(940,252559716987521837668862312452),(944,3481897),(946,3547433),(947,118209782366367),(948,14942340130748496445506),(949,1783483730447679532),(950,139103321620532),(951,1157562008867946598),(952,1842030525603495980),(957,51180227330040376804243785458293030932),(960,15680218908593989484561),(961,2892087),(963,4685936895723972141087),(967,17114800311),(968,860288146155643045),(971,37480611392548597035008028),(972,3350845),(973,9076843046387410583591),(975,3252549),(982,3481929),(983,3514697),(985,1076464776828543126),(986,23623114844),(988,1135037412990492820),(989,1878068121400131634),(990,314474552895314694600280088624),(993,12282282143),(994,3449173),(996,37480611392548597034950684),(998,16577101876),(1000,1116992766971650089),(1002,3449189),(1004,9371513496330056687701),(1008,262463237744553761983627837444),(1019,1878069770264928316),(1021,3837359664329499344904),(1022,1589840494362812457),(1023,3481957),(1026,1117019159948886103),(1028,623996741022769880327166271538),(1030,1031429328699818036),(1033,61147003097275227364555517762478899266),(1035,257522055762161382530610438152),(1040,93695551301644764466978838),(1041,3481969),(1044,70126220964851420188672052),(1045,1040435979809554582),(1046,991335),(1047,59378191638545),(1048,1139548160047939757),(1049,17114833125),(1050,3800484190580992409622),(1053,631423173033954123608812273836),(1059,1117012568181407864),(1065,16913473660),(1066,1148549312122667180),(1067,9482747966749070254164),(1068,1657456061021814825),(1069,4612235510913945960508),(1070,31435797989182994966511652),(1078,1139548160517701811),(1080,77077544414117043620905126),(1081,140204712829085),(1082,9408979024649856680036),(1084,1116993323036344440),(1085,3657725147760045242221036917539496693059624968),(1088,130869171668525777130995720),(1090,14905446626656480772125),(1095,4686022487209253781536),(1096,520000640667206122526819210682484421484552),(1097,932341889620869256),(1105,1657393387718156329),(1107,7748474768760792842387),(1109,140200014921878),(1110,4612140914978859687977),(1111,4685936921012873773087),(1112,61151141169391593562277898683723096081),(1113,140204712960173),(1114,16644276252),(1115,463924093771841558),(1118,13134545706773861802025),(1120,614084758006465189480156528760),(1121,657605269384118312),(1122,623995532835148849703758168196),(1129,89767427858634905227657236),(1134,140202162643103),(1136,131407076245671),(1137,14056905430107817664580),(1139,9076798001589943164999),(1140,8191322758108935544991),(1143,14647097636781151133702),(1145,7010478906671977603212),(1146,421967748977118176718304515290640926556164),(1148,14130485214428430483478),(1154,77380661434359820144066734),(1155,14610393324560650289196),(1159,31133049840777345768955926),(1160,77380661434360918514974840),(1162,1148518522240204950),(1164,9408956492908697215096),(1165,3579082728199984545812),(1166,1788117074393088004),(1168,140204713124072),(1169,37782953658532082238308398),(1170,1040432130780553366),(1171,127005875388591),(1173,1720444884026351671),(1174,986405427054092436),(1176,4685968444012920029216),(1177,74357129229051205103542439),(1183,1657385142991847469),(1198,1153060608197492910),(1202,1711554783766814797),(1203,572014333119815728),(1204,262474118076930293647676858374),(1209,257520847131494173931167055880),(1211,7748194937404771596099170161057836),(1215,8191151593282797183118),(1216,3579082728200118861844),(1218,33551491928950896100589612),(1222,31133566349611409837727764),(1226,120956816334981),(1227,210015244755006),(1228,1720444885032951839),(1229,188022327517206),(1230,936836143399403655),(1231,436896997912608790),(1233,17114325164),(1234,210015244410942),(1235,3416421),(1236,33249445004552116728627268),(1237,108313439240333),(1240,3383607),(1241,3416445),(1242,3121505),(1245,37782510914157413711216669),(1246,13023973307280238501910),(1247,12655038425806047469590),(1248,188022327238678),(1249,1148505324610617464),(1250,17181393061),(1252,4685936913315822444552),(1253,3383679),(1256,74961518099658103785185400),(1257,1477234008789426193),(1260,3121521),(1261,981885336094474395),(1264,12819202207),(1265,9150242665829321703544),(1266,140204713083100),(1267,17114259632),(1269,141295700902008),(1270,1148505326489878670),(1272,11363464596172743024676),(1273,3137889),(1275,309521885453296455196713787433),(1276,623991905946860888497117528197),(1277,2548021),(1278,12544348973407935283220),(1279,3416405),(1280,22884917340),(1282,463924094107836501),(1283,3514721),(1284,1107986125325435030),(1287,9445881522747994783951),(1289,12483698857),(1291,17114259603),(1293,990904629574475930),(1295,563006584780415061),(1297,1116974629257904180),(1298,107607015996085505559281668),(1299,139104663568468),(1300,125355601207437),(1301,262470492037476332793191841836),(1302,32039670540121858879045636),(1303,9408965508355497320620),(1306,140754602557599),(1307,1148522370866495638),(1311,180324470693905),(1312,604183958513357732669514031252),(1315,3416373),(1316,1116972980930379896),(1317,995412629462950021),(1321,193520556802127),(1323,29319845709414273399390228),(1324,3514709),(1326,2576175537922253577066116484079652),(1327,3383655),(1328,193522435891285),(1329,210015244476478),(1330,1589840494430314534),(1331,1819512527466643500),(1332,963870386419851397),(1335,14094852773211485487126),(1336,1860056470931357718),(1337,66498594640497929928933512),(1341,113260906135695),(1342,71334888489512774304661644),(1344,14020097521897922011165),(1346,1433767),(1347,105015240130715),(1348,1157562007659987028),(1349,11437553313092724973609),(1352,139654017433791),(1353,628941247698974383220349649038),(1354,14228693133),(1358,3449161),(1359,3837359667078345818120),(1361,3837359660480604667912),(1363,38387896057572428341461030),(1365,120956950651027),(1366,1720513058646966399),(1368,6530863560755663478926),(1373,8560329705974398378119),(1376,1477236209624621061),(1378,1139531116677685405),(1379,1153058410315161769),(1380,11437260579666835972134),(1381,1067478470777610388),(1383,127005875388551),(1386,38388006895682650443800607),(1387,4686035998007800537158),(1388,16644374633),(1389,3514711),(1391,572014333119815688),(1395,1139547059529613432),(1402,188022327517254),(1405,140204578291884),(1407,1117009815576559736),(1408,9445872501804105965716),(1409,193520556285969),(1410,1531279404817883218),(1412,4612235513113439019090),(1413,89464237146016167670128648),(1414,1130507972356915350),(1417,3023159),(1418,4686035998007800537143),(1419,8117454696127331991696),(1420,121),(1421,124807321936022),(1423,1026918033095172228),(1424,130870057148278909912268808),(1425,3547447),(1426,87421107708039),(1427,12986944727638283100177),(1428,1477234008789426184),(1430,75566940564456010818404530),(1432,95117487751301),(1433,1477237858892300356),(1436,38387453493353840409575455),(1439,14610298737421724516418),(1441,1711436584052219964),(1442,4058770142156972228640),(1443,32644834489262066062721056),(1444,1477236208819634246),(1446,124830114095222515898703894),(1447,4058752123909030936608),(1448,9335097462319832473764),(1453,999899734335545494),(1454,8191250689517163823239),(1455,15237479035876023918633),(1456,9445881522749001547966),(1457,61147003097275227364510479565839515692),(1458,8560320698775009263749),(1459,15385052987366054330388),(1463,3579060207452397240342),(1464,63475173286816934754680979),(1465,67707446749697457930748040),(1467,1544788003199983624),(1468,11953940570859454898180),(1469,17181368465),(1470,1544791853302857796),(1473,9076897086833086128283),(1474,8265069183311872639112),(1475,8228180198764080906376),(1479,1711436586065633372),(1480,1711436586065240109),(1481,17181958289),(1485,9335169515514951745656),(1487,2576128490155799620174094440783916),(1488,4685968447861210726448),(1489,4686036005155766927408),(1491,990887036314615953),(1498,999903582089371783),(1499,38388006841633956014825492),(1500,4685936913318104317974),(1502,421992675450469732950147045757137185054751),(1504,1477237856945709064),(1508,140204713017564),(1511,3023177),(1512,454916894853079122),(1513,1477237858892283912),(1516,1008928926440464542),(1517,188022595969046),(1518,7748727293939270622022412823879742),(1522,1711436586065633340),(1524,9076838540034976899143),(1525,1035907085978312785),(1527,9076843046387410083975),(1530,609136323133350497794323972231),(1534,127005875339414),(1535,9224227823600260079773),(1536,140200014921894),(1539,515036255277526834930227658884),(1540,2097215),(1541,1040435979809374353),(1542,1035944471051493460),(1544,15100870713),(1545,180333127737361),(1550,13503584176538181550119),(1551,9482639868267144069262),(1554,1556529),(1556,1153051812037230782),(1558,38388006850642804537008148),(1559,93091014622876103441031209),(1562,12483698833),(1564,1116994974048518160),(1568,228706942402622),(1569,136354743525417),(1570,140204712845471),(1574,1720444884026318879),(1575,92362802389045),(1577,9076838540037728886919),(1578,15436415081),(1581,9445872501804105965589),(1583,210015244214303),(1584,1035927981732978822),(1585,12819292332),(1588,1711437685778587708),(1591,15302434957),(1592,15089819494550180372486),(1593,1711436584052031547),(1594,9408965508355497582782),(1596,1044931881915957383),(1597,210015244132399),(1598,140204713083116),(1602,1531279404348096532),(1604,9298163434072474353694),(1606,127005875232913),(1607,37480611401557445557133340),(1609,2150175606465360032561456377667590),(1610,1116979029250982008),(1612,128452205509049651562856456),(1616,74962477438447873416003704),(1618,3837359660480470450184),(1622,9335169515514481582200),(1623,9335151509363248971948),(1630,9335178526562496782484),(1631,74962403890190398388502692),(1632,13577366645385034596400),(1634,86321998757981),(1638,106691540755986326418145288),(1640,74357129229057803783684231),(1643,210015244755054),(1644,990904628500660369),(1645,6493970066010503446663),(1646,194072326152254),(1647,563005485268770852),(1649,14647106643980540108804),(1651,981886983952621719),(1659,995365345026359356),(1660,188024743452694),(1662,67707926365043374379090056),(1664,17114833079),(1666,1148557009711120574),(1667,17181278367),(1671,12752208017),(1673,4685968447862351577136),(1676,196819494387791),(1684,9335178535359059730605),(1685,210015244214327),(1688,17114800318),(1690,3394592769462939918358),(1693,17181958303),(1694,1855540226450571272),(1696,1531279404817883156),(1697,1657385142991986736),(1698,140200014823574),(1703,11812569247),(1705,193520556302353),(1710,1139548160517644445),(1713,2924853),(1715,15200387363504195518484),(1723,74357461301979076927676551),(1724,100616656552071),(1726,15385134050509878386741),(1727,11363464596172743024660),(1731,17181253777),(1734,139654017433777),(1737,9408911461862038323398),(1739,93091014604860055328464916),(1745,9076870068535266394247),(1749,26297272802364682087604255),(1751,1067474069576982676),(1754,118211661512887),(1760,4612140935321770958889),(1770,118208171507848),(1771,120956816408709),(1778,118210252169382),(1781,126457663250599),(1783,115461750924706449433026670),(1785,123314344715807602564980802),(1795,1107986125593870486),(1797,17181368479),(1799,210015244230715),(1803,990904629574475924),(1804,93089354384378223936118804),(1806,1477234008789426183),(1813,17181958313),(1816,17114833065),(1818,17181368489),(1820,59243416400319521383055493),(1824,783720903834050715),(1825,8117351106189076889745),(1834,67102135280663800726134934),(1836,2535563671855448907461402336337926),(1841,12101532540042435690501),(1846,9150296695278269636637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a42168d870111 0x98c38381910056 0xc1c04a89c50de2 0x2a1434c8c78812b) (w 0x7a41f18a13001e 0xb7c21185cb012a 0x28a410b4099817a 0x1d4438340e1860e)) (q (w 0x1a64462840502ea 0x26407081f5098e 0x172c05e842305be 0x25401985070e06) (w 0x43c26540998116 0x22c04a80990dfa 0x2502045c077093a 0x127458c8099886e))) (q (q (w 0x381a071c07701c3 0x42e16e8d790676 0x78c0f484c501c6 0x1c0418380330f9a) (w 0x1cea087c08b012a 0x131437380e305ba 0x25438080330a96 0x5ba04ac08b021e)) (q (w 0xb3c1a980bb0816 0xe6c542854d04d6 0x7bc6318565073e 0x4d40a4812b001e) (w 0x102c05440bb85ba 0x3742a680bf02e2 0x11c00789c500e2 0xcbc012826304fa)))) (q (q (q (w 0x2ec0a68e070e4a 0x1b2432386291452 0x131426480e305ba 0xc1c01980cf0f9a) (w 0x38a012c0950116 0x25601980bd0dbe 0x271438084c501c5 0x7a4085809505be)) (q (w 0x1f34045802503c6 0x5aa012c033060e 0x353c0078a1305c2 0x78c0f482d513c2) (w 0x22e0128307019e 0x5340d8854d180d 0x256007812901ba 0x25ac4ba84f90341))) (q (q (w 0x1b9c45a8b191282 0x5342ea854b17de 0xe6c1d28095025e 0x1b7c28387cd163e) (w 0x33432384cf01e6 0x28a40128033017a 0x22c183830b0c52 0x25ac27c8110812b)) (q (w 0x22d434689891282 0x341c2a58ad90dce 0x18a4608809503de 0x1b7c18580f3019a) (w 0x9401984cf017a 0x72c58440958116 0x25044b5869f08e6 0x304434680771312))))) (q (q (q (q (w 0x2b64019876d01e6 0xb7c4e287010116 0x307a05dc307012a 0x3c135812f013e) (w 0xb840fa81f1101a 0xc1c04a82df138a 0x2ee26280bb004a 0x255c4b7843d1201)) (q (w 0x1a2405582ee817b 0x337c41a89588157 0x8c0a68115017a 0x3cc16e81d303ea) (w 0xc416f89c50dfa 0x33404a84c70156 0xc1c01980bb004a 0xafc4e4402380ee))) (q (q (w 0x2fe4b1895910c6 0x33e40680e91189 0x2fc0678cdf0179 0x2c940a680590086) (w 0x2ac011800f025e 0x1bf407984c70d32 0x271405d80cd0062 0x192416f82dd05c2)) (q (w 0x940458505012a 0x74c2838077093a 0xbaa011c033060e 0x342012cc0d062a) (w 0x288a019c68b12f6 0xafc59040438992 0x21ac03187cb0412 0x16ac264866d1212)))) (q (q (q (w 0x38ac5c985051822 0x36c41686f90812 0x3d4007807708e6 0x2622045c023020a) (w 0x20b4021808b0992 0x12f403b40438046 0x1894021c0430117 0x256011810900ee)) (q (w 0x155a055c4bd1289 0x71c0318833068e 0x38ac42f85050ba2 0x2a241e8859d1726) (w 0xf6c04a808b128a 0x40403b8739126e 0x10c2bf80230212 0x11cc33284b48117))) (q (q (w 0x1d1c431409581b6 0x13fc5c985050f8e 0x256c43f896301a2 0x37c1ed85a9012a) (w 0x1dc04581090202 0x1dc25e80230086 0x258c3ec84b4812b 0x25423986f7097a)) (q (w 0x25603b808b0086 0x27fc05dc7e714c1 0x22c06d834d017b 0x22e03b802301be) (w 0x254045882d12bd 0x1a428240438086 0x67c4148ad880d3 0x4142df89750b3a)))))) (q (q (q (q (q (w 0x22e02180230212 0x36c06f80bd09fd 0x404045868b110e 0x2b3a04ac0770046) (w 0x13e406440bd85ba 0x404443898901b6 0x10c4ba80bd1212 0x8c07a81051492)) (q (w 0x2f603b808b0d16 0x32fc43d85e70c55 0x25ac0e986290aaa 0x18c1dc83c10496) (w 0x21ac15f8463147e 0x2f437c867d1726 0x208c04a895f1822 0x1f2c3e387650f5a))) (q (q (w 0xcc28280df09fe 0x25d40118101110e 0x10c03b808b0d16 0x10c58c82ea8067) (w 0xce01181090066 0xb741be408b8992 0x2c541c58903113a 0x13fc4ff87e709f2)) (q (w 0x1ba4079893b01be 0x220c344849d0212 0x256403b80230202 0xcc01880430116) (w 0x2fac5938866812b 0x2543b789791726 0x27fc3f3808b12b2 0x220c07984f909fe)))) (q (q (q (w 0xc434486e91276 0x40408480430066 0x1dc24e802301be 0x35f435087568047) (w 0x1b3c1d784ad15ea 0x1f940728c7113fe 0xcc453089810fce 0x117c48182d3189e)) (q (w 0x8c1d3878f0ae2 0x13ac282897108e6 0x1bdc71584c912b2 0x13ac50280338062) (w 0x1414627890e8087 0x484715807785a6 0xe1c26480231132 0xcc02186f71a62))) (q (q (w 0x13243c788fe8067 0x2722019c0430066 0x141443182b500c6 0x258c71a8b7b074a) (w 0xc4264895911fe 0xbd410940438066 0x394076876505f2 0x18c3f8885b07ba)) (q (w 0x1a7c3da8ad70c42 0x315425a897910ce 0xe9c71a8b7b0a0a 0xcc23980310046) (w 0x2432045c45f09d6 0xc40458903097a 0x672021c0430066 0x272c25086d7007e))))) (q (q (q (q (w 0x117c29b87e50d9e 0x12f44b88ad70532 0x1a7c31080e501da 0x13ac2398031074e) (w 0xfc25a876e807f 0xc402184730046 0x1c0407e403f89d6 0x10c380803f12c6)) (q (w 0xd7c616403f8066 0x287c58a89788087 0xfe01f80330062 0xce01f80330b19) (w 0x1324019803f01f9 0xfe34f82408067 0x2cc406184450151 0x22e03582610596))) (q (q (w 0xcc04ac4c10015 0x36c04a40338d12 0x2a019c6890066 0x1a2417584c1097a) (w 0x2512054c033098e 0x131c42980a91c62 0xa9451a40bd8066 0x116c2878d05120a)) (q (w 0x2f403b85d10242 0x2a44a286751242 0x130400580310046 0x1a2417588530dfa) (w 0x131c019805f11f6 0x2b1c33a80aa8153 0x1a24260800b05d6 0x130400588570066)))) (q (q (q (w 0x2ae344803305d6 0xbac54484bd0e45 0x225205ec0330d12 0x251403b81211a76) (w 0xbac0558023097a 0x2c019805f11f6 0x2e34480bd0982 0x141425e8e2b1289)) (q (w 0x23ec05485e901f2 0x2c49c802300be 0x1c8c019868905d6 0x9404a405f8066) (w 0x2c49c859f0062 0x17c544868905d6 0x2e26380a90066 0x1cfa012c2590a09))) (q (q (w 0x6c06340338242 0x16a42df897480bf 0x256354858480ef 0x110a054c57d0d99) (w 0xb9c1bc40ab8ada 0x2fe3288932817b 0xc12063c67f0dc9 0xcd461740cd8cfa)) (q (w 0x34637c8d3a819f 0x263206ec6a90d21 0x176430940e3866a 0x3ce2d5820681d3) (w 0x36a045c0030115 0xcd40be40c98192 0xc601880b681eb 0xc8a05bc5b116bd))))))) (q (q (q (q (q (q (w 0x19f41fa40f98b6a 0x40633e858e81fb 0x44a082c3350555 0x75c0694109866a) (w 0x42e05083e881a7 0x1ee2087c5c312e5 0xeb44bb41138d6a 0x4ae16385048253)) (q (w 0x141209bc2c90a09 0xb0c282414583ca 0x5be166850482d7 0x14120b8c5c90a09) (w 0x1b4282406f80de 0x19e033850480db 0x14120bdc2150a09 0x87c282417d8432))) (q (q (w 0x6c610e8504833b 0x14120e5c1e70a09 0x93428241e383da 0x79e10d850483cb) (w 0x14120f4c2550a09 0x8c411441eb84b6 0x7be118822c83db 0x7f20f8c23103ed)) (q (w 0x8c40fc41f58462 0x7e611882ce83ef 0x1c20fdc2310ba9 0x6c42cb40718462) (w 0x81e39089f083fb 0xca20fec68503f9 0xdfc1cd420b8362 0x856337857a8427)))) (q (q (q (w 0x85e036813d001d 0x351445586570201 0x56c1f241019b6a 0x4f463889090f4a) (w 0xfe41008041086a 0x1ea4403824707fa 0x16f40ec83c10eba 0x71c0c380b28083)) (q (w 0x14441ba89868167 0x16f426d812d1282 0x17b47078796825b 0x2c044f586311516) (w 0x221c0968cc1130e 0x209c6cb80df0166 0x291c4d889cb0e56 0x1d743ad87630eca))) (q (q (w 0x25ec15f8b0b102e 0x1184031833505a6 0x2ce2de81d90ab2 0x194c32a83f1014d) (w 0x1d540df81bb0c86 0x4cc33f852b08a6 0x4b60d88c00814f 0x318c1f780531055)) (q (w 0xac0f8405383fa 0x15ec2188283027b 0x254426280e082b7 0x38658c87010df2) (w 0xcbc1b2865b17b9 0x6c45a681150652 0x61e4e586cf0d0a 0x5642c982af1bc9))))) (q (q (q (q (w 0x7a20fec1b10aaa 0x50c1944145828a 0x2574580414383ce 0x18fc1d08459054a) (w 0x594453421996c2 0x4d40f38d4482cb 0x15540f18b64826b 0x640c541e782e2)) (q (w 0x87629484668437 0x9210bc1b1042d 0x7aa10fc25d18c2 0x8a6194832f0f22) (w 0xb8c194817b04d5 0x3a0bdc9150306 0x6fc0af816104a6 0x5ac13541838376))) (q (q (w 0x1ee03d808a845b 0x3c095806d0289 0x196c32e82e51076 0x4b409a81b10c92) (w 0x516398828c8117 0x8c645180e90c4d 0x195c32d844710e1 0x4d40d8826104ce)) (q (w 0xe0433e808b025a 0x4b634086b68117 0x92120c06719b5 0xe040a142298452) (w 0x916095826a8287 0x15d2126c1cb03d1 0x94e33485f90396 0x956034806d001d)))) (q (q (q (w 0x966140828504b9 0x2e64498a7b0171 0x4e072848b0025 0x1c4c1d4801517a5) (w 0x96e3028548802b 0x1662093c271024d 0x5ca00ac4dd002a 0xee454a849301be)) (q (w 0x1d4a138c4eb13fe 0x9542f2412f825e 0x50c50b8139001e 0x9ee19c876a8287) (w 0x268a053c387014d 0x4ac11642838256 0x2bec3008c74845b 0xad4095816b1a86))) (q (q (w 0x2d0c4fe428d8736 0xa3e27589ff1366 0x1560128055043d 0x1b8406386c50019) (w 0x3210fc6f30d52 0x1b8433480c7012a 0x5bc1cd42998de6 0xa24210846a853f)) (q (w 0x30e03e80c31126 0x6c409c82170451 0x85e0b885551576 0x25429084590a2d) (w 0x33433480dd13ca 0xf0413740dd8de6 0x6c46f2808a8453 0x1ecc517426f8702)))))) (q (q (q (q (q (w 0x2fa151c2610722 0xca451b8c7500ea 0x23846a240758546 0xf7c70e40bf83a2) (w 0xa8e4c28b6283a3 0x7ba152ca611911 0xe0408042a98552 0xaae29581018272)) (q (w 0x195c1c0810100e9 0xa6203ac1391156 0x1ac061410181ba 0x30d4135800f03e6) (w 0x25c04d838d0276 0x7ce0998387037e 0xe4c586804d0551 0x70214cc131037e))) (q (q (w 0xd5c639409d813a 0x4fe09f8cd08383 0x2e12033c0671185 0x3362022c04b008a) (w 0x17ec14442a98206 0x952161cd4f010a 0xb1e6ea819502be 0x1122164c3bd04d5)) (q (w 0x5ac0ac826b02c2 0x94c6a789e102de 0x192469442cd8aaa 0x1d9c167c39b0cae) (w 0x2a216ac37f17fa 0x194c54a8a41027a 0x4f633486cd0332 0xbf417f81d506c5)))) (q (q (q (w 0x3429481be85bb 0x390c04d813319b2 0x87422c409b958a 0xd8204dc1330136) (w 0xbfa10ec60b0572 0x28aa16fc2fd191e 0x159a170cc5f076e 0xa8a175c9310562)) (q (w 0x195c43642a3927e 0x9ac171832c85db 0x38c4b542ef8712 0x3c01780c281c7) (w 0x65c120815f00ce 0x1f409b82611c86 0x157c16b8b00805f 0x180c23e40678d96))) (q (q (w 0xa4449582a2826f 0x26c452f89cb1046 0xa4630187770efa 0xa8e4f085230305) (w 0x5841de83b10d99 0xdfc109822d0d5a 0xa4e1498968845b 0x2e4466b84ab132d)) (q (w 0x1f9c3f289b31396 0x1a0c6bb42d78d3e 0xbe65ae88e885e3 0x1bba182c44f170d) (w 0xc1e30083b9039e 0x7f216dc2db0679 0x21ea0fec1710d0e 0x318a184c7610f5a))))) (q (q (q (q (w 0x2502185c3a50256 0xc4e24e830f83c2 0x5c434181330599 0x47400a82fe859b) (w 0xac43908a9d022e 0x7143f887e9137a 0xdc4169845f1aa6 0x5340ce8c94802b)) (q (w 0x1bc0b780b103d6 0x3640ca42b1932a 0x1a742548c950cbe 0x180436b85911b46) (w 0x7143f28b391396 0xdc4158886b1aa6 0x155448482cd1142 0x117c341821702e2))) (q (q (w 0x221c33489e51312 0x85e26d831309da 0xb0c09583990305 0x2b14099810b001a) (w 0x4ac0b58cae8563 0xb0e33485f70586 0x6e44bf818d0481 0x211c158844508da)) (q (w 0xf844f282c30a46 0x3fc56281330cd2 0x17dc2914241992a 0x5ac0c18caf0563) (w 0x9040e58d4f13c2 0x221c09982c701fe 0x257c26d831309da 0x2345c242c38cd2)))) (q (q (q (w 0x204c21983d9087e 0xad4435882300de 0x344c0e2884d109e 0xe9c1b8851b189a) (w 0x144af860308be 0x25d403b82c31142 0x19a44f28989042e 0xc4c27484dd0ab2)) (q (w 0x85e4af84db130e 0x1540f5827d03fd 0x15625b813f1bd6 0x269c5b381df0155) (w 0x37bc1ec884913fe 0x180c366869d06e6 0x21453e40ab806e 0x5ac164402f805e))) (q (q (w 0x148c0178d4f13c2 0x2ac320864700aa 0x180c1e989a90bce 0x37c07f8c950296) (w 0x4cc11682c71312 0x221c243897b188a 0x67c4af845f09da 0x173c26d83130782)) (q (w 0xbe4b589750aa2 0xad4435806f03d5 0x22bc68981c50402 0x117c30183710a36) (w 0x10041bd825680ab 0x31c033812b0bfa 0x19fc1d286a91792 0x1402a898913d6)))))))) (q (q (q (q (q (q (q (w 0x25d42e7802f1142 0x261c18984ed110e 0x67c4b5895f09b6 0x6cc0cb402f842e) (w 0x196436682f10abe 0x187c2cd86530c8a 0xfb402b80a1013e 0xb1c64a814b033a)) (q (w 0x1a0c26d8c450266 0x212c54e8bd280ab 0x1a740a686d700b2 0xd2c36686ab19ce) (w 0x7a202bc1951596 0x32540a581ff033a 0xe5c02b806781fe 0x15e368819f0736))) (q (q (w 0x354c2f387810fd5 0x4ac0b5886b195e 0x67c02b82b502de 0x354c43540579142) (w 0x5343d6806f0fd6 0x166c1ea84b31692 0xd2c135817d055e 0x19c341845f032a)) (q (w 0x221c26d839b072e 0x14188896b09da 0x1e02033c6d11142 0x354c1a087eb04ca) (w 0x21ac135860b0c12 0x5bc095816b1742 0x15c3228067056a 0x117c26e83a706e2)))) (q (q (q (w 0xc444b583c1033e 0x221c02a88a1000a 0x15626d831309da 0x4ac0d6837b073d) (w 0x27ac02bc3a50d52 0xbc34180551312 0xbe4af8987042e 0x26244f5867f00ad)) (q (w 0xf646494055930e 0xb7c15a847907be 0xa441b2836f0736 0xb4c19a82090212) (w 0x16ac27684e909ba 0x10e202bc45f0c06 0x1d9c6f28657150a 0xe9c02b890906fe))) (q (q (w 0x27944c4855912f6 0xc4c27688870cd2 0x257c26d8987005e 0x60c15880a880af) (w 0x19e334861d03e2 0x166c3d882011641 0x21ac6c68063147e 0xf3c20e899d0802)) (q (w 0xad403383b9152a 0x136c33489e50736 0x170c2aa86830266 0x19e64a83ed01fe) (w 0xbc429181b51435 0x19c4f088310caa 0xa8a033c4db192a 0x4f401085f70bf2))))) (q (q (q (q (w 0x4cc26d8dd50332 0xb543e88066810b 0x25d409984db010a 0x13b4443848700ae) (w 0x261c4af802f0626 0x166c15f82f280af 0xc4ca81ed10d6 0x1c3c3bb40038b86)) (q (w 0x31c438982dd022e 0xd04001800f006e 0x120c273817504ce 0x221c1d384db08e2) (w 0xcd4169831109da 0x1e1c4ba868306e2 0x1e640a788a1000a 0x75446982428007))) (q (q (w 0x18242cd8a2b0402 0x344c1a086010c16 0x170c4bd82b51872 0x2b244fd82dc806f) (w 0x9ac10087990682 0x10cc6298bf50b32 0x19e19a82d309da 0x2dcc5488a7b0b35)) (q (w 0xdc1cd839700ce 0x51c00a83ed10d6 0xe9c06f8c950296 0x170c27484dd12f6) (w 0x1a0c1b883350622 0x143c389750aaa 0x221c33489e51312 0x228426d898709da)))) (q (q (q (w 0x257c017831300ae 0xc2198598802b 0x120432f800d0952 0x4f406c85f70d86) (w 0x15541f08015032a 0xc443c389750d06 0x121c4bd83a7000a 0x221c33489e51312)) (q (w 0x257c017831309da 0x15c45084db130e 0x28b40098c848007 0x7445a483d90b32) (w 0x20043d78a591582 0x13a41d3845f117a 0xe0c721400d92f6 0x122443580df0136))) (q (q (w 0x136c16983350166 0xf040ec84ed110e 0x4c16a89088027 0x344ba84db0266) (w 0x269c0aa87a6801b 0x3c02c804117a6 0x27ac1b88325029a 0x37c4ca8b010162)) (q (w 0xcd4059848910d6 0x34450800505a6 0xe9c26d849d0782 0x7642768887130e) (w 0xc4c001896b1886 0xc3a001c95f005e 0x257c001849d09d6 0x2692001c00b097e)))))) (q (q (q (q (q (w 0xa5439089cb05be 0x14dc31a87f10fca 0xbba006c2d31302 0x84c0a0812b02d6) (w 0x390401440138d0e 0x34641ef82e8802b 0x180c52f87c50b02 0x1dc31c8837107a)) (q (w 0x7f45db803f12ea 0xd7c4bd80031312 0xbe0e582888053 0xde0df82f90149) (w 0xc040c582770251 0xd6c094403f85a6 0x272c2478475007e 0x1f94390874513fe))) (q (q (w 0x15041dd87f10fce 0xfe075845f14ae 0x974020c171045d 0xe6c6a781cb03d2) (w 0x2284037816f0182 0xfc0e381c310d6 0x221c4bd80031212 0x5ac504403f92be)) (q (w 0x1445082130256 0x15e18886870272 0x374482816b0745 0x26244f5867f08b6) (w 0x15c24386b5007e 0x28046a0403f8626 0xfc4b580eb0006 0xfe4af88870626)))) (q (q (q (w 0x14da02bc7fd0a6d 0x19e19a845f0dba 0x2165458b130439 0x1f9423a89cb0251) (w 0x246c29b89810776 0x3ac22f806706b6 0x148a033c97b0006 0xe6c01b861d084a)) (q (w 0x2ff411188311816 0x195c1bf8b1b0cd2 0x299429b409f8ece 0x80404f8975014b) (w 0x22841bf8db51bca 0x19c48480050272 0x19e2e1845f0006 0x19c4b581d910b9))) (q (q (w 0x257c22f80030626 0x12740f040678b86 0x814080896a813f 0x25040758005066a) (w 0x262462288a1013e 0xfe443803f00ce 0x25ac1d180290081 0x97436881110e06)) (q (w 0xd7c31b81d303d2 0x5bc03780eb0006 0x261c22f824f10d6 0xe1c1cd402992be) (w 0x228406080291312 0x26ec43581c302de 0x117c04f8941049e 0x257c01f8987110e))))) (q (q (q (q (w 0x27c53089408053 0x221c5408841140e 0x1d2020c95f130e 0x70c3f387d1054a) (w 0x3ac4dd828f0bea 0x1044c484bb1282 0xfc4c3835f0052 0xa64af888708be)) (q (w 0x4cc48487871141 0x12fc014403f8272 0x10600288a08053 0x57c25b83f10371) (w 0x224a033c1330906 0x11b40dc8ab1031a 0x1d664a810b0142 0x14a403382551baa))) (q (q (w 0x353a033c1330052 0x17dc0e58caf02d6 0x32b442382c70482 0x2863348029158a) (w 0x4cc6ea8b7104a9 0x1d2055c6510c9e 0x14a403380ab0296 0x92033c1330052)) (q (w 0x35040e987c102a2 0x173c06f814b0442 0x32b405082c712d6 0x180c2d4800300ce) (w 0x12ec4a089751312 0x4ac68340258052 0x1d63818067874a 0xc11f88a1004a)))) (q (q (q (w 0x2624301895f08be 0x1044a0402592ea 0x94484809f0026 0x96687886a8027) (w 0x117c00180571211 0x292020c95f1312 0x1041bf83290402 0xfc22f85a90006)) (q (w 0x257c4c489750026 0x1e1c0028312807f 0x25d4009803f1142 0x83413d40139312) (w 0xc6c18c81c1023a 0x2c8c4ff89b304f2 0xfe16987f10fce 0x10606f83331929))) (q (q (w 0x25ec494803f14c1 0xa5c0498272807f 0x26cc12d88230382 0x1f9c3f287eb1646) (w 0x16a43028a530fe2 0x16a02bc2d308be 0x2a743b5833907be 0x1f9c3f489ff04f2)) (q (w 0x21aa02dc5a90c36 0xd9c1b6805b053e 0x24a402b803f06ca 0x10201fc2d312f6) (w 0x239c1fd404192f6 0x1040a6805904aa 0xa400184330a4e 0x27fc25d89410cfe))))))) (q (q (q (q (q (q (w 0x15e3f48a9d0fce 0x16e22f809304b5 0xea417482f50881 0x2f041fd80c507be) (w 0x1040a6805904aa 0x27fc4d98a9d00b6 0x186c3f387e50fd2 0x16e22f85a912f6)) (q (w 0x2dcc020808d04b5 0x1f9c3f2805713fe 0x117c2d480290006 0x53425d894112be) (w 0x21ac0b78a6100de 0x257c001803f00b6 0x50c48486d100aa 0xfe25d89410052))) (q (q (w 0xd404089a30519 0x1f9c3f582711046 0x7a201ac1e30d6a 0x21ac0b780790172) (w 0x12c40f180350c36 0xfc0a381490162 0x12ec4a081a112d6 0x15445085a90006)) (q (w 0xd64af86d10052 0x8644b5836501e9 0x25d44c389eb043e 0xfe014867f0da2) (w 0x68c217825b1455 0xf44b281c101e6 0x9e4411833f1042 0x1fac59189ff1366)))) (q (q (q (w 0x29843f887e70fca 0xcd4169820908be 0x87c06f80e2807b 0x1401e8987007e) (w 0x24a400184bb1282 0xd44ba802912f6 0x257c01480a71142 0x2922009c01312ea)) (q (w 0x29ca01acb25031e 0x45c386403d80fe 0x12fc009403f823a 0x32540ce8bf48027) (w 0x196424182551baa 0x148c42383e7096e 0x15e00986830052 0x15c28980ef058d))) (q (q (w 0x2b14166896b0782 0xa422f80130006 0x257c03a84bb1282 0x15e40f2859280af) (w 0x16bc1dc855502e2 0x5345e8848d12d6 0x27fc4e58041134a 0x1f943008609130e)) (q (w 0xdc411f8ad50fce 0x15c45080050a6e 0x117c00986830006 0x262425d89410052) (w 0x1c9c2cd404192be 0xc7c4d2820117a2 0x1fc43f28b231396 0xdc411f85370c02))))) (q (q (q (q (w 0x12cc450890905a6 0x10408a81330272 0x4c34180031312 0x12ec4a0895f08be) (w 0x60c095839a8083 0x9546ea80ff00af 0xa429583870276 0x15540b8859680b7)) (q (w 0xfb40ce82c112d6 0x59c2b1407f8d06 0x15da046c847118a 0x5f40f2826b1b5e) (w 0x385c135409382e2 0x155404985930c2e 0x21542c9409382e2 0x10ac2bb81e50396))) (q (q (w 0x5c4363808d0126 0x55c138896b0aaa 0x594435861b0fce 0x954036806f0906) (w 0x228403f8c95029a 0x4c341800300b6 0x15435a84bb1282 0x257c01480410da2)) (q (w 0x27e454a817280b7 0x103a036c17103c6 0xf042f4850b11c6 0x2c4036896b033e) (w 0x1ad402d81470292 0x250402086d100aa 0x4c01480030976 0x25ec06f800c8083)))) (q (q (q (w 0xc006405582ee 0x2504014817712f6 0x1ed202dc6b50976 0x16c000878b140e) (w 0x12ec4a0833508be 0x22c202dc49d0006 0x1fac3b28a9d1046 0x21ac3da87f10fd2)) (q (w 0x117c00180550136 0xcd425d89410b86 0xa402d83650d6a 0x15633489890336) (w 0x81443580df0135 0xd9402a896b0166 0x12ec4a0802900b6 0x15619a819b1312))) (q (q (w 0x298202dccdd14c1 0x1eec4b2847505ae 0x1a7c16989ff1366 0xda43b883af0176) (w 0x1a7c20989f700b6 0xcd40428055130e 0x25ec494800305a6 0x12ec4a080130afe)) (q (w 0x144c29140559312 0x98416a8d0f006e 0x24946da870305c6 0x2424705837f0ece) (w 0xa44af801300aa 0x317c531845c806f 0x4744e5882311de 0x26f400687e50fd6)))))) (q (q (q (q (q (w 0x2b5419a86090a6e 0x24a40028371047e 0xda006c45f12f6 0x262400688a10266) (w 0x257c01481770006 0x3262006c4bb1282 0x3b4072878905a2 0xb4466640018002)) (q (w 0x123c0eb847714c2 0x291c2e1800105fe 0x704169827913fe 0x2fa41b040019366) (w 0x1d943d7882713a6 0x21ea01bc2bf0ec6 0x117c3d4881f10b2 0x7040a240558b86))) (q (q (w 0x75402a89b30002 0xdc124824b0406 0x21ac1a48063057e 0x1f444b5855503e6) (w 0xaac0df8dc11212 0x14ac46e8387130e 0x12740cd8133188a 0x1a0c4bd89290006)) (q (w 0xa42e1895f0026 0x3436884bb1282 0x316c10240018082 0x374066896b08b2) (w 0x250401480130de6 0x1e2c5038a608027 0x11dc16883190053 0x291c17f848f03ae)))) (q (q (q (w 0xb4c19a827913fe 0x2b2201bc9b30382 0x3b407282d10052 0x26cc13c81c1006e) (w 0xc05d833505a6 0x25044af897b1252 0x294a01bc9870082 0x28ac01f88f50f06)) (q (w 0x123c17f847503ae 0xfe3b5833505a6 0xfc477802900b9 0x26cc13c89650ed6) (w 0xcd41698a4713fe 0xdc1b3836d0176 0x1044bd89290006 0x4c4c3894112be))) (q (q (w 0x44508005066a 0x10425d8941001a 0x1fac30083088003 0x625f80008007) (w 0x2006c30b073d 0x186402940018016 0x6c40ac859304c2 0x4e2aa81710d0a)) (q (w 0x1a7c26f84ef0a29 0xf745be83b28053 0x1b3c3ea8a24806f 0x7aa01fc837107a) (w 0x1a8c39f404182de 0x182c17e82fb08f6 0xa1c4e084a11212 0x1f9439086cf030e))))) (q (q (q (q (w 0x2dbc29f83dd0fe2 0x24a44c484bd12ea 0x14e22f800112a2 0x242202ac6f31a75) (w 0x19f45918b9b177a 0x25d43f889e504de 0x15445088b70a7e 0x289c57380530de6)) (q (w 0x44a880db130e 0xd04012405388be 0x75438688b10ed6 0x11ec1b2896b0036) (w 0x182c2f082fd05f6 0x208c4e084a114de 0x1b3c4e58287153a 0x1fa43f587650e42))) (q (q (w 0x14fc1ee87f10fca 0x25ec494898916de 0x254406d8987144e 0x16e2e1845f0002) (w 0x270431f85e110e9 0x19f439086cf1736 0x25d43f887e513ca 0x16c37988b70a7e)) (q (w 0x261c5138ae700a6 0x117c000895101b6 0x9ac05e800e80a7 0x11bc5a8817d033a) (w 0x16e0b881e70aaa 0x16c4b581df1449 0x2b9c4a8897b03a6 0x7940a6405d8002)))) (q (q (q (w 0x79c02d846f0dea 0x67c20c405b82e2 0x37c02d806d92d6 0x944450805d0602) (w 0x182c484863906d2 0x2f6c2508a6f0c02 0x272c14381871382 0x1f9439089a70d9e)) (q (w 0x14fc1ea87f10fce 0x262425e897516de 0x267c22f8ae71252 0x157203fc00112a2) (w 0xc7c0cf826d02a6 0xd9422d89a3034e 0x2e6c48489c10c7e 0x2c8c11b86cf1046))) (q (q (w 0x1fac4f2826f0cfa 0x25d41ee87f10fca 0x228445b8b6f0a7e 0x21cc3798055110e) (w 0x289c573897b00fe 0x44a880db130e 0x304c30e407f88be 0x2c6c1cd886b0062)) (q (w 0xc60988c8d17fa 0x247400888790539 0xc44508c5f08ba 0x29bc300822706ca) (w 0x26241438b4d17b6 0x261c513897b1252 0x272c367868501b6 0x1bcc3a489108063))))))))) (q (q (q (q (q (q (q (q (w 0x1fac54e88230062 0x25d41ea87e50fd2 0x1f4445b8b6f0a7e 0x2b9c4cf805300fe) (w 0x117c0008951130e 0x5c42038d6680a7 0x17420c407f85a6 0x34ac300860b0c72)) (q (w 0xa1c3ff8bdb0942 0x1ddc3be86cf1396 0x1fc4b5819f05fa 0x262425e89751252) (w 0x25441eb83d505a6 0x2c5c443407f8002 0x136c0c0847f0936 0x5343da825500de))) (q (q (w 0x101c37a82530fca 0x2b9c0b881e70aaa 0x25d406d8987144e 0x37c0008951097a) (w 0x7746b189f0811b 0x18e43ac896903be 0x1cd4695860b04ca 0xa1c39f8bdb0942)) (q (w 0x83a049c6cf1396 0x11ec1b7836912d2 0x60451280f1137e 0xbec3da801b03b6) (w 0x24c3bb87e50ff2 0x1fc046896b033e 0x25ec49483d707ba 0x262425e898701b6)))) (q (q (q (w 0x6e169800112a2 0xfec17d80390421 0xbf4046896b033e 0x1eb41b78369063a) (w 0x1f4c4df8b230e42 0xb4c00d84a50fae 0x262425e845f12f6 0x1f0a00dc00112a2)) (q (w 0x6c01cc9090362 0x25444c484bd12ea 0x21e40a6401b8002 0x40c288806f132a) (w 0x714484888710d6 0x6c450840d0386 0x25444c38ae71312 0x39b4443401b8002))) (q (q (w 0x3a03fc87300aa 0x16c23780f7033a 0x109a02dc1e702e2 0x1ddc40e877b0bce) (w 0x278402d8601050e 0x2b9c0b8855504a6 0x261c22f80db144e 0x44a884bd12ea)) (q (w 0x76c0ef823c811b 0xc046b184188127 0x34ac30586390126 0x272c1438bdb0942) (w 0x572049c2d30d9e 0x11ec38b8179099a 0x97c533873d0e22 0xdbc63d8ba08137))))) (q (q (q (q (w 0x213c695809b0c16 0x77c51287cf15b6 0x1fe418087b503b6 0x67c04987770fca) (w 0x25ec494808d12d6 0x2b9c03f898908be 0xf54169819b130e 0x44a883dd07ae)) (q (w 0x71c0af88868127 0x1bc3a9886b036e 0x5344f0825500d2 0x155402d86f504a6) (w 0x4573817103ce 0x207c61286308137 0x18e41b28419134e 0x29bc695860b04ca))) (q (q (w 0x272c1438bdb0942 0x27e22f89290d9e 0x6646ae8c6f039d 0x136c0c088871596) (w 0x67c04f87e50f6a 0x37c17b809b12d6 0x6c1ea83d70126 0x1fc4c484bd12ea)) (q (w 0x44a8898715ce 0x2a4c22583448037 0x23406f809a8127 0x1bd412989e10126) (w 0x14d40b881e70aaa 0x1fc4c484bd12ea 0x44a8898715ce 0x182c05680ae811b)))) (q (q (q (w 0x76c2b086270c62 0x73c65e88868137 0x26c18080df0302 0x67c1fd8b330772) (w 0x34ac26d808d12d6 0x208c3f2884f0f6a 0x1b3c56d87210f5a 0x6c25287d70fa6)) (q (w 0x254422f897b05a6 0x2b9c029807f1312 0x25d401c89870002 0x14c03f8989097a) (w 0x44a8898715ce 0x292420580448037 0x5341a580d519ce 0x1bc4ca816f053e))) (q (q (w 0x21ac0818511032a 0x22840e181c5110e 0x261c57385350036 0xb4200dc0530002) (w 0x272c39f87351a56 0x7540eb8d670d9e 0x105c5cf403985a6 0x1841258bd3057a)) (q (w 0x34ac3da845d123a 0x208c503831b17b6 0x1b3c4e587610f5a 0x1ddc3be877f1362) (w 0x170c1eb80390606 0xe4181404585a6 0x11425287d70e42 0x1bd411284f68073)))))) (q (q (q (q (q (w 0x221c4ca82691c86 0x1ed443584db0302 0x1e9c3f2881d1162 0x11606f85c30eb6) (w 0x117448e80611cc5 0x27c43be87ad1046 0x2f6c39a8d2b039a 0x26c436789cb0636)) (q (w 0xf541eb83dd008a 0x170c06d8a2715ce 0xe4169890f12ea 0x33c2038776811b) (w 0x23204dc96b03f6 0x44a88987066a 0x221a046c92912f6 0x21ac0c086f50642))) (q (q (w 0xd9445887b50126 0x1eb441187e5008a 0x1f4c36789bf0eca 0x2b9c04684a50fae) (w 0x25d42e180db144e 0xe436882d3121e 0x25444c38535066a 0x26c494897b0002)) (q (w 0xcd4169890f12ea 0x262201cc00112a2 0x14c01c80459386 0x71c44340398036) (w 0xe6c1408c391aba 0x2ff419682630cae 0x262425e89750d0a 0x2424680813106fe)))) (q (q (q (w 0x261c57389510072 0x103201cc0530002 0x21e45fe408d866a 0x1f44ba808d1212) (w 0x26544c48199097a 0x21ac08188730a22 0x22840e181c5110e 0x2544029801b0072)) (q (w 0x6e000898715ce 0xb4c19a82090a3d 0x25ac01f8c688073 0xfe4bd801103ce) (w 0x13cc54089b50f69 0x8040b8804080a7 0x354c18f896b10d6 0xc9c16b8b230bd2))) (q (q (w 0x26641b884ef10a2 0x53437a88a115aa 0xfc1f9897b1252 0x221c08184bd12ea) (w 0x1a7c42d894100a6 0x44a882d308be 0x26644f98d52807f 0xfe01f806f10d6)) (q (w 0x228401f800d1211 0x1ad4368870300ce 0x5f4159403f8a6a 0x9141cd404182d6) (w 0xe1c0d581610082 0xe5432980a28083 0x1046eb409b8cfa 0x181404340418dea))))) (q (q (q (q (w 0x5e318862f002e 0xe6c043cba71345 0x5c15a80ad10d6 0x13bc27988870206) (w 0x1f941fd853709b6 0x1f4c36787ad1046 0x1dc45b83db06d6 0x26244bd892912ea)) (q (w 0x254422f83f3007e 0x1afa00bc4870002 0x1f944d986cf19f2 0x95203bc7b50fce) (w 0x10404fc14d01f6 0x35c00740418206 0x15542cb8d93033a 0x2f944b5866f02e2))) (q (q (w 0xf54250863508e2 0x1f945b789b30d9e 0x117c6a981c50fce 0x21ac1cf80a18cfa) (w 0x221c081814d053e 0x44a8807709e6 0x1f4050886a8147 0x268c0958199074a)) (q (w 0x136c0a68a690146 0x1dc27988870206 0x2284000895104de 0x3f40f285748143) (w 0x25ac33781710aaa 0x128431a8be50226 0x1f9c3f289b30d9e 0x1a4037886b1aa6)))) (q (q (q (w 0x40c02088a10142 0x1dc26d84f3110e 0x26240008951002e 0x13ac03b4017807e) (w 0x254400d80171282 0x276445140178002 0x8ec52e403f9722 0x18241eb8adf12ce)) (q (w 0xfcc277803f173e 0x117c34f841100ee 0x8d418440698b86 0x1c8418e89f10466) (w 0x1afc421883f1646 0x19f416986ef0d3a 0x354c0018b4e8143 0x117c03182bf038a))) (q (q (w 0x13540ca40038b86 0x1a2051c3050a62 0x25ec49489090fa2 0x1a600089511312) (w 0x182c3f289cb05c1 0xad44358ba31aa6 0x382c1d28b7b1142 0xfcc01f84ef00d2)) (q (w 0x2624381869f00ee 0x254435a897b1252 0x170c22f85350002 0xf6c01c890880d3) (w 0x44a889750532 0x2ffc13540a58b86 0x126c0e7865d072a 0x185405040a7870e))))))) (q (q (q (q (q (q (w 0x5fc05384db0a06 0x19bc0a686f5079a 0x25ac2aa85c30206 0xe1c0528335115a) (w 0x4034845f0996 0x40c26540a18a6a 0x242409880a7829a 0x28629a80010142)) (q (w 0xe6c135827f0331 0x5240df838d0136 0x7b2055c103070e 0x52445581bf0136) (w 0x2ca41ea859b176a 0x1a7435f883d153a 0x185411c86ef0cae 0xe1c05584db0a06))) (q (q (w 0x1bd204dc0590cfa 0x53448c81af0106 0x292050c0690142 0x1a41c380010136) (w 0xf6c5bb836a8137 0x49431340ad92a2 0x80c60e87bb1046 0x128410787cf0fa6)) (q (w 0x19bc1e4849b08e2 0xcd4456896b0aa6 0x44a8892905a6 0x23045fe40af9032) (w 0x25d405789090262 0x26c48c852d015a 0x28402c84290ed2 0x13cc4a088870206)))) (q (q (q (w 0x1dc26d84ef09d6 0x25444bd892907e6 0x1b442e1845f0002 0x26e00d801700d2) (w 0x21ac484899510f1 0x22dc1ed81c50072 0xe600089510b86 0x185437786b10049)) (q (w 0x22b44b585550006 0x9619a88a10cfa 0x1abc26c80d90cbd 0x941548847000e) (w 0xc435866f0622 0x19f4456896b0aaa 0x53401c897500d2 0x221c27589410206))) (q (q (w 0x228403b84db09e6 0x21c0008951066a 0x25ac2aa800310d6 0x25d433e8335115a) (w 0x2504081814d0072 0x136c279888709d6 0x2284000895100ee 0xc1c5a7400780d2)) (q (w 0x18c15f81c5194a 0xe0443c899510d6 0x170c22f80071212 0x53401c89750cfa) (w 0x221c27589410206 0x254403b84db09e6 0x1e03488a10002 0x65410a84971705))))) (q (q (q (q (w 0xb2c61a81f10bfe 0x19bc001886b0146 0x29a4456896b0aaa 0x228435a8311066a) (w 0x45ec867d0206 0x33041e340258a6a 0x1fac59f88230f3e 0x7146a98429194a)) (q (w 0x4344358063057e 0x9448488790022 0x53401c8975000e 0x1a42e1897b1252) (w 0x13bc26d845f07e6 0x221c27589410206 0x2544450807709e6 0x75c10340078002))) (q (q (w 0xdc5e9870d0f62 0x31423f849b0772 0x21ac032806b001e 0x25ac2aa866f0006) (w 0x170c4948335115a 0xe02c800112a2 0x84027814917f9 0x285c1c085a7001e)) (q (w 0x25d433e80031212 0x16421480ad167e 0x25044438103000e 0x136c27784eb09e6) (w 0x26c45083f300ee 0x24a422f85c300d2 0x254400b801b12f6 0x33dc0cc40038002)))) (q (q (q (w 0x2424004817a800f 0x45402a88a10242 0x5e06d8987144e 0x3634228844d037d) (w 0x2784049805b0736 0x2b9c2aa817104a6 0x18c42f68a668037 0x7c411860b0e22)) (q (w 0xd043f387eb169e 0x21ac1358b03038e 0xad40b7816b0256 0x8622f897b1252) (w 0x1bc0608aff0299 0x272c30582a0804b 0x1f9c3f28931003e 0x944358b03038e))) (q (q (w 0xe6c1b289e104da 0x25ec49488870042 0x48c08d845f15ce 0x228400d819f12d6) (w 0x262425e89750242 0x4544c38951002e 0x53201bc0010a6a 0x40c04f403984aa)) (q (w 0x228401b8511009f 0x2b9c08a89510242 0x30a01bc001130e 0x9544358887050a) (w 0x136c0e281c30d9a 0x14fc450865705ca 0xdfc197812b0f6a 0x82c3428bfd0fca)))))) (q (q (q (q (q (w 0xdc48481870362 0x45422f84bd12ea 0x261c06d8a270a6a 0x44a880171312) (w 0x14d403a40378006 0x95438f40698d6a 0x12d43fb87e680eb 0x221a03bc45f0a6e)) (q (w 0x13ac2798941009e 0x1dc4ba404f89b6 0x44a8804f0127 0x14940b681ba8137) (w 0x25040088573001e 0x165c19c8ce3033a 0xf5c2aa8171167e 0x156c24f896b07aa))) (q (q (w 0x18d42f385e90bde 0x1b3c35f86c10d3a 0x1f9c3f289ff1366 0x26c33e83f30a6e) (w 0x24a422f8069070e 0x45401b804f12f6 0x44a880030246 0xdfc105809a813f)) (q (w 0xc08a809f1212 0x285c03a409b806e 0x12f42798989110e 0x1d6000895100ee) (w 0x26241b2874b12d5 0x25d4137820b0026 0x144a0800100ea 0x26c45081211212)))) (q (q (q (w 0x4540008951006e 0x2de441740378006 0x1c1405487a10bce 0xae008802b079a) (w 0x1d62fb85f90111 0x1ea420d82d90bad 0x26ac5e9882f04da 0x1d46ae81cf0772)) (q (w 0x18c059896b0056 0x48c08d892910d6 0x2142e180db144e 0x6540a78199006e) (w 0x14444a880030206 0x2264c3800115ce 0x26e032806b0769 0x1bcc45985df0dd5))) (q (q (w 0x32c16c8848813f 0x2e7c5158741132e 0x1ef2050c12107fe 0xafc56f80a10bde) (w 0x117c1f985c300c6 0x1c240308ade8147 0x724277874d0142 0x46c090853f0a6e)) (q (w 0x2862e1845f0246 0xb5c4d984ef0d7d 0xfc05180a10fce 0x1a7c042805307e6) (w 0x37cc24f40a188be 0x28e31a85ef0e26 0x1b3c35f86c101ce 0x1f9c3f289b30456))))) (q (q (q (q (w 0x117c1f984f30f6a 0x16c405b8d3c8153 0x2b6230806307b6 0x1df44e587611121) (w 0x75c07383030eee 0x138459f8ce300c2 0xd2057c33509e2 0x454081808901f6)) (q (w 0x484450898715ce 0x136c00089510006 0x1ddc11d89f08113 0x170c21d8adf12ce) (w 0x1a5c70c40b1866a 0x1840eb80e7057a 0x1da43538ce314ce 0x138405880af167e))) (q (q (w 0x24a4044888709e2 0x170c4a8800312f6 0xdc04283350002 0x34ac06989f08113) (w 0x1f9459187211396 0x21404487b50fe2 0x46c01b833512f6 0x11400089510006)) (q (w 0xc4a881211142 0x40c5d340458002 0x14fc43581c3110e 0xdfc50388a11aa6) (w 0xbb4556832d109e 0xcb2044c5f91062 0x2ff4342837f059e 0x221c0fa80c2815f)))) (q (q (q (w 0x30e40e1807b06ee 0x14d46a9853f10d6 0x4573845f12a2 0x1f8203dc8a104c6) (w 0x208c62f8ac1043a 0x1fa43f589cb153a 0x46408f807b0fca 0x2244b580af1142)) (q (w 0x2b9c22f897b1252 0x25d45fe826d0d0a 0x44a88989097a 0x276c153407b822a) (w 0x2a7a044c37f065a 0x1c4403080e70436 0x47c0e18c5f14ce 0x87404488a10232))) (q (q (w 0x1fac3a289cb1046 0x1ed444387f10fca 0x136c5cd85010a22 0x1a145fe826d00f6) (w 0x24a44c484bd12ea 0x117c4a8811512f6 0x2be0008ae70b86 0x243a48bfd017d)) (q (w 0x289c0228909015e 0x44a8898701b6 0x2601b8003022a 0x1c84123805f1afd) (w 0x8241fd87b10eca 0x116091833507b6 0x26c23687b902b5 0x24641e4849b08fe)))))))) (q (q (w 0x1144ba85550156 0x19bc081814d00b2 0x13ac2798941110e 0x117c29a811509b6) (w 0x48445086b50b86 0x254419a88ad12d6 0x24a405440458002 0xcd4091811b12f6)) (q (w 0x1c6a04dc00112a2 0x1ed43f3871900be 0x48c19a84870136 0x132c022800112a2) (w 0x25ec49480a11312 0x254429a80370006 0x1bc0090002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,9150125545845562974230),(2,9150125539248090554399),(3,47455799286693788343844924),(4,9150143572890939260981),(5,249),(6,17181368360),(7,9798992004),(9,9371986446866818981928),(10,66498447134107581939949712),(11,77078171144005500155527191),(13,345768926657649756066301573015163213119528),(15,15385039450175134900229),(16,2765533345637505873742595945040698908501753862),(17,52),(18,41210611656499265372595283298303803432),(20,1416267479236883174754449212813687267348807721),(21,1551068090753023555912805884624075988098029482478049304582),(23,8707894623874210431016),(24,309076908418769998893364529659147486506217819517296662),(25,15237402448841687744543),(26,614066320079831558322224504952),(27,9150125545845562990645),(28,82473305391144),(29,9298199461219823001693),(30,66498594847664613104951432),(31,4612235501565949354025),(32,5172628537014245116214308426940456),(33,38388006850642804067246100),(39,614066319821464535903154970664),(41,572025878662783005),(42,17114833055),(43,67102393467518591307907112),(45,42041865993608952710339954228434239528),(46,32522225202448504886233721367699123384108156493846),(51,17181171752),(52,9372062969571603914792),(54,484603301187972229227918152736396917719076),(55,9731907624),(56,648593671881523241),(57,15099961385),(58,9335119980312466137220),(59,4612149942521495740476),(61,42208120929885559994989370035902160919),(63,77078356169943720550735905),(66,4685909874126207967273),(67,9408830374523790590097),(68,74356981619061570460156054),(69,1148544912935280680),(70,4685864838129934213151),(71,136354542321748),(73,614087777332402961242672259132),(74,1153061709319930061),(76,76775940094476393236381816),(78,8302030216108658794639),(79,631425893744251067477118861432),(81,465527049630284241545985285567809232879620),(82,42374172972745419527816413662184546326),(83,9150593984534750085256),(86,3800466176180469702673),(89,614054530986816237518518034449),(100,572007736050098231),(104,17114603679),(105,51509734987502575441508606129801043986),(109,8322211925),(112,1157548813655130270),(116,38085258954455229361668140),(124,1878069770868924476),(125,990909026681462931),(130,37782843027611083434532905),(135,29318960135076752149217288),(136,572025878931538005),(147,1657381842846195757),(149,11879686184),(150,1148520721599004838),(151,1076447732250574991),(154,140200014569512),(155,38387896264764402701041726),(177,557121078272726585324201902213),(181,11879702568),(183,11879456808),(184,128108608659496),(193,67102393526066486445260932),(195,15238051037011849699368),(196,240188175866838092727716053004),(201,8301958157414907936913),(207,136354743648361),(216,127005875298344),(222,8191210155471250104462),(231,1130524467044843668),(241,125905155432488),(243,1040457422299242536),(244,792724804889280552),(247,1035923583015108649),(251,1026915284113858601),(252,797232803100098601),(261,1040435979809374248),(270,1657394488370651177),(276,1878069770868924469),(280,500916581984123657583864908335797170978857),(283,3547423),(294,8449401514412288835624),(296,14094852773211485429791),(298,9799016488),(300,1067480666646577192),(302,1044931881580167208),(309,12483674284),(314,1873556825593995332),(321,140200551784488),(323,1860056472475066390),(329,262474118076921284249331556358),(335,12751872040),(340,990909029768470673),(347,74959784096699728287170576),(349,4649875535349972517949877382022667729516273670),(354,12752117905),(360,2150098843603716459575852614696964),(365,139104865755256),(373,172881056634397474517314270254703688646688),(374,139104060407987),(377,8818115681566956437552),(390,2535563671855448907461402672087084),(404,104465886920854),(405,391859900583944221),(408,26297162094878091974615047),(411,2535563662182935433296210846433284),(420,113260906021007),(437,12618689956780719267862),(454,9408839379524156366998),(459,1144019320927789214),(469,15054263609028738867262),(473,188022327271431),(485,9408726791184349970564),(501,1112493574115811485),(505,563003285842821180),(520,38388006850630159885066262),(527,9150292208173934755960),(541,227057674674255),(542,572010484829167671),(564,2150128559605231334346751075393563),(593,1540278906819895303),(606,8523669591),(619,9150575938799018229880),(637,2515281262251981731506388558430236),(641,121510330744989),(654,9150598493085333971064),(685,77078245480468785201930390),(707,115465993148859566548385839),(723,104465886683271),(761,1788117074393161732),(782,9003042556542897758381),(799,9445881522749001294014),(845,12101532540046865457160),(871,3383639),(890,1116980128896811128),(904,1823994134176776196),(910,3800421123141765767190),(912,3547445),(922,188022327271443),(927,15237402448841687744534),(932,140204712779959),(946,3547433),(948,14942340130748496445506),(949,1783483730447679532),(952,1842030525603495980),(971,37480611392548597035008028),(973,9076843046387410583591),(986,23623114844),(994,3449173),(996,37480611392548597034950684),(1000,1116992766971650089),(1021,3837359664329499344904),(1026,1117019159948886103),(1028,623996741022769880327166271538),(1041,3481969),(1047,59378191638545),(1059,1117012568181407864),(1066,1148549312122667180),(1069,4612235510913945960508),(1081,140204712829085),(1084,1116993323036344440),(1088,130869171668525777130995720),(1090,14905446626656480772125),(1095,4686022487209253781536),(1109,140200014921878),(1115,463924093771841558),(1120,614084758006465189480156528760),(1145,7010478906671977603212),(1148,14130485214428430483478),(1155,14610393324560650289196),(1160,77380661434360918514974840),(1164,9408956492908697215096),(1169,37782953658532082238308398),(1171,127005875388591),(1174,986405427054092436),(1215,8191151593282797183118),(1226,120956816334981),(1227,210015244755006),(1228,1720444885032951839),(1229,188022327517206),(1231,436896997912608790),(1235,3416421),(1241,3416445),(1246,13023973307280238501910),(1247,12655038425806047469590),(1252,4685936913315822444552),(1253,3383679),(1256,74961518099658103785185400),(1261,981885336094474395),(1264,12819202207),(1265,9150242665829321703544),(1266,140204713083100),(1267,17114259632),(1269,141295700902008),(1270,1148505326489878670),(1284,1107986125325435030),(1287,9445881522747994783951),(1291,17114259603),(1299,139104663568468),(1301,262470492037476332793191841836),(1317,995412629462950021),(1331,1819512527466643500),(1336,1860056470931357718),(1347,105015240130715),(1358,3449161),(1359,3837359667078345818120),(1361,3837359660480604667912),(1363,38387896057572428341461030),(1365,120956950651027),(1383,127005875388551),(1386,38388006895682650443800607),(1391,572014333119815688),(1395,1139547059529613432),(1405,140204578291884),(1410,1531279404817883218),(1420,121),(1425,3547447),(1428,1477234008789426184),(1430,75566940564456010818404530),(1442,4058770142156972228640),(1443,32644834489262066062721056),(1447,4058752123909030936608),(1453,999899734335545494),(1463,3579060207452397240342),(1469,17181368465),(1479,1711436586065633372),(1485,9335169515514951745656),(1487,2576128490155799620174094440783916),(1500,4685936913318104317974),(1511,3023177),(1517,188022595969046),(1534,127005875339414),(1535,9224227823600260079773),(1540,2097215),(1556,1153051812037230782),(1564,1116994974048518160),(1568,228706942402622),(1585,12819292332),(1588,1711437685778587708),(1598,140204713083116),(1610,1116979029250982008),(1616,74962477438447873416003704),(1630,9335178526562496782484),(1634,86321998757981),(1649,14647106643980540108804),(1651,981886983952621719),(1662,67707926365043374379090056),(1671,12752208017),(1685,210015244214327),(1690,3394592769462939918358),(1698,140200014823574),(1705,193520556302353),(1710,1139548160517644445),(1749,26297272802364682087604255),(1751,1067474069576982676),(1797,17181368479),(1799,210015244230715),(1820,59243416400319521383055493),(1834,67102135280663800726134934),(1836,2535563671855448907461402336337926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe941b2827f000d 0x25045fe8103073e 0x14c42d8975110e 0x2624381869f097a) (w 0x117c00089510a6a 0x9c1e540078d6a 0x40c0a6849b0b4e 0x13ac2798941110e)) (q (w 0x1974324838109b6 0x292c4ed40459156 0x126c4f681bf09a2 0x53403580270692) (w 0x24c113800f020e 0x1a046a28a170ab6 0x197432486570702 0x28a013c0451156))) (q (q (w 0x3c35f86c10022 0x1f9411389b30d9e 0x1dc3da89750fce 0x24a408c811f07e6) (w 0x132a007c45f12f6 0x11400788a1004e 0x24240038a171a8a 0x44a88009006e)) (q (w 0xe00181150a6a 0x1e1ed85b11545 0x208c1b481270f2d 0x1e5a004c7d3137e) (w 0xb4406982ff01ce 0x208c1b48735024e 0x2c8c39086cf0e7e 0x1fc43f287eb137a)))) (q (q (q (w 0x1ae4014400f85a6 0x1da421d87e48023 0x221427884e10a7e 0x21aa013c45f030a) (w 0x250449489950056 0xa64b584db144e 0x357408783b9039d 0x21ac03a8063057e)) (q (w 0xa4059886a8057 0x25040818199132a 0xc5c1d5402989b6 0x2a7c1238b29077e) (w 0x299c069871100c2 0x208c69581270ee2 0x2c8c3b289cb153a 0x1fc43f287e90fd6))) (q (q (w 0x2142e1845f0f6a 0x60a01bc1230236 0x230442380830dea 0xd945cf84330a5e) (w 0x6644c4897b1252 0x115c00e83f680a7 0x1840eb82ff07ae 0xcdc3908a9d1456)) (q (w 0x46c428884b0406 0x14c2088997154e 0x24a426d84df09de 0xd5c34f82d312f6) (w 0x221c081892d06ba 0x228421e894106be 0x25444c48535011a 0x27840c1401d8002))))) (q (q (q (q (w 0x13841b782ea80a7 0xd6c013818509e2 0x32f202fc45f06aa 0x6640f3802d039e) (w 0x3ec37a803880ef 0xab467e40398206 0x5341a5826b19ce 0x1bc0b7829f00fa)) (q (w 0x21ac3f28d5280df 0xdc4037812114e2 0x65403b80391142 0x17c44381030332) (w 0xc4bd892909b6 0x25d421e89410a6a 0x26240008951097a 0x17402d806c8127))) (q (q (w 0xdbc300863907aa 0xa1c5ed84a1094a 0x10f44a0892914e2 0x34ac21d84bd12ea) (w 0x25444e582511142 0x241a02dc6cf0002 0xd9400f86d919c6 0x84012839b10d6)) (q (w 0x25044bd8929110e 0x34ac1d98735087a 0x6c0cf812712d6 0x1f9c4d3805b022a) (w 0x1b3c4e582511142 0x14d425e89750fca 0x1fac411800308be 0x25444c480930f6a)))) (q (q (q (w 0x1dc01c401b8002 0x228400d85110206 0x1f9436789cb04a2 0x10f44a080930f6a) (w 0x44a884bd12ea 0x331456a401b9312 0x22841cb8a870206 0x1a41cf83a5110e)) (q (w 0x6c4c3870306be 0xc4429a800308be 0x44a8843d1282 0x195c650401b9312) (w 0x2b9c0818cbd00ee 0x3200fc6850362 0x614443801f0e06 0x1f943da853f09b6))) (q (q (w 0x12f44ba8013030e 0x25444c4853508be 0x4001801b1212 0x106c417886a801b) (w 0x126c27d80350772 0xa423883d70dea 0xecc5ed84a1094a 0x117c19a80090e6a)) (q (w 0x261c51380850b86 0x17c44380fb0206 0x234450892912f6 0x250400184db001a) (w 0x26240008951087a 0xd0c179859a8013 0xac6ae87c90c96 0x2cc4b5855500ea)))))) (q (q (q (q (q (w 0x1c40248047057e 0xd40a6802910d6 0x2408a811b0246 0x221c08180fb0332) (w 0x25ec49484db00be 0x10f44a083350006 0x2142e1808d1142 0x254425e8975001a)) (q (w 0x264c389890002 0x243da8037001d 0x2544001897b1252 0x170c22f83350002) (w 0x260068989010a 0xdc1cf83651379 0x1ad400e87030f6a 0xc4bd89290012))) (q (q (w 0x262429a800d066a 0x1f92004c00112a2 0x9c29f860b050e 0x2b3a007c45f030a) (w 0x20403e807105da 0x6645fe814d1b5e 0x197449381f88027 0xb4631849b0736)) (q (w 0x4c43c89950102 0x3c44381030332 0x25ec49484db00f6 0x24484800d0006) (w 0x2b9c4c484bd12ea 0x254406d8987144e 0xf54018400f8002 0x622009c6cf094a)))) (q (q (q (w 0x2a7c1df801908d2 0x70c2f9806101ce 0x2e6c28080891142 0x5dc009811500f6) (w 0x874093876b0f2e 0x10ec54e88231c1e 0x1fa43f586cf1396 0x2b9c00787b50fca)) (q (w 0xc4bd8929130e 0x1a1400685c308be 0x44a884bd12ea 0x3e00489091312) (w 0xd9456f8011111d 0x22841cf8063038a 0x1c0c5bd8e0b10d6 0x1ad434f835706ba))) (q (q (w 0x25ec49485c3001e 0x25444c485350006 0x24484800d0002 0x27c08a80a48013) (w 0xe1c48c8c29141e 0x3a2006c00115ce 0x1c745a38b450572 0x3445081210386)) (q (w 0xa4c0d4400d8b86 0x8dc31f8365063e 0x25d43f8867d1646 0x2dbc45b853d07ba) (w 0x15400b807f1142 0x261c3a4890912f6 0x1f44006400f88be 0x136c04a845f001e))))) (q (q (q (q (w 0x289c63e85e713ca 0xd54219895101b6 0xb4c439888706b6 0x27ac48887491212) (w 0x457380030da2 0x13a006c009130e 0xd7c44384db13a2 0x4bc0de400f8006)) (q (w 0x102008c38d0dde 0xdac4a089750a06 0x4e00089511336 0x1b3c0098115014d) (w 0x4429687b50fca 0xfac1738255001e 0x2bec135816117fe 0xe6c14f816b0256))) (q (q (w 0x221c0048535070e 0x4001800d06be 0x8dc04881a4801f 0x354c4cf87f11456) (w 0x53c037886b038a 0x250408181950332 0x136c27584df09de 0x228429a897b1252)) (q (w 0x15543cd831e8023 0x248c4b5836d02e2 0xf5c33e86bb171e 0x12944ba863507aa) (w 0x1b3c1b58bdb0942 0x1f9c3f28b231366 0x48400887b50fe2 0x24494890905a6)))) (q (q (q (w 0xd7c443835d06ae 0x3c4508003001a 0x22da008c00112a2 0x25d44358115038a) (w 0x22c12a829f083e 0x4450b8381026a 0x221c004800f1142 0x2544001800d06be)) (q (w 0x80c069400f8002 0x18c15f824b0492 0x140c15440118b86 0x1bbc1458afa8027) (w 0x19f421986151456 0x5a442a86ee802f 0x24a400b88470d5e 0x8c200bc67d12f6))) (q (q (w 0x129410183d71246 0x1b3c019882317b6 0x663da87e50fd6 0xa2c1dc861d03f1) (w 0xec515882f0cde 0x25ec49484ef0d72 0x6e2aa886b0d6a 0x12c05a8c9511e5)) (q (w 0xe6c687897f071a 0x137c00d401d870e 0x4639a80108037 0x1f9459187650d9e) (w 0x1a6a00fc3350fe2 0x1ae400d8631179e 0x25ac4ba801f0f6a 0x21ac03180b3015a))))))) (q (q (q (q (q (q (w 0x341ae835712f6 0x117c00089510006 0x6e15a800f0b86 0x246429680130995) (w 0xe1c1cd801b003a 0x221c00485350002 0x4e001800d06be 0xca00dc01f1aa5)) (q (w 0x10cc40e8a2b0406 0xad426a85310c62 0x21c03e839b002e 0x40c15481950332) (w 0x137c27786b90076 0x14d44bd892909b6 0x6445089510d6a 0x1c744ba801b10d6))) (q (q (w 0xcd400988a10242 0x24368897b1252 0xd7c443835d06ae 0x44a88003001a) (w 0x4e00785c308be 0x156c08185030935 0x192432e84cb0772 0x1144558a9f0cae)) (q (w 0x1a0422f85350262 0xa6c44040178702 0x1c5a787f101d2 0x22840e28d530ff6) (w 0x25443688063002e 0x38e2003c5c308be 0x125424c8b2d03ee 0x265403580051282)))) (q (q (q (w 0x21e44508c9503de 0xb8c5048bff00a2 0xb1416586b1025a 0xad4003886b1872) (w 0x2424340838113ce 0x24000800f0026 0xd7c443835d06ae 0x23e2001c003001a)) (q (w 0x4844cc8371066a 0x1ac4f1400785a6 0x36262895e8013 0x10c4a8400f8006) (w 0xb6c4c380eb0002 0x34d2009c00312be 0x2544484812109f2 0x262406888a10002))) (q (q (w 0x221c00789410026 0xc4af82db130e 0xe640c6802e8027 0x5e0df81b913c2) (w 0x15c4f083990499 0x4dc4ba4019809a 0x964231859d02e2 0xd944f085e7056e)) (q (w 0x51c00c81bf002e 0x25d200bc0ff192a 0x7a40b882011772 0x4ac00a401984ba) (w 0x5bc0b581990106 0x45437a81e30032 0x2c1200ac017029a 0x1f1425184911cb2))))) (q (q (q (q (w 0x3e413a883d0f9e 0x67c1e085e918d2 0x11cc4bd892912d6 0x5200bc00112a2) (w 0x151c2a58aab04aa 0x1a7c033800112a2 0xb6c4c380d11312 0xc3200ac00312be)) (q (w 0x9d440f88490b0e 0x444114835706ba 0x67c00b83c10bd2 0x25ec494801512d6) (w 0x344a084731212 0x262434f800112a2 0x257c16d898701a2 0xe7a009c0130006))) (q (q (w 0x26407083a50506 0x257c000800d0026 0x23c4af400d8006 0x20144c440138006) (w 0xdfc09880d10416 0xc4af80051142 0x2544009800d0622 0xaec620400d8002)) (q (w 0x2b7c01f8b9f002b 0x1a7c2e1806308c6 0x138c25e810508e6 0xf443540178192) (w 0x15142a18415002e 0x22844bd89290a3a 0xcc416d8987000e 0x1cc48482d308e6)))) (q (q (q (w 0x44a8800312be 0x272400a4017801a 0x170c03182bf15be 0x11cc19881050d3e) (w 0xda4008401585a6 0x543c2875d0f9e 0x1a7c15f89c90576 0xb4c2398331020a)) (q (w 0x2aaa008c5c315be 0x64c28e81b9013a 0x44435800902be 0x257c039897b00b2) (w 0x3400388a10006 0x2600089511212 0xada008c0630021 0x5c07f8053012e))) (q (q (w 0xb4c404814d083e 0x3c4a0801110d6 0xb6c4c380071142 0xc4af80731212) (w 0x25ec0008951001a 0x19464a8008802b 0x2024008886b002a 0xb6c4c3800f1282)) (q (w 0x34039895112f6 0xb4c000800312be 0x36aa004c9891212 0x228437c80731812) (w 0x34004801581a2 0x254400789411212 0x26001895f0002 0x1ac03c81630321)))))) (q (q (q (w 0x44404886b01fe 0x228437a800f1282 0x1cc4a8897b000e 0x24241698001001a) (w 0xc4af82db130e 0x254400a800c800f 0x242400789410002 0x257c00480071312)) (q (w 0x9fc26b40078006 0x6fc72a839b009a 0x382c194854716b6 0x221c003813106fe) (w 0x4c00680730656 0xc4af800112a2 0x1c18880048003 0x42a58e0a800b))) (w 0x14450800312be 0x2c6400580070026 0x46 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h36 h44 h47 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u101 Z1889 101),Z2806⟩,⟨⟨Z290,Z3953,Z290,Z290⟩,(R u85 Z1106 85),(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z497 76),Z4057,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1313 u58 58),Z2361,(R u96 Z3309 96)⟩,⟨⟨Z684,Z4159,Z684,Z684⟩,(R u96 Z1586 96),(R Z2615 u59 59),Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u101 Z1934 101),(R u56 Z2862 56)⟩,⟨⟨Z344,Z3978,Z344,Z344⟩,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,Z1378,Z2420,Z3339⟩,⟨Z736,(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2649,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1007,(R u101 Z1986 101),(R u121 Z2930 121)⟩,⟨⟨(R Z404 u80 80),Z4017,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1203 u32 32),(R u108 (R u76 Z2259 76) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1447,(R (R Z2461 u44 44) u64 64),Z3449⟩,⟨Z779,(R u36 Z1726 36),(R u56 Z2665 56),Z3707⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3908,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1060 85),(R u36 Z2029 36),(R u121 Z2973 121)⟩,⟨⟨Z465,Z4037,Z465,Z465⟩,(R u121 Z1271 121),Z2333,Z3245⟩,⟨⟨Z647,Z4139,Z647,Z647⟩,(R Z1521 u32 32),Z2560,Z3512⟩,⟨Z906,Z1782,(R u101 (R u85 Z2742 85) 101),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1894 101),(R u56 Z2814 56)⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1128 u94 94),Z2124,Z3052⟩,⟨⟨(R u76 Z501 76),Z4062,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1336 u92 92) u94 94),Z2370,Z3319⟩,⟨⟨Z693,Z4166,Z693,Z693⟩,Z1591,Z2627,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R u101 Z1938 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u108 Z2198 108),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z539 76),Z4097,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1388 u92 92),Z2426,Z3393⟩,⟨(R Z749 u47 47),(R u37 (R u1 Z1666 1) 37),(R u56 (R u36 Z2653 36) 56),Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1014,(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z411 1),Z4023,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1220,(R u108 (R u76 Z2268 76) 108),(R Z3207 u94 94)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4125,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u85 Z1484 85),(R u108 Z2472 108),Z3465⟩,⟨(R (R Z798 u12 12) u32 32),Z1755,Z2677,Z3713⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3913,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1068 85),Z2052,(R u121 Z2977 121)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R Z1282 u81 81),Z2340,Z3260⟩,⟨⟨Z654,Z4143,Z654,Z654⟩,Z1566,(R Z2567 u58 58),Z3519⟩,⟨Z923,Z1809,(R u56 Z2764 56),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,Z959,(R u101 Z1901 101),Z2824⟩,⟨⟨Z308,Z3964,Z308,Z308⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,Z1341,Z2374,Z3325⟩,⟨(R (R Z718 u80 80) u94 94),Z1597,Z2641,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,Z1957,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z378,Z3997,Z378,Z378⟩,(R u85 Z1171 85),(R u108 Z2203 108),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z544 76),Z4101,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1392 u92 92),Z2430,Z3403⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),(R u36 Z2657 36),Z3660⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R u101 Z2304 101),Z3211⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,(R u85 Z1493 85),(R u57 Z2490 57),Z3475⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),(R (R Z2696 u100 100) u120 120),Z3719⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3940,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1078 21),Z2064,(R u121 Z2981 121)⟩,⟨⟨(R Z481 u12 12),Z4047,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1294,Z2344,Z3291⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1572,Z2586,Z3525⟩,⟨Z927,(R Z1814 u100 100),(R u56 Z2768 56),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z969,(R u37 Z1911 37),Z2851⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,(R u21 Z1144 21),(R u108 Z2154 108),(R u108 Z3095 108)⟩,⟨⟨Z525,Z4086,Z525,Z525⟩,(R Z1363 u59 59),Z2378,Z3331⟩,⟨(R (R Z723 u80 80) u94 94),(R u96 Z1641 96),Z2645,Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1000,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨(R Z400 u80 80),Z4006,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u56 Z1189 56),(R u108 Z2252 108),Z3178⟩,⟨⟨(R u76 Z548 76),Z4116,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1403,(R (R Z2457 u44 44) u47 47),Z3424⟩,⟨(R Z772 u80 80),Z1712,(R u36 Z2661 36),Z3668⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,(R Z1039 u92 92),(R u56 (R u36 Z2017 36) 56),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),Z2325,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z639 u5 5),Z4134,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1510,Z2541,Z3505⟩,⟨Z898,(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z3733⟩⟩,⟨⟨⟨Z284,Z3948,Z284,Z284⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,Z1305,Z2348,(R u96 Z3300 96)⟩,⟨⟨Z675,Z4153,Z675,Z675⟩,(R u96 Z1582 96),Z2591,Z3564⟩,⟨(R Z931 u81 81),(R (R u36 Z1842 36) u44 44),Z2797,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R u101 Z1890 101),(R u56 Z2811 56)⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z498 76),Z4058,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1314 u58 58),Z2362,(R Z3311 u120 120)⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,(R u96 Z1587 96),(R Z2616 u59 59),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u101 Z1935 101),(R u56 Z2863 56)⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,Z1381,Z2421,Z3341⟩,⟨Z741,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u36 Z2650 36),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1011,(R u101 Z1987 101),(R u121 Z2931 121)⟩,⟨⟨(R Z405 u80 80),Z4018,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1213 96),(R u108 Z2261 108),Z3186⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,(R u21 Z1449 21),(R u108 Z2462 108),Z3452⟩,⟨Z781,(R u36 Z1727 36),(R u56 (R u36 Z2666 36) 56),Z3708⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3909,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1062 85),(R u56 (R u36 Z2030 36) 56),(R u121 Z2974 121)⟩,⟨⟨Z466,Z4039,Z466,Z466⟩,(R u121 Z1274 121),Z2335,Z3246⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,(R Z1524 u32 32),(R Z2562 u58 58),Z3514⟩,⟨Z920,Z1785,(R u101 (R u85 Z2745 85) 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u101 Z1895 101),(R u56 Z2815 56)⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z2135,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z502,Z4063,Z502,Z502⟩,(R (R Z1337 u92 92) u94 94),Z2371,Z3321⟩,⟨⟨Z697,Z4167,Z697,Z697⟩,Z1592,Z2630,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z984 u81 81),(R u101 Z1939 101),(R u56 Z2882 56)⟩,⟨⟨Z353,Z3985,Z353,Z353⟩,(R u85 Z1168 85),(R u108 Z2200 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z541 76),Z4098,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1389 u92 92),Z2427,Z3397⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u56 Z2654 56),Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1015,(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1222 96),(R u108 (R Z2270 u100 100) 108),(R Z3208 u94 94)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4126,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u85 Z1487 85),(R u108 Z2473 108),Z3467⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2682,Z3715⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3915,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2978 121)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1288,Z2341,Z3261⟩,⟨⟨Z656,Z4145,Z656,Z656⟩,Z1569,Z2574,Z3521⟩,⟨Z924,Z1810,(R u56 Z2765 56),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨Z309,Z3968,Z309,Z309⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),(R u108 Z3084 108)⟩,⟨⟨Z510,Z4083,Z510,Z510⟩,Z1347,Z2375,Z3327⟩,⟨(R Z719 u80 80),Z1598,Z2642,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,Z1958,(R u57 Z2923 57)⟩,⟨⟨Z379,Z3999,Z379,Z379⟩,Z1180,(R u108 Z2205 108),Z3155⟩,⟨⟨(R u76 Z545 76),Z4102,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1393,Z2432,Z3410⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),(R u56 Z2658 56),Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1034,Z2009,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,(R Z1496 u94 94),Z2511,Z3488⟩,⟨Z883,(R Z1762 u100 100),(R (R Z2698 u100 100) u120 120),Z3721⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z486 76),Z4048,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1296,Z2345,(R u96 Z3294 96)⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1573,Z2588,Z3540⟩,⟨Z928,(R u36 Z1821 36),(R u56 Z2769 56),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u37 Z1913 37),(R Z2854 u120 120)⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,(R u21 Z1145 21),Z2168,(R Z3100 u92 92)⟩,⟨⟨Z528,Z4087,Z528,Z528⟩,(R Z1364 u59 59),Z2381,Z3333⟩,⟨Z724,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2646,Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨(R Z401 u80 80),Z4011,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1194,(R u108 (R u76 Z2253 76) 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,Z1409,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3427⟩,⟨(R Z773 u80 80),(R u36 Z1723 36),Z2662,Z3670⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3901,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z1040 u92 92),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),Z2329,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z640 u5 5),Z4135,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1517,Z2547,Z3508⟩,⟨Z901,(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3735⟩⟩,⟨⟨⟨Z285,Z3950,Z285,Z285⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,(R Z1310 u58 58),Z2354,Z3302⟩,⟨⟨Z677,Z4156,Z677,Z677⟩,(R u96 Z1583 96),Z2592,Z3566⟩,⟨(R Z932 u81 81),(R (R u36 Z1843 36) u44 44),Z2799,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1891 101),(R u56 Z2812 56)⟩,⟨⟨Z293,Z3956,Z293,Z293⟩,(R u85 Z1109 85),Z2112,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z499 76),Z4059,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1322,Z2365,Z3317⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,(R u96 Z1588 96),(R Z2618 u59 59),Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u101 Z1936 101),(R u56 Z2865 56)⟩,⟨⟨(R Z349 u69 69),Z3980,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R (R (R Z2195 u44 44) u47 47) u59 59),(R u57 Z3117 57)⟩,⟨⟨(R Z533 u12 12),Z4093,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1384,Z2424,Z3390⟩,⟨(R Z746 u47 47),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2651,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1012,(R u101 Z1988 101),(R u121 Z2932 121)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,(R u96 Z1216 96),(R u108 (R u76 Z2262 76) 108),Z3205⟩,⟨⟨Z564,Z4123,Z564,Z564⟩,(R u21 Z1456 21),(R u108 Z2466 108),Z3458⟩,⟨Z786,(R u36 Z1728 36),(R u36 Z2667 36),Z3710⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3910,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1064 85),(R u56 Z2031 56),(R u121 Z2975 121)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,(R u121 Z1277 121),Z2336,Z3258⟩,⟨⟨Z650,Z4141,Z650,Z650⟩,Z1553,(R Z2563 u58 58),Z3515⟩,⟨Z921,Z1791,(R u101 (R u85 Z2746 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u101 Z1896 101),(R u56 Z2816 56)⟩,⟨⟨Z300,Z3961,Z300,Z300⟩,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z503,Z4064,Z503,Z503⟩,(R Z1338 u92 92),Z2372,Z3322⟩,⟨Z702,Z1595,Z2636,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z985 u81 81),(R u101 Z1940 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z370,Z3990,Z370,Z370⟩,(R u85 Z1169 85),(R u108 Z2201 108),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z542 76),Z4099,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1390 u92 92),Z2428,Z3399⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),(R u36 Z2655 36),Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨Z429,Z4025,Z429,Z429⟩,(R u96 Z1225 96),(R u37 Z2285 37),(R Z3209 u94 94)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4127,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u85 Z1488 85),(R u108 Z2478 108),Z3470⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2688,Z3716⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3916,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1076,(R (R Z2062 u100 100) u120 120),(R u121 Z2979 121)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,Z1290,Z2342,Z3262⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,Z1570,Z2580,Z3522⟩,⟨Z925,Z1811,(R u56 Z2766 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1905,Z2849⟩,⟨⟨(R Z326 u5 5),Z3970,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1142 21),(R u108 Z2144 108),(R u108 Z3090 108)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1353,Z2376,Z3328⟩,⟨(R (R Z720 u80 80) u94 94),Z1599,Z2643,Z3598⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z992,(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z382,Z4001,Z382,Z382⟩,Z1182,Z2214,Z3158⟩,⟨⟨(R u76 Z546 76),Z4114,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1396,Z2435,Z3412⟩,⟨Z766,(R u101 (R u65 Z1703 65) 101),(R u56 (R u36 Z2659 36) 56),Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R u101 Z2317 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1506,(R u121 Z2516 121),Z3491⟩,⟨Z894,Z1765,(R (R Z2699 u100 100) u120 120),Z3722⟩⟩,⟨⟨⟨Z258,Z3944,Z258,Z258⟩,(R u21 Z1081 21),(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z488 76),Z4049,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1300,Z2346,Z3296⟩,⟨⟨(R Z670 u69 69),Z4151,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1577 u32 32),Z2589,Z3545⟩,⟨Z929,(R (R u36 Z1839 36) u44 44),Z2778,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u101 Z1932 101),(R Z2855 u120 120)⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,Z1154,Z2170,Z3105⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,(R Z1365 u59 59),Z2412,Z3335⟩,⟨Z730,(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2647,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1003,(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4013,Z402,Z402⟩,(R u56 Z1195 56),(R u108 Z2255 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R (R Z1417 u12 12) u32 32),(R (R Z2459 u47 47) u64 64),Z3446⟩,⟨(R Z774 u80 80),(R u36 Z1724 36),(R u36 Z2663 36),Z3680⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3905,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1041 u92 92),(R u56 (R u36 Z2023 36) 56),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,(R u121 Z1265 121),Z2330,Z3239⟩,⟨⟨(R Z642 u5 5),Z4136,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1518,Z2551,Z3509⟩,⟨Z902,(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3737⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,(R Z1311 u58 58),Z2358,(R u96 Z3303 96)⟩,⟨⟨Z681,Z4157,Z681,Z681⟩,(R u96 Z1584 96),Z2593,Z3568⟩,⟨(R Z933 u81 81),(R (R u36 Z1844 36) u44 44),(R Z2802 u120 120),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u101 Z1892 101),(R u56 Z2813 56)⟩,⟨⟨(R Z295 u69 69),Z3958,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1112 85),Z2117,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z500 76),Z4060,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1335 u92 92) u94 94),Z2369,Z3318⟩,⟨⟨Z688,Z4165,Z688,Z688⟩,(R u96 Z1589 96),(R Z2619 u59 59),Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1937 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z350 u69 69),Z3981,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),(R u108 Z2197 108),(R u57 Z3118 57)⟩,⟨⟨(R Z534 u12 12),Z4094,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1386,Z2425,Z3392⟩,⟨(R Z747 u47 47),Z1659,(R u56 Z2652 56),Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1013,(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1219 96),(R u108 (R u76 Z2265 76) 108),(R Z3206 u94 94)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4124,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1470,(R u108 Z2467 108),Z3460⟩,⟨Z792,Z1737,Z2675,Z3712⟩⟩,⟨⟨⟨Z173,Z3911,Z173,Z173⟩,(R u85 Z1066 85),Z2046,(R u121 Z2976 121)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u121 Z1280 121),Z2339,Z3259⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,Z1565,(R Z2565 u58 58),Z3517⟩,⟨Z922,Z1808,Z2753,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3792,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z956,(R u101 Z1898 101),Z2823⟩,⟨⟨Z305,Z3963,Z305,Z305⟩,(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z504,Z4081,Z504,Z504⟩,(R (R Z1340 u92 92) u94 94),Z2373,Z3323⟩,⟨Z715,Z1596,Z2639,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z376,Z3995,Z376,Z376⟩,(R u85 Z1170 85),(R u108 Z2202 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z543 76),Z4100,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1391 u92 92),Z2429,Z3401⟩,⟨Z763,(R u37 (R u1 Z1678 1) 37),Z2656,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1231 u120 120),(R Z2299 u47 47),(R Z3210 u94 94)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R u85 Z1490 85),Z2488,Z3473⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),(R (R Z2694 u100 100) u120 120),Z3718⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3917,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1077 21),(R (R Z2063 u100 100) u120 120),(R u121 Z2980 121)⟩,⟨⟨(R Z480 u12 12),Z4045,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1291,Z2343,Z3263⟩,⟨⟨(R Z666 u69 69),Z4147,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1571,Z2583,Z3524⟩,⟨Z926,(R Z1813 u100 100),(R u56 Z2767 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u37 Z1910 37),Z2850⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,(R u21 Z1143 21),(R u108 Z2145 108),(R u108 Z3092 108)⟩,⟨⟨Z524,Z4085,Z524,Z524⟩,Z1358,Z2377,Z3330⟩,⟨(R (R Z721 u80 80) u94 94),Z1605,Z2644,Z3602⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,Z997,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z391,Z4003,Z391,Z391⟩,Z1188,Z2222,Z3167⟩,⟨⟨(R u76 Z547 76),Z4115,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1398,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3415⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1704 65) 101),(R u56 Z2660 56),Z3666⟩⟩,⟨⟨⟨Z139,Z3898,Z139,Z139⟩,(R Z1037 u92 92),(R u36 Z2016 36),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),(R u101 Z2320 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z625,Z4133,Z625,Z625⟩,Z1507,(R Z2537 u81 81),Z3500⟩,⟨Z897,(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3724⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,(R u21 Z1082 21),(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z489 76),Z4051,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1302,Z2347,(R u96 Z3297 96)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R u96 Z1580 96),Z2590,Z3563⟩,⟨(R Z930 u81 81),(R (R u36 Z1840 36) u44 44),Z2796,Z3774⟩⟩⟩,⟨⟨⟨⟨Z61,Z3827,Z61,Z61⟩,Z972,(R u101 Z1933 101),(R Z2856 u120 120)⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z530,Z4089,Z530,Z530⟩,(R Z1367 u59 59),Z2417,Z3337⟩,⟨Z732,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u56 Z2648 56),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1006,(R Z1983 u47 47),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z403 u80 80),Z4015,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u56 Z1201 56),(R u108 (R u76 Z2256 76) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z556,Z4119,Z556,Z556⟩,(R (R Z1419 u12 12) u32 32),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3447⟩,⟨(R Z775 u80 80),(R u36 Z1725 36),(R u56 (R u36 Z2664 36) 56),Z3686⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3907,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2028 36) 56),(R u121 Z2945 121)⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,(R u121 Z1268 121),Z2332,Z3242⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,Z1519,Z2553,Z3510⟩,⟨Z903,(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z3739⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,(R u85 Z1105 85),(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z496 76),Z4056,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1312 u58 58),Z2359,(R u96 Z3306 96)⟩,⟨⟨Z683,Z4158,Z683,Z683⟩,(R u96 Z1585 96),Z2594,Z3569⟩,⟨(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (lf 1333091880732491784) (lf 44535120453701) (lf 68727060930637)) (node (node (lf 84122371432581) (lf 10940022812) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 53331750412361) (lf 1859763)) (node (node (lf 17044108140563) (lf 16912449571) (lf 17044108140563) (lf 17044108140563)) (lf 4228358203) (lf 14832853147) (lf 3293443)) (node (node (lf 123708011454621) (lf 15436636262) (lf 123708011454621) (lf 123708011454621)) (lf 1441187619047702576) (lf 1603340847750594596) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 936859236700815496) (lf 1957999)) (node (node (lf 918828892453707908) (lf 286750) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 123709085556937) (lf 1024123)) (node (node (lf 100615582834823) (lf 100067638165556) (lf 100615582834823) (lf 100615582834823)) (lf 68723570860061) (lf 123709890977949) (lf 3473689)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595480224) (lf 13208364209366475784230) (lf 3539273))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 1053962173398220994) (lf 62129856946225)) (node (node (lf 10403094675) (lf 2031646) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 12470404365078690807826) (lf 1711436585126035516)) (node (node (lf 153933305774088) (lf 13087719478) (lf 153933305774088) (lf 153933305774088)) (lf 139100906021045) (lf 6510272591) (lf 3408169)) (node (node (lf 6641602578041397330052) (lf 16644833376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11953940561512599404548) (lf 136905372803303) (lf 3277149))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 8707854109071898083468) (lf 9445818463007429755056)) (node (node (lf 99516071190675) (lf 14362001443) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 1761367) (lf 141304224555201)) (node (node (lf 88521223397525) (lf 125357211287616) (lf 88521223397525) (lf 88521223397525)) (lf 35738356211759) (lf 141302345474209) (lf 3473717)) (node (node (lf 96218610196615) (lf 2031851) (lf 96218610196615) (lf 96218610196615)) (lf 56630687883271) (lf 9150634525732254580904) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 1477220814650114056) (lf 110016382146554406048989228)) (node (node (lf 110512261111941) (lf 105563585773596) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 62127843418185) (lf 16712130775)) (node (node (lf 30238650343447) (lf 105564391079976) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550665754) (lf 1810525) (lf 3457285)) (node (node (lf 123708011454609) (lf 16107044931) (lf 123708011454609) (lf 123708011454609)) (lf 175926223011888) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 1044949476249731208) (lf 7584211023)) (node (node (lf 113811198713999) (lf 12214255646) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 132505178579089) (lf 1007675)) (node (node (lf 118209782145159) (lf 109963242962996) (lf 118209782145159) (lf 118209782145159)) (lf 35738221912093) (lf 15101305037) (lf 3293467)) (node (node (lf 55528088969221) (lf 125358687682646) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 131407277777095) (lf 3260747))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 7315529805) (lf 1657386792661942320)) (node (node (lf 14161207443) (lf 12080021539) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 84122707067016) (lf 125356540198966) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472885) (lf 794655) (lf 3522857)) (node (node (lf 1368103) (lf 15772450916) (lf 1368103) (lf 1368103)) (lf 13490495621) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 7449747535) (lf 811091)) (node (node (lf 12147925139) (lf 15301640227) (lf 12147925139) (lf 12147925139)) (lf 34638307680295) (lf 1540278906820018198) (lf 141303419248833)) (node (node (lf 121508719763613) (lf 131954281152576) (lf 121508719763613) (lf 121508719763613)) (lf 4362592303) (lf 140752589652128) (lf 3408183)) (node (node (lf 127004935774343) (lf 138554572243056) (lf 127004935774343) (lf 127004935774343)) (lf 113812943986823) (lf 893035) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 110514274869385) (lf 132507057823917)) (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (lf 91880723694654925561987088) (lf 62128917192721) (lf 16577650871)) (node (node (lf 47832447000599) (lf 117659019165736) (lf 47832447000599) (lf 47832447000599)) (lf 12819325083) (lf 53332555702301) (lf 3490055)) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (lf 141300197744801) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 13422362654) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320592) (lf 132506252353681) (lf 16846119099)) (node (node (lf 963870385950048390) (lf 126455917625396) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570810925) (lf 139103322218653) (lf 3522845)) (node (node (lf 88255274414894044026257412) (lf 131955757547606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1614019) (lf 8781695141208057757862) (lf 3277139))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 14027432133) (lf 141303419347153)) (node (node (lf 29138736029715) (lf 12885426211) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 14832787605) (lf 1153060608667254972)) (node (node (lf 10404369013426501148690) (lf 131953610063926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 712735) (lf 3260715)) (node (node (lf 56628540153895) (lf 15435915366) (lf 56628540153895) (lf 56628540153895)) (lf 15369543813) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 14027448519) (lf 2056439)) (node (node (lf 10268876933) (lf 876579) (lf 10268876933) (lf 10268876933)) (lf 1396146124410372118) (lf 135254360342678) (lf 1157561459784024256)) (node (node (lf 34636696870935) (lf 13423370312) (lf 34636696870935) (lf 34636696870935)) (lf 4228309023) (lf 6913040483) (lf 3522871)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 1941739) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 128107132035269) (lf 139104127590573)) (node (node (lf 9887797121270329483268) (lf 15771861020) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783057) (lf 114912858284177) (lf 17181909238)) (node (node (lf 47832446984199) (lf 15771959336) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026805) (lf 12839492374438441861148) (lf 3277079)) (node (node (lf 1368227) (lf 125357748158536) (lf 1368227) (lf 1368227)) (lf 141300197630113) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 11074183301) (lf 9663922192) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 1794255) (lf 1080995317913600174)) (node (node (lf 5570207763) (lf 15435874334) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 1261021641035644936) (lf 16644472884) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187765) (lf 139103053652125) (lf 3211559)) (node (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 132506789404901) (lf 3473751))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 29138736029701) (lf 1335363) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 14765670548) (lf 141304224751841)) (node (node (lf 119859250946194) (lf 13087801408) (lf 119859250946194) (lf 119859250946194)) (lf 1564735) (lf 6510321745) (lf 3211569)) (node (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687899719) (lf 136905372803241) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 16644243480) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 13893165199) (lf 2056419)) (node (node (lf 12147990677) (lf 16107044899) (lf 12147990677) (lf 12147990677)) (lf 1107989974220161174) (lf 745555) (lf 3195139)) (node (node (lf 106113677893785) (lf 15033983072) (lf 106113677893785) (lf 106113677893785)) (lf 105565935583406) (lf 1876069) (lf 3350935)) (node (lf 26940786663461) (lf 7896134315035445444742) (lf 1941613) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 40136939708425) (lf 68727060930605)) (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 62127843434569) (lf 1728691)) (node (node (lf 30238247673875) (lf 16912769148) (lf 30238247673875) (lf 30238247673875)) (lf 4094124083) (lf 14698569883) (lf 3326211)) (node (node (lf 106113677861009) (lf 1925187) (lf 106113677861009) (lf 106113677861009)) (lf 175926223028284) (lf 1603336999258325028) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 1417379) (lf 8560226109437932765320) (lf 7584211047)) (node (node (lf 17043571204103) (lf 1335326) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766673) (lf 132505178579145) (lf 8389615707)) (node (node (lf 118207768879239) (lf 105565196386356) (lf 118207768879239) (lf 118207768879239)) (lf 35738221977645) (lf 16980353243) (lf 3490073)) (node (node (lf 55528357437477) (lf 16644636744) (lf 55528357437477) (lf 55528357437477)) (lf 1153027620231053472) (lf 1612345298024710182) (lf 3162443))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 1679437) (lf 62129722499121)) (node (node (lf 12013707411) (lf 16912449566) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 1761491) (lf 141304224768221)) (node (node (lf 88520954929301) (lf 109963377180726) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 794711) (lf 3424553)) (node (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13758963909) (lf 132506789404873) (lf 3293533))) (node (node (node (lf 22541666164743) (lf 105563317338136) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 1695823) (lf 1007715)) (node (node (lf 10268876947) (lf 14362632278) (lf 10268876947) (lf 10268876947)) (lf 846776247694688404) (lf 5839151175) (lf 141303956250849)) (node (node (lf 121506840682651) (lf 126456722931776) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211743) (lf 141302345375905) (lf 3506485)) (node (node (lf 127005338443943) (lf 16912449643) (lf 127005338443943) (lf 127005338443943)) (lf 98530627489893313900199942) (lf 9150666052579047833768) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 1477224663142154248) (lf 110016824881924623630434348)) (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 62128917192781) (lf 16712130743)) (node (node (lf 47830836387863) (lf 11274838056) (lf 47830836387863) (lf 47830836387863)) (lf 12819341499) (lf 68725987057755) (lf 3514795)) (node (node (lf 864779649611399312) (lf 16107724912) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115691421857) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532079) (lf 745549) (lf 7584210991)) (node (node (lf 1187857) (lf 12885426206) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 132506252353737) (lf 8255135803)) (node (node (lf 819738705199775878) (lf 117659824472116) (lf 819738705199775878) (lf 819738705199775878)) (lf 68723839311917) (lf 16980386013) (lf 3326235)) (node (node (lf 55528894341157) (lf 126458199326806) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 128108608413863) (lf 3293515))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 6241755205) (lf 1657386792527724592)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 87971199107208) (lf 126456051843126) (lf 87971199107208) (lf 87971199107208)) (lf 106115557073053) (lf 745559) (lf 3162411)) (node (node (lf 30239724216359) (lf 131956697071716) (lf 30239724216359) (lf 30239724216359)) (lf 125907571875973) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 647239) (lf 811059)) (node (node (lf 99516339658901) (lf 15302156388) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 118211661586583) (lf 1157563659344281792)) (node (node (lf 6936696433977169445004) (lf 16644571200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592287) (lf 140752589553824) (lf 3424567)) (node (node (lf 127005875364007) (lf 16913465468) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 909419) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 128107132035271) (lf 139104396091597)) (node (node (lf 6198790635083801870468) (lf 125354795368476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494649641645491191824) (lf 101553310987325458780586000) (lf 141303956300009)) (node (node (lf 30238650327059) (lf 123156577386536) (lf 30238650327059) (lf 30238650327059)) (lf 16845889723) (lf 68725987057693) (lf 3326221)) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (lf 106115557105825) (lf 1062977070778040484) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 1794253) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 14362001438) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 8855446076609906966728) (lf 1135045110511911098)) (node (node (lf 1253401) (lf 12080472116) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 16980353229) (lf 3178789)) (node (node (lf 99517413531813) (lf 16644751446) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 9076843046387410583718) (lf 3359063))) (node (node (node (lf 11208302727) (lf 16644177936) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 14832771277) (lf 141303419347121)) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125476) (lf 14161584277) (lf 909375)) (node (node (lf 102265051635858) (lf 16644489270) (lf 102265051635858) (lf 102265051635858)) (lf 139100905971885) (lf 647199) (lf 3309867)) (node (node (lf 56627600613383) (lf 15772467302) (lf 56627600613383) (lf 56627600613383)) (lf 8412634141899923931268) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 10201423896) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 16040730831) (lf 2023651)) (node (node (lf 12147957909) (lf 1925155) (lf 12147957909) (lf 12147957909)) (lf 1396149973036613654) (lf 1108003719927611542) (lf 9482761497348356702400)) (node (node (lf 2080595991) (lf 14362001475) (lf 2080595991) (lf 2080595991)) (lf 96111964126363120197550110) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 1958123) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 128106595131529) (lf 8855504637150434525356)) (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607919) (lf 132506252353743) (lf 16712122600)) (node (node (lf 84023517546408279781031942) (lf 131952670539816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738222026781) (lf 12839492374438441746460) (lf 3375385)) (node (node (lf 1466531) (lf 126457259802696) (lf 1466531) (lf 1466531)) (lf 869299194305052832) (lf 1892455) (lf 3424585))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 876574) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 6107619411) (lf 1711436586065690684)) (node (node (lf 153933305790484) (lf 138550545711156) (lf 153933305790484) (lf 153933305790484)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3227943)) (node (node (lf 125905424130181) (lf 15033262176) (lf 125905424130181) (lf 125905424130181)) (lf 55530505183301) (lf 136904835916005) (lf 3490135))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 29139004465157) (lf 1597603) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 14094467220) (lf 141304224751809)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 193520556802128) (lf 3375413)) (node (node (lf 88859811084653856798556166) (lf 16107044971) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655336967) (lf 132506789159081) (lf 3375461))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 16040714383) (lf 2056403)) (node (node (lf 12147925125) (lf 16107462768) (lf 12147925125) (lf 12147925125)) (lf 1107986125593821334) (lf 745499) (lf 3227907)) (node (node (lf 123705863938201) (lf 15301640259) (lf 123705863938201) (lf 123705863938201)) (lf 105015844192430) (lf 59930162520133) (lf 3375425)) (node (lf 1333091880732508196) (lf 8486430125394151096454) (lf 68727060930661) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 44535120437257) (lf 68726792429645)) (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 62128917192783) (lf 1126035161941164210)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 4228341787) (lf 16846119067) (lf 3350935)) (node (node (lf 123705863905425) (lf 1597547) (lf 123705863905425) (lf 123705863905425)) (lf 1441187619047702576) (lf 13134568224772871192612) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 1044945627757707400) (lf 62129856897103)) (node (node (lf 96216999387271) (lf 11274616862) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 132506252353741) (lf 8389615675)) (node (node (lf 118209782161559) (lf 12080144436) (lf 118209782161559) (lf 118209782161559)) (lf 35738221977629) (lf 14832853149) (lf 3522841)) (node (node (lf 29139809902597) (lf 138551887888456) (lf 29139809902597) (lf 29139809902597)) (lf 1153027620096835744) (lf 1612349146650951718) (lf 3195211))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 5436448837) (lf 1657386792662171728)) (node (node (lf 10403111059) (lf 11274616867) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 1794259) (lf 141304224653533)) (node (node (lf 88520954929289) (lf 117659958689846) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138605) (lf 6510272543) (lf 3457321)) (node (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907840344261) (lf 132506789404841) (lf 3342685))) (node (node (node (lf 40133852209159) (lf 10201096216) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 5436465223) (lf 1007699)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 5839151127) (lf 141303956250817)) (node (node (lf 103914654638229) (lf 12885778496) (lf 103914654638229) (lf 103914654638229)) (lf 4362592311) (lf 140752589652176) (lf 3522869)) (node (node (lf 100616656707719) (lf 16913358972) (lf 100616656707719) (lf 100616656707719)) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 1477224663142137864) (lf 139104396091621)) (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 62128917192777) (lf 16577781975)) (node (node (lf 30238247673863) (lf 13087604776) (lf 30238247673863) (lf 30238247673863)) (lf 12685107355) (lf 68725718605853) (lf 3547567)) (node (node (lf 1335331) (lf 2031683) (lf 1335331) (lf 1335331)) (lf 141300197744829) (lf 128108474179749) (lf 3293509))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 12175328519692063703106) (lf 7449927759)) (node (node (lf 7674566190327676371080) (lf 548894) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 123709085524113) (lf 16980599003)) (node (node (lf 963853893275631750) (lf 123157382692916) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723839311901) (lf 15101304989) (lf 3440925)) (node (node (lf 55528894275589) (lf 14362173526) (lf 55528894275589) (lf 55528894275589)) (lf 680003) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 7315497029) (lf 141303419363565)) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 14698569875) (lf 1153060609606779068)) (node (node (lf 87971199090824) (lf 12214689846) (lf 87971199090824) (lf 87971199090824)) (lf 139101174472877) (lf 745503) (lf 3195179)) (node (node (lf 56628003282983) (lf 16644866148) (lf 56628003282983) (lf 56628003282983)) (lf 15369609413) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (lf 11879702671) (lf 7449731143) (lf 679987)) (node (node (lf 10537345173) (lf 15435874339) (lf 10537345173) (lf 10537345173)) (lf 1396149973036711974) (lf 135254360342726) (lf 1157563659344150720)) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341815) (lf 1153045214430625952) (lf 3473719)) (node (lf 127005338427527) (lf 118210990497927) (lf 876643) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 7379382255801213173892) (lf 126454307012636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 123709085573321) (lf 140754200477928)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 68725718491165) (lf 3358995)) (node (node (lf 811043) (lf 117661166649416) (lf 811043) (lf 811043)) (lf 141300197728433) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 1925325) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 15033171998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 13745439023113) (lf 15772057652) (lf 13745439023113) (lf 13745439023113)) (lf 68723570745373) (lf 14832738461) (lf 3227941)) (node (node (lf 125905692598437) (lf 138552827412566) (lf 125905692598437) (lf 125905692598437)) (lf 1728707) (lf 9076870068535266164902) (lf 3408215))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 15906513101) (lf 141303419314353)) (node (node (lf 15944596496389) (lf 548899) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125460) (lf 14832672917) (lf 210014909087806)) (node (node (lf 119857237680274) (lf 138550679928886) (lf 119857237680274) (lf 119857237680274)) (lf 139100905906333) (lf 12913153246644708950046) (lf 3326251)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 15771828248) (lf 40134926082057) (lf 40134926082057)) (lf 12819226767) (lf 14027448463) (lf 2023635)) (node (node (lf 99516339626117) (lf 1335403) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 135254360244374) (lf 3162371)) (node (node (lf 4228112411) (lf 14362894422) (lf 4228112411) (lf 4228112411)) (lf 106115691405495) (lf 15504023779) (lf 3178813)) (node (lf 8486322024707295297670) (lf 127007486173319) (lf 1925347) (lf 3309933)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 385069) (lf 128107132035209) (lf 9298240007368015970476)) (node (node (lf 95118293082253) (lf 16644276252) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 123709085573265) (lf 17181909224)) (node (node (lf 100615582834835) (lf 16644374568) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311931) (lf 15101305051) (lf 3408153)) (node (node (lf 1859747) (lf 13422649416) (lf 1859747) (lf 1859747)) (lf 1153027620231151792) (lf 1612349146651181126) (lf 3457353))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 1794243) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 1925150) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 5839151123) (lf 1711436586065559612)) (node (node (lf 1261021641035644936) (lf 105565330604086) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472891) (lf 6510305367) (lf 3309863)) (node (node (lf 125906229502117) (lf 15772418144) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715013) (lf 128108608659657) (lf 3178845))) (node (node (node (lf 13355901063) (lf 92369177608216) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 10182728842672787832836) (lf 13422362659) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366241173668) (lf 120960373522580) (lf 141304224686305)) (node (node (lf 10478164998020038606868) (lf 117660629778496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35738356244511) (lf 141302345474257) (lf 3391797)) (node (node (lf 88859811120685952352403462) (lf 16108052592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56629748359175) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 110511187370119) (lf 10469228572) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622121) (lf 1071971074416623758) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 2031651) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1107989974220062870) (lf 8255135771) (lf 3252619)) (node (node (lf 106113677893777) (lf 15302418532) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 59930162274341) (lf 3408193)) (node (lf 1333088032240467976) (lf 8486466157489704943750) (lf 62129722662989) (lf 3309935))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 1477224663142154308) (lf 68726792429613)) (node (node (lf 110511187370117) (lf 100066027552796) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446957) (lf 53331750395977) (lf 16712130791)) (node (node (lf 17044108140551) (lf 100066832859176) (lf 17044108140551) (lf 17044108140551)) (lf 8254873627) (lf 1126020867820241050) (lf 3416479)) (node (node (lf 123708011454617) (lf 1925315) (lf 123708011454617) (lf 123708011454617)) (lf 175926223028272) (lf 1603340847750348836) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 1044949476249747592) (lf 62129856897071)) (node (node (lf 113809185431687) (lf 12080021534) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 123709085556881) (lf 1007707)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311925) (lf 139103053766813) (lf 3277083)) (node (node (lf 55528894308389) (lf 123159664394326) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 128108608643271) (lf 3244363))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 6241787981) (lf 1657386792662171696)) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 1728659) (lf 141304224522429)) (node (node (lf 87971199107220) (lf 123157516910646) (lf 87971199107220) (lf 87971199107220)) (lf 106115557138589) (lf 794703) (lf 3506473)) (node (node (lf 8412526040113556504708) (lf 15301697636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15369576645) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 40134925950983) (lf 13087473688) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 663631) (lf 1007667)) (node (node (lf 10537312403) (lf 15033720928) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 5839052823) (lf 141303956119745)) (node (node (lf 121506840682645) (lf 15772155968) (lf 121506840682645) (lf 121506840682645)) (lf 35738356146207) (lf 123709823778976) (lf 3359031)) (node (node (lf 127005875314855) (lf 16644964464) (lf 127005875314855) (lf 127005875314855)) (lf 118211393167559) (lf 1925227) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 128106595147973) (lf 132507057823949)) (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 62127843385361) (lf 16577781943)) (node (node (lf 47830433718279) (lf 109962437656616) (lf 47830433718279) (lf 47830433718279)) (lf 16845873339) (lf 68725987057741) (lf 3383707)) (node (node (lf 303139) (lf 2031811) (lf 303139) (lf 303139)) (lf 141300197744817) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 1695949) (lf 7449927727)) (node (node (lf 7674638247921714299016) (lf 1597470) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320616) (lf 132505178546321) (lf 16980598971)) (node (node (lf 963870386017198226) (lf 125356405981236) (lf 963870386017198226) (lf 963870386017198226)) (lf 33538661785629) (lf 139103322218701) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 15772336214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 811075) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 79187223900077411688054791) (lf 15771762704) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12684992677) (lf 7315628109) (lf 141303419363561)) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (lf 33538661834773) (lf 14832787653) (lf 1139548160517701820)) (node (node (lf 10404369013426501156891) (lf 15772074038) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139101174472861) (lf 712783) (lf 3244331)) (node (node (lf 30239321546759) (lf 138553766936676) (lf 30239321546759) (lf 30239321546759)) (lf 13758931077) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 909391) (lf 1666398938913718322)) (node (node (lf 99516071190661) (lf 15436374118) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036711958) (lf 118211594469526) (lf 1157563658807279808)) (node (node (lf 8117414157133615890572) (lf 13422362691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228309039) (lf 1859683) (lf 3506487)) (node (lf 127005875298439) (lf 127007083520135) (lf 1007723) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 128106595147913) (lf 139104127590605)) (node (node (lf 7379454313395251101828) (lf 10469859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 132505178595529) (lf 140754200477928)) (node (node (lf 47832447049751) (lf 11275165736) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 12839366271999406604316) (lf 3178773)) (node (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (lf 141300197728417) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 1695939) (lf 131407143362735)) (node (node (lf 1543675923) (lf 15301640222) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 8855446076609906966672) (lf 68726792364093)) (node (node (lf 1261021641035644936) (lf 131953475846196) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 95507501207548606221221916) (lf 16980353181) (lf 3309861)) (node (node (lf 99517145063557) (lf 125359358771296) (lf 99517145063557) (lf 99517145063557)) (lf 1859779) (lf 9076870067985174806694) (lf 3424599))) (node (node (node (lf 10134610055) (lf 10200793112) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 14832738501) (lf 141303419117745)) (node (node (lf 29139004497941) (lf 1597475) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 14765670596) (lf 141304224751857)) (node (node (lf 119859250954395) (lf 12885450816) (lf 119859250954395) (lf 119859250954395)) (lf 9298023808194401632412) (lf 1843297) (lf 3178801)) (node (node (lf 56628540137479) (lf 16644882534) (lf 56628540137479) (lf 56628540137479)) (lf 56630151028807) (lf 136905372803273) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 131951596797976) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 16040714439) (lf 2023603)) (node (node (lf 10537312389) (lf 1925283) (lf 10537312389) (lf 10537312389)) (lf 1107989974220161190) (lf 761947) (lf 3187075)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372719) (lf 8634112179769926238370) (lf 3211583)) (node (lf 1384489) (lf 127008023044231) (lf 2056427) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 1044949476249747652) (lf 9298226494919463764140)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 132505178595473) (lf 2056315)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860085) (lf 139103322218715) (lf 3424537)) (node (node (lf 1351717) (lf 15772221512) (lf 1351717) (lf 1351717)) (lf 1153027620231151776) (lf 1612349146651181094) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 100065222246416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201997) (lf 1925339) (lf 62129856946257)) (node (node (lf 10134659219) (lf 16107044894) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 6107586579) (lf 14020088513050138345532)) (node (node (lf 153933305790472) (lf 12214362166) (lf 153933305790472) (lf 153933305790472)) (lf 103916399665309) (lf 794715) (lf 3375401)) (node (node (lf 125906229436549) (lf 131956428636256) (lf 125906229436549) (lf 125906229436549)) (lf 11953832472922519257092) (lf 128108608659625) (lf 3244381))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 86321931657363) (lf 13423108168) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173652) (lf 14765555860) (lf 141304224686273)) (node (node (lf 10478164998020038557708) (lf 123158187999296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4362592315) (lf 123709890896033) (lf 3424565)) (node (node (lf 100617059377319) (lf 2031723) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 8855486620552901755048) (lf 3424613))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688745) (lf 1712209) (lf 1859795)) (node (node (lf 1237015) (lf 2031779) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 16846135515) (lf 3260675)) (node (node (lf 123705863938193) (lf 15435874371) (lf 123705863938193) (lf 123705863938193)) (lf 35738356260913) (lf 1603340847750594628) (lf 3440961)) (node (lf 1333091880732508168) (lf 1646665) (lf 62129722662957) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22724f6c3630705 0xc5c19286cf0a6e 0xbd433b82fc93df 0x1c7c40b87ce85eb) (w 0x27c615f82f885fb 0x200c3eec8210fb9 0x27e22d809e93e7 0x1d9a3d9c82d0f65)) (q (w 0x27de38d89f5905a 0x27e615a813b05de 0x1f344fdc821103d 0x27fe31186d493fb) (w 0x110405080a7015d 0x58406081529403 0x280e3d9871a82a7 0x1362502c66705dd))) (q (q (w 0x20aa503c6c90cf6 0x282e40e8a09905a 0x13be277867509e9 0xf2426d44f587ce) (w 0x200a507c0fb141b 0x191435c8a1193f6 0x285606b82d49427 0x257a50bc66d064a)) (q (w 0x25b250cc6db0db2 0x286650c89c30dce 0x167250dc6710d91 0x3cc26c4a1d8ae2) (w 0x1d7c40b872c943f 0x2886410877c8e5b 0x22d23d2c81b0f49 0x20343374a23830e)))) (q (q (q (w 0x1a1c34d480d8e1e 0x1d7a513c5c7144b 0x20243dc475f902e 0x27d43ad4a298fda) (w 0x28b62ee869c9457 0x28be48389531286 0x24244b585d312c1 0x28ce2ea85909463)) (q (w 0x1e0c3e9c7d50fa5 0x28de510875c946b 0xc1e27e830702a1 0x135a27ec3eb09e5) (w 0x27241194a398786 0x28ee0cb81b30372 0x1dea51ec3ed09dd 0x5e443e4a3f905a))) (q (q (w 0x290e416881c9483 0x1a72522c9f50ef5 0x6cc1194a478bae 0x292e07988849493) (w 0x8ca526c67705bd 0xf0c26f4a4f853e 0x294e15483a494a3 0x200252ac76705d9)) (q (w 0x29663f38a57905a 0x1a6a52dc0f31241 0x297e2ee8a5d8d16 0xe1a530c60d0da1) (w 0x1c2c3974a63948a 0x1cbe079893a8e17 0x1eaa532c0f3126d 0x87c21687530f92))))) (q (q (q (q (w 0x29a6344869894cf 0xbea535c9a3132a 0x1a2c34c4a6d83ca 0x29c616182de94df) (w 0x3a400c4a7381d2 0x29de2ee869a94eb 0x1d5253cc3490d99 0x13623aac21f0e0a)) (q (w 0x19ac2c14a7b8986 0x29fe357823294fb 0x1362525c0ed1495 0xafc16f4a818a6e) (w 0x109422884269507 0x2a1e1238232950b 0x62544c8210eb9 0x1d8a4c7c8ff131e))) (q (q (w 0x39c26f4a8b8faa 0x28fe51f882a951b 0x28dc1c44a8f870e 0x269c0c3895c9523) (w 0x2a560bd88b49527 0x2a5e0cb8199042d 0x1f9a54cc5f90da1 0x2a763ed8a9b905a)) (q (w 0x2a7e33a868305f5 0x1592550ca9d0b45 0x1d4c10f4aa38a5e 0x295e52b882a8ea7) (w 0x6cc10d4aa58daa 0x28fc4ff4aa7853e 0x16c14a8218947f 0x31c16081310466)))) (q (q (q (w 0x62553caa7152e 0x47c457c8a3115e 0x2aae4598aa98246 0xbea556c51302bd) (w 0x66c4678aaf8d22 0xaa410c4ab18332 0x29141c14ab38bb6 0x1c3c3b382f0956b)) (q (w 0x208a55cc75b156f 0x1af416a875f8ebe 0x2aee06b85130666 0x1af255ec8171045) (w 0x2b0616d8abf8ebe 0xb6a53ac0fb14e9 0x2a460d3828b1522 0x1a12561c5130d79))) (q (q (w 0x14d45284ac589fe 0x236046814a94a3 0x2072563c4c309e1 0x1b0c3424ac993ea) (w 0x2b361b282ec9597 0x2b3e1b28ab505d9 0xe0c510ca21103d 0x1d74410874095a3)) (q (w 0xa2c16981fb15a7 0x3340a44ad5834e 0x1dfa56cc0ff15af 0x187256dc743102e) (w 0xf1c2ca4add88b2 0x1ac6358868495bf 0xb4a570c70d1051 0x2b8e1998513157e)))))) (q (q (q (q (q (w 0x62572c54510ad 0x1364278803b017e 0x2b9e26184ff09ae 0x1fe2574c36310ad) (w 0x1fe6318842d0f4a 0x1eda575c50909ad 0xdac1c347b7902e 0x2bbe40b879a95db)) (q (w 0x2b8435d47cf8f9e 0x205c3b54ae18ee2 0x152442b476b9062 0x2bce039883695e3) (w 0x1d3c57ac8150df5 0x94c30e4af7800a 0x86a57cc5910b2a 0x2bee30e824d04a6))) (q (q (w 0x1d0a57ec3530465 0x2bfe4028743902e 0x1e9a1a0c34115f9 0x2bd6216800515ea) (w 0x2bf6383881f0d79 0x2c062ad89fd0d79 0x2be2524ca4905c1 0xad41694b0387a2)) (q (w 0x2c1e40a87a6960b 0x1642584c2bf05c1 0xd941c34b0b8c2e 0x2c3e15a82ec961b) (w 0xd0e1a183550465 0x1c0a1aac1a70b05 0x194c56e47038e0a 0x164c10d8595049a)))) (q (q (q (w 0x39400c47058372 0x215415f82df01ea 0xc5c193832d10be 0x1eee3ea87ba81eb) (w 0x3945384add8ede 0x29c60d381fa81cb 0x1a12588c365161d 0x1a8435e4b138d5a)) (q (w 0x2c5e1ba839e962b 0x2c664a485fb12a1 0xe0a58dcad10d79 0x2c7e16a8b1d946e) (w 0x1962590c48d0ab5 0x1a52591c65f049a 0x2c8c30f4b258d0e 0x288435d4b238cb2))) (q (q (w 0x2ca61938389164f 0x2cae15a8327159d 0x1aea56ecadd05e1 0x15144554b2d8c06) (w 0x2cc64fd871c965f 0x1d1c3cfc7d50f3d 0x2cd632086ba9667 0x2ca2392c70d0e49)) (q (w 0x1259bc28b0bf6 0x295237dc6fd0df6 0x115430f46fd8e1e 0x268232dc65b0cbe) (w 0x1ac2387c9990bf6 0x1d420446b18992 0x2ce622686b894ab 0x1d2259dc2bf05b9))))) (q (q (q (q (w 0x1c343b847498e1a 0x2cf61ac86d48ee3 0x2cfe03a848d0815 0x87a5a0c70d0ec9) (w 0x6f459d4af795ee 0x1f3e3e7855a9687 0xbb23a7c74f043d 0x198c2bf4b458cd6)) (q (w 0x1e9e3d3842c968f 0x8ca5a4c3390465 0x1b021a8c351067e 0xc3c5244b4b9442) (w 0x201a524c5f70cfa 0x2d363e888079012 0x1c725a7c55b0c96 0x29c25a8c75d1042))) (q (q (w 0x1f743a04b538516 0x192c386880a96ab 0xe416f470d8f0a 0x2d6612782de96af) (w 0xd945adca631599 0x1e76404879c96bb 0xbf42ad4b5f8e42 0x2d8e30c859296c3)) (q (w 0x4fa5b2c10905e5 0x1bd40024b6793ee 0xdc45b246f58dee 0x2da63be83888def) (w 0x1d125b5c0c90d09 0x2db639087459012 0x4fa56ecadd09d1 0x205c38f4b6f821a)))) (q (q (q (w 0x4ec5b8c77f0e3f 0x2dd61b182f296e7 0xb5a5bbc10b1151 0x2dee0a08b7996a2) (w 0x4fa5bec2b505e1 0x142426c4b7f80c2 0xdac4544b81819a 0x1c1c3ae82d49707)) (q (w 0x2e1e2d58a24970b 0x13a25c4c3d10b29 0x2dc409f4b8b8cda 0x4fa5c7c389171b) (w 0xd9458d4b9180ea 0x3640a04b938d42 0x2e5e0d381fc972b 0xb545ccc6670d79))) (q (q (w 0x1c1c3ae881f1737 0x1c8c54582d48e0f 0x207e5af813e8ebb 0x137a545c2b305f1) (w 0x1d45cb4b5f87a2 0x131c1638684973b 0x209c3b18b9a973f 0x2e86416873e9737)) (q (w 0x131c54047678ece 0x2e961b18b0e9747 0x1ae258ecb1d05a5 0xcc435d4ba78bf6) (w 0x1e943e34ba98c06 0x2440a647a5885a 0x2eae14483888f8f 0x2d225d6c3331111))))))) (q (q (q (q (q (q (w 0x93c1ab4b49868a 0x2ec651582d4975f 0x2ece1c38a4505e5 0x2ed62ca84590b25) (w 0x15fc5dbc3b909bd 0x7fa5dcc6630a12 0x2dcc1c44bbb95fe 0x2ef626184da96e7)) (q (w 0x1f6a5dfc32d0711 0x19ac2c04bc1905a 0x1f7c5e2c2d71787 0x208c3c388170eca) (w 0x2d9c5b247659052 0x5025e3c3650212 0x1d40ff8bc996da 0x2f3603a81fe9797))) (q (q (w 0x4b2552caa50c8d 0x16725e7c0150022 0x2d225e8c4e90cd2 0x2f4e1d1839f0532) (w 0x14ac34c867509ad 0x1b2c2c582dc97ab 0x1a7434c86710cee 0x19f412382dc97af)) (q (w 0x4e2123c24d0d96 0x2f044154139819a 0x2f0640b88309057 0x1a5a5ecc6e70d31) (w 0x2f762e08bdb8dc6 0x8941bc4bdf8d0e 0x15d42d94be18442 0x4b25f1c6870b76)))) (q (q (q (w 0x4ba5f2c009000e 0x93c16f82c3057e 0x2f945e781c50386 0x2f3e3738a68825f) (w 0xd5a55ecabd0fbd 0x2d5c59d4be58616 0x13242764b57857e 0x49c26584f297cf)) (q (w 0x130c2794be98d22 0x2fb6093898e97d7 0x2fbe03a806f108d 0x2fc61a489e51691) (w 0x8ca5f9c6e714dd 0x1f9a19dc33b0696 0x167c35d834b9486 0x1a6a521c5710bf6))) (q (q (w 0x42c4554bf58ba2 0xb040e182dc97ef 0x6041d24bf9844a 0x2ff6373869c97f7) (w 0xbea1a5c34b0b39 0x18e25ffc05d00be 0x18bc5334c0188ee 0xecc53a4c038c5a)) (q (w 0x301601e81c294eb 0x1a6a603c5750b5d 0x205c4024c098b8e 0x30363f586471817) (w 0xbe4607c27103e5 0x299a608c683153e 0x180c1b6836f0a96 0x191c36a84670892))))) (q (q (q (q (w 0x205c40088310c92 0x16943f387eb105a 0x304e31186a103a2 0x30362fd8c0d0b3d) (w 0x303a60ac0530295 0x13cc17d82f917fe 0x188c5214c0f824a 0x188c6064c178d42)) (q (w 0xc41704c0d8ae2 0x191a60cc0ef029a 0xddc19d4c1b93e6 0x2c5a60ec3a3074a) (w 0xa9414d82330676 0x198c2ce4b17983a 0x307e07982e0983b 0x27723efc8170fbd))) (q (q (w 0x1f8a610c99f0bae 0x14ac2b64c238faa 0x2f065e087ea984b 0x5723f6c8090fd9) (w 0x4945584c2782ea 0x15aa607cc0f1853 0x14842b44c2b8936 0x1f9e5d087e68a43)) (q (w 0x16da5d0c5fb0d75 0x7243108c2d87aa 0x30c62028586985f 0x26d4619c5511185) (w 0x13cc2d582fa986b 0x1f8640487e0986f 0x30e60a5802f028d 0x53461dc03309b5)))) (q (q (q (w 0x16ec34d4c3d81e2 0x170434e4c3f8d0e 0xb7c1858bae9883 0x3cc16f4baf85c2) (w 0x1e6e605879a9887 0x1cc247840d0c96 0x311613483a29817 0xdd41bb82a50465)) (q (w 0xbda623c39f074a 0x14ac3684c4983d6 0x305602d8c149897 0x16ca543c26b150d) (w 0xb045434c4d80aa 0x313e1d282df05ca 0x192a628c0f309b5 0x1652629c6b91422))) (q (q (w 0x1a0416e4c558066 0x31661dc840c98af 0x314262dc68105c1 0x11542b64c5d8986) (w 0x1c0e381800498bf 0xe7a629c6a118a5 0x2d22630c31706b2 0x7bc17d4c638536)) (q (w 0xe8c1bb8b4898cb 0x45c45f4c67874a 0xf642d24c6992a2 0x31b6185837898d7) (w 0xb82637c22b06ad 0x9c417d4c71837e 0x102a639c2bf13e2 0x123c31186490f36)))))) (q (q (q (q (q (w 0x31d62b8859e8f37 0x31b2624c68f1891 0xb8263bc9f118e6 0x1c0984b5996b2) (w 0x14bc30d4c798012 0x1b2c3668bd704a6 0x1a6433b82dd0ce2 0x31f633a84d898f7)) (q (w 0x214263fc6230c8d 0x2c9a640c28b0512 0x15840a64c838bf6 0x1e163c38784990b) (w 0x322641a8c87870a 0x168a645c48f0c95 0xb7a646c3d90ae2 0x70a647c2bf18ee))) (q (q (w 0x324617084db078e 0x211a611cc230e45 0xbda649c9a1051a 0x205c3f54c9580b6) (w 0x20de24788368fd7 0x307a64bc2e71851 0x136264cc1970336 0xcf41194c9b8a56)) (q (w 0x1544453433d869a 0x32762ba85ac869b 0x25a261ec6751879 0x1b5264fc841051a) (w 0xf542104ca18d42 0x255419688869947 0x27641968894994b 0x2694196888c994f)))) (q (q (q (w 0x10b4583878a9953 0x183460282e0960f 0x137c50386830c2a 0x3016079852b143e) (w 0xb845ac858f0c35 0x137c503868308b2 0x32ae079852b143e 0x281a656c785070d)) (q (w 0x3cc2958cab0be2 0x318c6234c05980a 0xa941d24c4798ce 0x17c43654c63868a) (w 0xe7c16f8c4f0cfa 0xb0c098467d8692 0x9440e14c4f857e 0xdc04f4c67806a))) (q (q (w 0x319e0cb8c66813f 0x1aca164c19b0591 0x17cc31d46b38bee 0xff61d983fc8c77) (w 0x15da1fdc3b307f5 0xecc1fc4577876e 0xf4e1d883d287f3 0x7d20f8c19903e1)) (q (w 0x6640f941f58332 0x18e62f9863883e7 0x187230dc5f10c35 0x17c430f461d8be2) (w 0x70e0cb81c28c3f 0x7120e0c1970381 0x65c0e341c5832e 0x32ae34589f0838f))))) (q (q (q (q (w 0x1a5a657c6890d29 0x1a2434d4cb18d16 0x2a1e0cb8a869967 0x291a600c5f31801) (w 0x17a43054cb58dc6 0x18262f486088c17 0x7720ecc19103b1 0x6440ed41dd8322)) (q (w 0x13061d684c083b7 0xf8a1e0c3a90781 0xeac1f243e38756 0xefe1d483be87cb) (w 0x15ca318c5eb0c61 0x63c0d745738bda 0x6c60c781b0835f 0x91a5eac6d917a9))) (q (q (w 0x17c457d424786a6 0x2bee1178bf886a7 0x2b9a5fcc6751821 0xa346054ae7887a) (w 0x300e2f58c029817 0x303a07ac86701e9 0x4c5004c0f85ce 0x1c0638080049403)) (q (w 0x1237cc6f90009 0x1c2401540058dfe 0x13e388804e8057 0x87a05ec7150179) (w 0x1d3410f46ff8e96 0x87e3a8821e8e13 0x10b2184c7730611 0x1ea421647118f46)))) (q (q (q (w 0x1d2e3d5842c8e2b 0x1302216c7ad0859 0x1f642b944c18f62 0x1d36407866e8ae7) (w 0x19ba3a8c8110cdd 0x20b405e466f9026 0xc264108308817b 0xaa3a6c8210e99)) (q (w 0x205c3a8402b9012 0x1c8e3ea87228ea3 0x1cc2027c7d5009d 0x206437f47318f0e) (w 0x1c4640c87108dff 0x1c2237cc81b0df1 0x205439a47099036 0x1cee40a873a8e6b))) (q (q (w 0x1e423b9c8150f15 0x1fec0024787902a 0x87e3fd821e800b 0x1ca238ac7fb0e29) (w 0x1f243c647298f92 0x1e363e487928f17 0x1c023c8c7c90f85 0x1f243a547018f92)) (q (w 0x1cae3bc872a8e97 0x62389c7790e25 0x10dc00c4779930e 0xed61da8018886f) (w 0x621d8c3b10031 0x261400c479391ae 0xe9e1d380188f47 0x621d9c3b30031)))))))) (q (q (q (q (q (q (q (w 0x10c400c43b7876e 0x10f621e80188863 0x623d4c90d0031 0x25c400c47ab92fa) (w 0x1ec64ac80188f5b 0x623e1c9930031 0x25d400c47c99316 0x1f664a080188fab)) (q (w 0x623fdc9810031 0x25e400c480990ce 0x20464938018901f 0x62409c8450031) (w 0x5c22040199116 0x205646d8440802f 0x1102006c00d0881 0x23dc40a40138026))) (q (q (w 0x1de647b87788883 0x1e4a2bbc19d0aed 0x23d43d14793831a 0xe9e46c83a68f47) (w 0x15ca1dbc19d076d 0x231c3d44573832a 0x1eae47587aa8f53 0x1ec23d6c8df0f59)) (q (w 0x240c3e147b191a6 0x1f2647d87c88f87 0x1f623eac8e30fa9 0x23bc3fd47d9919e) (w 0x202642d88088ff7 0x2042407c8e7101d 0x20ec40948119196 0x6644080189027)))) (q (q (q (w 0x1c1240ac67115cd 0x216c07a47058ba6 0x205e3488c0e81eb 0x2a9a40cc0071401) (w 0x69c5e2481b857e 0x20b60d385869043 0x20ee0d38a7d05a5 0x21161928327113d)) (q (w 0x219e15c82b715ed 0x222e16d82d5034a 0x12ac2e683c70851 0x2d6401881c291af) (w 0x1f7441d48db85c2 0x5c4c7483b9512 0x24364f0800d0026 0x198c3be87dd0b01))) (q (q (w 0x69c2fd8b370712 0x48408e83b0924f 0x1f7c5e182d29283 0x1aec41488231682) (w 0xbba4acc1a70bf6 0x1b324b8c363022e 0x19ec4bac61b04ae 0x281c26c84df08b2)) (q (w 0x9ac15849798a56 0x260616182e092fb 0x3c43d449858372 0x17ec645498781c6) (w 0x176c213498b851e 0x188c49845db8956 0x6dc1704993926e 0xc9c19688849403))))) (q (q (q (q (w 0x25d64ba86c8910b 0xec253ec49b0ac9 0x137c50f8aa7898e 0x1b045dc8ba095cf) (w 0x17ec40187dd13f6 0x4743d44b379316 0x2bfc3254bb98242 0x1bc248820115ff)) (q (w 0x1f842c04bc3851a 0xb4c3318bc58ec2 0x303e2fd81a712b2 0x249a608c1091181) (w 0x303a493c28b064e 0xb724acc9590cce 0x2bec1608c0f8072 0x91c135823315f7))) (q (q (w 0x9ae33e83a5073e 0x1c440d48789077d 0x123424285810afe 0x192c33186a30a1e) (w 0x27ec4038ba10d82 0xe243be87810fba 0x1ae233ec28b0bf6 0x1f744fd85810cc6)) (q (w 0x32de246840c9917 0x186a3e7c7cf0819 0x1b3416e845d04a6 0x32e633886770d96) (w 0x1b44366824d14fd 0x7340e98af6849b 0x9ae1a4826a94ff 0x2bee1608afb05bd)))) (q (q (q (w 0xa6615182990465 0xe6a151c1030df5 0x7442cf4cbb86b2 0x10b265ec5710c46) (w 0x13ca65fc4850916 0x3540a04cc18cf6 0x33160e88c749987 0xe22663c6d30c91)) (q (w 0x17ac3234cc98516 0x63c0fd4ccb8bd2 0x1c944054ccd8322 0x331e4058cc6999f) (w 0x46e08d80050e31 0x1c660d485fd15e9 0x40c57ac2bd05dd 0x334e22d80a099a3))) (q (q (w 0xd9466ac3711155 0x336607c84d899af 0x7442d14cdb8a6e 0x337e1f4842099bb) (w 0x28e2670c3711181 0x3ec26c4ce38a66 0x339e2a488c099cb 0x15c4674c6230b39)) (q (w 0x4c00b87b099d7 0x199c1764ced801a 0x33c60e782f099df 0x23a2679c5f90c89) (w 0x33d60c781950b02 0xbba151c10d0545 0x17ec2bf4cf78212 0xebc4bd899119f3)))))) (q (q (q (q (q (w 0x1aec4f14cfb8752 0x2e8267ec5e90bde 0x1dd419b4cff8d42 0xe861ac83a0866f) (w 0x137422d803707a5 0x1ae23bac0f902de 0x130c66c4d018bde 0x190e321855a9a07)) (q (w 0x1ae2682c0cd09b5 0x1a342764d078d42 0x341e2fd8d069a13 0x1b525f6c12917d9) (w 0x1d5a685c25f04c2 0x161a149c2930dfe 0x8ec3054d0d804e 0xefc381878e8c17))) (q (q (w 0x34461d480271a1f 0x1602689c0ff158d 0x4244614d158bda 0x346612f82ec9a2f) (w 0x7f2680c5e91a01 0x168a68dc191031e 0x97463a404b8096 0x1240254d1d84c2)) (q (w 0x347e2b8857e8097 0x3432690c07503f9 0x1d543fb4d0d8352 0x1372305c5e90c16) (w 0x1d42054d238986 0x34562f48d149a4b 0x349e30382390d75 0x1aea694c35f0705)))) (q (q (q (w 0xf41d84d2b968e 0x34be03a81409a5b 0x2dba698c6150385 0x940fe4b6f80c6) (w 0x5c00987aa9a67 0x1a41004d35801a 0x1c8c09d4d378352 0x34ee34889f09a73)) (q (w 0x34f6390874503fd 0x34fe0a08b6d0401 0x2fc61a4890317e1 0x33b2696c1971a59) (w 0xf542774ced92ce 0x350e35486d49a83 0x14ea6a2c10905e1 0xeca6a3c4db08ae))) (q (q (w 0xdac45b4d49802e 0x1d2c3fa86089a97 0x1ffe3ff86309a9b 0x1d4a694c31d1a51) (w 0x16ba6a7c27d0506 0x1f526a8c63503d6 0x26bc00b800d0026 0xe1c56d81fe9aa7)) (q (w 0x355e0e583611aab 0x2fb63488bed09e1 0xb0c0748b591921 0x4a42794c91941e) (w 0xe0a6acc69107da 0x1dfc1c14d5b8f0a 0x2dc40a04d5d8e3e 0x357e3f381fe96e3))))) (q (q (q (q (w 0x10226b0c67b09ad 0x2d540fe4d63877a 0x35962b881d10b06 0x7f26b3c5331219) (w 0x2d9c1794d6983a2 0x1ae455e857e96cf 0x168a6b5c605088a 0x7442b88cc508da)) (q (w 0x4fc4fb86f688db 0x128c48649f78212 0xc3c5ab4d6d892e 0x49c40a83b30d66) (w 0x13c427686850252 0x1a2453484c30dae 0x35c62bb8d6f857e 0xc3e359830f15f5))) (q (q (w 0x136426d845707a5 0x35d600480e91ae7 0x1b2a568cad11629 0x35d40954d778d5e) (w 0x130c27884ed00ba 0x35ee0998d798d12 0x35c665985c11ae1 0x8a4117837905ed)) (q (w 0x17d46b74d7d8332 0xafc3448d7d1ae2 0x35c62a488c29adf 0x70a6becc230281) (w 0x1a6a6bfcb3b16ae 0x1740954d818b82 0x35ea6c1c4f109da 0x10226b7cce71ade)))) (q (q (q (w 0x2f846bf4d7b8772 0xf4a63bccab18ee 0x1b5c5344d85801a 0x136c22b8d849b0f) (w 0xb9c6bc4d8989b2 0x1dc43f84d798266 0x2c6a6c6c2ed1b17 0xe0a58dc513065a)) (q (w 0x14fc3a54b27964e 0x9f46ab4d8f8a8e 0x151c29f87a69aaf 0x1bf637e873e9b23) (w 0x168a6c9c0fb1b11 0x357e2b881d11abe 0x36563b78723026d 0x1a143d688151b25))) (q (q (w 0x177c2d3812907e2 0x32cc6ba84f109da 0x267c46f86890986 0x1d440ac943057e) (w 0x2cfc45f4d9383ee 0x3fc09f87210f3a 0x130c27684f107aa 0x2db409f4d978d12)) (q (w 0x365e2a48d9696db 0x35bc6c981f7102a 0x3ec584481599ce 0x339c6bc88149adf) (w 0x35e638f8136902b 0xa96152829b0465 0x364e0cd819705b9 0x20546ccc6e514d1))))))) (q (q (q (q (q (q (w 0x12446294d9b99ce 0xe5405a88471926 0x142417284b3072e 0x34b41e780370066) (w 0x1c3c07d84db14f6 0x155c4d089a50f5a 0x12ce2618d750db6 0x12cc649c0751b2d)) (q (w 0x13b42ef83f707e2 0x1a240fb84c31966 0x12ce6cd8ce7102a 0x29a240ac68305bd) (w 0x62259cce70966 0x35226cbc0f901f6 0x1f226a4c3e707da 0x366e4ee80170026))) (q (q (w 0x36763bd89f505dd 0x283a6cfc3830cce 0x2d2c1c44da18986 0x368e19586031697) (w 0x13ba6d2ca210711 0x1e42134da787d6 0x365e0748d969b53 0xecc0cd8b130881)) (q (w 0x9cc0f84b13876e 0x109a6d5c5b30b5a 0x12da6d6c079095e 0x21f2542c427150a) (w 0x17d42bb4daf8a92 0x109c019841e8aef 0x36ce2a488a89b63 0x13b26dac1d11765)))) (q (q (q (w 0x3a426d4db78986 0xfb42078b131b73 0x1bbc6718db707ce 0x1a2434d85d70aae) (w 0x3552589cda10986 0x2c4c6734dbb83a2 0x2ac45fc4b138966 0xb7a275c2e709d6)) (q (w 0x36e41d94ab1981e 0x368426183ed081e 0x303e07f82f297f3 0x4aa6dec549117d) (w 0x13b402e8bf9002a 0xe1a6dfc4c3158e 0x1a6251fc6a1147e 0x2c4e67386891626))) (q (q (w 0x8bc6e0c4ff0d65 0x130c2078bf909ae 0x130c15f868509da 0x31d40fc8646881f) (w 0x36ca5fcc8070b02 0x13ba207c577081e 0x37161f68dc38252 0x103a6e3c4cb0769)) (q (w 0x1a6c2e386990db6 0x12cc67386891626 0xb9c0998dbe881f 0x12cc20786890d36) (w 0x4bc584440f99ce 0x12ce2a488b2825f 0x1bbc34c440f881e 0x36fe3f5877e9627))))) (q (q (q (q (w 0x3726633868305c5 0xe1a6e5c6d70d39 0xa2c1b28cbd1b7e 0x373608488b29b7f) (w 0x1b2c5588d3105b9 0x1a62698c6710cee 0x3e463e4dcf8db6 0x34741c34c7d8d36)) (q (w 0x374e1b188c09ba3 0x37561dd86050afd 0xf926ebc45907a5 0x3766206840700ca) (w 0xbc26edc04d07c5 0x1d3c38082a303ae 0x11942ce4ddd8ea6 0x101c4b7446988d2))) (q (q (w 0xbda6efc3ab0752 0x4245ba4de183be 0x16b45c385ae96eb 0x379619386ba9bc7) (w 0x16a62d4847707f5 0x147405f800d0765 0x17426b84db0a52 0x37a618986b29bcf)) (q (w 0x1a726f5c3c70385 0x37be2eb8ded8dca 0x2c4059802d0141 0x37c607f82f4805b) (w 0x15aa6f9c0f10299 0x1a845094df5892a 0x1d344174df78c46 0x37ee36c86989bf3)))) (q (q (q (w 0x2a962fd86a11549 0x37f604380ef0299 0x37ea6ffc56109bd 0x14ac26f4e018d16) (w 0x381630686c89c07 0x3192703c58912e9 0x1a0c6284c658d1e 0x306660c80331c13)) (q (w 0x1e6a705c125028d 0x14c626479b87b2 0xbec0298148989b 0x383e09284f09c1b) (w 0x2ee2708c0810299 0x1b5c34c4bb98102 0x49454f84f29c27 0x385e03e83b49c2b))) (q (q (w 0x1a2470cc4cb09e1 0x18941eb859c9c37 0x19245a6855a87af 0x34c66988cb8969b) (w 0x387601e858d0385 0x53270fcabd0d81 0xb92710c14700a2 0xcc01e814d072e)) (q (w 0x37ae1e48dea9c47 0xb84712cb590385 0x18440de85929c4f 0x38ae2ba85929c53) (w 0x1642716c5cb0d2d 0x17e4717c5bb0aea 0x37ae6f584de9c63 0x38ce07d80e90f51)))))) (q (q (q (q (q (w 0xafc3458c951955 0x38d65348910992b 0x191a71bc05b03e5 0x15d46f14e3984f6) (w 0x1a5a71dc6870b76 0x38fe3438e3d8b76 0x33e2720c6db14d1 0x28a42d14cf98ae2)) (q (w 0x295e52b86449c87 0x3872722c4c309ad 0x15244524e4796b2 0x392e1e384d69c93) (w 0x2f423cdc0710f35 0x102a5e8c7b31536 0x2f0436a4e4d8f2e 0x1a2c0948c769c9f))) (q (q (w 0x394e2b885809ca3 0x39560c8819305d9 0x1a1272bc11109d1 0x1b9c2b44e598aea) (w 0x135c01d84d89cb7 0xb7c1618d2c9cbb 0x35c09d4e5f85ca 0xe0459a86d49cc3)) (q (w 0x20343be882f103a 0xeb415a83270e9a 0x2cd61b286a1075e 0x137a731c4ab0ac9) (w 0x552732c0f70792 0x1a34279415582f2 0xebc1d483549ccf 0x39ae12981c09cd3)))) (q (q (q (w 0x552736c34f0da1 0x2440a4814d018a 0x13f634684fc82ab 0xb92737c34f0d99) (w 0xf1c26d4e718372 0x39d629b86ce9ce7 0x1f9273bc49d0ad5 0x19d426d4e799682)) (q (w 0x395c501813a9cf7 0x61c0a34a038222 0x39fe34484f09cfb 0x1cb616a872d02b9) (w 0x3a06406875b05a9 0x33da741c53314f5 0x14dc53d4cf7856a 0x3a1e2e38b249d0b))) (q (q (w 0x3a2626c845709b5 0x5326a3cd4709b1 0x1f842c14e8b8066 0x9ec10a4e8d8ec2) (w 0x22b2747c1c9033e 0xe0a748c9770a92 0xa241c34e939b3a 0x3a5e29685689d2b)) (q (w 0x188c4ff8bc10b39 0x1a6274cc3af0756 0x15444564e9b8dc6 0x33ec65687e49d3b) (w 0x3a861b88cf69d3f 0x13c2751c52909bd 0x1a24752c4ed00ba 0xfcc2774ea78986))))) (q (q (q (q (w 0x3aa63448bda87e7 0x164a755c68917d5 0x27cc3224ead8c1a 0x1f7467d49f38afe) (w 0xa2c74f4eaf8f6a 0x1a6c61f85c91216 0x3ac634386989d3f 0x380c33a85890d29)) (q (w 0x184c1e94eb3940e 0x3a744b94eb58c1a 0xd2465a8c7a9d6f 0x1fc43b88acc9d73) (w 0x3af615a82d49d77 0x338a75fc07b0431 0x3b45404ec18986 0x10a2762c4c31d87))) (q (q (w 0x140426c4ec7892e 0x10920aac1550a06 0x19ec752450387de 0x317c3684ec98ce2) (w 0x3b2e0c3856898bf 0x25c64f68a4512e1 0x1362766c32d0705 0xf1c26f4ecf8a5a)) (q (w 0xb0c26580ca9da3 0x1362769c11f01c2 0x9c41d14ed5898e 0x18346bb4ed78426) (w 0xfce09183f29aef 0x39ca76cc2590c39 0x1b8453c4edb898e 0xfc42618d089dbb)))) (q (q (q (w 0x3b7e33d86c89a13 0x3b86228845509ae 0x2cb274cce991311 0xd941774b2d8656) (w 0x444772c2b51dc7 0x26345348eb69dcf 0x3bae12b861c9dd3 0x3a664c886a11d31)) (q (w 0x3a644bf86871d3d 0x1b9c4c4895706ca 0x24fc77486d90dc6 0x1324752493f931a) (w 0x3a7e07183a69d33 0x1a52774c5d91311 0x1a6a776c6e30bb2 0x1e7c6ef4eef8b92))) (q (q (w 0x3b826efc59d0fde 0xa2c3244ee188a6 0x3bce2a189769de3 0x302277ac32705a5) (w 0x132c27e4ef78d12 0x3be63448db689fb 0xebc1d586231bbd 0x3bee3448eee9bbf)) (q (w 0x32ca74fc0f11d3d 0x1b5c5234efd8bba 0x24fe49f8e909dff 0x2852748c0ed14f5) (w 0xf1c20f4f01856a 0xf9c24b85cd1e07 0x17860fb85e09e0b 0x3c1e03d8085074d))))))))) (q (q (q (q (q (q (q (q (w 0x10e4784c3fb09d9 0x29ea785ce890a76 0xf1c7224f0d81e6 0x132626484f09e1f) (w 0x3c463488125158d 0x3c1a789c67f0b21 0x24fc09286911c32 0x165473585909c33)) (q (w 0x3b6a783c67f1cd7 0x1f40a54f1581c6 0x3bca78cc1211e2f 0x383278dc93f1c02) (w 0xa2c1c24e0d8242 0x3bce0c28ef2870b 0x1a5a530c6dd14c1 0x12346ef4f1d8dae))) (q (q (w 0x136c7538e9e9e3f 0x242a790ceb70986 0x25ec7348cfb1dd2 0x3c8e29584d69dd3) (w 0x522790cf211319 0x25a792c0330076 0x51c20881851c32 0x3c941d38be90292)) (q (w 0x386649f8f21024a 0x1a4402980551c29 0x351c70c8eb69e4f 0x1364065850102c6) (w 0x3a7c16384c7028e 0x3c841e8893f074e 0xa2c1ac8cac8197 0x102448582f50f42)))) (q (q (q (w 0x524030807b00a6 0x58e49f83a90756 0x3a744b9869109e1 0x24fc065816309a6) (w 0x3c841e3896f0d6a 0x1b9c78f89768197 0x1a2c61f869912fe 0x24fc79083c712de)) (q (w 0x32e0658957131a 0xe9c74f84c71d11 0x25fc2e381ef07a6 0xebc1d581c90b46) (w 0x20320b1cf21127e 0x58c17d82b30d42 0x1a6c67d87db1536 0xeb4792898d0d16))) (q (q (w 0x1ad4790893f075e 0x2b5c16d40cb8196 0x1e642048b4100c2 0x3ba441d896f0fca) (w 0x2634345869b0bae 0x24fc1d483ab034e 0x15e406589890d6a 0x1a2c2ec869a82c7)) (q (w 0x242c656c98d15af 0x32c4c4893f02c6 0xf465681c282c7 0xafc0798c1f16b2) (w 0x3c8449f8163124a 0x58e2bc80cb1312 0x32b634586e50d31 0x292c5414e19931a))))) (q (q (q (q (w 0x24fc193832d124a 0x38644ab4a83862e 0x262449f81631506 0x172c34d41638196) (w 0x25ec4c68a838d16 0x24fc065898902c6 0x58e3488ac68197 0x25dc2a18973127e)) (q (w 0x263406589911c02 0x3abc27440cb927e 0xeac56b89891e36 0x4944b980ff075a) (w 0x2364065894107a2 0xeb64c6893f1e42 0x102477980731085 0x242c73487e30f3e))) (q (q (w 0x2c240a68925075a 0xcc1e4897b12de 0x25cc6968e9f07a2 0x494090811d1282) (w 0xea446c83ab0196 0x3c72065cf21127e 0x1a2c5fa43ad8b82 0x6e407082e08fc7)) (q (w 0x2496048814a9087 0x25061d783ab19d1 0x70256bc73b03b9 0x6e45844ce984a2) (w 0x3a7604184209c33 0x13bc27883f71b8d 0xb0416e4dc78d1a 0xa545274e9f8372)))) (q (q (q (w 0x113c27b842c949f 0xdb41b78a669d5f 0x93c01e81c09d6f 0x3e41704ee98b22) (w 0x5c4044ef3857e 0x3c6e43a800d0026 0x3c7e24a84a10025 0x3c8606b85371135)) (q (w 0x366e4ee800d1b35 0x1aec01287031d5d 0x3ca616986bd05aa 0x136a433c86705a9) (w 0x2b0a795c67501c6 0x1af2561c6a10666 0x14a451c4f2d8662 0x46467881ae9473))) (q (q (w 0x1d4c3a787010e6a 0x3cc62fd85809e5f 0x1cfc4fa8b751141 0x175c47c828b199a) (w 0x64c77a4f338322 0x15244504ef5831e 0x3cde2a188e09e6b 0x1b9c79acf3511c9)) (q (w 0x3cee3458c8e9e73 0x23b279ecb330819 0x15444504f3f987e 0x23927a1c8e11e83) (w 0x15444704f458a92 0xe1c56d8ccc9e8f 0xcb443f4f498516 0x3d3660b88f89e97)))))) (q (q (q (q (q (w 0x29a46fd86e31202 0x23a4462840f11ca 0x49c3c98c71036e 0x2c240c888e10252) (w 0xafc16f83170d16 0x3d463458dce9e9f 0x4fc06680ff1e75 0x1d1468d4f3b8282)) (q (w 0x2fc3c94f538e42 0x3d1a7aacb5705be 0x3bc6384f478252 0x3d267a488f89eaf) (w 0x1a2c4508dfb1e89 0x1e4c0948f429e8b 0x2d5c15f82df017e 0x3d6631188ec9e87))) (q (q (w 0x2fc7adc0fb0f25 0x35766ae813a9ebb 0x21fc19680cd01fe 0xd647a2890101f2) (w 0x3d7e05f8f5b192a 0x3d360c886e31e99 0x2f347b0c7e70b3d 0x2fd446288dd0516)) (q (w 0x3d3431188e91c32 0x240434581950322 0xafc16f83171e8a 0x3cfe79f86e311f2) (w 0x17ec5d08abd19e9 0x23e43508f3f11d2 0xc5c7a289010dc6 0x1a2c34c82bf05be)))) (q (q (q (w 0x23945348f369e7f 0x23e279bcf5f1e7e 0x175c47488c50cfa 0x23c446a85d10bba) (w 0x23c62ec86ee91ab 0x3d8e03a8b6d1a35 0x23c61be88f1118a 0x3cea7b2c0ff1ec5)) (q (w 0x1dfc10c871f00c2 0xd641858383150e 0x1a2c15f88f305ee 0x2daa185c31706fa) (w 0x79c3c98a490aee 0x6dc185805b03be 0x6347b288c51c32 0x3cfc79b88f10d16))) (q (q (w 0x3fc7af8b0905be 0x1a6a185c2bf1e8a 0x239418588dd11aa 0x3d7c16f83171e7e) (w 0x3d14480868b057e 0x4be270812e8617 0x29742e88f6311b9 0x3fc0998f4f025e)) (q (w 0x2d240f588ed03ee 0x63418588d111e6 0x16c7aa805b1eba 0x3d1c3c9412f857e) (w 0x22845ab82df017e 0x4bc17b83771692 0x1a2c15f88f3031a 0x3782097c30b11a2))))) (q (q (q (q (w 0x23147a18b4906ee 0x63418588d1025e 0x4be34582bf11e6 0x32ac1a880e9175d) (w 0x63463988f31692 0x1a2c15f812f1e8a 0x2ebc17d81e51eb6 0x3d145a482bf06a2)) (q (w 0x4bc639818d1956 0x502185c8f30d16 0x23a2478c0751ea6 0x174434c88e51e9a) (w 0x23c446e48d591aa 0x7bc476869b11aa 0x231407480fb0f26 0x23445d780cd0616))) (q (q (w 0x63418b8b4906a2 0x31cc7a2890111e6 0x32ac34582bf05f6 0x3d2c1c1430b825e) (w 0x346c3a2878101f2 0x175c7a448d580ea 0x81c46288d511ba 0xb7c16e82fb0d36)) (q (w 0x24041ac82bf0616 0x4bc655868b1e8a 0x4bc79c88d0825f 0xc2e53488e0825f) (w 0x4be09788a10aa2 0x6540c883d90b45 0x33345aa8cf491ab 0x2314474828b0bf6)))) (q (q (q (w 0x32aa478c5c90b76 0x1fb40928833167a 0x188c7a0859f11c2 0x1b8c47c88f111da) (w 0x1a6c5f9869911a2 0x216434581950322 0x3d1448086a1025e 0x12e41dc8c50825f)) (q (w 0x64c3ee874d0b06 0x3cd2524c195031e 0x2af435c412f825e 0x2a1e47485fb19ea) (w 0x167a59ec12509e5 0x2dae4768b558c46 0x2ebe60f858d18a1 0x34860c781911a41))) (q (q (w 0x29b2500c0fb1401 0x4bc47e4a6d8252 0x378615f8a00825f 0x5020f5c1eb180d) (w 0x3c9c0a54c0780de 0x3c9e1458ccc9c33 0x23e279ac52b1e19 0x235431188dd0bae)) (q (w 0x3cde0ca81910b3e 0x1b640c685d91809 0xd2456688d0831b 0x1fc43b8818d18f6) (w 0x1a7434388ed1e6e 0x64c0c886d91bf6 0x233479a88e111e6 0x14ac364418d825e))))))) (q (q (q (q (q (q (w 0x31ee34182e0980b 0x1b2a450c1171141 0x23f279dc52f0c36 0x1b6447e418d831a) (w 0xbc408888e09e7f 0x23f479f869c9e87 0x3ae479988d09e8b 0x3d1447e8f3f11e6)) (q (w 0x4bc466818d10b2 0x27d45348f4291e7 0x237403a81fd0e7e 0x63c0c9819111e6) (w 0x63442c812f119a 0x2f520c6c8fd1e7e 0x1fa43ee85830772 0x23a447688e1191a))) (q (q (w 0x174c2e48a6911ba 0x3d140c688c50bba 0x63c0c88f3f11fa 0x174c34e418d832a) (w 0x2f562a188e491e7 0x23b2185c30b031a 0x22841784eb99e6e 0x3cce2618e729143)) (q (w 0x23f279bc67f15bd 0x3c9c462430b8616 0x3cfe36d88fc9e4f 0x188c47e86d711f1) (w 0x2b343b687ed0b3e 0x23440ca81930322 0x1db472a4f3f9e7e 0x3bec4624f4386ca)))) (q (q (q (w 0x237424686490516 0x201c2a188e11812 0x1a1c0c688e51e86 0x1b6c46886d711f2) (w 0x63609788cd0616 0xd940c9819116b5 0x33d4320812f119a 0x1b5c47c86db11a2)) (q (w 0x6343108e3b0616 0x1f943b88e54831b 0x1b6c4688365031a 0x636185812f119a) (w 0x23f2260c7150981 0x233479f88ed031a 0x23e20c6c30b025e 0x1b52185c5c111e2))) (q (q (w 0x23c61b287158ed6 0x64c0c886a1159a 0x634480812f119a 0x103c524885896b7) (w 0x17642e588c511d2 0x138434c869b0dde 0x63448086a10d12 0x2b343b4837d0aae)) (q (w 0x6440c9812f119a 0xc2c7ac88f89493 0x2394534869b0dc6 0x6344808b5b1492) (w 0x3d8468d4a498d12 0x231447680750c46 0x6540c885d30b76 0x29ec07c887e96b7))))) (q (q (q (q (w 0x63448085090a26 0xb0c75387929df7 0x3cc6288baf1c46 0x3bec5438b5b10b2) (w 0x63448086a10986 0x1a6437288f90d36 0x2d6e52488d10d12 0x23742e88efb150d)) (q (w 0x1a6c37288f916b6 0x63448086a10d32 0x2d6e52488d10d12 0x23445ad8bcf11c9) (w 0x3ae434e4a499492 0x2d6e54d86990d0e 0x17ec5ad87db0b01 0x22825adc195031e))) (q (q (w 0x237446a87f10ee2 0x6442dd85d111da 0x29244708bfd0326 0x23a2450c12f119a) (w 0x63448088a116b6 0x22863738a4911c2 0x9ec42c81870745 0x346c666835900ea)) (q (w 0x1fc43b887491caa 0x2ff42ec88d5118a 0x32d45ef88dd11da 0x233437388a111f2) (w 0x228652488e1025e 0x23340c981911599 0x235645088d1025e 0x23b2185c30b1d71)))) (q (q (q (w 0x1b8c47c8623144a 0x1a841b286d50d3a 0x1dc43f688350616 0x228446888d50eda) (w 0x634480812f119a 0x307a097ca4911c2 0x2d520c6c69b0cee 0x2f52185c1950322)) (q (w 0x4be52488e1025e 0x23f2450c5130ab5 0x3cc3e3412f825e 0x3242524c18711ab) (w 0x17ec67a4b55898e 0xce474f4b5b91d2 0x2f5623b83f8975f 0x17ec47c4c918b5e))) (q (q (w 0x174c2ec88e919ea 0x4bc77a88c899eb 0x164272aca891a37 0xc2c4764eb988aa) (w 0x36063438d808617 0x186a54cc3171531 0x1b3277dc45f04b2 0x348446e4f3f8a62)) (q (w 0x2ede0668bb69e87 0xe0a7a2cb410fe1 0x1a3c0f54f4786d6 0x1e4c6ac8f4283d7) (w 0x397407680e710b2 0x21fc58a850914f6 0x1d0457188cd1052 0x39543508acf1682)))))) (q (q (q (q (q (w 0x240447283271dea 0x64c0c886d70dc6 0x3d0447084c3031e 0x168a3c9c12f1192) (w 0x1f840fe85830806 0x1d6c3b08a9b0e8a 0x23360ca818f0322 0xc940668a8110fd)) (q (w 0x3bd416982d71202 0x23a446e88ed119a 0x32bc2e585d70b82 0x23240c781930f26) (w 0x3d0447084c3025e 0x23362ec8cb28f27 0x3d044708793118a 0x34161dc8d048f27))) (q (q (w 0x23843c98d9911a1 0x3cf469047939e82 0x2a1a77ac48d00ea 0x3bd446e85d10d42) (w 0x14dc296890111ca 0x136443f83b90a12 0x232406680d709b6 0x130c3c988f9025e)) (q (w 0x2a1e16b8f4111c2 0x32ca663ccc7070d 0x23840c78193150e 0x2a1e09788c91e82) (w 0x23447a08e4111c1 0x3bd63c988f90516 0xf1c21283eb0615 0x3bd44808b5b0ba2)))) (q (q (q (w 0x7f4690806111ba 0x23e40c78191199a 0x2a6c7a088e10f26 0x1d843f087450eb6) (w 0x32cc470430b950e 0x2c844724a879e82 0xee426b8f230a12 0x1f4c67a85831202)) (q (w 0x167c3f487ef0fba 0x23a446e88ed0c46 0x2a1c2e985dd0b92 0x63c0c8830b118a) (w 0x130c3c988f9032a 0x160a185cf4111c2 0x2d043ee82d91a0a 0xc942cf87f10fd2))) (q (q (w 0x23a447688d10c46 0x29a42e985c90db6 0x6540c781930322 0x1e4c47c812f1192) (w 0x23842618ec310fe 0x63e18588591e82 0x23a454d85bb16d5 0xc946668ad50e7e)) (q (w 0x23146e788d10516 0x644761887f031e 0x4bc46481950326 0x130c3c988f90d12) (w 0xc2c42c8f4111c2 0x4bc68d8900825f 0x1f8467a8f26831f 0x39543a0818f0ec2))))) (q (q (q (q (w 0x4bc480879311f2 0x234479c8a68825f 0x1a6c7a088e1025e 0x4be7a088e10d12) (w 0x13f20c7c0850299 0x130c5064191823e 0x184c25286608327 0xc2e2978c5e832b)) (q (w 0x33427ec4c31935 0x1e4e22d83d28cc3 0x216613d83170749 0x2192097c12f11f9) (w 0xebc2b940cb8196 0x117e22f8ed88ae7 0x378a432c4c31cfd 0x1a1c72c487f8d0e))) (q (q (w 0x23263488a6c918b 0x2d52468c5e91d5d 0x1a4470a48dd802a 0x239636c869c91c3) (w 0x35aa474c0f315cd 0xec71148ed888e 0x23f614a8ed691f3 0x368a480c68f186d)) (q (w 0x2fcc7284a6d850e 0x16c433985b4950f 0x16d616188428b63 0x31da421c4c71ae9) (w 0x1fc4c74ad58d16 0x15c41aa4ae7923a 0x2fbc579886896ab 0x2dc0258af695e7)))) (q (q (q (w 0xb5c169825f0602 0x2d0458782f103f6 0x74415a87710e92 0x8e4169425f825e) (w 0x1d245a0825f03f6 0x7ea12fc1d1056a 0x74468e82670dfa 0x2dc38046fd998a)) (q (w 0x160c17880270096 0x2a243ee89f505ae 0x24fc15a87410e7e 0x7440d3857105ce) (w 0x7c16b4027825e 0x24fc15a8b4104be 0x11341df404b85ce 0x160c2c080210806))) (q (q (w 0x9c0fe804b0fca 0x7442d187530f16 0x69c15a86fd0ae2 0x9e0978cc50bd6) (w 0x97e35584bf0cdd 0x11343d38773077d 0x12fc12f8d0e897f 0x100c226823b004e)) (q (w 0x12c3f285830b02 0x17ac23682e7127e 0x7f402381fb198a 0x4bc2b881d10b46) (w 0x97e0d682d68097 0x100e0e9806303f9 0x2572236c4590da1 0x11fc20544bf94d2)))))))) (q (q (q (q (q (q (q (w 0x32343f7879f0aca 0x1aae03a83d903a2 0x14ac3558a6f1279 0x1bf6597895e8d57) (w 0x172c25f89610d56 0x256c2e089630dae 0x218c2ec89090bae 0x31447238c1e897f)) (q (w 0x3cc34c86750cee 0x1b5c2ec84bf0d57 0x15b225fc6d70d3a 0x4142744773895a) (w 0x1fbe1ec879f897a 0x84a57bce8d05ad 0xc0c1764b5b8ba6 0x2d142cf43038602))) (q (q (w 0xf42c683d2968b 0x3cc6288e890b1b 0x236c03d83b496d7 0x30de0cb86830062) (w 0x15c462fc3d90b39 0x3336088813c98ef 0x344267ac9c91a69 0x4bc0a0813f016e)) (q (w 0x343e1ec84e89a0b 0x19a41dd85fd0afd 0x32346c582f09a37 0x348653a84d89a3b) (w 0xbc2641cc830711 0x6c269ac115057a 0x3bc70841b1846e 0x47c07081469ad7)))) (q (q (q (w 0x3cc7128c1e9aeb 0x378e0c3814c9b47 0x8445a481e31e15 0x351c1c9843f18f2) (w 0x2c0a68e5d0292 0xafc33b8085000e 0x6dc17283470692 0x28043418a0f01e6)) (q (w 0xec429d84dc9c23 0x22ca70ac431087a 0x3852711c5490a86 0x30de0cb80f3186e) (w 0x210a712c1e10421 0x38843e3880f0b6a 0x15444d34e4781e6 0x16d442181551da6))) (q (q (w 0x2daa0aac8b501e6 0x84434c8a2d0cea 0x39461c983970432 0x1a0c40d8a7716d5) (w 0x394416f82e50cee 0x524091805b1382 0x391c0aa880f00f6 0x55670880f3137a)) (q (w 0x230440dc5451365 0x29dc0a4812316d7 0x136c1e983b10122 0x19dc34182c31d12) (w 0x3cc73882df1b26 0x387e70f8e529c8f 0x83c0a68e5119cd 0x55472380f3040e))))) (q (q (q (q (w 0x3afc61b42079c22 0xd1c1a48e110432 0x82c0a64c378372 0x2444214e518726) (w 0x39440dc8219186e 0xff45424c3781e6 0x78c6a3865b0872 0x131c421811f04e6)) (q (w 0x1a744f0898f0466 0x5240c1839700b6 0x394461b8205029a 0x3cc0cb81b9040e) (w 0xd1c19c8349068a 0x81670881551c8e 0x1ec5278e250465 0xb0c6a38e15087e))) (q (q (w 0x814170819b0d06 0xd141a48339068e 0x55470880f31c8e 0x267c14c884682ab) (w 0x204a102c48d0922 0x213c009800d002e 0x9ce3ee8820840f 0xd9415a8d9d0701)) (q (w 0x3a44c28842950b 0x16c02f84ee930b 0x14402a84ee986f 0x11342ff8a669a8f) (w 0x367609785830b02 0x384634683eb17cd 0x38561b8811705e5 0x299a712c3c91d39)))) (q (q (q (w 0x391e097854b0a9e 0x32643cc871051 0x4fa728c4a7093a 0x1a2478e4e558216) (w 0x304e0978c129cb3 0x222a601c12f1805 0x4bc53f488b825e 0x1c66097871894ff)) (q (w 0x1237ac12f0de9 0x4bc37c4005825e 0x1c0e09787028df3 0x1c0237dc12f0df5) (w 0x4bc3a94701825e 0x1d5609787548ea7 0x1bfa3a7c12f0e9d 0x4bc38446ff825e))) (q (q (w 0x87e097821e8e13 0x299a08dc12f0235 0x4bc6a74a67825e 0xa4e09782929a9f) (w 0x182a688c12f1a21 0x4bc151460b825e 0x37760978ddc8547 0x219a738c12f1d6d)) (q (w 0x4bc7944867825e 0x4be0978f2e9cff 0x2972746c0e70f51 0x3b1444a4e9d8ba6) (w 0x299c1dd857e9d5f 0x18a431689d49d6f 0x1c0439e81da9d7f 0x3b5e1ee85a28e7b)))))) (q (q (q (q (q (w 0x297276cc48d1329 0x69c4884ef58b92 0x24410d4f0b9352 0x22c1084f278bba) (w 0x356e6ad88349e53 0x1cda797c15902d9 0x52a39bc1af0e02 0x1cec0ec4f398116)) (q (w 0x123432441d98e9e 0x34009880e9e7b 0x10b27a0c9bd002e 0xcec5fd4f438e06) (w 0x2fee335859e8677 0x3d263b88a9b05e2 0xdbc38ac715161d 0x13c27a5c1d50c5e))) (q (q (w 0x3d362658691024e 0xb5a236c45708d9 0x20dc4344f4f834e 0x1ef428b483790ee) (w 0xfec27747118e22 0x9439b47bd9b8e 0x191239bc2d305aa 0x14f43d3446788ce)) (q (w 0x9843184f538a82 0x27b652289ec8c63 0x137a7aac36305de 0x30b27acc3c901e2) (w 0x4441774c2d8392 0x17dc3654f5b856a 0x30b45e64f5d8be2 0x30b62fa85f31a4a)))) (q (q (q (w 0x38227afc1a70401 0x3cc71082df1cbe 0x16bc02f85ac9c13 0x52c05f814c9ec3) (w 0x3d963b381fe9ec7 0x8c411682e706f5 0x47409087789ecf 0x3dae537894e9ed3)) (q (w 0xe3e1c789e11ece 0x2d927b3c1d1161d 0x1a844ff4b6583a2 0x3dbe2a488bc9edb) (w 0x354a7b8c6231549 0x15346014f7394d2 0x17442c94c038daa 0x7ec5e6819f133e))) (q (q (w 0x1a727bac5f50be2 0x3de63728f778b96 0x48c3bc4f7b93c2 0x1a127becf630296) (w 0x3c42698f690592 0x5347b1814b01e6 0x27847ba869310ea 0x67c03085930b2e)) (q (w 0x8c42fb81fb03fe 0xb2648c85f50be2 0x21d40a680f11ed1 0x18448c899f00ea) (w 0x7444a782f5078e 0x27827b1c1c91232 0xe47b44f7f8ba2 0x267c03a8875029a))))) (q (q (q (q (w 0x3d8c2c885971efe 0xbd42fa85f100c2 0x72448c81d1129e 0x3da67b78f409ec7) (w 0x10ec21a85e30dce 0x165c1e3859b087e 0x3d8c100819f0b26 0x17d42f8827b0592)) (q (w 0x24644e48f7b071e 0x1a245fa42c98732 0x150c6a982050733 0x1b9c7a086230c92) (w 0xb243a4880b13c2 0x10d411888f704f6 0x3dec4ee843f0876 0x130c78442059392))) (q (q (w 0x1692164c6891d4e 0x180c53345e39a82 0x3c262e8869c91ef 0x188c2d287e71ee9) (w 0xf646098f6a9ec7 0x29a44d78f09133e 0x24644c185e704f6 0x3dec4ee89e1040a)) (q (w 0x19ac62f4f6b9392 0x17dc2f88c049eeb 0x3dee2a18f40980b 0x3dfe21f843b086a) (w 0x27947b98f81980a 0x10fc21d84351ed6 0xbda102c9e1040a 0x3c47be4f6b83e6)))) (q (q (q (w 0xf546754f73829a 0xdb412180269f07 0x2a2415a8f6705a6 0x160439f8a9b13ea) (w 0x15c40d387410fba 0xbdc71b82f89f0b 0x1b9c2a48f409c6f 0x10fc6a988bd14d2)) (q (w 0x3e1e4f084350876 0x1b6c4ee8c0d13c9 0xafc7b54f898dca 0x1a727b5c68b192a) (w 0x7447c486ab8d56 0xe3c2cd8f6b129e 0x9ec1028919045a 0x27945f88f5c9f17))) (q (q (w 0x1d46af4bf1845a 0x3e2c78d8c2107b2 0x10fc21d84350d3a 0x3e245f88c0d1f0e) (w 0x166c7b5894f03a2 0x9ec48c822d071e 0x283c6d1438f840a 0xe3e1c789e097e3)) (q (w 0x3dea78dc0f11bc5 0x10fc21d84350dce 0x278434586991f13 0x3e140fd4f879f0e) (w 0x3e1c4a781d11f17 0x9ec1c78935034e 0x26ba102c919040a 0x1b6c1c7ca691f02))))))) (q (q (q (q (q (q (w 0x3e1e4f289e11f03 0x10b411e83010ea9 0x37542c08ba107ae 0x1f744fd8a9b09ee) (w 0x200c4008df704c6 0x15c46068f710bf6 0x174c2478cf50c92 0x10d4516869d133e)) (q (w 0x260c2f3843f0876 0x299a7c6c6a10c46 0x160411e830109ee 0x2e841eb82630d72) (w 0x15c460685fb1baa 0xc0635089830bce 0x26bc7c7c3d9080d 0x174c2c88cb30772))) (q (q (w 0x33d27c8c5f50be2 0x2bbc36a8f910602 0x1f744fd8a9b1412 0x19244018801100a) (w 0x10fc21d8435091e 0x552180c6a10c46 0x3e344f04a499492 0x10ec153820704f6)) (q (w 0x27747c38435087e 0x354a7c6c2050552 0x267c2ee85431966 0x10d437383011e82) (w 0x27744f0843f0876 0xaa41038f871f1a 0x10d413d8205054e 0x30b2102c43f0876)))) (q (q (q (w 0x202c402874915de 0x6242b642078c96 0xc0603a8c58854f 0x2262616c5511179) (w 0xf4a62cc9e51cea 0x2f647bd4f878066 0x10ec21a89e10d0e 0x3e3610289d3087e)) (q (w 0x354c3468bd91ed1 0x274c21a843b087e 0x8167c689e1040a 0x21fa21fc68717b1) (w 0x22f22f9c5f50be6 0x3041d94f6986d6 0x17cc4f0403b8076 0x17ce15f8c1e8183))) (q (q (w 0xabc06085c113c1 0x306102822d044e 0x8b44e48a3b0b25 0x28ee2fa85f10462) (w 0x17dc193832518b1 0x3bba2fbc3170be2 0x3044f08c598d0e 0x3bbe2618f228183)) (q (w 0x14ac7c6c4c31cb9 0x3e4e54f84f09f23 0x16027cac3631179 0x1d52121c23d0486) (w 0xe027cbc3190646 0x3dc44f24f99946e 0x22f27cdc6d913ba 0x24d42fb8a850212))))) (q (q (q (q (w 0x8144b3894f04f6 0x26f43718f9a9f3b 0x1a7465989af0a86 0x253c1b28f9d1476) (w 0x274c4b3827b14ba 0x3e6e10289e10182 0xb7c363816906ad 0x3cc50f820b029a)) (q (w 0x8141188227031a 0x1a6c33b86750d3a 0x1a842a78e7e8417 0x8c615a89830bce) (w 0x8c44f286d91efd 0x45408c8a8913f6 0x17dc1c08a850efa 0x253c1b2820b126a))) (q (q (w 0x9ec6598a5d135e 0x82e34e820512ce 0xb7417080eb06ad 0x3e6c10588748463) (w 0x69c7c5420b93c2 0x150c4d745f783a2 0x1b8c34489bd1f17 0x89c157869d0d36)) (q (w 0x29fa7cdc205045a 0x3e6a7cec2b70572 0xcac533420b8416 0x82c4f04f9b863a) (w 0x3ae07588988417 0x1dc40c28c0f0295 0x18403a87f110ea 0x7441b28d5f191a)))) (q (q (q (w 0x259c13d8a6f129e 0x272432a82ad1232 0x18f461083d90b96 0x8b41028227055e) (w 0x3dfc06089d30416 0xabc32a8a68855b 0x814105822d044e 0x26ba156c2ad135e)) (q (w 0x3dbc4de4c0f94d2 0x9ec7b889e51bf6 0x17644ee85d31392 0x3044e9820b055a) (w 0x8144b38f690d12 0x279436c8c04840b 0x3cf432389bd0bf6 0x9ec62f8a9b1002))) (q (q (w 0x27242b885dd133e 0x17644ee86230ba6 0x3044e9820b055a 0x30410289ae8183) (w 0x81633b82dc8183 0x2782105c0750401 0xd646f840c18182 0x30163138a66855b)) (q (w 0x164a610c2d10711 0x31d22f8c5f50be2 0x9a2faca710fce 0xc7c0d38e53153a) (w 0x29c62fd89590662 0x3e2a6afcab51eb5 0x1b9c6f8c9bd1966 0x1b646f84f7f8d3a)))))) (q (q (q (q (q (w 0xa2c48c4df18d3a 0x3e7e0cf82129f17 0xb5417780b70e6d 0x2e840eb82b51ece) (w 0x1a841938b11165a 0x27ec41a8b410ee2 0x2cb61b28f6d105e 0x2e841c08a3b1f15)) (q (w 0xcb407582de9477 0x2cb449a8677062e 0x1a1c4e9868b129e 0x3dbc4de86e313ba) (w 0x3dfc4b38df113ca 0x24d451d89830d3a 0x20bc3c289fb165a 0x253c1b28f6d106a))) (q (q (w 0x260c343868b13a6 0x1b8c4ee8f7f12ce 0x1a747b789bd0d42 0x3ae34d8df113ca) (w 0xa2c48c8f9f0b01 0x3042b885fb1ee2 0x1a844ff882f0fba 0x24640dc85f09477)) (q (w 0x2cb40e889c9126a 0x1dc417981c91476 0x1b8c4ee89ff106a 0xd940888543137a) (w 0x1a244e9894f135e 0x1a8434d86870d16 0x3dfc4b3869d1306 0x3ac43a8df113ca)))) (q (q (q (w 0x1de403b8f7c81d7 0x17c60c18d751ad6 0xa3462985091e19 0x136a2f8c5f1109e) (w 0x5e40768f731f0e 0x256419984c31132 0x150c4d785f1126a 0x27942fd8579086a)) (q (w 0x17c64cf848d1f02 0x1e6427683d5167d 0x135a3bcc5fb1916 0x1de42848e5d07a6) (w 0x103c49a81a70986 0x17c443a8543135e 0x170448c899f13ba 0x3ac21a85c90b8e))) (q (q (w 0x10d62bc8f8113ca 0x2fe22f8c43b0591 0x208c4128a9b0fbe 0x22623bcc571103a) (w 0x1ae428485131d22 0x17c42ee89190ef2 0x1a840758f89135e 0x1b944ee86230bf6)) (q (w 0xd647b64a3b93a6 0x5f4504839b17f3 0x2f0c44c87db109e 0x69c56183171ca6) (w 0x103c3bc89351742 0x26bc2f885dd1232 0x188c51d88751f12 0x1b944ee86a10bf6))))) (q (q (q (q (w 0x30421a89d30d32 0x3e044f2857901d6 0x3045ec89bc8183 0x10d661689ae8183) (w 0x306060884f8d12 0x26ba427c84f0d31 0x22664de85430be2 0x16ec2e8884f0dce)) (q (w 0x30607580c11392 0x2e84323837f13fd 0x1fb44fd88011066 0x188c2fd87e91536) (w 0x31dc607437f8d42 0xe3c4f2862306fe 0x17744cf80c112ce 0x174c4e485d913ba))) (q (q (w 0xe3e07585c913a6 0x14ea427ca5918bd 0x28ee26b84db01da 0x17741c786d91131) (w 0xe3e07589190b92 0x201c2bf84010c89 0x3db441788330fba 0x17ec1bf8ceb1ed2)) (q (w 0x15c4311838f13ca 0x274c4e4899f13ba 0x17242e985dd0bb2 0x3044b380eb1232) (w 0x22660768146871f 0x175c61682c9135d 0x3ac21d89dd0b82 0x253c7b589348877)))) (q (q (q (w 0x177c2fd82069233 0x267c31e81f70af2 0x27763c08cc6840f 0x2f0e2ff85fd14cd) (w 0x253c3bd8a9b1979 0x37ec18b868b0712 0x10ec14586d91eba 0x3dbc4de80c112ce)) (q (w 0xd6448c4c0f871e 0xdfc7b88927197a 0x8b44e98c0f13ca 0x259c21d828b03ee) (w 0x253a116c38f0182 0xcac6bf8e471aae 0x12246418317063a 0x249c10386a1126a))) (q (q (w 0x37ec4cf89e500ea 0x89c11686870b8e 0xa2c07589830bce 0x26f406089670876) (w 0x27241c781f71ede 0x34dc5b78700840f 0x1d0c38f875319a2 0x1dec3bf862b13ea)) (q (w 0x253c7ca8387154a 0xc5c18e832b1afe 0x249c35089351906 0x26bc3448dfb13ca) (w 0x260c2f38227040e 0x3044b3843b0516 0xe3c0fb8f6f137a 0x2f4438d42079392)))))))))) (q (q (q (q (q (w 0xd6417a80ff027e 0x1a2c6fd89e5147e 0x3d8c0e481d1129e 0x3044b3828b07b2) (w 0x267c03a8f6f137a 0x10ec311838f0ba2 0x3ac10385bb13a6 0x27947b48a3e844f)) (q (w 0x89c4d786891bf6 0x3044b3843b0516 0x274c1c78f6f137a 0x81e07582070b76) (w 0x1ae2113cb710711 0x3da47b8422d8ef2 0x49456a491993a6 0x249c49a820710ea))) (q (q (w 0xe3c21d81f71392 0x192a103c0c112ce 0x201c53388758912 0x320c3c0831d0656) (w 0x17ec4c185e7070e 0x18ac31488bd0a9a 0x81c4a78365154a 0xa2c07585c7133e)) (q (w 0xe3c21d89c90d42 0x26bc48c80c112ce 0xa2c6fd89e5185a 0xe3c06089670876) (w 0x81e4e48f6f137a 0x1e142f3c3170701 0x24d43f889e51972 0xd942fb8cbd1ee2)))) (q (q (q (w 0x1a4c34589d3129e 0xa2c31e80eb0d0e 0xe3c06089670876 0x17c2060c2071392) (w 0x3ac06085bb0ba2 0x28ac16940c1886a 0xb4a075c2b51ece 0xd946dd4207834e)) (q (w 0x10d63b58f6c871f 0x3db221dcc871741 0x69c79845f19912 0x67c2cb48bd8ae2) (w 0x24d6151874e9233 0xbb24a7c2b705a5 0x1bfc3f949678576 0x260e3808d4e8fe7))) (q (q (w 0x68e0d182830401 0x121c206844b0ab5 0x26be1af8d42933f 0x26f63a781cf0df5) (w 0x272635184f70d71 0x274e082810f0e05 0x2796352831f0d75 0xa1c1c04aa594ce)) (q (w 0x8ec3224ad58656 0x1c2439c4b6f8c92 0x1ae42238644981f 0x303e60781da888f) (w 0x30b61b4835f0ea5 0x27fa060c0c113c1 0x3dc5af49e1983a 0x317e331859e983b))))) (q (q (q (q (w 0x37637a871701b9 0x99e13182670b3d 0xe0458781f905a5 0x1c5e3c287711682) (w 0x2262641c1cf0e01 0x181c35d489982f2 0x80412e81dc990f 0x1bc1004c8983fa)) (q (w 0x355e02681fc998f 0x22d26f8c6a50d75 0x6c40ff4f318302 0xc9416d41b183fa) (w 0x6ac16d4f5d834e 0xcac6434f638646 0x170c255841e990f 0xd2437083a49ed3))) (q (q (w 0x2b5e56b874e9ed7 0x8ca0f7c1ef0b65 0xbec1ba83770332 0x34ca7b7c0c105f2) (w 0x941004d33803e 0x61c7b54f73803e 0x68419182da9efb 0xa1413f874e9eff)) (q (w 0x265c298888c9f03 0x253e18f894e9f0f 0xd761ae83670e9d 0x355a1b3c6670d71) (w 0x10c0fe4047808e 0x11e02384e90092 0x33a2226c44d0c95 0x10b201ac597006a)))) (q (q (w 0xbda226ccbf089a 0xb6a674c19b0332 0x1c0a197c1a1065e 0x7442d24d578572) (w 0x3e2e2dc85909f13 0x70257ac11515e9 0x15d47c54f958c32 0x8ce06082329f17)) (w 0x2c0a40cc0c11031 0xb038182 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,886396201694690895436865437737),(21,128450877253388956818538501),(22,515044718053547161499015979150),(26,71335072983970160288530573),(29,7342691439533838475398),(35,103374078441400680801665031),(37,59488956659663841706005026728650768388),(39,129659876868988179732037639),(70,905311496300576913),(79,108313439240333),(94,124824616366432827151122451),(96,235),(101,548888),(110,19948309149407446254534660),(114,103366241001619),(117,31132127521588059002183716),(122,55313964661118766353457176),(141,212945636025492529259076435972),(151,28317776298909169624835092882556359134184931999748),(156,1261089810957910024),(169,102265387180181),(170,1008912431551160473),(177,14429905046),(198,1121523862712123545),(199,761196308224704645),(200,1040449724912705683),(201,118210990080133),(202,77380587593332632860598448),(209,10920927390935567114248),(215,10773348923201055662084),(216,732948758531360015135107252228),(224,810742502202318980),(225,1026915284316102788),(226,1026919682362613892),(227,1026919682631049348),(236,262460819745340580137078677510),(237,10847144907794660253702),(238,10847144912193109417990),(245,8781695141208258961583),(247,74357498236005667501957255),(248,819750800968704134),(249,1035923583082487942),(250,1035927981531652230),(258,135802303979684),(259,11363649245956354228265),(261,10920801280799883427865),(271,1806001728584532012),(275,2398346971949840891912),(278,2535603291982257610035363467460649),(280,623979815102177205570130706585),(281,102266259734690),(289,1603336999258267693),(291,1153060604975915181),(294,633901773306272447823716139170),(303,11363649242107861958661),(307,1612345298024652847),(309,5192923326925279062997258722361504),(313,126041880375618785197236244),(329,277330607695589446404865884176),(332,8633945523490613641361),(337,14647012062339038109700),(338,8892384591956164354210),(339,9445746396615688069265),(342,100616454529047),(356,1121522765482541256),(378,104465886920854),(382,2892057),(384,12101951365465422241817),(385,1396149423549374502),(387,1270082716897075218),(388,126035017979635242799349786),(389,9445872500153832145056),(391,9298289542015040790696),(407,11363433064927097757716),(411,117268165960611931365933084),(413,633896030576466281221154160797),(414,9335106449725394895010),(416,9335106447525834768546),(417,9335106447525364908189),(421,1715931938080702534),(422,12080308276),(424,8633927506343123763357),(425,76171182140357687318487176),(426,13134536697924198768681),(430,14610298723676822274079),(435,1711436585126035507),(447,13245325257006199382081),(450,11806425149670295044137),(455,3800322043399738040328),(460,136904567349449),(464,9445602263833278414911),(467,80273342496835),(470,1139547611433148647),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459208065542299652),(480,1459221259950268420),(489,1026932878649892996),(491,13208377720165357969481),(497,12027664488512367419398),(498,12027736550504854511622),(505,118211392774279),(508,963883583378350214),(509,1035941177416278150),(510,1035945575865442438),(513,10920936384940078211079),(519,8412530502476195242009),(534,15053020595190753755202),(536,923326993851793540),(538,1400688211173105726),(539,932334193106534532),(541,309521886228262374873621823536),(542,986377388634980484),(543,136904701649089),(544,119860593524899),(547,940945655644529074519124312141),(550,67798091991571342324599619614803509296),(559,138554573168781),(563,1657386792662171727),(564,1612345298024800335),(566,1153060606586691772),(601,14362091606),(607,9335174030108285902912),(608,262470492332655769768214151186),(612,135254628819094),(629,69521167678161807717236870),(631,14430027926),(634,118211393167510),(638,139103322169492),(641,8560329692229227577479),(656,1153045214363123869),(697,222108194734179),(699,15436906723),(710,1049450876786745509),(724,1076488417469587590),(728,1071984270166769830),(730,1031423831812808851),(749,8892344063958369771656),(752,9150634525732254580777),(753,13208837113166678515750),(755,1441255788969967664),(760,37783101291024319976538160),(761,100617461989529),(762,33249260523574189116170278),(763,3800484172986658979881),(772,13429734148748914294828),(773,307042983687456031321362907180),(781,1080994217999302828),(782,1135039063399170220),(783,1135037413527748780),(792,13503521126143398363185),(796,131957436039342),(797,131407076245678),(801,12987016794579311231025),(813,5192920853161189796119410466226348),(816,139103322169365),(823,1945622115810689074),(830,2535581006945598197911548173189161),(853,1153058405952585881),(856,9076816018191838306482),(857,138555311210682),(890,1751936540138848260),(891,1396146123605008409),(892,1769950938648330244),(893,1787965337157812228),(894,123158187925568),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,5213203265182545509298726564601992),(899,15385147558008749203476),(900,1769972931565568044),(901,3514653),(902,1445717610041311280),(903,8855464086055177527368),(904,262472305979671133941301526556),(905,3350797),(906,4501500984032693231654),(907,1072075721353374567144484126761),(908,153825742729892264042935279349066809622534),(911,3449113),(913,3514649),(914,3547417),(916,3318043),(917,3350811),(918,27807507699143586152136724),(919,1134991228737126452),(920,3547421),(922,3252517),(923,51177306242105847302383458256748167174),(925,3252519),(926,252559716987521837668862312452),(929,3449129),(930,3481897),(932,3547433),(933,14942340130748496445506),(934,1878068121400131634),(935,1783483730447679532),(936,1896082519909613618),(937,1819512527466643500),(938,1842030525603495980),(942,1265544484197122068),(943,3121461),(946,14056905428455328612372),(947,2548009),(949,3137847),(952,3547447),(953,9445746396615218036881),(954,564567156582745544208336289949),(956,115154353777909426801123369),(962,3547457),(963,3252551),(965,3318085),(966,3318087),(968,3318109),(969,1026930679424852100),(973,34155954825245761330159633),(974,3481929),(975,1540278906014343187),(977,80273342496875),(978,12950091770787864870978),(979,14610298737421724516418),(980,756685010740740136),(981,1026900988382969956),(982,900800198816596040),(984,864771401797632064),(985,3383639),(987,3449175),(989,3514711),(990,64987363763653682459099268),(993,1134987379439861884),(995,905316444572688532),(996,1080944183911415920),(999,3579082725450735714312),(1001,3514721),(1002,963850593599782998),(1004,819735405523927094),(1006,3416421),(1007,3449189),(1008,3481957),(1009,136904567234743),(1011,2941225),(1013,3449191),(1014,3481959),(1015,12618036865012607426579),(1017,1643872141999194156),(1020,2271904730338006202848682145497134),(1021,1035908187637710950),(1023,15053047628335000698926),(1027,3481969),(1028,684627416702812184),(1030,1860053722890649650),(1031,1008886589873487968),(1032,810728206269186100),(1033,657604719426961424),(1034,116011094679700),(1035,69521167673649411661299865),(1036,4422080338314117699579800034803847),(1037,136353803935775),(1039,180871340670984),(1040,107605761626495690282967060),(1045,3137893),(1046,13134568224770857803817),(1051,8855337958878606925848),(1053,15385039458423552778281),(1057,125357748822163),(1058,1134992872366907445),(1063,13614192578988086059081),(1068,1153027618216845361),(1074,16711868566),(1075,51177427936563469212387987540404125700),(1082,13577312604386918735920),(1087,1121527164670107874),(1090,810733703222796349),(1093,51177427936563469212387987541813526534),(1100,106113409425558),(1104,1585335794821365789),(1111,80273342496798),(1118,107599010140683813456879657),(1122,9224493560170953719986),(1124,968374537145360519),(1126,136905372655785),(1128,1837528577592639554),(1130,905323042246492313),(1131,1085493419378811016),(1133,8412530547011919970441),(1134,110513066672275),(1136,968382783818088601),(1138,139104932921569),(1140,8117382633035467374724),(1142,4612235513113841639501),(1144,1400686561704026167),(1145,140754200338601),(1147,20771479616327491572077834781940203566),(1148,9482513769128321556613),(1150,77379812613877415105822880),(1152,70428452356703584127434902),(1158,136354073264332),(1164,1062975421309026341),(1170,905316444572688534),(1171,4612194980714980483113),(1178,2150098843603716468584700197396484),(1183,1491011),(1184,196820165517379),(1191,1387177408666705956),(1196,4612194980714644938793),(1203,1396149973305188390),(1208,3210026235790281293855),(1210,77380587633869427754893516),(1212,9445872508401713160340),(1214,8855301951524280041616),(1216,99516809379987),(1217,2150098845719447346883892655210500),(1218,109963310866579),(1219,756688860038086696),(1221,111225787599526599590420497),(1223,136349240836228),(1225,1080990366486618164),(1231,12987985061900783788040),(1239,210014103412795),(1246,17613609726801645310645872814238875652),(1252,208915598770267),(1257,15089828501747556081668),(1262,15939896468054833897520),(1264,115465624150921100168577086),(1266,1711436585125765173),(1270,1400655222267109407),(1271,76473782579684604398510133),(1272,1107989974220185750),(1273,34156213174253781957345348),(1274,3383607),(1275,247718872306884616),(1276,2287643992258225815572),(1277,3416445),(1278,3121505),(1279,1720442135448969278),(1280,99517749076101),(1281,3210102802481504526356),(1282,1396183508611162134),(1283,1153060608667254932),(1284,3383679),(1285,3137917),(1286,115462211010693),(1287,115462211281029),(1288,3121521),(1289,37783433377478385121067088),(1290,11363464594523139842073),(1291,11363568183911840456729),(1292,1157562001754161216),(1293,1153060609405583580),(1294,1612349146651205702),(1295,120960373399705),(1296,3121473),(1297,869283249036984350),(1298,16712007911),(1299,16711999689),(1300,2941271),(1301,2548021),(1302,140754200109225),(1303,1153021564997255208),(1304,1049444273005002792),(1305,8707894651363880632489),(1306,2892097),(1307,2629941),(1308,123709152665801),(1309,76170591758966841065111705),(1310,118210990096519),(1311,4612194981814492184624),(1312,869283249036443676),(1313,309521886228302928163606331430),(1314,2629943),(1315,140754200436937),(1316,905329640121639065),(1317,84122639171612),(1318,135802303979668),(1319,8633945523490613698722),(1320,112713432014996),(1321,9445818439364976648352),(1322,12101392913613734617113),(1323,1724940787072729168),(1324,3023207),(1325,819739254820618292),(1326,16712007863),(1327,136902688039081),(1328,9335137994716412084412),(1329,170978420703280),(1330,1080948033208582196),(1331,262470492037476332793191841836),(1332,17181909207),(1333,140750910832712),(1334,563012082002829357),(1335,17181909175),(1336,37783101291044110716018729),(1337,12617949331),(1338,896315842521899142),(1339,136905708085417),(1340,9445872513898734166197),(1341,14765711508),(1342,1153054010859290831),(1343,2150190453584585897409895756611588),(1344,139102315061396),(1345,136905372770487),(1346,2398346975800010866710),(1347,616563056637840618469367021703),(1348,3416373),(1349,1107989974219931699),(1350,120959433678995),(1351,210560839303216),(1352,34155880939183128199897108),(1353,7895931627206777421888),(1354,725165861937872926),(1355,127554691555464),(1356,1153060607592603709),(1357,3383655),(1358,2941285),(1359,116010759012502),(1360,1607841698397339686),(1361,1153060607928959181),(1362,517249969098023311461261407400700556984364),(1363,950367834143244420),(1364,968358042658701342),(1365,689133764974657566),(1366,85838345315539249942134796),(1367,968374537145335958),(1368,103366241173637),(1369,8892235973167320187016),(1370,170978420703292),(1371,1860016886029533206),(1372,1391642524783001622),(1373,37783433305389451108917273),(1374,3121509),(1375,1391681012522254396),(1376,37783433282875301464145940),(1377,1711436584387518493),(1378,9076816019291618558130),(1379,16510541974),(1380,3121463),(1381,77682819070750989487849650),(1382,1396151622304153638),(1383,292766964819312678),(1384,563000535318773820),(1385,2531625),(1386,11806479219254303899693),(1387,262474118076966323544475885574),(1388,84121766518805),(1389,2629929),(1390,26297162157928486757777430),(1391,1044961022799585444),(1392,1400688211777126460),(1393,37783433305389451108974621),(1394,83569393983512),(1395,9150490364358582894632),(1396,684582881716527128),(1397,14094467165),(1398,175926222913567),(1399,3449161),(1400,10201341976),(1401,900803498021822473),(1402,1396163717401862163),(1403,30528992813381748808515604),(1404,623994323983129723818510745796),(1405,1026924081684324520),(1406,1878069772278267964),(1407,1337631218984419376),(1408,4612235510914415722556),(1409,76171182117838041390874757),(1410,1387141674270367780),(1411,11990861078954968186946),(1412,100617461989524),(1413,9335097462319832735940),(1414,175926222970928),(1415,1396149973036736550),(1416,1396151622304178214),(1417,9298280544712867446976),(1418,208915598639164),(1419,633898146528692003996467200157),(1420,8855464076159572877366),(1421,4612235510912603635741),(1422,2398355985748044693540),(1423,2398355985748044693524),(1424,1585329197751697481),(1425,5192920853161189796119410466488524),(1426,140754200363239),(1427,4612235516959917588540),(1428,4612235516959917514800),(1429,562985691240636454),(1430,37783101291024869933637685),(1431,105559626539072),(1432,3121433),(1433,2695465),(1434,4612194962023282827317),(1435,366468034729754582889110405137),(1436,14020088513049064480837),(1437,103366375415972),(1438,9076766473646994022553),(1439,99136086609449551411879961),(1440,3547445),(1441,1031427681043259565),(1442,108210298332287599078989862),(1443,1603349094557589572),(1444,8633945525140149616802),(1445,4612172457769041362992),(1446,4169459609949858037808),(1447,4169450602750603296816),(1448,2531609),(1449,89464680070542517336350758),(1450,13134545706772720951337),(1451,103366375415941),(1452,99517749108884),(1453,9187509969790390550692),(1454,292764215704682534),(1455,125908846542981),(1456,154487894016080),(1457,9335097462319832473764),(1458,93695551328666361425813529),(1459,2287643984011888607240),(1460,228702781145136),(1461,16644751457),(1462,163279154626568),(1463,1657386792661942317),(1464,176473294143496),(1465,2398346971949840908308),(1466,11437274089914821238809),(1467,819702964561322007),(1468,1265540635704983572),(1469,1955580071587468181512),(1470,1396146124611698710),(1471,153940822007830),(1472,14093623317),(1473,100059920719926),(1474,1878034033519509524),(1475,136904701436071),(1476,1044961022799282309),(1477,1540278906014556182),(1478,176473294159880),(1479,2398346971949840908296),(1480,1261048030589820950),(1481,563000535318757431),(1482,1261037034399662085),(1483,10920927384338228887560),(1484,1711436584052031539),(1485,15790975927630359339028),(1486,89464237222577360865640473),(1487,1126035161940942995),(1488,14020088513050473963580),(1489,139098758217875),(1490,11437274089915827929119),(1491,14020088513050473963612),(1492,14020088513050473570349),(1493,1441187618913329169),(1494,7084252354570109820981),(1495,1031430430090764457),(1496,1400652473018236948),(1497,2398355982998929981462),(1498,1044961022799618212),(1499,14764515349),(1500,55314555042511816999641128),(1501,1661854653530554376),(1502,14430011540),(1503,1441220604597764125),(1504,3137895),(1505,2292182188181463838263381710028846),(1506,1391671665264181284),(1507,2398324448454548594696),(1508,163279154610184),(1509,2693440830086247030804),(1510,10920801280799883444249),(1511,136904298913985),(1512,15237506057473788264470),(1513,633896029395861152452834492561),(1514,1076477972109123718),(1515,9445872513349582291125),(1516,136905708282049),(1517,1121531563320606945),(1518,1121531563320598753),(1519,136905372786913),(1520,12886466733),(1521,1121523316177813670),(1522,9298023809294114586780),(1523,135254628819142),(1524,118210789040275),(1525,135254360244374),(1526,1117010919182229636),(1527,900799093062967305),(1528,68916520255867863820468377),(1529,136904298733751),(1530,136905708314825),(1531,864738961506115607),(1532,1720480069405515879),(1533,1612349146650796070),(1534,136904768757953),(1535,1107994922022486151),(1536,131957435981998),(1537,7748182557097167792182494637686815),(1538,18777597050402363529304283675741339692),(1539,1261030437329993745),(1540,136905708331209),(1541,4169450589554852831249),(1542,4612194981816907989030),(1543,262474118076930293647676858374),(1544,136343133036567),(1545,20771479608898944531284343423091736617),(1546,91819959591047),(1547,4612194981816908087334),(1548,815239503753060485),(1549,1607847196761096240),(1550,125908846616709),(1551,99517749035161),(1552,11806208970290171781141),(1553,2924825),(1554,1153060607928959136),(1555,85837127677307997915422740),(1556,968374536138596406),(1557,1153054010859184288),(1558,1819512527936544812),(1559,9076838540031285583911),(1560,107598382897330015296585737),(1561,16912449623),(1562,16913186940),(1563,14429773959),(1564,87971199107205),(1565,115458654150789),(1566,135800424702085),(1567,16711999717),(1568,140754200436967),(1569,103366241173657),(1570,9445602264932722991264),(1571,633898146528692003997742284960),(1572,1040435979809603759),(1573,1153060608667295932),(1574,9076843046387410083975),(1575,963869838073323654),(1576,115461875736729),(1577,4612194984565083340848),(1578,8560320698771720708229),(1579,124807187701924),(1580,16711999657),(1581,124806717800596),(1582,118210654806169),(1583,1612356293946564646),(1584,1153027618216861757),(1585,9445818439364506919072),(1586,1040432131183132807),(1587,125355601207437),(1588,1080963973643952151),(1589,13208364209365737611302),(1590,105565935607982),(1591,9298023808193663434908),(1592,1031423832416747653),(1593,1107986125795221654),(1594,1612349146651205670),(1595,13208364209366677250121),(1596,117659959222405),(1597,116010624778388),(1598,1121523865329508509),(1599,1657386792527913008),(1600,1080943079768596521),(1601,122406174453919455710953476),(1602,9482639885309171630216),(1603,14020088513049668362285),(1604,732949363068065805943653335046),(1605,15385147566807594008612),(1606,13208332683068834390054),(1607,9076662876011016405140),(1608,4990047236500344315685013342699654),(1609,75264487676493297808121881),(1610,1121500773102297223),(1611,118209782243481),(1612,12148039833),(1613,139103322128532),(1614,9076870068535266418886),(1615,8855301925678172479529),(1616,210015110414398),(1617,936859236566106183),(1618,9297978754048064987190),(1619,9298194926832661831741),(1620,9298059818841827450941),(1621,1121500773102297238),(1622,136905372475575),(1623,140754200363223),(1624,140754200363191),(1625,16712007895),(1626,136905372737737),(1627,12101573072442572177416),(1628,77380587620358628872519861),(1629,869298093987987519),(1630,13208377720165559099433),(1631,123314603042287727034376258),(1632,1130538760830238870),(1633,1261023840260128773),(1634,13208364209366676987945),(1635,10920688686960572833809),(1636,1441214007528095785),(1637,202317723689008),(1638,10330568524683177787400),(1639,3023129),(1640,1396149973036507155),(1641,887303695062114436),(1642,105557411749943),(1643,12885418039),(1644,120960373399709),(1645,139102315258013),(1646,13208332681418425950249),(1647,7674777890300112208007),(1648,16643514423),(1649,139102315454665),(1650,120960373399685),(1651,2031713),(1652,135252682399907),(1653,1612350795918647366),(1654,981897982156210240),(1655,1396183508611162150),(1656,11437229051169969717255),(1657,1657454962584436816),(1658,1026940575633997924),(1659,11437260579116945760281),(1660,13134644792563942072388),(1661,1603420021110743107),(1662,208924121587772),(1663,1711436585461653564),(1664,208915598762076),(1665,120960708944029),(1666,84627611602420354080899078),(1667,1711436585461653596),(1668,15503909071),(1669,210014908588079),(1670,13134568224769045602309),(1671,12618036865013211799574),(1672,2804229396311583113222),(1673,16510541847),(1674,195720251220004),(1675,1134975279509479447),(1676,11437229051170506792998),(1677,13134590742770001485897),(1678,255046176679795867854066466838),(1679,1603340847884836932),(1680,8117513257767505510534),(1681,120960709066900),(1682,12101424440460527869977),(1683,14020088513049668231213),(1684,175930249584699),(1685,114861087508179586625601596),(1686,108312969494662),(1687,1261048030589820948),(1688,77380587620352029118341288),(1689,1333088032240345093),(1690,1396163716931960851),(1691,10920927381589449711621),(1692,235846922059796),(1693,968378385771700374),(1694,1265537886321950728),(1695,1771072098453726330888),(1696,14429634631),(1697,210014103388219),(1698,11437229051169768464409),(1699,14429528199),(1700,579421832775745762476176982148),(1701,125351036985407),(1702,2271899778577775274351287710793772),(1703,14905446628855839596585),(1704,74357830281905344559374511),(1705,981902380337037398),(1706,2398355979150169522184),(1707,15089733919010300411908),(1708,968389382095954055),(1709,210560839303228),(1710,2398355985746165415956),(1711,26296534932603932728795161),(1712,16846127300),(1713,12101519016052702380037),(1714,31133566403654604560826376),(1715,1139547059999424718),(1716,10920936392636995239944),(1717,815239503753126021),(1718,1117025213370474697),(1719,100617461989509),(1720,16912449633),(1721,1026936177184374916),(1722,968373436425642131),(1723,9445872508951535780027),(1724,1896029188494884872),(1725,1477288984572379144),(1726,196264503443464),(1727,8412562074958963245224),(1728,16712081639),(1729,9076766473645920026770),(1730,70730573144651400432124101),(1731,139104932995287),(1732,70730573144653599589597332),(1733,2941239),(1734,1616826354777866278),(1735,1824016129711505474),(1736,1783483733065171010),(1737,12617949347),(1738,1400633229484130312),(1739,99515802632220),(1740,136905372655809),(1741,1080983771162443888),(1742,484580867991042345405566264820243863289892),(1743,4538191810197216223254),(1744,118210990350469),(1745,8412530547011920011396),(1746,209461327659056),(1747,127008023060630),(1748,8560226109437932347527),(1749,609136625549358428175966994566),(1750,8892375589155761168519),(1751,10469777436),(1752,1044949476249747589),(1753,12214607926),(1754,31132238211059700178690070),(1755,16510542022),(1756,115461875736723),(1757,31132238211059700178690056),(1758,16107044961),(1759,4169428086949677555753),(1760,138555311235258),(1761,118210789040263),(1762,118210990366855),(1763,1040449722295435396),(1764,68916557090809215412502669),(1765,139104932995304),(1766,963817602948472855),(1767,139104933036225),(1768,108210667235642776568184879),(1769,136343804436535),(1770,13134644785966536564809),(1771,1067478469435760772),(1772,6653437517734143567478510691319833),(1773,12027664488512367419431),(1774,3456759802610970293228846808983953707041439748),(1775,900782054793936963),(1776,100617462030469),(1777,1013416029299310728),(1778,14020088513050138124341),(1779,579423948211471653439678988439),(1780,138555311210687),(1781,8117472710526579810452),(1782,136905372795073),(1783,136905372541121),(1784,1711436585125773371),(1785,87971198992517),(1786,1153045213558153376),(1787,4612194984565821636688),(1788,1724945734069534770),(1789,139104933036257),(1790,905323041642455173),(1791,1157548812446998676),(1792,139104932864183),(1793,139103322013844),(1794,9445872513900143747292),(1795,5192923331761425261500518847054021),(1796,103366241026201),(1797,968374535937269908),(1798,9076622340863711936647),(1799,1108003719927488665),(1800,127008291610825),(1801,139104933036273),(1802,1396163716931960863),(1803,63778253305456582278062212),(1804,7932924198398115102855),(1805,136903627292819),(1806,1049447026616762533),(1807,37782916823603376103587876),(1808,87971199090823),(1809,1753185),(1810,936859236700397701),(1811,8412530547011919970436),(1812,8892375604550803300525),(1813,1062977070912282788),(1814,1153058410315260133),(1815,1121526065091354820),(1816,1121523316177797229),(1817,815243901531111464),(1818,1153058405079498792),(1819,74357424264358147099312296),(1820,1657421977235603564),(1821,136905171460325),(1822,1153058410315178213),(1823,140754200355045),(1824,139104932782273),(1825,1544791303614152742),(1826,14765711556),(1827,32039744295566358048260140),(1828,11275083816),(1829,125908847050953),(1830,1855527031841275912),(1831,197370525368382),(1832,8634089656273022886021),(1833,1603340847884836900),(1834,1261055726500126728),(1835,12617964804669589348377),(1836,1139547611097530583),(1837,1121520017038909600),(1838,14765670533),(1839,887312492832915590),(1840,1261037034668236822),(1841,1153054010859290825),(1842,120959769223301),(1843,1040449725517054102),(1844,1603336997177827369),(1845,70126147164355531113824388),(1846,9445872506202152771741),(1847,9445872513898734166173),(1848,262470492037476332793527459884),(1849,125908175888532),(1850,1139548160517439645),(1851,1153045213557817489),(1852,2924853),(1853,16577495188),(1854,1013416029299327124),(1855,4237560836368527143656594184456817901347946502),(1856,36875853429412795251048468),(1857,139102650998932),(1858,139102650605716),(1859,140754200355017),(1860,14094540948),(1861,887297097791078533),(1862,6198813155830516449320),(1863,8560050433308336906277),(1864,120960708747417),(1865,2398355985748178911254),(1866,1441187619047546897),(1867,140752589160605),(1868,135254628819079),(1869,136905708413153),(1870,136904567087273),(1871,1031427681311695017),(1872,1396146124611641369),(1873,123708817047700),(1874,135254360342663),(1875,16711868551),(1876,1121528813937500375),(1877,136903627686038),(1878,9335137996365948010660),(1879,9335088447419096809500),(1880,17181909223),(1881,633901773859715322775500120212),(1882,9335137999112780685444),(1883,3969679664935280474793129573946818688950059052),(1884,8560320698774741164228),(1885,1616828004045307942),(1886,1387141674270367764),(1887,131956831281231),(1888,139102650998985),(1889,139102315061401),(1890,139102650605721),(1891,8892375592454497796232),(1892,16846086279),(1893,1153045214430503065),(1894,1441220604597878813),(1895,123709152272532),(1896,125908846977172),(1897,968373436022988947),(1898,14765162643),(1899,13208332681418627137543),(1900,7896107245602079424593),(1901,125907571474579),(1902,9335178524913699397813),(1903,1153060608667254995),(1904,140754468610253),(1905,1396151622304153622),(1906,1396151622304178198),(1907,11437373174605322559513),(1908,584377824689863841435209760933),(1909,1135039063399170237),(1910,1121531563320549545),(1911,139103322169540),(1912,13577312605486631624745),(1913,100617461989533),(1914,136904701305001),(1915,136904701567177),(1916,16711868614),(1917,131957302001805),(1918,136903627710633),(1919,139104932995273),(1920,11363464595622852796441),(1921,1044961021591625926),(1922,1085493418707771593),(1923,70126147096801536703266948),(1924,140754200338633),(1925,8412679160296561352741),(1926,120960708944025),(1927,125908847091913),(1928,14429905049),(1929,1062977070777917636),(1930,125907571515539),(1931,905311496300576903),(1932,905324141154082951),(1933,1013416029299212421),(1934,1139547611433148648),(1935,8634089656273023344775),(1936,76473413523137769741950997),(1937,139103322128580),(1938,108312164221061),(1939,9187383869000824160409),(1940,6494015113553259995281),(1941,135802840621203),(1942,14020088513049064284205),(1943,544759510679549845812714553484),(1944,869283249305419806),(1945,125908511432852),(1946,1139534415212748953),(1947,1044961021792952484),(1948,761196308224721041),(1949,5192923331761425220963724221186220),(1950,13577312605487772540976),(1951,9445872513899069669533),(1952,1008926177124515936),(1953,262470492037476332790507159556),(1954,2941237),(1955,175926223011871),(1956,130881457479341079802462230),(1957,549495783079452719),(1958,14429905043),(1959,11363649242107862130708),(1960,139104932602039),(1961,14610298741270619193410),(1962,2398346975799809400854),(1963,1031423832416788613),(1964,120959769190533),(1965,11437373172956055117849),(1966,93091014645392451370721300),(1967,10920927384338698674184),(1968,9076870068535266394247),(1969,11363649248705133256724),(1970,1400645875143065608),(1971,11437445230550093045801),(1972,8892371098750475092164),(1973,9335065917328211706016),(1974,1720443784716410942),(1975,9076667379610442629270),(1976,4612194981816908103728),(1977,1333091880732368901),(1978,13208364209365737611315),(1979,140754200436965),(1980,136905372770497),(1981,1008926177124515927),(1982,9335065917328211706009),(1983,11363487112520941248532),(1984,14610330271413866733609),(1985,1612398075589746789),(1986,10957829906074121445417),(1987,9335047906772287815708),(1988,13208364209364596613161),(1989,1085497268072390852),(1990,14765711493),(1991,12101528030949210136644),(1992,139103322169477),(1993,1108003718115410070),(1994,76473302878739515617616004),(1995,15089914069593136472110),(1996,1391648023146627120),(1997,2535563670948496279326200072478766),(1998,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196a382c0c10e09 0x3041a1465b8182 0xd4606083508687 0x2d2257cc0c115f1) (w 0x3045914b498182 0x311e0608c469647 0xd0219ec0c10679 0x3045e943418182)) (q (w 0x36060800c97a7 0x932135c0c104d5 0x30414c424d8182 0x4e06080128533) (w 0x362200bc0c1002d 0x3046c24d898182 0xa9606082a49b0b 0x2c5a6f3c0c11bcd))) (q (q (w 0x3046a44b178182 0x293e0608a4e9a93 0x394278fc0c11e3d 0x30419d4e518182) (w 0x1a9415d880c8183 0x288e51188568677 0x3e7e0bc81871121 0xe6a623c6e9188d)) (q (w 0x344084fa184f6 0x3e96145864a9f47 0xcda7d3c3610ea5 0x364c13543378dfe) (w 0x3ea600b87c284d7 0x3400b80130ff5 0x3eb6798887c9f57 0x3e8e00b80131f45)))) (q (q (q (w 0x173c0da86110b31 0x6e447e8b488c23 0x2ebc3578f3a91fb 0xa541238a4f049a) (w 0x91e1a48f6b14a6 0xb4a126c3270d81 0x4c7d44f3b8cce 0x8dc1c04f6b801a)) (q (w 0x1d4a7d4c2d30e6e 0x220a7d7c3190646 0x3cec35e4fb1865a 0x3ed61ed84e89f67) (w 0x3ede0cd819705c1 0x21f27dac1191f69 0x5dc41c4a95952a 0x22c0a64fb990fa))) (q (q (w 0x3ef62fd85869f77 0x22227dfc1811155 0x627e0c18702f6 0x3f0e00680170026) (w 0x3f1619181ab05a5 0x19227e3c3750465 0x98c0ed4fc98c4e 0x3f2e05f881083b7)) (q (w 0x86a123c6e1048d 0x6e45d785d5149e 0x2ebe1bb8fc6949f 0x71a7e3cd93048d) (w 0x3f3610882190b9e 0xe027e7c62b0da9 0x2c5a318c6d50c62 0x18ac3234fd18dd2))))) (q (q (q (q (w 0x3e861ac8fa09fa7 0x1724648cc910b65 0x3f5e60085ae9fab 0x2302514ca291a1d) (w 0x3dbc6474fd98a8a 0x16927b7c2bf16b2 0x1b6479f4bc19782 0x3f6e2e48b249e7f)) (q (w 0x391a7eeca111741 0x18d42d74fdf8576 0x1274253890c8c6b 0x390e7218e569fc3) (w 0x15b27f1c1110275 0x2d8c1194fe58962 0x91e0c3824696c7 0xd0474f8c5716c5))) (q (q (w 0x9a610b821b04d2 0x17645b1c6e30d39 0x2d1e5a38ba69d3f 0x3f9e042807b0f85) (w 0x3fa62c984590c39 0x1e144054feb8b2a 0x6e454b82689fdb 0x3fbe6858fd284d3)) (q (w 0x191a6e5c5d91b95 0x3bb430e4ff1846e 0x164c33b825708b2 0x316c17082e50b2a) (w 0x350a776c1b90ba6 0x37e635482bb1bf2 0xb9416081b30465 0x167a1a8c35105be)))) (q (q (q (w 0x23da7f9c62703aa 0x1b6451648f78c02 0x3fde7f683869feb 0x22fa7fcc5b113ad) (w 0xa047e94ffb8216 0x43c032813c9fa7 0x10a423883fc9ffb 0xf646754fff884a)) (q (w 0x400e4e9842ca003 0x16527a1c3db1e85 0x28d41c450058ce6 0x2d4409d4a358ab6) (w 0x40267278c74a00f 0xeca805c19f1ca5 0x2f447264bff97fe 0x1a6a726c62307b2))) (q (q (w 0x1fcc304500d8ba6 0x19141dc8e308fe7 0x403e248855a9c63 0x89a1aec6fb06b9) (w 0x15b2808c071051e 0x2dc41c15013894a 0x40562e98cb096e3 0x405e0cb81990425)) (q (w 0x26627eac6871fa9 0x12443245019945a 0x1c363868380a037 0xa5e15082970465) (w 0x30b2150c5431381 0x14bc486501d8e02 0xd6c7d3501f8a3e 0x30066008e3a9f4f)))))) (q (q (q (q (q (w 0x40864a58e011371 0xd7c1b4828703b1 0x4096085813aa047 0x37ea813ca9b0095) (w 0x17444a450298d0e 0x19ac2ce502b9286 0x1f6c3a49026a05b 0x15c40d385810fca)) (q (w 0x2f546d55027856a 0x40be4038f3c97ab 0x3224100873b1f01 0x322618b82da8e77) (w 0x34c636d83491a61 0x2082197c32f1115 0x1a52445c2db1532 0x2f5c1354a998ba2))) (q (q (w 0xd2436d8187048e 0x9ae5a8813c848f 0x299a25fc4bf1245 0x3e542ca4f818c56) (w 0x6fc2ca4f958b22 0x16c2d943cb8796 0x2a5e0488a96a063 0x9bc0f5503391be)) (q (w 0x9be7eb85b283d7 0x1eb281ac10b1181 0x40de00b800d0026 0xb6a5bbc11116ed) (w 0x35dc152503996a2 0x2c2e1e28b0a9aef 0x1b4430ac6150465 0x1b3433c86af1aa2)))) (q (q (q (w 0x17042e189a28cf3 0x1ab429386ce9aa3 0x38ae2dc8e2a8a4f 0xaba60dcc1b1ca5) (w 0x2d605a80ad04da 0x2c3a136c06f1a7d 0xd840e58b530ece 0x1d9e2a288be86c3)) (q (w 0x14e630b85390d91 0x89a81dc063027d 0x213c4e8422780ea 0x213e2f585ed1996) (w 0x3e520a7c4fb029d 0xa047d7503d8772 0x30163128c04a07f 0x7fa820c1a105a5))) (q (q (w 0x3e6416a504380ce 0x334a822c2b506ca 0x1a246fd4cd3806e 0x3d5e15f8f56a08f) (w 0x182a0cac6dd0329 0x1a447c9460b8476 0x3f460c08fd09f27 0x23da1a8cfb706a1)) (q (w 0x17a45e148f78bd2 0x30162f58c049787 0x1c626fcc36d1bf1 0x69c02547198bd2) (w 0x11361d4844c8097 0x186a6cecd151b39 0xf4c3668257148e 0x116434e85891cba))))) (q (q (q (q (w 0x14ac364867509ae 0x186e36c86990ce2 0x11327dbc3491f8d 0x1a1c1d6444d9996) (w 0x3f1e36c8e869997 0x3c72666c0751999 0x150c4db50498bae 0x41362a189bea097)) (q (w 0x1b3436886af0c29 0xc9479f88828c2b 0x1d140254f3f862e 0x34bc48e504f9536) (w 0x3bc42448e469a5f 0xd7c1b486d3047a 0x201c3c183870712 0x1d439087231a7e))) (q (q (w 0x277c48e8d2f0516 0x362c2d15051931a 0x414e55b871a8b47 0x444721866b15b9) (w 0x2d4c6418fae9c87 0x188c7c44c8386c2 0x158c0a6505587b2 0x415e62f89fe8ac7)) (q (w 0x38ae2ba8ee91c55 0x4c00b800d076d 0x416607f8ee49dd3 0x23fa82dcf1d1381) (w 0x398a78ec5c31e3a 0x1a3c2a1905b0a56 0x150c82d505d8b86 0x1a3c2e1905d0dba)))) (q (q (q (w 0x267c18c860a8b87 0x1e743eb82db1042 0x1c9413e8a890fba 0x50469f871d0e42) (w 0x268a305c075034e 0xadc56b48218d2a 0x1d1416b8b97008e 0x9f41418a890f66)) (q (w 0x34fc38e871b0e42 0x26ec03a81a70282 0x322256bc913136e 0x1c7433c81a71512) (w 0x34bc295891d139a 0x2b5c33cc68f0d2a 0x1a5449c4ad78b36 0x2dea56bc68f15ae))) (q (q (w 0x24b45bdc075034e 0x24e2644c913136e 0x19b464486950cf2 0x19e6347882115ae) (w 0x19e436b86dd1381 0x1f7444546798a86 0x2302445c1a71512 0x14ac445871d204a)) (q (w 0x273430589c10dba 0x17046a88939123a 0x170c31e86b50cf2 0x170c1d688fe8b87) (w 0xeb443c45c38d1e 0x254a1d6c68f0b86 0xb5a1d6c3ad1996 0x170e15c8105200e))))))) (q (q (q (q (q (q (w 0x1c8c3c18aed116d 0x19e61b588a48c17 0x3d8c16d81ad10cd 0x9ce544827295af) (w 0x34fa697c36b114d 0x22926a8c075034e 0x3f1c4df50078a8a 0x17f4139505b93ce)) (q (w 0x153c1c3842d0efa 0x1c043818c2d0a96 0xc8c14589bb12ee 0x5fc2b3505d9522) (w 0x14ac830c4ad20bf 0x41747e38853113a 0x34fc192806300d2 0x69c54885c304da))) (q (q (w 0x3f1c4db40638516 0x199c7e7426d939a 0x416c031826ca0bb 0x416e36c869484db) (w 0x2082831c9e7137e 0x34fa410c9970db2 0x69c410906580ea 0x41944d150678516)) (q (w 0x419614581a720ce 0x419e4e6905b136d 0x419c831826d20c9 0x416c489426d8d1e) (w 0x416c4965065923a 0x150c832826d1272 0x22fa136c68f075a 0x14ac445871d204a)))) (q (q (q (w 0x419e4e589bf0db2 0x265c0bf86d90ad1 0x1d4579888d1f0e 0xa2c5488d3f064a) (w 0x5027c3c1a720ce 0x3e1c4cc80750c16 0x182e2e390670516 0x27342f2806313cd)) (q (w 0xf4a031c5430c16 0x5fc07b84d70616 0xc9479f88830cf6 0xc2e29586d9062e) (w 0x2b5c16a8c2d20b9 0x282454487011ec6 0x2dcc3bd877d020a 0x19441e830b0712))) (q (q (w 0x245c485807100d6 0xe1a2f2c90f122a 0x50439187830cf2 0x41480e45e58bca) (w 0x1c8c3be813b0706 0x19456b87631512 0x43c5c5460b80d6 0x1ecc56b82d507b6)) (q (w 0x50438e871b1512 0xa3c41e830b0c16 0x242c2f282870502 0x25e44878915122e) (w 0x244c48d85c70db2 0x18e2a18063123a 0x1c8c3c18d2f070d 0x24a403a828b0282))))) (q (q (q (q (w 0x24e449b89050b8e 0x18e1d6826d00c6 0x1c2439c804503b9 0xe1c18c832304c6) (w 0x25d2022c28b1522 0x11410041dd8d5a 0x222c3be874116a6 0x150c43686d90a56)) (q (w 0x21dc43981a70516 0x21e442f885d10de 0x1161d6859b00c6 0x186c031c543128d) (w 0x37aa022c04512a6 0x3e5412986c50072 0xf1c56f86950b22 0x9b62dd86870aea))) (q (q (w 0x2f8c2ca83d51af5 0x1c840e4819f0f3a 0x15d40a08bcb1a7e 0x418c14580750b76) (w 0x150c13688211996 0x9b602285bb0d0e 0x2b7c7ca80391c05 0xc2e2ba85bd078e)) (q (w 0x16e43068e2b14c1 0xeb482889e6875b 0x2704295830b1346 0x9b6022826d0a86) (w 0x1a1c2dd900720c9 0x9b6022826d123a 0x416c1d6cae510d9 0x9b443c86870b76)))) (q (q (q (w 0xf0c6764045808a 0xf0e0738ba284db 0x2c922f2c6db0d2d 0x2542305c6b51432) (w 0x1cea33cc9bf1c02 0x1c843d98745008e 0x50433682b70e36 0x265c0d380751912)) (q (w 0x19e430d89b71376 0x2484700892c808f 0x3a1c30585c1008e 0x166c35a85431432) (w 0xbf409d4047808a 0x1b1680389128cf3 0x2cbc305485f8c36 0x11c2dd85e50b76))) (q (q (w 0x116343804510be 0xeb2023c5371cd9 0x11602283ad8c36 0x2e242f2c03909bd) (w 0x1544460460b87a2 0x2202022c04510bf 0xd64545490b8a6e 0xe0c81f838692eb)) (q (w 0x5ba572cc2d1517 0x2b7a04dc09b01ee 0x32c2592c5750b7a 0x94c0e34b2f8b92) (w 0x2e2e2918d6696a7 0x1142a18ef51381 0x1b64597406380c6 0x2e8e2448644965f)))))) (q (q (q (q (q (w 0x416a597cb2f10bd 0x254c5e5c6870b92 0x1160228063165e 0x3f0a031c6db1fb5) (w 0x2cbe29b85230a66 0x2e22644c2871859 0x1d4a6b3c5750376 0xe226bdc31b0652)) (q (w 0xf4a644c3831912 0x15444544deb88a2 0x322410e8fae9c57 0xadc16a4ae595ca) (w 0x39b625684289913 0x416a77ac5c91181 0x409477a88c10d0e 0x3b945e5896a9deb))) (q (q (w 0x44477a871b13ea 0x3b9437e4bcb808a 0x2f2c7f1871b13ea 0xe225e5c0450222) (w 0x3bd619182db046e 0x3b9a79fcfe30089 0x11479f871b13ea 0x1b847ed885e9e7f)) (q (w 0x18e5e580630542 0x24b25e5c3631abd 0x172482d8d5f8a86 0x18e03189390d0e) (w 0x268c1858f4f1399 0x1dbc5448723199a 0xc2e48e82b50ed2 0x4ec38d89f51dc9)))) (q (q (q (w 0x25827b1c11112d6 0x7241ea8be31e9e 0x27d43ce82f1167e 0x1c7438d87211512) (w 0x2cfe15a8111199a 0x25a459f8c0912b5 0x186c79f890912be 0x1147b186871996)) (q (w 0x33847ad4b3f80c6 0x11403182a10616 0x38fc44588b68617 0x154445286db0a56) (w 0x18c38e830b167e 0x222e02281110276 0xfe420480072079 0x2f8c2d783d508ee))) (q (q (w 0x1a1c4db85750b76 0xbc40e4854307fe 0x2a244fa879d1e9e 0x1d438e871b0e42) (w 0x44427086c5199a 0xc2c02282b500c6 0x3a1c4cb40459116 0xc2c36d80450a86)) (q (w 0x357a022c88b167e 0x11602289390c36 0x18e19182872089 0x1141d6804510f1) (w 0xc2e7df8888808b 0xec21d6c0d71139 0xf342208013002e 0xeec7a146c587a2))))) (q (q (q (q (w 0x40ea206c40d0816 0x684097488b821e 0x154445a412f834e 0x1b6471f8978967f) (w 0x308661082009abf 0x1140668d5f167d 0x150c42f8ccb10be 0xe0c1af8d4e808b)) (q (w 0xad40974d5f8712 0x3082097c2e7127e 0x372610c7850e92 0x72c58740dd8196) (w 0xa3c41e4f3f86de 0x320448d4f438516 0x15444554f439e86 0x25f65f0897c9ec7))) (q (q (w 0x3e1e22884730025 0x3c8a678c11919e1 0x2edc16d4fbf8762 0x1d543ff4fc39076) (w 0x401e1e98f228fff 0x804569cad305b5 0x3e667cc8206a03b 0x2fc2812c2b5040d)) (q (w 0x39ca5f8c6750cee 0x18341e385cd1e26 0x40ee26284d69e27 0x38c3e4503d8a46) (w 0x3d3c06d804aa07f 0x1db454487450fda 0x6ba06dc2b50ed2 0x2d4475e40238046)))) (q (q (q (w 0x24455941af8276 0x1d763ae813a9567 0x414615a811101ae 0x417642980711345) (w 0x896110822506f5 0x215a831c0091bad 0x1372832c1170222 0x3400983b501fa)) (q (w 0x185c3628441002e 0x39746eb84d68c2f 0x34cc7a750678d92 0x394c3f287491682) (w 0x74415a81a7204e 0x41a65a88f4ea04f 0x4fa835c0d71cc2 0x175c34a5069a0d2))) (q (q (w 0x32343f38b96a0db 0x40e681c81408fcf 0x39ba837c32501ae 0x19d48334e6f8a6e) (w 0x207c20550678ce2 0xbc433485a2903f 0x390c33685a395ba 0x390e6c58cc495bb)) (q (w 0xd2434c8bd71a61 0x41c61dc882c9a63 0x160a646c1d11919 0x18520d4c1a9077a) (w 0x4440d74583867a 0x148c2998f408c2b 0x66c1a482dca0e7 0x39748035075832e)))))))) (q (q (q (q (q (q (q (w 0x44456e50078a56 0x135a56ec1d107b2 0xfd42db50778762 0x15920f6c63703da) (w 0x2fc07e4637892a 0x41ee2958ecaa0f3 0x3d6a83ec4a10ac9 0x2de46664bb19762)) (q (w 0x41fe73882ee96f3 0x401a840c1a720dd 0x19ec79150838cf6 0x421e338905aa10b) (w 0x3ace2958eb31935 0x312c36685892109 0x3b7c79150858a56 0x185e29586c50c2e))) (q (q (w 0x4c76fc4410769 0xf0c60e867b0a72 0x14ac36286171e46 0x1b3484290868a73) (w 0x1f7480546178a56 0x19b4687500b8422 0x1446288855aa10f 0x9f41c35089890e)) (q (w 0x954016508b86d2 0x358436640b18162 0xe8613d83a09ac3 0x14426c9cd931195) (w 0x37240b745118916 0x1a44e947758eea 0x330e0348cc293a7 0x28726e4c0691729)))) (q (q (q (w 0xe221efc62507be 0x137a194c3290506 0x1bd43c4462581da 0x423633f85968f13) (w 0x204a81fc0f1207d 0x440cb81991e52 0xf02409c0150016 0x3ca620584070042)) (q (w 0x423e06c80d10e05 0x42462ea83c70845 0x1672134c5d504d1 0x2b7a271c66909c6) (w 0xa42bf50938baa 0x425e00683b4a12b 0x3c1a84cc3d914a9 0x15420f509b81e2))) (q (q (w 0x1b8483d509d8852 0x427e2a888b6a0f7 0x2022850c3250705 0x128c00650a381f6) (w 0x1ac6b150a5892e 0x429e06c87009ac7 0x42a608783e117a1 0xbae5e882eb0b49)) (q (w 0xbaa855c3711169 0xa3466342eb9536 0x42b61928b1c998f 0x2cfa857c543132d) (w 0x152445850b18a86 0x42d630d8878a167 0x299a833d0670d29 0x29bc4a150b786be))))) (q (q (q (q (w 0x42ee30d885ea173 0xadc58e50bda162 0x42fe1418d4f185a 0x32dc7d2857d0401) (w 0x1e743a2848d0516 0x28dc103457d900e 0x80251bc3250712 0xd944834fa580da)) (q (w 0x20ee41d8b68a183 0x271a5b4c327164d 0x3ec63850c3987e 0x1f844128de4a18b) (w 0x17bc2f481a71a2a 0x24cc6f28964a18f 0x432e1b588baa193 0x1a4417c868309e1))) (q (q (w 0x393c2d050cd824a 0xf5452e85ab13a2 0x17b42f585ef09de 0x43341ac81c9024a) (w 0x25344ef81251f26 0x282486586d48b43 0x15942388db68b57 0x277c34886d90a56)) (q (w 0x1e8a2f6c94d135a 0x37141f38f4d1b62 0x32763198c9ca197 0x24cc37390c712c9) (w 0xc5c2848b570aca 0x245c3bc86bb0d72 0x17744e889c713b6 0x171c2e887a30bae)))) (q (q (q (w 0x17a46e284952196 0x432e7a685eb0bde 0x67c18b8b3b1265 0x27ec10086bb1bca) (w 0x191c40588030e92 0x17a448b80750516 0x1e8a867c5eb0bde 0x232615f88c91bc2)) (q (w 0x20a43c28f471175 0x23244998de5064e 0x278c2f785e9219e 0x277c865899d1e9a) (w 0x16ac40e48c993c6 0x1b8c2b285090d72 0x17a446489db0936 0x25944f185eb0bde))) (q (q (w 0x21cc2f689df179e 0x16864a689ad0b42 0xf3c1e8851d1b09 0x379c3d18e5d0792) (w 0x130c5638db71d4e 0x60472d45ab91ea 0x1a447a685aa8bdb 0x16844a689ad13be)) (q (w 0x16ae1b58b688b43 0x3452464c5491175 0x23244dd49338fba 0x287454e8d1496d3) (w 0x2da268ac5eb034e 0x23dc35d45a18b42 0x72c4de4b698576 0x1e9c28680dc937b)))))) (q (q (q (q (q (w 0x27a206ec0cb0df6 0x379272dc9c30dc6 0x282441486d50c82 0xb54822875b1682) (w 0x135a822c6a1056a 0x28da84dc4df2136 0x15bc2c950cb8516 0x1fb40fd859f033e)) (q (w 0x6ac60250cf8e8a 0x1f743f68e5318ee 0x1a8c27487b50f72 0x17ec35d8df10cca) (w 0x20743ed8dd507b2 0x26f415182f08f73 0x31de15a80d101b2 0x37c61b781d52011))) (q (q (w 0x16bc2d6805f03e1 0x402619c82a483e3 0x2be2622c2711889 0xc340a950d18ce6) (w 0x1ab42628c9b0a0e 0x15a435686cd0a3e 0x67434241538a3e 0x186c4d9430d8336)) (q (w 0x43561f384eca1a7 0x130c7c880fd1935 0x130c7c88beca1af 0x42f470089b321b3) (w 0x1a142d38576a1b7 0x11dc32e45a789da 0x2f165e28f4ea1bb 0x3eac1d88d491ed1)))) (q (q (q (w 0x4c00b800d1b36 0x2cf63488b3c9ed3 0xfee238801307f5 0x5c22083b11ddd) (w 0x39462538e510026 0x3efc009852b0c6d 0x13d27dfc6e102a6 0x437e00884410256)) (q (w 0x436c86f84c31f7d 0x3efe370815320f6 0x330636486711981 0x41427dfcec11f7d) (w 0x49c1d850518666 0xccc78050df8252 0x4fc00f813a9e03 0xcac18e8e46a1c3))) (q (q (w 0x33448708702a1c7 0x1dec3bf89f50e3e 0x1bc637886d0a1cb 0x439e362852909ad) (w 0x2e22820c3312081 0x13b262dc1bf18b6 0x13b2874c6770d06 0x1b52875c3b3076a)) (q (w 0x394461250ed8c42 0x1a8421d4c259cee 0x292c16f4e5186ca 0x43be1658317065a) (w 0x314a878c5bb0b29 0x1b9458b50f38a26 0x1a9435188f6962f 0x43de14585f0a1eb))))) (q (q (q (q (w 0x4b23dcc5710f71 0xad45d850f9817e 0x1ecc50b8d0e9763 0x4ec38e871b1512) (w 0x103c4884a1781ae 0x6640ce85b29a1f 0xfae471868d07d6 0x2c72735c5cb1cd5)) (q (w 0xad40d390fb864e 0x176480b50fd86ca 0x405e1549016a1ff 0x1fea880c7870e9d) (w 0x8c2881c8fb0c46 0x8bc0cb819b0446 0x231c2e483ea8463 0xfae311892711de))) (q (q (w 0x175c81990fd0f51 0x1f643d583eb0f92 0x2c00a8c970732 0xfae1ff84e10022) (w 0x5451390492205 0x2042881c0110016 0x440c481823107d6 0x4400580150f62)) (q (w 0x43fc3e443eb8d12 0x81c5d0827b118e 0x1e145a089fb0702 0xc9c36a8835105e) (w 0x1eac4088365056a 0x325c1cc82310fb2 0x1ec435086b507d6 0x43fe008800b002a)))) (q (q (q (w 0x17d43c285e71b25 0x33140e8828b0fe2 0x1eac3fd88fb06ca 0xe6451390490fb2) (w 0x240c53b87a9192e 0x2c00a87b121fe 0xfae1f586890022 0x204a2f3c3631145)) (q (w 0x3faa2fac27b051e 0x1ad449388eb0b76 0x23ec0ce81970446 0x2dc012873c9027) (w 0xb540fc825d0092 0x2d041c08ee5160a 0x43b441a87850ee2 0x23641b282b51656))) (q (q (w 0x3aa0fcc3270d42 0x30a43ec40eb86ca 0x30a6008800b002a 0x1eac3d481a701d5) (w 0x2cb43e485cb0bb2 0x2364008800b002a 0x204c3d440eb864e 0x3ac47785c10b92)) (q (w 0x3ae008800b002a 0x32cc07582311195 0x2c00a87b10d6a 0x1db2075cc290022) (w 0x3d9c1458623205e 0x174c61f87a90ff6 0xd94008800b002a 0x13bc54d8f828463))))))) (q (q (q (q (q (q (w 0x152479e8aab1002 0x166c31185df0bea 0x1eac47d87ad09c2 0x17d6008800b002a) (w 0xa2c51b8ec51101 0x17d447785c90f52 0x239c47d82310f56 0x1a248238e130d36)) (q (w 0x1eb464c8811056a 0x30a400a800b0022 0x17d66008be28463 0xfac07582311205) (w 0x4400580150f62 0x3d9c6c58c8c81d7 0xfae2a188e68463 0xd9411888c71d3e))) (q (q (w 0x1a2c1bc8ce89103 0x4400580150fb2 0x240a1bcc22f0452 0x40cc36b87a921fa) (w 0x440058015148e 0xde444088df0bae 0x204407588e30f62 0x5400580111932)) (q (w 0x3c740fc89029103 0x23fc34385c10b5e 0xfe44778199033a 0xde42d985af0c66) (w 0x220447786870b82 0x3ac3d8819d0332 0x4447f8c991022 0xfe20fcc0150016)))) (q (q (q (w 0x16bc319864d1d0e 0x664008868717c6 0x6740cb85cb0b26 0x3d9c0eb8fa887f3) (w 0x1dc45a08b1115ea 0xad435d88290f0a 0x1fec1bc83650d42 0x1834481832707f2)) (q (w 0x23ac2e585930bf2 0x23640ce819703f2 0x204407588e30f62 0x2c00888ff1932) (w 0x186c1f541f9802a 0x2cb448180eb11c6 0x204446c87b106f2 0x2c00888ff1932))) (q (q (w 0xde60fc88fb002a 0x216a1f5c3270701 0x172454b437986f2 0x6740cc80111faa) (w 0x16ec7eb8be287f3 0x204c85e89028b67 0xde447783f90f52 0x238c64c881103f2)) (q (w 0x1ec442d88ff01d6 0x3ae008800b002a 0x6740cc80111921 0xde64428b1483f3) (w 0x15521fcc44f0e21 0xdac45145558f4a 0x1e961458e508c67 0x204e0ce81970b25))))) (q (q (q (q (w 0x165a440ce8907a5 0x28de0ce81970c1a 0x6740cb85cd15bd 0x30061998018952f) (w 0x239a614c75f1585 0x3ac53486e70a92 0x32442a888e29923 0x2c648c98f1146)) (q (w 0x2b7a64bc011002a 0x15444574f1d8ba2 0x3db41568bd09f53 0x232a156ca090c46) (w 0xc9c6c94c999932 0x365c1714fd7862e 0x6740cb8bb49fd7 0x3cf67fb8f3c976b))) (q (q (w 0x2ed62c98bb50c39 0x228a7fbcd8f1859 0x3e41ab502f8a92 0x364e4658d9305c2) (w 0x40ce3bd8a091ed9 0x65c0cd82231b25 0x88c5da4d93845e 0x2562111c19d032e)) (q (w 0x10e43594bb58666 0x8bc34482c9061a 0xdb46a1422f8986 0x167c6ed859ca1db) (w 0x6740cb8f1c9bb7 0x43f61458d3e9e3b 0xad43ad904f0ec1 0x43fe65987d4a09f)))) (q (q (q (w 0x2fe2881c6e71459 0x1a2c6748bf99412 0x409c45e87d90fb6 0x240c2fd91030f52) (w 0x1a742e387fb0c36 0x5481788e70dce 0x305a882c0110016 0xb743ec831703a2)) (q (w 0x1fec88288cb17e6 0x186c34e89030b8e 0x66c00a91030f52 0x1b9c0cb80110016) (w 0x39c2882d02f11ce 0x394c35d8f6d047a 0x1f744fd88331baa 0x1fa43f6854f0a96))) (q (q (w 0x1f6480086a10ae2 0x1a1c34588e30ff6 0x2c00a869914d2 0x17ec47a88d90022) (w 0x40bc473861b1206 0x1eb481788e70dce 0x54008800b220a 0x4400580150f56)) (q (w 0x441e29684dea20b 0x1ea456e8a690fa9 0x1fec3ec8c9711e6 0x239c3738e3f14de) (w 0x441478e87ad205e 0x3c7600a80110016 0x9ba2d9c6870b65 0x8a40ce81990c7a)))))) (q (q (q (q (q (w 0xcb47f551058d0e 0x1ec40cb819b062e 0x10ec008800b002a 0x249c46586330d42) (w 0x5478e87b10516 0x240a0cdc0110016 0x17243d4819b0c36 0x239c2d987ab220a)) (q (w 0x6640ce8229205e 0x4400580150c7a 0x6762f383868337 0x10ee1658f1d1b25) (w 0x188c3508fdd0c8d 0xd646a145b38bf6 0x1a2c67481d91412 0x974143804d103a))) (q (q (w 0x16cc50e8ba10fb2 0x188c3508b2d182e 0x1fec47a88d906fe 0x1ec449383270336) (w 0x4400580151e3a 0x54481843b1022 0x17c221dc0110016 0x1ea41458fd70c66)) (q (w 0x10ec47582230ba6 0x3c743d8863d1206 0x2c00a819b0ff6 0x40bc473861b0022) (w 0x88e28e85688337 0x340a21dc28f0711 0x22c04f45e78a5a 0x2c0cd898e813f)))) (q (q (q (w 0x13b20cdc011002a 0xecc4c786338d12 0x3a4a46cc19b076a 0x15fa475c2b5064e) (w 0xf5c53348f58802 0x340e3c38dda99d3 0x2be278ec5c71b55 0x14b426b4fdd8ba2)) (q (w 0xd9c3318bc49fd7 0x17ec0d38765174e 0x1ad47ee87ab06cf 0x33421883b70c7a) (w 0xed426b850909b6 0x1f625e2c19b0762 0x3d7415a8ced1ea2 0x2b2c5374f5d9e9e))) (q (q (w 0xacc15a87d90d16 0x32f43ec4acb876e 0x373c343868b0ff6 0x1d6c54d90cb19da) (w 0x10f421b84311eba 0x17447ca4f5d8336 0x645658f5d19ea 0x3345e287c30a6e)) (q (w 0xec41db84db09ae 0x10dc0fb82cb076a 0x263c0cd843d0862 0x10c421b843d206e) (w 0x6ac79d4acb8336 0x41da5e2cba90662 0x12da79dc19b076a 0x3d7620f8425011e))))) (q (q (q (q (w 0x3d747cac5dd131d 0x40dc1d983b10c7a 0x66c2188437087a 0x1092817cacb0f52) (w 0x14b407e80911f2a 0xecc1d884db205e 0x1ea41659037076a 0x10c421b8f3b1596)) (q (w 0x135a565c19b087a 0x28b420f8f5d0aba 0xed41d983b10c7a 0x10dc21e90370bba) (w 0x3cee4c7819b0862 0x1216242853d2005 0x32f43fd86871e39 0x1a845d3881d1536))) (q (q (w 0x3cec3d483b305ce 0x1ad44868fdd0f56 0x10c421b843d206e 0x18f41db819b0762) (w 0xec47ee830e9e3b 0xafc3428f3b0c7a 0x40dc3458acb1022 0xed42188437087a)) (q (w 0x3c743ec83b70336 0x10c421b843d121a 0xec457586b50336 0x3dea565c19b076a) (w 0x2b2c575c7c31e46 0x23646a983b50762 0x66c2188437087a 0x3c762e98af89597)))) (q (q (q (w 0x135c2848ba719ea 0x1a843118bd1103a 0xf641db863d0f86 0x4445658c590ff6) (w 0xec41da8c511012 0x10c421b88d91aa6 0x3dea5e8c19b087a 0x23646a98bd10c36)) (q (w 0x66c21e8431086e 0x23642a18d5297a3 0x10f421884371e77 0x72460b4f5d8336) (w 0x174c19682f70f56 0x29743d88de91b2e 0x186c5f987c309b6 0xafc3428f5d1e82))) (q (q (w 0x1fec5e887d90d16 0xed41d883b718b2 0x66c21e8431086e 0x1acc1158e3697a3) (w 0x1a2c15f86851bd2 0xedc2cd8add0fb2 0xc3c3424d978f52 0x37a634382bf187e)) (q (w 0x1c743d589fb1a0d 0x1f646d58ccd0b76 0x365c3fd86871bd2 0x136c28487c3019a) (w 0xecc1db84d71e46 0x31444048bd10f52 0x354c56583b1076a 0x10f4218843711b2))))))))) (q (q (q (q (q (q (q (q (w 0x23646a98f7b0336 0x66c21e8431086e 0x8ac1898e3697a3 0x394c16686ba8627) (w 0x1fa43ee89fb0e9a 0x15c42fd86a12002 0x37a662c87fa9b2f 0x1ad478e87ab1b2e)) (q (w 0x354c1d883b70c7a 0x10f4218843711b2 0x2f444088acb0336 0x38de7918f409b2f) (w 0xed41d88d9715d5 0x10c421b88d91aa6 0x3002575c19b087a 0x3d0427287b91fd6))) (q (q (w 0xe9c80085431536 0x23646a983b50762 0x66c21e8431086e 0x1eac5658bd11022) (w 0x1f0c31e83b71e3a 0x66c21883b115d6 0x3d7471b44e59bd2 0x10dc1d8843d09ca)) (q (w 0x13960cd83b50862 0x2d0454d8f7505a9 0x188c35e8829103a 0x2be42dd87fb0d42) (w 0x1f0c199895919ea 0x3c8c00c8509019a 0x18f47f584d709b6 0x354c1da83b1076e)))) (q (q (q (w 0x10f4218843711b2 0x1ea45e888110336 0x3d02272cacb09ca 0x10c421b84e51e76) (w 0x13964c7819b087a 0x2be2274c66509d1 0x204620f87b99d72 0x11540e080310845)) (q (w 0x108e57c859104a6 0xa9e37484b1054d 0x136a19dc4bb0675 0x4843ea44b181e2) (w 0x1dc3ea44bb823a 0x2143ea48d98102 0x34437c4acb80f6 0x15c41338dd095d7))) (q (q (w 0x30065108cc897a3 0x365e1968cf58d82 0x1636744858d09b5 0x2e641034dd185ca) (w 0x3eca5ccca8913f6 0x170a6f4ca8913f6 0x1a5271bc0d1034e 0x19d433d84591c0e)) (q (w 0x281e26c84df140e 0x299a440c88118a1 0xc8419a850d0a2a 0x3ae65b682009c0f) (w 0x121c78ec50f0ab5 0x32761f88c9c9e77 0x137c768803d0389 0xf1c7838e4a9e83))))) (q (q (q (q (w 0x3d0401c81c50ba2 0x2df60e88b7c838b 0x17925bcc2b516f1 0xf1c78345e5807a) (w 0x3d7619390389e83 0x1a2c7bac6e51c59 0x3d067a08e729ef7 0x168e0e883d90b45)) (q (w 0x3c40188c850bc9 0xfae14583ea9f2b 0x2bda7d9c5d91bd9 0x199c5d050038ae2) (w 0x1f845a0882505a6 0x40be2fd8e530fca 0x130c01e803909b5 0x147429483faa0ef))) (q (q (w 0x13ba1fdc5690ad6 0x1d46b4510588ee 0x194024813e9ad3 0x40c68188daaa213) (w 0x2db603a8b6d172d 0x1a345cbc3f109d9 0x404e2949012a217 0x31605f80c502d5)) (q (w 0x443606b833305b5 0x36e20acc50102b1 0xc7c4de4db9898e 0xcd430186c0a21f) (w 0x9461288cd2a223 0x3dda1e0c4450781 0x69c8014cd38dc6 0x400e2ba90f09eef)))) (q (q (q (w 0x1362258c3c90961 0x74455050f18a4a 0x413a550c57116aa 0xad41038aa1077a) (w 0x2a860769106840f 0x1362883c52d0acd 0x3962889c4c701d2 0x30c1d951158bae)) (q (w 0x35c58f40c38072 0x11bc36a5117856a 0x34c0248a0901ba 0x3a4c28a877b004a) (w 0x2e4c1c190fb163e 0x445c35082b5159e 0x3a2a024c32d06ca 0x34e72e84db0ac2))) (q (q (w 0x376270861b1869 0x27d461f8f6713b1 0x26d2745c77b139e 0x286487dca6901ba) (w 0x446e30d85572233 0xd9488ec2b5163d 0x446c42280cd223f 0x446e30d80ed0e5e)) (q (w 0x276448f82311369 0x3a7c53489a5139e 0x396c5238cd31882 0x8c630d855713d2) (w 0xa2c7cc8e8b0701 0x32cc61a4e8b856a 0xf4a890c61b0ba6 0x1a2474480d314ee)))))) (q (q (q (q (q (w 0x26d453484c3177a 0x446c30d912101ba 0x13640198aa681bb 0x14b45508e21029a) (w 0x21147454aa782f6 0x3745538231123e 0x186c481911b06ca 0x8c62a889b481bb)) (q (w 0x230c2a88f111369 0x37630d80dd12aa 0x15844618a7b0461 0x29dc4c28fe7029a) (w 0x374397893b0d32 0x158451642318c36 0x28041e987c71d17 0x19dc74484d918a2))) (q (q (w 0x24ec77682310cea 0x8c630d80dd0e5e 0xd941c090cf0f01 0x3bac71381d10c46) (w 0x34c4ec8955062e 0x1a2c52686931d12 0x1cbc33a86770d0e 0x1aac72d828b0dc6)) (q (w 0x247c2ab80dd1276 0x307a349c61b0462 0xec420d80c70b1a 0x15840a38e21029a) (w 0x37fa20dc4d918a2 0x2d6460f8e211c3a 0x106c34184c7076a 0x3e5463d80d28837)))) (q (q (q (w 0x1a4c34d80d38836 0x24ec39782310d56 0x446430d890301ba 0x13ca06ec5570c36) (w 0x10e429d4231823e 0x1744781441b885e 0x35241f3800c8d27 0x144c52584d88e5f)) (q (w 0xd344954d498a12 0x37fe1e68ea2869b 0x3e8a751c3650be1 0x31847b84f038a3a) (w 0x282c7b64c618b66 0xe8c18b83590d76 0x17ec630827b074a 0x11c42774c618d42))) (q (q (w 0x28e41e38fdc9f2b 0x28fa7eec6750ce6 0x3312697cd2f0516 0xdac5684e4f9c9e) (w 0x20ae4158f6c9fcf 0x2c9a867c32d1fcd 0x3b45534d9f9b3e 0x446e1bf8ceaa233)) (q (w 0x24b4453c549114d 0x448e7f68646a243 0x1d3a892c7871b21 0x33bc7274d039a06) (w 0x33143f8877103a2 0x191c0e68bc2998b 0x28244038c751a86 0x1e042a685531536))))) (q (q (q (q (w 0xa2c1b583870ef6 0x24ec30d912099df 0x393e2ec8e589a87 0x13b407f83d5103d) (w 0x44a600380fca24f 0x2d12895d0791ae5 0x1e6a5a2c7710fd6 0x43547d1479b851e)) (q (w 0x384434484c31472 0xdac51f512d9252 0x24c46978d42a25f 0x390c5b24905920a) (w 0x390e5e7834c9a5f 0x28720e3c29f038d 0x208c54d87df11ea 0x207247ac571103a))) (q (q (w 0x26f27a4c8291e92 0xdbc19b51318576 0x1b94620513386da 0x20d45a28830a26b) (w 0x3fc4324b458daa 0x44e61dc8bbca26f 0x2a6c892d1251bb5 0x44f62ec869ca277)) (q (w 0x24b289fc2850c95 0x229e49c88a71c86 0x24b614d833d1aed 0x3e8a525c15b1495) (w 0x2fc2784d77a1ce 0x371c06386849c87 0x130c72184d909fe 0x3272063c5750d1a)))) (q (q (q (w 0x183c7c544ff8d1a 0x19e42ad4c9d8d8a 0x136472e8fca8cf3 0x35dc28e84c91d4a) (w 0x35de34684c32216 0x1bea063c009018d 0x383a721c06b00ca 0xd948994e0f8d22)) (q (w 0x3e8e1b286d49f17 0xb227e5c0cd1779 0x61479c51338872 0x2a6c50489e09e73) (w 0x1b7c49649e18c46 0x13b41ea859c925b 0x3e8a334c4b90cd2 0x21c70b4a05940a))) (q (q (w 0x13fe2dc84fe9c2f 0x85a12ac2550141 0x13020e3c219038e 0x399a05cc4f90172) (w 0x49c17d44c187ee 0x160a733c691058e 0xfa484845838dbe 0xf1c546509180fe)) (q (w 0x30ee0788c3a951b 0x29a252cca590c89 0xdfc50e51418dde 0xf4c05f8430a287) (w 0x45162618e5d14f6 0x379c8a284571e05 0xffc3198ea710ca 0x232c8968d772216))))))) (q (q (q (q (q (q (w 0x29a445386ef0986 0xbba22bcd430d6a 0x20c43b887eb205a 0x24841b28fa3106a) (w 0x450c49785d314ba 0x219448283d501fe 0x248c35084c30c66 0x264c6a188a7126e)) (q (w 0x33e222bc4571262 0x1b8c89048a78fba 0xeca22bca6908ae 0x3be47538865017e) (w 0x241672e8a7b1197 0x44a2490c7230281 0xec2834923801e 0x115c49c403b89ae))) (q (q (w 0x24be1e88d2288af 0x2c82482c4c31209 0x27ec695493193fa 0x113c3a549378fba) (w 0x1aec35e854f185a 0x2824414854b0daa 0x24e6350875b1682 0x11824c9c0d915d5)) (q (w 0x35c4474035806a 0x24ae495846190d6 0xd721dfc021077d 0x1dca080c101020e) (w 0x1462083c17f0a5a 0x2b121aec51b0856 0x2e241d8442b899a 0x13943e444cd8b2a)))) (q (q (q (w 0x133626681bf0a33 0x7be34783f703dd 0x82a0cdc19b11f5 0x2e34664451b95b6) (w 0x399c6388bfe8d1f 0x2d245a14773857e 0x2a3c36a47c9975e 0x27f60948c6491f7)) (q (w 0x327a547cb8d15d9 0x2b1657981ff1902 0x248a56dc6c50b21 0x131426d84d70a4a) (w 0x38c078843695d7 0x2e3607490a29687 0x39da638c289177d 0x1b8c71f4c818312))) (q (q (w 0xbbc0ed82f0993f 0xe0411d86ba83b7 0xa5c0594d238656 0x1474294890c852f) (w 0x28de51b819a9a57 0x41ca54bca970335 0x16fc6b34d778a56 0x3c0e80b819a9acf)) (q (w 0x30a25dc1250975 0x3cc5c640c3832e 0x91e83a8246971b 0x3aca80bc52920f9) (w 0x1b6430b4eb38db2 0x316e07d8c5a8c2f 0x1f22118c4cb0461 0x2cd459647c986ee))))) (q (q (q (q (w 0x2cd60908e18965b 0x1ffa162c2c50625 0xad402543138bd6 0x1ffe2208f688097) (w 0x170a440c0f31101 0x3e43ba45c381a2 0x386604884268eeb 0x11f27b4c5e92191)) (q (w 0x3428c502d8936 0x31be1108c6ea0e7 0xecc1da8b3d0fb1 0x3f963718fe4967b) (w 0x22e283ac5491171 0x1a244d5907d8aa2 0x15b2851c99b14ee 0xbda20cc4d70832))) (q (q (w 0x34640fd50c9975e 0x28561998a1483f7 0x346608f8123101d 0x40de24e84a7206d) (w 0x413c010801f15ed 0x7447c28b0503fa 0x7e0d38571056a 0x19d44798a011101)) (q (w 0x2bde49486990cee 0x28244d78fa303b1 0x20741408287009a 0x33fc52185b32236) (w 0x2a9c7768ca91332 0x31644cd862301e6 0x256c4ce88df03ee 0x1a8437189a10dce)))) (q (q (q (w 0x3bb649486d9134a 0x250c3438ea31335 0x34c6548a5d0d36 0x269446f80f3154e) (w 0x256c487828b0db2 0x3bb437189a10dce 0x2bdc3554eed9252 0x312a494c9291dda)) (q (w 0x356c7d14af78dba 0x39c76a4d5b86ca 0x3bb62e58ea89dab 0x395c7ad846b1ce1) (w 0xe7a235c9f50f66 0x252272bc3470dce 0x44864aa893d2236 0xf0620583c10811))) (q (q (w 0x2812204c5d71d51 0x1fc43f687711066 0x9ec109440b86ca 0x2f0c6ce8647033e) (w 0xf542058a1c940b 0x1a24278863301fe 0x130c74f89e90c46 0x42844f0877aa253)) (q (w 0x14b4319889f07aa 0x130c6f08e5d1276 0x155c50c88c306d6 0x42864658d728c67) (w 0x130c89489550c66 0x3a7c4f48a771206 0x27642ab8a691432 0x1a6c2e989cf18b2)))))) (q (q (q (q (q (w 0x18ce48f8c350d12 0x2c327ddc1851f75 0x44dc1795129851e 0x21ea896c9f506ca) (w 0x3daa68bc0dd1a2e 0x404c61584092266 0x155c72d89e91882 0x44ce7ee8bf49ed7)) (q (w 0x27643118cc5139e 0x18cc65a8a2713d2 0x44b439f514386ca 0x2bb4461512d979a) (w 0x147418751458ef6 0x350c15989050b4e 0x45144fa8ee505de 0x44b40e889d9187e))) (q (q (w 0x3dac6598d170516 0x30cc4da86890986 0x240c1b29143134a 0x37443d863303ee) (w 0x1a642b08904861f 0x240c61989b50d12 0x1884591430f861e 0x2c8e3118cc48b4f)) (q (w 0x744619c6231689 0x2b745e789b49a2f 0xc3c4b680dd10f6 0x2f3c4b64f6b8c66) (w 0x364025512d861e 0x1d143b48a891e9e 0xbc4025c76d0fda 0x451650c8698a287)))) (q (q (q (w 0x230a8a3c557061e 0x26d431981d11c2a 0x32f44e74e15a25a 0x18cc65a8f0913d2) (w 0x26942ab830f1432 0x38543b687ed1ed6 0x27643439146861f 0x2a3c461430f861e)) (q (w 0x67c07f8eb89c2b 0x1a2c5848c8f1ed7 0x21ec03a830f12aa 0xdf44d2863301ba) (w 0x26d472a88c2a25b 0x1d1c296872314f6 0x24ec06b8f5f113e 0x21ec03a828b225a))) (q (q (w 0x269431989cf01ba 0x396c5375147819a 0x452618789550aae 0x45228a5ca1914dd) (w 0xc3c4aa914b228e 0x354443d51478aae 0x3546319828b01ba 0x1f0c63280ff1c29)) (q (w 0x44b434d80fb0bbe 0x35446a182bf1086 0x1a2c0fb863d0516 0x21ec31989a500ea) (w 0x25548a589cf01ba 0x350e8a38557061e 0x155c6a18e5b21f5 0x3be446587729a87))))) (q (q (q (q (w 0x230c1b58d550392 0x21ec03a868b1206 0x452c14589a501ba 0xafc86286330aae) (w 0x30d418789551a86 0x1e263c483c08ee7 0x1d4461810b151d 0xa2c4d280dd10f6)) (q (w 0x155c18789552296 0x14b44824d518c66 0x3fc2784e159206 0x227c06b813721f7) (w 0x2bb43bf871f1c2a 0x35444da84c31186 0x1d434587731276 0xa2c06e887b134a))) (q (q (w 0x155c18789552296 0x396c71647738c66 0x155c6a1877313d2 0x1dce18789550d16) (w 0x273c3118cef1185 0x452c5138bf513b2 0x1a2c31985571322 0x45243b9830f12aa)) (q (w 0x18ce2968e64861f 0x1dce262851d1c95 0x283a49dc1a50e05 0x108a4c8ca010d06) (w 0x28062ba8b25078e 0x368a592c6fb1ea5 0x289c61f88810d06 0x131428e8a1e9103)))) (q (q (q (w 0x270c18789ea9a87 0x31ea6d1cd711aa3 0x38560798c3b0062 0xafc07780e117fd) (w 0x3c5e0918f169cb7 0x387a557c2bf155d 0xb7c1708317033e 0x274c0a04e1f8bf6)) (q (w 0x181c5a549d38276 0x3c725a5c2830656 0x150429e842d197e 0x3d4e1478bbe9e3b) (w 0xd32046c1830119 0x42c347434d88ae 0x1a3e1f78da888af 0x34144e9878f077d))) (q (q (w 0x1a6a1dfc88b1a22 0x7342cf478f9cf6 0xaec74946278c4e 0xf3c26f4d05863a) (w 0x34463718a68879f 0x42826d4c0890851 0xbc5de4e7b8986 0x135c0e28f36a143)) (q (w 0x3c1c0188ade838b 0x36946434f378cfe 0x28d26d2c32b0506 0x337251ac32d0a26) (w 0x168c335866d1452 0x28a61b283828cdb 0x441c2b3850906f1 0x44b6301913e86f3)))))))) (q (q (q (q (q (q (q (w 0x7d2500c5bd1401 0x39c47e7513f80a6 0x14b482f514794ce 0x1106220872ea0bf) (w 0x1b941cf90090745 0x24b457d82a4a013 0x61c1a48f7d1f6e 0x1b7c35589b2854b)) (q (w 0xa9647182a502aa 0x294c496c18702a9 0xaa447e865a94a7 0x210c565465b868a) (w 0x173c07981551bc6 0x311413b8ab30cb6 0x294c5a4892d0746 0x9de15482a511c6))) (q (q (w 0x9de13b86e902a9 0x7ea152c6a115c5 0x7ee0e587710e92 0x354a1d1cb490699) (w 0xd3228fc51f0a5e 0x112c59c452f8692 0x23f671189a68cb7 0xbbc7b980b71905)) (q (w 0x1dfc4fa82730e86 0xd94145877b0efa 0x3e644b98387056a 0x26b41b2828b056a) (w 0x24b42fe8d8e925b 0xad41b08f991f5e 0xd941458973135a 0x1c040338d54925b)))) (q (q (q (w 0x3f1c4ca81a9137a 0xaec7e789b30ea6 0x26b4333866b057a 0x17fc59189ab12e6) (w 0x1dec50485fb136a 0xa2c1c3877d0fba 0x15ec203406786ca 0x299c1f284f90cde)) (q (w 0x25cc36a846f0c7e 0x1dec50487850bfa 0x1d3c3c3877f15de 0x147a1f2c5ff135a) (w 0x1a9c3648bc308c6 0x17e44b983e50d3e 0x26cc7e389950db2 0xf962fd89b51356))) (q (q (w 0x44c38c8fa50df5 0x25cc4d687a70aaa 0x14c444741138bfa 0xc2418b831b0da2) (w 0x26bc314811309f6 0x3f1c4ca83e50d52 0xbbc0e781cb0db2 0x26ac2ab8067159a)) (q (w 0x17ec4da85f91646 0x1dec50489f50efa 0xe1c3bf89b30e86 0x19e47e83650516) (w 0x44e2ba85b91c51 0x3532184c6dd1545 0x1b542378a671f9e 0x299c1408d4c8637))))) (q (q (q (q (w 0x101e260851887cb 0x326c7c880e30a31 0x14a41e744f98986 0x147e09184c0879f) (w 0x44c20a2c1451831 0x131413642bd857a 0x22c2136c4d909be 0x26822bdc8bf1bde)) (q (w 0x36c44645b9995a 0xe941ac8179161e 0x9ec00f8317073a 0x18fe48781d10bee) (w 0x18fc337c6ab0699 0x26642ec91351336 0x250c372869d0b96 0x2c3a2dcc9a10b72))) (q (q (w 0x5e41ac889b01b6 0xc5c13d83a5073a 0x27540e8801f0bee 0x28b42e389cb1236) (w 0x18fe6f7869d1e12 0x1aae4df85490af5 0x1b9c364cdbd137d 0x16e46f789510c7e)) (q (w 0x47c2a889b08c7f 0x299471047199bde 0x37f46f787190a32 0x2f5c65c4719869a) (w 0xd266e783490db6 0x52c2bdc7190af5 0x1c662dc863f00fa 0x1464070857b028d)))) (q (q (q (w 0x18fc1a68dfd0e32 0x1aaa2bdc5b91bde 0x37bc2bd863f830e 0x50c4f8457b8b72) (w 0xafc1c8839705be 0x18fa1c8c68b14de 0x7ca31fc5b91bde 0xbe417d8377144e)) (q (w 0x249461c8519058e 0x18fc78c8def0d16 0x532355c57b0b72 0x47428c8087207e) (w 0x18fc78c8def0d56 0x1b222bdc57b0b72 0x29aa2dcccad17e6 0x1b9431fc8b10aa2))) (q (q (w 0x103c48d46ab9bde 0x1c662708efd0732 0x26c4529c551117d 0x15aa535c71914cb) (w 0x106428c851d1e3e 0x237434e8675141e 0x26fc88186e70d32 0x1aac4d0887714d6)) (q (w 0x366a20cc57b069a 0x1b9c6fa851d0a52 0x2a8e3738e868d57 0x268437386ab0ad1) (w 0x12c6a288be8d57 0xa4a559c2b503a2 0x1aac3644ae380de 0x3dc07385188d57)))))) (q (q (q (q (q (w 0x399476a843c95f7 0xb161628dc10d66 0x2e7c28c80f70325 0x66c2618d59058a) (w 0x289c3458bf50aee 0xb1607b8a0c8327 0x17745298cb31361 0x2c8e0e891428d67)) (q (w 0x2b8a59ccdef0d55 0x17a411d8f3f0606 0x3e14025801f03fa 0xad40d390270bee) (w 0x1d9435c430383a2 0xad40258f6695c7 0x2e7e59c90b29693 0x172c4cd83031331))) (q (q (w 0x35144584bd78b82 0x266415a81d10096 0x172c4a1899b121e 0x32bc6568c410bb2) (w 0x1aac3728419132a 0x41043af8f2c8097 0x31166f788689833 0xa9c26c8af30271)) (q (w 0x1c8c50a888d0a5a 0xbc43b4876f1512 0x19d44cd89a503a2 0x44434a8bdf217a) (w 0x243c5eb82b50dca 0x311459c89971d3e 0x1064355857b173e 0x1aac622804b06fa)))) (q (q (q (w 0x2ce485c8b390af6 0x9aa025c6ab0dca 0x2bcc06b8a150212 0x6040c4888d1162) (w 0x62457942a7856a 0x22c42a489f7132e 0x250c2ec890f03a2 0x266c6228a6f0d3a)) (q (w 0x12c6f786e51882 0x29ac4df44198af6 0x29ac43b46aba206 0x1c8c09c8e2693ef) (w 0x1bc5b2876f141e 0x275433a867706e2 0x3a1c34c88bf10a2 0x26fc37381891e12))) (q (q (w 0x444355891b13ee 0x106443b89a10096 0x1c644df404b8af6 0x268402589b1179e) (w 0x12e2bd841910ee 0x106402585b912a1 0x1be5ec89be8097 0x16e634584190a86)) (q (w 0x64c44d8c292219 0x246c0d38bcf137e 0xe644e58f5113d2 0x1a2c2dc89b114ee) (w 0x15ec20c88771342 0x41320c9c04b069a 0x11742c845b98c36 0xf1c0e2867321a2))))) (q (q (q (q (w 0xc0c4e585d117ea 0xdf42dc8a2713aa 0x64c4a886b31236 0x15ec43b804b069a) (w 0x2c8a0e2c4191342 0x2acc4ea45b9856a 0x26c41cc89cb1dee 0x2544359891b038a)) (q (w 0x21dc025834d0326 0x12e2bd84191342 0x279a0c9c1811d2d 0x41c426f41c58096) (w 0x1462355c5090d6e 0x1ade6fe8d751e2e 0x2ef238cc3e9083d 0x132c40b48519cbe))) (q (q (w 0x30e428c82c70322 0x6460928f17124a 0x132e02f80530841 0x146240bc05d0841) (w 0x3b52492c129024e 0x14b444d49f78a5a 0x2ace22e861e94d7 0x36da579c4c31471)) (q (w 0x13243974b2387ce 0x2ce6348812717d2 0xc5426e90631e5d 0x5b60b6867b0a0a) (w 0x19d4263812d1edd 0x13760178436862b 0xdce384877706e5 0x400a282c6e50c71)))) (q (q (q (w 0x16ec2ba87779fd2 0x32da5ebc1c1173f 0x21fc310848d1c62 0x357a43fc5bb0aea) (w 0x38ba5f4d08b1f5e 0x182c58183d108ba 0x21fa581c5bb0aea 0x54a43fc79d100e)) (q (w 0x199c5c24c298db2 0xa2c6648b290efa 0x199c6f24b85864e 0x11436c89a6988b) (w 0x32de2a888569907 0x2b9265cc30f1385 0x3ff456b4ae59b1e 0x1c9472a88a89aa7))) (q (q (w 0x89a6afc90700ea 0x137c06680f9194a 0x357c3f2857f0772 0xa2c4a485fb0d6a) (w 0x1a84593457f920e 0x179c4548ca506d6 0x17ec35a857f128a 0x365c443457f9292)) (q (w 0x241c2bf85090a5a 0x191a2bfc9490bf6 0x201c5e68a55185e 0x208c412874915de) (w 0x1dd418b8ba11052 0xee4605883f02fe 0x241c07c852d09be 0x1dd61ff89490bf6))))))) (q (q (q (q (q (q (w 0x221c5d08a21177d 0x331a3bac775194a 0x1aaa52ac28d15fe 0x1f746458273019a) (w 0x3b5427246ab834e 0x129c2b64aff9cca 0x1b4629886d0894f 0x130c6b980e31679)) (q (w 0x3c940788bbc967b 0x289c61f84c1167a 0x36cc4a34b3d8986 0x30be28489049817) (w 0x250c2bf856f0ee9 0xd3414586a1144e 0x1a64373893d124e 0x316448389510d0e))) (q (q (w 0x2524605861b12aa 0x296c069456f987e 0x249c1a6856f10c2 0x1a6c4aa86e7127a) (w 0x241c605861b0d32 0x30fc343894912a2 0x34a2b7cc590336 0x2d441b457f81e6)) (q (w 0x14242ae856118a6 0x236c7138c670bca 0xafc2fd8b0916b2 0x21aa05acbf314de) (w 0x2e345438775996e 0x1a1c34d857f016a 0x2174145819b14de 0x29bc343869b0afe)))) (q (q (q (w 0x1a6c2bf88630336 0x1a1c5378bf3144e 0x15bc62c819b187e 0xccc88c8888816b) (w 0x1b9c484886312b2 0x2ee40a648378d32 0x10456b48db828e 0x61446d80cd130e)) (q (w 0x201c4c58fd3107a 0x33fc41488251682 0x245c42e8a27121e 0xd3441b8927064e) (w 0x15bc0cd8687016a 0x2d62fd80cb18b2 0x2cf441bd09f1351 0x20da41ecc3f0336))) (q (q (w 0x30fc2b7883d024a 0x2d661f80b510de 0x229241ecc4505a9 0xc9c41487851e8e) (w 0x236e1938cff124e 0x2292347c4ad0d1d 0x20da483c6a10b56 0x14b457f83ef1b86)) (q (w 0x42c26089a8950f 0x1dfc38f813701fe 0x139406688b71992 0x14b476a8e5d09b2) (w 0xc9c543899900ea 0x2bbc18084de8217 0x4044247877f019a 0x115c45b43018876))))) (q (q (q (q (w 0x1d408584c31352 0x24541938a871332 0x2f644b0410b91b6 0x1a3a46dc10b0d0e) (w 0x1cec03a895b0b8e 0x210404d84e50082 0xc7c3558741198e 0x17ec2cd8959062e)) (q (w 0x3b544b288db034e 0x15bc05a810b0a5a 0x20b204dcc3f18b2 0x1d043ee8273176e) (w 0x26c0bf8841198e 0x69c2fd810b0a5a 0x31642b780b511b6 0x26e3438bd9187e))) (q (q (w 0x42c04d8bd91211 0x15bc62c8c3f0d0e 0x1794713409b816a 0xafc779852d01f2) (w 0x30fc04d834d0217 0x4b204dcc590ade 0x3dbc0038273a0ee 0x210c15f8b091c4e)) (q (w 0x1a3e7b1895c8b8f 0x3ec2728c650252 0x1a1c4218bf30b8e 0x2d40998c59187e) (w 0x171e2b78a27057e 0x32545f08be51afd 0x163483b83148e77 0x1cec27280fb1612)))) (q (q (q (w 0x1ad434388430d36 0x171c1be8a270266 0x26c05a8c59187e 0x241c48443158ade) (w 0x17ec34386990dce 0x352c18d45c7922a 0xb5458a82b70a1a 0x18045048a8913f6)) (q (w 0x2e143bd877d0c06 0x258414586a1177e 0x25ec4e389991546 0xd3406b833312b2) (w 0x249c55188888637 0xd3418d8893111a 0x224c49388888637 0x241e145822691b7))) (q (q (w 0x2582543c33301ae 0x236c1998a8712b2 0x30fc2e3831b17e6 0x26c05a8c590ade) (w 0xc3a04dc315069a 0x26e04d80b58c36 0x3f0a18acbf312d1 0x299218dc1a71512)) (q (w 0x383c53245c78986 0x14245cc45c78b8e 0x3d1c45f4a878636 0x25a43be83271547) (w 0xd34700830f17e6 0xc6c8868a6a96b3 0x171c43b8b591512 0xc3c5f98969064e)))))) (q (w 0x272c1a681a71c02 0x9cc7b745c79236 0x15fc28c80fb1612 0x210c34c869b0e76) (w 0x1a1c30d8bf30216 0x26c2e38a270336 0x26e2b78c59187e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,3800484175735572308009),(17,10773348923201055662093),(19,886396201694690895436865437737),(21,128450877253388956818538501),(22,515044718053547161499015979150),(26,4787215711312213236697871265726632),(29,619036518643388711672982184070),(34,1139537711398584407),(35,1153060608667033757),(36,4612163435725708501021),(37,136902150586440),(39,129659876868988179732037639),(49,4169256924874264649748),(51,529872492990391989845419810857),(55,9187586566170038108256),(70,905329638242435217),(77,1121528264114577462),(79,7268791877096472420489),(88,515044718533180521813973803150),(90,16711950460),(92,32039707433610006298640405),(94,124824616366432827151122451),(96,77379554359460933263442077),(97,896314743211597958),(98,6936696433976968110220),(99,8523427206779433664659),(101,548888),(105,636371608423528090519278395540),(109,93997782959210404992327709),(110,136904298406012),(114,103366241001619),(117,12886237208),(122,55313964661118766353457176),(128,2150098845719631791801134525636612),(131,1153045213155139729),(137,1085494519158710445),(141,212945636025492529259076435972),(151,421967749017621098016838501415330152333316),(156,1261089810957910024),(162,815235655328145541),(167,1270046982769180699),(169,140754468741339),(170,1008912431551160473),(172,121508518387858),(177,14429905046),(182,5091471663012079732910647523049612),(198,1121523862712123545),(199,761196308224704645),(200,8855405539813670256793),(201,140752589430941),(202,9335137996365679403184),(205,1966243),(206,1441241495318749232),(209,10920927390935567114248),(212,13134536697924534214661),(215,2213857015963387609108),(216,732948758531360015135107252228),(224,810742502202318980),(225,1026915284316102788),(226,131954348261448),(227,574473094121388434720839237764),(236,262460819745340580137078677510),(237,767611684168060962188527058950),(238,77380587588826833874542796),(245,8560329707621518287023),(246,9076838540037728886919),(247,8560329705974398378119),(248,609138438975003871658447847592),(249,1035923583082487942),(250,1035927981531652230),(252,9076843046386605293731),(253,15975128093302922223652),(258,135802303979684),(259,255046176163273525740431646761),(261,10920801280799883427865),(271,1806001728584532012),(273,140752589643936),(274,12819284141),(275,22065294554938933353062420),(278,2535603291982257610035363467460649),(279,9298280535915096506531),(280,1108003719121936531),(281,102266259734690),(289,1603336999258267693),(291,9335174021312259989657),(294,14020088505352482988085),(296,108312969576589),(298,918838238302544004),(303,11363649242107861958661),(307,1612345298024652847),(308,9335083936124767641736),(309,1391626030229389320),(310,8117495244469245739072),(311,74357793388417197140197542),(315,72845676707539200691609686),(329,277330607695589446404865884176),(331,515039277629059442638784151688),(332,869296994543485073),(336,16644833367),(337,14647012062339038109700),(338,4612122896731656716317),(339,306287364843642956155075181799184739409945),(342,1022593786930853520905731760198),(350,262463237633895815541051154436),(354,115462211084421),(356,1121522765482541256),(373,124825649622825273462874167),(378,104465886920854),(382,2892057),(384,544727772133488835955274227729),(385,277329702366310821784260517913),(387,1270082716897075218),(388,1139543211977081037),(389,8301899612812734611484),(390,137455463973027),(391,138555177050236),(393,33854018585804027250196524),(394,9187559536325265588288),(397,15385575404921151725609),(404,1441187617906696221),(407,51177427936563469212387985891740778502),(411,262462633392378466706752110620),(413,124826203002631686776643639),(414,1139516821281816738),(416,1139514621721690274),(417,1139514621251829917),(420,1139547611030102197),(421,1715931938080702534),(422,1474612),(424,815247201408360596),(425,76171182140357687318487176),(426,13134536697924198768681),(430,1567320846489067548),(432,34155880939180379420876841),(435,37783101282031963524636692),(441,262462633466165444101101944862),(444,114856254835070630173319233),(447,13245325257006199382081),(450,11806425149670295044137),(455,3800322043399738040328),(456,9187347844052901175449),(460,136904567349449),(464,9445602263832203878449),(465,869298643609600052),(467,80273342496835),(470,1116978473051824149),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,5679290113561550589482292226498578),(480,99143871148959455724503044),(481,16979828883),(485,8560320698774204096645),(487,123708816654469),(489,1026932878649892996),(491,13208377720165357969481),(495,13208377720165559361615),(497,12027664488512367419398),(498,148380726276937133354443399985792811409452),(501,96718677764131257546350633),(505,118211392774279),(508,269902968640626434001976442908),(509,9445768917362067169440),(510,1035945575865442438),(513,10920936384940078211079),(515,72544072541029182968316036),(516,1121528813467656393),(517,1616852743728062486),(518,3657466509065925752195006043365936717879115780),(519,8412530502476195242009),(524,1121528811319328840),(525,1135030266232430748),(529,343044507402265591544174252189366915236005),(533,9076816019291618295955),(534,15053020595190753755202),(536,923326993851793540),(538,1400688211173105726),(539,932334193106534532),(541,1441214007528095761),(542,986377388634980484),(543,136904701649089),(544,8043748803320638677191),(547,940945655644529074519124312141),(550,1010270297401675909507230244912),(555,279800745413419528413704822792),(559,138554573168781),(560,7895909108658213396501),(563,1657386792662171727),(564,1612345298024800335),(565,562164084249966782458080325710832329916441),(566,1153060606586691772),(578,18777495616066588528486454448265289732),(595,9445746396615486472337),(600,115462211051653),(601,14362091606),(605,824242854582845526),(607,9335174030108284944436),(608,1040449725516660871),(612,135254628819094),(613,936859236566360199),(614,594281345004146879235148103814),(622,7637681711578803675270),(625,1612349146651091027),(626,80273342496881),(628,1540298698364862486),(629,69521167678161807717236870),(631,14430027926),(634,118211393167510),(636,9335133488917089820806),(638,139103322169492),(639,1085494519158989007),(641,8560329692229227577479),(642,9482747981599390310574),(648,1585329197751574557),(652,131951194325124),(653,11843138484485361008665),(655,1040449725516685447),(656,1153045214363123869),(659,1139540462795194525),(663,139101174472756),(668,633901773121827541579378098328),(682,262472305868972655100534734878),(689,9482639878712101863560),(695,1121528264114225206),(697,222108194734179),(699,15436906723),(701,1121502420355907656),(702,1052283189273656539128162230280),(703,77682081106387706362216601),(705,9335137989766461898914),(710,1049454175321366676),(720,7181353014),(721,31133049917338539434254358),(723,633901471333126026386197807215),(724,1076488417469587590),(725,4612235516959917514783),(728,1071984270166769830),(729,4612194981816908087344),(730,1031423831812808851),(732,31133566345106709893292054),(737,391842307055493139),(749,8892344063958369771656),(752,9150634525732254580777),(753,13208837113166678515750),(754,14765301893),(755,123709488013469),(758,1121520017038909597),(760,37783101291024319976538160),(761,100617461989529),(762,9187559539626887987366),(763,3800484172986658979881),(772,13429734148748914294828),(773,1044961022799741061),(776,1085493417432424617),(778,3210003715043230949396),(779,1139547610292166844),(781,16980582625),(782,1135039063399170220),(783,1135037413527748780),(786,120959433679001),(787,13208377720165357707305),(792,63478060952963170955203656505872597052),(793,123708548292741),(794,74357830281905344559308966),(795,1153045214430617801),(796,131957436039342),(797,131407076245678),(799,17181507656),(801,12987016794579311231025),(813,1711436586065436741),(816,139103322169365),(820,13208976760489254903891),(822,31133049917346786107006998),(823,1153058405080047668),(828,3579082725447514112020),(830,2535581006945598197911548173189161),(839,14362869824),(841,1121522215256924358),(853,126035128867287808038314025),(856,9076816018191838306482),(857,1121528262100852848),(859,8855405539813536039065),(866,125908712800453),(868,16107962480),(872,9445872506202488275101),(888,626472622134718654160500687036),(890,1751936540138848260),(891,1396146123605008409),(892,1769950938648330244),(893,1787965337157812228),(894,123158187925568),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,636377351706831180215142916232),(899,15385147558008749203476),(900,1769972931565568044),(901,3514653),(902,34156139261156903927382064),(903,8855464086055177527368),(904,262472305979671133941301526556),(905,3350797),(906,4501500984032693231654),(907,1072075721353374567144484126761),(908,8560226112736668975239),(911,3449113),(913,3514649),(914,3547417),(916,3318043),(917,3350811),(918,27807507699143586152136724),(919,8043748802220925706402),(920,3547421),(922,3252517),(923,51177306242105847302383458256748167174),(926,252559716987521837668862312452),(929,3449129),(930,3481897),(932,3547433),(933,14942340130748496445506),(934,1878068121400131634),(935,1783483730447679532),(936,1896082519909613618),(937,1819512527466643500),(938,1842030525603495980),(942,2213848007114865426452),(943,3121461),(946,14056905428455328612372),(947,131948912320599),(949,3137847),(952,3547447),(953,125909182669001),(954,14362542104),(955,5111783786803894572796981974237348),(956,115154353777909426801123369),(962,3547457),(963,3252551),(964,6652877960071084024494451570294788),(965,3318085),(966,3318087),(967,136904768520340),(968,3318109),(969,1026930679424852100),(973,34155954825245762471010321),(974,3481929),(975,1540278906014343187),(977,80273342496875),(978,37783101282017120587538473),(979,14610298737421724516418),(980,756685010740740136),(981,1026900988382969956),(982,900800198816596040),(984,864771401797632064),(985,3383639),(987,3449175),(988,76171182117838041390915780),(989,3514711),(990,64987363763653682459099268),(993,1134987379439861884),(995,905316444572688532),(996,8449478085502700003490),(999,3579082725450735714312),(1001,3514721),(1002,963850593599782998),(1004,819735405523927094),(1006,3416421),(1007,3449189),(1008,3481957),(1009,136904567234743),(1011,255046176679795866753950859272),(1013,3449191),(1014,3481959),(1015,12618036865012607426579),(1017,277331515939669825596911108140),(1020,2271904730338006202848682145497134),(1021,1035908187637710950),(1023,557138912068617926376648736870),(1027,3481969),(1028,684627416702812184),(1030,1860053722890649650),(1031,1008886589873487968),(1032,623994323909329235073845215428),(1033,129757943210147),(1034,116011094679700),(1035,7674750865950549016711),(1036,4422080338314117699579800034803847),(1037,136353803935775),(1039,2951807853050911178760),(1040,76473745677187067761393736),(1045,1607853794032148542),(1046,13134568224770857803817),(1051,15302574180),(1053,30527885995230375845429289),(1054,940927521757171778295085572116),(1057,125357748822163),(1058,1134992872366907445),(1063,8486011239493997764656),(1064,968377286125584518),(1068,1153027618216845361),(1071,2031703),(1074,16711868566),(1075,51177427936563469212387987540404125700),(1082,13577312604386918735920),(1087,1052324297548271392827778867208),(1088,9187518979738357145732),(1090,810733703222796349),(1093,1261055727171215367),(1100,106113409425558),(1104,1585335794821365789),(1107,15385147569556507369540),(1111,80273342496798),(1118,107599010140683813456879657),(1122,9224493560170953719986),(1124,876641),(1125,1121514515588096132),(1126,136905372655785),(1128,1837528577592639554),(1130,905323042246492313),(1131,1085493419378811016),(1132,7895895594564756512854),(1133,564558692109422070631152033820),(1134,110513066672275),(1136,968382783818088601),(1138,139104932921569),(1140,8117382633035467374724),(1141,4611978786491718869014),(1142,4612235513113841639501),(1144,1400686561704026167),(1145,140754200338601),(1146,115154243088435036375621705),(1147,309519165997544756919495245870),(1148,9482513769128321556613),(1149,549499632041312304),(1150,15034138710),(1152,70428452356703584127434902),(1154,136903963369634),(1155,34154847921514999659569172),(1157,139103053307932),(1158,136354073264332),(1164,1062975421309026341),(1168,235846922043400),(1169,810733705035423879),(1170,1080982120351064196),(1171,4612194980714980483113),(1172,9187491968584946090036),(1173,7896017197252722999317),(1174,4340715460159291967631831064813609),(1175,1031445275376517253),(1176,1715933586945441865),(1177,229255355867172),(1178,2150098843603716468584700197396484),(1179,15385147566807593812028),(1180,6267574085787558647063809985314860),(1181,123615100264526885496700934),(1183,1491011),(1184,196820165517379),(1191,1387177408666705956),(1196,4612194980714644938793),(1203,1396149973305188390),(1208,3210026235790281293855),(1210,1107986123713929267),(1212,9445872508401713160340),(1214,1080969476504428688),(1216,99516809379987),(1217,2150098845719447346883892655210500),(1218,109963310866579),(1219,756688860038086696),(1221,111225787599526599590420497),(1223,136349240836228),(1224,110513066680453),(1225,14499438108649850052614),(1231,12987985061900783788040),(1239,210014103412795),(1246,2150098843603716459575852614696964),(1252,208915598770267),(1257,123622995624126564679229460),(1262,15939896468054833897520),(1264,1860048775423770686),(1266,1711436585125765173),(1270,1400655222267109407),(1271,76473782579684604398510133),(1272,1107989974220185750),(1273,34156213174253781957345348),(1274,3383607),(1275,15100780691),(1276,2287643992258225815572),(1277,3416445),(1278,1040449723704950919),(1279,1720442135448969278),(1280,623994323872435733182329290920),(1281,3210102802481504526356),(1282,275402813497886518319559449447598316798551044120854574),(1283,9445872513350320750740),(1284,3383679),(1285,3137917),(1286,115462211010693),(1287,115462211281029),(1288,3121521),(1289,37783433377478385121067088),(1290,11363757328498918924313),(1291,255041944922882352690147565590),(1292,1157562001754161216),(1293,1153060609405583580),(1294,1612349146651205702),(1295,120960373399705),(1296,3121473),(1297,869283245211238424),(1298,16712007911),(1299,16711999689),(1300,175926223011895),(1301,2548021),(1302,140754200109225),(1303,1153021564997255208),(1304,1049444273005002792),(1305,8707894651363880632489),(1306,4612122911576070422557),(1307,139103590449315),(1308,123709152665801),(1309,76170591758966841065111705),(1310,118210990096519),(1311,4612194981814492184624),(1312,869283249036443676),(1313,309521886228302928163606331430),(1314,2629943),(1315,140754200436937),(1316,905329640121639065),(1317,86321931657268),(1318,135802303979668),(1319,69218419633349396719222920),(1320,112713432014996),(1321,16107044951),(1322,34156139261143708042731537),(1323,1724940787072729168),(1324,1616854396015837264),(1325,819739254820618292),(1326,16712007863),(1327,136902688039081),(1328,9335137994716412084412),(1329,170978420703280),(1330,16107880560),(1331,262470492037476332793191841836),(1332,17181909207),(1334,563012082002829357),(1335,17181909175),(1336,37783101291044110716018729),(1337,12617949331),(1338,896315842521899142),(1339,136905708085417),(1340,9445872513898734166197),(1341,14765711508),(1342,1153054010859290831),(1343,2150190453584585897409895756611588),(1344,139102315061396),(1345,136905372770487),(1346,2398346975800010866710),(1347,15385147562956551528489),(1348,3416373),(1349,122113314206249757130080309),(1350,1031445274437066899),(1351,2398292919408463626248),(1352,34155880939183128199897108),(1353,7895931627206777421888),(1354,725163659088871452),(1355,15369576611),(1356,1153058410315161801),(1357,3383655),(1358,2941285),(1359,116010759012502),(1360,123708212748441),(1361,1441283829670617148),(1362,517249969098023311461261407400700556984364),(1363,1013398987137556628),(1364,968358042658701342),(1365,689133764974657566),(1366,85838345315539249942134796),(1367,968374537346662550),(1368,103366241173637),(1369,1135037413527888044),(1370,170978420703292),(1371,1860016886029533206),(1372,1391642524783001622),(1373,37783433305389451108917273),(1374,3121509),(1375,1391681012522254396),(1376,37783433282875301464145940),(1377,1711436584387518493),(1378,732933046185684404675587416102),(1379,16510541974),(1380,3121463),(1381,7895967656007152246870),(1382,1396151622304153638),(1383,292766964819312678),(1384,563000535318773820),(1385,1337602078234935316),(1386,11806479219254303899693),(1387,51177428023221085793878941840464576518),(1388,84121766518805),(1389,8707908163813708087502),(1390,3800421132487614603289),(1391,1044961022799585444),(1392,1400688211777126460),(1393,309521886043794948979329105940),(1394,792315781208194123785776406581),(1395,9150490364358582894632),(1396,684582881716527128),(1397,986396082614501511),(1398,175926222913567),(1399,3449161),(1400,10201341976),(1401,123709488210121),(1402,1396163717401862163),(1403,1139543212715417788),(1404,76171182117838041390874820),(1405,131951932645510),(1406,1878069772278267964),(1407,990902429477290097),(1408,4612235510914415722556),(1409,9298280541413728624773),(1410,1387141674270367780),(1411,11990861078954968186946),(1412,100617461989524),(1413,9335097462319832735945),(1414,175926222970928),(1415,1396149973036736550),(1416,1396151622304178214),(1417,9298280544712867446976),(1418,208915598639164),(1419,75264524470949538398732445),(1420,8855464076159572877366),(1421,4612235510912603635741),(1422,2398355985748044693540),(1423,2398355985748044693524),(1424,1585329197751697481),(1425,135254360318153),(1426,262472607989702051718334824452),(1427,4612235516959917588540),(1428,4612235516959917514800),(1429,562985691240636454),(1430,4612194981814492127285),(1431,139103053660188),(1432,3121433),(1433,2695465),(1434,968374535937269895),(1435,366468034729754582889110405137),(1436,7933018796532291616915),(1437,103366375415972),(1438,75264155635135710533697590),(1439,15033172055),(1440,3547445),(1441,932334193576419462),(1442,4501501006573151379494),(1443,940942028867029695485570678852),(1444,31133566376633007601950745),(1445,4612140932571649646633),(1446,4169459609949858037808),(1447,4169450602750603296816),(1448,2531609),(1449,1067478468093321348),(1450,13134545706772720951337),(1451,103366375415941),(1453,9187509969790390550692),(1454,292764215704682534),(1455,125908846542981),(1456,154487894016080),(1457,136905372795105),(1458,93695551328666361425813529),(1459,2287643984011888607240),(1460,517249969381994377072934743620515988398126),(1461,16644751457),(1462,30528070408617471045214230),(1463,1657386792661942317),(1464,2398355985746165399560),(1465,2398346971949840908308),(1466,11437274089914821238809),(1467,100061396803607),(1468,215423631761244696245591810068),(1469,30528070408622419048865812),(1470,11437445226701668032534),(1471,153940822007830),(1472,14093623317),(1473,100059920719926),(1475,136904701436071),(1476,1044961022799282309),(1477,139104865722574),(1479,2398346971949840908296),(1480,1261048030589820950),(1481,563000535318757431),(1482,1261037034399662085),(1483,1108012516356276431),(1485,15790975927630359339028),(1486,89464237222577360865640473),(1487,76171514195261264894460068),(1488,14020088513050473963580),(1489,13577312605488510771273),(1490,11437274089915827929119),(1491,14020088513050473963612),(1492,14020088513050473570349),(1493,1441187618913329169),(1494,7084252354570109820981),(1495,869299743725289634),(1496,26296424243129542303227924),(1497,2398355982998929981462),(1498,4612194980714175078429),(1501,1661854653530554376),(1502,14430011540),(1503,1441220604597764125),(1504,1724939137335214118),(1505,279807395833728110513388732462),(1506,114859316620751259287593005),(1507,2398324448454548594696),(1508,163279154610184),(1509,26296534923593984560586777),(1510,10920801280799883444249),(1511,136904298913985),(1512,13209309965288424874031),(1513,77378373754332164943773841),(1514,40878608940755437874414784485063458950),(1515,5111783786803857670274693641601156),(1516,136905708282049),(1517,1121531563320606945),(1518,1121531563320598753),(1519,136905372786913),(1520,12886466733),(1521,1121523316177813670),(1523,135254628819142),(1524,14906410421716555046953),(1525,135254360244374),(1526,1117010919182229636),(1527,900799093062967305),(1528,9113718503640625643673),(1529,136904298733751),(1530,136905708314825),(1531,864738961506115607),(1532,1860091657854001255),(1533,1612349146650796070),(1534,136904768757953),(1535,74356280534697629862477956),(1536,1715933584797696041),(1537,7748182557097167792182494637686815),(1538,279808000370424893023302664236),(1539,1261030437329993745),(1540,136905708331209),(1541,15033876534),(1542,4612194981816907989030),(1543,262474118076930293647676858374),(1544,136343133036567),(1545,20771479608898944531284343423091736617),(1546,91819959591047),(1547,4612194981816908087334),(1548,37783433282871452972195881),(1549,34156213174254881670037540),(1550,125908846616709),(1551,99517749035161),(1552,130868618288730361684992008),(1553,2924825),(1554,77380587521267341569818769),(1555,85837127677307997915422740),(1556,139104932864219),(1557,1153054010859184288),(1558,1819512527936544812),(1559,136903627391069),(1560,107598382897330015296585737),(1561,4501514517372033490982),(1562,16913186940),(1563,14429773959),(1564,87971199107205),(1565,115458989695109),(1566,135800424702085),(1567,16711999717),(1568,140754200436967),(1569,103366241173657),(1571,72846082535909922618753184),(1572,1040435979809603759),(1573,1153060608667295932),(1574,9076843046387410083975),(1575,963869838073323654),(1576,115461875736729),(1577,4612194984565083340848),(1578,8560320698771720708229),(1579,124807187701924),(1580,16711999657),(1581,127558718234757),(1582,118210654806169),(1583,1612356293946564646),(1584,77378373619193386508279909),(1585,9445818439364506919072),(1588,1080963973643952151),(1589,13208364209365737611302),(1590,105565935607982),(1591,1135012671898640540),(1592,11806479192864413949969),(1593,1107986125795221654),(1594,1612349146651205670),(1595,540419908405385789073630399235132445892629),(1596,117659959222405),(1597,116010624778388),(1598,1121523865329508509),(1599,1657386792527913008),(1600,1153045213558087825),(1601,636377653938295084474554318944),(1602,9482639885309171630216),(1603,14020088513049668362285),(1604,1387141674538803220),(1605,15385147566807594008612),(1606,108202661339699891323461673),(1607,9076662876011016405140),(1608,734167012603887640),(1609,75264487676493297808121881),(1610,1121500773102297223),(1611,1335320),(1612,10939998260),(1613,139103322128532),(1614,8892371100950639263949),(1615,1121528813870424289),(1616,210015110414398),(1617,936859236566106183),(1618,9297978754048064987190),(1619,9298194926832661831741),(1620,9298059818841827450941),(1621,1121500773102297238),(1622,136905372475575),(1623,140754200363223),(1624,140754200363191),(1625,16712007895),(1626,136905372737737),(1627,10201260056),(1628,138555176222816),(1629,869298093987987519),(1630,13208377720165559099433),(1631,123314603042287727034376258),(1632,77380587570808036982833302),(1633,1261030437598470149),(1634,4058747622507218919465),(1635,10920981420936351916049),(1636,1441214007528095785),(1637,139104932995303),(1638,84628017435285879810891796),(1639,3023129),(1640,1396149973036507155),(1641,136905372770529),(1642,105557411749943),(1643,12885418039),(1644,120960373399709),(1645,139102315258013),(1646,13208332681418425950249),(1647,7674777890300112208007),(1648,16643514423),(1649,139102315454665),(1650,120960373399685),(1651,2031713),(1652,3991987215781190081523141789265487285484634156),(1653,1612350795918647366),(1654,981897982156210240),(1655,279807698139019523464284676127),(1656,11437373169107428777991),(1657,1657454962584436816),(1658,37783101313557161721692201),(1659,11437260579116945760281),(1660,13134644792563942072388),(1661,1603420021110743107),(1662,208924121587772),(1663,1711436585461653564),(1664,208915598762076),(1665,487302628465916385529830490323858858819628),(1666,4611978786491987320854),(1667,1711436585461653596),(1668,15503909071),(1669,210014908588079),(1670,13134568224769045602309),(1671,68916667739741308687400985),(1672,136905372737751),(1673,16510541847),(1674,3948067158065498464297),(1675,4501514517372033490985),(1676,8265109703064537825376),(1677,13134590742770001485897),(1678,255046176679795867854066466838),(1679,1603340847884836932),(1680,8117513257767505510534),(1681,114859759342613973703311405),(1682,12101424440460527869977),(1683,14020088513049668231213),(1684,175930249584699),(1685,136354543149262),(1686,108312969494662),(1687,272377942209160293484603891737),(1688,9445872513347166314664),(1689,1333088032240345093),(1690,1396163716931960851),(1691,10920927381589449711621),(1692,235846922059796),(1693,968378385771700374),(1694,1265537886321950728),(1695,1771072098453726330888),(1696,14429634631),(1697,123709756448921),(1698,11437229051169768464409),(1699,14429528199),(1700,7748321630426986422324),(1702,2271899778577775274351287710793772),(1703,14905446628855839596585),(1704,16912449632),(1705,28137028767244182305335835814818226033820845678612),(1706,2398355979150169522184),(1707,15089733919010300411908),(1708,968389382095954055),(1709,549499632041295927),(1710,2398355985746165415956),(1712,1153060607593316540),(1713,12101519016052702519301),(1714,31133566403654604560826376),(1715,127008962322565),(1716,89464311009554755215458329),(1717,815239503753126021),(1718,1117025213370474697),(1719,100617461989509),(1720,16912449633),(1721,1026936177184374916),(1722,968373436425642131),(1723,139103053660256),(1724,1896029188494884872),(1725,14905446628856040898589),(1726,196264503443464),(1728,16712081639),(1729,9076766473645920026770),(1730,8412697195593711812805),(1731,139104932995287),(1732,8412697197792869286036),(1733,2941239),(1734,1616826354777866278),(1735,1824016129711505474),(1736,1783483733065171010),(1737,138551351337012),(1738,1400633229484130312),(1739,37783101313557161721536541),(1740,136905372655809),(1742,59152937974807478921969944492704645156),(1743,37782916652445147639242774),(1744,118210990350469),(1745,2064508),(1746,4612235513111626752041),(1747,127008023060630),(1748,8560226109437798326405),(1749,609136625549358428175966994566),(1750,8892375589155761168519),(1751,10469777436),(1752,1044949476249747589),(1753,12214607926),(1754,31132238211059700178690070),(1755,16510542022),(1756,13154820243),(1757,31132238211059700178690056),(1758,16107044961),(1759,4169428086949677555753),(1760,138555311235258),(1761,118210789040263),(1762,118210990366855),(1763,1040449722295435396),(1764,1261037035473543173),(1765,139104932995241),(1766,963817602948472855),(1767,139104933036225),(1768,8597128604234179584148),(1769,136343804436535),(1770,13134644785966536564809),(1771,1067478469435760772),(1772,6653437517734143567478510691319833),(1773,886463599641378489965073776712),(1774,3456759802610970293228846808983953707041439748),(1775,900782054793936963),(1776,100617462030469),(1777,1013416029299310728),(1778,14020088513050138124341),(1779,68009825913684786888851607),(1780,15385147558008749203492),(1781,1026935627428962436),(1782,136905372795073),(1783,136905372541121),(1784,4501501006575768625199),(1785,87971198992517),(1787,4612194984565821636688),(1788,495449840583925815),(1789,139104933036257),(1791,125909182554260),(1792,139104932864183),(1793,139103322013844),(1794,9445872513900143747292),(1795,309517049787010571166800003101),(1796,103366241026201),(1797,968374535937269908),(1798,9076622340863711936647),(1799,118211594346649),(1800,127008291610825),(1801,139104933036273),(1802,99516071092357),(1803,7785431311701242953865),(1804,8560226109437932544153),(1805,136903627292819),(1806,1049447026616762533),(1807,448188096881079768412525994076),(1808,87971199090823),(1809,1753185),(1810,936859236700397701),(1811,8412530547011919970436),(1813,12214526006),(1814,1153058410315260133),(1817,815243901531111464),(1818,1153058405079498792),(1819,3726634145196720463891),(1820,1657421977235603564),(1821,136905171460325),(1822,1153058410315178213),(1823,140754200355045),(1824,139104932782273),(1825,14647043593583743614985),(1826,14765711556),(1827,32039744295566358048260140),(1828,11275083816),(1829,125908847050953),(1830,34155954825249611298553864),(1831,1139547611097391273),(1832,37783101282017120587538480),(1833,1603340847884836900),(1835,75263934175143029258846365),(1836,1139547611097530583),(1837,74356280534699279129976981),(1838,14765670533),(1839,887312492832915590),(1840,1261037034668236822),(1841,1153054010859290825),(1842,120959769223301),(1843,118209782268051),(1844,1603336997177827369),(1845,616566985794377865346520776836),(1846,8560302670631463428232),(1847,1153060609606557853),(1848,262470492037476332793527459884),(1849,125908175888532),(1850,1139548160517439645),(1851,1153045213557817489),(1852,2924853),(1853,9187505487633320263812),(1854,1013416029299327124),(1855,4237560836368527143656594184456817901347946502),(1856,36875853429412795251048468),(1857,139102650998932),(1858,139102650605716),(1859,140754200355017),(1860,14094540948),(1861,9187491980133040201889),(1862,6198813155830516449320),(1863,8560050433308336906277),(1864,120960708747417),(1865,2398355985748178911254),(1866,1441187619047546897),(1868,135254628819079),(1869,136905708413153),(1870,136904567087273),(1871,136905372737705),(1872,1396146124611641369),(1873,37783101291024319842279472),(1874,135254360342663),(1875,16711868551),(1876,1121528813937500375),(1877,136903627686038),(1878,9335137996365948010660),(1879,9335088447419096809500),(1880,17181909223),(1881,1139547610292166804),(1882,9335137999112780685444),(1883,3969679664935280474793129573946818688950059052),(1884,1771072098453726347272),(1885,1616828004045307942),(1886,1387141674270367764),(1887,131956831281231),(1888,139102650998985),(1889,139102315061401),(1890,139102650605721),(1891,8892375592454497796232),(1892,16846086279),(1893,1153045214430503065),(1894,1441220604597878813),(1895,123709152272532),(1896,125908846977172),(1897,968373436022988947),(1898,14765236371),(1899,13208332681418627137543),(1900,7896107245602079424593),(1901,125907571474579),(1902,9335178524913699397813),(1903,65894242622850078675615876),(1904,140754468610253),(1905,1396151622304153622),(1906,1396151622304178198),(1907,11437373174605322559513),(1908,124809201172684),(1909,1135039063399170237),(1910,1121528813736173783),(1911,139103322169540),(1912,13577312605486631624745),(1913,100617461989533),(1914,11807303351597028188180),(1916,16711868614),(1917,131957302001805),(1919,139104932995273),(1920,11363757329598631878681),(1921,127556302217379),(1922,1085493418707771593),(1923,70126147096801536703266948),(1924,140754200338633),(1925,8412679160296561352741),(1926,120960708944025),(1927,125908847091913),(1928,14429905049),(1929,1139543212245459092),(1930,125907571515539),(1933,1013416029299212421),(1934,1010265462141191375150966825026),(1935,1013429776953188487),(1936,76473413523137769741950997),(1937,139103322128580),(1939,9187383869000824160409),(1940,99143871148963304418385990),(1941,135802840621203),(1944,869283249305419806),(1945,125908511432852),(1946,1139534415212748953),(1947,574473397017020715468198314121),(1948,1013402835159793809),(1949,1585335794821341257),(1950,34156213124698790678741040),(1951,1396146124611772457),(1952,70126147051756743531069572),(1953,1080956279209861169),(1954,2941237),(1955,175926223011871),(1956,14056914436754229215254),(1957,549495783079452719),(1958,14429905043),(1959,11363649242107862130708),(1960,139104932602039),(1961,11806479219254303629329),(1962,2398346975799809400854),(1963,1031424932129742981),(1964,120959769190533),(1965,11437373172956055117849),(1966,37781330178397317089099784),(1967,10920927384338698674184),(1968,9076870068535266394247),(1969,12885614656),(1970,1400645875143065608),(1971,11437445230550093045801),(1972,14020390286112150470763),(1973,6088105614258915713032),(1974,1720443784716410942),(1975,1107986125795016852),(1976,4612194981816908103728),(1978,1121531563320582337),(1979,31133566403653505653219348),(1980,136905372770497),(1981,1121528813735911607),(1983,11363487112520941248532),(1984,2292187139941215097370564656316460),(1985,1612398075589746789),(1987,1076480171736342663),(1988,13208364209364596613161),(1989,32038858784290777862602780),(1990,14765711493),(1991,12101528030949210136644),(1992,139103322169477),(1993,118209782268054),(1994,118211527434390),(1995,15089914069593136472110),(1996,250083535267882063511752671273),(1997,2535563670948496279326200072478766),(1998,2150190453584401461496005454520324),(1999,869283249036984348),(2000,869298092913451057),(2001,1720442135247331383),(2003,14905446628856175190060),(2004,80273342496855),(2005,1035947774888738918),(2006,869283245211238428),(2008,6198808639032118452264),(2009,136905372475561),(2010,12617964804669790674951),(2012,725163654659670032),(2013,1013402835159777425),(2014,13134644792563807584292),(2015,76472860093842898354847876),(2016,1013398437112578076),(2018,11363649248705133297709),(2020,13577312601638340788271),(2021,14430011413),(2022,596741507091464576815783280772),(2023,1720442135448633391),(2024,8892344059559316570269),(2026,616563963369094323334083297414),(2027,89618586804285),(2028,16643792983),(2029,140754200354985),(2030,76171514226791410088812745),(2031,262469585269279603482415185964),(2032,1117016417277452433),(2033,1261055728110739476),(2034,9187564039927376380049),(2035,563000535318757407),(2037,123709152592029),(2038,3023169),(2039,14094969864054763257903),(2040,13577312605488510509093),(2041,13208377720165357772847),(2042,1139547610023534761),(2043,32040113230447832709193772),(2044,9150657044827889516646),(2045,1080925489058750487),(2047,70126184003803232857030790),(2048,13208377720165559361609),(2050,1112516666678870180),(2051,9335079445721226248392),(2052,75264524470953387964514464),(2053,1032495191735817362175567913061),(2054,136905708314793),(2055,1585329197751697425),(2057,1153054010859167904),(2058,1153058409173934249),(2059,140752589529289),(2060,9445854487402173464648),(2061,13577312605487772336145),(2062,18135842865286575351300104),(2063,1139547060267884750),(2064,9335174024054931456054),(2065,2292174748148336360236650099695622),(2066,11363649245956488470569),(2067,3984960646211910934569),(2068,139104932913377),(2069,9187527987482803634230),(2070,8892402623948269338766),(2071,37783101291044111051563044),(2072,609136625549358428175966994583),(2073,1445724207446810686),(2074,136345280520215),(2075,8302016732800453058632),(2076,2213847999418284015624),(2077,14765744324),(2078,16980336836),(2080,11363757328498919055401),(2081,10920801280799883444231),(2082,309519164374105167747145441300),(2083,139104932864215),(2084,1139547611433148617),(2085,125359358771287),(2087,93393320049403090404974596),(2088,4612077861835095908377),(2089,1265541735216627734),(2090,108203030283588564769234985),(2091,115465624150921100168511526),(2092,1396198901975277621),(2093,1139547611433074913),(2094,1117002668414541833),(2095,123709018054801),(2096,1013430875927584913),(2098,83568722632727),(2099,77380587629361430081011912),(2100,250079908047615778067237208072),(2101,30527332525343723177058326),(2102,1153058410315260105),(2103,2398315440155648008200),(2105,8855419053362740609158),(2106,15435874401),(2107,14429757573),(2108,6641530511650326749316),(2109,139103321989273),(2110,15435874391),(2111,51509734994936261081140763764432666646),(2112,30527775260712291088408584),(2113,9335183030162929844424),(2114,9445872504553489572028),(2115,12618036865012607639574),(2116,1585320400316342301),(2117,175926222905385),(2118,1062975420302393508),(2119,15089733919008555704326),(2120,8449545648294411444359),(2121,1031448572972048548),(2122,13134568224772870938629),(2123,65894242622850079749456006),(2124,99135717629532080812924953),(2125,70126147137333933349601433),(2126,1044949476249731207),(2127,15301640279),(2128,118210654445701),(2129,1121522762394681416),(2130,1085487370991116421),(2131,122406174444903459155230726),(2132,15237506057473787895815),(2133,123151745278007),(2134,2398355981899552555037),(2135,123158724796488),(2136,1835095),(2137,13422567496),(2138,139103321653272),(2139,2150158270771006118245676999884844),(2141,16980385879),(2142,2072663),(2143,1000287590675154024491852832804),(2144,819747495520755752),(2145,136904700682340),(2146,125906229543045),(2147,4612167959117216260137),(2148,74356059173768746019111074),(2149,34155880939179279707873309),(2150,118210252169369),(2151,563000535318519837),(2152,76171440408285519812329668),(2153,139103322161238),(2154,1108003719927685321),(2155,76472860093831350999777426),(2156,1139547060267835575),(2157,16980385975),(2158,77380144848943670346965168),(2159,7932987261437885997188),(2160,153933305790469),(2161,309517049565640635083299201070),(2162,1012731970867714610003559235590),(2163,8449622215535994978509),(2164,14430027955),(2165,9076766447255224893572),(2166,210014103363639),(2167,6678523079537558298685),(2168,120410617389204),(2169,37783101313559911507296285),(2170,37783470270965980770877486),(2171,37783101291024319976538153),(2172,963853893275656326),(2173,135254360342551),(2174,34154552665510234036535304),(2175,9187523464094249156694),(2176,1472735356159115308),(2177,1121520015763841193),(2178,131406069620886),(2179,123709018079389),(2180,1261048030455603207),(2181,127008023134415),(2182,11363757328497979400217),(2183,170158797070203461017491916287379673071620),(2184,14020088508101261893661),(2185,14765432979),(2186,1139547611097391305),(2187,19647332235249081842376729),(2188,123705931047065),(2189,4612194981816908169281),(2190,2398355985748178935828),(2191,292766964819337236),(2192,623990695655919133978085867574),(2193,1445717610175758384),(2194,487302628465916385530236354725577230975042),(2195,609131486839523980055618461704),(2196,1441214007528054801),(2197,564564133899171536574528807044),(2198,13577366650331427348521),(2199,4612194981814492069919),(2201,9298280541413594374345),(2202,136905372786881),(2203,16711868439),(2204,14429618245),(2205,562164749188522847492178768360566237495362),(2206,140754200436905),(2207,1035927981531652233),(2208,9298280541413258748096),(2210,1121531555467755584),(2211,519971729674304447843774417452243689594924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a085c3771891 0x49459e4273924a 0x9ca1bbc56f0336 0x101e29b83c31cba) (w 0x249413982c71201 0x1cee04d86c88b8f 0x34472185410f4d 0x101e26184069203)) (q (w 0x1d4610857d13b9 0x13c22bec28b091a 0x12344eec075224e 0x2cf662c8e4894d7) (w 0xd325acc37715e1 0x130c4ee4b85881e 0x41dc6b74b8d891a 0x1a1c5c690b29733))) (q (q (w 0x2cf45138b590e76 0x2d665c889a4967b 0x3be25dbc549116d 0x3bec0b64bb987e2) (w 0xd3c29b8e6f008e 0x25744da892b0db6 0xd7c7cc416d819a 0x26d2495c2b70632)) (q (w 0x33fa5f2c95d124e 0x5bc3f08317104a 0xde1dc80371f7a 0x388a610c5fb21e5) (w 0x15444584b3d967a 0x31262898d96988b 0x171a632cb3f134d 0x31942618cb31732)))) (q (q (q (w 0x26c1bb8c649733 0x5640b54377967a 0x399c2e38e5d01ee 0x2742a889a70986) (w 0xe6c5d78375116a 0x9ec42581c902fa 0x1d041058cc703fa 0x66c343869b0d56)) (q (w 0x289c4cb8075034e 0xc5c493895f0bf6 0x21b44ac83331122 0x2e641a6891306ee) (w 0x26dc39d8c590ade 0x27604d8c3f167a 0x56619280d71521 0x29a42038a191122))) (q (q (w 0x2744e18045134e 0x2e641a6837710da 0x30fc4db873b0ade 0x316404d8b3d1226) (w 0x267c6c7409b9b02 0x5ae3738fda813b 0x432a0bec2570c3d 0x362212bc34d056a)) (q (w 0x2d1a1bac51d2216 0xdde2fd87dd13f6 0x3412203c8f90699 0x3e1c213456f86b6) (w 0x1fc0f484250b62 0x215a2d8caff07de 0x3dc27245c786e2 0x1c0230fce850786))))) (q (q (q (q (w 0x3f147d38119004a 0xbc469a82d305aa 0x24fc3b88b41161e 0x2a92012c2b505ce) (w 0x2ff44d341199752 0x267e1b290448e77 0x1462548cabd1a0d 0x3e847af4aa58246)) (q (w 0x53407f806105de 0x1da43a080ed1132 0xccc35588911f3e 0x244c15a8959062e) (w 0x2ef463c4b3d8bf6 0x3cc70a88f90292 0x1a6459e834d1102 0x1bc21f886d136e))) (q (q (w 0x1a1c34d85c10b76 0x1be62c809b05ce 0x1a1c0378dcf1971 0x21542f3877480df) (w 0xa2c04d8e51065a 0x21dc4378927069a 0x30fc62c885d17be 0x10fe431861b10f6)) (q (w 0x24fc17782bd05e5 0x10fc43642bd85ce 0xdc3c9443f80de 0x236c55080ed02de) (w 0x69c4ac83170666 0x335c04d40378af2 0x3d4c7f6898a82df 0x5be037816e8f27)))) (q (q (q (w 0x316421f83270cdd 0x1bc31e86ef12be 0x38f44db485d8d6a 0xa2c377885d1ca2) (w 0x316448986870c7a 0x1bc4af86b50136 0x1c5e15a871690bb 0x87413e8f990c11)) (q (w 0x11bc3a587f90fea 0x1aec36a84f7089e 0x21746c089be843b 0x1fd6762889084fb) (w 0x332c4df828b14c5 0x2ac23fcc95f1226 0x3b94177834d0566 0x3ada42ec0ff1a32))) (q (q (w 0x217443242438486 0x269c3fc809b062e 0x37423fcc95f217a 0x3c3426180f30d8e) (w 0x1a6c85e89a714d2 0x26dc812834d144e 0xe043be8a89187e 0xa2c04d86870ff2)) (q (w 0x244c4af8ccb137e 0x1bc62c827d1972 0x87213ec16f087e 0x20a441a8b1519fa) (w 0xb9c49f86a10e2e 0x166c10ec327056a 0x9f48148cb90136 0x2f7448d47f982de)))))) (q (q (q (q (q (w 0x316413e86870ff2 0x21765528dc68ff3 0x15fe34d857f0d31 0x1a1c3fc88db869a) (w 0x1bc075843f04fa 0x1a1c2bf47f998b2 0x9f462c806f01d6 0x17ec593457f887e)) (q (w 0x298e19386a111f3 0x2c4431481cf1cfd 0x2dc4fa8a891f46 0x1dec3be8829106a) (w 0xa2c1f58717150a 0x411453189c7122a 0x15fc1a682b5064e 0x1fe4173893f187e))) (q (q (w 0x40a465c86a10136 0x73e62c816f04fa 0x9b205bc0b71379 0x3b401b8567092a) (w 0xccc4448fc10a5a 0x31640e7890912b2 0xde037843f04fa 0x1a1c01b8bdd12d1)) (q (w 0xde037827d039e 0x7c40e486210e29 0x2c0c5eb82210bea 0x25842ba85bb193e) (w 0x26c1738687006e 0x73c16586b502de 0x1a84037827d18b2 0x9f4075868711b6)))) (q (q (q (w 0xde62c806f087e 0x73c01b8dfb12d9 0xde343806f04fa 0x3974071851f0761) (w 0x1be2618a7b1c8a 0x3ac03790bd12b9 0x21441a6416f92da 0x25742618b96839f)) (q (w 0x148c29990bd19da 0x5be4b6816f0d0e 0x1a1c2ab86b51625 0x443a0b7c03702de) (w 0xb4c173893f0662 0x9f6098814884db 0xb4e42e811f1b8d 0xe6a0b7cd8102dd))) (q (q (w 0x256418b83331482 0x20e41468c20887f 0x13ba0c1c1831482 0x35ac55588af07ee) (w 0x21f4610828d1072 0x60c6ba839b068e 0x22c4246843f069a 0xe6e27088bf114a)) (q (w 0xe6a21fc50900dd 0xdc89a8c59144e 0xc7c68680b68737 0x1f7c7a782ed05de) (w 0xad44ac87711682 0xd344148823050a 0x14247048d0718a6 0x60c534806f071a))))) (q (q (q (q (w 0x22ec45885fb091a 0x24fc1ac88bf114a 0x66c62c82e7144e 0x2de01b809b226a) (w 0x17ec246843f18a5 0x9ec0cd88bf1162 0x44d451380b70736 0x152401b40b7806e)) (q (w 0x30fc01b8bb7016e 0x2de01b8e411ae2 0x2dc3438dcf1869 0x31144ca418382de) (w 0xbb63438c09016e 0x9f21c6c543006d 0x3cc42180071c2a 0x30fc04d82e71102))) (q (q (w 0x534040884884fb 0x15241468aab02f2 0x200c44c80ed0c96 0x256415286ab111e) (w 0x9f41a682b51e16 0x26c2fd838d1222 0xffc61f80b718b2 0x60c1768037091a)) (q (w 0x30fc05b883702de 0x2dc89a8a6502de 0x2bc401b40b782de 0x2f5a05bc0b702df) (w 0x131487841838442 0x8761b2821c84fb 0x427a152c2df0699 0x30fc4d442df987e)))) (q (q (q (w 0x192a16fc2df05db 0x1e044038a271db2 0xb7c14585fb070e 0x26c1b18c591222) (w 0x26c21c6c037016e 0x26a1c6c38d1b02 0xe34459439b86ca 0x10fe3418d48871b)) (q (w 0x23aa2bfc0f30699 0x22fc634871586c6 0x25c445247f985ce 0xad419387f9124e) (w 0xdc2a2838c8ff3 0x43bc21f8b4e906f 0x22c4145867d091a 0x24fc41b88bb114a))) (q (q (w 0x1fe41a68a2705ce 0x316401b80b7071a 0xb7c2fd87750136 0x1d9c01b42df8c7a) (w 0xb7e6c082df071a 0x450210ec6b50439 0x2dc1be80370aae 0xb7e6c082df0d6a)) (q (w 0xe3661f8bb7006d 0xb7e16f8d71006d 0x3a0c2918bb91b09 0xdf40758bbd00de) (w 0xb7c1c68579016e 0x38c28f851880df 0x332c03784c301e2 0x95c447406f85be))))))) (q (q (q (q (q (q (w 0x3b407989111362 0x2dc62c809b217a 0x1bc16f8ccb071a 0x37443418c4281e7) (w 0x1c341a683170d36 0xa2c1b2892d00ce 0x24444ca89b1091a 0x332c03780f3217a)) (q (w 0x2dc01b868705be 0xde1c6809b18b2 0x5ba033c12b09e1 0x26f201bca27006e) (w 0x3f3c5b4406f9a6e 0x27d450489fb05de 0x24fc1c0877b0efa 0x2de1b286a105ce))) (q (q (w 0x3ce250849519d9 0x2eca0b7c1111b99 0xe1212bc3651e86 0x341c48a8893065a) (w 0x20d4417878513f6 0xe061968d5a85bf 0xd947d182df1136 0x1424296868f0d42)) (q (w 0x3c7c84b42df8c42 0x3b7a1c2c4a1092a 0x3ec448f438d801a 0x1934409840e887f) (w 0x31040fc85af09c2 0x14641d98b870b82 0x1a1c40787a9076e 0x31ea0fccc59006e)))) (q (q (q (w 0x179667280fb0bca 0x36aa0fcd11303f2 0x17941db85190b82 0x26c173868703f2) (w 0x343a0fcd11318b2 0x16ec62c80370a86 0x35cc3418e268c9b 0xc8419a91468cfb)) (q (w 0x1ae45d0850d0a2a 0x1c7438d89fb1412 0x17ec2a786a1027a 0x1d485e81111972) (w 0x269c4db89bf1122 0x19344dd8913132e 0xdc04d82e7127e 0x16ec33e80cd0b82))) (q (q (w 0xc8662c81f9000e 0x316477c867d01f2 0x19362dd81f9000e 0x1a6a386c7451589) (w 0x389a326c6870c9a 0x1a0c0038c5909a6 0xc82269c1f9187e 0x3e40fc864d07ee)) (q (w 0x134e51284d309be 0x19341fb83211449 0x134c26c80f903f2 0x223c1c0895c83f3) (w 0xa3475c43218d42 0x24244b4884117de 0x2064190811104ae 0x4e639281388703))))) (q (q (q (q (w 0xa2c5e6831d00dd 0x220c4498ad519fe 0x24fc44688971136 0x3344766836505ce) (w 0x1e143b8874913f6 0x1be1b28835105e 0xaf2269c28b177d 0x33fc2a583351ce2)) (q (w 0x1c6c2a789fb13ea 0xeec0888ccd0e3a 0x25a4444895d077a 0x24244b2896112b6) (w 0x26c219ac2e7127e 0x1c32326c9a90f4a 0xbcc23e876d093a 0x18842db81c900b2))) (q (q (w 0x4cc1b2806f0daa 0x16608883f50d42 0x25a467f8b311999 0x1642dbc96112b6) (w 0x430447c891a8e1b 0x25723b3c909122a 0xa2c05b464d8c9a 0x2dc8728630816f)) (q (w 0x17ac3a5842d0ffa 0x1bc36a854b0a9e 0x1a84173893f06ca 0x110c2db80b78222) (w 0x1d9c326870d0026 0x10435082e70b36 0x33346118fbc8b6f 0x25844ad8969066a)))) (q (q (q (w 0x18ac22190e28c63 0x1b54009889b112e 0xd940378059065a 0x1a84173893f0c62) (w 0x10fe21f890880b3 0x1c364ae832d111d 0x67c21f805980b2 0x130c2db831705ba)) (q (w 0x16de341867f098a 0x153c44d88971f01 0xcb418e86d50a96 0x18c4037c36500de) (w 0x315c70e82350e1a 0xb9c49f831700b2 0x2dc31840598d42 0x1042cd80590c9a))) (q (q (w 0x24dc38e8ccc80b3 0x25844ad89690bf6 0x41fa05bc64d016e 0x1c6c1bb89f50a1a) (w 0x2224666854f0e3a 0x25944b0895b12d2 0x1bc08882e7127e 0x1c3411e82dd0566)) (q (w 0x1640cf80b7062e 0x1a84173893f0b36 0x66c73d83b90082 0x1b9c33e80cd01f2) (w 0x155c65c869b0d32 0xdc62c8bdf1bf6 0x10cc22186870136 0x10fc3b3405987a6)))))) (q (q (q (q (q (w 0x16dc26b805900df 0x146433e80cd01f2 0x32e437386a10bca 0x2f7c61f8dfb0d32) (w 0x1a1c88981f90aae 0x316401b809b05ce 0x374202cca27069a 0x21f205bc4cf09aa)) (q (w 0x8f619681f98aa2 0xcd466683770e39 0x8f44b0895b12d2 0x26c07d88cb0e1a) (w 0x155c65c819b006e 0x16dc40a84da8b6f 0x1a840378509016e 0x14ac29685571972))) (q (q (w 0x26c1738c5917be 0x2de343869b062e 0x397c26d86831561 0x146405b80cd062e) (w 0xdd22dbcbdf1086 0x1c33e43758986 0x316405b80cd0b6e 0x1a0c2688e26816f)) (q (w 0xcd41bb44d1800e 0x2e4c38e896112d2 0x11f40538bef026e 0x13446b980cd05be) (w 0x3a9c1fa864d0222 0x147428480070026 0x1a84037855d0a52 0x14ac29685571972)))) (q (q (q (w 0x26c173803718b2 0x3d8a053c0b717be 0x3ec1ba864d1726 0x1bc05b80a70a32) (w 0x142404d82e71086 0x1a842968bdf18b2 0x1be2ab852b1972 0x7c4462822b1b81)) (q (w 0x1a1c28c8bd50586 0x16ec2ba809b05ce 0x2e7c0cf8380814f 0x313401b809b055e) (w 0x16ec2ba8f610c42 0x95c7b140b78d0e 0x964056832102de 0x72405b81bd0b26))) (q (q (w 0x31342fa862108f6 0x442c05381ed1ec2 0x2c0c57c84cf0d8a 0x158403785750b76) (w 0xdc04d86870aba 0x14a428e8bdf18b2 0x155c2958cb90a5a 0x2b412580a080df)) (q (w 0x8f438640a18166 0x32e404d868f1726 0x14ac29685090aae 0x2b60099072814f) (w 0x210c0568d09014d 0x14745ef806f1c7e 0x1be3438bd90a52 0x42c4053cd0f134d))))) (q (q (q (q (w 0x163417040b38986 0x4dc17780cd0566 0x1c9445a83710212 0x1d468388290ee2) (w 0x244c4cb89bf136e 0x1a6c0598da30a12 0x44d41a48c3f0d0e 0x26c01b8c5900de)) (q (w 0x2de4988d068167 0x103c48789151236 0x368c61f90b10166 0x316401b91350692) (w 0x232a059c06f0a12 0x1b1c0538dd101f6 0x2cc03786ef217a 0x1a6461f8c59006e))) (q (q (w 0x1a1c34d85c10336 0x42f426180a6837b 0x316401b86ef037a 0x289c02c80b300de) (w 0x1a6c2e08699187e 0x2b202cc687069a 0x5fc253406f802e 0x148473b806e814f)) (q (w 0x2c32053c17f014e 0x40c488240ada246 0x145472340b387e2 0x2e847038d06837b) (w 0x3e41a641ed8d42 0x8f6009838c83e3 0x92e35083651635 0x26a12bc62911ed)))) (q (q (q (w 0x445a12cc62121da 0x99479e42af864a 0x112c6ec42df84ba 0x2c8457285470f2a) (w 0x1e743e9877b0eaa 0x27d418c83230502 0x2b3c5ae876d0ede 0xad4173893f1622)) (q (w 0xc646074321891a 0x3f148848383066b 0x27d454487230ef6 0x97a1a4c7690ede) (w 0x97e0358b9516a2 0x3b94668810d0e79 0x97e06c825e86eb 0xd2616f834906e9))) (q (q (w 0x24121bac3bb0f4d 0x149a1bbcccb0336 0x16c40f4821516a6 0x14dc7328aff011e) (w 0xe0419089948703 0xa3c48888490b92 0xddc4d689b10516 0x2b3c5ae831704f6)) (q (w 0x11404d82b50b36 0xdc09980590596 0xe0629b85791996 0x1141c0837712b9) (w 0xdc09980590596 0x3dc6eb43818a6e 0x3a1c50380471ac2 0x14dc66586db069e)))))))) (q (q (q (q (q (q (q (w 0x2c7c16f8334808f 0x2654031836516f6 0x18e4d689b112ba 0x166c26f8e45019a) (w 0xb2c022809b056a 0x16466580370266 0x18c1fb8ef885bf 0x39d433d8a81019a)) (q (w 0x146402082df1bae 0x11404d82b50b36 0x332c01b81330596 0xe0429b83c300b2) (w 0x2dea031c579008e 0x25744ca89110afa 0x19fc2618fd51362 0x26c15a80071cba))) (q (q (w 0x4cc02c82cb008a 0x1cf216fcccb006e 0x2c7408180d9034e 0x24fc1b28e93163e) (w 0x257219ac2b505ce 0xd0c12d8335120a 0x14640318041062e 0x11404d859b05be)) (q (w 0xdc09980590596 0x14dc1e18ccb0336 0x15e402383810392 0x14cc0374047944e) (w 0x42483540638a46 0x226c45f891b05bf 0x26c02c82b5006e 0x12344ee8e48866b)))) (q (q (q (w 0x22c416f890e8687 0x130c19a8343111a 0x26c02c82b50d0e 0x3a1c62c8ccb006e) (w 0x2dec48842df8db6 0x3a1c16f899502da 0xad41be8c590db6 0xb2c02286b50136)) (q (w 0x332c01b813300b2 0xaba0b6c0470af2 0x257444782df86ca 0xc844ee8348866b) (w 0xb9c49f848d04be 0x2232190c365056a 0x225c44d8321144e 0x1a1c2cd8365055e))) (q (q (w 0x11c0b683350986 0x4cc16580451996 0xc8604d803700b2 0x35c04d913713f1) (w 0x222466a8059006e 0x26c0b683350642 0xdc09982cb008a 0x3092023c04700b2)) (q (w 0x3a8445a416d8312 0x224429b83768643 0x28646418365055e 0x26c0238eb10db2) (w 0x16416580370266 0x30fc4db40478d6a 0x245219aceb10db2 0x26a44cc89cb171a))))) (q (q (q (q (w 0x316436d8e3f1d0e 0x16416580450d0e 0xcd466580370266 0xd941578058866b) (w 0x27e21a1c0370136 0x187c06684c101fe 0x272c1a188931d0a 0x1144d484c31996)) (q (w 0xdc09980590596 0xcd404d896106ca 0x1b02022c047187e 0x22142fd8a150ebe) (w 0x26c44ae89a9111e 0x3b92023c2cb136a 0x1ba19ac6a111e2 0x1a483443438942))) (q (q (w 0x9b4178434981b2 0x9b615a87711682 0x1439383071575 0x424081810d003a) (w 0x50409d8aad02ba 0x144c3b187230e16 0xb9c49f8a150666 0x16406b809b056a)) (q (w 0x1b146c24005806e 0x24146f3851d0a52 0x289c3438db7158e 0x130c8858bdf0336) (w 0x1b9c024895c803b 0x26b467f89a91c7e 0x2d04414801d1362 0xdc04d82b5142a)))) (q (q (q (w 0x765ef80590666 0x28543ad89f50641 0x26c15a80451972 0x32e400e803700b2) (w 0x144da401d808a 0x247a183c01d008a 0x277448f432198b2 0xdc343848d18b2)) (q (w 0x1451389a50986 0xb7c4b64377808a 0x141bb89e9226a 0x26c02c801d060e) (w 0x19a002c045006e 0xb9c3438009000e 0x130c01b81330136 0x1c6c4fa8ea0803b))) (q (q (w 0x130446180ff0276 0x35cc06680e70f86 0x114513809b00b2 0x19e00e84c3006e) (w 0x442c31c8c590305 0x740338e3b1b02 0x11402c82cb0986 0x39ea033c045113e)) (q (w 0x30fc513801d11a6 0xc1e2848b9285bf 0xe6c58f80cd14f6 0x26c15a82df064e) (w 0x19e02c800500ce 0x141216fc07520d1 0x38fc58180b30306 0x1a1c2ba85bb1c76)))))) (q (q (q (q (q (w 0x164165809b05ce 0x2ce62c9135008a 0x44d40cd8a271cf5 0x403a00ec01d0166) (w 0x19a059cc0705fa 0xc9c4cf401d803a 0x740c9888e80cf 0x2c9a002c6e7000a)) (q (w 0x26c2fd86a106ca 0x2f7c4d88059064e 0x144ae8045136a 0x23f400e82ed003a) (w 0x1d7c75e4005803a 0x295c7e7401d8d76 0x2ada0c1c36f0c56 0x4fc40f871b009a))) (q (q (w 0x1d4a176c10d00ca 0x2794322864b04c2 0x2a244fd8807178a 0xdbe2fd87690eda) (w 0xc7c4de89330e39 0x2db471b813f0662 0x24fc03a81a712b2 0xad412f811105ce)) (q (w 0x142a888ba86ef 0xdbc20289368703 0x1c0439c81db0ed2 0x4fc09d80651326) (w 0x97c2fd82e7127e 0x1a8c235438d856a 0x2f145d083bb0cca 0x1c6c54489fb126e)))) (q (q (q (w 0x17ec173893f0e3a 0x4ec068838c8737 0xe361bb81110736 0x27d41788263181d) (w 0x3444fc813b0e36 0x4621cdc2b50006 0xbb42748d1b0906 0x272439e83db1f6a)) (q (w 0x1ecc7ad82f104c6 0x1c6c3ee89fb13ea 0x444173893f0e3a 0xddc15a825f0bf6) (w 0xdbc3ee8c308233 0x1c0439c81db0ed2 0x4ec03282d11326 0xc7c1cd8119027e))) (q (q (w 0xddc1c0838d0662 0xb9c49f859b04be 0xdc0028111056a 0x4662fd80590136) (w 0x322c391850f077d 0x1f943b4876f105a 0x38dc4de826d05e2 0xad4173893f0692)) (q (w 0x3d6a12fc1a70222 0x1da4401864b0742 0x1b9c2b686ab08fe 0x97c4cb82a70a5a) (w 0xccc198831f111a 0x249c4ac895b062e 0x4644ce8c59121e 0x26c02c81330bf6))))) (q (q (q (q (w 0x4660028a27006e 0x1c5eb822104dd 0x2f5402c82cb008a 0x142708a270b76) (w 0x26c17386870aea 0x289c61f89988443 0x143c480425f8232 0x1f4c09f813b1642)) (q (w 0x724178876f0e46 0x245448b8e3b0442 0xb9c49f853d18b2 0x26c0888059056a) (w 0x1412f81190c7a 0x30fc48a426d806e 0x964198870885a3 0x1c6c5448a091d7a))) (q (q (w 0x1ce44c9813b0e3a 0x3f542d7804103b6 0x3d6c17881c904c6 0xb9c49f86870b36) (w 0x13845138059056a 0x26c01b80050222 0x9ba0edc5750b92 0x13a45d4874f04b6)) (q (w 0x2f8c2d783d504b2 0x27ec34385c90aea 0x1dc441a87bb0ed2 0x19409d80d10df6) (w 0x4384173893f027e 0xb440ed876f0e46 0x44402c863d0232 0xdc002825f0136)))) (q (q (q (w 0x1364296888884b3 0x2cfc002416b82d6 0x5ac263851884b7 0x164193825b1ace) (w 0x8d40cf877682d7 0x7a40b58737160a 0x19406680d104b2 0x1c8c50a813f0276)) (q (w 0x76c3b4876f1512 0x11415a82e7127e 0x97c31e809b0222 0xb442e48037000a) (w 0x15d402c811904da 0x1408c8381213e 0x2f40ba814e82d7 0x2de40d2812f097a))) (q (q (w 0x1d3c3a98c770e52 0x72c7ad82e7127e 0xad408889f505e2 0x3c7419d8516817b) (w 0x1c0438187bf0ae6 0x1af430080d10df6 0x1a944f281af034a 0x430c05e831f129e)) (q (w 0x1f5c50a904119e2 0x1c9454489fb13ea 0x1d409f871d0e36 0x166c08c825f02d6) (w 0x44415a82e7127e 0x16404d8037000a 0xcd43208ae0817b 0x4441938a851dce))))))) (q (q (q (q (q (q (w 0xccc00e41198d42 0x21fc3b6401d81ae 0x1d411081c905e2 0x44402c82b503ee) (w 0x269401b863d0136 0x32e471d8005144e 0x2f41908045017a 0x1f742c3412f808a)) (q (w 0x10342fe83bb0f32 0x33c429e86fb0f4e 0x1234173893f13ea 0x1c6c5ac414f8a82) (w 0xd240d380d1029e 0x316448f807505be 0x26944f1812f139e 0x16415a80bd1972))) (q (q (w 0x140888a27008a 0x294a01bc09b006e 0xdc0028a250b82 0xde37388f2800b) (w 0x762022ca0b19fd 0xa5a02cc04d04ba 0x8ac052869b041e 0x19d463d83b5206e)) (q (w 0x336413e85e506a2 0x5fc4c2852d01f2 0x2f63508b288137 0x191c3c682371859) (w 0x201c6ed8f6d1ca6 0x20942348a090fbe 0x341c509881d1046 0x17ec311837f0ae2)))) (q (q (q (w 0x32a41c140f98d42 0x1e1489488470136 0x237c7d18365106a 0x266c74f89a10c46) (w 0x186c18786a1000a 0x20bc13d900a8137 0xbec7b68f7100a2 0x1eb464a81e506b2)) (q (w 0x378415f89990e1e 0x26c4a1868b1d3a 0x2684002899b130a 0x26e30d830f1d3e) (w 0x3a74458870f0b55 0x26c1a68b2d1286 0x3a7c4d080051336 0x26e30d830f0d42))) (q (q (w 0x26c4ad86e70c7d 0x1b9c0c38c608137 0x11fc1dc89f2825f 0x53e0488e19084a) (w 0x138c2a58df91409 0x37c463a81c90ae2 0x20bc3ee837f07be 0x188c7d18833100e)) (q (w 0x2184435816b8d42 0x446c1ea8ef9029e 0x32c2ee85710bf6 0x23520bac62314be) (w 0xd3433a8a1f0ac2 0x21bc80c8b2d14ee 0x428c0ba8a5f1292 0x1ad4899809b000a))))) (q (q (q (q (w 0x32e20bac63d0136 0x17742ab817511ca 0x8dc72341758136 0x394c32390ed0cb6) (w 0x27ec40088331a3e 0x1fa454d87ed0fba 0x37c40a783d519d6 0x25744b085710bf6)) (q (w 0x1a6c659893d1fba 0x3fd450c86a114ba 0x2594431869d0c46 0x1431e817512c6) (w 0x26c88185dd0aae 0x3a7c359414f8196 0x40ea0a7c14f0136 0x147439741758a3a))) (q (q (w 0x3a44c041cb920a 0xdac8198f4683b7 0x886596894883d3 0x2582115c9c51396) (w 0x10d211ac01d0bf6 0x72a11bcea106e2 0x3be47548a390336 0x297c45441cb8986)) (q (w 0x3b9c157888e84b3 0x1dc47a3825906ca 0xc9c1bc88290f0a 0x125429685dd0396) (w 0xd34294851d00de 0x96e3008e7084b3 0x742a58bb10c06 0x25a4444833301ae)))) (q (q (q (w 0x9644b2895d127a 0x297c49f814f069a 0x440c35085dd0396 0x1bc231852d0136) (w 0x86200ec5290a3a 0x93c05081f50562 0x397c0ed841118de 0x264453a843709b6)) (q (w 0x440c2ee8005003a 0x14b40cd86b514be 0x11e404d83e9092a 0x76294851d00de) (w 0x24f44b482351111 0x26c745801c8143 0x254421d883e803b 0xad4773804683eb))) (q (q (w 0x20a43c2877103ea 0x1ad40508327162a 0x387c4a440478d42 0x258210cc9511296) (w 0x2e4c4b189691c3e 0xb0c53983170432 0x135421b8047069a 0x1a4c6d8808f00fe)) (q (w 0x17740028427083e 0x11e284819b14be 0x131c2678da90a31 0x125402383e9003a) (w 0x14b4294851d00de 0x17740e5814f2206 0xa3c2d9401d8136 0x447c4a8894b107e)))))) (q (q (q (q (q (w 0x28406683270456 0x131c1a684d91c96 0x23c03f85192226 0x408a023c6a10112) (w 0x16cc59380a187c2 0x252458c9121182e 0x25344a886a10d6a 0x10a426383848433)) (q (w 0x8d61e387731c96 0x252c4a28ca50431 0x6f45c942198d6a 0x272c0888c871a0a) (w 0x27fc31789b11136 0x3e8c2f5877d13f6 0xd941c1877b1412 0x2e844e241bd8d42))) (q (q (w 0x1df44fd81bd13aa 0x6f61b286a10706 0x1c3444d816b1125 0x8640de8ca7065a) (w 0x24fc2ee81f7000a 0x28120b5d1030d6a 0x1f7c40381c921da 0x208c4128f491412)) (q (w 0x152c6f881ed103a 0x44431185710a9e 0x24f44b4888912c2 0x5ac4b1896512ba) (w 0x24fc0028047046a 0x1a842ee81cb14be 0x31f2023d1030336 0xee40ba416b8bba)))) (q (q (q (w 0x441c23f80f313e6 0x17ec2b882370616 0x24f44b489610c46 0x3ce0ad800512c6) (w 0x3afc54489fb1cfd 0x2ec419a876901a2 0x276c4d881111dce 0xad41b283270d42)) (q (w 0x2cb408c89aa837b 0x3a3c8174119837a 0x25444a58c170b66 0x3cc193822b0232) (w 0x1fc11a816b069a 0x18cc76a85190082 0x140cd801d008e 0x297c49f814f2206))) (q (q (w 0x3a7c04d85dd0396 0x18dc731806e803b 0x1b642958c29202e 0x26c2ab801d1972) (w 0x2074245913a803b 0x188c2fd8ba71426 0x4492023c6a10ae2 0x11c287855914b2)) (q (w 0x188c2fd85710a8e 0x67c13d8f26808f 0x1f744038e530c8e 0x303204dc82f1066) (w 0x3c9c10b827b0392 0x306a079c0910bba 0x46614385ff0356 0x5ae1e385d10f1d))))) (q (q (q (q (w 0x13620dec17f1fc9 0x72e35685230076 0x3be20f6c3470699 0x2c8a10bc00507f6) (w 0x10cc0ee42198d12 0x1b9c2a88e3483bb 0x1804794422b914a 0x3924489424f8bf6)) (q (w 0x772115c22b04b3 0x2ac41a641dd8a46 0x33dc5158f0084bf 0x17fc7f8858084c7) (w 0xa5e07b8e8c84db 0xd32158c3c72135 0x129418442d18bce 0x13bc02f84ea85bf))) (q (q (w 0xbb60928e0f1f26 0xd32184c5d70ddd 0xb0c1a643219956 0x1f5c32186c08587) (w 0x4ec38e872513f6 0x2d5c1a6433596e6 0xd1e08b85a28677 0xd321a4c0d71de9)) (q (w 0xb741a641b38366 0xb86170834c85bb 0xd321a8c9f10699 0xd141a643398672) (w 0xb8e171834c868b 0x3f2172c2e50699 0x3841a640fd8596 0x3a6074834c81c3)))) (q (q (q (w 0xd32077c0ef0699 0x6dc1a640fb81f6 0xafe15f834c836f 0xd32160c2c10699) (w 0x6e41a6433f867e 0x6fe0df834c8373 0xd320e0c2cb0381 0x1c141a6436f9676)) (q (w 0xde6584834c86ef 0xd321c0cc630699 0x31741a6438d98a2 0xd061a0834c8737) (w 0xd321d0cc730699 0x336c1a643bb97a6 0xf6e474834c877f 0xd321efcc4f0699))) (q (q (w 0x210c1a643f59a76 0x101646e834c87f7 0xd32206ca0f0699 0x32541a6440f9c66) (w 0x10ce72f834c8823 0xd3221aca790699 0x3b4c1a6444b9dba 0x11ae79a834c88d3)) (q (w 0x3c1a23ccc1f0699 0x36841a6447b8596 0x120e786834c88fb 0xd32245c5b50699) (w 0x34841a644a19de6 0x6360c6834c894b 0xd320aac1550699 0x26141a644a79ad6))))))))) (q (q (q (q (q (q (q (q (w 0x130653a834c897b 0xd32267ca490699 0x3d5c1a64205840a 0x13a67b7834c89a3) (w 0x3f32275ca4f0699 0x311c1a645058596 0x149e526834c8a43 0xd32072c0e50699)) (q (w 0xf2c1a64247848e 0x14f6698834c8797 0xd322a0cbf10699 0xb2c29c426984d2) (w 0x156662d834c8a73 0x41e22b9c2cb1cd5 0xb2c86b457d8596 0x16be889834c8b37))) (q (q (w 0xd32211c2cb0845 0x36e41a645b19ba2 0x16de539834c8b6b 0xd322ddc2cb2255) (w 0x1f241a640d381a6 0x17261658f688b83 0xd322f3cc8f0699 0xb2c0e344cd899a)) (q (w 0xd61658034838f 0x248a2fac2cb15d5 0x43141a645fd8596 0x18c66a1834c8bff) (w 0xd32319ce570699 0xb2c5004639955e 0x19061658f368c7f 0xd32321cc7b0699)))) (q (q (q (w 0x38541a6464d9cb6 0x17ce2f9834c8ccb 0xd321c8c3910699 0x40241a646878d6e) (w 0x9de13b834c8d1f 0x3d020a2c1450699 0x44c1a646938596 0x19f633e834c8227)) (q (w 0xd322f2c5e50699 0x76c1a646a399b2 0xac616582b083b7 0x15aa165c1170e29) (w 0x188c6ed434d8dce 0x11bc2aa456b8ae2 0x1ace0d082da8d5b 0x1ade292853500dd))) (q (q (w 0xad41788f3f1269 0x1c266a288b28e0b 0x3654178470f93ea 0x1c9e11b88b28e2b) (w 0xb52394c0051356 0x1cde18b834f08c2 0x684587836d0e09 0xd645a24705834a)) (q (w 0x144d5862303a2 0x1ce471c839c8e73 0x198c39b86cb0bf2 0x1db43f688070b3e) (w 0x1ca44da86db0e0a 0x25cc4d686710c46 0x26ac0e882b50266 0x5bc09f46cb800a))))) (q (q (q (q (w 0x1c2403a876f0e46 0xad434b85d1132a 0x1c2600289ab03a2 0x1b6c393c7271369) (w 0x1b2c00289ab0e12 0x1cfa365c1f71e16 0x3de44d847098e1e 0x1b2e0fb8f0b0d96)) (q (w 0xad402587091ad1 0x1b2c00289ab03a2 0x39bc23082d68e13 0x1b6c15a81330ce2) (w 0x1c9c36d86990d96 0x1b2e00289ab0e12 0x35a236dc61b11f9 0x1d844fa87450e0a))) (q (q (w 0x1b2e0e886cb0eb6 0x144d58973135a 0x1c1489e89108e0b 0x1c164d8804b0dca) (w 0x1c12384cf091351 0x1a8455d47058e52 0x1c1430d89b48e1f 0x1c9e36d89b48e0b)) (q (w 0xbec60a820903e5 0x2fcc4d942098296 0x38944c74729934e 0x1a0c152473780f2) (w 0x3324383877c8e73 0x1d8e73c910c8e7b 0xb8a1a1c4950685 0x125635f819f062e)))) (q (q (q (w 0x13320abc50102ad 0x15d42de841f07de 0x19fc73943ef8b6a 0x10a402a84c1099a) (w 0xbc2266c5b5083e 0x117c84645019eca 0x6fc07d803f09b6 0x1c0201fc5b5131e)) (q (w 0x40ba0dfc9bd2086 0x1c3a0d5c3310356 0x3654750445f856a 0x1d9e0788b5e8d7f) (w 0x20f2157c363055d 0xeca3baca8913f6 0xe1420f85fd005e 0xf1c11a8ed1098e))) (q (q (w 0x2ce211ac7731c96 0x263a3bbc01515e6 0x35647c685190812 0x1ba3bbc7770986) (w 0x275a3c7c7ff0c7a 0x1e5670888ef120a 0x130c10c910b13ad 0x1e943ca878e8f4b)) (q (w 0x23023c7c4c31472 0x2fc09547959d42 0xec00b47bb958e 0x3f427a84ef002a) (w 0x130c3388e5d0afa 0x94416e403b95e6 0x15c32a80af04aa 0x351c33b84ef1b5a)))))) (q (q (q (q (q (w 0x263c2558ea507da 0x398c2b386e90316 0x11f457984ab0812 0x9462d784c309ae) (w 0x15ac3c68d7b1ab9 0x188c2b8840b1fe6 0x19564158cf884ab 0x9544b58fbf13d6)) (q (w 0x2274460855306e2 0x273443c895313ce 0x3fc1ff84e113be 0x241428c83ed09de) (w 0x16bc1dc82510336 0x3c3c261847d09ae 0x946066878f0eee 0x9442fe803b0f75))) (q (q (w 0x1104279403b8eee 0x4354752812b0992 0x9560918a3c84a3 0x38c64b84d70762) (w 0x110626181331eb2 0x3efc3bd912912d5 0x8dc75089eb13ea 0x254c4f388c110a6)) (q (w 0x21e483080e71cca 0x110401d82d10d12 0x4a264c7770f1e 0x5843278507205a) (w 0x12ac7318567084e 0x28f402880570992 0xec57984c307da 0x1a244c786710882)))) (q (q (q (w 0x110401d80e71cca 0x110401d80e704a2 0x136457987770986 0xdc4131403b8986) (w 0x22740b0c8c113d6 0x1dba128c87912a6 0x181405c42639a72 0x1f7424a85848173)) (q (w 0x2e43a6444193f6 0x1a8460140b98d42 0x20d413180b90576 0x3fc23184e10ee2) (w 0xdc42b889df09ea 0x299a05cc6050c0e 0x1bdc15d81d50a9a 0x181c30280b905de))) (q (q (w 0x43a4231893f0882 0x3fc26d83b904a2 0x277c284872f0986 0x15c4296811f10f2) (w 0x1a8405f8f33139a 0x23041b8852b13d6 0x5c10c895309ea 0xec2948b390a3a)) (q (w 0x2dfc2ed40b9802a 0x1da438e8b65123a 0x21e407f872f0172 0x13d44608371023e) (w 0x147400b821912a6 0x5401d85291672 0x5c885821913ae 0x130c01d85290a3a))))) (q (q (q (q (w 0x27ac5488cf88173 0x2e44eb89cd13ce 0x2fc79984db0772 0x5c10c84f52216) (w 0x147429585090986 0x440205cc03b0a52 0x201c2b590ed04da 0x209454d8a090fbe)) (q (w 0x341c6f8881d1046 0x94635086230ae2 0xbc39b8b430125 0x204421085d51a8e) (w 0x9444e683c71ce6 0x277c4a989e713d6 0x66c26183ff09c2 0x351c26e425188c6))) (q (q (w 0x25a2131c4d50842 0x9444eb41c5838a 0x442c86a86730d22 0x1bc1a1872f0432) (w 0x14ac28484c30336 0x2e401d85290a3a 0x24741b88d2e8433 0x21e44a989cd1182)) (q (w 0x2e409580510bb6 0x13d410c8f050812 0x130c86a869107ce 0x283421b42518f4a) (w 0x98e1f384c304c6 0x188481680570255 0xf9c27a80b904a2 0x130c86a86910432)))) (q (q (q (w 0xfcc64b826280af 0x2e401d80570266 0x102469582190956 0x155201dc03b0432) (w 0x353202bc51509ee 0x1aec2a3850f0a16 0xc1a05cc6a10d7a 0x3ad4777412b862e)) (q (w 0x86601d8af71f22 0xb82128c00512d5 0x6142534263a1d2 0xfce33b82e0860f) (w 0xf1430785cd0b21 0xad41928e92878b 0x3a4c3338d5a8883 0x94c0e0449586ca))) (q (q (w 0x40142c884db0072 0x26c2253c6730cea 0x132636c86e317ca 0xf742018b330781) (w 0xf0603a878b0e02 0xf045f490bf0a35 0x1d481c80d901a2 0x1df44fd80b88783)) (q (w 0x379422786088173 0x27226ec3270d7a 0x208c4138aef0fa6 0x34a43aa87f709ba) (w 0x68405c908b17d2 0xc9c35080750782 0x2e60e88b2a813b 0xf062ea81b90b31))))))) (q (q (q (q (q (q (w 0x13762e690a50851 0x1a6434d86e50bbd 0x13d600284db0cea 0x22ca283c3f30d31) (w 0x334c4d8851ba25e 0xb822aac0051356 0x27d45888acd0566 0x26d22b5c1ff0e7e)) (q (w 0x24441448eb30aaa 0xad414685008aab 0x141c07f81d11362 0x1b9c73e894519a6) (w 0x21242aa895d0e52 0xc404288d91222 0x26ac4d38061005e 0x37ca280c009000a))) (q (q (w 0x21222aac5571526 0x26a22c2cfbb166e 0x380474e89b50f26 0x5ec4248c79111e) (w 0x3c40a681491f76 0x4cc0a78e9f1362 0x44bc4d545db8aaa 0x18164da8289000a)) (q (w 0x26c4304c6e314dd 0x31e44248e010c0a 0x5340a481851166 0x15562ed89110aaa) (w 0xc9c44786d11369 0x15522edc317064a 0x1324537455581e2 0xc4017872906f2)))) (q (q (q (w 0x24442ab85011352 0x15aa302c555010a 0xc401780610512 0x74400488d91092) (w 0x2144888605128a 0x2600289ab0aaa 0xbc00484f512b9 0x140404380850066)) (q (w 0x2d52004c5570aaa 0x1d143f081fd0042 0x176c8128761209e 0x860e890270bf2) (w 0x84043ca6f1289 0x26ac4888f0b0992 0x861be89a9000a 0x200c4c58f391091))) (q (q (w 0x17ec2c280cd0eea 0x380425d89b5064e 0x26c4099814f0012 0x2cb44d844c99d3e) (w 0x251400289ab1d3e 0x26a401080dd0992 0x2a9c38640219366 0xdf447180dd0afe)) (q (w 0x3742bf85848993 0x53c74f89b10992 0x1a6a264c9a90266 0x15fc069867d0a82) (w 0x238c26480d38cde 0x864d980210012 0x34a022c0451ed9 0x26d463089b104ee))))) (q (q (q (q (w 0x26a400488e3048e 0x34e37380051356 0x244400f88590bed 0x26c409780dc848f) (w 0x26ac06982471d3e 0x1b9c54989a9000a 0x844ae8729128a 0x22ca010c9b30aae)) (q (w 0x1a84069cb4506e2 0x155c394894503a2 0x144d586231222 0x8466989b101ba) (w 0x3aec62f40dd9366 0x91e1b28b450cce 0x74466989b10c46 0x144d58a6f128a))) (q (q (w 0x2d143f68c5e84ef 0x2c4431184c98eda 0x9dc48844f586ca 0xd945a2427792ba) (w 0x292c274450183a2 0x15564ae83270e1a 0x15542f8836b1165 0x14044a284bb0d16)) (q (w 0x26c4350828b0c46 0x9dc36c86e3136a 0x26ac48880dd12ba 0x26cc0108009000a) (w 0x122c56583768013 0x1b6433989b5165a 0x1a7434d894512ba 0x174c74e89b10e76)))) (q (q (q (w 0x155c01080091d3e 0x264d980051356 0x19d42c6402191fa 0x15fc34c869d0a0e) (w 0x9de1ad802681bb 0xe0c8458329216d 0x7442648f668653 0xdde525814c86b7)) (q (w 0x214c4f5828d1825 0x277c4d989d712a6 0x12ee67389c08917 0x1744264c85f1365) (w 0x3c5470b83c70852 0x2552283ca970986 0x14ea2aac8870666 0x1744150456b88a6))) (q (q (w 0x130c01082b10b0b 0x131428383850ad6 0x1872158ca971e2a 0x28cc0da8d6d08aa) (w 0x19d41e3909314ee 0x15ae28384c50cfe 0x176e5d58de90ef9 0x17de4b581790299)) (q (w 0x17da302c91d0bb6 0x37da2fbc605064e 0x17dc0cf85970bf2 0x279c429863f13ae) (w 0x35b44f5849908e2 0x29440b58509047a 0xf1c15880ed0c4a 0x141c23f8e170cfe)))))) (q (q (q (q (q (w 0x15ac78a84c5152e 0x1266238800c8563 0x694335862710cd 0x15ae16d82d50342) (w 0x8f22fbc27f1f91 0x28cc212845508e2 0x131433f83c70baa 0x141c78a8a971c2e)) (q (w 0x11ec585849888ab 0x8224cc67f084a 0x174426186058542 0x385c1e382b10932) (w 0x131454b8507070a 0x82158c4551e2a 0x5ac30244558a86 0x141c1c282b10afe))) (q (q (w 0x3c5454b84c50986 0x3c7c66f806e82d7 0x392c1e387730a52 0x12c478a851900fa) (w 0x16f428142b182d6 0x126671189c0870b 0x2fd404686f31532 0x17403184b721a2)) (q (w 0xac412a841308e2 0xf1c2588f150a32 0x18e0b58e4b08a6 0x1f403185850849) (w 0x146415882550042 0xf1c0b584b11e2a 0x18c2c2842880c7 0x1f415882550042)))) (q (q (q (w 0x12c41e38f150a32 0x1f41d9406382d6 0x15ca046c429083e 0x263c1db84250122) (w 0xe3478a8a970766 0x17340b584b1078e 0x195c282425580c6 0x1a6a25bc611145a)) (q (w 0x2341c684b7094e 0x5ac54b8f150962 0x173403e842500be 0xfb430283c700c6) (w 0x12ac12a807d084a 0x5ac25885cd011a 0x18c54b83c71e2a 0x3ba43068ada80c7))) (q (q (w 0x28b424c407d8a76 0xf1c2558a330ca2 0x5ae34d89b2811b 0xccc4af8b93128d) (w 0x270c448841914be 0xffc0b585431382 0x19cc25585cd0c7a 0x24c2be84ef011a)) (q (w 0x13142918e73005e 0x12ac257849700fa 0xf1c212841f08a6 0x23628485cd00c6) (w 0xf1c760903d00f9 0x39ca049cf050b9a 0xf1c044802f0c82 0x194465784ba84ab))))) (q (q (q (q (w 0xbc01c84290b32 0xec79985cd078e 0x227422f89528073 0x3d3443c89eb1382) (w 0x2a5c01c83b31196 0xe601d8f3300c6 0xe20b8c171026d 0xe6046803b0126)) (q (w 0x129c83640938992 0xf1c1ff801d0dc6 0x1b5c32c44198b9a 0x11dc20c841b0c1a) (w 0x147ff83fd082a 0xf1c04680390126 0x235c29d40398b9a 0x1a4c33f807f078a))) (q (q (w 0x17f42fa8e731e26 0x18c1e38039000e 0x182c07e40398b9a 0x135c26f867f098e) (w 0x173403183c70072 0x1fc76380128073 0x131423d83b5078a 0x135c60e8ed50cfe)) (q (w 0xe42e683c7152e 0xed424b9090811b 0x2a5c263823d08f6 0x1c62049c5cd078e) (w 0x263a1e2c013092e 0x107c2c88651148e 0x39cc07383b3076e 0x14941e28a970126)))) (q (q (q (w 0x173401c808d0a6a 0x95426e4093878e 0xe404685250126 0x10da01cc5cd078e) (w 0x19fc11e83c50796 0x7c45288e7304fa 0xe42da85cd152e 0x12ac03e408d878e)) (q (w 0x10dc1da841f09ae 0x173454b83b30862 0x2341e380390b6a 0xf14251909c80fb) (w 0xf2c33f840c811b 0xf1c046807c8127 0x1f62e680390126 0x254c2ad82fd1fc5))) (q (q (w 0x18c0b588791382 0x2ddc0b78944811b 0x1dcc5ff808c82d7 0x11fc2848e73019a) (w 0x19cc7528681213a 0x2a5c2e68093087a 0xf1c01c84d70b6a 0x19cc34d807d098a)) (q (w 0x2d84603408d8b9a 0x21e44e08853047b 0x1a6c046842515ce 0x3343b980630ce6) (w 0x131426b85091ce6 0x10f484e84af08fe 0x16d454b809300fa 0x2361e385cd0072)))))))) (q (q (q (q (q (w 0x109211ec23d10f1 0x247212ac3ed1a8e 0x291c4e08853047a 0x2b7c2c881b90ca2) (w 0x427423f84af011a 0x39cc26b80cd0a12 0x1f43b984c5087a 0x2a5c01c85b50126)) (q (w 0xe62e68063078e 0x1f60e481d11ff1 0x23609d81c920a5 0x1464049c0e71db5) (w 0x20e01c808300f2 0x2704073cf331035 0x2cc573423d8a5a 0x24c11e80cd01ee))) (q (q (w 0x279c284852d1382 0x214c03188790072 0x9f688389c08167 0x2cc78789b30a8a) (w 0x137a059c8c10106 0x206a11ec3c7047a 0x8f407b898f04aa 0xd0c20e89c10126)) (q (w 0xe41e388c10166 0x1adc76840b38872 0x2b7a11ec0390166 0xe41e38b0b0846) (w 0x192c6678c0684ab 0x17e413e828d0922 0xf1c12a841d006a 0x1fc02a80cd10f2)))) (q (q (q (w 0x20c42989e7131e 0x1adc54680f715ce 0x8f40f880390166 0x17d4037403580c6) (w 0x7c403183c7006a 0x2a3411e80f7131e 0xd601c80b30d6e 0x1adc01a867f1c95)) (q (w 0x1cf201ac0390166 0x14dc4f58083864e 0x135c0668ae70a12 0x19fc0498e73058a) (w 0x25ac01c89e7078e 0x17e448c85da8167 0x247439b8cf510a6 0xc9c20e85d5082e))) (q (q (w 0x14d429b89eb15f2 0xe44f383c70a12 0x2ce04980b312d6 0x44415a81d10e29) (w 0xbec2de895313ae 0x1fc0298ae70c82 0x19d434180cd00a2 0x137c57f8c1d1366)) (q (w 0x24c0598f0f09ae 0x18401c89e7078e 0xa82059c06310f2 0x3ccc4d984df0a5a) (w 0x2ce1e380b303e2 0x6044e080e71181 0x206a073c0b3006a 0x230407381671e1e))))) (q (q (q (q (w 0x2cc01a81811382 0x2e2c38789ea806b 0x26cc15a84ef07ce 0x39e5f689528167) (w 0xf1c2da80bf0166 0xd444e806310f2 0x3ccc01784c31e1e 0x1462059cfd91366)) (q (w 0x3ccc01780b31a8e 0x2ce01c8fd91366 0x4440e88d3d026d 0x59e2e082f4817f) (w 0x365c3be90f515f9 0x7fc0e68c71065a 0x34ac4f584631792 0x22744c685090a56))) (q (q (w 0x254c0b3896b006a 0x275c4f3828d017e 0x1dcc1a183c707de 0x2a5c031887900c2) (w 0x270401d89b30072 0x40d409b423d8166 0xd6474a877f0e3e 0x8f4725867505fe)) (q (w 0x254c15f816712d6 0x275c429828d017e 0xfbc03c805100a6 0xbc07e8ae70a32) (w 0x279c1e38a97019a 0xd4030806310f2 0x26cc01c87730686 0xbe05989c10076)))) (q (q (q (w 0x1fac06b83330ad5 0x20d441885c11682 0xd6451f8f6d12d6 0x104028805305fe) (w 0x1c1a03cc9df131a 0xb8c40180d70666 0x165c2fc8eeb18fe 0x3db42a5825a817f)) (q (w 0x28244a991110d72 0x1d0439f807913f6 0x67c0188cc70a32 0x1cdc429828d017e) (w 0x175420b89d7123a 0x118c3508af90b7a 0x142433a86830cfe 0x3b44739806f13d6))) (q (w 0x2a5c0178dff1c06 0x21e44c689e7078e 0xd444e89df00c6 0x26cc01c87730686) (w 0xbe05989c10076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(4,123709420675158),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,136904298537032),(15,3800484175735572308009),(16,14362550358),(17,10773348923201055662093),(18,8782545832198088765692615363829798),(19,886396201694690895436865437737),(21,128450877253388956818538501),(22,515044718053547161499015979150),(23,1117018615159341193),(26,1117018615159431305),(27,1121522216397709481),(28,16175112393),(29,15101255881),(31,623996742056116353014510436404),(34,4612194981816908103740),(35,2535581006945672002919285360492610),(36,4612163435725708501021),(37,136902150586440),(39,129659876868988179732037639),(43,2535563672762438456112948531413021),(44,262464748901864311817639362599),(49,15369576601),(51,4612194960923100094484),(55,131956026753228),(62,74962182511230063470780455),(65,37783101241484723471327252),(67,1153058408166506550),(70,6161460246087964213268),(73,125907571548307),(77,63641841115897135235019568261974777957),(78,1393949039022904806734252423617379953877000217),(79,7268791877096472420489),(80,153825244208511947824550666482823995916327),(83,9445813953359682707601),(86,4169459615995359846448),(88,515044718533180521813973803150),(89,1117018615159267425),(90,16711950460),(91,4612194980717128286281),(92,4612149924926826389545),(94,563009331411722288),(96,77379554359460933263442077),(97,896314743211597958),(98,6936696433976968110220),(99,8523427206779433664659),(101,548888),(105,64682032850389235608772646),(109,93997782959210404992327709),(110,1153058407227531316),(112,84122639949876),(114,103364630306868),(115,1117010919181811766),(116,10000425012),(117,12886237208),(119,84122639835188),(121,5050817694288225758327104430989413),(122,55313964661118766353457176),(124,2535581006945672002916536581423169),(125,10000310324),(126,5756068780064155664437),(128,2150098845719631791801134525636612),(131,1153045213155139729),(133,1040437629077045423),(137,1085494519158644788),(140,34156213151735781605679149),(141,212945636025492529259076435972),(149,995399429886844983),(151,616562148762605031712776577125),(156,1950140553945595912),(162,689133765310586932),(167,1121520013615366168),(169,140754468741339),(170,1008912430745722932),(171,121508518396059),(172,34155880939179279103795225),(176,9298275936097328668697),(177,14429905046),(179,69218124440399974285623348),(181,117659958190103),(182,77380587521267341570089105),(183,117651435364375),(184,84627131802403763166281736),(186,15101288644),(190,1135037413527748797),(193,4501514520122020519983),(198,1121523861571182644),(199,761196308224704645),(200,8855405539813670256793),(201,140752589430941),(202,9335137996365679403184),(205,1966243),(206,1441241495318749232),(209,10920927390935567114248),(212,13134536697924534214661),(213,4612194981816908029997),(215,2213857015963387609108),(216,732948758531360015135107252228),(217,95119098552372),(219,92919806599220),(220,125905424130100),(222,9187564039927376355473),(223,4516303814638637300778542113075537608471363588),(224,774711505958502453),(225,1026915284316102788),(226,131948912115776),(227,574473094121338893473657421877),(229,9335038905077504163974),(231,968377283910877236),(236,262460819745340580137078677510),(237,11007057972),(238,1153060608935755995),(244,4612194981814492168223),(245,8560329707621518287023),(246,106115556941876),(247,8560329705974398378119),(248,10537312308),(249,1035923583082487942),(250,96722920826060015942467638),(252,10469695516),(253,15975128093302922223652),(258,135802303840308),(259,255046176163273525740431646761),(260,4990049712076604849407683971981462),(261,10920801280799883427865),(267,9445854485755993850016),(268,1139543211977138364),(270,37783064393032572460245033),(271,1806001728584532012),(272,564555668651120852798290796597),(273,140752589643936),(274,12819284141),(275,22065294554938933353062420),(277,136902151045160),(278,2535603291982257610035363467460649),(279,9298280535915096506531),(280,1108003719121936531),(281,102266259734690),(282,4706086072595375068549585390731317),(283,37783101291018821814181913),(289,3969679664935280474793129573946818689151483950),(291,495452588222111782),(293,563003284097785885),(294,14020088505352482988085),(295,812186593374793230411010482246),(296,15503720512),(299,309519166071417308204323258414),(300,15033761832),(303,103366039478324),(305,968382782542872628),(307,1612345298024652847),(308,9335083936123962064948),(309,1391626030229389320),(310,111234309995293603084910637),(311,74357793388417197140197542),(313,72544072541029185182908548),(315,7261357684283166105865730734260265),(329,277330607695589446404865884176),(331,756691059061342248),(332,869296994543485073),(336,16644833367),(337,14647012062339038109700),(338,103366039601204),(339,306287364843642956155075181799184739409945),(342,1022593786930853520905731760198),(343,2398324456700885835801),(344,1080989819751440537),(350,767554863178799545422083964932),(351,12282388532),(352,12550823988),(353,12013690932),(354,115462211084421),(356,1121522765482541256),(357,4612077867332788461599),(360,123709487816756),(361,8855477605102880235652),(366,103366039732276),(367,139104395993293),(368,97867541938228),(369,846774597487591476),(370,103365100077108),(373,124825649622825273462874167),(374,1035946124077498521),(378,104465886920854),(384,544727772133488835955274227729),(385,277329702366310821784260517913),(387,1013394038529761332),(388,77682782190777489442808000),(389,8301899612812734611484),(390,137455463973027),(391,138555177050236),(393,33854018585804027250196524),(394,9187559536325265588288),(397,15385575404921151725609),(400,1121500773102043188),(404,53171269989667405922270528088012300317),(407,51177427936563469212387985891740778502),(410,2535581004225182918266816462766100),(411,262462633392378466706752110620),(412,106115557187636),(413,103366375022644),(414,1139516821281816738),(415,103916399468596),(416,1139514621251829812),(417,1080987620258488521),(418,106115557072948),(419,31133049917338539434254367),(420,96725429056282854917644313),(421,1715931938080702534),(422,1121520016233603232),(424,1107989974219931700),(425,76171182140357687318487176),(426,13134536697924198768681),(429,4058747601066272399401),(430,1567320846489067548),(432,34155880939180379420876841),(435,37783101282031963524636692),(439,103366375276596),(441,262462633466165444101101944862),(442,980480551374888635134881865794),(443,720662262310830132),(444,100616321007668),(447,13245325257006199382081),(448,9445818439363969941556),(450,8523427196882553733255),(454,115461875507252),(455,3800322043399738040328),(456,9187347844051558932532),(460,136904567349449),(461,118210654576692),(464,1107986125392363572),(465,869298643609600052),(467,80273342496835),(470,1116978473051824149),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(477,77378373754321719448969268),(479,139102315061300),(480,8707894637619649519668),(481,16979828883),(487,123708816654469),(489,1026932878649892996),(491,13208377720165357969481),(493,8117297059693469925428),(495,963868736682508340),(497,12027664488512367419398),(498,148380726276937133354443399985792811409452),(501,96718677764131257546350633),(503,594281042772610921781959868468),(505,135800693096500),(506,968378385771446324),(508,269902968640626434001976442908),(509,125357748543540),(513,10920936384940078211079),(514,110512194084916),(515,9482513769126442344500),(516,1121528813467656393),(517,1616852743728062486),(518,115462210887732),(519,756686660007526440),(520,1121500773101920308),(525,1135030266232430748),(533,9076816019291618295955),(534,15053020595190753755202),(536,923326993851793540),(537,887312490618208308),(538,9445872513898734166068),(539,932334193106534532),(541,1441214007528095761),(542,986377388634980484),(543,9298023796647515365416),(544,2398355982999265452054),(547,940945655644529074519124312141),(549,9335178524913699397684),(550,1010270297401675909507230244912),(554,14362550369),(555,279800745413419528413704822792),(560,7895909108658213396501),(563,1657386792662171727),(564,968358592548855860),(565,1139534415212519476),(566,1153060606586691772),(572,97867541979188),(574,118210989957172),(577,120960708714548),(578,18777495616066588528486454448265289732),(581,41875712474323657928622793735316979753),(586,495431697165639702),(592,100616321081396),(594,8117513257766230212660),(600,115462211051653),(601,14362091606),(605,2031840),(606,109962505379892),(607,9335174030108284944436),(608,896305396288897076),(612,2031830),(613,936859236566360199),(614,594281345004065825439253545012),(615,905329639316201524),(616,1031424930250530868),(617,11806479219254303727645),(625,1612349146651091027),(626,80273342496881),(628,1107986123714625588),(629,69218419633342799179481140),(631,14430027926),(634,4169428067157797150758),(636,9335133488917089820806),(638,139103322169492),(639,1085494519158989007),(640,4501501006573352706089),(648,1585329197751574557),(652,131951194325124),(653,64682143544364476748275760),(655,1040449725516685447),(656,72846082535909921343668276),(659,135802303709236),(663,139101174472756),(668,633901773121827541579377868853),(670,9445872513347166208052),(672,9113718503639753105460),(682,9297978754047796494389),(684,127558717841460),(689,9482639878712101863560),(693,487335527000796358573901588477979243216902),(695,562985691509088278),(697,616566985794377865345715175477),(699,15436906723),(701,1121502420355907656),(702,5756068781163868618805),(703,10268876852),(705,9335137989766461898914),(710,1049454175321366676),(717,76472860093818156591759413),(720,7181353014),(721,31133049917338539434254358),(723,633901471333126026386197807215),(724,1076488417469587590),(725,4612235516959917514783),(727,14765154356),(728,8597128604234179313716),(729,4612194981816908087344),(730,13154541620),(731,12617670708),(732,31133566345106709893292054),(733,564564133899063447984381394997),(736,8449478085502699847732),(737,391842307055493139),(739,83567112019992),(740,14020390255875379257397),(752,9150634525732254580777),(753,13208837113166678515750),(754,14765039668),(755,9076662876008936013876),(758,1121520017038909597),(760,37783101291024319976538160),(761,100616321048628),(763,13577312601638340780073),(766,702645114753835061),(767,125906027847732),(772,136905372737719),(778,3210003715043230949396),(779,1139547610292166844),(781,16980582625),(782,1135039063399170220),(783,1139528913761910897),(787,13208377720165357707305),(792,123709756219444),(793,75263934175143027849535540),(794,74357830281905344559308966),(795,1153045214430617801),(796,968374536339898420),(797,131407076245678),(801,116009483796532),(806,74356280534688833165500468),(810,4612194981816908152894),(813,1711436586065436741),(816,139103322169365),(818,84121834528820),(820,13208976760489254903891),(822,31133049917346786107006998),(823,1153058405080047668),(828,3579082725447514112020),(830,8412616109905939562548),(835,8855405539812126695476),(839,75264524470953386689429556),(849,120960373202996),(853,126035128867287808038314025),(854,274854728797754442103533355038),(856,9076816018191838306482),(857,11363464594522804396052),(859,131956228079773),(863,16624685514198298185072648),(866,125908712800453),(868,16107962480),(869,2776734090992922493216646775909920072586829849),(877,139104932773974),(888,626472622134718654160500687036),(890,1751936540138848260),(891,1396146123605008409),(892,1769950938648330244),(893,1787965337157812228),(894,123158187925568),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,616562149537548405349303099417),(899,15385147558008749203476),(900,9445854479707739553878),(901,3514653),(904,262472305979671133941301526556),(905,3350797),(906,16624574865259053319356424),(907,130868618329269356340879401),(913,3514649),(914,3547417),(915,136903559970902),(917,3350811),(918,27807507699143586152136724),(919,8043748802220925706402),(920,3547421),(922,3252517),(924,116011094409268),(926,309519165370242858526209024020),(929,3449129),(930,3481897),(932,3547433),(933,14942340130748496445506),(935,1783483730447679532),(936,1896082519909613618),(937,1819512527466643500),(938,1842030525603495980),(942,2213848007114865426452),(943,3121461),(945,13171538247721515458585),(946,14056905428455328612372),(947,125908846583941),(949,3137847),(952,3547447),(953,125909182669001),(954,126035128867268016761905172),(956,115154353777909426801123369),(962,3547457),(963,3252551),(964,6652877960071084024494451570294788),(968,3318109),(970,1396252227618119705),(973,34155954825245762471010321),(974,3481929),(975,1540278906014343187),(977,80273342496875),(979,14610298737421724516418),(980,756685010740740136),(981,1026900988382969956),(982,900800198816596040),(984,864771401797632064),(985,3383639),(987,3449175),(988,76171182117838041390915780),(990,64987363763653682459099268),(993,1134987379439861884),(995,905316444572688532),(999,3579082725450735714312),(1001,3514721),(1002,963850593599782998),(1004,819735405523927094),(1006,3416421),(1007,3449189),(1008,3481957),(1009,136904567234743),(1011,255046176679795866753950859272),(1013,3449191),(1014,3481959),(1015,12618036865012607426579),(1017,277331515939669825596911108140),(1018,9335061425821332537372),(1021,1035908187637710950),(1027,3481969),(1028,684627416702812184),(1030,1860053722890649650),(1031,1008886589873487968),(1035,7674750865950549016711),(1039,2951807853050911178760),(1040,76473745677187067761393736),(1045,1607853794032148542),(1053,30527885995230375845429289),(1058,1134992872366907445),(1063,8486011239493997764656),(1071,2031703),(1074,16711868566),(1075,51177427936563469212387987540404125700),(1082,13577312604386918735920),(1093,1261055727171215367),(1100,106113409425558),(1104,1585335794821365789),(1107,15385147569556507369540),(1111,80273342496798),(1118,107599010140683813456879657),(1124,876641),(1125,1121514515588096132),(1126,136905372655785),(1128,1837528577592639554),(1136,968382783818088601),(1142,4612235513113841639501),(1145,140754200338601),(1146,115154243088435036375621705),(1147,309519165997544756919495245870),(1149,549499632041312304),(1150,15034138710),(1154,136903963369634),(1155,34154847921514999659569172),(1157,139103053307932),(1158,136354073264332),(1168,235846922043400),(1170,1080982120351064196),(1171,4612194980714980483113),(1172,9187491968584946090036),(1173,3726535069304258691113),(1175,1031445275376517253),(1180,6267574085787558647063809985314860),(1181,123615100264526885496700934),(1183,1491011),(1184,196820165517379),(1191,1387177408666705956),(1196,4612194980714644938793),(1203,1396149973305188390),(1210,1107986123713929267),(1212,9445872508401713160340),(1214,1080969476504428688),(1217,2150098845719447346883892655210500),(1219,756688860038086696),(1223,136349240836228),(1239,210014103412795),(1252,208915598770267),(1257,123622995624126564679229460),(1264,1860048775423770686),(1266,1711436585125765173),(1270,1400655222267109407),(1271,76473782579684604398510133),(1274,3383607),(1275,15100780691),(1276,2287643992258225815572),(1277,3416445),(1278,1040449723704950919),(1279,1720442135448969278),(1281,3210102802481504526356),(1284,3383679),(1288,3121521),(1290,11363757328498918924313),(1291,255041944922882352690147565590),(1292,1157562001754161216),(1293,1153060609405583580),(1294,1612349146651205702),(1296,3121473),(1297,869283245211238424),(1300,175926223011895),(1303,1153021564997255208),(1304,1049444273005002792),(1306,4612122911576070422557),(1307,139103590449315),(1309,76170591758966841065111705),(1311,4612194981814492184624),(1313,309521886228302928163606331430),(1314,2629943),(1315,140754200436937),(1317,86321931657268),(1321,16107044951),(1322,34156139261143708042731537),(1323,1724940787072729168),(1325,819739254820618292),(1326,16712007863),(1328,9335137994716412084412),(1330,16107880560),(1331,262470492037476332793191841836),(1332,17181909207),(1333,609131486839352852615627350041),(1334,563012082002829357),(1335,17181909175),(1336,37783101291044110716018729),(1339,136905708085417),(1341,14765711508),(1342,1153054010859290831),(1343,2150190453584585897409895756611588),(1344,139102315061396),(1345,136905372770487),(1346,2398346975800010866710),(1347,15385147562956551528489),(1348,3416373),(1349,122113314206249757130080309),(1351,2398292919408463626248),(1354,725163659088871452),(1355,15369576611),(1356,1153058410315161801),(1357,3383655),(1358,2941285),(1359,116010759012502),(1361,1441283829670617148),(1364,968358042658701342),(1366,85838345315539249942134796),(1369,1135037413527888044),(1370,170978420703292),(1371,1860016886029533206),(1372,1391642524783001622),(1374,3121509),(1375,1391681012522254396),(1376,37783433282875301464145940),(1377,1711436584387518493),(1379,16510541974),(1380,3121463),(1382,1396151622304153638),(1383,292766964819312678),(1384,563000535318773820),(1385,1337602078234935316),(1387,51177428023221085793878941840464576518),(1388,84121766518805),(1390,3800421132487614603289),(1393,309521886043794948979329105940),(1396,684582881716527128),(1398,175926222913567),(1399,3449161),(1400,10201341976),(1402,1396163717401862163),(1405,131951932645510),(1408,4612235510914415722556),(1411,11990861078954968186946),(1414,175926222970928),(1416,1396151622304178214),(1418,208915598639164),(1419,75264524470949538398732445),(1420,8855464076159572877366),(1423,2398355985748044693524),(1426,262472607989702051718334824452),(1427,4612235516959917588540),(1428,4612235516959917514800),(1430,4612194981814492127285),(1431,139103053660188),(1434,968374535937269895),(1439,15033172055),(1440,3547445),(1441,932334193576419462),(1442,4501501006573151379494),(1444,31133566376633007601950745),(1445,4612140932571649646633),(1446,4169459609949858037808),(1450,13134545706772720951337),(1453,9187509969790390550692),(1457,136905372795105),(1458,93695551328666361425813529),(1459,2287643984011888607240),(1461,16644751457),(1463,1657386792661942317),(1464,2398355985746165399560),(1465,2398346971949840908308),(1466,11437274089914821238809),(1469,30528070408622419048865812),(1470,11437445226701668032534),(1472,14093623317),(1473,100059920719926),(1474,8412152194057900466201),(1476,1044961022799282309),(1479,2398346971949840908296),(1480,1261048030589820950),(1481,563000535318757431),(1485,15790975927630359339028),(1486,89464237222577360865640473),(1488,14020088513050473963580),(1489,13577312605488510771273),(1490,11437274089915827929119),(1492,14020088513050473570349),(1494,7084252354570109820981),(1495,869299743725289634),(1497,2398355982998929981462),(1498,4612194980714175078429),(1501,1661854653530554376),(1502,14430011540),(1503,1441220604597764125),(1504,1724939137335214118),(1505,279807395833728110513388732462),(1506,114859316620751259287593005),(1507,2398324448454548594696),(1508,163279154610184),(1509,26296534923593984560586777),(1510,10920801280799883444249),(1511,136904298913985),(1512,13209309965288424874031),(1517,1121531563320606945),(1520,12886466733),(1523,135254628819142),(1524,14906410421716555046953),(1525,135254360244374),(1526,1117010919182229636),(1529,136904298733751),(1530,136905708314825),(1531,864738961506115607),(1532,1860091657854001255),(1533,1612349146650796070),(1534,136904768757953),(1535,74356280534697629862477956),(1536,1715933584797696041),(1538,279808000370424893023302664236),(1541,15033876534),(1542,4612194981816907989030),(1544,136343133036567),(1545,20771479608898944531284343423091736617),(1547,4612194981816908087334),(1548,37783433282871452972195881),(1550,125908846616709),(1555,85837127677307997915422740),(1557,1153054010859184288),(1558,1819512527936544812),(1559,136903627391069),(1561,4501514517372033490982),(1563,14429773959),(1564,87971199107205),(1565,115458989695109),(1566,135800424702085),(1570,13422485576),(1572,37783101313559910500605981),(1573,1153060608667295932),(1574,9076843046387410083975),(1578,8560320698771720708229),(1583,1612356293946564646),(1584,77378373619193386508279909),(1586,15034138720),(1589,13208364209365737611302),(1590,105565935607982),(1591,1135012671898640540),(1594,1612349146651205670),(1599,1657386792527913008),(1600,1153045213558087825),(1602,9482639885309171630216),(1604,1387141674538803220),(1606,108202661339699891323461673),(1608,734167012603887640),(1609,75264487676493297808121881),(1611,1335320),(1612,10939998260),(1613,139103322128532),(1614,8892371100950639263949),(1616,210015110414398),(1617,936859236566106183),(1618,9297978754048064987190),(1619,9298194926832661831741),(1620,9298059818841827450941),(1622,136905372475575),(1623,140754200363223),(1624,140754200363191),(1625,16712007895),(1626,136905372737737),(1627,10201260056),(1628,138555176222816),(1629,869298093987987519),(1630,13208377720165559099433),(1631,123314603042287727034376258),(1632,77380587570808036982833302),(1633,1261030437598470149),(1634,4058747622507218919465),(1635,10920981420936351916049),(1636,1441214007528095785),(1640,1396149973036507155),(1641,136905372770529),(1642,105557411749943),(1646,13208332681418425950249),(1648,16643514423),(1649,139102315454665),(1651,2031713),(1652,3991987215781190081523141789265487285484634156),(1653,1612350795918647366),(1655,279807698139019523464284676127),(1657,1657454962584436816),(1660,13134644792563942072388),(1661,1603420021110743107),(1663,1711436585461653564),(1664,208915598762076),(1665,487302628465916385529830490323858858819628),(1667,1711436585461653596),(1669,210014908588079),(1672,136905372737751),(1673,16510541847),(1674,3948067158065498464297),(1675,4501514517372033490985),(1676,8265109703064537825376),(1678,255046176679795867854066466838),(1681,114859759342613973703311405),(1682,12101424440460527869977),(1683,14020088513049668231213),(1684,175930249584699),(1685,136354543149262),(1686,108312969494662),(1689,1333088032240345093),(1691,10920927381589449711621),(1695,1771072098453726330888),(1696,14429634631),(1699,14429528199),(1700,7748321630426986422324),(1702,2271899778577775274351287710793772),(1703,14905446628855839596585),(1704,16912449632),(1705,28137028767244182305335835814818226033820845678612),(1706,2398355979150169522184),(1707,15089733919010300411908),(1708,968389382095954055),(1709,549499632041295927),(1712,1153060607593316540),(1713,12101519016052702519301),(1714,31133566403654604560826376),(1716,89464311009554755215458329),(1720,16912449633),(1721,1026936177184374916),(1723,139103053660256),(1724,1896029188494884872),(1725,14905446628856040898589),(1726,196264503443464),(1729,9076766473645920026770),(1731,139104932995287),(1733,2941239),(1734,1616826354777866278),(1735,1824016129711505474),(1736,1783483733065171010),(1737,138551351337012),(1740,136905372655809),(1742,59152937974807478921969944492704645156),(1743,37782916652445147639242774),(1745,2064508),(1746,4612235513111626752041),(1747,127008023060630),(1751,10469777436),(1753,12214607926),(1754,31132238211059700178690070),(1755,16510542022),(1757,31132238211059700178690056),(1758,16107044961),(1759,4169428086949677555753),(1761,118210789040263),(1762,118210990366855),(1763,1040449722295435396),(1764,1261037035473543173),(1765,139104932995241),(1767,139104933036225),(1769,136343804436535),(1770,13134644785966536564809),(1771,1067478469435760772),(1774,3456759802610970293228846808983953707041439748),(1775,900782054793936963),(1777,1013416029299310728),(1780,15385147558008749203492),(1781,1026935627428962436),(1782,136905372795073),(1783,136905372541121),(1784,4501501006575768625199),(1787,4612194984565821636688),(1789,139104933036257),(1791,125909182554260),(1792,139104932864183),(1794,9445872513900143747292),(1797,968374535937269908),(1798,9076622340863711936647),(1801,139104933036273),(1805,136903627292819),(1808,87971199090823),(1809,1753185),(1813,12214526006),(1814,1153058410315260133),(1824,139104932782273),(1825,14647043593583743614985),(1826,14765711556),(1827,32039744295566358048260140),(1828,11275083816),(1829,125908847050953),(1830,34155954825249611298553864),(1831,1139547611097391273),(1832,37783101282017120587538480),(1833,1603340847884836900),(1836,1139547611097530583),(1838,14765670533),(1840,1261037034668236822),(1841,1153054010859290825),(1842,120959769223301),(1843,118209782268051),(1844,1603336997177827369),(1846,8560302670631463428232),(1848,262470492037476332793527459884),(1856,36875853429412795251048468),(1858,139102650605716),(1860,14094540948),(1864,120960708747417),(1865,2398355985748178911254),(1866,1441187619047546897),(1868,135254628819079),(1869,136905708413153),(1870,136904567087273),(1872,1396146124611641369),(1873,37783101291024319842279472),(1874,135254360342663),(1875,16711868551),(1877,136903627686038),(1878,9335137996365948010660),(1879,9335088447419096809500),(1881,1139547610292166804),(1886,1387141674270367764),(1888,139102650998985),(1889,139102315061401),(1892,16846086279),(1893,1153045214430503065),(1895,123709152272532),(1899,13208332681418627137543),(1900,7896107245602079424593),(1904,140754468610253),(1905,1396151622304153622),(1907,11437373174605322559513),(1909,1135039063399170237),(1910,1121528813736173783),(1911,139103322169540),(1912,13577312605486631624745),(1916,16711868614),(1919,139104932995273),(1921,127556302217379),(1927,125908847091913),(1928,14429905049),(1933,1013416029299212421),(1936,76473413523137769741950997),(1937,139103322128580),(1941,135802840621203),(1944,869283249305419806),(1945,125908511432852),(1949,1585335794821341257),(1954,2941237),(1955,175926223011871),(1957,549495783079452719),(1958,14429905043),(1959,11363649242107862130708),(1960,139104932602039),(1962,2398346975799809400854),(1965,11437373172956055117849),(1966,37781330178397317089099784),(1967,10920927384338698674184),(1968,9076870068535266394247),(1969,12885614656),(1971,11437445230550093045801),(1973,6088105614258915713032),(1974,1720443784716410942),(1976,4612194981816908103728),(1978,1121531563320582337),(1979,31133566403653505653219348),(1981,1121528813735911607),(1983,11363487112520941248532),(1985,1612398075589746789),(1988,13208364209364596613161),(1989,32038858784290777862602780),(1991,12101528030949210136644),(1992,139103322169477),(1993,118209782268054),(1994,118211527434390),(1995,15089914069593136472110),(1996,250083535267882063511752671273),(1997,2535563670948496279326200072478766),(1998,2150190453584401461496005454520324),(1999,869283249036984348),(2001,1720442135247331383),(2003,14905446628856175190060),(2004,80273342496855),(2005,1035947774888738918),(2006,869283245211238428),(2009,136905372475561),(2012,725163654659670032),(2014,13134644792563807584292),(2016,1013398437112578076),(2021,14430011413),(2024,8892344059559316570269),(2027,89618586804285),(2030,76171514226791410088812745),(2031,262469585269279603482415185964),(2032,1117016417277452433),(2033,1261055728110739476),(2035,563000535318757407),(2037,123709152592029),(2039,14094969864054763257903),(2041,13208377720165357772847),(2043,32040113230447832709193772),(2045,1080925489058750487),(2047,70126184003803232857030790),(2048,13208377720165559361609),(2050,1112516666678870180),(2051,9335079445721226248392),(2054,136905708314793),(2055,1585329197751697425),(2057,1153054010859167904),(2058,1153058409173934249),(2061,13577312605487772336145),(2062,18135842865286575351300104),(2063,1139547060267884750),(2064,9335174024054931456054),(2066,11363649245956488470569),(2067,3984960646211910934569),(2069,9187527987482803634230),(2071,37783101291044111051563044),(2076,2213847999418284015624),(2078,16980336836),(2083,139104932864215),(2084,1139547611433148617),(2085,125359358771287),(2088,4612077861835095908377),(2090,108203030283588564769234985),(2091,115465624150921100168511526),(2092,1396198901975277621),(2093,1139547611433074913),(2094,1117002668414541833),(2095,123709018054801),(2096,1013430875927584913),(2098,83568722632727),(2099,77380587629361430081011912),(2102,1153058410315260105),(2103,2398315440155648008200),(2106,15435874401),(2107,14429757573),(2109,139103321989273),(2110,15435874391),(2112,30527775260712291088408584),(2113,9335183030162929844424),(2114,9445872504553489572028),(2115,12618036865012607639574),(2116,1585320400316342301),(2117,175926222905385),(2119,15089733919008555704326),(2122,13134568224772870938629),(2124,99135717629532080812924953),(2127,15301640279),(2128,118210654445701),(2131,122406174444903459155230726),(2132,15237506057473787895815),(2133,123151745278007),(2134,2398355981899552555037),(2135,123158724796488),(2136,1835095),(2137,13422567496),(2138,139103321653272),(2139,2150158270771006118245676999884844),(2141,16980385879),(2142,2072663),(2147,4612167959117216260137),(2148,74356059173768746019111074),(2150,118210252169369),(2151,563000535318519837),(2153,139103322161238),(2156,1139547060267835575),(2157,16980385975),(2158,77380144848943670346965168),(2159,7932987261437885997188),(2163,8449622215535994978509),(2165,9076766447255224893572),(2166,210014103363639),(2171,37783101291024319976538153),(2172,963853893275656326),(2173,135254360342551),(2174,34154552665510234036535304),(2175,9187523464094249156694),(2177,1121520015763841193),(2181,127008023134415),(2182,11363757328497979400217),(2186,1139547611097391305),(2188,123705931047065),(2189,4612194981816908169281),(2190,2398355985748178935828),(2191,292766964819337236),(2192,623990695655919133978085867574),(2196,1441214007528054801),(2198,13577366650331427348521),(2203,16711868439),(2204,14429618245),(2207,1035927981531652233),(2208,9298280541413258748096),(2210,1121531555467755584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c03089211735 0x135c284806310f2 0x131c79189eb0666 0xbc2da8035113a) (w 0xbe05989c1078e 0xfa01ac92507e9 0x1dcc1a184cb21b6 0xf1c0b385431382)) (q (w 0xafc2ff80351366 0x2a5c01c802f0b82 0x436c40b803e80f3 0xe41e387730686) (w 0x15144e040b3805e 0x26cc03c88c10166 0xafc2e085ff006a 0x2c9201aca970072))) (q (q (w 0x3f8c6618511019e 0x146203cc71b0f96 0xe4799847d01d2 0x34ac1f4803e8167) (w 0x1dcc1a184210a56 0xfe01783c70072 0x26342b381890915 0x392c33d844b0076)) (q (w 0x10841f783d5007e 0x339c4e087730686 0x2a5c275891d006a 0xbc01c89e7078e) (w 0x2fe6e98bb2806b 0xa2c4a9811103a2 0x19d4341891d17fe 0x392c2f285d513ae)))) (q (q (q (w 0x26cc266842107de 0xec1a1803f0b6a 0x279c1e38a970ee6 0xbc03188790072) (w 0x254a01fc03512d6 0x33425c8a9f1406 0x17402f84df09ae 0x21e478789b3078e)) (q (w 0x137a02ec3d500c6 0xf1c54b805d0982 0xcd4300848480bb 0x144c1968c49146a) (w 0x43f4378806913d6 0x277c4c6819f0b16 0x279c4b5828b1382 0x74455b807880bf))) (q (q (w 0xb744a982b30222 0x277c4c6805f06de 0x254a02fc9e71382 0xd0407f81110742) (w 0x28d418b89eb16e6 0x275c48e828b00be 0x175423f8041113a 0x3340f886750b7a)) (q (w 0x17942128421131e 0x1742da84df09ae 0xf1c54b8f0f1366 0x2704017806310f2) (w 0x25ac01c89e7007e 0x130c5b5405d806a 0xa8202fc03f1382 0x3fc05f403f807e))))) (q (q (q (q (w 0x275c4a981d109de 0x2cc1f683851ab2 0xf1c145803f1366 0x25ac01c89e7005e) (w 0xd4a01ac05f006a 0x17541e0826908ba 0xf1c02e8035123a 0xcba017c02f0072)) (q (w 0x16945a081d3039a 0x1c1c35e87e91052 0xd619986230d42 0x222c847403f81ae) (w 0x15f4277405d93a6 0x15342a9871080bf 0x1ea42be8e1a80f3 0x3e4414b840f130e))) (q (q (w 0x96448e84c31936 0x130c48e86891d4a 0x24247f388a4817f 0x14b421f8509123e) (w 0x392448988c7120a 0x2fe05f891d0456 0x2d0449c88291751 0x154448841678d42)) (q (w 0x110205fc8a5017e 0x76211ec363022e 0x11bc4d7404d809a 0x317a12acd4d0fe6) (w 0x33a212ccd0b04ba 0x188c334425b84ce 0x188c2e3835a84cf 0x8ac025853d10e2)))) (q (q (q (w 0x41ec43c8005003a 0xe7200ec3ff0dc2 0xec2644225844a 0x1b8421a86710d32) (w 0x1b8431b422b8a56 0x1dcc29c42698a56 0x7741a1856484fb 0x9f4731852b0dc2)) (q (w 0x7409986e104d2 0x6ba00ec22b0a56 0x776173816b062e 0x9e414a807d017d) (w 0xd644fa82f10392 0x8cc09d89f90e36 0x421430b86190d5e 0xad43708c4b0d9a))) (q (q (w 0x9e203ec19b0a56 0xe2c1c9833d011a 0xad4173816b00fa 0x3e4402f407d8336) (w 0x11d4239847100fa 0x60476585650936 0x334370852b0ad2 0x130c0ee86cc80bf)) (q (w 0x33402f90070cf6 0x1b84295842f003a 0x186c1d681ae80bf 0x130c366816b062e) (w 0x60402f84d90cf6 0x1b8429582e70ad2 0x1b842958ecb216a 0x24340028faa80bf)))))) (q (q (q (q (q (w 0x24382886a80fb 0x3302004d0bb1366 0x184c0ca865d0b52 0x24342fe857d1dc2) (w 0x54c64d834f0536 0x3e4426182190b06 0x7437088ff203e 0x411c004907b00be)) (q (w 0x217c86940098012 0x42435f408d8c36 0x334460887920ba 0x14e40b689790c36) (w 0x74370808d02a6 0x41ec004c00900be 0x184c530900680bf 0x19ec2978c4b003a))) (q (q (w 0x1b8402f852b086a 0x16bc75283b0803b 0x66c0468eef1f22 0x10d4338867b003a) (w 0x7602f86e10a56 0x10bc01680a90465 0x24fc0df8752805b 0x11b4841405f85ce)) (q (w 0x2a62958d610d9a 0x5b66e4870117d1 0x188c54d8a0920ad 0x6be5c086bc832b) (w 0x167c2ce82810099 0x15ac53f8ed6837f 0x19ac15b82b9034a 0x1bd20eec2d505b6)))) (q (q (q (w 0x2c32081c103021a 0x26c414581950ef6 0x4361b280051356 0x8ae06c80692071) (w 0x1c943a4840302d9 0x2f246b442698f0a 0xa8c6c8427980ea 0x50409d908900d6)) (q (w 0x23f213ec7230fa6 0x295c36a428da1a6 0x104487c8320852b 0xa862e98592852f) (w 0xec468c83ed17d5 0x1504202840d0076 0xe6c64c84cf00c6 0x1a644e042a38986))) (q (q (w 0xf42038de307e6 0x130c2bf8d731876 0xf601082a30736 0x7b419c815708d1) (w 0x120c64c84330762 0x5220abc57f0736 0xa8e2bf81231a8e 0xa8c0ab83d10079)) (q (w 0x2fa01ec0210736 0x6e405f421b8436 0x1ba414d83a48373 0x38416182e08537) (w 0xbf6344900c856f 0x55a17fcd8b19b9 0x4941d041578546 0xf6673803c8547))))) (q (q (q (q (w 0xcbe08f8123131d 0x55c53484070735 0x13ca01ec021007a 0x48c0a480550e72) (w 0xcd62a1803c82af 0x2cfa19ed00d017d 0xa9219ac03d066a 0x1384710814707be)) (q (w 0xcd619a8187007a 0x38840a680310a31 0xd4e59f803c8063 0xf427084050261) (w 0x61c3e38e21028e 0x1b1424e80b0870b 0x11e40e184db1d12 0xeec13a83070c62))) (q (q (w 0x5406483a30532 0xf4270813107be 0xcd419c834503da 0x2c60c381471c42) (w 0x378c3328e21012d 0xe140588097830e 0x25e1c280968163 0x37fc2ae802d00dd)) (q (w 0x20403b867d07b6 0x66c04b8de30c62 0x7b405883950dd2 0x61c19a8339068a) (w 0x12f4098402d870a 0x38840a3803d09c2 0xb61c2802d030e 0xd4a037c1550cdd)))) (q (q (q (w 0xf42708e23005a 0xf61c8868e805b 0xf41cb811d0061 0x2ebc2f9806f0642) (w 0xb419a83451932 0xf44e08ce7007b 0x14640a28de2807b 0x3264290811d0242)) (q (w 0x51c01e802d030e 0x2fa016c03d030e 0x15fc016403d80f6 0x1be08f8e1a805b) (w 0x22e445a812f117d 0xbf445b4077800a 0x2065e7894680f7 0x25e7208d711971))) (q (q (w 0x82058ccb908aa 0x25e04b80b1217a 0x1d240fd829300bd 0x4540368073063e) (w 0x34743f382070fe2 0x74415a83d9191a 0x17e8138607034e 0x3db418b8a231975)) (q (w 0x305c10185430aa2 0x25c09980f30136 0x72465980210c46 0x29dc33a84b1038e) (w 0xb403180910bba 0x8488180632096 0x412a036c5dd1966 0x32cc010806d0bf6))))))) (q (q (q (q (q (q (w 0x25c03185dd2206 0x842a4807a80db 0x1ce04b85fb0a86 0x26e17e8bcf136d) (w 0x17ec04d909f0041 0x153c73840b1812e 0x3265048f6d0a96 0x3ce35e8b8105b1)) (q (w 0xc40a6809f0189 0x3e7c448889901da 0x1d6c07983170666 0x67c0da80c9103a) (w 0x251c1508591056a 0x174c37386730cea 0x2c474e88f3201a 0x180c039809b0042))) (q (q (w 0x17a42fc85fb0c02 0x1a8401681330196 0x26da018c0970c7a 0x1b9c4cc8645091a) (w 0x19d467c8699201a 0x25c26f84d90772 0x224437383a480e7 0x191c246827b1f3e)) (q (w 0x1cc076888d0c8a 0x1ae418b83330a12 0x20743ed88010d76 0x22da039c02d012e) (w 0x22d403b8bfd0ba6 0x3c446580210a86 0x1de04b8133192e 0x131c45a80371ae5)))) (q (q (q (w 0x288c0c78e210a32 0x3e0c27640378266 0x84344807b0986 0x18f403b80370a86) (w 0x1b401880731536 0xde04b86a10c46 0x845e78f11128d 0xdc2a4855106e2)) (q (w 0xc40398a091eda 0x188c04b86a100da 0x2f3c17689468063 0x2fcc4544037800a) (w 0xdc0108551116a 0x2f3c45a40378062 0x27ec400844680db 0x2a6c14288f714ce))) (q (q (w 0x304c2a7854b0fd2 0x18c4cb83d90b4a 0x4cc06589bb136e 0x1ce0e886230d42) (w 0x2a244fd81af1d79 0xbc42738f8880ef 0x74431187690fd2 0x1ec33a807680f7)) (q (w 0x1b9c34c839f062e 0x288c036802100e6 0xd6c1ac837106da 0xdc15a8a711e96) (w 0x25c350802d0266 0xde01880bf0c46 0x2aa4036c3d11779 0x22dc43e889901da))))) (q (q (q (q (w 0x2b0c53885430042 0xc405f854913f6 0x1ce0168037012e 0x8407f83d51d55) (w 0x1fa403d82f11f12 0xad40e880730ed2 0xc405f8623005a 0x152417688a880e7)) (q (w 0x1cc01b8031000a 0x22e2018c03708aa 0x256405f4037800a 0x1483a4073829e) (w 0x1f204dc03100f7 0x41f4010409fa1ce 0x26c4dc8bcf0163 0x2c2018c0050062))) (q (q (w 0x144ea86e514d2 0x30f46b9409b8062 0x1a6433a817901da 0x2c6372869d0b96) (w 0x36f43728a691c45 0x81c3d540c58062 0x81c4db40c98fb2 0x2b4c7af4115928e)) (q (w 0x126c1a6411f834e 0x5d479580c90026 0x61c8098c3d07a6 0x32b4062802d022a) (w 0x1a647d980bf07fe 0x841ec869d0b96 0x15ec04d86e514d2 0x225c02f40c98062)))) (q (q (q (w 0x32419985551126 0x1a7405f80210b96 0x32b47d980b114d2 0x1ad4016837d0dca) (w 0xc42bd83ff012e 0x294c010405f8136 0x17c06289bf179e 0x61c25d80318062)) (q (w 0x1da202fc1230296 0x72c397409780ee 0x26e1f684c31d82 0xe241af82830ea9) (w 0x2c68458f970706 0x27945d4825b1ed9 0x20044fd8a9b1412 0x1914287850b1006))) (q (q (w 0x1a842fd85711bee 0x26aa062c623091a 0x3e444cb40c9800a 0x3a9427690eb0136) (w 0x44544c7409b8986 0x3ddc09a8d64822b 0x2e140d382b50b72 0x14117412f8f56)) (q (w 0x23bc002898e8263 0xec405f87ad15ba 0x197c13d819c828b 0x1dec41a86d50c42) (w 0xd9417989f50ee2 0x1fec46981d10d42 0x14371804b0bae 0x5141ff84ab11fe)))))) (q (q (q (q (q (w 0x139428c87d50222 0x1f620a2c3b1017e 0x263a0a7d0db003a 0xec1d886b50262) (w 0x240c6c3898e8263 0x4c61d885190262 0x18ec0a285d90cb1 0x146400286e3192e)) (q (w 0x263c09883b10452 0x1164228842f0fb2 0x4c43ea90bd0f86 0x4c430488fe8263) (w 0x263a098c5190762 0x23fa0a2c5190b96 0x4c428c83d3196a 0x334c28c41318762))) (q (q (w 0x4c61d888ff0262 0x353a0aac8cd0a31 0x20ec16d82b9214e 0x100c4a78fd701e6) (w 0x1d245a0882511a6 0x233c3f287e1195a 0x2e140978b55034e 0x1e8c28c8155017e)) (q (w 0x4c440783b9074e 0x1a7c00287fb0f56 0x23fc34484c3061a 0x240a079c3b10faa) (w 0x23fc28c80f31b0e 0x263a079c7d50762 0x3cc648412f8062 0x150c40740f38762)))) (q (q (q (w 0x3ce079813102eb 0x233c80a865316b5 0x234c16588a282f3 0xec40aa87d51e06) (w 0x3cc2e58ead0f86 0x5e428c83b71a5a 0x172c2c983b10332 0x34b41db851901e6)) (q (w 0x3dec04e88d282ab 0x203c1d387a309ca 0x1fec64b85790262 0x172c75687c3000a) (w 0x1eb469683b70a32 0x2fc07983b1152e 0x2b7487f409d82aa 0x55405f809d0fb2))) (q (q (w 0x325c3fd85190b96 0xec454b87ad000a 0x37b46c9409d81e6 0x172c1db8d2d1d5a) (w 0x27407983b10a32 0x242c722409d931e 0x203c5c280752102 0x3ac27088d31dde)) (q (w 0x3ae04e8a370f56 0x1464075811511bd 0x42f43ea40eb817e 0x3ae3e180eb01e7) (w 0x1f0c28c8e4f11fd 0x3ae3e180f301d6 0x14644c785d91e05 0x3f45de411581d6))))) (q (q (q (q (w 0x2e14099815b013a 0x27451b90bd0faa 0x4c60a7880f017e 0x4be098812f10b5) (w 0x64485834f1ac1 0x146436f809d025e 0x3ae07587c3022a 0x1f5208acb85017d)) (q (w 0x3904079412f8a86 0x10c421e8437121a 0x2c42079c7c301d6 0x1eac59781d101b6) (w 0x2fc2b984d70fb2 0x1f436b8dcb14de 0x2741db8519121a 0x10c421e8437076a))) (q (q (w 0x3cc3d887c301d6 0x3ac1da809d071a 0x135c2a18d7680fb 0x10dc3e183b5013a) (w 0x14dc07e40f381d6 0x176408a84db09ae 0x263c36b8caf0b96 0x3ac1da807d1012)) (q (w 0x274777880f0a32 0x1f607987d50f86 0xb22075c4ab0685 0x1481040f3800a) (w 0x4c62f785c8822b 0x32720a7c1810c65 0x14b48304155885e 0x63e01c8fdc82f3)))) (q (q (q (w 0x85a0ccc2bf2191 0x66c169419d8076 0x6be3458e0c8337 0x9620dac62f1be1) (w 0x18ac12b41c784c2 0x7ee19387748397 0xf92101c6a10b55 0x188c67742078476)) (q (w 0x8a61538868842f 0x2fa117c6ab150d 0xa7c05f42578bb2 0x6ce0d980be84b3) (w 0x2fa12dc2a9017d 0x177405f42758ba6 0xa662e780be8527 0x2fa14fc5bf017d))) (q (q (w 0x171405f42a18baa 0xaa615580be854f 0x2fa106c20d017d 0x23c05f408b8116) (w 0x24604880be811f 0x2fa042c085017d 0x6dc05f407f80fe 0x77e0ef80be836f)) (q (w 0x2fa0f0c1e1017d 0x79c05f41e383c6 0x6ee0dd80be83cf 0x2fa044c089017d) (w 0x79405f420f841e 0x84e10980be83cb 0x2fa108c211017d 0x7dc0f940bf842a)))))))) (q (q (q (q (q (q (q (w 0x70e0fb81c283e7 0x177a0e0c1f70381 0x6e42ca41f783ee 0x2a64328841e842b) (w 0x94c0e042ab8d12 0x3ca0e0c5910b2a 0xedc2c882ab086e 0x14641d98145131e)) (q (w 0x18c4ad4145813a 0x2d8c51d425392c2 0xb2612b869c8557 0x5d2169c98f0a32) (w 0x32cc3ea82d30dc6 0x5d628c898f04ae 0x2d8a169c2990429 0x146451d82db84ae))) (q (q (w 0xed403e86b5013a 0x263c64b843d0862 0xaac28c42ed8266 0xed403e86b5013a) (w 0x263c64b843d0862 0x2741c642ab8266 0xbc60998c97076a 0x1f643458e9b1475)) (q (w 0x1fec35a809d003e 0x325c21e8431076a 0x172c3d58133000a 0x1f419385190556) (w 0xc43d882ed05e2 0x172c0e042ab931e 0x1f47f388ae85db 0xbf61938b9285e3)))) (q (q (q (w 0x1464183c2571965 0x1ec419382f0861b 0x142403e8caf0dca 0xbc628c809d1c8a) (w 0x1ec465682790fb1 0x175c3d680751eba 0xbb43d581a705e2 0x2ef43fd80cd061a)) (q (w 0x27428c807d000a 0x9e61558809076e 0x2b7412b42ed931e 0x1fec33a87d90d2a) (w 0x1426d804b17e6 0xaac404809d09ca 0x3f44c785190dd2 0xaac28c86e90326))) (q (q (w 0x41ba178c2ed0faa 0x1eb43d581a700ea 0x1a5483685cb04ae 0x263c26d86e30cea) (w 0x27428c80fd0032 0xbc43d882ab1012 0x29fc3528e808033 0x1ed43cf8d631f3a)) (q (w 0xf643f385710f32 0x1d418d811f0506 0x172c12b87ad0f56 0x19d425c869520da) (w 0x143718feb0ff6 0x1f5428c87a3074e 0x1ec403e832705da 0x334155880905e2))))) (q (q (q (q (w 0x27400c852d09be 0xbb40974019931e 0x1b9412b869680fb 0x6403e880e81fb) (w 0x172c0cb85948033 0xedc04e8519028a 0x1f67d487d5131e 0x14646888b85101d)) (q (w 0x644c782ab1012 0x1f40ba8fa90faa 0x277c00289d080fb 0x47e3168a1c813b) (w 0x14438803112c5 0x4c006807c825f 0xa43c4400d802e 0x1fbc5e6820103a6))) (q (q (w 0x1d41ec87b70e86 0x21d2009caef2132 0x1d5c28b82910c02 0x5e3aa86ff0f8a) (w 0x3c6a0a2c50d11ed 0x37c03e4175810a 0x37e7058c39166a 0x17a0cbc5fb045d)) (q (w 0x22c0a5405f807a 0x52e071807c8117 0x572100c25112c5 0xd945a4417382e6) (w 0xae416b422f8606 0x437c278425181a2 0x130c34888e70792 0x48408e807c85af)))) (q (q (q (w 0x4861b1911c823b 0xd8c5d28a4507d5 0xbc613a8cb285db 0x1f2181cdc503e5) (w 0x232a044c08900fe 0xa2c6dd430d81ee 0xa4c34d432180ea 0x131c0d7807c866b)) (q (w 0x6ec5c441af8d06 0x15f21a1c29f0aea 0x19cc3dc434d9cba 0xf1c2e88bf5099a) (w 0xd4e1ea8034869f 0x99e54d82671019 0xe164dc82371169 0x7242f1438b800a))) (q (q (w 0xe463118a9b1f26 0xe5e1b58e951095 0xe6a1cfcd4113c1 0x1fd44e143a187a2) (w 0xe9e13a8a5c874b 0xeb607781b705c9 0x15fc2f981af0b19 0x1f21d8c4d114ba)) (q (w 0xde21d9cbff1b86 0x36d21dac0fb20ee 0xe7c3bd43b78516 0x70633f81c08777) (w 0x428202ac05517d5 0x14402a40338066 0xb0c0dc82e080a3 0x9c40f9405587f6)))))) (q (q (q (q (q (w 0xb1c0938e6705f2 0xb0e345833484e3 0xbe67b686231781 0xde20b3c62302cd) (w 0xc7c64443798372 0x253c49d842c8783 0x1f21e2c8f70c02 0xf4042820f056e)) (q (w 0x353c7d38966841f 0x3a403e43cb8506 0xda43178ca087a7 0xc068886687b7) (w 0x1a40d2901c8007 0xf7e3be816c80d3 0x135a1f2c1d109e9 0x7062e883c70382))) (q (q (w 0x6621f3c47121b9 0x6661a283a303be 0x14c11981b30435 0x78c31a405383c2) (w 0xf9c27641df854e 0x2560f0809483c7 0x32029c0530425 0x78661582232026)) (q (w 0x6601e80850031 0xa9e0f281290c71 0x31aa0bfc17f1071 0xa3c80d43e78392) (w 0xdde0bd837687df 0x1ac21fac2c105b9 0x1ccc0d843fd8582 0x40e6998103026a)))) (q (q (q (w 0x4d649e802d10c1 0x1c5a1a8c12506a1 0x55c0e74405864e 0x55e241857f0d8e) (w 0x2fa0e7c5230019 0x1f2203c1b90532 0x2e00a800b0022 0xaaa008c0f7125d)) (q (w 0x15fc744401581e2 0xc941d242ab8986 0xc9c5d643a5864e 0x121c058842c881b) (w 0x49442b40b18a7e 0x9861308312881f 0x339a189c00b1209 0x10560058509120a))) (q (q (w 0x9f6514827d0f05 0x1f220bd11f12a5 0x38e26180e30a3e 0x3d5220cc57d158d) (w 0x1086460841d8212 0x40658f81010eb9 0x164a211ce5d17d9 0x9d434b442f853e)) (q (w 0x107615a841c8863 0x55627f81551219 0x10ce44a80ed10e1 0x37a21ac5090625) (w 0x172c72c40df824a 0x29ec72e84188873 0x32ca20cc6890986 0x411c4db443d8b96))))) (q (q (q (q (w 0x27d482c839e887f 0x1dec1cb444786ca 0x37c1c88a9502ee 0x56c1f28947024a) (w 0x14007827082ef 0xdac87b400f8d12 0x2e0a138c87710ae 0xe5e14590f71d46)) (q (w 0x4332176c1d105d9 0x5940f0444b86b2 0x59627e82190dba 0x2304101844f00f1) (w 0x1f203cc98d13be 0x130c7c883c31d4a 0x1a3420a84351382 0xd943bd8a8a8787))) (q (q (w 0x275c86c8953088e 0xd744f387910786 0x56c4ef86b502ca 0xd7621a84151382) (w 0x27ac20a815b00f1 0x2fa03cc43506ba 0x1f40f581bb18aa 0xa7c2ba81ef04de)) (q (w 0x32820ddc1e70d22 0x29f400641eb9412 0x7be36e82df02a6 0x13c43bf80ff1af1) (w 0x254c46086911e8e 0x35c19289df0092 0x1e444e84c310f2 0x355c216426f886a)))) (q (q (q (w 0x23041b58553163e 0x268c137806b00ca 0x27ac28685150076 0xc944c689df03de) (w 0x1e444e887901ae 0x142421a84151382 0x254c7a6859a85bf 0xabe46082af06bb)) (q (w 0x21e21a6c34d09b1 0x270403c889d055e 0x390a157c435082a 0x268c3d38b1f0572) (w 0x62c256855306d6 0x9bc2b485651182 0x27ac375850d0a2a 0x26344ef837d055e))) (q (q (w 0x227443c80d7064a 0x142420a89c100f2 0x105a137c43505be 0x61404542afa1b2) (w 0x198419282ae8117 0x270403c8185913a 0x254a157c415086a 0x9bc4ef8f110092)) (q (w 0x1e444e82af13d6 0x1b941644079886a 0xabe2a488aa84df 0x77214ac6230529) (w 0x2a6216fca891536 0x31443743c38d12 0x105619886b2818b 0x105e5aa80751af9))))))) (q (q (q (q (q (q (w 0x12ea227c2930d39 0x1dc43ca4451886a 0x6ec0f38e6688a7 0x7486d89528377) (w 0x275c11b88c088bb 0x2fb46e3895308bf 0x21e42848e5d069a 0x25ac22e89eb0986)) (q (w 0x279c005845100f2 0x3a94346845e88c7 0x13645f68afb12a6 0x117e26189e70022) (w 0x27ec5e289e5043d 0x191440588031682 0x1c4428b86290f82 0x130c211421f8bf6))) (q (q (w 0x279405580168847 0x201c22184b5178a 0x87c8858a8913f6 0x13dc4eb87690eda) (w 0x254c0c182371d42 0x27342fd88c10846 0x14242b3847f08be 0x1a844c689df0aae)) (q (w 0x56c22e89eb13ce 0x130c03c896b0302 0x21e4231803b1346 0x445f6401788a2) (w 0x154c53340118986 0x21e4284845e8157 0x25ac231845d13d6 0x39a0c1c45100f2)))) (q (q (q (w 0x23043b480f71d42 0x1424261819709b2 0x25ac22e89eb13ce 0x11fc52a40e780f2) (w 0x60c07389cc832f 0x5c228887908c6 0xd342fe87bc802f 0x2c2618e5d09b2)) (q (w 0x1144374850914fa 0x39e00b807912d6 0x7820c1c00b1fa1 0x1ba4073821f8302) (w 0x5c03c896b08a2 0x32e200bc4510076 0x5a073c557208e 0x17c0a54017886a))) (q (q (w 0x17e26184d91cba 0x17a042c085065d 0x1e44b580170a12 0x279c0e58f8880bf) (w 0x1ba41ea836d0d76 0x20a42b484ef1ece 0x1d6c5a089f51536 0x3c444a986a11d7a)) (q (w 0x3c4071832f13ae 0x4cc0658509019a 0x1434199805f030e 0x25ac00b907b13d6) (w 0x78202fc4bb00f2 0x17c26c40798dd2 0x3a4202fc5090986 0x5c02f889d0a12))))) (q (q (q (q (w 0xaba00bc00b185e 0x33541ad405f8062 0x340a0a5c62301c7 0x2afc75e434d9fe6) (w 0x14d4292800c8887 0x118e17e89ea88a3 0xd241c190891fed 0x1c9454487830fae)) (q (w 0xd26192871d0e46 0x46c15c80bb0e59 0x4ec0a0804300d6 0x35c19285490692) (w 0x12043c280b08087 0x1a8458a8b011052 0x309c7b6406b864e 0x28240dd88c113ae))) (q (q (w 0x20a440e89530e62 0x5c35086bd0886 0xccc43c80d713ce 0x227425d845d13d6) (w 0x35c0b98e608163 0x1b0441487310e4a 0x3f842b640bb8666 0x62464082231a56)) (q (w 0x21e405d88c08237 0x11744f589e70bf6 0x2c44e680170976 0x9ac75e40b1913a) (w 0x20a205dc33301ae 0x117c4e68d0708a6 0x279c25d852d10f2 0x14b421141bb802e)))) (q (q (q (w 0x88c0dd89528447 0x2c425d845d13d6 0x5cc09b40b192d6 0x2e6c391870b1182) (w 0x6ee43c80170666 0x14b422f83671399 0x21e400b81bb113a 0x279c25d845d13d6)) (q (w 0x35c767889c8377 0x21e403a81bb019a 0x2c425d84c31346 0x2c11940b192d6) (w 0x88e00583a28377 0x10da119c00b0681 0x2c397426b8016 0xd260058dc68683))) (q (q (w 0x13021b3c00b0949 0x2c06043a38016 0x10de00585208183 0x31a229c00b21bd) (w 0x2c46540c78016 0x11b60058b4288bf 0x1932238c00b162d 0x2c11a44738016)) (q (w 0x11d60059118846b 0xc3204dc00b0135 0x2c1d9430d8016 0xd3e005834e8767) (w 0x662029c00b00a5 0x42405d400b8016 0x12ec01d80b08333 0x25ac22e81608163)))))) (q (q (q (q (q (w 0x22720b0c8790976 0x2c43748161043e 0x41720b0c4bb12d6 0x23040b981370236) (w 0x21e406b80b10dd2 0x1af441487310e4a 0x27ac19980170d42 0x227425d896b08ba)) (q (w 0x2c40b089530306 0x12ec01d84bb12d6 0xc9421088788163 0x58615a80b1113a) (w 0x2b020b9c4bb06ba 0x1d3c39a80230d42 0x2efc1c18281060a 0x1c2c3be815d02be))) (q (q (w 0x27ac5cd870714da 0x277c00b857902e6 0xc9443c80d713ce 0x13c2011c0b1113a) (w 0x12ec2618f910b76 0x57e0b089530d22 0x2b5c460806502e1 0x20a4140815d1682)) (q (w 0x2ca4391870b164e 0x17ec5cd86a1049a 0x8c4e6815f13d6 0x5c44e80d7064a) (w 0x21e4058898d13be 0x27ba011c9e71346 0x417c1c1847f19e6 0x1dec400912910a6)))) (q (q (q (w 0xd944eb8623088e 0x3a9476489530d1a 0x130c27e8afb0022 0x12ec29889e70162) (w 0x27ba0b0c02302bf 0x13f4066911f1d92 0x254a0b8c0b10976 0x2bec6eb817121b2)) (q (w 0x12ec27e8f911dde 0x5860b0802302e3 0x3344a986a10885 0xc9c00b84d90022) (w 0x12ec29684c30162 0x214c37580a68023 0x93441487850876 0x14b400889cd0bf6))) (q (q (w 0x8c0b089eb064e 0xdf425d801713ce 0x14ac0f740118162 0x29e00884bb0047) (w 0x58600b8fe71181 0x27ac058889d064a 0x12ea053c0a702e7 0xc9c0b0418382ca)) (q (w 0x60c10fc9eb0162 0x254a008c011014e 0x2fb44eb89e707ca 0x14ac2be834903de) (w 0x130c05884fd1f22 0x4600881730976 0x594008817102be 0xec10f80110976))))) (q (q (q (q (w 0x31c03e40118976 0x2c67888952814f 0x3d3a063c0f100d9 0x2002078ccbd1e8a) (w 0x1dec514415f8722 0xfba0b8c325088e 0x5ce31183911002 0xd648668ce112a5)) (q (w 0x1af440e8a091eda 0x27ac00b89d70d42 0x66a0c1c01120f6 0x279c0c1801102ea) (w 0x25ac83d89eb0666 0x31c0cd41758022 0x25640f7c9cd0022 0x27ac19981750306))) (q (q (w 0x444f3896b20f6 0x2cb40c289ea82eb 0x12ec0ba84bb13ce 0x19220c1c9d7113a) (w 0xa3c4eb862302be 0x22c429848f02ea 0x279c4d18011024a 0x227425d818312a6)) (q (w 0x147c27c846282bf 0x254c00880170986 0x30c108421f82ea 0x644be83f70292) (w 0x399c17a82fb11c2 0x87c09281e70116 0xdf4008815f0d1a 0x22e44e84bb02ea)))) (q (q (q (w 0x23041b18f9903dd 0xc944a982b50306 0x12ec0ba808b0516 0x42045c9e7113a) (w 0x12ec01d808b1e22 0x55406380a68117 0x1e2053c4c30a3e 0x444b584bb030e)) (q (w 0x12ec0c280798116 0x22c0b089ea8117 0x1e644e8079064a 0x1e425d852d1d21) (w 0x28841f540118022 0x1e6193836b162a 0x17dc13f81cd1775 0x7340e381fe8117))) (q (q (w 0x276405b89c48187 0x19e205bc00513aa 0x3ca0aac48d226e 0x58620c815f8836) (w 0xa420aac1551b79 0x1d645a68b6f038e 0x201c67d86f90c46 0x1c43ee8a9b1412)) (q (w 0x1f343e587d100ca 0x344246855b0f9e 0x33426d83b901b2 0x130c19e80b702aa) (w 0x36f41be86891b9e 0x21ea032c011002e 0x21cc4388877018a 0x373c19e80650196))))))))) (q (q (q (q (q (q (q (q (w 0x1960088689000a 0x1c6261830d1501 0x130c24690fb0cf1 0x2de0088689002e) (w 0x33406b8e851b5d 0x4205bc0b702ab 0x9f4021407180e2 0x1384038889b064a)) (q (w 0x10e4ed8989002e 0x10c0668f2114f5 0x450403280b712d2 0x10e03285570022) (w 0x5c4430840f09e1 0x1a24261807110aa 0x44002887710e2 0x10c03288630a92))) (q (q (w 0x21ec21880c480e3 0x21c443b80710dde 0x19402180cb10e6 0x155c0088689000a) (w 0x1966498af08087 0x249403680f702c1 0x194021407182c6 0x2662021d0b30022)) (q (w 0x300458a4065867a 0x102c67540b7864e 0x13b443283d501fe 0x31631184c30d12) (w 0x35c19282b30201 0x187c36188910d0a 0x29a445a801b1cba 0x251c43289250252)))) (q (q (q (w 0x257c3118119018a 0x26dc4bb89bb1372 0x141788577208e 0x26fc26186891b9e) (w 0x10c008904710da 0x3de11b88aa8037 0x37da080c2fd0402 0x188c2fd8d0711ea)) (q (w 0x5864dc89b70233 0x58e4b0811912c5 0x5860028bcf02c1 0x27142fd82031171) (w 0xf5488d88b682eb 0x5d40c1c1e91b6e 0xbc40b08163064e 0x58665c8689000a))) (q (q (w 0x2c5441487851545 0x25a40c2c32702eb 0x5844df8bcf030f 0x10c00880171972) (w 0x3e4032401b8036 0x411c5e789a512b6 0x266c4ce868909c2 0x6c4cb89a1000a)) (q (w 0x6e0218011002e 0x33406b8e851121 0x74487d871480cb 0x1a247a88947056a) (w 0x19400289b90986 0x3fc54788b481f3 0x3e44af828b10ca 0x3e4422f40f9937e))))) (q (q (q (q (w 0x3e626180f91936 0x251a0b0c38b137d 0x3e465c816100e2 0x2ec44a407180ea) (w 0x14278819301fe 0x4437384c30d12 0x3fc05d8fac82c3 0x2ee3738865033a)) (q (w 0x2ec0cc82371135 0x44189852d02c2 0x40417e89688177 0x2ee03a80170176) (w 0x2544443803f1295 0x1e445c403f927e 0x2d040ee410192c6 0x1fa441481a11282))) (q (q (w 0x1a8438386bd1582 0x25a20b0c40d0202 0x1b4066816102ea 0xfc5e78925081a) (w 0x14b41ea80bb0b42 0x1c418988651b6e 0x5c27080f91972 0x4400280430d12)) (q (w 0x43f201fc01b00ea 0x4644e18a1900ca 0x26e44df89b7034e 0x60a032c075000a) (w 0x61c0808163064e 0x19482d86e71972 0x5c01f81f70d2a 0x1400d80430d12)))) (q (q (q (w 0x2df4430403f8022 0x1b441489250ee2 0xd435080cd0d7a 0xf5442a8cb90666) (w 0x36dc296852b01fe 0x32c344831310ca 0x21c4436887710e6 0x46465c4065800a)) (q (w 0x21b4032886f208e 0x5c01f887110ee 0x44002801b0086 0x2694114819c807f) (w 0x2fcc3738943003a 0xc3c7a6809a80cb 0x250c458836b147e 0x1944ad83e50516))) (q (q (w 0x266c4d089970d12 0x6c021803f000a 0x314449401b8022 0x17c2a488a902e2) (w 0x3a4a01fc865024a 0xd941928b1f15b2 0x25444b4889b056a 0x3b0c03d8f11007e)) (q (w 0x1bc00c82f10986 0x4504008801b0062 0xfe008801b0062 0x26e478880c5128d) (w 0xbc44db89bf000a 0x6c01f803112be 0x11b40a6403f8022 0xc4c2b08ea701e6)))))) (q (q (q (q (q (w 0x1bc00c86890d32 0x6600d8011007e 0x13c201fd0b3132d 0x1102021c26b0246) (w 0x14761889521f6 0x1df2032c4c30d12 0xfac19386a100ee 0x141b2806513b2)) (q (w 0x36ca032c3e50986 0x19602f80651e22 0x1c61c8877b1991 0x22444a38325024a) (w 0x26e44af817707ca 0x196002803100ca 0x37a04dc0e312c5 0x1af4199840d1f82))) (q (q (w 0xe44187881d0d42 0x26c49e81251c02 0xc400289630c46 0x2ee080830e8137) (w 0x3160188005208e 0xc9c20288291629 0xf9406240df86ca 0x4400d80190136)) (q (w 0x45405d40c5802e 0x2ee2ab8031000a 0xc9c2f8844b1151 0xa2c823830f00f2) (w 0x3e61dd838681e7 0x26c06280f30175 0x4400d801900ca 0x37c1874065802e)))) (q (q (q (w 0x5c0188969208e 0x66008801b0032 0xc3a04dc3271fcd 0x644a88e01030a) (w 0x5c03289690d92 0x66008801b0062 0x207200dc6890669 0x1a842b88d0704ce)) (q (w 0x24fc023894880cb 0xd0477c40bb8b42 0x338c1e3903d018b 0x6c00c40f38986) (w 0x23c73641018022 0xad407888b6811f 0x55403d85d10a92 0x1a2434d83ff038a))) (q (q (w 0x27d46898b7c80f7 0x2bc403d8d7081e3 0x451408080190022 0x363a03dc0110d12) (w 0x340435c87530c02 0x30647a5881d06da 0x188c35080f106b6 0x41d4173893f056a)) (q (w 0xffc0e28689000a 0x40400c8011002e 0xec1c240f180f6 0x48e1ff81c5000a) (w 0x21c4538839910dd 0x1403d80f10246 0xffc0e281010022 0x44e47de407b8032))))) (q (q (q (q (w 0x208c57187df019a 0x27140d38d070bf6 0x3d444ec83990d42 0x3c600289631296) (w 0x187c20c85230189 0x7146718db31ab2 0x3be2062c4c307fe 0x3146b841238826)) (q (w 0x25ec01a8892818b 0x69c2fd8ae2806b 0x48c651803482ab 0x9e401982c50792) (w 0x1a240aa869b001e 0xd62618d590d42 0x2fac163842b0681 0x3a241e484530a32))) (q (q (w 0xd40668bbd14f6 0xe642bb80bb1ab2 0x13842d08689000a 0x130c1ff81c501e2) (w 0x2f3c4b140bb818a 0x251a062c0051372 0x28645378cb9208e 0xec4dc40f18176)) (q (w 0x8b44a44123800a 0x3f2a0aac3991632 0xe6401d803505ae 0x714091862302aa) (w 0x1a8427085a107fe 0x5c03d80bb01e2 0xd608080190022 0x201c5e1844d0b0d)))) (q (q (q (w 0x151c29f8f970fba 0x24ac7cc877d0f02 0x27141c381a706c2 0xad414583e513a2) (w 0x1ee1b282e7127e 0x21dc4ea8b491395 0x1ee1b2807b0177 0x27146fd8927061d)) (q (w 0x2ec00283e51372 0x141cc836500f6 0x3cc377407b8d12 0xdf42ab86891532) (w 0x230c30f887c8177 0x22dc0ac84c31ab2 0x152442b8549016e 0x36f403d8db30176))) (q (q (w 0x4400c8101002e 0xec377407b806a 0xdf43448a9901e6 0x25dc10b88b4816f) (w 0x1401d843f1372 0x40401a807b016e 0x22da05dc0110032 0x2ec65c892700f2)) (q (w 0x640808017016e 0xd601a807b0022 0xd403cc03b137d 0x1d9201ac07b0032) (w 0x1cc2fd82cf059a 0x4bc4b080651a0e 0x24f2032c689038a 0xc431187e301c6))))))) (q (q (q (q (q (q (w 0x4cc09783ff038a 0xffc0a581c480f7 0x2ee157895e816f 0x4bc05b893d1c02) (w 0x2de018801b0266 0x25b4032804712bd 0x138403d8961016e 0xffc0e2801b0196)) (q (w 0xc44b28133025e 0x64031803480cb 0xd948568eae80f7 0x249c4ec81a7056a) (w 0x144ea80650036 0x2dc83a8114816f 0x27544e2892713b2 0x2de00d8065000a))) (q (q (w 0x4942a481731f71 0x4940c88071064a 0x6c05b83e51b66 0xec4a340e380ca) (w 0x6c03280b707ca 0x6401a807b01c6 0x2242078c0170022 0xc9465c8dfb02ee)) (q (w 0x3c40928071064e 0x19400d868901c6 0x6401a807b016e 0x1e201ac0170022) (w 0x6600c80351b7a 0xd6109913f0435 0x19600c8d990021 0x1c847ce87451739)))) (q (q (q (w 0x5045bd83bd0472 0x69c20b90391a7e 0x194157407180ea 0x1e4688895e80f3) (w 0x19600c801100ca 0x1e64bf806b13b1 0xeac1d786d30695 0xc9c0358ad1162a)) (q (w 0x446c3801880d7 0x1e40358d7080f7 0x4400280171192 0x1d04201870080d7) (w 0x37a406c80d1185a 0xc9c3508ac115a2 0x26644d281a71696 0x1ac4b7899d1336))) (q (q (w 0xc1c21e800500f6 0x19400b80110032 0x594295841880d7 0x6a47348a7e80f3) (w 0x2e740d1894f04a2 0x22e445b81a70ae2 0x1d245a087df1e8e 0x20a441185a10f0a)) (q (w 0x32e41938b1501be 0x5c270807500f6 0x32e203dc011000a 0x265c45880790136) (w 0x64183843d00f6 0x1ac03280170022 0x44296831280d7 0x26e0358af080f7))))) (q (q (q (q (w 0x21ec4228fe710ad 0x26c436807900f6 0x4400c806500d6 0x175c6594017802e) (w 0x5e00b80110032 0x224a032c21d13b1 0xc6419287ed004e 0x3d9c567876d0646)) (q (w 0x36cc15a836503a2 0x396453785cb20ea 0x130c00286d71d86 0x1ae032894a804f) (w 0x1ac6d980b91ae1 0x18f400280271e22 0x13c2013c30700be 0x40944db80c71a32))) (q (q (w 0x251c7b387691512 0x257c788836b074a 0x130c68889b9116a 0xc1c0188689000a) (w 0x4400c8017004e 0xab200bc4c90023 0xf643118a9b07ce 0x27947f782428033)) (q (w 0x1f6c40088331742 0x13dc2a787ed103a 0x1a8480085710032 0x1d7c67f40278bf6) (w 0x22f202fc333142a 0x328203cd001153a 0x201203dcf5b0ed6 0x26e1458ef10026)))) (q (q (q (w 0x391c738862b00f5 0x1ee198831f0a9e 0xdcc47b84890529 0x10ba05bc6a114ce) (w 0x1d422b40c78aea 0x234411d875481a3 0x1aec1ed8d290712 0x27ec5048783162a)) (q (w 0x1a8438e871b0e46 0x1ecc84382d481bf 0x4f438e871b1512 0x2c541fc86ba81c7) (w 0xd7c4c140f18d42 0x2ea4508912c81e7 0x33fc5648ee28203 0x27ac22e896a822b))) (q (q (w 0x164c12c861c8247 0x150c632413d8436 0x5567fd8a168297 0xb620acc23d117d) (w 0x415c8099047e 0x32fc395871302a2 0xccc450900f0a22 0xc1427d85490a26)) (q (w 0x1f4c556815d1eda 0x209c5a087311412 0x26c45618829103a 0x144d589ad12e6) (w 0x1b6c4da85130666 0x8423080170022 0x69411540018022 0x21cc01889648133)))))) (q (q (q (q (q (w 0x62a1800082a3 0x576437803112c1 0x27120b0c2c3002d 0x223a0b8c87100c6) (w 0x3194000801103f2 0x17c4d440018022 0x1b6c4da869d04ea 0x1b9c15a80170022)) (q (w 0x5bc5be405f802e 0x3af43ad89f500be 0xccc00289ab01ae 0x5c00886db136a) (w 0x5be5f9894480bf 0x444d8895d00be 0x2d4000405f802e 0x41447154173802e))) (q (q (w 0x5d6000805f02e6 0x58a0bbcbf3002d 0x1a6c19e8a31004e 0x258c4b289570d16) (w 0x256c013c017000a 0x5c02f80b502ee 0x1d45fb80e282c7 0x58c5f9895b12c6)) (q (w 0x17c05a8333000a 0x5d418a801701ae 0x5a02fc001002e 0x8443540e3816a) (w 0x58c0188cb682c7 0x5d602f80170022 0x188c50482eb1ed9 0x1aec2a788f682ef)))) (q (q (q (w 0x2824414854b21da 0x3d2c16a875b1682 0x60e3508623056a 0x17c0088f6302c5) (w 0xc443b405f82ea 0x484459417592d2 0x35c1928011128a 0x252c11e88b88243)) (q (w 0x5ac50b4185800a 0x18544a541878022 0x61c30a89428323 0x5c00281210322) (w 0x48602f80d7064a 0x14541eb825d216d 0x1142d981ab0a1a 0x4642b88c1706fe))) (q (q (w 0x180c16f4187864a 0x332405e877b0efa 0xe9c4d441918516 0x25cc19281870322) (w 0x5c00289ab135a 0x1b6c4ca8cb90022 0x35c2ab80170022 0x1c745a08d52830f)) (q (w 0x2f40fd88290502 0xe9c4e285fb19fe 0x2f6002897f13a2 0x1d6c1c189751429) (w 0x3fc00c83250ef6 0xc9448380bd142e 0x61c00b868b01ae 0x6ac02c911a8033))))) (q (q (q (q (w 0xe9c4cc8c170b66 0x35c19281670782 0x266c4ce896f05ce 0x5c00c8187000a) (w 0x3e746028bfa80b3 0x2a247bf8a150782 0x14543bd877d1536 0x20c66480690a1a)) (q (w 0x26744cd80590516 0x14071801912de 0x6606b8325002e 0x5c002815513a9) (w 0x6400889b11342 0x6602f80010242 0x1660c28b2d1c55 0x2ca430186011c8d))) (q (q (w 0xda41af86a10516 0x1640714069a1ee 0x58c02f8001002e 0x41f202cc0110032) (w 0x2f600b8083800a 0x427a090c01102c6 0x5561ec83a72236 0x440b180170242)) (q (w 0x1cc1d389988243 0x48619280170242 0x20c427832500d1 0x1400881630196) (w 0x38c090828b002e 0x17c0008059188a 0x166008801902c6 0x294a02fc15912a1)))) (q (q (q (w 0x4400c816300b2 0x166373844e8033 0x24fc19980d70305 0x218c039825280d3) (w 0x144b1833300d2 0x4402c895d127a 0x1a61ff81c5002e 0x25143738a710e11)) (q (w 0x1400889ab12ba 0x63c54c4121802e 0x5645da89c482b3 0x1ad400289630dce) (w 0x3af40888ab88307 0x1a520c2c2b503a2 0xffc8158949031e 0x69c3b188bc830f))) (q (q (w 0x24f437381870323 0x1ad406b8183030a 0x5640ae41838666 0x218c43086e714e2) (w 0x94a0c2c12f0d6a 0x6140188187976a 0x1a409083ff0306 0x1a61ff81c5002e)) (q (w 0x3ac2848353083d 0x17443b98235078e 0x2594002896312ae 0x2582090c0d70266) (w 0x144b181210322 0x4840c388628243 0x58400b83ff17e6 0x641ff81c500d2)))))))) (q (q (q (q (q (q (w 0x2512034c1730002 0x44010846100ce 0x2744024894a80cf 0x4dc08881f48093) (w 0x1c1c03087230efa 0x142404784291736 0x1dcc11a83c701d6 0xf84433408f8266)) (q (w 0x2cb44a6912102ce 0x6b43be87e917a2 0x17ec81781ab03f6 0x35c024808f0442) (w 0x24fc1be83330d6a 0xac45968860811f 0x23c03981710442 0x41ff800500ce))) (q (q (w 0x6400b82930666 0x26c2033c06902e6 0x1a4008806700be 0x17e00b80190586) (w 0x6947ce81cb0b3d 0x10541e081310cd6 0x7ec0248a15221a 0x143454d8a8913f6)) (q (w 0x2efc39e877b0efa 0xdf4199800501ae 0x1a6a024c28b127e 0x22da033c5d1031e) (w 0x1240b8894905da 0x12600b8005124e 0x181c7b387f104ed 0x74481380db004a)))) (q (q (q (w 0x276c4d889511396 0x44033804913aa 0x640008017000a 0x1a40b983330d6a) (w 0x142411a402580be 0x11844d485d10e7a 0xccc00b80110042 0x1f8c45b4049924e)) (q (w 0x6402489270aa2 0x1a40128001002e 0x44532805f02e6 0x2486d88868033) (w 0x224c7d68c608013 0x155c34e82750aa2 0x963738005112a 0x29c444681591125))) (q (q (w 0x2fcc443802515ba 0x21543738005112a 0xc4004889f0062 0x2600b8011111e) (w 0x22541d3911b1125 0x2cb44434025800a 0x223c1ec80250093 0x222400288950022)) (q (w 0x122012c0170012 0x2254012888d0586 0x244448017000a 0x6444d800102e6) (w 0x43dc1b5887c804b 0x225444d8889064e 0x5cc0008009000a 0x5c00c889b004a))))) (q (q (q (q (w 0x262a88f308003 0x1c9a00cc5430e4d 0x9600880172162 0x10a426b867f0f71) (w 0x39940e04049878e 0x136473281ae80bf 0x1d9c0fb406781da 0x1452e8067035e)) (q (w 0x38c012406981da 0x23e00884b2804b 0x2c1a06dc011134e 0x3e3c322824f0cb6) (w 0x152c1ec86230d42 0x20043cb881d0a9e 0x1ec38886bc81c7 0x5dc40e80e30912))) (q (q (w 0x153c2a583d90d42 0x36e85880da80f7 0x10947ff83e90d6d 0xf1c04980890092) (w 0x22aa024c293000a 0x24e42b80898062 0x3ae434803112b5 0x1362076c2b5068d)) (q (w 0x1ec4ad406980d2 0x17b44ae896312ca 0x940ad80050022 0x36c29680170aae) (w 0x1ee173893f0002 0x37aa090c2750d39 0x1a6433a8feb1cba 0x14b40c086e70ada)))) (q (q (q (w 0x24f2090c6e70242 0x2574012802700f6 0x36c090895b0022 0x218a013c0170002) (w 0x484013813188ea 0x9e00b800101b6 0xc9c008841d1165 0x2cb401b4121804a)) (q (w 0x5c09083271796 0x13201bc025004e 0x305c026c36906be 0x5660d5911b008a) (w 0x26ac4a283a71352 0x5c0028011135a 0x2dbc0ec4161864e 0x201c2d283db135e))) (q (q (w 0x209454d8a092152 0x188c1ec80f101c6 0x2532071c54f0a96 0x377c07189c7074e) (w 0x446c0bf856708fe 0x155c0ad879b03d2 0xc9c0b0808307b2 0xdc000852d004e)) (q (w 0x38e012801701b6 0x250c1d381591331 0x20c0718327133a 0x5c012803702c2) (w 0xb2c42b4037804e 0x38c0aa886081c7 0x58c23a887110d2 0x140088027006e)))))) (q (q (q (q (w 0x36c0128001002e 0x2654365895c804f 0x1400889ad1356 0xde173893f002e) (w 0xa2c09081111509 0x9c012807b064e 0x5560b7895c80f7 0x144b18bf31295)) (q (w 0x27ec1e289e482b3 0x1e843cc80b71682 0x4040458041020a 0x11fc03e8e4d1a4a) (w 0x25944b08567183a 0x15442f6830b12ae 0x1a8403c854f0a96 0x1d44fb852d02b6))) (q (q (w 0x250a020c15907b2 0x554020895b17e6 0x36c01280010022 0x10603d8017004e) (w 0x26ac19381e91165 0x10400b80050022 0x34445c4079804a 0xc9c00b80051336)) (q (w 0x1e401380250082 0x11fc6ef809a80f7 0xc040bf86230ace 0x14b4493832701a2) (w 0xc9c0f488b08117 0x10403c807b0116 0x9c06d8001004a 0x23dc4008ba28083)))) (q (w 0x2a6c142836d1ce2 0x304c17c854b0a9e 0x1a843118f4b20aa 0x419203cc3d903a2) (w 0xad42d180ed0112 0xf7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107405365),(1,51177427936563469212387987540739776516),(2,2040039),(4,869283249305419863),(5,9076667382909312073768),(6,14631420108),(7,1121514516997365801),(8,1761333),(9,8539149489011801589452036743962649),(10,84122639941766),(11,2031669),(12,136903559970913),(13,136903627710504),(14,139103321989175),(15,3800484175735572308009),(16,14362550358),(17,16980517089),(18,1015861),(19,1080973869315432488),(21,128450877253388956818538501),(22,12953264180),(23,136354811420724),(24,16711688345),(25,14429528197),(26,70126183859674299409661992),(27,60449464108972753056768025),(28,16175112393),(29,15101255881),(30,84121834545192),(31,15034024008),(32,1080973869315432473),(33,74356870952121120821756036),(34,4612194981816908103740),(35,2535581006945672002919285360492610),(36,623997044287571266571771027496),(37,136902150586440),(38,262464749160159263994998489127),(39,129659876868988179732037639),(40,135254359744647),(41,70124560519167615516966952),(42,900801299199983656),(43,2535563672762438456112948531413021),(44,1121520015763841064),(46,123622995624126565484666905),(47,75264081870698854576726057),(49,15369576601),(50,623991297166989575137454891049),(51,9187469451138579013785),(52,616566683230687892136189394985),(53,623991299749578801794702024745),(54,125908510998661),(55,136903627317395),(56,2150190464163240320445901328031764),(57,5050877102110045638707539054338072),(59,126038264890353077132386357),(60,20771479608898944531297854221973889065),(61,616525272614036720387336085545),(62,9798992004),(63,110510113611816),(64,9187446928742328041526),(65,16710942807),(66,9150553418602596343848),(67,1153058408166506550),(70,16980386006),(71,6510264373),(72,110511187370024),(73,136893492871192),(74,495228912380657396922425835560),(75,94001730670565404002672693),(76,270245117452034053),(78,876646),(79,8449622215535994978406),(80,153825244208511947824550666482823995916327),(83,9150670555079096590489),(84,9445872501804441862332),(85,262470491963644316103228096543),(86,4169459615995359846448),(88,136353871503414),(89,1031442525657808948),(90,16711950460),(92,4612149924926826389545),(93,15033958464),(94,6845816885),(95,8560081975006121230376),(96,9445746381770133455005),(97,115465624975075979928346632),(98,1121514511561130048),(99,1062976521021718568),(100,136903559790678),(101,548888),(105,64682032850389235608772646),(109,1835061),(110,1153058407227531316),(111,695760084921420328928444686396),(112,84122639949876),(113,45943793223223241427296280),(114,103364630306868),(115,136904298913916),(116,10000425012),(117,1121506263210393624),(119,84122639835188),(120,7707625166437532506185357479870492),(121,2150098845719631814324629750726660),(122,55313964661118766353457176),(123,475406758186877049331014606873),(124,64985297336471818110222384),(125,10000310324),(126,1121531563320287272),(129,49183464248426962298819205536252354581),(131,1153045213155139729),(133,1040437629077045423),(134,616566683008890063503707414566),(137,1085494519158644788),(138,309519165702284251853115244566),(140,4612194981816908349513),(141,1153057859149766801),(142,100615582834820),(143,1612345298226110534),(144,387345305773187097),(145,136354542354496),(149,995399429886844983),(151,136896043286552),(152,1013415479811244056),(154,819690320177823768),(156,1950140553945595912),(158,41875550220003123967808216567165026344),(162,2535581007851997329148947311476765),(165,15034138711),(167,9187491964739139117108),(168,136896378830872),(169,140754468741339),(170,9187491976277031125046),(171,9482765999846794141748),(172,1121520009119006774),(174,1121521658252230680),(175,76171514123198172359098524),(177,14362001432),(178,1139543211977138333),(181,117659958190103),(182,53174799168548895386710690205729439750),(183,9187491976284211953718),(184,1035938422059728920),(186,1121528256127303704),(188,123708548292753),(190,1135037413527748797),(198,1121523861571182644),(201,140752589430941),(202,1860048775423705126),(203,63170543525436334897569809),(205,1080990918591586436),(213,4612194981816908029997),(216,732948758531360015135107252228),(217,95118829191208),(218,549495786166476847),(219,90718635196456),(220,125905154768936),(221,12483674284),(222,9187564039927376355473),(223,3991987216445864939026228519325764451024863272),(225,1026915284114505769),(231,139103053660364),(237,11007057972),(239,9076883578784056729640),(240,140753663434912),(241,633899657944414611694253891760),(242,100616522227752),(244,4612194981814492168223),(245,227057540644926),(246,106115556941876),(248,10537312308),(249,1035923583015108649),(251,8855486620552901754921),(256,12885737536),(258,135802303840308),(259,18112881625602677411431079099828224049),(260,4990049712076604849407683971981462),(261,10920801280799883427865),(262,128104984256552),(263,1049422835011190824),(264,792724804889280552),(265,1044931881714614312),(266,8560320698773867495464),(267,34155954888292308963631135),(268,1139543211977138364),(269,1044931881580167208),(272,564555668651120852798290796597),(273,106115557081140),(274,9445602263833681199277),(275,22065294554938933353062420),(279,33853723433382603550695449),(280,1108003719121936531),(281,139100905914420),(291,495452588222111782),(293,563003284097785885),(298,519970068058180081307083876891971769712684),(299,136905372803112),(301,132504104607784),(303,103366039478324),(304,33854018585804027250221100),(305,968382782542872628),(308,71946615462312156465110916461809049618),(310,111234309995293603084910637),(311,136905372475432),(312,594257162650277812787380297752),(313,72544072541029185182908548),(314,136904835899432),(326,16980295766),(329,136904835670056),(330,4501514520123564228670),(331,75263528333258758529654836),(332,132506789388328),(333,8892344059559652221088),(335,128108608659496),(336,128108474212392),(337,9076766458802043297844),(338,103366039601204),(339,968374534258720808),(340,132503030603816),(341,118211258556468),(343,12885696576),(347,90170222338100),(350,767554863178799545422083964932),(351,12282388532),(352,12550823988),(353,136902688038952),(356,140754200436776),(360,123709487816756),(361,8892362092100639424552),(365,136905372737576),(366,103366039732276),(368,97867541938228),(369,846774597487591476),(370,103365100077108),(376,136904567349288),(383,11474338738489728098345),(385,69521167633117014746521641),(387,136905372655656),(388,77682782190777489442808000),(391,138555177050236),(393,16711909591),(397,15385575404921151725609),(400,279805581411868421654376161305),(404,53171269989667405922270528088012300317),(407,1117010915356762244),(410,136905708085288),(411,262462633392378466706752110620),(412,106115557187636),(413,103366375022644),(414,136905708314664),(415,103916399468596),(417,127008962027560),(418,106115557072948),(422,3991987216445864939026229294179097435582160940),(423,9298280541413594177588),(424,9076766462650870865972),(426,13134536697924198768681),(435,990907380098187316),(439,103366375276596),(442,980480551374888635134881865794),(443,1013396238089912372),(444,1031424929914322984),(447,13245325257006199382081),(448,9445818439363969941556),(454,115461875507252),(455,3800322043399738040328),(459,55010736987447441941299241),(460,136904567349449),(461,118210654576692),(463,15237978961274930520126),(464,1031442522436575284),(465,109411407282228),(467,136904567087144),(470,846760851511083048),(472,9187509982985469501492),(473,9076766458802244567172),(474,118209781997620),(475,34155954726160522683949078),(479,139102315061300),(481,1153058409174196425),(485,1000349247404609903721594560550),(487,123708816654469),(489,81922609938484),(491,13208377720165357969481),(493,1720443784045010991),(495,69125535117967885861556374929093574662),(497,12027664488512367419398),(505,135800693096500),(506,103366643712052),(509,125357748543540),(510,9076816018191838306356),(515,72846230033291969760231464),(516,1121528813467656393),(520,1121500773101920308),(529,136354207555767),(534,15053020595190753755202),(537,1035909834756816920),(538,16711868509),(539,8892344059559316553780),(540,1139547611097506007),(542,136905372770519),(552,14832746653),(553,968382234062151812),(554,14362550369),(558,139104865755329),(563,1657386792662171727),(564,968358592548855860),(565,1139534415212519476),(568,9187564022332707307677),(569,9076694401206528942132),(570,15100780697),(577,120960708714548),(586,495431697165639702),(592,100616321081396),(605,2031840),(607,9335174030108284944436),(612,2031830),(617,11806479219254303727645),(625,1612349146651091027),(628,1107986123714625588),(631,14430027926),(638,139103322169492),(639,1085494519158989007),(640,4501501006573352706089),(653,64682143544364476748275760),(655,1040449725516685447),(659,135802303709236),(684,127558717841460),(689,9482639878712101863560),(695,562985691509088278),(703,10268876852),(710,1049454175321366676),(723,633901471333126026386197807215),(728,8597128604234179313716),(729,4612194981816908087344),(731,12617670708),(737,391842307055493139),(752,9150634525732254580777),(754,14765039668),(755,9076662876008936013876),(767,125906027847732),(772,136905372737719),(781,16980582625),(787,13208377720165357707305),(801,116009483796532),(810,4612194981816908152894),(822,31133049917346786107006998),(835,8855405539812126695476),(849,120960373202996),(854,274854728797754442103533355038),(866,125908712800453),(877,139104932773974),(890,1751936540138848260),(891,1396146123605008409),(892,1769950938648330244),(893,1787965337157812228),(894,123158187925568),(897,1842008532686258180),(899,15385147558008749203476),(913,3514649),(914,3547417),(915,136903559970902),(929,3449129),(930,3481897),(932,3547433),(933,14942340130748496445506),(936,1896082519909613618),(952,3547447),(956,115154353777909426801123369),(962,3547457),(963,3252551),(974,3481929),(979,14610298737421724516418),(1001,3514721),(1006,3416421),(1011,255046176679795866753950859272),(1013,3449191),(1014,3481959),(1027,3481969),(1039,2951807853050911178760),(1040,76473745677187067761393736),(1045,1607853794032148542),(1071,2031703),(1093,1261055727171215367),(1107,15385147569556507369540),(1118,107599010140683813456879657),(1128,1837528577592639554),(1142,4612235513113841639501),(1149,549499632041312304),(1150,15034138710),(1171,4612194980714980483113),(1172,9187491968584946090036),(1183,1491011),(1223,136349240836228),(1239,210014103412795),(1252,208915598770267),(1264,1860048775423770686),(1270,1400655222267109407),(1274,3383607),(1277,3416445),(1278,1040449723704950919),(1279,1720442135448969278),(1284,3383679),(1293,1153060609405583580),(1303,1153021564997255208),(1311,4612194981814492184624),(1313,309521886228302928163606331430),(1315,140754200436937),(1317,86321931657268),(1321,16107044951),(1325,819739254820618292),(1326,16712007863),(1330,16107880560),(1331,262470492037476332793191841836),(1332,17181909207),(1333,609131486839352852615627350041),(1335,17181909175),(1336,37783101291044110716018729),(1345,136905372770487),(1347,15385147562956551528489),(1357,3383655),(1369,1135037413527888044),(1370,170978420703292),(1374,3121509),(1379,16510541974),(1382,1396151622304153638),(1383,292766964819312678),(1390,3800421132487614603289),(1396,684582881716527128),(1398,175926222913567),(1400,10201341976),(1402,1396163717401862163),(1405,131951932645510),(1427,4612235516959917588540),(1430,4612194981814492127285),(1439,15033172055),(1440,3547445),(1442,4501501006573151379494),(1458,93695551328666361425813529),(1459,2287643984011888607240),(1464,2398355985746165399560),(1466,11437274089914821238809),(1474,8412152194057900466201),(1479,2398346971949840908296),(1480,1261048030589820950),(1481,563000535318757431),(1505,279807395833728110513388732462),(1507,2398324448454548594696),(1511,136904298913985),(1517,1121531563320606945),(1520,12886466733),(1523,135254628819142),(1524,14906410421716555046953),(1529,136904298733751),(1532,1860091657854001255),(1534,136904768757953),(1541,15033876534),(1542,4612194981816907989030),(1544,136343133036567),(1547,4612194981816908087334),(1561,4501514517372033490982),(1563,14429773959),(1570,13422485576),(1574,9076843046387410083975),(1583,1612356293946564646),(1584,77378373619193386508279909),(1586,15034138720),(1590,105565935607982),(1591,1135012671898640540),(1594,1612349146651205670),(1599,1657386792527913008),(1602,9482639885309171630216),(1606,108202661339699891323461673),(1609,75264487676493297808121881),(1616,210015110414398),(1618,9297978754048064987190),(1619,9298194926832661831741),(1620,9298059818841827450941),(1624,140754200363191),(1625,16712007895),(1626,136905372737737),(1627,10201260056),(1628,138555176222816),(1630,13208377720165559099433),(1634,4058747622507218919465),(1635,10920981420936351916049),(1640,1396149973036507155),(1641,136905372770529),(1648,16643514423),(1651,2031713),(1660,13134644792563942072388),(1663,1711436585461653564),(1667,1711436585461653596),(1672,136905372737751),(1674,3948067158065498464297),(1675,4501514517372033490985),(1681,114859759342613973703311405),(1683,14020088513049668231213),(1685,136354543149262),(1691,10920927381589449711621),(1699,14429528199),(1700,7748321630426986422324),(1704,16912449632),(1706,2398355979150169522184),(1709,549499632041295927),(1721,1026936177184374916),(1725,14905446628856040898589),(1729,9076766473645920026770),(1731,139104932995287),(1734,1616826354777866278),(1735,1824016129711505474),(1740,136905372655809),(1742,59152937974807478921969944492704645156),(1743,37782916652445147639242774),(1745,2064508),(1746,4612235513111626752041),(1747,127008023060630),(1754,31132238211059700178690070),(1759,4169428086949677555753),(1762,118210990366855),(1770,13134644785966536564809),(1771,1067478469435760772),(1774,3456759802610970293228846808983953707041439748),(1781,1026935627428962436),(1782,136905372795073),(1783,136905372541121),(1789,139104933036257),(1794,9445872513900143747292),(1801,139104933036273),(1809,1753185),(1813,12214526006),(1814,1153058410315260133),(1824,139104932782273),(1826,14765711556),(1832,37783101282017120587538480),(1833,1603340847884836900),(1838,14765670533),(1841,1153054010859290825),(1848,262470492037476332793527459884),(1868,135254628819079),(1874,135254360342663),(1875,16711868551),(1881,1139547610292166804),(1892,16846086279),(1900,7896107245602079424593),(1907,11437373174605322559513),(1909,1135039063399170237),(1910,1121528813736173783),(1911,139103322169540),(1919,139104932995273),(1928,14429905049),(1949,1585335794821341257),(1955,175926223011871),(1968,9076870068535266394247),(1969,12885614656),(1973,6088105614258915713032),(1974,1720443784716410942),(1976,4612194981816908103728),(1978,1121531563320582337),(1981,1121528813735911607),(1989,32038858784290777862602780),(1992,139103322169477),(1993,118209782268054),(1994,118211527434390),(1997,2535563670948496279326200072478766),(2001,1720442135247331383),(2014,13134644792563807584292),(2031,262469585269279603482415185964),(2048,13208377720165559361609),(2050,1112516666678870180),(2051,9335079445721226248392),(2083,139104932864215),(2084,1139547611433148617),(2093,1139547611433074913),(2094,1117002668414541833),(2099,77380587629361430081011912),(2102,1153058410315260105),(2106,15435874401),(2107,14429757573),(2110,15435874391),(2116,1585320400316342301),(2117,175926222905385),(2122,13134568224772870938629),(2124,99135717629532080812924953),(2127,15301640279),(2133,123151745278007),(2135,123158724796488),(2136,1835095),(2137,13422567496),(2141,16980385879),(2147,4612167959117216260137),(2151,563000535318519837),(2153,139103322161238),(2173,135254360342551),(2181,127008023134415),(2189,4612194981816908169281),(2192,623990695655919133978085867574),(2208,9298280541413258748096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc0a880cb00f1 0xc45f9886080f3 0x3ac03c81310063 0x1e423a80e280f3) (w 0x10cc034894a8113 0x1a60ad800510e2 0x9c2045c9fb01e1 0x1a423a8079064e)) (q (w 0x9c02081630112 0x14b400b80250022 0x258a013c00101b6 0x106002893d01ee) (w 0x44459681151389 0xc9c00282b50242 0x1ad402480590082 0x36c01382c30022))) (q (q (w 0x1a601280170002 0x11460b81ab0099 0x252c4a689492242 0x164020832700d2) (w 0x1400882c30092 0x36c01286b50002 0x2132020c027002e 0x69c083856d032e)) (q (w 0x27140c086e70bf6 0x14b402f800512c6 0x1a63738192809b 0x940268a7112c2) (w 0x14b4013804100be 0x13600b800101b6 0x1d2466381791081 0x25840d388bd0fca)))) (q (q (q (w 0x94026815900d2 0x14b4013804100be 0x13600b800101b6 0x249c19381e9116d) (w 0x17c0268927138a 0x9c01280050082 0x406d852d002e 0x11d402c88628083)) (q (w 0x24f40338862809b 0x17c0ae8a710062 0x5c012812f009a 0x9c00080db0a5a) (w 0x12411040318082 0x1ad400080110586 0xffc06d807302e2 0x9c0128031064e))) (q (q (w 0x12600b80050082 0x17c43780670441 0xc9c03981710092 0x9c1ff80410062) (w 0x14b400b8025000a 0x2992000c00101b6 0x2572000c0010022 0x5c000801104de)) (q (w 0x1dc3be8382804b 0x19d4345894506ca 0x23c4d386e30d2a 0xc9c00082570d42) (w 0x4401280170e4e 0x9e0088e22804b 0x9c4d3803702a9 0x44000895d1bde))))) (q (q (q (q (w 0x26a2018c025002e 0x26ac0008cd3003e 0xde0088017000a 0x2a1c3be8f471165) (w 0x1a2c34a85cb1352 0x1c9c1938037128a 0x269c37180250062 0x440008017011e)) (q (w 0x92018d0b1004b 0x150c0124037817a 0x413780168083 0x25a024c0251ec6) (w 0x1361938ee70d42 0x19c47028e6320cd 0x412b86950a56 0xc60188017061e))) (q (q (w 0x1a54026c6750099 0x5c0008257004a 0x9471580310092 0x5c00082571962) (w 0x1b8c0208b3e8063 0x5c01280010062 0xc456e8e2a8063 0x257a024c037004a)) (q (w 0x124025895b196a 0x431e80170082 0x1ac77f899a80bf 0x431e8017000a) (w 0x186c523899680cf 0x26da034ccb90dae 0x251c4cb822f0072 0x1344a1406b8c7a)))) (q (q (q (w 0x1ac3718cb50d32 0x124020806900ce 0x4012803100be 0x242384049802e) (w 0xc403880d71122 0x26dc4bb89bb004a 0x400b80491ef6 0x10401b804917e6)) (q (w 0x260128f63002e 0x42645f484450e95 0x1c84391879d0f06 0xf6403a881f027e) (w 0x2dc2026c54f0a96 0xc94113809901e6 0x38b202fc07501ae 0x5c36b80490d16))) (q (q (w 0x942a888b70002 0x152c08f837480cf 0x1e843f886fb2132 0x170c13481d301b2) (w 0x19c0d387e700e2 0x941ec803100ea 0x32033c009006e 0x22c3be406b8952)) (q (w 0x414087816d00be 0x152c2a7804d01be 0x19c65c83270a86 0xdc0048543002e) (w 0x25ea004c0250062 0x1e642e587dd06aa 0x25dc84c86e30d2a 0x9400083a9075e)))))) (q (q (q (q (q (w 0x5c024868b0062 0x271c3718e2c809b 0x13400489bb1a2a 0xc400083d90a86) (w 0x9400b80490d16 0x1b8c37e4009806e 0x124345895b20da 0x431e80090096)) (q (w 0x22c2026c025002e 0xc5c18d877d1e8e 0x172c29589990152 0x1b5c8248821132e) (w 0x12434580310002 0x1040268009002e 0x41438383de80bf 0xc9c06b813b0a2a))) (q (q (w 0xa0c00140679116 0x2d04845838902da 0x19c07888290f0a 0x37c445805d085a) (w 0xc9c04c854b0a9e 0x172c5ed89968007 0x1b8c836405d8072 0x1744cc89b700cf)) (q (w 0x134001802480e3 0x17c65c80370062 0x25da001c0170082 0xa012c96f00ce) (w 0x32e40388025218e 0x24026804100be 0x12434580310002 0x15440494003802e)))) (q (q (q (w 0x4400181630013 0x1ec0974025802e 0xc0088163002e 0x5c00280648063) (w 0x2e401bc0010c7a 0x319416d80008083 0x32e2024c0170022 0x446328017011a)) (q (w 0x1ad40208030809b 0xc45378e2a8063 0x43718163009a 0x9c6328049002e) (w 0x2001c0110006 0x25a018c01700d2 0x1c43508acd0cea 0xc9c15a80170002))) (q (q (w 0x12435a803703a2 0x9401b8327003e 0x9c02480310d6a 0x32d44a1401f8006) (w 0x1b8c001801f14de 0x5c008802718ca 0x434c4da40018002 0x3e442298ac68007)) (q (w 0x363a008c6911dde 0x5f40f14017a112 0x14cc0e7401f801a 0x9e01d89a0804b) (w 0xca2018c03b1289 0x10a00bc0171af6 0x15fc0dc805507e6 0x41d084c300c6))))) (q (q (q (q (w 0xfc4118807c806f 0x339a020c68d0a3e 0x1a240ab40439b0e 0x3e2024c00114d2) (w 0x10c4f3828b06ca 0x2704016896b12a6 0x1044eb803708d6 0x120c01283a1065e)) (q (w 0x1a4400080490986 0xe84024832f09e2 0x960008da30986 0x10600080630761) (w 0x11546328eb310bd 0x9400080210afe 0x41fe40259b46 0x77c16986c50376))) (q (q (w 0x1a342ba811309fe 0x313403e40438002 0x1164775813d0b6e 0xa7c0638343042a) (w 0x40dc868d0aea 0xfb403f8424809b 0x41e380b30542 0x17e07f839e80ab)) (q (w 0x436784d505c5 0xde42ff83d280cb 0x19e00082bf054e 0x269403a8bc71185) (w 0x2764344833d03a2 0x27ac012887b000a 0xe437783c280d3 0x25b44f5830f00d2)))) (q (q (q (w 0x3dd453589e880d3 0x32e4012887b0986 0x1a2419e8399134a 0x3c1d9407193d6) (w 0x1de15f83b500e7 0xcf4038806912aa 0x1a600089eb0d12 0x339a036c0fb00d9)) (q (w 0x9ec056407185e2 0x6e42fc8589017e 0x17c3bd40798002 0x19418b8383092a) (w 0x1a344eb862300f2 0x3a9476483650cee 0x351c61b89e712d6 0x8c00e80e9131e))) (q (q (w 0x270427e8f911dde 0x19c178895300e2 0x403484c30372 0x2bc4823886c803b) (w 0x96034802510f2 0x30c29f9089002d 0x1d143c187d70a8e 0x1c8c3928a9b1412)) (q (w 0x275a00bc71b0e42 0x3a941b2868d0642 0x3a44c7895313ce 0x13f47c880110046) (w 0x268c4b58ce71382 0x7403484c3005e 0x42ca008c001004a 0x43ec5c840238732))))))) (q (q (q (q (q (q (w 0x276c4ea8969002e 0x1d453589891136 0x130c1df86890046 0x5e00080050872) (w 0xa2c1c78077128d 0x257c4dc89bf00ea 0x10e400b9047132e 0x4400286890732)) (q (w 0x400e8069004a 0x4422e84ba8023 0x1a40088e4100d2 0x6200bc4c90023) (w 0x6600b8cb90022 0x5c393861b0295 0x1f2008c0110032 0xfcc15b800d1d32))) (q (q (w 0x6e42bf80370742 0x3600082ab0002 0xd410d81890129 0x1ba40f085590426) (w 0x6e4021829904b6 0x5e000800d00aa 0x360b1800d10f1 0x16c0a440198a86)) (q (w 0x92403e803d0422 0xe34160835707a2 0x190c1708475056e 0x4435a857f05ca) (w 0x319465b80010372 0x6600684e10032 0x64000802d196d 0xc5c5c9400d801a)))) (q (q (q (w 0x15fc278867705c6 0x6600084c31a92 0x196200ec32d1725 0x642c6858f1f2a) (w 0x188400e889d08a2 0x29c4eb81d1168a 0x18c2bf86a1065e 0xe841cd848306ca)) (q (w 0x400884c31a92 0x8e31185008033 0x279c011819b13ad 0x4435083a10032) (w 0x1bb400680210002 0x25ac00886b50aae 0xb4400e889c801b 0x4424185091382))) (q (q (w 0x25ac00680210002 0x21e2006c87910be 0x36000800d005a 0x1b200cc0271361) (w 0x3cec7cd401d8002 0x1f5c1ed853f0706 0x1c8c3928a090f06 0x2dd2012c5470e36)) (q (w 0xaa4203402793da 0xde000806120ba 0x164c2fc80570d81 0x3fc0848ac70ce6) (w 0x155c173893f0022 0x904122802a807b 0x1c0c01b83b9019a 0x75c72284d904aa))))) (q (q (q (q (w 0x143428a88d10392 0x2e4c6cf82f30a12 0x28244fd8cd1007a 0x1dec3be878113ea) (w 0x356c1c1862d0c5e 0x24fc2bc86a106ca 0xa64261802f13be 0x25ac196800d0372)) (q (w 0x227400882e7002e 0x10c4eb84bb05a2 0x5e00089b313ce 0x3d842d68d2b06cd) (w 0x15d414f868d2216 0x356c310862313ae 0x4419684c30d42 0x12ec00082d1113a))) (q (q (w 0x1aea015c0171366 0xf5c18b86bd028a 0xacc33582bb05ba 0x1dc44fd87eb05de) (w 0x20d4417883103aa 0x30446708f6d168a 0x1344eb86a10c46 0x5c31e802b12d6)) (q (w 0x26cc25d82d1113a 0xb9c49f80110d6a 0xbc4d181b9001a 0x40ed40178002) (w 0x5e42f80168057 0x1f4c1e58f3b1b1d 0x40c39f874713ea 0xe3c0128b670282)))) (q (q (q (w 0x1d4173893f03a2 0x12ea012c00106ca 0xde000889d05a2 0x145427b8207164d) (w 0x2e4c6aa82bb08de 0xcb41b28acf0a02 0x1a840e882e7127e 0x28c1ee804e807b)) (q (w 0x3540d887330dea 0x1d143918137019e 0x42437b876d0ede 0x1ba408d88c110a6) (w 0x74403a82e7127e 0x30cc4f340438002 0xf44b58ce10086 0x74403a89df0d42))) (q (q (w 0x3400885791346 0x270401b802f002e 0x3600089b319ce 0x136474c83a317cd) (w 0x1a348858d2b013e 0x339c4e0800d13ae 0x217c00089b30986 0x49c094807c801b)) (q (w 0x5e3488ac7003a 0x217c4d9800d12a6 0xbe57483b6801b 0x188c5a283710125) (w 0x5d409781d10d42 0xbc40088135087a 0x21da01bc001001a 0x1bc4308871005e)))))) (q (q (q (q (q (w 0x2b1c07f8ea700fa 0x1a241788037087a 0x340028163003a 0x942f58500803b) (w 0xbe83a80258d42 0x26e40e88bc71169 0x302c01f8075005e 0xbc41cc80050af2)) (q (w 0x226a017c011001a 0xcb46548ca70642 0xde35a83651726 0x2544021cca5072d) (w 0xc4c28480371296 0x1ad40178eed05a2 0xbc41cc80050022 0x26e2017c001001a))) (q (q (w 0xd201bc9d514d6 0xf346378eeb0ca6 0xfcc802859303e2 0xcf4102869d0ce6) (w 0x4435a81b904ea 0xd6000800d000a 0x14b434a86750d45 0x223c01289a70dc6)) (q (w 0x172c4ca8075007a 0x26b400885790072 0x400680051356 0x4435a834e804b) (w 0x43201ec001001a 0xdf401a81d1004a 0x7401789ab128a 0x2ea012c00d000a)))) (q (q (q (w 0x343448eed1eea 0x37b44ae402f804a 0x9400685cb005e 0xe5419c8052805f) (w 0x434d869d040a 0x25742ac807d009b 0x6e417882750056 0xfa027c001001a)) (q (w 0x324c01fc95b179e 0x2d12029c00d0732 0x14c4df86232156 0xdc00886a103a2) (w 0xfc00286890986 0x2d1201bc00d0732 0x74431188ab06e2 0xdc5e7820112d2))) (q (q (w 0x7400680110d42 0xde012804f005e 0x254449e8a6b0101 0x1a241cc80371286) (w 0xbc00e800d0986 0x34a00ec025009e 0x74400886a10c46 0x3400289ab1362)) (q (w 0xbc027801d128a 0xdf401a401d804a 0x429686a2804b 0x1b8c06e8cb6805f) (w 0x4270854318ca 0x17433a802e806f 0xfe01c800d215e 0xfc027cadd20f9))))) (q (q (q (q (w 0xe401b8543000a 0xfe00e800d004a 0x7446548ab505e5 0x982029c11115ba) (w 0x2e3c2b7846f0506 0x266c65380751ab6 0xdc088803f00a6 0x94002801d0d6a)) (q (w 0x18f41b280110d42 0x294a01bc00d0072 0x1a84012801d0046 0x1483e80370022) (w 0x19b2012c01d001a 0x38ac00e403787b2 0x150c00e4025804a 0x1ad41a780ea8073))) (q (q (w 0xfe000800d0022 0xfc01b81170125 0x1f40268034806f 0x9d42ac81b90056) (w 0x3192015c001001a 0xd6270800d19a6 0xac0068037025d 0xf46224037806a)) (q (w 0x7401b803515ba 0x41f401280390056 0x38ac00e800d000a 0x2a0c006401d803a) (w 0xe9c0064025803a 0xafc34580728057 0x3dac2f340358002 0xac01a8e22806f)))) (q (q (q (w 0x3400e82bf0bfe 0x7c401b40398002 0xde000868b0942 0x9400e80171361) (w 0x1428d89aa802f 0x269c0aa828b007f 0xe41738011002e 0xafc2ff802b006a)) (q (w 0x5e000800d003a 0x21f4009877f09a5 0x154414588b9115a 0x311465b8075006e) (w 0xa2c1be80050af2 0x9401e801714a6 0xac008800d0082 0x3d8c00b4011803a))) (q (q (w 0x2fcc59f40118022 0x7401c80170022 0xcfc1fa400d801a 0x417040118002) (w 0x5e00082a48027 0xb9200ec0010689 0x40f840258002 0xd600080e08057)) (q (w 0x3ba01bc00101d1 0x407d40398002 0x10600082be807b 0x296a026c0010581) (w 0x41b740538002 0x15e000833a80ab 0xe0202dc0010445 0x4119405d8002)))))))) (q (q (q (q (q (q (q (w 0x18600083be80bf 0x2e12031c00107f5 0x420840658002 0x1a6000825e80cf) (w 0x120a036c00108d1 0x40c640718002 0x1de00084be80e7 0x13a203cc0010409)) (q (w 0x421b407b8002 0x206000852680ff 0x392044c001066d 0x4168408b8002) (w 0x24e0008f8a811f 0x16da04ac0010b61 0x42f340978002 0x26e000814e8133))) (q (q (w 0x190a04fc0011251 0x423940a38002 0x2a60008686814f 0x11aa056c0010d45) (w 0x42bf40b38002 0x2e60008a4a816f 0x7b205dc0010bc9 0x413140bd8002)) (q (w 0xb6000802c817f 0x6da061c001052d 0x40d940c78002 0x33e00080dc8197) (w 0x83a068c0010545 0x41d640d38002 0x35e000837681ab 0x2a06cc001054d)))) (q (q (q (w 0x41da400b8002 0x6000835081b7 0x27e434809f1345 0x2d143338d8d18bd) (w 0x21e45e7886281bb 0x258c5e789d681bf 0x32606489b281c3 0x5ec06b8085028d)) (q (w 0xa2c57640858172 0x1e1c10583e28173 0x112453387a70482 0x189c0e98c7f0c92) (w 0x6544f08743100e 0x1a9c35485531536 0x1dec3bf87810cc6 0xa2c1b58aed11f6))) (q (q (w 0x127c03540e38c46 0x31bc0f9406b815e 0x25c034807c815f 0x3a603481c281cb) (w 0x3ae01b803d00f9 0x3b601e80c70025 0x1f401b81270131 0x1a4402080d901da)) (q (w 0x1340748010806f 0x32c0dd4011801a 0xd403680250622 0x3e4a01ac0d500fa) (w 0x1a440688da70606 0x960638024809b 0x2c072406d80fa 0x2e020869101b2))))) (q (q (q (q (w 0x9603e803d0049 0x92036cafb00d9 0xc1c25d4025812e 0x20409580ac812f) (w 0x1c9c015869b0cea 0xbec0f280ea8103 0x25e04b8e228133 0xd941498ed90529)) (q (w 0x3242fd86a10102 0x21c00689a90e4e 0x206534895d1362 0x26c42898119008d) (w 0x3244d489ad111e 0x20453489730e4e 0x3425d80970dde 0x12ec18389a6808f))) (q (q (w 0x12ec02389a72282 0xc4c3638024808f 0x11c36d8a691d4e 0x57c18940258976) (w 0x130c0158d72808f 0x1b40038081801a 0x3f400d80bd0116 0x1e25d80250d12)) (q (w 0x1c25d801b008d 0x23f401284bb1c82 0x29a41848cb2800f 0x12ec2618061004b) (w 0x5340b4809480db 0x41dc019886900e6 0x2b4036808100ca 0x12ec26180070056)))) (q (q (q (w 0x9425d406d801a 0x41240328876804b 0x1a2400380250092 0x9600684bb0096) (w 0x3c446d1824b1285 0x223403288690092 0x12c036802512b6 0x9600680070976)) (q (w 0x218c4308b931b45 0xc5c0b4814d00ca 0x36c0198cb3012a 0x18405680810a12) (w 0x12ec26180070056 0xce006802507fe 0x104030c0db0765 0x11c25d406d8d12))) (q (q (w 0x32cc70981f6808f 0x1c0028033008e 0x941ff84bb0d12 0x1b940fb4033801a) (w 0xffc0198a691966 0x1c25d8005004a 0xbfc1794025801a 0x13c427680ff07aa)) (q (w 0x49403d403383a2 0xce1b28032808f 0x251c020800f00c1 0x15c434484c30066) (w 0x1401289b9136e 0x257c00680070976 0x3c0364033804a 0x26fc6cc803280c3)))))) (q (q (q (q (q (w 0x21c2012c4bb004a 0x34431886f1b7e 0x1b603088608067 0xabc039c1d1048d) (w 0x20600290750c46 0x1bba026c1250099 0x9431e8a690092 0x94040806d0976)) (q (w 0x1c03284bb000e 0x1945784049801a 0x1c024800d005a 0x13602681f68093) (w 0x3431e80051966 0x21b407188b480db 0x1c6df894700da 0x26ec4bb89b7004a))) (q (q (w 0x12ec00280491372 0xa14049406d801a 0x1a840e88d17181a 0x188c2fd877919fe) (w 0xd644158e528103 0x1de421a8d06810f 0x257c7208cb90bf6 0x26dc4dc862300da)) (q (w 0x12ec00280250092 0x21aa012c00d000e 0x269c003802100ca 0x150c003c00d004a) (w 0x9601688788043 0x1261498091084d 0x1e0108b3f000d 0x86020809900f5)))) (q (q (q (w 0x1a02dc05b01c9 0x34444e640658166 0x3400389a91396 0x1ee01d800680db) (w 0x1b6036800d213d 0x22e05f814309dd 0x1c2032c0651b45 0x24e1968b930a12)) (q (w 0x1c0428095913a 0x35c049889a810b 0x2146888cb301a6 0xdc4a94085800e) (w 0x54023409386fa 0x1a244a8806f01b2 0x1c04280931a22 0x23c04a401580ca))) (q (q (w 0x1c688806f800e 0xec0fb406580ca 0x1944f380051966 0x1960068015000e) (w 0x3444659804d12a1 0x5403280b1000a 0x1a00ac00d000e 0x21dc43c804d9a22)) (q (w 0x89200ac163002a 0x18c6c1401d803a 0x25aa032c00d0986 0x37c01689691a22) (w 0x56003801502c6 0x302042c0371279 0x1ba40c080bd0536 0xffc00c409384b6))))) (q (q (q (q (w 0x29414e806a8033 0x3ac0c58a1b00a2 0x401c02f8dd708b6 0x3bbc27e852b03c2) (w 0x54c26182191f22 0x25aa028c00d0dba 0x594028405f80ee 0xdf401d85571aa2)) (q (w 0x1172028c0070266 0x54028805f179e 0xa3400385571aa2 0x14600385571aa2) (w 0x2aa02fc08f000d 0x1454286860704ca 0x9e59380271ab6 0x17c44e832d1726))) (q (q (w 0x5446081090ade 0xb9c49f806d0d42 0x1ae1b2805113be 0x197438d862103d5) (w 0x3346eb8deb026e 0x130c72284d90176 0x4e441a4077801a 0x18840768ca11ae6)) (q (w 0x157c032865d0cee 0x1ad409980771566 0x23041b8810905ce 0x3400381e10986) (w 0x96c00e811b20ba 0x7600386e905ce 0x391472e8deb0ac9 0x1de00680070986)))) (q (q (q (w 0x275c2f085a71989 0x14a4695855f2216 0x130c1b886b500ee 0x1ba4006800703c2) (w 0x2304036801d000e 0x14403d806b12d6 0x108a00ec04d002a 0x1ae867804d8a12)) (q (w 0xf3c1c9851d003d 0xecc034803d0176 0x1ba403f84c300c6 0x227403d806b12d6) (w 0x2304020869100be 0x14435a800712a6 0x19200ec00d003a 0x1a2420486e314de))) (q (q (w 0x540998007003a 0x433c2b78026803b 0xdc408486a1065a 0x145428686ac803f) (w 0x155c1968b931ab6 0x26344ef86a1000e 0x26ca013c953113a 0xf6003801d05b6)) (q (w 0xa24424852d0379 0x26cc003803d1b6a 0xf61b8801d0192 0xa6c02e801106f5) (w 0x60405e80930136 0x25140b5803d12ba 0x1c4d986e3002a 0x26cc304801d1166))))))) (q (q (q (q (q (q (w 0x4a008c007003a 0x7f409b819f019a 0x1db43b787450e46 0x7445b280750cee) (w 0x257402582c90d32 0x22cc0b58371003e 0x26b44b9806d00a2 0x18244a280c90dc6)) (q (w 0x223c00380151366 0x26c2008c01d0022 0x2542009c01100be 0x4c44d801f006e) (w 0x26240369047061e 0x279c5e7896913b6 0x5400889b1000e 0x416c00c81f6802b))) (q (q (w 0x3400289b10d12 0xc3c21a90ce8033 0x54009889b0032 0x1c5e78969117e) (w 0x4600889e71362 0x40688c6d0069 0x4e01680d90d22 0x34c05b8c8500e1)) (q (w 0x6642f8010802b 0x6200ec5510021 0x62016c00705b6 0x3f7a01ac007196a) (w 0x37546918acd07b6 0x1f744fd88330d42 0x1fb418787850ee2 0xd9404687f10fd2)))) (q (q (q (w 0x21842b88c8d03a2 0x27c067887110e6 0x44270806d006a 0x1c00c86e3000a) (w 0x4201ec93f005a 0xf601e80190012 0x38ac002804f1889 0xb400c8011006a)) (q (w 0x1c00c8609007a 0x66012896a8023 0x46008801d117d 0x19c17b80af01c9) (w 0x763458041000a 0x1ca012c031000d 0x232016c0110c46 0x368c43c80070166))) (q (q (w 0xc403781628063 0x21e2018c95310f2 0xc601881631e22 0x344a4802d1389) (w 0xb46538e50806b 0x94016c0110516 0x6c054817b006a 0x368c00280110c7a)) (q (w 0xc40b18007208e 0x940fb8014804b 0x4431e8a691966 0x1c0188163000a) (w 0x10044534025801a 0x446c7b68295105e 0x21a418786a10bf6 0xd940198335208e))))) (q (q (q (q (w 0x94437886110e2 0x1a24002801106fa 0x34003803102c6 0x2f840e1808a804b) (w 0x82401c80a70026 0x49400080d1008e 0x29740208689000a 0x3d40224001801a)) (q (w 0xbdc17d83590252 0x188c1bf8c750392 0xc3c000886f10e2 0x1a2401280411bf6) (w 0x1c018800502c6 0x6006837d0022 0x3ac6eb8ec90d9d 0x13f42958f911dde))) (q (q (w 0x35447a38317001a 0x4e46080070aae 0x36745e190951bb9 0x26bc33386a704da) (w 0x201c66883d713fe 0x27d454d8a090fba 0x4c3bd877d0f02 0x188c2b880dd03aa)) (q (w 0x277c4e6893f0022 0x344d1895306ca 0x9609980648027 0x4c4eb80318d1a) (w 0x9a009c00100f6 0x24fc000889d003e 0x344e6895313be 0x4e0038013011e)))) (q (q (q (w 0x9ca00fc37d006d 0x1c26180631f22 0x275c00680110c7a 0x9c10b88c0804f) (w 0x26346a8801f00f6 0x440038557139a 0x2272013c00d0026 0x2304003806b011e)) (q (w 0x1a009c013004e 0x94000402781ce 0x9600986890036 0x4246d28d370579) (w 0x2744e289f50e86 0x28fc3bd877f1296 0xa2c350836b0172 0x2712019c00d0022))) (q (q (w 0x3400889490046 0x1c047802c8047 0xcc01188a90d6a 0x9c3508005004a) (w 0x7a000c0010026 0x6009800100c2 0x4e00087271365 0x33e200fc0011365)) (q (w 0x11943ee834d0802 0xa54143882f063a 0xdfc7b88f6d008a 0x26ac31185712236) (w 0x1a842fd801f000a 0x26b44d480110026 0x251400683650002 0xcac0df401f8002)))))) (q (q (q (q (q (w 0xd645938f71063a 0xdfc63a81c905ee 0x32434586230ae2 0x4c35085fb1366) (w 0x44d689a90022 0x3400f804105ce 0x4c01f89b2803f 0x44000801f0516)) (q (w 0x409180068003 0xe003800301ce 0x4e08589fd00b5 0x29a434d801510c5) (w 0x1c00c8bcf0d12 0x2f3c4b040158002 0x46200fc00d139a 0x6c070895b086a))) (q (q (w 0x400f896b000a 0x195200dc011000e 0x142472283b919c2 0x7c01d89a30232) (w 0x2f3c0008011000e 0x1ec0184023800e 0x254c011802581c2 0x400a801b179e)) (q (w 0x39c200ac003000e 0x6e400851508ce 0x2a6c6838d270112 0xdb45218c0d1392) (w 0x74465e81b50ef2 0x1407086231a2e 0x1a844b2896b127a 0x1c00f85fb127e)))) (q (q (q (w 0x349c00d40238022 0x30344e48a9b1a0e 0x74465e80810ef2 0x17ec35086231a2e) (w 0x254c012801b8022 0x8c5e7801913be 0x1c49f801f002a 0x21200ac0030002)) (q (w 0x2e000800b05ce 0x371418b805700f9 0x188c0fb877919fe 0x1400780c50d36) (w 0x1a4431e855712d6 0x1c000801f0bf6 0x3e006800b0022 0x188c3bc804d1a0d))) (q (q (w 0x7c008800b0bf6 0x540078bcf0002 0x382005c0070006 0x104007800b0026) (w 0xc0008007002a 0xa541b881548017 0x21242fd86a1091e 0x1b9c63088b30312)) (q (w 0x32400889a90006 0x1c000895d1366 0x5ba007c00d0016 0x3c4ca80590036) (w 0x26b44ae89b30192 0xc00589731352 0x60068001000e 0x427c00040038aa2))))) (q (q (q (q (w 0x42ec000400b801a 0xa437c400f800e 0x2bd467c85810f5e 0x23b43b887dd0926) (w 0xa5441a882f051e 0x155c1b28fa31ee2 0x153c2fd86a1000e 0xdfc80085710c46)) (q (w 0x4008911b07c2 0x2442b180488027 0x254c4308a2f00a6 0x40041ea809f0026) (w 0x4008911b06fe 0x3c6a8800b127e 0x200ac0070aae 0x217c00040198106))) (q (q (w 0x7c00a8018803f 0x3ef455e8cfe802b 0xee400b819f062e 0xbc26f86830146) (w 0x1c008852d0056 0x4c6538d9e8033 0x17ec00083650222 0x4400385571aa2)) (q (w 0x446c05080448027 0x25344a58c170b66 0x1400c8013194a 0x3c6a88015003e) (w 0x400880070aae 0x252a007c00b127e 0x354400c802d0086 0x155c00f80050c36)))) (q (q (q (w 0x2c008800f000e 0x354430d8122801f 0x1d42009c0070aae 0x208c1748a9b09c6) (w 0x33fc0228c17103a 0x4431186a10002 0xc45540158ae2 0x2fe43ed4023801e)) (q (w 0x67c1068e53073a 0x17ec00a831700f2 0x1b9c5fe86990016 0x1c00980110046) (w 0x22e200ac00f003e 0x7c00280150006 0x4a00ac0011c56 0x6c45c400f801e))) (q (q (w 0x24fc00580031176 0x7c002800f002a 0x1a001c0011c56 0x32a2007c01f016a) (w 0x4488d804507b2 0x41f400786b50002 0x19c1ac800b0032 0x84031811d025a)) (q (w 0x427080ed0586 0x7c34580050082 0x2e006800f0006 0x40038bf31ec5) (w 0x2e0058003003e 0xbdc0e48c0d116d 0x1a2c0208a3f06b2 0x441458551003e))))))))) (q (q (q (w 0xc00780010016 0xd645934013801a 0x1ad400c801d194e 0xc1be800b0d42) (w 0x1400989c50bf6 0x340078011003e 0x7c00480008027 0x2fcc00340098026)) (q (w 0x30a003c003003e 0x15400b819f010e 0x4cc3bc8cff062e 0x427086230012) (w 0x2c001801f0082 0x4c00389610bf6 0x258c006800f0022 0x7c0028013000e))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h47 h52 h58 h59 h63 h64 h79 h92 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u52 52),Z1819,Z2767⟩,⟨⟨Z178,Z3942,Z178,Z178⟩,Z1191,Z2016,(R u121 Z2943 121)⟩,⟨⟨Z513,Z4013,Z513,Z513⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3325⟩,⟨⟨Z819,Z4090,Z819,Z819⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R Z1866 u108 108),Z2806⟩,⟨⟨(R Z298 u69 69),(R Z3961 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,Z2048,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,Z1510,Z2359,Z3436⟩,⟨⟨Z894,Z4110,Z894,Z894⟩,Z1656,(R Z2617 u52 52),Z3660⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),Z2863⟩,⟨⟨(R u65 Z437 65),(R (R Z3978 u60 60) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R Z2086 u42 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4052,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1533,(R u47 Z2387 47),Z3509⟩,⟨⟨Z930,(R Z4138 u60 60),Z930,Z930⟩,(R Z1737 u42 42),Z2678,Z3746⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R u21 Z1133 21),Z1957,Z2911⟩,⟨⟨Z488,Z3997,Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),Z2170,Z3306⟩,⟨⟨Z698,Z4071,Z698,Z698⟩,Z1558,Z2477,Z3568⟩,⟨⟨Z968,(R Z4157 u60 60),Z968,Z968⟩,Z1785,Z2697,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R (R Z1842 u44 44) u52 52),Z2776⟩,⟨⟨Z183,Z3946,Z183,Z183⟩,Z1199,Z2023,(R u121 Z3028 121)⟩,⟨⟨Z518,Z4019,Z518,Z518⟩,Z1470,Z2329,Z3334⟩,⟨⟨Z823,Z4095,Z823,Z823⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2579,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R Z1870 u108 108),(R u63 Z2814 63)⟩,⟨⟨Z336,(R Z3965 u79 79),Z336,Z336⟩,Z1226,Z2053,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z558,Z4038,Z558,Z558⟩,Z1514,(R u106 Z2366 106),Z3447⟩,⟨⟨Z899,Z4125,Z899,Z899⟩,(R u37 (R u1 Z1666 1) 37),Z2626,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z447 65),Z3983,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4057,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1539,(R u63 (R u47 Z2392 47) 63),Z3515⟩,⟨⟨Z936,Z4143,Z936,Z936⟩,(R u106 Z1753 106),Z2682,Z3756⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨⟨(R u106 Z495 106),Z4001,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1352,(R (R Z2194 u44 44) u59 59),Z3310⟩,⟨⟨Z713,Z4075,Z713,Z713⟩,(R u63 Z1562 63),(R (R Z2484 u108 108) u111 111),Z3574⟩,⟨⟨Z972,Z4163,Z972,Z972⟩,Z1798,(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),Z1848,Z2792⟩,⟨⟨Z187,Z3952,Z187,Z187⟩,Z1203,Z2031,(R u121 Z3041 121)⟩,⟨⟨Z522,Z4024,Z522,Z522⟩,(R u85 Z1487 85),Z2344,Z3347⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4099,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1642,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),Z2829⟩,⟨⟨Z403,(R Z3969 u79 79),Z403,Z403⟩,Z1232,Z2057,(R u121 Z3150 121)⟩,⟨⟨(R Z564 u79 79),Z4043,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1518,Z2371,Z3458⟩,⟨⟨Z908,Z4129,Z908,Z908⟩,(R u101 (R u65 Z1692 65) 101),Z2643,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2899⟩,⟨⟨Z462,Z3987,Z462,Z462⟩,Z1305,(R u106 Z2150 106),(R Z3210 u122 122)⟩,⟨⟨(R Z644 u5 5),Z4061,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1543,(R u63 (R u47 Z2401 47) 63),Z3522⟩,⟨⟨Z945,Z4148,Z945,Z945⟩,(R u106 Z1758 106),Z2687,Z3761⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z500 106),Z4005,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2219 u108 108) u111 111),(R Z3315 u127 127)⟩,⟨⟨Z736,Z4080,Z736,Z736⟩,(R u63 Z1572 63),(R u57 Z2490 57),Z3579⟩,⟨Z983,Z1808,(R u101 (R u85 Z2736 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),Z1856,Z2797⟩,⟨⟨(R Z270 u5 5),Z3956,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1216,Z2044,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z532,Z4029,Z532,Z532⟩,Z1501,(R Z2352 u42 42),Z3427⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4106,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1652,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3897 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z415 1),(R Z3974 u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4047 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1527,Z2375,Z3500⟩,⟨⟨Z924,Z4134,Z924,Z924⟩,Z1712,Z2674,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2906⟩,⟨⟨Z473,Z3991,Z473,Z473⟩,(R Z1313 u58 58),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3302⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4066,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1553,(R u47 Z2437 47),Z3546⟩,⟨⟨Z957,Z4152,Z957,Z957⟩,Z1773,Z2691,Z3773⟩⟩,⟨⟨⟨Z174,(R Z3937 u60 60),Z174,Z174⟩,Z1180,(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z504 106),Z4009,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1390 u92 92),(R u47 (R u37 Z2287 37) 47),Z3319⟩,⟨⟨Z815,Z4086,Z815,Z815⟩,(R (R Z1603 u79 79) u127 127),Z2541,Z3613⟩,⟨Z990,Z1813,Z2753,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,Z1822,Z2768⟩,⟨⟨Z180,Z3943,Z180,Z180⟩,Z1193,Z2017,(R u121 Z2944 121)⟩,⟨⟨Z515,Z4014,Z515,Z515⟩,(R u21 Z1452 21),(R u101 Z2320 101),Z3327⟩,⟨⟨Z820,Z4092,Z820,Z820⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1061 85),Z1867,(R u63 Z2811 63)⟩,⟨⟨Z305,(R Z3962 u79 79),Z305,Z305⟩,Z1222,Z2049,(R u57 Z3111 57)⟩,⟨⟨Z547,Z4035,Z547,Z547⟩,Z1511,(R u106 Z2361 106),Z3437⟩,⟨⟨Z896,(R Z4111 u60 60),Z896,Z896⟩,(R Z1657 u92 92),(R (R Z2618 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3904,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z1905,Z2875⟩,⟨⟨(R u65 Z440 65),(R Z3979 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),Z3187⟩,⟨⟨Z592,Z4053,Z592,Z592⟩,Z1536,(R u63 (R u47 Z2388 47) 63),Z3510⟩,⟨⟨Z932,Z4139,Z932,Z932⟩,(R u106 Z1749 106),Z2679,Z3747⟩⟩,⟨⟨⟨Z149,Z3925,Z149,Z149⟩,(R u21 Z1140 21),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z489 106),Z3998,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1339 u122 122),(R u47 Z2181 47),Z3307⟩,⟨⟨Z701,Z4072,Z701,Z701⟩,Z1559,Z2481,Z3569⟩,⟨⟨Z969,Z4158,Z969,Z969⟩,Z1787,Z2698,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1027,(R (R Z1843 u44 44) u52 52),Z2777⟩,⟨⟨Z184,Z3948,Z184,Z184⟩,Z1200,Z2025,(R u121 Z3029 121)⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,(R u85 Z1475 85),Z2332,Z3337⟩,⟨⟨(R Z824 u79 79),Z4096,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1635,Z2580,Z3635⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u63 Z2815 63)⟩,⟨⟨Z353,(R Z3966 u79 79),Z353,Z353⟩,Z1227,Z2054,(R u57 Z3124 57)⟩,⟨⟨(R Z559 u79 79),Z4040,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1515,(R u106 Z2367 106),Z3449⟩,⟨⟨Z901,Z4126,Z901,Z901⟩,(R u37 (R u1 Z1672 1) 37),Z2630,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1288,(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4058,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1540,(R u63 (R u47 Z2394 47) 63),Z3517⟩,⟨⟨Z941,Z4144,Z941,Z941⟩,Z1754,Z2684,Z3758⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,(R u85 Z1157 85),(R u47 (R u37 Z1969 37) 47),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1358,Z2211,(R Z3312 u127 127)⟩,⟨⟨Z718,(R Z4076 u60 60),Z718,Z718⟩,(R u63 Z1563 63),(R (R Z2486 u108 108) u111 111),Z3575⟩,⟨⟨Z980,(R Z4165 u60 60),Z980,Z980⟩,Z1799,(R u37 (R u21 Z2716 21) 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),Z1850,Z2793⟩,⟨⟨Z188,Z3953,Z188,Z188⟩,Z1206,Z2033,Z3083⟩,⟨⟨Z524,Z4025,Z524,Z524⟩,(R u85 Z1488 85),Z2345,Z3380⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4100,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1646,(R Z2589 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2838⟩,⟨⟨Z404,(R Z3971 u79 79),Z404,Z404⟩,Z1235,Z2058,(R Z3155 u127 127)⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,Z1519,(R u106 Z2372 106),Z3488⟩,⟨⟨Z920,(R Z4130 u60 60),Z920,Z920⟩,(R u101 (R u65 Z1698 65) 101),Z2644,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3915 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2900⟩,⟨⟨Z465,Z3988,Z465,Z465⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2152 106),(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4062 u60 60),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1544,(R u63 (R u47 Z2402 47) 63),Z3524⟩,⟨⟨Z946,Z4149,Z946,Z946⟩,Z1761,Z2688,Z3762⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z501 106),Z4006,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1366 u28 28) u59 59),(R Z2220 u108 108),Z3316⟩,⟨⟨(R u47 Z737 47),Z4083,(R u47 Z737 47),(R u47 Z737 47)⟩,Z1574,Z2511,Z3591⟩,⟨Z985,Z1809,(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R Z1041 u92 92),Z1860,Z2802⟩,⟨⟨Z284,Z3957,Z284,Z284⟩,Z1217,Z2045,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,Z1503,(R Z2355 u42 42),Z3432⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4107,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1653 u92 92),Z2594,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z417 1),(R Z3975 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4048,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1529,Z2379,Z3501⟩,⟨⟨Z925,Z4135,Z925,Z925⟩,Z1724,Z2675,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u101 Z1938 101),Z2907⟩,⟨⟨Z476,Z3992,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3303⟩,⟨⟨Z671,Z4067,Z671,Z671⟩,Z1554,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3563⟩,⟨⟨Z959,Z4154,Z959,Z959⟩,Z1774,Z2692,Z3775⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,Z1182,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z505 106),Z4010,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1391 u92 92),(R u47 (R u37 Z2291 37) 47),Z3321⟩,⟨⟨Z816,Z4087,Z816,Z816⟩,(R (R Z1605 u79 79) u127 127),Z2547,Z3614⟩,⟨(R (R Z1011 u28 28) u52 52),Z1814,Z2764,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,Z1831,Z2770⟩,⟨⟨Z181,Z3944,Z181,Z181⟩,Z1195,Z2019,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3328⟩,⟨⟨Z821,Z4093,Z821,Z821⟩,(R (R Z1630 u16 16) u64 64),(R Z2566 u58 58),Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R Z1868 u108 108),Z2812⟩,⟨⟨Z332,(R Z3963 u79 79),Z332,Z332⟩,Z1223,Z2051,(R u57 Z3112 57)⟩,⟨⟨Z548,Z4036,Z548,Z548⟩,Z1512,(R u106 Z2362 106),Z3439⟩,⟨⟨Z897,Z4112,Z897,Z897⟩,(R Z1658 u92 92),(R (R Z2619 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3905,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z443 65),Z3981,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2096 106) 121),Z3198⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,Z1537,(R u47 Z2389 47),Z3512⟩,⟨⟨Z933,Z4141,Z933,Z933⟩,Z1750,Z2680,Z3749⟩⟩,⟨⟨⟨Z150,Z3926,Z150,Z150⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R (R Z1340 u92 92) u122 122),(R u47 Z2183 47),Z3308⟩,⟨⟨Z709,Z4073,Z709,Z709⟩,(R u63 Z1560 63),(R (R Z2482 u108 108) u111 111),Z3570⟩,⟨⟨Z970,Z4159,Z970,Z970⟩,Z1791,Z2699,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R (R Z1844 u44 44) u52 52),Z2790⟩,⟨⟨Z185,Z3949,Z185,Z185⟩,Z1201,Z2028,(R u121 Z3039 121)⟩,⟨⟨Z520,Z4021,Z520,Z520⟩,(R u85 Z1481 85),Z2339,Z3339⟩,⟨⟨Z830,(R Z4097 u60 60),Z830,Z830⟩,Z1636,Z2583,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63)⟩,⟨⟨Z401,(R Z3967 u79 79),Z401,Z401⟩,Z1229,Z2055,(R u121 Z3137 121)⟩,⟨⟨(R Z560 u79 79),Z4041,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1516,(R u106 Z2368 106),Z3454⟩,⟨⟨Z903,Z4127,Z903,Z903⟩,(R u37 (R u1 Z1677 1) 37),Z2641,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2887⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,Z1293,(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4059,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1541,(R u63 (R u47 Z2398 47) 63),Z3519⟩,⟨⟨Z943,(R Z4145 u60 60),Z943,Z943⟩,(R u106 Z1755 106),Z2685,Z3759⟩⟩,⟨⟨⟨Z157,Z3931,Z157,Z157⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z498 106),Z4003,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2217 u108 108) u111 111),(R Z3313 u127 127)⟩,⟨⟨Z722,Z4077,Z722,Z722⟩,(R u63 Z1566 63),(R Z2487 u108 108),Z3577⟩,⟨Z981,Z1800,(R u37 (R u21 Z2719 21) 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z1851,Z2794⟩,⟨⟨Z189,Z3954,Z189,Z189⟩,Z1213,Z2042,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,(R u85 Z1493 85),Z2349,Z3401⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4104,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1647,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u101 Z1892 101),Z2839⟩,⟨⟨Z405,(R Z3972 u79 79),Z405,Z405⟩,(R u57 Z1239 57),Z2060,Z3158⟩,⟨⟨Z567,Z4045,Z567,Z567⟩,Z1520,(R u106 Z2373 106),Z3491⟩,⟨⟨Z922,Z4131,Z922,Z922⟩,(R u101 (R u65 Z1703 65) 101),Z2645,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2903⟩,⟨⟨Z470,Z3989,Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2161 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4063,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1546,(R u47 Z2404 47),Z3525⟩,⟨⟨Z954,Z4150,Z954,Z954⟩,Z1765,Z2689,Z3763⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨⟨Z502,Z4007,Z502,Z502⟩,(R Z1388 u92 92),(R (R Z2221 u108 108) u111 111),Z3317⟩,⟨⟨(R u47 Z740 47),Z4084,(R u47 Z740 47),(R u47 Z740 47)⟩,Z1580,(R u121 Z2516 121),Z3598⟩,⟨Z988,Z1810,(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1044 21),Z1863,Z2803⟩,⟨⟨Z287,(R Z3958 u60 60),Z287,Z287⟩,Z1218,Z2046,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z541,(R Z4031 u60 60),Z541,Z541⟩,Z1504,(R u106 Z2356 106),Z3433⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4108,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1654 u92 92),(R (R Z2615 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z2859⟩,⟨⟨Z429,(R Z3976 u79 79),Z429,Z429⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4050,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1530,(R u47 Z2383 47),Z3505⟩,⟨⟨Z927,Z4136,Z927,Z927⟩,Z1728,Z2676,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2909⟩,⟨⟨(R Z481 u42 42),Z3993,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1336 u92 92) u122 122),(R (R u106 Z2168 106) u122 122),Z3304⟩,⟨⟨(R Z694 u16 16),Z4069,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1556,Z2475,Z3564⟩,⟨⟨Z962,Z4155,Z962,Z962⟩,Z1775,Z2693,Z3776⟩⟩,⟨⟨⟨Z176,(R Z3940 u79 79),Z176,Z176⟩,Z1187,(R Z2009 u111 111),(R u121 Z2941 121)⟩,⟨⟨Z506,(R Z4011 u60 60),Z506,Z506⟩,(R Z1392 u92 92),(R u37 Z2296 37),Z3322⟩,⟨⟨Z817,Z4088,Z817,Z817⟩,Z1606,Z2560,Z3615⟩,⟨(R (R Z1013 u28 28) u52 52),Z1817,Z2765,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R (R Z1839 u44 44) u52 52),Z2771⟩,⟨⟨Z182,Z3945,Z182,Z182⟩,Z1197,Z2022,(R u121 Z3027 121)⟩,⟨⟨Z517,Z4018,Z517,Z517⟩,(R u21 Z1467 21),(R Z2325 u111 111),Z3331⟩,⟨⟨Z822,Z4094,Z822,Z822⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R Z1869 u108 108),Z2813⟩,⟨⟨Z333,(R Z3964 u79 79),Z333,Z333⟩,Z1225,Z2052,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,Z1513,Z2365,Z3446⟩,⟨⟨Z898,Z4124,Z898,Z898⟩,Z1659,Z2623,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z446 65),Z3982,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),(R u121 (R u106 Z2100 106) 121),Z3200⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4056,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1538,(R u63 (R u47 Z2390 47) 63),Z3514⟩,⟨⟨Z934,Z4142,Z934,Z934⟩,(R u106 Z1752 106),Z2681,Z3752⟩⟩,⟨⟨⟨Z151,Z3927,Z151,Z151⟩,(R u21 Z1144 21),(R u47 (R u37 Z1960 37) 47),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z492 106),Z4000,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1341,(R u47 Z2188 47),Z3309⟩,⟨⟨Z710,Z4074,Z710,Z710⟩,Z1561,(R (R Z2483 u108 108) u111 111),Z3572⟩,⟨⟨Z971,(R Z4162 u60 60),Z971,Z971⟩,Z1796,Z2700,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,Z1847,Z2791⟩,⟨⟨Z186,Z3951,Z186,Z186⟩,Z1202,Z2030,(R u121 Z3040 121)⟩,⟨⟨Z521,Z4022,Z521,Z521⟩,(R u85 Z1482 85),Z2343,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4098 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1641,Z2586,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u63 Z2824 63)⟩,⟨⟨Z402,(R Z3968 u79 79),Z402,Z402⟩,Z1230,Z2056,(R u121 Z3138 121)⟩,⟨⟨(R Z561 u79 79),Z4042,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1517,Z2369,Z3456⟩,⟨⟨Z906,Z4128,Z906,Z906⟩,(R u37 (R u1 Z1678 1) 37),Z2642,Z3690⟩⟩,⟨⟨⟨Z113,Z3913,Z113,Z113⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2890⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,Z1294,(R u106 Z2148 106),(R Z3209 u122 122)⟩,⟨⟨(R Z642 u5 5),Z4060,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1542,(R u63 (R u47 Z2399 47) 63),Z3521⟩,⟨⟨Z944,Z4146,Z944,Z944⟩,(R u106 Z1756 106),Z2686,Z3760⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u85 Z1159 85),(R u47 (R u37 Z1972 37) 47),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2218 u108 108) u111 111),(R Z3314 u127 127)⟩,⟨⟨Z723,Z4079,Z723,Z723⟩,(R u63 Z1571 63),Z2488,Z3578⟩,⟨Z982,Z1801,(R u37 (R u21 Z2720 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),Z1854,Z2796⟩,⟨⟨Z190,Z3955,Z190,Z190⟩,Z1214,Z2043,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,Z1500,(R Z2351 u42 42),Z3412⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4105,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1648,(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u101 Z1894 101),Z2851⟩,⟨⟨(R u1 Z408 1),(R Z3973 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2061,Z3178⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4046,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1521,(R u106 Z2374 106),Z3495⟩,⟨⟨Z923,Z4133,Z923,Z923⟩,(R u101 (R u65 Z1704 65) 101),Z2646,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3919 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2905⟩,⟨⟨Z471,Z3990,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3301⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4065,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1550,Z2435,Z3545⟩,⟨⟨Z956,(R Z4151 u60 60),Z956,Z956⟩,Z1771,Z2690,Z3764⟩⟩,⟨⟨⟨Z172,Z3936,Z172,Z172⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨(R u106 Z503 106),Z4008,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1389 u92 92),(R u47 (R u37 Z2278 37) 47),Z3318⟩,⟨⟨Z814,Z4085,Z814,Z814⟩,Z1584,Z2537,Z3608⟩,⟨Z989,Z1811,(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1865 u108 108),Z2804⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,Z2047,Z3105⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,Z1507,Z2358,Z3434⟩,⟨⟨Z883,Z4109,Z883,Z883⟩,(R Z1655 u92 92),(R (R Z2616 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,(R u21 Z1082 21),(R u101 Z1901 101),Z2862⟩,⟨⟨(R u65 Z434 65),(R Z3977 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u57 Z2083 57),(R Z3183 u58 58)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4051,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1532,(R u63 (R u47 Z2385 47) 63),Z3508⟩,⟨⟨Z929,Z4137,Z929,Z929⟩,(R Z1734 u42 42),Z2677,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2910⟩,⟨⟨Z486,Z3994,Z486,Z486⟩,(R (R Z1337 u92 92) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3305⟩,⟨⟨(R Z697 u16 16),Z4070,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u63 Z1557 63),Z2476,Z3566⟩,⟨⟨Z967,(R Z4156 u60 60),Z967,Z967⟩,Z1782,Z2696,Z3778⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,Z1189,Z2011,(R u121 Z2942 121)⟩,⟨⟨Z512,(R Z4012 u60 60),Z512,Z512⟩,Z1393,(R u101 Z2310 101),Z3323⟩,⟨⟨Z818,Z4089,Z818,Z818⟩,Z1608,(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨(R (R Z1014 u28 28) u52 52),Z1818,Z2766,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
